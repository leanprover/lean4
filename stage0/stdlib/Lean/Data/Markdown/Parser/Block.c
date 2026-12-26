// Lean compiler output
// Module: Lean.Data.Markdown.Parser.Block
// Imports: public import Init.While import Init.Data.String.Iterate import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic.Nat import Init.Data.Array.QSort.Basic import Init.Data.String.Compare public import Lean.Data.Markdown.Block public import Lean.Data.Markdown.InlineCursor public import Lean.Data.Markdown.Parser.RefDef import Lean.Data.Markdown.Parser.Cursor import Lean.Data.Markdown.Parser.BlockZipper import Lean.Data.Markdown.Parser.Html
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Markdown_LinkLabel_ofString(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Markdown_instHashableLinkLabel_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_Markdown_instBEqLinkLabel_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_empty___redArg();
lean_object* l_Lean_Markdown_BlockZipper_closeContainer(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_trimTrailing(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_addBlock(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_parseLineEnding_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Markdown_normalizeLabel(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_openLeaf(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_extendParagraph___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_FenceChar_ofChar_x3f(uint32_t);
uint32_t l_Lean_Markdown_FenceChar_toChar(uint8_t);
uint8_t l_Lean_Markdown_instBEqFenceChar_beq(uint8_t, uint8_t);
lean_object* l_Lean_Markdown_BlockZipper_closeLeaf(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_recordBlankLine(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_Children_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_recordContentLine___redArg(lean_object*);
lean_object* l_Lean_Markdown_Cursor_verbatimLine(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_HtmlBlockKind_endConditionMet(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_openBlockquote(lean_object*, lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Lean_Markdown_BlockZipper_openItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Markdown_Cursor_isBlank(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineSource_startPos___redArg(lean_object*);
lean_object* l_Lean_Markdown_InlineSource_stopPos___redArg(lean_object*);
lean_object* l_Lean_Markdown_InlineSource_cursor___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_parseCompleteTagLine_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_isBlockTagName(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_startsWithAscii(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Markdown_isRawTextTagName(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(uint8_t);
lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(uint8_t);
lean_object* l_Lean_Markdown_BlockZipper_extendHtml___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_closeFencedCode(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_extractRefDefs(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_BlockZipper_finalize(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(lean_object*, uint32_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0(lean_object*, uint32_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0(lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0(lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__1 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__2 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "/>"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__3 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__4 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__6 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__7 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "[CDATA["};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__8 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__9 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__10 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__0_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__1 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__1_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__2 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__2_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__3 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__3_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__4 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__4_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__5 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__5_value;
static const lean_closure_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__6 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__6_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__0_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__1_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__7 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__7_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__7_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__2_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__3_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__4_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__5_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__8 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__8_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__8_value),((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__6_value)}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__9 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__0_value;
static const lean_ctor_object l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__1 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Markdown_buildRefTable___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_buildRefTable___closed__0;
static lean_once_cell_t l_Lean_Markdown_buildRefTable___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_buildRefTable___closed__1;
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(lean_object* v_s_1_, lean_object* v_a_2_){
_start:
{
lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_68_; 
v_fst_3_ = lean_ctor_get(v_a_2_, 0);
v_snd_4_ = lean_ctor_get(v_a_2_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v_a_2_);
if (v_isSharedCheck_68_ == 0)
{
v___x_6_ = v_a_2_;
v_isShared_7_ = v_isSharedCheck_68_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_snd_4_);
lean_inc(v_fst_3_);
lean_dec(v_a_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_68_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v_pos_8_; lean_object* v_stop_9_; lean_object* v_col_10_; lean_object* v___x_11_; lean_object* v___x_12_; uint8_t v___x_13_; 
v_pos_8_ = lean_ctor_get(v_fst_3_, 0);
v_stop_9_ = lean_ctor_get(v_fst_3_, 1);
v_col_10_ = lean_ctor_get(v_fst_3_, 2);
v___x_11_ = lean_unsigned_to_nat(1u);
v___x_12_ = lean_nat_add(v_pos_8_, v___x_11_);
v___x_13_ = lean_nat_dec_le(v___x_12_, v_stop_9_);
lean_dec(v___x_12_);
if (v___x_13_ == 0)
{
lean_object* v___x_15_; 
if (v_isShared_7_ == 0)
{
v___x_15_ = v___x_6_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_fst_3_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v_snd_4_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
else
{
lean_object* v_str_17_; lean_object* v_startInclusive_18_; lean_object* v___x_19_; uint32_t v___x_20_; uint32_t v___x_21_; uint8_t v___x_22_; 
v_str_17_ = lean_ctor_get(v_s_1_, 0);
v_startInclusive_18_ = lean_ctor_get(v_s_1_, 1);
v___x_19_ = lean_nat_add(v_startInclusive_18_, v_pos_8_);
v___x_20_ = lean_string_utf8_get_fast(v_str_17_, v___x_19_);
v___x_21_ = 32;
v___x_22_ = lean_uint32_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
uint32_t v___x_23_; uint8_t v___x_24_; 
v___x_23_ = 9;
v___x_24_ = lean_uint32_dec_eq(v___x_20_, v___x_23_);
if (v___x_24_ == 0)
{
lean_object* v___x_26_; 
lean_dec(v___x_19_);
if (v_isShared_7_ == 0)
{
v___x_26_ = v___x_6_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_fst_3_);
lean_ctor_set(v_reuseFailAlloc_27_, 1, v_snd_4_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
else
{
lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_45_; 
lean_inc(v_col_10_);
lean_inc(v_stop_9_);
v_isSharedCheck_45_ = !lean_is_exclusive(v_fst_3_);
if (v_isSharedCheck_45_ == 0)
{
lean_object* v_unused_46_; lean_object* v_unused_47_; lean_object* v_unused_48_; 
v_unused_46_ = lean_ctor_get(v_fst_3_, 2);
lean_dec(v_unused_46_);
v_unused_47_ = lean_ctor_get(v_fst_3_, 1);
lean_dec(v_unused_47_);
v_unused_48_ = lean_ctor_get(v_fst_3_, 0);
lean_dec(v_unused_48_);
v___x_29_ = v_fst_3_;
v_isShared_30_ = v_isSharedCheck_45_;
goto v_resetjp_28_;
}
else
{
lean_dec(v_fst_3_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_45_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_39_; 
v___x_31_ = lean_unsigned_to_nat(4u);
v___x_32_ = lean_nat_mod(v_col_10_, v___x_31_);
v___x_33_ = lean_nat_sub(v___x_31_, v___x_32_);
lean_dec(v___x_32_);
v___x_34_ = lean_nat_add(v_snd_4_, v___x_33_);
lean_dec(v_snd_4_);
v___x_35_ = lean_string_utf8_next_fast(v_str_17_, v___x_19_);
lean_dec(v___x_19_);
v___x_36_ = lean_nat_sub(v___x_35_, v_startInclusive_18_);
v___x_37_ = lean_nat_add(v_col_10_, v___x_33_);
lean_dec(v___x_33_);
lean_dec(v_col_10_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 2, v___x_37_);
lean_ctor_set(v___x_29_, 0, v___x_36_);
v___x_39_ = v___x_29_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_stop_9_);
lean_ctor_set(v_reuseFailAlloc_44_, 2, v___x_37_);
v___x_39_ = v_reuseFailAlloc_44_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
lean_object* v___x_41_; 
lean_ctor_set_uint8(v___x_39_, sizeof(void*)*3, v___x_22_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_34_);
lean_ctor_set(v___x_6_, 0, v___x_39_);
v___x_41_ = v___x_6_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v___x_39_);
lean_ctor_set(v_reuseFailAlloc_43_, 1, v___x_34_);
v___x_41_ = v_reuseFailAlloc_43_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
v_a_2_ = v___x_41_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_64_; 
lean_inc(v_col_10_);
lean_inc(v_stop_9_);
v_isSharedCheck_64_ = !lean_is_exclusive(v_fst_3_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; lean_object* v_unused_66_; lean_object* v_unused_67_; 
v_unused_65_ = lean_ctor_get(v_fst_3_, 2);
lean_dec(v_unused_65_);
v_unused_66_ = lean_ctor_get(v_fst_3_, 1);
lean_dec(v_unused_66_);
v_unused_67_ = lean_ctor_get(v_fst_3_, 0);
lean_dec(v_unused_67_);
v___x_50_ = v_fst_3_;
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
else
{
lean_dec(v_fst_3_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; lean_object* v___x_58_; 
v___x_52_ = lean_nat_add(v_snd_4_, v___x_11_);
lean_dec(v_snd_4_);
v___x_53_ = lean_string_utf8_next_fast(v_str_17_, v___x_19_);
lean_dec(v___x_19_);
v___x_54_ = lean_nat_sub(v___x_53_, v_startInclusive_18_);
v___x_55_ = lean_nat_add(v_col_10_, v___x_11_);
lean_dec(v_col_10_);
v___x_56_ = 0;
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 2, v___x_55_);
lean_ctor_set(v___x_50_, 0, v___x_54_);
v___x_58_ = v___x_50_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_54_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_stop_9_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v___x_55_);
v___x_58_ = v_reuseFailAlloc_63_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_60_; 
lean_ctor_set_uint8(v___x_58_, sizeof(void*)*3, v___x_56_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_52_);
lean_ctor_set(v___x_6_, 0, v___x_58_);
v___x_60_ = v___x_6_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_58_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v___x_52_);
v___x_60_ = v_reuseFailAlloc_62_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
v_a_2_ = v___x_60_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg___boxed(lean_object* v_s_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_69_, v_a_70_);
lean_dec_ref(v_s_69_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(lean_object* v_s_72_, lean_object* v_c_73_){
_start:
{
lean_object* v_cols_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v_fst_77_; lean_object* v_snd_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_85_; 
v_cols_74_ = lean_unsigned_to_nat(0u);
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v_c_73_);
lean_ctor_set(v___x_75_, 1, v_cols_74_);
v___x_76_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_72_, v___x_75_);
v_fst_77_ = lean_ctor_get(v___x_76_, 0);
v_snd_78_ = lean_ctor_get(v___x_76_, 1);
v_isSharedCheck_85_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_85_ == 0)
{
v___x_80_ = v___x_76_;
v_isShared_81_ = v_isSharedCheck_85_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_snd_78_);
lean_inc(v_fst_77_);
lean_dec(v___x_76_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_85_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_83_; 
if (v_isShared_81_ == 0)
{
v___x_83_ = v___x_80_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v_fst_77_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v_snd_78_);
v___x_83_ = v_reuseFailAlloc_84_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
return v___x_83_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols___boxed(lean_object* v_s_86_, lean_object* v_c_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_86_, v_c_87_);
lean_dec_ref(v_s_86_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0(lean_object* v_s_89_, lean_object* v_inst_90_, lean_object* v_a_91_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_89_, v_a_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___boxed(lean_object* v_s_93_, lean_object* v_inst_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0(v_s_93_, v_inst_94_, v_a_95_);
lean_dec_ref(v_s_93_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(lean_object* v_s_97_, lean_object* v_c_98_){
_start:
{
lean_object* v___x_99_; lean_object* v_fst_100_; lean_object* v_snd_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_108_; 
v___x_99_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_97_, v_c_98_);
v_fst_100_ = lean_ctor_get(v___x_99_, 0);
v_snd_101_ = lean_ctor_get(v___x_99_, 1);
v_isSharedCheck_108_ = !lean_is_exclusive(v___x_99_);
if (v_isSharedCheck_108_ == 0)
{
v___x_103_ = v___x_99_;
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_snd_101_);
lean_inc(v_fst_100_);
lean_dec(v___x_99_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_fst_100_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_snd_101_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent___boxed(lean_object* v_s_109_, lean_object* v_c_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_109_, v_c_110_);
lean_dec_ref(v_s_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(lean_object* v_maxCols_112_, lean_object* v_s_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_fst_115_; lean_object* v_snd_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_194_; 
v_fst_115_ = lean_ctor_get(v_a_114_, 0);
v_snd_116_ = lean_ctor_get(v_a_114_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_a_114_);
if (v_isSharedCheck_194_ == 0)
{
v___x_118_ = v_a_114_;
v_isShared_119_ = v_isSharedCheck_194_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_snd_116_);
lean_inc(v_fst_115_);
lean_dec(v_a_114_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_194_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v_pos_120_; lean_object* v_stop_121_; lean_object* v_col_122_; lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v_pos_120_ = lean_ctor_get(v_fst_115_, 0);
v_stop_121_ = lean_ctor_get(v_fst_115_, 1);
v_col_122_ = lean_ctor_get(v_fst_115_, 2);
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_add(v_pos_120_, v___x_123_);
v___x_125_ = lean_nat_dec_le(v___x_124_, v_stop_121_);
lean_dec(v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_127_; 
lean_dec(v_maxCols_112_);
if (v_isShared_119_ == 0)
{
v___x_127_ = v___x_118_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_fst_115_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_snd_116_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
else
{
uint8_t v___x_129_; 
v___x_129_ = lean_nat_dec_le(v_maxCols_112_, v_snd_116_);
if (v___x_129_ == 0)
{
lean_object* v_str_130_; lean_object* v_startInclusive_131_; lean_object* v___x_132_; uint32_t v___x_133_; uint32_t v___x_134_; uint8_t v___x_135_; 
v_str_130_ = lean_ctor_get(v_s_113_, 0);
v_startInclusive_131_ = lean_ctor_get(v_s_113_, 1);
v___x_132_ = lean_nat_add(v_startInclusive_131_, v_pos_120_);
v___x_133_ = lean_string_utf8_get_fast(v_str_130_, v___x_132_);
v___x_134_ = 32;
v___x_135_ = lean_uint32_dec_eq(v___x_133_, v___x_134_);
if (v___x_135_ == 0)
{
uint32_t v___x_136_; uint8_t v___x_137_; 
v___x_136_ = 9;
v___x_137_ = lean_uint32_dec_eq(v___x_133_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_139_; 
lean_dec(v___x_132_);
lean_dec(v_maxCols_112_);
if (v_isShared_119_ == 0)
{
v___x_139_ = v___x_118_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v_fst_115_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_snd_116_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
else
{
lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_169_; 
lean_inc(v_col_122_);
lean_inc(v_stop_121_);
lean_inc(v_pos_120_);
v_isSharedCheck_169_ = !lean_is_exclusive(v_fst_115_);
if (v_isSharedCheck_169_ == 0)
{
lean_object* v_unused_170_; lean_object* v_unused_171_; lean_object* v_unused_172_; 
v_unused_170_ = lean_ctor_get(v_fst_115_, 2);
lean_dec(v_unused_170_);
v_unused_171_ = lean_ctor_get(v_fst_115_, 1);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_fst_115_, 0);
lean_dec(v_unused_172_);
v___x_142_ = v_fst_115_;
v_isShared_143_ = v_isSharedCheck_169_;
goto v_resetjp_141_;
}
else
{
lean_dec(v_fst_115_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_169_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v___x_144_ = lean_unsigned_to_nat(4u);
v___x_145_ = lean_nat_mod(v_col_122_, v___x_144_);
v___x_146_ = lean_nat_sub(v___x_144_, v___x_145_);
lean_dec(v___x_145_);
v___x_147_ = lean_nat_add(v_snd_116_, v___x_146_);
v___x_148_ = lean_nat_add(v_maxCols_112_, v___x_123_);
v___x_149_ = lean_nat_dec_le(v___x_148_, v___x_147_);
lean_dec(v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_154_; 
lean_dec(v_pos_120_);
lean_dec(v_snd_116_);
v___x_150_ = lean_string_utf8_next_fast(v_str_130_, v___x_132_);
lean_dec(v___x_132_);
v___x_151_ = lean_nat_sub(v___x_150_, v_startInclusive_131_);
v___x_152_ = lean_nat_add(v_col_122_, v___x_146_);
lean_dec(v___x_146_);
lean_dec(v_col_122_);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 2, v___x_152_);
lean_ctor_set(v___x_142_, 0, v___x_151_);
v___x_154_ = v___x_142_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_stop_121_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v___x_152_);
v___x_154_ = v_reuseFailAlloc_159_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
lean_object* v___x_156_; 
lean_ctor_set_uint8(v___x_154_, sizeof(void*)*3, v___x_149_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 1, v___x_147_);
lean_ctor_set(v___x_118_, 0, v___x_154_);
v___x_156_ = v___x_118_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v___x_147_);
v___x_156_ = v_reuseFailAlloc_158_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
v_a_114_ = v___x_156_;
goto _start;
}
}
}
else
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
lean_dec(v___x_147_);
lean_dec(v___x_146_);
lean_dec(v___x_132_);
v___x_160_ = lean_nat_sub(v_maxCols_112_, v_snd_116_);
lean_dec(v_snd_116_);
v___x_161_ = lean_nat_add(v_col_122_, v___x_160_);
lean_dec(v___x_160_);
lean_dec(v_col_122_);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 2, v___x_161_);
v___x_163_ = v___x_142_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_pos_120_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_stop_121_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v___x_161_);
v___x_163_ = v_reuseFailAlloc_168_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
lean_object* v___x_165_; 
lean_ctor_set_uint8(v___x_163_, sizeof(void*)*3, v___x_149_);
lean_inc(v_maxCols_112_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 1, v_maxCols_112_);
lean_ctor_set(v___x_118_, 0, v___x_163_);
v___x_165_ = v___x_118_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v_maxCols_112_);
v___x_165_ = v_reuseFailAlloc_167_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
v_a_114_ = v___x_165_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_187_; 
lean_inc(v_col_122_);
lean_inc(v_stop_121_);
v_isSharedCheck_187_ = !lean_is_exclusive(v_fst_115_);
if (v_isSharedCheck_187_ == 0)
{
lean_object* v_unused_188_; lean_object* v_unused_189_; lean_object* v_unused_190_; 
v_unused_188_ = lean_ctor_get(v_fst_115_, 2);
lean_dec(v_unused_188_);
v_unused_189_ = lean_ctor_get(v_fst_115_, 1);
lean_dec(v_unused_189_);
v_unused_190_ = lean_ctor_get(v_fst_115_, 0);
lean_dec(v_unused_190_);
v___x_174_ = v_fst_115_;
v_isShared_175_ = v_isSharedCheck_187_;
goto v_resetjp_173_;
}
else
{
lean_dec(v_fst_115_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_187_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_176_ = lean_nat_add(v_snd_116_, v___x_123_);
lean_dec(v_snd_116_);
v___x_177_ = lean_string_utf8_next_fast(v_str_130_, v___x_132_);
lean_dec(v___x_132_);
v___x_178_ = lean_nat_sub(v___x_177_, v_startInclusive_131_);
v___x_179_ = lean_nat_add(v_col_122_, v___x_123_);
lean_dec(v_col_122_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 2, v___x_179_);
lean_ctor_set(v___x_174_, 0, v___x_178_);
v___x_181_ = v___x_174_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_stop_121_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v___x_179_);
v___x_181_ = v_reuseFailAlloc_186_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_183_; 
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*3, v___x_129_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 1, v___x_176_);
lean_ctor_set(v___x_118_, 0, v___x_181_);
v___x_183_ = v___x_118_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_181_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v___x_176_);
v___x_183_ = v_reuseFailAlloc_185_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
v_a_114_ = v___x_183_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_192_; 
lean_dec(v_maxCols_112_);
if (v_isShared_119_ == 0)
{
v___x_192_ = v___x_118_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_fst_115_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_snd_116_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg___boxed(lean_object* v_maxCols_195_, lean_object* v_s_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_195_, v_s_196_, v_a_197_);
lean_dec_ref(v_s_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(lean_object* v_s_199_, lean_object* v_c_200_, lean_object* v_maxCols_201_){
_start:
{
lean_object* v_cols_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_fst_205_; lean_object* v_snd_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_213_; 
v_cols_202_ = lean_unsigned_to_nat(0u);
v___x_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_203_, 0, v_c_200_);
lean_ctor_set(v___x_203_, 1, v_cols_202_);
v___x_204_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_201_, v_s_199_, v___x_203_);
v_fst_205_ = lean_ctor_get(v___x_204_, 0);
v_snd_206_ = lean_ctor_get(v___x_204_, 1);
v_isSharedCheck_213_ = !lean_is_exclusive(v___x_204_);
if (v_isSharedCheck_213_ == 0)
{
v___x_208_ = v___x_204_;
v_isShared_209_ = v_isSharedCheck_213_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_snd_206_);
lean_inc(v_fst_205_);
lean_dec(v___x_204_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_213_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_211_; 
if (v_isShared_209_ == 0)
{
v___x_211_ = v___x_208_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_fst_205_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_snd_206_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped___boxed(lean_object* v_s_214_, lean_object* v_c_215_, lean_object* v_maxCols_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_214_, v_c_215_, v_maxCols_216_);
lean_dec_ref(v_s_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0(lean_object* v_maxCols_218_, lean_object* v_s_219_, lean_object* v_inst_220_, lean_object* v_a_221_){
_start:
{
lean_object* v___x_222_; 
v___x_222_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_218_, v_s_219_, v_a_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___boxed(lean_object* v_maxCols_223_, lean_object* v_s_224_, lean_object* v_inst_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0(v_maxCols_223_, v_s_224_, v_inst_225_, v_a_226_);
lean_dec_ref(v_s_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(lean_object* v_s_228_, lean_object* v_c_229_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v_fst_232_; lean_object* v___x_233_; 
v___x_230_ = lean_unsigned_to_nat(4u);
v___x_231_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_228_, v_c_229_, v___x_230_);
v_fst_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_fst_232_);
lean_dec_ref(v___x_231_);
v___x_233_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_228_, v_fst_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine___boxed(lean_object* v_s_234_, lean_object* v_c_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_234_, v_c_235_);
lean_dec_ref(v_s_234_);
return v_res_236_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0(uint32_t v_c_237_){
_start:
{
uint32_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 32;
v___x_239_ = lean_uint32_dec_eq(v_c_237_, v___x_238_);
if (v___x_239_ == 0)
{
uint32_t v___x_240_; uint8_t v___x_241_; 
v___x_240_ = 9;
v___x_241_ = lean_uint32_dec_eq(v_c_237_, v___x_240_);
return v___x_241_;
}
else
{
return v___x_239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0___boxed(lean_object* v_c_242_){
_start:
{
uint32_t v_c_boxed_243_; uint8_t v_res_244_; lean_object* v_r_245_; 
v_c_boxed_243_ = lean_unbox_uint32(v_c_242_);
lean_dec(v_c_242_);
v_res_244_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0(v_c_boxed_243_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(lean_object* v_s_247_, lean_object* v_text_248_){
_start:
{
lean_object* v___f_249_; lean_object* v___x_250_; 
v___f_249_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___closed__0));
v___x_250_ = l_Lean_Markdown_trimTrailing(v_s_247_, v_text_248_, v___f_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___boxed(lean_object* v_s_251_, lean_object* v_text_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_251_, v_text_252_);
lean_dec_ref(v_s_251_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(lean_object* v_upperBound_254_, lean_object* v_line_255_, lean_object* v_s_256_, lean_object* v_a_257_, lean_object* v_b_258_){
_start:
{
uint8_t v___x_259_; 
v___x_259_ = lean_nat_dec_lt(v_a_257_, v_upperBound_254_);
if (v___x_259_ == 0)
{
lean_dec(v_a_257_);
return v_b_258_;
}
else
{
lean_object* v_endExclusive_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v_endExclusive_260_ = lean_ctor_get(v_line_255_, 1);
v___x_261_ = lean_unsigned_to_nat(1u);
v___x_262_ = lean_nat_add(v_b_258_, v___x_261_);
v___x_263_ = lean_nat_dec_le(v___x_262_, v_endExclusive_260_);
lean_dec(v___x_262_);
if (v___x_263_ == 0)
{
lean_dec(v_a_257_);
return v_b_258_;
}
else
{
lean_object* v_str_264_; lean_object* v_startInclusive_265_; lean_object* v___x_266_; uint32_t v___x_267_; uint32_t v___x_268_; uint8_t v___x_269_; 
v_str_264_ = lean_ctor_get(v_s_256_, 0);
v_startInclusive_265_ = lean_ctor_get(v_s_256_, 1);
v___x_266_ = lean_nat_add(v_startInclusive_265_, v_b_258_);
v___x_267_ = lean_string_utf8_get_fast(v_str_264_, v___x_266_);
v___x_268_ = 32;
v___x_269_ = lean_uint32_dec_eq(v___x_267_, v___x_268_);
if (v___x_269_ == 0)
{
lean_dec(v___x_266_);
lean_dec(v_a_257_);
return v_b_258_;
}
else
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
lean_dec(v_b_258_);
v___x_270_ = lean_string_utf8_next_fast(v_str_264_, v___x_266_);
lean_dec(v___x_266_);
v___x_271_ = lean_nat_sub(v___x_270_, v_startInclusive_265_);
v___x_272_ = lean_nat_add(v_a_257_, v___x_261_);
lean_dec(v_a_257_);
v_a_257_ = v___x_272_;
v_b_258_ = v___x_271_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg___boxed(lean_object* v_upperBound_274_, lean_object* v_line_275_, lean_object* v_s_276_, lean_object* v_a_277_, lean_object* v_b_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_upperBound_274_, v_line_275_, v_s_276_, v_a_277_, v_b_278_);
lean_dec_ref(v_s_276_);
lean_dec_ref(v_line_275_);
lean_dec(v_upperBound_274_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(lean_object* v_s_280_, lean_object* v_line_281_, lean_object* v_indent_282_){
_start:
{
lean_object* v_startInclusive_283_; lean_object* v_endExclusive_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v_startInclusive_283_ = lean_ctor_get(v_line_281_, 0);
lean_inc(v_startInclusive_283_);
v_endExclusive_284_ = lean_ctor_get(v_line_281_, 1);
lean_inc(v_endExclusive_284_);
v___x_285_ = lean_unsigned_to_nat(0u);
v___x_286_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_indent_282_, v_line_281_, v_s_280_, v___x_285_, v_startInclusive_283_);
lean_dec_ref(v_line_281_);
v___x_287_ = l_Lean_Markdown_subsliceClamped___redArg(v___x_286_, v_endExclusive_284_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent___boxed(lean_object* v_s_288_, lean_object* v_line_289_, lean_object* v_indent_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(v_s_288_, v_line_289_, v_indent_290_);
lean_dec(v_indent_290_);
lean_dec_ref(v_s_288_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0(lean_object* v_upperBound_292_, lean_object* v_line_293_, lean_object* v_s_294_, lean_object* v_inst_295_, lean_object* v_R_296_, lean_object* v_a_297_, lean_object* v_b_298_, lean_object* v_c_299_){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_upperBound_292_, v_line_293_, v_s_294_, v_a_297_, v_b_298_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___boxed(lean_object* v_upperBound_301_, lean_object* v_line_302_, lean_object* v_s_303_, lean_object* v_inst_304_, lean_object* v_R_305_, lean_object* v_a_306_, lean_object* v_b_307_, lean_object* v_c_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0(v_upperBound_301_, v_line_302_, v_s_303_, v_inst_304_, v_R_305_, v_a_306_, v_b_307_, v_c_308_);
lean_dec_ref(v_s_303_);
lean_dec_ref(v_line_302_);
lean_dec(v_upperBound_301_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(lean_object* v_s_310_, lean_object* v_text_311_, lean_object* v_p_312_, lean_object* v_lineStart_313_, lean_object* v_lines_314_){
_start:
{
lean_object* v___y_316_; lean_object* v_endExclusive_320_; lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
v_endExclusive_320_ = lean_ctor_get(v_text_311_, 1);
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = lean_nat_add(v_p_312_, v___x_321_);
v___x_323_ = lean_nat_dec_le(v___x_322_, v_endExclusive_320_);
lean_dec(v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_nat_add(v_lineStart_313_, v___x_321_);
v___x_325_ = lean_nat_dec_le(v___x_324_, v_p_312_);
lean_dec(v___x_324_);
if (v___x_325_ == 0)
{
lean_dec(v_lineStart_313_);
lean_dec(v_p_312_);
return v_lines_314_;
}
else
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = l_Lean_Markdown_subsliceClamped___redArg(v_lineStart_313_, v_p_312_);
v___x_327_ = lean_array_push(v_lines_314_, v___x_326_);
return v___x_327_;
}
}
else
{
lean_object* v_str_328_; lean_object* v_startInclusive_329_; lean_object* v___x_336_; uint32_t v_c_337_; uint32_t v___x_338_; uint8_t v___x_339_; 
v_str_328_ = lean_ctor_get(v_s_310_, 0);
v_startInclusive_329_ = lean_ctor_get(v_s_310_, 1);
v___x_336_ = lean_nat_add(v_startInclusive_329_, v_p_312_);
v_c_337_ = lean_string_utf8_get_fast(v_str_328_, v___x_336_);
v___x_338_ = 10;
v___x_339_ = lean_uint32_dec_eq(v_c_337_, v___x_338_);
if (v___x_339_ == 0)
{
uint32_t v___x_340_; uint8_t v___x_341_; 
v___x_340_ = 13;
v___x_341_ = lean_uint32_dec_eq(v_c_337_, v___x_340_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; 
lean_dec(v_p_312_);
v___x_342_ = lean_string_utf8_next_fast(v_str_328_, v___x_336_);
lean_dec(v___x_336_);
v___x_343_ = lean_nat_sub(v___x_342_, v_startInclusive_329_);
v_p_312_ = v___x_343_;
goto _start;
}
else
{
lean_dec(v___x_336_);
goto v___jp_330_;
}
}
else
{
lean_dec(v___x_336_);
goto v___jp_330_;
}
v___jp_330_:
{
lean_object* v___x_331_; 
v___x_331_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_310_, v_text_311_, v_p_312_);
if (lean_obj_tag(v___x_331_) == 0)
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_332_ = lean_nat_add(v_startInclusive_329_, v_p_312_);
v___x_333_ = lean_string_utf8_next_fast(v_str_328_, v___x_332_);
lean_dec(v___x_332_);
v___x_334_ = lean_nat_sub(v___x_333_, v_startInclusive_329_);
v___y_316_ = v___x_334_;
goto v___jp_315_;
}
else
{
lean_object* v_val_335_; 
v_val_335_ = lean_ctor_get(v___x_331_, 0);
lean_inc(v_val_335_);
lean_dec_ref_known(v___x_331_, 1);
v___y_316_ = v_val_335_;
goto v___jp_315_;
}
}
}
v___jp_315_:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = l_Lean_Markdown_subsliceClamped___redArg(v_lineStart_313_, v_p_312_);
v___x_318_ = lean_array_push(v_lines_314_, v___x_317_);
lean_inc(v___y_316_);
v_p_312_ = v___y_316_;
v_lineStart_313_ = v___y_316_;
v_lines_314_ = v___x_318_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go___boxed(lean_object* v_s_345_, lean_object* v_text_346_, lean_object* v_p_347_, lean_object* v_lineStart_348_, lean_object* v_lines_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(v_s_345_, v_text_346_, v_p_347_, v_lineStart_348_, v_lines_349_);
lean_dec_ref(v_text_346_);
lean_dec_ref(v_s_345_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(lean_object* v_s_353_, lean_object* v_text_354_){
_start:
{
lean_object* v_startInclusive_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_startInclusive_355_ = lean_ctor_get(v_text_354_, 0);
lean_inc_n(v_startInclusive_355_, 2);
v___x_356_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___closed__0));
v___x_357_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(v_s_353_, v_text_354_, v_startInclusive_355_, v_startInclusive_355_, v___x_356_);
lean_dec_ref(v_text_354_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___boxed(lean_object* v_s_358_, lean_object* v_text_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(v_s_358_, v_text_359_);
lean_dec_ref(v_s_358_);
return v_res_360_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(lean_object* v_x_361_, lean_object* v_x_362_){
_start:
{
if (lean_obj_tag(v_x_361_) == 0)
{
if (lean_obj_tag(v_x_362_) == 0)
{
uint8_t v___x_363_; 
v___x_363_ = 1;
return v___x_363_;
}
else
{
uint8_t v___x_364_; 
v___x_364_ = 0;
return v___x_364_;
}
}
else
{
if (lean_obj_tag(v_x_362_) == 0)
{
uint8_t v___x_365_; 
v___x_365_ = 0;
return v___x_365_;
}
else
{
lean_object* v_val_366_; lean_object* v_val_367_; uint32_t v___x_368_; uint32_t v___x_369_; uint8_t v___x_370_; 
v_val_366_ = lean_ctor_get(v_x_361_, 0);
v_val_367_ = lean_ctor_get(v_x_362_, 0);
v___x_368_ = lean_unbox_uint32(v_val_366_);
v___x_369_ = lean_unbox_uint32(v_val_367_);
v___x_370_ = lean_uint32_dec_eq(v___x_368_, v___x_369_);
return v___x_370_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0___boxed(lean_object* v_x_371_, lean_object* v_x_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v_x_371_, v_x_372_);
lean_dec(v_x_372_);
lean_dec(v_x_371_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_375_; lean_object* v___x_376_; 
v___x_375_ = 35;
v___x_376_ = lean_box_uint32(v___x_375_);
return v___x_376_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1;
v___x_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(lean_object* v_s_379_, lean_object* v_a_380_){
_start:
{
lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v_fst_386_; lean_object* v_snd_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_440_; 
v_fst_386_ = lean_ctor_get(v_a_380_, 0);
v_snd_387_ = lean_ctor_get(v_a_380_, 1);
v_isSharedCheck_440_ = !lean_is_exclusive(v_a_380_);
if (v_isSharedCheck_440_ == 0)
{
v___x_389_ = v_a_380_;
v_isShared_390_ = v_isSharedCheck_440_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_snd_387_);
lean_inc(v_fst_386_);
lean_dec(v_a_380_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_440_;
goto v_resetjp_388_;
}
v___jp_381_:
{
lean_object* v___x_384_; 
v___x_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_384_, 0, v___y_383_);
lean_ctor_set(v___x_384_, 1, v___y_382_);
v_a_380_ = v___x_384_;
goto _start;
}
v_resetjp_388_:
{
lean_object* v_pos_396_; lean_object* v_stop_397_; lean_object* v_col_398_; lean_object* v___y_400_; lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v___x_428_; 
v_pos_396_ = lean_ctor_get(v_fst_386_, 0);
v_stop_397_ = lean_ctor_get(v_fst_386_, 1);
v_col_398_ = lean_ctor_get(v_fst_386_, 2);
v___x_426_ = lean_unsigned_to_nat(1u);
v___x_427_ = lean_nat_add(v_pos_396_, v___x_426_);
v___x_428_ = lean_nat_dec_le(v___x_427_, v_stop_397_);
lean_dec(v___x_427_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; 
v___x_429_ = lean_box(0);
v___y_400_ = v___x_429_;
goto v___jp_399_;
}
else
{
lean_object* v_str_430_; lean_object* v_startInclusive_431_; lean_object* v_endExclusive_432_; lean_object* v___x_433_; uint8_t v_decide_434_; 
v_str_430_ = lean_ctor_get(v_s_379_, 0);
v_startInclusive_431_ = lean_ctor_get(v_s_379_, 1);
v_endExclusive_432_ = lean_ctor_get(v_s_379_, 2);
v___x_433_ = lean_nat_sub(v_endExclusive_432_, v_startInclusive_431_);
v_decide_434_ = lean_nat_dec_eq(v_pos_396_, v___x_433_);
lean_dec(v___x_433_);
if (v_decide_434_ == 0)
{
lean_object* v___x_435_; uint32_t v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_435_ = lean_nat_add(v_startInclusive_431_, v_pos_396_);
v___x_436_ = lean_string_utf8_get_fast(v_str_430_, v___x_435_);
lean_dec(v___x_435_);
v___x_437_ = lean_box_uint32(v___x_436_);
v___x_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
v___y_400_ = v___x_438_;
goto v___jp_399_;
}
else
{
lean_object* v___x_439_; 
v___x_439_ = lean_box(0);
v___y_400_ = v___x_439_;
goto v___jp_399_;
}
}
v___jp_391_:
{
lean_object* v___x_393_; 
if (v_isShared_390_ == 0)
{
v___x_393_ = v___x_389_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_fst_386_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_snd_387_);
v___x_393_ = v_reuseFailAlloc_395_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_394_; 
v___x_394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_394_, 0, v___x_393_);
return v___x_394_;
}
}
v___jp_399_:
{
lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_401_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0);
v___x_402_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_400_, v___x_401_);
lean_dec(v___y_400_);
if (v___x_402_ == 0)
{
goto v___jp_391_;
}
else
{
lean_object* v___x_403_; uint8_t v___x_404_; 
v___x_403_ = lean_unsigned_to_nat(7u);
v___x_404_ = lean_nat_dec_lt(v_snd_387_, v___x_403_);
if (v___x_404_ == 0)
{
goto v___jp_391_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
lean_del_object(v___x_389_);
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = lean_nat_add(v_snd_387_, v___x_405_);
lean_dec(v_snd_387_);
v___x_407_ = lean_nat_add(v_pos_396_, v___x_405_);
v___x_408_ = lean_nat_dec_le(v___x_407_, v_stop_397_);
lean_dec(v___x_407_);
if (v___x_408_ == 0)
{
v___y_382_ = v___x_406_;
v___y_383_ = v_fst_386_;
goto v___jp_381_;
}
else
{
lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_422_; 
lean_inc(v_col_398_);
lean_inc(v_stop_397_);
lean_inc(v_pos_396_);
v_isSharedCheck_422_ = !lean_is_exclusive(v_fst_386_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; lean_object* v_unused_424_; lean_object* v_unused_425_; 
v_unused_423_ = lean_ctor_get(v_fst_386_, 2);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_fst_386_, 1);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v_fst_386_, 0);
lean_dec(v_unused_425_);
v___x_410_ = v_fst_386_;
v_isShared_411_ = v_isSharedCheck_422_;
goto v_resetjp_409_;
}
else
{
lean_dec(v_fst_386_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_422_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_str_412_; lean_object* v_startInclusive_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; lean_object* v___x_420_; 
v_str_412_ = lean_ctor_get(v_s_379_, 0);
v_startInclusive_413_ = lean_ctor_get(v_s_379_, 1);
v___x_414_ = lean_nat_add(v_startInclusive_413_, v_pos_396_);
lean_dec(v_pos_396_);
v___x_415_ = lean_string_utf8_next_fast(v_str_412_, v___x_414_);
lean_dec(v___x_414_);
v___x_416_ = lean_nat_sub(v___x_415_, v_startInclusive_413_);
v___x_417_ = lean_nat_add(v_col_398_, v___x_405_);
lean_dec(v_col_398_);
v___x_418_ = 0;
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 2, v___x_417_);
lean_ctor_set(v___x_410_, 0, v___x_416_);
v___x_420_ = v___x_410_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v_stop_397_);
lean_ctor_set(v_reuseFailAlloc_421_, 2, v___x_417_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_ctor_set_uint8(v___x_420_, sizeof(void*)*3, v___x_418_);
v___y_382_ = v___x_406_;
v___y_383_ = v___x_420_;
goto v___jp_381_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___boxed(lean_object* v_s_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_441_, v_a_442_);
lean_dec_ref(v_s_441_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(lean_object* v___x_444_, lean_object* v_s_445_, lean_object* v_a_446_){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_447_ = lean_unsigned_to_nat(1u);
v___x_448_ = lean_nat_add(v___x_444_, v___x_447_);
v___x_449_ = lean_nat_dec_le(v___x_448_, v_a_446_);
lean_dec(v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; 
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v_a_446_);
return v___x_450_;
}
else
{
lean_object* v___x_451_; 
v___x_451_ = l_String_Slice_Pos_prev_x3f(v_s_445_, v_a_446_);
if (lean_obj_tag(v___x_451_) == 0)
{
lean_object* v___x_452_; 
v___x_452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_452_, 0, v_a_446_);
return v___x_452_;
}
else
{
lean_object* v_val_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_475_; 
v_val_453_ = lean_ctor_get(v___x_451_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_451_);
if (v_isSharedCheck_475_ == 0)
{
v___x_455_ = v___x_451_;
v_isShared_456_ = v_isSharedCheck_475_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_val_453_);
lean_dec(v___x_451_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_475_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___y_458_; lean_object* v_str_465_; lean_object* v_startInclusive_466_; lean_object* v_endExclusive_467_; lean_object* v___x_468_; uint8_t v_decide_469_; 
v_str_465_ = lean_ctor_get(v_s_445_, 0);
v_startInclusive_466_ = lean_ctor_get(v_s_445_, 1);
v_endExclusive_467_ = lean_ctor_get(v_s_445_, 2);
v___x_468_ = lean_nat_sub(v_endExclusive_467_, v_startInclusive_466_);
v_decide_469_ = lean_nat_dec_eq(v_val_453_, v___x_468_);
lean_dec(v___x_468_);
if (v_decide_469_ == 0)
{
lean_object* v___x_470_; uint32_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_470_ = lean_nat_add(v_startInclusive_466_, v_val_453_);
v___x_471_ = lean_string_utf8_get_fast(v_str_465_, v___x_470_);
lean_dec(v___x_470_);
v___x_472_ = lean_box_uint32(v___x_471_);
v___x_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
v___y_458_ = v___x_473_;
goto v___jp_457_;
}
else
{
lean_object* v___x_474_; 
v___x_474_ = lean_box(0);
v___y_458_ = v___x_474_;
goto v___jp_457_;
}
v___jp_457_:
{
lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_459_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0);
v___x_460_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_458_, v___x_459_);
lean_dec(v___y_458_);
if (v___x_460_ == 0)
{
lean_object* v___x_462_; 
lean_dec(v_val_453_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v_a_446_);
v___x_462_ = v___x_455_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_a_446_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
else
{
lean_del_object(v___x_455_);
lean_dec(v_a_446_);
v_a_446_ = v_val_453_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg___boxed(lean_object* v___x_476_, lean_object* v_s_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v___x_476_, v_s_477_, v_a_478_);
lean_dec_ref(v_s_477_);
lean_dec(v___x_476_);
return v_res_479_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_480_; lean_object* v___x_481_; 
v___x_480_ = 32;
v___x_481_ = lean_box_uint32(v___x_480_);
return v___x_481_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0(void){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1;
v___x_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
return v___x_483_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_484_; lean_object* v___x_485_; 
v___x_484_ = 9;
v___x_485_ = lean_box_uint32(v___x_484_);
return v___x_485_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1;
v___x_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(lean_object* v_s_488_, lean_object* v_line_489_){
_start:
{
lean_object* v_after_490_; lean_object* v_indent_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_606_; 
v_after_490_ = lean_ctor_get(v_line_489_, 0);
v_indent_491_ = lean_ctor_get(v_line_489_, 1);
v_isSharedCheck_606_ = !lean_is_exclusive(v_line_489_);
if (v_isSharedCheck_606_ == 0)
{
v___x_493_ = v_line_489_;
v_isShared_494_ = v_isSharedCheck_606_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_indent_491_);
lean_inc(v_after_490_);
lean_dec(v_line_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_606_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_495_ = lean_unsigned_to_nat(3u);
v___x_496_ = lean_nat_dec_le(v_indent_491_, v___x_495_);
lean_dec(v_indent_491_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; 
lean_del_object(v___x_493_);
lean_dec_ref(v_after_490_);
v___x_497_ = lean_box(0);
return v___x_497_;
}
else
{
lean_object* v_pos_498_; lean_object* v___x_499_; lean_object* v___x_501_; 
v_pos_498_ = lean_ctor_get(v_after_490_, 0);
lean_inc(v_pos_498_);
v___x_499_ = lean_unsigned_to_nat(0u);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v___x_499_);
v___x_501_ = v___x_493_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v_after_490_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v___x_499_);
v___x_501_ = v_reuseFailAlloc_605_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
lean_object* v___x_502_; 
v___x_502_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_488_, v___x_501_);
if (lean_obj_tag(v___x_502_) == 0)
{
lean_object* v___x_503_; 
lean_dec(v_pos_498_);
v___x_503_ = lean_box(0);
return v___x_503_;
}
else
{
lean_object* v_val_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_604_; 
v_val_504_ = lean_ctor_get(v___x_502_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_604_ == 0)
{
v___x_506_ = v___x_502_;
v_isShared_507_ = v_isSharedCheck_604_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_val_504_);
lean_dec(v___x_502_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_604_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v_fst_508_; lean_object* v_snd_509_; lean_object* v___y_511_; lean_object* v_content_512_; lean_object* v_closeHashes_x3f_513_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; uint8_t v___x_539_; 
v_fst_508_ = lean_ctor_get(v_val_504_, 0);
lean_inc(v_fst_508_);
v_snd_509_ = lean_ctor_get(v_val_504_, 1);
lean_inc(v_snd_509_);
lean_dec(v_val_504_);
v___x_539_ = lean_nat_dec_lt(v___x_499_, v_snd_509_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; 
lean_dec(v_snd_509_);
lean_dec(v_fst_508_);
lean_del_object(v___x_506_);
lean_dec(v_pos_498_);
v___x_540_ = lean_box(0);
return v___x_540_;
}
else
{
lean_object* v___x_541_; uint8_t v___x_542_; 
v___x_541_ = lean_unsigned_to_nat(6u);
v___x_542_ = lean_nat_dec_le(v_snd_509_, v___x_541_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; 
lean_dec(v_snd_509_);
lean_dec(v_fst_508_);
lean_del_object(v___x_506_);
lean_dec(v_pos_498_);
v___x_543_ = lean_box(0);
return v___x_543_;
}
else
{
lean_object* v_pos_544_; lean_object* v_stop_545_; lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v_pos_544_ = lean_ctor_get(v_fst_508_, 0);
lean_inc(v_pos_544_);
v_stop_545_ = lean_ctor_get(v_fst_508_, 1);
v___x_589_ = lean_unsigned_to_nat(1u);
v___x_590_ = lean_nat_add(v_pos_544_, v___x_589_);
v___x_591_ = lean_nat_dec_le(v___x_590_, v_stop_545_);
lean_dec(v___x_590_);
if (v___x_591_ == 0)
{
goto v___jp_546_;
}
else
{
lean_object* v_str_592_; lean_object* v_startInclusive_593_; lean_object* v_endExclusive_594_; lean_object* v___x_595_; uint8_t v_decide_596_; 
v_str_592_ = lean_ctor_get(v_s_488_, 0);
v_startInclusive_593_ = lean_ctor_get(v_s_488_, 1);
v_endExclusive_594_ = lean_ctor_get(v_s_488_, 2);
v___x_595_ = lean_nat_sub(v_endExclusive_594_, v_startInclusive_593_);
v_decide_596_ = lean_nat_dec_eq(v_pos_544_, v___x_595_);
lean_dec(v___x_595_);
if (v_decide_596_ == 0)
{
lean_object* v___x_597_; uint32_t v___x_598_; uint32_t v___x_599_; uint8_t v___x_600_; 
v___x_597_ = lean_nat_add(v_startInclusive_593_, v_pos_544_);
v___x_598_ = lean_string_utf8_get_fast(v_str_592_, v___x_597_);
lean_dec(v___x_597_);
v___x_599_ = 32;
v___x_600_ = lean_uint32_dec_eq(v___x_598_, v___x_599_);
if (v___x_600_ == 0)
{
uint32_t v___x_601_; uint8_t v___x_602_; 
v___x_601_ = 9;
v___x_602_ = lean_uint32_dec_eq(v___x_598_, v___x_601_);
if (v___x_602_ == 0)
{
lean_object* v___x_603_; 
lean_dec(v_pos_544_);
lean_dec(v_snd_509_);
lean_dec(v_fst_508_);
lean_del_object(v___x_506_);
lean_dec(v_pos_498_);
v___x_603_ = lean_box(0);
return v___x_603_;
}
else
{
goto v___jp_546_;
}
}
else
{
goto v___jp_546_;
}
}
else
{
goto v___jp_546_;
}
}
v___jp_546_:
{
lean_object* v___x_547_; lean_object* v_fst_548_; lean_object* v_pos_549_; lean_object* v_stop_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v_endExclusive_553_; lean_object* v___x_554_; 
v___x_547_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_488_, v_fst_508_);
v_fst_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_fst_548_);
lean_dec_ref(v___x_547_);
v_pos_549_ = lean_ctor_get(v_fst_548_, 0);
lean_inc_n(v_pos_549_, 2);
v_stop_550_ = lean_ctor_get(v_fst_548_, 1);
lean_inc(v_stop_550_);
lean_dec(v_fst_548_);
v___x_551_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_549_, v_stop_550_);
v___x_552_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_488_, v___x_551_);
v_endExclusive_553_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_endExclusive_553_);
v___x_554_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v_pos_549_, v_s_488_, v_endExclusive_553_);
if (lean_obj_tag(v___x_554_) == 0)
{
lean_object* v___x_555_; 
lean_dec_ref(v___x_552_);
lean_dec(v_pos_549_);
lean_dec(v_pos_544_);
lean_dec(v_snd_509_);
lean_del_object(v___x_506_);
lean_dec(v_pos_498_);
v___x_555_ = lean_box(0);
return v___x_555_;
}
else
{
lean_object* v_val_556_; lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_588_; 
v_val_556_ = lean_ctor_get(v___x_554_, 0);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_588_ == 0)
{
v___x_558_ = v___x_554_;
v_isShared_559_ = v_isSharedCheck_588_;
goto v_resetjp_557_;
}
else
{
lean_inc(v_val_556_);
lean_dec(v___x_554_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_588_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_560_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_498_, v_pos_544_);
v___x_561_ = lean_box(0);
v___x_562_ = lean_unsigned_to_nat(1u);
v___x_563_ = lean_nat_add(v_val_556_, v___x_562_);
v___x_564_ = lean_nat_dec_le(v___x_563_, v_endExclusive_553_);
lean_dec(v___x_563_);
if (v___x_564_ == 0)
{
lean_del_object(v___x_558_);
lean_dec(v_val_556_);
lean_dec(v_pos_549_);
v___y_511_ = v___x_560_;
v_content_512_ = v___x_552_;
v_closeHashes_x3f_513_ = v___x_561_;
goto v___jp_510_;
}
else
{
uint8_t v_decide_565_; 
v_decide_565_ = lean_nat_dec_eq(v_val_556_, v_pos_549_);
if (v_decide_565_ == 0)
{
lean_object* v___x_566_; 
lean_del_object(v___x_558_);
v___x_566_ = l_String_Slice_Pos_prev_x3f(v_s_488_, v_val_556_);
if (lean_obj_tag(v___x_566_) == 1)
{
lean_object* v_val_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_582_; 
lean_inc(v_endExclusive_553_);
v_val_567_ = lean_ctor_get(v___x_566_, 0);
v_isSharedCheck_582_ = !lean_is_exclusive(v___x_566_);
if (v_isSharedCheck_582_ == 0)
{
v___x_569_ = v___x_566_;
v_isShared_570_ = v_isSharedCheck_582_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_val_567_);
lean_dec(v___x_566_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_582_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v_str_571_; lean_object* v_startInclusive_572_; lean_object* v_endExclusive_573_; lean_object* v___x_574_; uint8_t v_decide_575_; 
v_str_571_ = lean_ctor_get(v_s_488_, 0);
v_startInclusive_572_ = lean_ctor_get(v_s_488_, 1);
v_endExclusive_573_ = lean_ctor_get(v_s_488_, 2);
v___x_574_ = lean_nat_sub(v_endExclusive_573_, v_startInclusive_572_);
v_decide_575_ = lean_nat_dec_eq(v_val_567_, v___x_574_);
lean_dec(v___x_574_);
if (v_decide_575_ == 0)
{
lean_object* v___x_576_; uint32_t v___x_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
v___x_576_ = lean_nat_add(v_startInclusive_572_, v_val_567_);
lean_dec(v_val_567_);
v___x_577_ = lean_string_utf8_get_fast(v_str_571_, v___x_576_);
lean_dec(v___x_576_);
v___x_578_ = lean_box_uint32(v___x_577_);
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 0, v___x_578_);
v___x_580_ = v___x_569_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_578_);
v___x_580_ = v_reuseFailAlloc_581_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
v___y_528_ = v_endExclusive_553_;
v___y_529_ = v_pos_549_;
v___y_530_ = v___x_560_;
v___y_531_ = v_val_556_;
v___y_532_ = v___x_552_;
v___y_533_ = v___x_561_;
v___y_534_ = v___x_580_;
goto v___jp_527_;
}
}
else
{
lean_del_object(v___x_569_);
lean_dec(v_val_567_);
v___y_528_ = v_endExclusive_553_;
v___y_529_ = v_pos_549_;
v___y_530_ = v___x_560_;
v___y_531_ = v_val_556_;
v___y_532_ = v___x_552_;
v___y_533_ = v___x_561_;
v___y_534_ = v___x_561_;
goto v___jp_527_;
}
}
}
else
{
lean_dec(v___x_566_);
lean_dec(v_val_556_);
lean_dec(v_pos_549_);
v___y_511_ = v___x_560_;
v_content_512_ = v___x_552_;
v_closeHashes_x3f_513_ = v___x_561_;
goto v___jp_510_;
}
}
else
{
lean_object* v___x_583_; lean_object* v___x_585_; 
lean_inc(v_endExclusive_553_);
lean_dec_ref(v___x_552_);
lean_inc(v_val_556_);
v___x_583_ = l_Lean_Markdown_subsliceClamped___redArg(v_val_556_, v_endExclusive_553_);
if (v_isShared_559_ == 0)
{
lean_ctor_set(v___x_558_, 0, v___x_583_);
v___x_585_ = v___x_558_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___x_583_);
v___x_585_ = v_reuseFailAlloc_587_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; 
v___x_586_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_549_, v_val_556_);
v___y_511_ = v___x_560_;
v_content_512_ = v___x_586_;
v_closeHashes_x3f_513_ = v___x_585_;
goto v___jp_510_;
}
}
}
}
}
}
}
}
v___jp_510_:
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_514_, 0, v_snd_509_);
lean_ctor_set(v___x_514_, 1, v___y_511_);
lean_ctor_set(v___x_514_, 2, v_content_512_);
lean_ctor_set(v___x_514_, 3, v_closeHashes_x3f_513_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v___x_514_);
v___x_516_ = v___x_506_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
v___jp_518_:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
lean_inc(v___y_522_);
v___x_523_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_522_, v___y_519_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
v___x_525_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_521_, v___y_522_);
v___x_526_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_488_, v___x_525_);
v___y_511_ = v___y_520_;
v_content_512_ = v___x_526_;
v_closeHashes_x3f_513_ = v___x_524_;
goto v___jp_510_;
}
v___jp_527_:
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0);
v___x_536_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_534_, v___x_535_);
if (v___x_536_ == 0)
{
lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_537_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1);
v___x_538_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_534_, v___x_537_);
lean_dec(v___y_534_);
if (v___x_538_ == 0)
{
lean_dec(v___y_531_);
lean_dec(v___y_529_);
lean_dec(v___y_528_);
v___y_511_ = v___y_530_;
v_content_512_ = v___y_532_;
v_closeHashes_x3f_513_ = v___y_533_;
goto v___jp_510_;
}
else
{
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
v___y_519_ = v___y_528_;
v___y_520_ = v___y_530_;
v___y_521_ = v___y_529_;
v___y_522_ = v___y_531_;
goto v___jp_518_;
}
}
else
{
lean_dec(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
v___y_519_ = v___y_528_;
v___y_520_ = v___y_530_;
v___y_521_ = v___y_529_;
v___y_522_ = v___y_531_;
goto v___jp_518_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___boxed(lean_object* v_s_607_, lean_object* v_line_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_607_, v_line_608_);
lean_dec_ref(v_s_607_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1(lean_object* v_s_610_, lean_object* v_inst_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_610_, v_a_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___boxed(lean_object* v_s_614_, lean_object* v_inst_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1(v_s_614_, v_inst_615_, v_a_616_);
lean_dec_ref(v_s_614_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2(lean_object* v___x_618_, lean_object* v_s_619_, lean_object* v_inst_620_, lean_object* v_a_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v___x_618_, v_s_619_, v_a_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___boxed(lean_object* v___x_623_, lean_object* v_s_624_, lean_object* v_inst_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2(v___x_623_, v_s_624_, v_inst_625_, v_a_626_);
lean_dec_ref(v_s_624_);
lean_dec(v___x_623_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg(lean_object* v_x_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = lean_obj_tag_nat(v_x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg___boxed(lean_object* v_x_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg(v_x_630_);
lean_dec(v_x_630_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl(lean_object* v_s_632_, lean_object* v_x_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = lean_obj_tag_nat(v_x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___boxed(lean_object* v_s_635_, lean_object* v_x_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl(v_s_635_, v_x_636_);
lean_dec(v_x_636_);
lean_dec_ref(v_s_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(lean_object* v_t_638_, lean_object* v_k_639_){
_start:
{
if (lean_obj_tag(v_t_638_) == 1)
{
lean_object* v_pos_640_; lean_object* v___x_641_; 
v_pos_640_ = lean_ctor_get(v_t_638_, 0);
lean_inc(v_pos_640_);
lean_dec_ref_known(v_t_638_, 1);
v___x_641_ = lean_apply_1(v_k_639_, v_pos_640_);
return v___x_641_;
}
else
{
lean_dec(v_t_638_);
return v_k_639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim(lean_object* v_s_642_, lean_object* v_motive_643_, lean_object* v_ctorIdx_644_, lean_object* v_t_645_, lean_object* v_h_646_, lean_object* v_k_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_645_, v_k_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___boxed(lean_object* v_s_649_, lean_object* v_motive_650_, lean_object* v_ctorIdx_651_, lean_object* v_t_652_, lean_object* v_h_653_, lean_object* v_k_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim(v_s_649_, v_motive_650_, v_ctorIdx_651_, v_t_652_, v_h_653_, v_k_654_);
lean_dec(v_ctorIdx_651_);
lean_dec_ref(v_s_649_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___redArg(lean_object* v_t_656_, lean_object* v_isBreak_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_656_, v_isBreak_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim(lean_object* v_s_659_, lean_object* v_motive_660_, lean_object* v_t_661_, lean_object* v_h_662_, lean_object* v_isBreak_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_661_, v_isBreak_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___boxed(lean_object* v_s_665_, lean_object* v_motive_666_, lean_object* v_t_667_, lean_object* v_h_668_, lean_object* v_isBreak_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim(v_s_665_, v_motive_666_, v_t_667_, v_h_668_, v_isBreak_669_);
lean_dec_ref(v_s_665_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___redArg(lean_object* v_t_671_, lean_object* v_failsAt_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_671_, v_failsAt_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim(lean_object* v_s_674_, lean_object* v_motive_675_, lean_object* v_t_676_, lean_object* v_h_677_, lean_object* v_failsAt_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_676_, v_failsAt_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___boxed(lean_object* v_s_680_, lean_object* v_motive_681_, lean_object* v_t_682_, lean_object* v_h_683_, lean_object* v_failsAt_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim(v_s_680_, v_motive_681_, v_t_682_, v_h_683_, v_failsAt_684_);
lean_dec_ref(v_s_680_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___redArg(lean_object* v_t_686_, lean_object* v_notCandidate_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_686_, v_notCandidate_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim(lean_object* v_s_689_, lean_object* v_motive_690_, lean_object* v_t_691_, lean_object* v_h_692_, lean_object* v_notCandidate_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_691_, v_notCandidate_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___boxed(lean_object* v_s_695_, lean_object* v_motive_696_, lean_object* v_t_697_, lean_object* v_h_698_, lean_object* v_notCandidate_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim(v_s_695_, v_motive_696_, v_t_697_, v_h_698_, v_notCandidate_699_);
lean_dec_ref(v_s_695_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(lean_object* v_s_701_, uint32_t v___x_702_, uint8_t v___y_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_snd_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_770_; 
v_snd_705_ = lean_ctor_get(v_a_704_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v_a_704_);
if (v_isSharedCheck_770_ == 0)
{
lean_object* v_unused_771_; 
v_unused_771_ = lean_ctor_get(v_a_704_, 0);
lean_dec(v_unused_771_);
v___x_707_ = v_a_704_;
v_isShared_708_ = v_isSharedCheck_770_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_snd_705_);
lean_dec(v_a_704_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_770_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v_fst_709_; lean_object* v_snd_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_769_; 
v_fst_709_ = lean_ctor_get(v_snd_705_, 0);
v_snd_710_ = lean_ctor_get(v_snd_705_, 1);
v_isSharedCheck_769_ = !lean_is_exclusive(v_snd_705_);
if (v_isSharedCheck_769_ == 0)
{
v___x_712_ = v_snd_705_;
v_isShared_713_ = v_isSharedCheck_769_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_snd_710_);
lean_inc(v_fst_709_);
lean_dec(v_snd_705_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_769_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v_pos_714_; lean_object* v_stop_715_; lean_object* v_col_716_; lean_object* v___x_717_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v_pos_714_ = lean_ctor_get(v_fst_709_, 0);
v_stop_715_ = lean_ctor_get(v_fst_709_, 1);
v_col_716_ = lean_ctor_get(v_fst_709_, 2);
v___x_717_ = lean_box(0);
v___x_725_ = lean_unsigned_to_nat(1u);
v___x_726_ = lean_nat_add(v_pos_714_, v___x_725_);
v___x_727_ = lean_nat_dec_le(v___x_726_, v_stop_715_);
lean_dec(v___x_726_);
if (v___x_727_ == 0)
{
goto v___jp_718_;
}
else
{
lean_object* v_str_728_; lean_object* v_startInclusive_729_; lean_object* v_endExclusive_730_; lean_object* v___x_731_; uint8_t v_decide_732_; 
v_str_728_ = lean_ctor_get(v_s_701_, 0);
v_startInclusive_729_ = lean_ctor_get(v_s_701_, 1);
v_endExclusive_730_ = lean_ctor_get(v_s_701_, 2);
v___x_731_ = lean_nat_sub(v_endExclusive_730_, v_startInclusive_729_);
v_decide_732_ = lean_nat_dec_eq(v_pos_714_, v___x_731_);
lean_dec(v___x_731_);
if (v_decide_732_ == 0)
{
lean_object* v___x_733_; uint32_t v___x_734_; uint8_t v___x_735_; 
lean_del_object(v___x_712_);
lean_del_object(v___x_707_);
v___x_733_ = lean_nat_add(v_startInclusive_729_, v_pos_714_);
v___x_734_ = lean_string_utf8_get_fast(v_str_728_, v___x_733_);
v___x_735_ = lean_uint32_dec_eq(v___x_734_, v___x_702_);
if (v___x_735_ == 0)
{
uint32_t v___x_744_; uint8_t v___x_745_; 
v___x_744_ = 32;
v___x_745_ = lean_uint32_dec_eq(v___x_734_, v___x_744_);
if (v___x_745_ == 0)
{
uint32_t v___x_746_; uint8_t v___x_747_; 
v___x_746_ = 9;
v___x_747_ = lean_uint32_dec_eq(v___x_734_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
lean_dec(v___x_733_);
lean_inc(v_pos_714_);
v___x_748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_748_, 0, v_pos_714_);
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v_fst_709_);
lean_ctor_set(v___x_750_, 1, v_snd_710_);
v___x_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_751_, 0, v___x_749_);
lean_ctor_set(v___x_751_, 1, v___x_750_);
return v___x_751_;
}
else
{
lean_inc(v_col_716_);
lean_inc(v_stop_715_);
lean_dec(v_fst_709_);
goto v___jp_736_;
}
}
else
{
lean_inc(v_col_716_);
lean_inc(v_stop_715_);
lean_dec(v_fst_709_);
goto v___jp_736_;
}
}
else
{
lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_765_; 
lean_inc(v_col_716_);
lean_inc(v_stop_715_);
v_isSharedCheck_765_ = !lean_is_exclusive(v_fst_709_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_766_ = lean_ctor_get(v_fst_709_, 2);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_fst_709_, 1);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_fst_709_, 0);
lean_dec(v_unused_768_);
v___x_753_ = v_fst_709_;
v_isShared_754_ = v_isSharedCheck_765_;
goto v_resetjp_752_;
}
else
{
lean_dec(v_fst_709_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_765_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
v___x_755_ = lean_nat_add(v_snd_710_, v___x_725_);
lean_dec(v_snd_710_);
v___x_756_ = lean_string_utf8_next_fast(v_str_728_, v___x_733_);
lean_dec(v___x_733_);
v___x_757_ = lean_nat_sub(v___x_756_, v_startInclusive_729_);
v___x_758_ = lean_nat_add(v_col_716_, v___x_725_);
lean_dec(v_col_716_);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 2, v___x_758_);
lean_ctor_set(v___x_753_, 0, v___x_757_);
v___x_760_ = v___x_753_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_stop_715_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v___x_758_);
v___x_760_ = v_reuseFailAlloc_764_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_761_; lean_object* v___x_762_; 
lean_ctor_set_uint8(v___x_760_, sizeof(void*)*3, v___y_703_);
v___x_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_761_, 0, v___x_760_);
lean_ctor_set(v___x_761_, 1, v___x_755_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_717_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v_a_704_ = v___x_762_;
goto _start;
}
}
}
v___jp_736_:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_737_ = lean_string_utf8_next_fast(v_str_728_, v___x_733_);
lean_dec(v___x_733_);
v___x_738_ = lean_nat_sub(v___x_737_, v_startInclusive_729_);
v___x_739_ = lean_nat_add(v_col_716_, v___x_725_);
lean_dec(v_col_716_);
v___x_740_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_740_, 0, v___x_738_);
lean_ctor_set(v___x_740_, 1, v_stop_715_);
lean_ctor_set(v___x_740_, 2, v___x_739_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3, v___x_735_);
v___x_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_741_, 0, v___x_740_);
lean_ctor_set(v___x_741_, 1, v_snd_710_);
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_717_);
lean_ctor_set(v___x_742_, 1, v___x_741_);
v_a_704_ = v___x_742_;
goto _start;
}
}
else
{
goto v___jp_718_;
}
}
v___jp_718_:
{
lean_object* v___x_720_; 
if (v_isShared_713_ == 0)
{
v___x_720_ = v___x_712_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_fst_709_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_snd_710_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v___x_720_);
lean_ctor_set(v___x_707_, 0, v___x_717_);
v___x_722_ = v___x_707_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v___x_720_);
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
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg___boxed(lean_object* v_s_772_, lean_object* v___x_773_, lean_object* v___y_774_, lean_object* v_a_775_){
_start:
{
uint32_t v___x_2788__boxed_776_; uint8_t v___y_2789__boxed_777_; lean_object* v_res_778_; 
v___x_2788__boxed_776_ = lean_unbox_uint32(v___x_773_);
lean_dec(v___x_773_);
v___y_2789__boxed_777_ = lean_unbox(v___y_774_);
v_res_778_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_772_, v___x_2788__boxed_776_, v___y_2789__boxed_777_, v_a_775_);
lean_dec_ref(v_s_772_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(lean_object* v_s_779_, lean_object* v_line_780_){
_start:
{
lean_object* v_after_781_; lean_object* v_indent_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_829_; 
v_after_781_ = lean_ctor_get(v_line_780_, 0);
v_indent_782_ = lean_ctor_get(v_line_780_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_line_780_);
if (v_isSharedCheck_829_ == 0)
{
v___x_784_ = v_line_780_;
v_isShared_785_ = v_isSharedCheck_829_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_indent_782_);
lean_inc(v_after_781_);
lean_dec(v_line_780_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_829_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_786_ = lean_unsigned_to_nat(4u);
v___x_787_ = lean_nat_dec_le(v___x_786_, v_indent_782_);
lean_dec(v_indent_782_);
if (v___x_787_ == 0)
{
lean_object* v_pos_788_; lean_object* v_stop_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v_pos_788_ = lean_ctor_get(v_after_781_, 0);
v_stop_789_ = lean_ctor_get(v_after_781_, 1);
v___x_790_ = lean_unsigned_to_nat(1u);
v___x_791_ = lean_nat_add(v_pos_788_, v___x_790_);
v___x_792_ = lean_nat_dec_le(v___x_791_, v_stop_789_);
lean_dec(v___x_791_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_del_object(v___x_784_);
lean_dec_ref(v_after_781_);
v___x_793_ = lean_box(2);
return v___x_793_;
}
else
{
lean_object* v_str_794_; lean_object* v_startInclusive_795_; lean_object* v_endExclusive_796_; lean_object* v___x_797_; uint8_t v_decide_798_; 
v_str_794_ = lean_ctor_get(v_s_779_, 0);
v_startInclusive_795_ = lean_ctor_get(v_s_779_, 1);
v_endExclusive_796_ = lean_ctor_get(v_s_779_, 2);
v___x_797_ = lean_nat_sub(v_endExclusive_796_, v_startInclusive_795_);
v_decide_798_ = lean_nat_dec_eq(v_pos_788_, v___x_797_);
lean_dec(v___x_797_);
if (v_decide_798_ == 0)
{
lean_object* v___x_799_; lean_object* v___x_800_; uint32_t v___x_801_; uint8_t v___y_803_; uint32_t v___x_820_; uint8_t v___x_821_; 
v___x_799_ = lean_unsigned_to_nat(3u);
v___x_800_ = lean_nat_add(v_startInclusive_795_, v_pos_788_);
v___x_801_ = lean_string_utf8_get_fast(v_str_794_, v___x_800_);
lean_dec(v___x_800_);
v___x_820_ = 42;
v___x_821_ = lean_uint32_dec_eq(v___x_801_, v___x_820_);
if (v___x_821_ == 0)
{
uint32_t v___x_822_; uint8_t v___x_823_; 
v___x_822_ = 45;
v___x_823_ = lean_uint32_dec_eq(v___x_801_, v___x_822_);
if (v___x_823_ == 0)
{
uint32_t v___x_824_; uint8_t v___x_825_; 
v___x_824_ = 95;
v___x_825_ = lean_uint32_dec_eq(v___x_801_, v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; 
lean_del_object(v___x_784_);
lean_dec_ref(v_after_781_);
v___x_826_ = lean_box(2);
return v___x_826_;
}
else
{
v___y_803_ = v___x_787_;
goto v___jp_802_;
}
}
else
{
v___y_803_ = v___x_787_;
goto v___jp_802_;
}
}
else
{
v___y_803_ = v___x_787_;
goto v___jp_802_;
}
v___jp_802_:
{
lean_object* v_markerCount_804_; lean_object* v___x_805_; lean_object* v___x_807_; 
v_markerCount_804_ = lean_unsigned_to_nat(0u);
v___x_805_ = lean_box(0);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 1, v_markerCount_804_);
v___x_807_ = v___x_784_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_after_781_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_markerCount_804_);
v___x_807_ = v_reuseFailAlloc_819_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v_fst_810_; 
v___x_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_805_);
lean_ctor_set(v___x_808_, 1, v___x_807_);
v___x_809_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_779_, v___x_801_, v___y_803_, v___x_808_);
v_fst_810_ = lean_ctor_get(v___x_809_, 0);
if (lean_obj_tag(v_fst_810_) == 0)
{
lean_object* v_snd_811_; lean_object* v_fst_812_; lean_object* v_snd_813_; uint8_t v___x_814_; 
v_snd_811_ = lean_ctor_get(v___x_809_, 1);
lean_inc(v_snd_811_);
lean_dec_ref(v___x_809_);
v_fst_812_ = lean_ctor_get(v_snd_811_, 0);
lean_inc(v_fst_812_);
v_snd_813_ = lean_ctor_get(v_snd_811_, 1);
lean_inc(v_snd_813_);
lean_dec(v_snd_811_);
v___x_814_ = lean_nat_dec_le(v___x_799_, v_snd_813_);
lean_dec(v_snd_813_);
if (v___x_814_ == 0)
{
lean_object* v_pos_815_; lean_object* v___x_816_; 
v_pos_815_ = lean_ctor_get(v_fst_812_, 0);
lean_inc(v_pos_815_);
lean_dec(v_fst_812_);
v___x_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_816_, 0, v_pos_815_);
return v___x_816_;
}
else
{
lean_object* v___x_817_; 
lean_dec(v_fst_812_);
v___x_817_ = lean_box(0);
return v___x_817_;
}
}
else
{
lean_object* v_val_818_; 
lean_inc_ref(v_fst_810_);
lean_dec_ref(v___x_809_);
v_val_818_ = lean_ctor_get(v_fst_810_, 0);
lean_inc(v_val_818_);
lean_dec_ref_known(v_fst_810_, 1);
return v_val_818_;
}
}
}
}
else
{
lean_object* v___x_827_; 
lean_del_object(v___x_784_);
lean_dec_ref(v_after_781_);
v___x_827_ = lean_box(2);
return v___x_827_;
}
}
}
else
{
lean_object* v___x_828_; 
lean_del_object(v___x_784_);
lean_dec_ref(v_after_781_);
v___x_828_ = lean_box(2);
return v___x_828_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak___boxed(lean_object* v_s_830_, lean_object* v_line_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_830_, v_line_831_);
lean_dec_ref(v_s_830_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0(lean_object* v_s_833_, uint32_t v___x_834_, uint8_t v___y_835_, lean_object* v_inst_836_, lean_object* v_a_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_833_, v___x_834_, v___y_835_, v_a_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___boxed(lean_object* v_s_839_, lean_object* v___x_840_, lean_object* v___y_841_, lean_object* v_inst_842_, lean_object* v_a_843_){
_start:
{
uint32_t v___x_2986__boxed_844_; uint8_t v___y_2987__boxed_845_; lean_object* v_res_846_; 
v___x_2986__boxed_844_ = lean_unbox_uint32(v___x_840_);
lean_dec(v___x_840_);
v___y_2987__boxed_845_ = lean_unbox(v___y_841_);
v_res_846_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0(v_s_839_, v___x_2986__boxed_844_, v___y_2987__boxed_845_, v_inst_842_, v_a_843_);
lean_dec_ref(v_s_839_);
return v_res_846_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(lean_object* v_s_847_, lean_object* v_line_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_847_, v_line_848_);
if (lean_obj_tag(v___x_849_) == 0)
{
uint8_t v___x_850_; 
v___x_850_ = 1;
return v___x_850_;
}
else
{
uint8_t v___x_851_; 
lean_dec(v___x_849_);
v___x_851_ = 0;
return v___x_851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak___boxed(lean_object* v_s_852_, lean_object* v_line_853_){
_start:
{
uint8_t v_res_854_; lean_object* v_r_855_; 
v_res_854_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_852_, v_line_853_);
lean_dec_ref(v_s_852_);
v_r_855_ = lean_box(v_res_854_);
return v_r_855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(lean_object* v_s_856_, uint32_t v___x_857_, lean_object* v___x_858_, lean_object* v___x_859_, lean_object* v_a_860_){
_start:
{
lean_object* v_fst_861_; lean_object* v_snd_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_902_; 
v_fst_861_ = lean_ctor_get(v_a_860_, 0);
v_snd_862_ = lean_ctor_get(v_a_860_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v_a_860_);
if (v_isSharedCheck_902_ == 0)
{
v___x_864_ = v_a_860_;
v_isShared_865_ = v_isSharedCheck_902_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_snd_862_);
lean_inc(v_fst_861_);
lean_dec(v_a_860_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_902_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v_pos_866_; lean_object* v_stop_867_; lean_object* v_col_868_; lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v_pos_866_ = lean_ctor_get(v_fst_861_, 0);
v_stop_867_ = lean_ctor_get(v_fst_861_, 1);
v_col_868_ = lean_ctor_get(v_fst_861_, 2);
v___x_869_ = lean_unsigned_to_nat(1u);
v___x_870_ = lean_nat_add(v_pos_866_, v___x_869_);
v___x_871_ = lean_nat_dec_le(v___x_870_, v_stop_867_);
lean_dec(v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_873_; 
if (v_isShared_865_ == 0)
{
v___x_873_ = v___x_864_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_fst_861_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_snd_862_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
return v___x_873_;
}
}
else
{
lean_object* v_str_875_; lean_object* v_startInclusive_876_; lean_object* v___x_877_; uint32_t v___x_878_; uint8_t v___x_879_; 
v_str_875_ = lean_ctor_get(v_s_856_, 0);
v_startInclusive_876_ = lean_ctor_get(v_s_856_, 1);
v___x_877_ = lean_nat_add(v_startInclusive_876_, v_pos_866_);
v___x_878_ = lean_string_utf8_get_fast(v_str_875_, v___x_877_);
v___x_879_ = lean_uint32_dec_eq(v___x_878_, v___x_857_);
if (v___x_879_ == 0)
{
lean_object* v___x_881_; 
lean_dec(v___x_877_);
if (v_isShared_865_ == 0)
{
v___x_881_ = v___x_864_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_fst_861_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_snd_862_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
else
{
lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_898_; 
lean_inc(v_col_868_);
lean_inc(v_stop_867_);
v_isSharedCheck_898_ = !lean_is_exclusive(v_fst_861_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; lean_object* v_unused_900_; lean_object* v_unused_901_; 
v_unused_899_ = lean_ctor_get(v_fst_861_, 2);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_fst_861_, 1);
lean_dec(v_unused_900_);
v_unused_901_ = lean_ctor_get(v_fst_861_, 0);
lean_dec(v_unused_901_);
v___x_884_ = v_fst_861_;
v_isShared_885_ = v_isSharedCheck_898_;
goto v_resetjp_883_;
}
else
{
lean_dec(v_fst_861_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_898_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
uint8_t v_decide_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_892_; 
v_decide_886_ = lean_nat_dec_eq(v___x_858_, v___x_859_);
v___x_887_ = lean_nat_add(v_snd_862_, v___x_869_);
lean_dec(v_snd_862_);
v___x_888_ = lean_string_utf8_next_fast(v_str_875_, v___x_877_);
lean_dec(v___x_877_);
v___x_889_ = lean_nat_sub(v___x_888_, v_startInclusive_876_);
v___x_890_ = lean_nat_add(v_col_868_, v___x_869_);
lean_dec(v_col_868_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 2, v___x_890_);
lean_ctor_set(v___x_884_, 0, v___x_889_);
v___x_892_ = v___x_884_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_stop_867_);
lean_ctor_set(v_reuseFailAlloc_897_, 2, v___x_890_);
v___x_892_ = v_reuseFailAlloc_897_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
lean_object* v___x_894_; 
lean_ctor_set_uint8(v___x_892_, sizeof(void*)*3, v_decide_886_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v___x_887_);
lean_ctor_set(v___x_864_, 0, v___x_892_);
v___x_894_ = v___x_864_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_892_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v___x_887_);
v___x_894_ = v_reuseFailAlloc_896_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
v_a_860_ = v___x_894_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg___boxed(lean_object* v_s_903_, lean_object* v___x_904_, lean_object* v___x_905_, lean_object* v___x_906_, lean_object* v_a_907_){
_start:
{
uint32_t v___x_3094__boxed_908_; lean_object* v_res_909_; 
v___x_3094__boxed_908_ = lean_unbox_uint32(v___x_904_);
lean_dec(v___x_904_);
v_res_909_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_903_, v___x_3094__boxed_908_, v___x_905_, v___x_906_, v_a_907_);
lean_dec(v___x_906_);
lean_dec(v___x_905_);
lean_dec_ref(v_s_903_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(lean_object* v_s_910_, lean_object* v___x_911_, lean_object* v___x_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_fst_914_; lean_object* v_snd_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_948_; 
v_fst_914_ = lean_ctor_get(v_a_913_, 0);
v_snd_915_ = lean_ctor_get(v_a_913_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v_a_913_);
if (v_isSharedCheck_948_ == 0)
{
v___x_917_ = v_a_913_;
v_isShared_918_ = v_isSharedCheck_948_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_snd_915_);
lean_inc(v_fst_914_);
lean_dec(v_a_913_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_948_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v_pos_919_; lean_object* v_stop_920_; lean_object* v_col_921_; lean_object* v___x_922_; lean_object* v___x_923_; uint8_t v___x_924_; 
v_pos_919_ = lean_ctor_get(v_fst_914_, 0);
v_stop_920_ = lean_ctor_get(v_fst_914_, 1);
v_col_921_ = lean_ctor_get(v_fst_914_, 2);
v___x_922_ = lean_unsigned_to_nat(1u);
v___x_923_ = lean_nat_add(v_pos_919_, v___x_922_);
v___x_924_ = lean_nat_dec_le(v___x_923_, v_stop_920_);
lean_dec(v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_926_; 
if (v_isShared_918_ == 0)
{
v___x_926_ = v___x_917_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_fst_914_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v_snd_915_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
else
{
lean_object* v_str_928_; lean_object* v_startInclusive_929_; uint8_t v_decide_930_; lean_object* v___x_931_; uint32_t v___x_942_; uint32_t v___x_943_; uint8_t v___x_944_; 
v_str_928_ = lean_ctor_get(v_s_910_, 0);
v_startInclusive_929_ = lean_ctor_get(v_s_910_, 1);
v_decide_930_ = lean_nat_dec_eq(v___x_911_, v___x_912_);
v___x_931_ = lean_nat_add(v_startInclusive_929_, v_pos_919_);
v___x_942_ = lean_string_utf8_get_fast(v_str_928_, v___x_931_);
v___x_943_ = 32;
v___x_944_ = lean_uint32_dec_eq(v___x_942_, v___x_943_);
if (v___x_944_ == 0)
{
uint32_t v___x_945_; uint8_t v___x_946_; 
v___x_945_ = 9;
v___x_946_ = lean_uint32_dec_eq(v___x_942_, v___x_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; 
lean_dec(v___x_931_);
lean_del_object(v___x_917_);
v___x_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_947_, 0, v_fst_914_);
lean_ctor_set(v___x_947_, 1, v_snd_915_);
return v___x_947_;
}
else
{
lean_inc(v_col_921_);
lean_inc(v_stop_920_);
lean_dec(v_fst_914_);
goto v___jp_932_;
}
}
else
{
lean_inc(v_col_921_);
lean_inc(v_stop_920_);
lean_dec(v_fst_914_);
goto v___jp_932_;
}
v___jp_932_:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_933_ = lean_nat_add(v_snd_915_, v___x_922_);
lean_dec(v_snd_915_);
v___x_934_ = lean_string_utf8_next_fast(v_str_928_, v___x_931_);
lean_dec(v___x_931_);
v___x_935_ = lean_nat_sub(v___x_934_, v_startInclusive_929_);
v___x_936_ = lean_nat_add(v_col_921_, v___x_922_);
lean_dec(v_col_921_);
v___x_937_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_937_, 0, v___x_935_);
lean_ctor_set(v___x_937_, 1, v_stop_920_);
lean_ctor_set(v___x_937_, 2, v___x_936_);
lean_ctor_set_uint8(v___x_937_, sizeof(void*)*3, v_decide_930_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 1, v___x_933_);
lean_ctor_set(v___x_917_, 0, v___x_937_);
v___x_939_ = v___x_917_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_937_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v___x_933_);
v___x_939_ = v_reuseFailAlloc_941_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
v_a_913_ = v___x_939_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg___boxed(lean_object* v_s_949_, lean_object* v___x_950_, lean_object* v___x_951_, lean_object* v_a_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_949_, v___x_950_, v___x_951_, v_a_952_);
lean_dec(v___x_951_);
lean_dec(v___x_950_);
lean_dec_ref(v_s_949_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(lean_object* v_s_954_, lean_object* v_line_955_){
_start:
{
lean_object* v_after_956_; lean_object* v_indent_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_1012_; 
v_after_956_ = lean_ctor_get(v_line_955_, 0);
v_indent_957_ = lean_ctor_get(v_line_955_, 1);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_line_955_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_959_ = v_line_955_;
v_isShared_960_ = v_isSharedCheck_1012_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_indent_957_);
lean_inc(v_after_956_);
lean_dec(v_line_955_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_1012_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_961_ = lean_unsigned_to_nat(3u);
v___x_962_ = lean_nat_dec_le(v_indent_957_, v___x_961_);
lean_dec(v_indent_957_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; 
lean_del_object(v___x_959_);
lean_dec_ref(v_after_956_);
v___x_963_ = lean_box(0);
return v___x_963_;
}
else
{
lean_object* v_pos_964_; lean_object* v_stop_965_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
v_pos_964_ = lean_ctor_get(v_after_956_, 0);
lean_inc(v_pos_964_);
v_stop_965_ = lean_ctor_get(v_after_956_, 1);
v___x_975_ = lean_unsigned_to_nat(1u);
v___x_976_ = lean_nat_add(v_pos_964_, v___x_975_);
v___x_977_ = lean_nat_dec_le(v___x_976_, v_stop_965_);
lean_dec(v___x_976_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; 
lean_dec(v_pos_964_);
lean_del_object(v___x_959_);
lean_dec_ref(v_after_956_);
v___x_978_ = lean_box(0);
return v___x_978_;
}
else
{
lean_object* v_str_979_; lean_object* v_startInclusive_980_; lean_object* v_endExclusive_981_; lean_object* v___x_982_; uint8_t v_decide_983_; 
v_str_979_ = lean_ctor_get(v_s_954_, 0);
v_startInclusive_980_ = lean_ctor_get(v_s_954_, 1);
v_endExclusive_981_ = lean_ctor_get(v_s_954_, 2);
v___x_982_ = lean_nat_sub(v_endExclusive_981_, v_startInclusive_980_);
v_decide_983_ = lean_nat_dec_eq(v_pos_964_, v___x_982_);
if (v_decide_983_ == 0)
{
lean_object* v___x_984_; uint32_t v___x_985_; uint32_t v___x_986_; uint8_t v___x_987_; 
v___x_984_ = lean_nat_add(v_startInclusive_980_, v_pos_964_);
v___x_985_ = lean_string_utf8_get_fast(v_str_979_, v___x_984_);
lean_dec(v___x_984_);
v___x_986_ = 61;
v___x_987_ = lean_uint32_dec_eq(v___x_985_, v___x_986_);
if (v___x_987_ == 0)
{
uint32_t v___x_1008_; uint8_t v___x_1009_; 
v___x_1008_ = 45;
v___x_1009_ = lean_uint32_dec_eq(v___x_985_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; 
lean_dec(v___x_982_);
lean_dec(v_pos_964_);
lean_del_object(v___x_959_);
lean_dec_ref(v_after_956_);
v___x_1010_ = lean_box(0);
return v___x_1010_;
}
else
{
goto v___jp_988_;
}
}
else
{
goto v___jp_988_;
}
v___jp_988_:
{
lean_object* v_count_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v_fst_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1006_; 
v_count_989_ = lean_unsigned_to_nat(0u);
v___x_990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_990_, 0, v_after_956_);
lean_ctor_set(v___x_990_, 1, v_count_989_);
v___x_991_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_954_, v___x_985_, v_pos_964_, v___x_982_, v___x_990_);
v_fst_992_ = lean_ctor_get(v___x_991_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_991_);
if (v_isSharedCheck_1006_ == 0)
{
lean_object* v_unused_1007_; 
v_unused_1007_ = lean_ctor_get(v___x_991_, 1);
lean_dec(v_unused_1007_);
v___x_994_ = v___x_991_;
v_isShared_995_ = v_isSharedCheck_1006_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_fst_992_);
lean_dec(v___x_991_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1006_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
lean_inc(v_fst_992_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v_count_989_);
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_fst_992_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_count_989_);
v___x_997_ = v_reuseFailAlloc_1005_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_998_; lean_object* v_fst_999_; lean_object* v_pos_1000_; lean_object* v_stop_1001_; uint8_t v___x_1002_; 
v___x_998_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_954_, v_pos_964_, v___x_982_, v___x_997_);
lean_dec(v___x_982_);
v_fst_999_ = lean_ctor_get(v___x_998_, 0);
lean_inc(v_fst_999_);
lean_dec_ref(v___x_998_);
v_pos_1000_ = lean_ctor_get(v_fst_999_, 0);
lean_inc(v_pos_1000_);
v_stop_1001_ = lean_ctor_get(v_fst_999_, 1);
lean_inc(v_stop_1001_);
lean_dec(v_fst_999_);
v___x_1002_ = lean_nat_dec_le(v_stop_1001_, v_pos_1000_);
lean_dec(v_pos_1000_);
lean_dec(v_stop_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; 
lean_dec(v_fst_992_);
lean_dec(v_pos_964_);
lean_del_object(v___x_959_);
v___x_1003_ = lean_box(0);
return v___x_1003_;
}
else
{
if (v___x_987_ == 0)
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_unsigned_to_nat(2u);
v___y_967_ = v_fst_992_;
v___y_968_ = v___x_1004_;
goto v___jp_966_;
}
else
{
v___y_967_ = v_fst_992_;
v___y_968_ = v___x_975_;
goto v___jp_966_;
}
}
}
}
}
}
else
{
lean_object* v___x_1011_; 
lean_dec(v___x_982_);
lean_dec(v_pos_964_);
lean_del_object(v___x_959_);
lean_dec_ref(v_after_956_);
v___x_1011_ = lean_box(0);
return v___x_1011_;
}
}
v___jp_966_:
{
lean_object* v_pos_969_; lean_object* v___x_970_; lean_object* v___x_972_; 
v_pos_969_ = lean_ctor_get(v___y_967_, 0);
lean_inc(v_pos_969_);
lean_dec(v___y_967_);
v___x_970_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_964_, v_pos_969_);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 1, v___x_970_);
lean_ctor_set(v___x_959_, 0, v___y_968_);
v___x_972_ = v___x_959_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v___y_968_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_974_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_973_; 
v___x_973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
return v___x_973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f___boxed(lean_object* v_s_1013_, lean_object* v_line_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_1013_, v_line_1014_);
lean_dec_ref(v_s_1013_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0(lean_object* v_s_1016_, uint32_t v___x_1017_, lean_object* v___x_1018_, lean_object* v___x_1019_, lean_object* v_inst_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_1016_, v___x_1017_, v___x_1018_, v___x_1019_, v_a_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___boxed(lean_object* v_s_1023_, lean_object* v___x_1024_, lean_object* v___x_1025_, lean_object* v___x_1026_, lean_object* v_inst_1027_, lean_object* v_a_1028_){
_start:
{
uint32_t v___x_3327__boxed_1029_; lean_object* v_res_1030_; 
v___x_3327__boxed_1029_ = lean_unbox_uint32(v___x_1024_);
lean_dec(v___x_1024_);
v_res_1030_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0(v_s_1023_, v___x_3327__boxed_1029_, v___x_1025_, v___x_1026_, v_inst_1027_, v_a_1028_);
lean_dec(v___x_1026_);
lean_dec(v___x_1025_);
lean_dec_ref(v_s_1023_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1(lean_object* v_s_1031_, lean_object* v___x_1032_, lean_object* v___x_1033_, lean_object* v_inst_1034_, lean_object* v_a_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_1031_, v___x_1032_, v___x_1033_, v_a_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___boxed(lean_object* v_s_1037_, lean_object* v___x_1038_, lean_object* v___x_1039_, lean_object* v_inst_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1(v_s_1037_, v___x_1038_, v___x_1039_, v_inst_1040_, v_a_1041_);
lean_dec(v___x_1039_);
lean_dec(v___x_1038_);
lean_dec_ref(v_s_1037_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(lean_object* v_s_1043_, uint8_t v_val_1044_, lean_object* v___x_1045_, lean_object* v___x_1046_, lean_object* v_a_1047_){
_start:
{
lean_object* v_fst_1048_; lean_object* v_snd_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1090_; 
v_fst_1048_ = lean_ctor_get(v_a_1047_, 0);
v_snd_1049_ = lean_ctor_get(v_a_1047_, 1);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_a_1047_);
if (v_isSharedCheck_1090_ == 0)
{
v___x_1051_ = v_a_1047_;
v_isShared_1052_ = v_isSharedCheck_1090_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_snd_1049_);
lean_inc(v_fst_1048_);
lean_dec(v_a_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1090_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v_pos_1053_; lean_object* v_stop_1054_; lean_object* v_col_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v_pos_1053_ = lean_ctor_get(v_fst_1048_, 0);
v_stop_1054_ = lean_ctor_get(v_fst_1048_, 1);
v_col_1055_ = lean_ctor_get(v_fst_1048_, 2);
v___x_1056_ = lean_unsigned_to_nat(1u);
v___x_1057_ = lean_nat_add(v_pos_1053_, v___x_1056_);
v___x_1058_ = lean_nat_dec_le(v___x_1057_, v_stop_1054_);
lean_dec(v___x_1057_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1060_; 
if (v_isShared_1052_ == 0)
{
v___x_1060_ = v___x_1051_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_fst_1048_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_snd_1049_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
else
{
lean_object* v_str_1062_; lean_object* v_startInclusive_1063_; lean_object* v___x_1064_; uint32_t v___x_1065_; uint32_t v___x_1066_; uint8_t v___x_1067_; 
v_str_1062_ = lean_ctor_get(v_s_1043_, 0);
v_startInclusive_1063_ = lean_ctor_get(v_s_1043_, 1);
v___x_1064_ = lean_nat_add(v_startInclusive_1063_, v_pos_1053_);
v___x_1065_ = lean_string_utf8_get_fast(v_str_1062_, v___x_1064_);
v___x_1066_ = l_Lean_Markdown_FenceChar_toChar(v_val_1044_);
v___x_1067_ = lean_uint32_dec_eq(v___x_1065_, v___x_1066_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1069_; 
lean_dec(v___x_1064_);
if (v_isShared_1052_ == 0)
{
v___x_1069_ = v___x_1051_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_fst_1048_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v_snd_1049_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
else
{
lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1086_; 
lean_inc(v_col_1055_);
lean_inc(v_stop_1054_);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_fst_1048_);
if (v_isSharedCheck_1086_ == 0)
{
lean_object* v_unused_1087_; lean_object* v_unused_1088_; lean_object* v_unused_1089_; 
v_unused_1087_ = lean_ctor_get(v_fst_1048_, 2);
lean_dec(v_unused_1087_);
v_unused_1088_ = lean_ctor_get(v_fst_1048_, 1);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_fst_1048_, 0);
lean_dec(v_unused_1089_);
v___x_1072_ = v_fst_1048_;
v_isShared_1073_ = v_isSharedCheck_1086_;
goto v_resetjp_1071_;
}
else
{
lean_dec(v_fst_1048_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1086_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
uint8_t v_decide_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1080_; 
v_decide_1074_ = lean_nat_dec_eq(v___x_1045_, v___x_1046_);
v___x_1075_ = lean_nat_add(v_snd_1049_, v___x_1056_);
lean_dec(v_snd_1049_);
v___x_1076_ = lean_string_utf8_next_fast(v_str_1062_, v___x_1064_);
lean_dec(v___x_1064_);
v___x_1077_ = lean_nat_sub(v___x_1076_, v_startInclusive_1063_);
v___x_1078_ = lean_nat_add(v_col_1055_, v___x_1056_);
lean_dec(v_col_1055_);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 2, v___x_1078_);
lean_ctor_set(v___x_1072_, 0, v___x_1077_);
v___x_1080_ = v___x_1072_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1077_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_stop_1054_);
lean_ctor_set(v_reuseFailAlloc_1085_, 2, v___x_1078_);
v___x_1080_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1082_; 
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*3, v_decide_1074_);
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 1, v___x_1075_);
lean_ctor_set(v___x_1051_, 0, v___x_1080_);
v___x_1082_ = v___x_1051_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1080_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v___x_1075_);
v___x_1082_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
v_a_1047_ = v___x_1082_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg___boxed(lean_object* v_s_1091_, lean_object* v_val_1092_, lean_object* v___x_1093_, lean_object* v___x_1094_, lean_object* v_a_1095_){
_start:
{
uint8_t v_val_5402__boxed_1096_; lean_object* v_res_1097_; 
v_val_5402__boxed_1096_ = lean_unbox(v_val_1092_);
v_res_1097_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1091_, v_val_5402__boxed_1096_, v___x_1093_, v___x_1094_, v_a_1095_);
lean_dec(v___x_1094_);
lean_dec(v___x_1093_);
lean_dec_ref(v_s_1091_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(lean_object* v___x_1098_, lean_object* v___x_1099_, lean_object* v___x_1100_, lean_object* v_a_1101_, lean_object* v_b_1102_){
_start:
{
lean_object* v___x_1103_; uint8_t v_decide_1104_; 
v___x_1103_ = lean_nat_sub(v___x_1098_, v___x_1099_);
v_decide_1104_ = lean_nat_dec_eq(v_a_1101_, v___x_1103_);
lean_dec(v___x_1103_);
if (v_decide_1104_ == 0)
{
lean_object* v___x_1105_; uint32_t v___x_1106_; uint32_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1105_ = lean_nat_add(v___x_1099_, v_a_1101_);
lean_dec(v_a_1101_);
v___x_1106_ = lean_string_utf8_get_fast(v___x_1100_, v___x_1105_);
v___x_1107_ = 96;
v___x_1108_ = lean_uint32_dec_eq(v___x_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_box(0);
v___x_1110_ = lean_string_utf8_next_fast(v___x_1100_, v___x_1105_);
lean_dec(v___x_1105_);
v___x_1111_ = lean_nat_sub(v___x_1110_, v___x_1099_);
v_a_1101_ = v___x_1111_;
v_b_1102_ = v___x_1109_;
goto _start;
}
else
{
lean_object* v___x_1113_; 
lean_dec(v___x_1105_);
v___x_1113_ = lean_box(0);
return v___x_1113_;
}
}
else
{
lean_object* v___x_1114_; 
lean_dec(v_a_1101_);
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v_b_1102_);
return v___x_1114_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg___boxed(lean_object* v___x_1115_, lean_object* v___x_1116_, lean_object* v___x_1117_, lean_object* v_a_1118_, lean_object* v_b_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1115_, v___x_1116_, v___x_1117_, v_a_1118_, v_b_1119_);
lean_dec_ref(v___x_1117_);
lean_dec(v___x_1116_);
lean_dec(v___x_1115_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(lean_object* v_s_1121_, lean_object* v_line_1122_){
_start:
{
lean_object* v_after_1123_; lean_object* v_indent_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1218_; 
v_after_1123_ = lean_ctor_get(v_line_1122_, 0);
v_indent_1124_ = lean_ctor_get(v_line_1122_, 1);
v_isSharedCheck_1218_ = !lean_is_exclusive(v_line_1122_);
if (v_isSharedCheck_1218_ == 0)
{
v___x_1126_ = v_line_1122_;
v_isShared_1127_ = v_isSharedCheck_1218_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_indent_1124_);
lean_inc(v_after_1123_);
lean_dec(v_line_1122_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1218_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1128_ = lean_unsigned_to_nat(3u);
v___x_1129_ = lean_nat_dec_le(v_indent_1124_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; 
lean_del_object(v___x_1126_);
lean_dec(v_indent_1124_);
lean_dec_ref(v_after_1123_);
v___x_1130_ = lean_box(0);
return v___x_1130_;
}
else
{
lean_object* v_pos_1131_; lean_object* v_stop_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_pos_1131_ = lean_ctor_get(v_after_1123_, 0);
lean_inc(v_pos_1131_);
v_stop_1132_ = lean_ctor_get(v_after_1123_, 1);
v___x_1133_ = lean_unsigned_to_nat(1u);
v___x_1134_ = lean_nat_add(v_pos_1131_, v___x_1133_);
v___x_1135_ = lean_nat_dec_le(v___x_1134_, v_stop_1132_);
lean_dec(v___x_1134_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; 
lean_dec(v_pos_1131_);
lean_del_object(v___x_1126_);
lean_dec(v_indent_1124_);
lean_dec_ref(v_after_1123_);
v___x_1136_ = lean_box(0);
return v___x_1136_;
}
else
{
lean_object* v_str_1137_; lean_object* v_startInclusive_1138_; lean_object* v_endExclusive_1139_; lean_object* v___x_1140_; uint8_t v_decide_1141_; 
v_str_1137_ = lean_ctor_get(v_s_1121_, 0);
v_startInclusive_1138_ = lean_ctor_get(v_s_1121_, 1);
v_endExclusive_1139_ = lean_ctor_get(v_s_1121_, 2);
v___x_1140_ = lean_nat_sub(v_endExclusive_1139_, v_startInclusive_1138_);
v_decide_1141_ = lean_nat_dec_eq(v_pos_1131_, v___x_1140_);
if (v_decide_1141_ == 0)
{
lean_object* v___x_1142_; uint32_t v___x_1143_; lean_object* v___x_1144_; 
v___x_1142_ = lean_nat_add(v_startInclusive_1138_, v_pos_1131_);
v___x_1143_ = lean_string_utf8_get_fast(v_str_1137_, v___x_1142_);
lean_dec(v___x_1142_);
v___x_1144_ = l_Lean_Markdown_FenceChar_ofChar_x3f(v___x_1143_);
if (lean_obj_tag(v___x_1144_) == 0)
{
lean_object* v___x_1145_; 
lean_dec(v___x_1140_);
lean_dec(v_pos_1131_);
lean_del_object(v___x_1126_);
lean_dec(v_indent_1124_);
lean_dec_ref(v_after_1123_);
v___x_1145_ = lean_box(0);
return v___x_1145_;
}
else
{
lean_object* v_val_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1216_; 
v_val_1146_ = lean_ctor_get(v___x_1144_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1148_ = v___x_1144_;
v_isShared_1149_ = v_isSharedCheck_1216_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_val_1146_);
lean_dec(v___x_1144_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1216_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_count_1150_; lean_object* v___x_1152_; 
v_count_1150_ = lean_unsigned_to_nat(0u);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 1, v_count_1150_);
v___x_1152_ = v___x_1126_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_after_1123_);
lean_ctor_set(v_reuseFailAlloc_1215_, 1, v_count_1150_);
v___x_1152_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
uint8_t v___x_1153_; lean_object* v___x_1154_; lean_object* v_fst_1155_; lean_object* v_snd_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1214_; 
v___x_1153_ = lean_unbox(v_val_1146_);
v___x_1154_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1121_, v___x_1153_, v_pos_1131_, v___x_1140_, v___x_1152_);
v_fst_1155_ = lean_ctor_get(v___x_1154_, 0);
v_snd_1156_ = lean_ctor_get(v___x_1154_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v___x_1154_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1158_ = v___x_1154_;
v_isShared_1159_ = v_isSharedCheck_1214_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_snd_1156_);
lean_inc(v_fst_1155_);
lean_dec(v___x_1154_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1214_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
uint8_t v___x_1160_; 
v___x_1160_ = lean_nat_dec_le(v___x_1128_, v_snd_1156_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; 
lean_del_object(v___x_1158_);
lean_dec(v_snd_1156_);
lean_dec(v_fst_1155_);
lean_del_object(v___x_1148_);
lean_dec(v_val_1146_);
lean_dec(v___x_1140_);
lean_dec(v_pos_1131_);
lean_dec(v_indent_1124_);
v___x_1161_ = lean_box(0);
return v___x_1161_;
}
else
{
lean_object* v_pos_1162_; lean_object* v___x_1164_; 
v_pos_1162_ = lean_ctor_get(v_fst_1155_, 0);
lean_inc(v_pos_1162_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 1, v_count_1150_);
v___x_1164_ = v___x_1158_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_fst_1155_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v_count_1150_);
v___x_1164_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1165_; lean_object* v_fst_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1211_; 
v___x_1165_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_1121_, v_pos_1131_, v___x_1140_, v___x_1164_);
lean_dec(v___x_1140_);
v_fst_1166_ = lean_ctor_get(v___x_1165_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1211_ == 0)
{
lean_object* v_unused_1212_; 
v_unused_1212_ = lean_ctor_get(v___x_1165_, 1);
lean_dec(v_unused_1212_);
v___x_1168_ = v___x_1165_;
v_isShared_1169_ = v_isSharedCheck_1211_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_fst_1166_);
lean_dec(v___x_1165_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1211_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v_pos_1170_; lean_object* v_stop_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1209_; 
v_pos_1170_ = lean_ctor_get(v_fst_1166_, 0);
v_stop_1171_ = lean_ctor_get(v_fst_1166_, 1);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_fst_1166_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; 
v_unused_1210_ = lean_ctor_get(v_fst_1166_, 2);
lean_dec(v_unused_1210_);
v___x_1173_ = v_fst_1166_;
v_isShared_1174_ = v_isSharedCheck_1209_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_stop_1171_);
lean_inc(v_pos_1170_);
lean_dec(v_fst_1166_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1209_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v___x_1175_; lean_object* v___y_1177_; lean_object* v___x_1188_; lean_object* v___x_1189_; uint8_t v___x_1199_; uint8_t v___x_1200_; uint8_t v___x_1201_; 
v___x_1175_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1131_, v_pos_1162_);
v___x_1188_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1170_, v_stop_1171_);
v___x_1189_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_1121_, v___x_1188_);
v___x_1199_ = 0;
v___x_1200_ = lean_unbox(v_val_1146_);
v___x_1201_ = l_Lean_Markdown_instBEqFenceChar_beq(v___x_1200_, v___x_1199_);
if (v___x_1201_ == 0)
{
goto v___jp_1190_;
}
else
{
lean_object* v_startInclusive_1202_; lean_object* v_endExclusive_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v_startInclusive_1202_ = lean_ctor_get(v___x_1189_, 0);
v_endExclusive_1203_ = lean_ctor_get(v___x_1189_, 1);
v___x_1204_ = lean_nat_add(v_startInclusive_1138_, v_startInclusive_1202_);
v___x_1205_ = lean_nat_add(v_startInclusive_1138_, v_endExclusive_1203_);
v___x_1206_ = lean_box(0);
v___x_1207_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1205_, v___x_1204_, v_str_1137_, v_count_1150_, v___x_1206_);
lean_dec(v___x_1204_);
lean_dec(v___x_1205_);
if (lean_obj_tag(v___x_1207_) == 0)
{
lean_object* v___x_1208_; 
lean_dec_ref(v___x_1189_);
lean_dec_ref(v___x_1175_);
lean_del_object(v___x_1173_);
lean_del_object(v___x_1168_);
lean_dec(v_snd_1156_);
lean_del_object(v___x_1148_);
lean_dec(v_val_1146_);
lean_dec(v_indent_1124_);
v___x_1208_ = lean_box(0);
return v___x_1208_;
}
else
{
lean_dec_ref_known(v___x_1207_, 1);
goto v___jp_1190_;
}
}
v___jp_1176_:
{
lean_object* v___x_1179_; 
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 2, v___y_1177_);
lean_ctor_set(v___x_1173_, 1, v_indent_1124_);
lean_ctor_set(v___x_1173_, 0, v_snd_1156_);
v___x_1179_ = v___x_1173_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v_snd_1156_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_indent_1124_);
lean_ctor_set(v_reuseFailAlloc_1187_, 2, v___y_1177_);
v___x_1179_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
uint8_t v___x_1180_; lean_object* v___x_1182_; 
v___x_1180_ = lean_unbox(v_val_1146_);
lean_dec(v_val_1146_);
lean_ctor_set_uint8(v___x_1179_, sizeof(void*)*3, v___x_1180_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 1, v___x_1175_);
lean_ctor_set(v___x_1168_, 0, v___x_1179_);
v___x_1182_ = v___x_1168_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1179_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v___x_1175_);
v___x_1182_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
lean_object* v___x_1184_; 
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 0, v___x_1182_);
v___x_1184_ = v___x_1148_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
v___jp_1190_:
{
lean_object* v_startInclusive_1191_; lean_object* v_endExclusive_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v_startInclusive_1191_ = lean_ctor_get(v___x_1189_, 0);
v_endExclusive_1192_ = lean_ctor_get(v___x_1189_, 1);
v___x_1193_ = lean_nat_add(v_startInclusive_1138_, v_startInclusive_1191_);
v___x_1194_ = lean_nat_add(v_startInclusive_1138_, v_endExclusive_1192_);
v___x_1195_ = lean_nat_sub(v___x_1194_, v___x_1193_);
lean_dec(v___x_1193_);
lean_dec(v___x_1194_);
v___x_1196_ = lean_nat_dec_eq(v___x_1195_, v_count_1150_);
lean_dec(v___x_1195_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1197_; 
v___x_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1189_);
v___y_1177_ = v___x_1197_;
goto v___jp_1176_;
}
else
{
lean_object* v___x_1198_; 
lean_dec_ref(v___x_1189_);
v___x_1198_ = lean_box(0);
v___y_1177_ = v___x_1198_;
goto v___jp_1176_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1217_; 
lean_dec(v___x_1140_);
lean_dec(v_pos_1131_);
lean_del_object(v___x_1126_);
lean_dec(v_indent_1124_);
lean_dec_ref(v_after_1123_);
v___x_1217_ = lean_box(0);
return v___x_1217_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f___boxed(lean_object* v_s_1219_, lean_object* v_line_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_1219_, v_line_1220_);
lean_dec_ref(v_s_1219_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0(lean_object* v_s_1222_, uint8_t v_val_1223_, lean_object* v___x_1224_, lean_object* v___x_1225_, lean_object* v_inst_1226_, lean_object* v_a_1227_){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1222_, v_val_1223_, v___x_1224_, v___x_1225_, v_a_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___boxed(lean_object* v_s_1229_, lean_object* v_val_1230_, lean_object* v___x_1231_, lean_object* v___x_1232_, lean_object* v_inst_1233_, lean_object* v_a_1234_){
_start:
{
uint8_t v_val_5677__boxed_1235_; lean_object* v_res_1236_; 
v_val_5677__boxed_1235_ = lean_unbox(v_val_1230_);
v_res_1236_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0(v_s_1229_, v_val_5677__boxed_1235_, v___x_1231_, v___x_1232_, v_inst_1233_, v_a_1234_);
lean_dec(v___x_1232_);
lean_dec(v___x_1231_);
lean_dec_ref(v_s_1229_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1(lean_object* v___x_1237_, lean_object* v___x_1238_, lean_object* v___x_1239_, lean_object* v___x_1240_, lean_object* v_inst_1241_, lean_object* v_R_1242_, lean_object* v_a_1243_, lean_object* v_b_1244_, lean_object* v_c_1245_){
_start:
{
lean_object* v___x_1246_; 
v___x_1246_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1237_, v___x_1238_, v___x_1240_, v_a_1243_, v_b_1244_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___boxed(lean_object* v___x_1247_, lean_object* v___x_1248_, lean_object* v___x_1249_, lean_object* v___x_1250_, lean_object* v_inst_1251_, lean_object* v_R_1252_, lean_object* v_a_1253_, lean_object* v_b_1254_, lean_object* v_c_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1(v___x_1247_, v___x_1248_, v___x_1249_, v___x_1250_, v_inst_1251_, v_R_1252_, v_a_1253_, v_b_1254_, v_c_1255_);
lean_dec_ref(v___x_1250_);
lean_dec_ref(v___x_1249_);
lean_dec(v___x_1248_);
lean_dec(v___x_1247_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(lean_object* v_s_1257_, uint32_t v___x_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_fst_1260_; lean_object* v_snd_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1301_; 
v_fst_1260_ = lean_ctor_get(v_a_1259_, 0);
v_snd_1261_ = lean_ctor_get(v_a_1259_, 1);
v_isSharedCheck_1301_ = !lean_is_exclusive(v_a_1259_);
if (v_isSharedCheck_1301_ == 0)
{
v___x_1263_ = v_a_1259_;
v_isShared_1264_ = v_isSharedCheck_1301_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_snd_1261_);
lean_inc(v_fst_1260_);
lean_dec(v_a_1259_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1301_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v_pos_1265_; lean_object* v_stop_1266_; lean_object* v_col_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v_pos_1265_ = lean_ctor_get(v_fst_1260_, 0);
v_stop_1266_ = lean_ctor_get(v_fst_1260_, 1);
v_col_1267_ = lean_ctor_get(v_fst_1260_, 2);
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_nat_add(v_pos_1265_, v___x_1268_);
v___x_1270_ = lean_nat_dec_le(v___x_1269_, v_stop_1266_);
lean_dec(v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1272_; 
if (v_isShared_1264_ == 0)
{
v___x_1272_ = v___x_1263_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_fst_1260_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_snd_1261_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
else
{
lean_object* v_str_1274_; lean_object* v_startInclusive_1275_; lean_object* v___x_1276_; uint32_t v___x_1277_; uint8_t v___x_1278_; 
v_str_1274_ = lean_ctor_get(v_s_1257_, 0);
v_startInclusive_1275_ = lean_ctor_get(v_s_1257_, 1);
v___x_1276_ = lean_nat_add(v_startInclusive_1275_, v_pos_1265_);
v___x_1277_ = lean_string_utf8_get_fast(v_str_1274_, v___x_1276_);
v___x_1278_ = lean_uint32_dec_eq(v___x_1277_, v___x_1258_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1280_; 
lean_dec(v___x_1276_);
if (v_isShared_1264_ == 0)
{
v___x_1280_ = v___x_1263_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_fst_1260_);
lean_ctor_set(v_reuseFailAlloc_1281_, 1, v_snd_1261_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
else
{
lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1297_; 
lean_inc(v_col_1267_);
lean_inc(v_stop_1266_);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_fst_1260_);
if (v_isSharedCheck_1297_ == 0)
{
lean_object* v_unused_1298_; lean_object* v_unused_1299_; lean_object* v_unused_1300_; 
v_unused_1298_ = lean_ctor_get(v_fst_1260_, 2);
lean_dec(v_unused_1298_);
v_unused_1299_ = lean_ctor_get(v_fst_1260_, 1);
lean_dec(v_unused_1299_);
v_unused_1300_ = lean_ctor_get(v_fst_1260_, 0);
lean_dec(v_unused_1300_);
v___x_1283_ = v_fst_1260_;
v_isShared_1284_ = v_isSharedCheck_1297_;
goto v_resetjp_1282_;
}
else
{
lean_dec(v_fst_1260_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1297_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
uint8_t v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1285_ = 0;
v___x_1286_ = lean_nat_add(v_snd_1261_, v___x_1268_);
lean_dec(v_snd_1261_);
v___x_1287_ = lean_string_utf8_next_fast(v_str_1274_, v___x_1276_);
lean_dec(v___x_1276_);
v___x_1288_ = lean_nat_sub(v___x_1287_, v_startInclusive_1275_);
v___x_1289_ = lean_nat_add(v_col_1267_, v___x_1268_);
lean_dec(v_col_1267_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 2, v___x_1289_);
lean_ctor_set(v___x_1283_, 0, v___x_1288_);
v___x_1291_ = v___x_1283_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v___x_1288_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v_stop_1266_);
lean_ctor_set(v_reuseFailAlloc_1296_, 2, v___x_1289_);
v___x_1291_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1293_; 
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*3, v___x_1285_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 1, v___x_1286_);
lean_ctor_set(v___x_1263_, 0, v___x_1291_);
v___x_1293_ = v___x_1263_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1286_);
v___x_1293_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
v_a_1259_ = v___x_1293_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg___boxed(lean_object* v_s_1302_, lean_object* v___x_1303_, lean_object* v_a_1304_){
_start:
{
uint32_t v___x_1567__boxed_1305_; lean_object* v_res_1306_; 
v___x_1567__boxed_1305_ = lean_unbox_uint32(v___x_1303_);
lean_dec(v___x_1303_);
v_res_1306_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1302_, v___x_1567__boxed_1305_, v_a_1304_);
lean_dec_ref(v_s_1302_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(lean_object* v_s_1307_, lean_object* v_line_1308_, lean_object* v_info_1309_){
_start:
{
lean_object* v_after_1310_; lean_object* v_indent_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1357_; 
v_after_1310_ = lean_ctor_get(v_line_1308_, 0);
v_indent_1311_ = lean_ctor_get(v_line_1308_, 1);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_line_1308_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1313_ = v_line_1308_;
v_isShared_1314_ = v_isSharedCheck_1357_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_indent_1311_);
lean_inc(v_after_1310_);
lean_dec(v_line_1308_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1357_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1315_ = lean_unsigned_to_nat(3u);
v___x_1316_ = lean_nat_dec_le(v_indent_1311_, v___x_1315_);
lean_dec(v_indent_1311_);
if (v___x_1316_ == 0)
{
lean_object* v___x_1317_; 
lean_del_object(v___x_1313_);
lean_dec_ref(v_after_1310_);
v___x_1317_ = lean_box(0);
return v___x_1317_;
}
else
{
lean_object* v_pos_1318_; lean_object* v_stop_1319_; lean_object* v___y_1321_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_pos_1318_ = lean_ctor_get(v_after_1310_, 0);
lean_inc(v_pos_1318_);
v_stop_1319_ = lean_ctor_get(v_after_1310_, 1);
v___x_1343_ = lean_unsigned_to_nat(1u);
v___x_1344_ = lean_nat_add(v_pos_1318_, v___x_1343_);
v___x_1345_ = lean_nat_dec_le(v___x_1344_, v_stop_1319_);
lean_dec(v___x_1344_);
if (v___x_1345_ == 0)
{
lean_object* v___x_1346_; 
v___x_1346_ = lean_box(0);
v___y_1321_ = v___x_1346_;
goto v___jp_1320_;
}
else
{
lean_object* v_str_1347_; lean_object* v_startInclusive_1348_; lean_object* v_endExclusive_1349_; lean_object* v___x_1350_; uint8_t v_decide_1351_; 
v_str_1347_ = lean_ctor_get(v_s_1307_, 0);
v_startInclusive_1348_ = lean_ctor_get(v_s_1307_, 1);
v_endExclusive_1349_ = lean_ctor_get(v_s_1307_, 2);
v___x_1350_ = lean_nat_sub(v_endExclusive_1349_, v_startInclusive_1348_);
v_decide_1351_ = lean_nat_dec_eq(v_pos_1318_, v___x_1350_);
lean_dec(v___x_1350_);
if (v_decide_1351_ == 0)
{
lean_object* v___x_1352_; uint32_t v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1352_ = lean_nat_add(v_startInclusive_1348_, v_pos_1318_);
v___x_1353_ = lean_string_utf8_get_fast(v_str_1347_, v___x_1352_);
lean_dec(v___x_1352_);
v___x_1354_ = lean_box_uint32(v___x_1353_);
v___x_1355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
v___y_1321_ = v___x_1355_;
goto v___jp_1320_;
}
else
{
lean_object* v___x_1356_; 
v___x_1356_ = lean_box(0);
v___y_1321_ = v___x_1356_;
goto v___jp_1320_;
}
}
v___jp_1320_:
{
uint8_t v_fenceChar_1322_; lean_object* v_fenceLen_1323_; uint32_t v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; 
v_fenceChar_1322_ = lean_ctor_get_uint8(v_info_1309_, sizeof(void*)*3);
v_fenceLen_1323_ = lean_ctor_get(v_info_1309_, 0);
v___x_1324_ = l_Lean_Markdown_FenceChar_toChar(v_fenceChar_1322_);
v___x_1325_ = lean_box_uint32(v___x_1324_);
v___x_1326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1325_);
v___x_1327_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1321_, v___x_1326_);
lean_dec_ref_known(v___x_1326_, 1);
lean_dec(v___y_1321_);
if (v___x_1327_ == 0)
{
lean_object* v___x_1328_; 
lean_dec(v_pos_1318_);
lean_del_object(v___x_1313_);
lean_dec_ref(v_after_1310_);
v___x_1328_ = lean_box(0);
return v___x_1328_;
}
else
{
lean_object* v_count_1329_; lean_object* v___x_1331_; 
v_count_1329_ = lean_unsigned_to_nat(0u);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 1, v_count_1329_);
v___x_1331_ = v___x_1313_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_after_1310_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_count_1329_);
v___x_1331_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1332_; lean_object* v_fst_1333_; lean_object* v_snd_1334_; uint8_t v___x_1335_; 
v___x_1332_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1307_, v___x_1324_, v___x_1331_);
v_fst_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_fst_1333_);
v_snd_1334_ = lean_ctor_get(v___x_1332_, 1);
lean_inc(v_snd_1334_);
lean_dec_ref(v___x_1332_);
v___x_1335_ = lean_nat_dec_le(v_fenceLen_1323_, v_snd_1334_);
lean_dec(v_snd_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; 
lean_dec(v_fst_1333_);
lean_dec(v_pos_1318_);
v___x_1336_ = lean_box(0);
return v___x_1336_;
}
else
{
uint8_t v___x_1337_; 
lean_inc(v_fst_1333_);
v___x_1337_ = l_Lean_Markdown_Cursor_isBlank(v_s_1307_, v_fst_1333_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; 
lean_dec(v_fst_1333_);
lean_dec(v_pos_1318_);
v___x_1338_ = lean_box(0);
return v___x_1338_;
}
else
{
lean_object* v_pos_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v_pos_1339_ = lean_ctor_get(v_fst_1333_, 0);
lean_inc(v_pos_1339_);
lean_dec(v_fst_1333_);
v___x_1340_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1318_, v_pos_1339_);
v___x_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1340_);
return v___x_1341_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f___boxed(lean_object* v_s_1358_, lean_object* v_line_1359_, lean_object* v_info_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_1358_, v_line_1359_, v_info_1360_);
lean_dec_ref(v_info_1360_);
lean_dec_ref(v_s_1358_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0(lean_object* v_s_1362_, uint32_t v___x_1363_, lean_object* v_inst_1364_, lean_object* v_a_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1362_, v___x_1363_, v_a_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___boxed(lean_object* v_s_1367_, lean_object* v___x_1368_, lean_object* v_inst_1369_, lean_object* v_a_1370_){
_start:
{
uint32_t v___x_1714__boxed_1371_; lean_object* v_res_1372_; 
v___x_1714__boxed_1371_ = lean_unbox_uint32(v___x_1368_);
lean_dec(v___x_1368_);
v_res_1372_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0(v_s_1367_, v___x_1714__boxed_1371_, v_inst_1369_, v_a_1370_);
lean_dec_ref(v_s_1367_);
return v_res_1372_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1373_; lean_object* v___x_1374_; 
v___x_1373_ = 62;
v___x_1374_ = lean_box_uint32(v___x_1373_);
return v___x_1374_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0(void){
_start:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1375_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1;
v___x_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(lean_object* v_s_1377_, lean_object* v_line_1378_){
_start:
{
lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v_after_1384_; lean_object* v_indent_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1480_; 
v_after_1384_ = lean_ctor_get(v_line_1378_, 0);
v_indent_1385_ = lean_ctor_get(v_line_1378_, 1);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_line_1378_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1387_ = v_line_1378_;
v_isShared_1388_ = v_isSharedCheck_1480_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_indent_1385_);
lean_inc(v_after_1384_);
lean_dec(v_line_1378_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1480_;
goto v_resetjp_1386_;
}
v___jp_1379_:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___y_1381_);
lean_ctor_set(v___x_1382_, 1, v___y_1380_);
v___x_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
return v___x_1383_;
}
v_resetjp_1386_:
{
lean_object* v___x_1389_; uint8_t v___x_1390_; 
v___x_1389_ = lean_unsigned_to_nat(3u);
v___x_1390_ = lean_nat_dec_le(v_indent_1385_, v___x_1389_);
lean_dec(v_indent_1385_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; 
lean_del_object(v___x_1387_);
lean_dec_ref(v_after_1384_);
v___x_1391_ = lean_box(0);
return v___x_1391_;
}
else
{
lean_object* v_pos_1392_; lean_object* v_stop_1393_; lean_object* v_col_1394_; lean_object* v___y_1396_; lean_object* v_pos_1397_; lean_object* v_stop_1398_; lean_object* v_col_1399_; lean_object* v___y_1442_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; 
v_pos_1392_ = lean_ctor_get(v_after_1384_, 0);
lean_inc(v_pos_1392_);
v_stop_1393_ = lean_ctor_get(v_after_1384_, 1);
lean_inc(v_stop_1393_);
v_col_1394_ = lean_ctor_get(v_after_1384_, 2);
lean_inc(v_col_1394_);
v___x_1466_ = lean_unsigned_to_nat(1u);
v___x_1467_ = lean_nat_add(v_pos_1392_, v___x_1466_);
v___x_1468_ = lean_nat_dec_le(v___x_1467_, v_stop_1393_);
lean_dec(v___x_1467_);
if (v___x_1468_ == 0)
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_box(0);
v___y_1442_ = v___x_1469_;
goto v___jp_1441_;
}
else
{
lean_object* v_str_1470_; lean_object* v_startInclusive_1471_; lean_object* v_endExclusive_1472_; lean_object* v___x_1473_; uint8_t v_decide_1474_; 
v_str_1470_ = lean_ctor_get(v_s_1377_, 0);
v_startInclusive_1471_ = lean_ctor_get(v_s_1377_, 1);
v_endExclusive_1472_ = lean_ctor_get(v_s_1377_, 2);
v___x_1473_ = lean_nat_sub(v_endExclusive_1472_, v_startInclusive_1471_);
v_decide_1474_ = lean_nat_dec_eq(v_pos_1392_, v___x_1473_);
lean_dec(v___x_1473_);
if (v_decide_1474_ == 0)
{
lean_object* v___x_1475_; uint32_t v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1475_ = lean_nat_add(v_startInclusive_1471_, v_pos_1392_);
v___x_1476_ = lean_string_utf8_get_fast(v_str_1470_, v___x_1475_);
lean_dec(v___x_1475_);
v___x_1477_ = lean_box_uint32(v___x_1476_);
v___x_1478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
v___y_1442_ = v___x_1478_;
goto v___jp_1441_;
}
else
{
lean_object* v___x_1479_; 
v___x_1479_ = lean_box(0);
v___y_1442_ = v___x_1479_;
goto v___jp_1441_;
}
}
v___jp_1395_:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
lean_inc(v_pos_1397_);
v___x_1400_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1392_, v_pos_1397_);
v___x_1401_ = lean_unsigned_to_nat(1u);
v___x_1402_ = lean_nat_add(v_pos_1397_, v___x_1401_);
v___x_1403_ = lean_nat_dec_le(v___x_1402_, v_stop_1398_);
lean_dec(v___x_1402_);
if (v___x_1403_ == 0)
{
lean_dec(v_col_1399_);
lean_dec(v_stop_1398_);
lean_dec(v_pos_1397_);
lean_del_object(v___x_1387_);
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___x_1400_;
goto v___jp_1379_;
}
else
{
lean_object* v_str_1404_; lean_object* v_startInclusive_1405_; lean_object* v_endExclusive_1406_; lean_object* v___x_1407_; uint8_t v_decide_1408_; 
v_str_1404_ = lean_ctor_get(v_s_1377_, 0);
v_startInclusive_1405_ = lean_ctor_get(v_s_1377_, 1);
v_endExclusive_1406_ = lean_ctor_get(v_s_1377_, 2);
v___x_1407_ = lean_nat_sub(v_endExclusive_1406_, v_startInclusive_1405_);
v_decide_1408_ = lean_nat_dec_eq(v_pos_1397_, v___x_1407_);
lean_dec(v___x_1407_);
if (v_decide_1408_ == 0)
{
lean_object* v___x_1409_; uint32_t v___x_1410_; uint32_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1409_ = lean_nat_add(v_startInclusive_1405_, v_pos_1397_);
v___x_1410_ = lean_string_utf8_get_fast(v_str_1404_, v___x_1409_);
v___x_1411_ = 32;
v___x_1412_ = lean_uint32_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint32_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1413_ = 9;
v___x_1414_ = lean_uint32_dec_eq(v___x_1410_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_dec(v___x_1409_);
lean_dec(v_col_1399_);
lean_dec(v_stop_1398_);
lean_dec(v_pos_1397_);
lean_del_object(v___x_1387_);
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___x_1400_;
goto v___jp_1379_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; 
lean_dec_ref(v___y_1396_);
v___x_1415_ = lean_unsigned_to_nat(4u);
v___x_1416_ = lean_nat_mod(v_col_1399_, v___x_1415_);
v___x_1417_ = lean_nat_sub(v___x_1415_, v___x_1416_);
lean_dec(v___x_1416_);
v___x_1418_ = lean_nat_dec_eq(v___x_1417_, v___x_1401_);
lean_dec(v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1422_; 
lean_dec(v___x_1409_);
v___x_1419_ = lean_nat_add(v_col_1399_, v___x_1401_);
lean_dec(v_col_1399_);
v___x_1420_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1420_, 0, v_pos_1397_);
lean_ctor_set(v___x_1420_, 1, v_stop_1398_);
lean_ctor_set(v___x_1420_, 2, v___x_1419_);
lean_ctor_set_uint8(v___x_1420_, sizeof(void*)*3, v___x_1414_);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 1, v___x_1420_);
lean_ctor_set(v___x_1387_, 0, v___x_1400_);
v___x_1422_ = v___x_1387_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v___x_1420_);
v___x_1422_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
lean_object* v___x_1423_; 
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
return v___x_1423_;
}
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1430_; 
lean_dec(v_pos_1397_);
v___x_1425_ = lean_string_utf8_next_fast(v_str_1404_, v___x_1409_);
lean_dec(v___x_1409_);
v___x_1426_ = lean_nat_sub(v___x_1425_, v_startInclusive_1405_);
v___x_1427_ = lean_nat_add(v_col_1399_, v___x_1401_);
lean_dec(v_col_1399_);
v___x_1428_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set(v___x_1428_, 1, v_stop_1398_);
lean_ctor_set(v___x_1428_, 2, v___x_1427_);
lean_ctor_set_uint8(v___x_1428_, sizeof(void*)*3, v___x_1412_);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 1, v___x_1428_);
lean_ctor_set(v___x_1387_, 0, v___x_1400_);
v___x_1430_ = v___x_1387_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v___x_1428_);
v___x_1430_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1431_; 
v___x_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
return v___x_1431_;
}
}
}
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1438_; 
lean_dec(v_pos_1397_);
lean_dec_ref(v___y_1396_);
v___x_1433_ = lean_string_utf8_next_fast(v_str_1404_, v___x_1409_);
lean_dec(v___x_1409_);
v___x_1434_ = lean_nat_sub(v___x_1433_, v_startInclusive_1405_);
v___x_1435_ = lean_nat_add(v_col_1399_, v___x_1401_);
lean_dec(v_col_1399_);
v___x_1436_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1436_, 0, v___x_1434_);
lean_ctor_set(v___x_1436_, 1, v_stop_1398_);
lean_ctor_set(v___x_1436_, 2, v___x_1435_);
lean_ctor_set_uint8(v___x_1436_, sizeof(void*)*3, v_decide_1408_);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 1, v___x_1436_);
lean_ctor_set(v___x_1387_, 0, v___x_1400_);
v___x_1438_ = v___x_1387_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
return v___x_1439_;
}
}
}
else
{
lean_dec(v_col_1399_);
lean_dec(v_stop_1398_);
lean_dec(v_pos_1397_);
lean_del_object(v___x_1387_);
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___x_1400_;
goto v___jp_1379_;
}
}
}
v___jp_1441_:
{
lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0);
v___x_1444_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1442_, v___x_1443_);
lean_dec(v___y_1442_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; 
lean_dec(v_col_1394_);
lean_dec(v_stop_1393_);
lean_dec(v_pos_1392_);
lean_del_object(v___x_1387_);
lean_dec_ref(v_after_1384_);
v___x_1445_ = lean_box(0);
return v___x_1445_;
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = lean_unsigned_to_nat(1u);
v___x_1447_ = lean_nat_add(v_pos_1392_, v___x_1446_);
v___x_1448_ = lean_nat_dec_le(v___x_1447_, v_stop_1393_);
lean_dec(v___x_1447_);
if (v___x_1448_ == 0)
{
lean_inc(v_pos_1392_);
v___y_1396_ = v_after_1384_;
v_pos_1397_ = v_pos_1392_;
v_stop_1398_ = v_stop_1393_;
v_col_1399_ = v_col_1394_;
goto v___jp_1395_;
}
else
{
lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1462_; 
v_isSharedCheck_1462_ = !lean_is_exclusive(v_after_1384_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; lean_object* v_unused_1464_; lean_object* v_unused_1465_; 
v_unused_1463_ = lean_ctor_get(v_after_1384_, 2);
lean_dec(v_unused_1463_);
v_unused_1464_ = lean_ctor_get(v_after_1384_, 1);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_after_1384_, 0);
lean_dec(v_unused_1465_);
v___x_1450_ = v_after_1384_;
v_isShared_1451_ = v_isSharedCheck_1462_;
goto v_resetjp_1449_;
}
else
{
lean_dec(v_after_1384_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1462_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v_str_1452_; lean_object* v_startInclusive_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; lean_object* v___x_1460_; 
v_str_1452_ = lean_ctor_get(v_s_1377_, 0);
v_startInclusive_1453_ = lean_ctor_get(v_s_1377_, 1);
v___x_1454_ = lean_nat_add(v_startInclusive_1453_, v_pos_1392_);
v___x_1455_ = lean_string_utf8_next_fast(v_str_1452_, v___x_1454_);
lean_dec(v___x_1454_);
v___x_1456_ = lean_nat_sub(v___x_1455_, v_startInclusive_1453_);
v___x_1457_ = lean_nat_add(v_col_1394_, v___x_1446_);
lean_dec(v_col_1394_);
v___x_1458_ = 0;
lean_inc(v___x_1457_);
lean_inc(v_stop_1393_);
lean_inc(v___x_1456_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 2, v___x_1457_);
lean_ctor_set(v___x_1450_, 0, v___x_1456_);
v___x_1460_ = v___x_1450_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_stop_1393_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v___x_1457_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_ctor_set_uint8(v___x_1460_, sizeof(void*)*3, v___x_1458_);
v___y_1396_ = v___x_1460_;
v_pos_1397_ = v___x_1456_;
v_stop_1398_ = v_stop_1393_;
v_col_1399_ = v___x_1457_;
goto v___jp_1395_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___boxed(lean_object* v_s_1481_, lean_object* v_line_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_1481_, v_line_1482_);
lean_dec_ref(v_s_1481_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(lean_object* v_endExclusive_1484_, lean_object* v_startInclusive_1485_, lean_object* v_s_1486_, lean_object* v_str_1487_, lean_object* v_afterMarker_1488_){
_start:
{
lean_object* v___y_1490_; lean_object* v_pos_1505_; lean_object* v_stop_1506_; lean_object* v_col_1507_; uint8_t v_partialTab_1508_; uint8_t v___x_1509_; 
v_pos_1505_ = lean_ctor_get(v_afterMarker_1488_, 0);
v_stop_1506_ = lean_ctor_get(v_afterMarker_1488_, 1);
v_col_1507_ = lean_ctor_get(v_afterMarker_1488_, 2);
v_partialTab_1508_ = lean_ctor_get_uint8(v_afterMarker_1488_, sizeof(void*)*3);
v___x_1509_ = lean_nat_dec_le(v_stop_1506_, v_pos_1505_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1510_ = lean_unsigned_to_nat(1u);
v___x_1511_ = lean_nat_add(v_pos_1505_, v___x_1510_);
v___x_1512_ = lean_nat_dec_le(v___x_1511_, v_stop_1506_);
lean_dec(v___x_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; 
lean_dec_ref(v_afterMarker_1488_);
v___x_1513_ = lean_box(0);
return v___x_1513_;
}
else
{
lean_object* v___x_1514_; uint8_t v_decide_1515_; 
v___x_1514_ = lean_nat_sub(v_endExclusive_1484_, v_startInclusive_1485_);
v_decide_1515_ = lean_nat_dec_eq(v_pos_1505_, v___x_1514_);
lean_dec(v___x_1514_);
if (v_decide_1515_ == 0)
{
lean_object* v___x_1516_; uint32_t v___x_1517_; uint32_t v___x_1518_; uint8_t v___x_1519_; 
v___x_1516_ = lean_nat_add(v_startInclusive_1485_, v_pos_1505_);
v___x_1517_ = lean_string_utf8_get_fast(v_str_1487_, v___x_1516_);
lean_dec(v___x_1516_);
v___x_1518_ = 32;
v___x_1519_ = lean_uint32_dec_eq(v___x_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
uint32_t v___x_1520_; uint8_t v___x_1521_; 
v___x_1520_ = 9;
v___x_1521_ = lean_uint32_dec_eq(v___x_1517_, v___x_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; 
lean_dec_ref(v_afterMarker_1488_);
v___x_1522_ = lean_box(0);
return v___x_1522_;
}
else
{
goto v___jp_1496_;
}
}
else
{
goto v___jp_1496_;
}
}
else
{
lean_object* v___x_1523_; 
lean_dec_ref(v_afterMarker_1488_);
v___x_1523_ = lean_box(0);
return v___x_1523_;
}
}
}
else
{
lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1533_; 
lean_inc(v_col_1507_);
lean_inc(v_stop_1506_);
lean_inc(v_pos_1505_);
v_isSharedCheck_1533_ = !lean_is_exclusive(v_afterMarker_1488_);
if (v_isSharedCheck_1533_ == 0)
{
lean_object* v_unused_1534_; lean_object* v_unused_1535_; lean_object* v_unused_1536_; 
v_unused_1534_ = lean_ctor_get(v_afterMarker_1488_, 2);
lean_dec(v_unused_1534_);
v_unused_1535_ = lean_ctor_get(v_afterMarker_1488_, 1);
lean_dec(v_unused_1535_);
v_unused_1536_ = lean_ctor_get(v_afterMarker_1488_, 0);
lean_dec(v_unused_1536_);
v___x_1525_ = v_afterMarker_1488_;
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
else
{
lean_dec(v_afterMarker_1488_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1530_; 
v___x_1527_ = lean_unsigned_to_nat(1u);
v___x_1528_ = lean_nat_add(v_col_1507_, v___x_1527_);
lean_dec(v_col_1507_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 2, v___x_1528_);
v___x_1530_ = v___x_1525_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_pos_1505_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v_stop_1506_);
lean_ctor_set(v_reuseFailAlloc_1532_, 2, v___x_1528_);
lean_ctor_set_uint8(v_reuseFailAlloc_1532_, sizeof(void*)*3, v_partialTab_1508_);
v___x_1530_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
return v___x_1531_;
}
}
}
v___jp_1489_:
{
lean_object* v___x_1491_; lean_object* v_fst_1492_; lean_object* v___x_1493_; 
v___x_1491_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_1486_, v_afterMarker_1488_, v___y_1490_);
v_fst_1492_ = lean_ctor_get(v___x_1491_, 0);
lean_inc(v_fst_1492_);
lean_dec_ref(v___x_1491_);
v___x_1493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1493_, 0, v_fst_1492_);
return v___x_1493_;
}
v___jp_1494_:
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_unsigned_to_nat(1u);
v___y_1490_ = v___x_1495_;
goto v___jp_1489_;
}
v___jp_1496_:
{
lean_object* v___x_1497_; lean_object* v_fst_1498_; lean_object* v_snd_1499_; lean_object* v_pos_1500_; lean_object* v_stop_1501_; uint8_t v___x_1502_; 
lean_inc_ref(v_afterMarker_1488_);
v___x_1497_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_1486_, v_afterMarker_1488_);
v_fst_1498_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_fst_1498_);
v_snd_1499_ = lean_ctor_get(v___x_1497_, 1);
lean_inc(v_snd_1499_);
lean_dec_ref(v___x_1497_);
v_pos_1500_ = lean_ctor_get(v_fst_1498_, 0);
lean_inc(v_pos_1500_);
v_stop_1501_ = lean_ctor_get(v_fst_1498_, 1);
lean_inc(v_stop_1501_);
lean_dec(v_fst_1498_);
v___x_1502_ = lean_nat_dec_le(v_stop_1501_, v_pos_1500_);
lean_dec(v_pos_1500_);
lean_dec(v_stop_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = lean_unsigned_to_nat(5u);
v___x_1504_ = lean_nat_dec_le(v___x_1503_, v_snd_1499_);
if (v___x_1504_ == 0)
{
v___y_1490_ = v_snd_1499_;
goto v___jp_1489_;
}
else
{
lean_dec(v_snd_1499_);
goto v___jp_1494_;
}
}
else
{
lean_dec(v_snd_1499_);
goto v___jp_1494_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0___boxed(lean_object* v_endExclusive_1537_, lean_object* v_startInclusive_1538_, lean_object* v_s_1539_, lean_object* v_str_1540_, lean_object* v_afterMarker_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1537_, v_startInclusive_1538_, v_s_1539_, v_str_1540_, v_afterMarker_1541_);
lean_dec_ref(v_str_1540_);
lean_dec_ref(v_s_1539_);
lean_dec(v_startInclusive_1538_);
lean_dec(v_endExclusive_1537_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(lean_object* v_s_1543_, uint32_t v___x_1544_, lean_object* v_a_1545_){
_start:
{
lean_object* v_snd_1546_; lean_object* v_fst_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1615_; 
v_snd_1546_ = lean_ctor_get(v_a_1545_, 1);
v_fst_1547_ = lean_ctor_get(v_a_1545_, 0);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_a_1545_);
if (v_isSharedCheck_1615_ == 0)
{
v___x_1549_ = v_a_1545_;
v_isShared_1550_ = v_isSharedCheck_1615_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_snd_1546_);
lean_inc(v_fst_1547_);
lean_dec(v_a_1545_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1615_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v_fst_1551_; lean_object* v_snd_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1614_; 
v_fst_1551_ = lean_ctor_get(v_snd_1546_, 0);
v_snd_1552_ = lean_ctor_get(v_snd_1546_, 1);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_snd_1546_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1554_ = v_snd_1546_;
v_isShared_1555_ = v_isSharedCheck_1614_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_snd_1552_);
lean_inc(v_fst_1551_);
lean_dec(v_snd_1546_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1614_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1568_ = lean_unsigned_to_nat(10u);
v___x_1569_ = lean_nat_dec_lt(v_fst_1551_, v___x_1568_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
lean_del_object(v___x_1554_);
lean_del_object(v___x_1549_);
v___x_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1570_, 0, v_fst_1551_);
lean_ctor_set(v___x_1570_, 1, v_snd_1552_);
v___x_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1571_, 0, v_fst_1547_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v___x_1572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
return v___x_1572_;
}
else
{
lean_object* v_pos_1573_; lean_object* v_stop_1574_; lean_object* v_col_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; uint8_t v___x_1578_; 
v_pos_1573_ = lean_ctor_get(v_fst_1547_, 0);
v_stop_1574_ = lean_ctor_get(v_fst_1547_, 1);
v_col_1575_ = lean_ctor_get(v_fst_1547_, 2);
v___x_1576_ = lean_unsigned_to_nat(1u);
v___x_1577_ = lean_nat_add(v_pos_1573_, v___x_1576_);
v___x_1578_ = lean_nat_dec_le(v___x_1577_, v_stop_1574_);
lean_dec(v___x_1577_);
if (v___x_1578_ == 0)
{
lean_del_object(v___x_1554_);
lean_del_object(v___x_1549_);
goto v___jp_1564_;
}
else
{
lean_object* v_str_1579_; lean_object* v_startInclusive_1580_; lean_object* v_endExclusive_1581_; lean_object* v___x_1582_; uint8_t v_decide_1583_; 
v_str_1579_ = lean_ctor_get(v_s_1543_, 0);
v_startInclusive_1580_ = lean_ctor_get(v_s_1543_, 1);
v_endExclusive_1581_ = lean_ctor_get(v_s_1543_, 2);
v___x_1582_ = lean_nat_sub(v_endExclusive_1581_, v_startInclusive_1580_);
v_decide_1583_ = lean_nat_dec_eq(v_pos_1573_, v___x_1582_);
lean_dec(v___x_1582_);
if (v_decide_1583_ == 0)
{
lean_object* v___x_1584_; uint32_t v___x_1585_; uint32_t v___x_1586_; uint8_t v___x_1587_; 
v___x_1584_ = lean_nat_add(v_startInclusive_1580_, v_pos_1573_);
v___x_1585_ = lean_string_utf8_get_fast(v_str_1579_, v___x_1584_);
v___x_1586_ = 48;
v___x_1587_ = lean_uint32_dec_le(v___x_1586_, v___x_1585_);
if (v___x_1587_ == 0)
{
lean_dec(v___x_1584_);
goto v___jp_1556_;
}
else
{
uint32_t v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = 57;
v___x_1589_ = lean_uint32_dec_le(v___x_1585_, v___x_1588_);
if (v___x_1589_ == 0)
{
lean_dec(v___x_1584_);
goto v___jp_1556_;
}
else
{
lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1610_; 
lean_inc(v_col_1575_);
lean_inc(v_stop_1574_);
lean_del_object(v___x_1554_);
lean_del_object(v___x_1549_);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_fst_1547_);
if (v_isSharedCheck_1610_ == 0)
{
lean_object* v_unused_1611_; lean_object* v_unused_1612_; lean_object* v_unused_1613_; 
v_unused_1611_ = lean_ctor_get(v_fst_1547_, 2);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_fst_1547_, 1);
lean_dec(v_unused_1612_);
v_unused_1613_ = lean_ctor_get(v_fst_1547_, 0);
lean_dec(v_unused_1613_);
v___x_1591_ = v_fst_1547_;
v_isShared_1592_ = v_isSharedCheck_1610_;
goto v_resetjp_1590_;
}
else
{
lean_dec(v_fst_1547_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1610_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
uint32_t v___x_1593_; uint8_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1605_; 
v___x_1593_ = 43;
v___x_1594_ = lean_uint32_dec_eq(v___x_1544_, v___x_1593_);
v___x_1595_ = lean_nat_mul(v_snd_1552_, v___x_1568_);
lean_dec(v_snd_1552_);
v___x_1596_ = lean_uint32_to_nat(v___x_1585_);
v___x_1597_ = lean_unsigned_to_nat(48u);
v___x_1598_ = lean_nat_sub(v___x_1596_, v___x_1597_);
lean_dec(v___x_1596_);
v___x_1599_ = lean_nat_add(v___x_1595_, v___x_1598_);
lean_dec(v___x_1598_);
lean_dec(v___x_1595_);
v___x_1600_ = lean_nat_add(v_fst_1551_, v___x_1576_);
lean_dec(v_fst_1551_);
v___x_1601_ = lean_string_utf8_next_fast(v_str_1579_, v___x_1584_);
lean_dec(v___x_1584_);
v___x_1602_ = lean_nat_sub(v___x_1601_, v_startInclusive_1580_);
v___x_1603_ = lean_nat_add(v_col_1575_, v___x_1576_);
lean_dec(v_col_1575_);
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 2, v___x_1603_);
lean_ctor_set(v___x_1591_, 0, v___x_1602_);
v___x_1605_ = v___x_1591_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1602_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_stop_1574_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v___x_1603_);
v___x_1605_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
lean_ctor_set_uint8(v___x_1605_, sizeof(void*)*3, v___x_1594_);
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1600_);
lean_ctor_set(v___x_1606_, 1, v___x_1599_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1605_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
v_a_1545_ = v___x_1607_;
goto _start;
}
}
}
}
}
else
{
lean_del_object(v___x_1554_);
lean_del_object(v___x_1549_);
goto v___jp_1564_;
}
}
}
v___jp_1556_:
{
lean_object* v___x_1558_; 
if (v_isShared_1555_ == 0)
{
v___x_1558_ = v___x_1554_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_fst_1551_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v_snd_1552_);
v___x_1558_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1560_; 
if (v_isShared_1550_ == 0)
{
lean_ctor_set(v___x_1549_, 1, v___x_1558_);
v___x_1560_ = v___x_1549_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_fst_1547_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v___x_1558_);
v___x_1560_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
lean_object* v___x_1561_; 
v___x_1561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1560_);
return v___x_1561_;
}
}
}
v___jp_1564_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1565_, 0, v_fst_1551_);
lean_ctor_set(v___x_1565_, 1, v_snd_1552_);
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v_fst_1547_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v___x_1567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1566_);
return v___x_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg___boxed(lean_object* v_s_1616_, lean_object* v___x_1617_, lean_object* v_a_1618_){
_start:
{
uint32_t v___x_8769__boxed_1619_; lean_object* v_res_1620_; 
v___x_8769__boxed_1619_ = lean_unbox_uint32(v___x_1617_);
lean_dec(v___x_1617_);
v_res_1620_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1616_, v___x_8769__boxed_1619_, v_a_1618_);
lean_dec_ref(v_s_1616_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(lean_object* v_s_1623_, lean_object* v_line_1624_){
_start:
{
lean_object* v_after_1625_; lean_object* v_indent_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1754_; 
v_after_1625_ = lean_ctor_get(v_line_1624_, 0);
v_indent_1626_ = lean_ctor_get(v_line_1624_, 1);
v_isSharedCheck_1754_ = !lean_is_exclusive(v_line_1624_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1628_ = v_line_1624_;
v_isShared_1629_ = v_isSharedCheck_1754_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_indent_1626_);
lean_inc(v_after_1625_);
lean_dec(v_line_1624_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1754_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = lean_unsigned_to_nat(3u);
v___x_1631_ = lean_nat_dec_le(v_indent_1626_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; 
lean_del_object(v___x_1628_);
lean_dec(v_indent_1626_);
lean_dec_ref(v_after_1625_);
v___x_1632_ = lean_box(0);
return v___x_1632_;
}
else
{
lean_object* v_pos_1633_; lean_object* v_stop_1634_; lean_object* v_col_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; 
v_pos_1633_ = lean_ctor_get(v_after_1625_, 0);
lean_inc(v_pos_1633_);
v_stop_1634_ = lean_ctor_get(v_after_1625_, 1);
v_col_1635_ = lean_ctor_get(v_after_1625_, 2);
v___x_1636_ = lean_unsigned_to_nat(1u);
v___x_1637_ = lean_nat_add(v_pos_1633_, v___x_1636_);
v___x_1638_ = lean_nat_dec_le(v___x_1637_, v_stop_1634_);
lean_dec(v___x_1637_);
if (v___x_1638_ == 0)
{
lean_object* v___x_1639_; 
lean_dec(v_pos_1633_);
lean_del_object(v___x_1628_);
lean_dec(v_indent_1626_);
lean_dec_ref(v_after_1625_);
v___x_1639_ = lean_box(0);
return v___x_1639_;
}
else
{
lean_object* v_str_1640_; lean_object* v_startInclusive_1641_; lean_object* v_endExclusive_1642_; lean_object* v___x_1643_; uint8_t v_decide_1644_; 
v_str_1640_ = lean_ctor_get(v_s_1623_, 0);
v_startInclusive_1641_ = lean_ctor_get(v_s_1623_, 1);
v_endExclusive_1642_ = lean_ctor_get(v_s_1623_, 2);
v___x_1643_ = lean_nat_sub(v_endExclusive_1642_, v_startInclusive_1641_);
v_decide_1644_ = lean_nat_dec_eq(v_pos_1633_, v___x_1643_);
if (v_decide_1644_ == 0)
{
lean_object* v___x_1645_; lean_object* v___y_1647_; lean_object* v___y_1648_; uint8_t v___y_1649_; lean_object* v___x_1665_; uint32_t v___x_1666_; uint32_t v___x_1667_; uint8_t v___x_1668_; 
v___x_1645_ = lean_nat_sub(v_col_1635_, v_indent_1626_);
lean_dec(v_indent_1626_);
v___x_1665_ = lean_nat_add(v_startInclusive_1641_, v_pos_1633_);
v___x_1666_ = lean_string_utf8_get_fast(v_str_1640_, v___x_1665_);
v___x_1667_ = 42;
v___x_1668_ = lean_uint32_dec_eq(v___x_1666_, v___x_1667_);
if (v___x_1668_ == 0)
{
uint32_t v___x_1679_; uint8_t v___x_1680_; 
v___x_1679_ = 45;
v___x_1680_ = lean_uint32_dec_eq(v___x_1666_, v___x_1679_);
if (v___x_1680_ == 0)
{
uint32_t v___x_1681_; uint8_t v___x_1682_; 
v___x_1681_ = 43;
v___x_1682_ = lean_uint32_dec_eq(v___x_1666_, v___x_1681_);
if (v___x_1682_ == 0)
{
uint32_t v___x_1683_; uint8_t v___x_1684_; 
lean_dec(v___x_1665_);
v___x_1683_ = 48;
v___x_1684_ = lean_uint32_dec_le(v___x_1683_, v___x_1666_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; 
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
lean_del_object(v___x_1628_);
lean_dec_ref(v_after_1625_);
v___x_1685_ = lean_box(0);
return v___x_1685_;
}
else
{
uint32_t v___x_1686_; uint8_t v___x_1687_; 
v___x_1686_ = 57;
v___x_1687_ = lean_uint32_dec_le(v___x_1666_, v___x_1686_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; 
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
lean_del_object(v___x_1628_);
lean_dec_ref(v_after_1625_);
v___x_1688_ = lean_box(0);
return v___x_1688_;
}
else
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1692_; 
v___x_1689_ = lean_unsigned_to_nat(0u);
v___x_1690_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___closed__0));
if (v_isShared_1629_ == 0)
{
lean_ctor_set(v___x_1628_, 1, v___x_1690_);
v___x_1692_ = v___x_1628_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_after_1625_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v___x_1690_);
v___x_1692_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_object* v___x_1693_; 
v___x_1693_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1623_, v___x_1666_, v___x_1692_);
if (lean_obj_tag(v___x_1693_) == 0)
{
lean_object* v___x_1694_; 
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
v___x_1694_ = lean_box(0);
return v___x_1694_;
}
else
{
lean_object* v_val_1695_; lean_object* v_snd_1696_; lean_object* v_fst_1697_; lean_object* v_fst_1698_; lean_object* v_snd_1699_; lean_object* v___y_1701_; lean_object* v___y_1702_; uint8_t v___y_1703_; uint8_t v___x_1719_; 
v_val_1695_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_val_1695_);
lean_dec_ref_known(v___x_1693_, 1);
v_snd_1696_ = lean_ctor_get(v_val_1695_, 1);
lean_inc(v_snd_1696_);
v_fst_1697_ = lean_ctor_get(v_val_1695_, 0);
lean_inc(v_fst_1697_);
lean_dec(v_val_1695_);
v_fst_1698_ = lean_ctor_get(v_snd_1696_, 0);
lean_inc(v_fst_1698_);
v_snd_1699_ = lean_ctor_get(v_snd_1696_, 1);
lean_inc(v_snd_1699_);
lean_dec(v_snd_1696_);
v___x_1719_ = lean_nat_dec_eq(v_fst_1698_, v___x_1689_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_unsigned_to_nat(9u);
v___x_1721_ = lean_nat_dec_le(v_fst_1698_, v___x_1720_);
lean_dec(v_fst_1698_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
lean_dec(v_snd_1699_);
lean_dec(v_fst_1697_);
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
v___x_1722_ = lean_box(0);
return v___x_1722_;
}
else
{
lean_object* v_pos_1723_; lean_object* v_stop_1724_; lean_object* v_col_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1750_; 
v_pos_1723_ = lean_ctor_get(v_fst_1697_, 0);
v_stop_1724_ = lean_ctor_get(v_fst_1697_, 1);
v_col_1725_ = lean_ctor_get(v_fst_1697_, 2);
v_isSharedCheck_1750_ = !lean_is_exclusive(v_fst_1697_);
if (v_isSharedCheck_1750_ == 0)
{
v___x_1727_ = v_fst_1697_;
v_isShared_1728_ = v_isSharedCheck_1750_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_col_1725_);
lean_inc(v_stop_1724_);
lean_inc(v_pos_1723_);
lean_dec(v_fst_1697_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1750_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; uint8_t v___x_1730_; 
v___x_1729_ = lean_nat_add(v_pos_1723_, v___x_1636_);
v___x_1730_ = lean_nat_dec_le(v___x_1729_, v_stop_1724_);
lean_dec(v___x_1729_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; 
lean_del_object(v___x_1727_);
lean_dec(v_col_1725_);
lean_dec(v_stop_1724_);
lean_dec(v_pos_1723_);
lean_dec(v_snd_1699_);
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
v___x_1731_ = lean_box(0);
return v___x_1731_;
}
else
{
uint8_t v_decide_1732_; 
v_decide_1732_ = lean_nat_dec_eq(v_pos_1723_, v___x_1643_);
lean_dec(v___x_1643_);
if (v_decide_1732_ == 0)
{
lean_object* v___x_1733_; uint32_t v___x_1734_; uint32_t v___x_1735_; uint8_t v___x_1736_; 
v___x_1733_ = lean_nat_add(v_startInclusive_1641_, v_pos_1723_);
lean_dec(v_pos_1723_);
v___x_1734_ = lean_string_utf8_get_fast(v_str_1640_, v___x_1733_);
v___x_1735_ = 46;
v___x_1736_ = lean_uint32_dec_eq(v___x_1734_, v___x_1735_);
if (v___x_1736_ == 0)
{
uint32_t v___x_1746_; uint8_t v___x_1747_; 
v___x_1746_ = 41;
v___x_1747_ = lean_uint32_dec_eq(v___x_1734_, v___x_1746_);
if (v___x_1747_ == 0)
{
lean_object* v___x_1748_; 
lean_dec(v___x_1733_);
lean_del_object(v___x_1727_);
lean_dec(v_col_1725_);
lean_dec(v_stop_1724_);
lean_dec(v_snd_1699_);
lean_dec(v___x_1645_);
lean_dec(v_pos_1633_);
v___x_1748_ = lean_box(0);
return v___x_1748_;
}
else
{
goto v___jp_1737_;
}
}
else
{
goto v___jp_1737_;
}
v___jp_1737_:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1738_ = lean_string_utf8_next_fast(v_str_1640_, v___x_1733_);
lean_dec(v___x_1733_);
v___x_1739_ = lean_nat_sub(v___x_1738_, v_startInclusive_1641_);
v___x_1740_ = lean_nat_add(v_col_1725_, v___x_1636_);
lean_dec(v_col_1725_);
lean_inc(v___x_1739_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 2, v___x_1740_);
lean_ctor_set(v___x_1727_, 0, v___x_1739_);
v___x_1742_ = v___x_1727_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_stop_1724_);
lean_ctor_set(v_reuseFailAlloc_1745_, 2, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
lean_ctor_set_uint8(v___x_1742_, sizeof(void*)*3, v___x_1682_);
if (v___x_1736_ == 0)
{
uint8_t v___x_1743_; 
v___x_1743_ = 1;
v___y_1701_ = v___x_1739_;
v___y_1702_ = v___x_1742_;
v___y_1703_ = v___x_1743_;
goto v___jp_1700_;
}
else
{
uint8_t v___x_1744_; 
v___x_1744_ = 0;
v___y_1701_ = v___x_1739_;
v___y_1702_ = v___x_1742_;
v___y_1703_ = v___x_1744_;
goto v___jp_1700_;
}
}
}
}
else
{
lean_object* v___x_1749_; 
lean_del_object(v___x_1727_);
lean_dec(v_col_1725_);
lean_dec(v_stop_1724_);
lean_dec(v_pos_1723_);
lean_dec(v_snd_1699_);
lean_dec(v___x_1645_);
lean_dec(v_pos_1633_);
v___x_1749_ = lean_box(0);
return v___x_1749_;
}
}
}
}
}
else
{
lean_object* v___x_1751_; 
lean_dec(v_snd_1699_);
lean_dec(v_fst_1698_);
lean_dec(v_fst_1697_);
lean_dec(v___x_1645_);
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
v___x_1751_ = lean_box(0);
return v___x_1751_;
}
v___jp_1700_:
{
lean_object* v___x_1704_; 
v___x_1704_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1642_, v_startInclusive_1641_, v_s_1623_, v_str_1640_, v___y_1702_);
if (lean_obj_tag(v___x_1704_) == 0)
{
lean_object* v___x_1705_; 
lean_dec(v___y_1701_);
lean_dec(v_snd_1699_);
lean_dec(v___x_1645_);
lean_dec(v_pos_1633_);
v___x_1705_ = lean_box(0);
return v___x_1705_;
}
else
{
lean_object* v_val_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1718_; 
v_val_1706_ = lean_ctor_get(v___x_1704_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1704_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1708_ = v___x_1704_;
v_isShared_1709_ = v_isSharedCheck_1718_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_val_1706_);
lean_dec(v___x_1704_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1718_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v_col_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1716_; 
v_col_1710_ = lean_ctor_get(v_val_1706_, 2);
v___x_1711_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1633_, v___y_1701_);
v___x_1712_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_1712_, 0, v_snd_1699_);
lean_ctor_set_uint8(v___x_1712_, sizeof(void*)*1, v___y_1703_);
v___x_1713_ = lean_nat_sub(v_col_1710_, v___x_1645_);
lean_dec(v___x_1645_);
v___x_1714_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1711_);
lean_ctor_set(v___x_1714_, 1, v_val_1706_);
lean_ctor_set(v___x_1714_, 2, v___x_1712_);
lean_ctor_set(v___x_1714_, 3, v___x_1713_);
if (v_isShared_1709_ == 0)
{
lean_ctor_set(v___x_1708_, 0, v___x_1714_);
v___x_1716_ = v___x_1708_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___x_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
}
}
}
}
}
}
else
{
lean_inc(v_col_1635_);
lean_inc(v_stop_1634_);
lean_dec(v___x_1643_);
lean_del_object(v___x_1628_);
lean_dec_ref(v_after_1625_);
goto v___jp_1669_;
}
}
else
{
lean_inc(v_col_1635_);
lean_inc(v_stop_1634_);
lean_dec(v___x_1643_);
lean_del_object(v___x_1628_);
lean_dec_ref(v_after_1625_);
goto v___jp_1669_;
}
}
else
{
lean_inc(v_col_1635_);
lean_inc(v_stop_1634_);
lean_dec(v___x_1643_);
lean_del_object(v___x_1628_);
lean_dec_ref(v_after_1625_);
goto v___jp_1669_;
}
v___jp_1646_:
{
lean_object* v___x_1650_; 
v___x_1650_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1642_, v_startInclusive_1641_, v_s_1623_, v_str_1640_, v___y_1648_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_object* v___x_1651_; 
lean_dec(v___y_1647_);
lean_dec(v___x_1645_);
lean_dec(v_pos_1633_);
v___x_1651_ = lean_box(0);
return v___x_1651_;
}
else
{
lean_object* v_val_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1664_; 
v_val_1652_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1654_ = v___x_1650_;
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_val_1652_);
lean_dec(v___x_1650_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1664_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v_col_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1662_; 
v_col_1656_ = lean_ctor_get(v_val_1652_, 2);
v___x_1657_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1633_, v___y_1647_);
v___x_1658_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_1658_, 0, v___y_1649_);
v___x_1659_ = lean_nat_sub(v_col_1656_, v___x_1645_);
lean_dec(v___x_1645_);
v___x_1660_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1657_);
lean_ctor_set(v___x_1660_, 1, v_val_1652_);
lean_ctor_set(v___x_1660_, 2, v___x_1658_);
lean_ctor_set(v___x_1660_, 3, v___x_1659_);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1660_);
v___x_1662_ = v___x_1654_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
v___jp_1669_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
v___x_1670_ = lean_string_utf8_next_fast(v_str_1640_, v___x_1665_);
lean_dec(v___x_1665_);
v___x_1671_ = lean_nat_sub(v___x_1670_, v_startInclusive_1641_);
v___x_1672_ = lean_nat_add(v_col_1635_, v___x_1636_);
lean_dec(v_col_1635_);
lean_inc(v___x_1671_);
v___x_1673_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1673_, 0, v___x_1671_);
lean_ctor_set(v___x_1673_, 1, v_stop_1634_);
lean_ctor_set(v___x_1673_, 2, v___x_1672_);
lean_ctor_set_uint8(v___x_1673_, sizeof(void*)*3, v_decide_1644_);
if (v___x_1668_ == 0)
{
uint32_t v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = 45;
v___x_1675_ = lean_uint32_dec_eq(v___x_1666_, v___x_1674_);
if (v___x_1675_ == 0)
{
uint8_t v___x_1676_; 
v___x_1676_ = 2;
v___y_1647_ = v___x_1671_;
v___y_1648_ = v___x_1673_;
v___y_1649_ = v___x_1676_;
goto v___jp_1646_;
}
else
{
uint8_t v___x_1677_; 
v___x_1677_ = 1;
v___y_1647_ = v___x_1671_;
v___y_1648_ = v___x_1673_;
v___y_1649_ = v___x_1677_;
goto v___jp_1646_;
}
}
else
{
uint8_t v___x_1678_; 
v___x_1678_ = 0;
v___y_1647_ = v___x_1671_;
v___y_1648_ = v___x_1673_;
v___y_1649_ = v___x_1678_;
goto v___jp_1646_;
}
}
}
else
{
lean_object* v___x_1753_; 
lean_dec(v___x_1643_);
lean_dec(v_pos_1633_);
lean_del_object(v___x_1628_);
lean_dec(v_indent_1626_);
lean_dec_ref(v_after_1625_);
v___x_1753_ = lean_box(0);
return v___x_1753_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___boxed(lean_object* v_s_1755_, lean_object* v_line_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_1755_, v_line_1756_);
lean_dec_ref(v_s_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0(lean_object* v_s_1758_, uint32_t v___x_1759_, lean_object* v_inst_1760_, lean_object* v_a_1761_){
_start:
{
lean_object* v___x_1762_; 
v___x_1762_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1758_, v___x_1759_, v_a_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___boxed(lean_object* v_s_1763_, lean_object* v___x_1764_, lean_object* v_inst_1765_, lean_object* v_a_1766_){
_start:
{
uint32_t v___x_9130__boxed_1767_; lean_object* v_res_1768_; 
v___x_9130__boxed_1767_ = lean_unbox_uint32(v___x_1764_);
lean_dec(v___x_1764_);
v_res_1768_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0(v_s_1763_, v___x_9130__boxed_1767_, v_inst_1765_, v_a_1766_);
lean_dec_ref(v_s_1763_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(lean_object* v_s_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_fst_1771_; lean_object* v_snd_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1816_; 
v_fst_1771_ = lean_ctor_get(v_a_1770_, 0);
v_snd_1772_ = lean_ctor_get(v_a_1770_, 1);
v_isSharedCheck_1816_ = !lean_is_exclusive(v_a_1770_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1774_ = v_a_1770_;
v_isShared_1775_ = v_isSharedCheck_1816_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_snd_1772_);
lean_inc(v_fst_1771_);
lean_dec(v_a_1770_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1816_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v_pos_1776_; lean_object* v_stop_1777_; lean_object* v_col_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; uint8_t v___x_1781_; 
v_pos_1776_ = lean_ctor_get(v_fst_1771_, 0);
v_stop_1777_ = lean_ctor_get(v_fst_1771_, 1);
v_col_1778_ = lean_ctor_get(v_fst_1771_, 2);
v___x_1779_ = lean_unsigned_to_nat(1u);
v___x_1780_ = lean_nat_add(v_pos_1776_, v___x_1779_);
v___x_1781_ = lean_nat_dec_le(v___x_1780_, v_stop_1777_);
lean_dec(v___x_1780_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1783_; 
if (v_isShared_1775_ == 0)
{
v___x_1783_ = v___x_1774_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v_fst_1771_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_snd_1772_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
return v___x_1783_;
}
}
else
{
lean_object* v_str_1785_; lean_object* v_startInclusive_1786_; lean_object* v___x_1787_; uint32_t v___x_1799_; uint32_t v___x_1812_; uint8_t v___x_1813_; 
v_str_1785_ = lean_ctor_get(v_s_1769_, 0);
v_startInclusive_1786_ = lean_ctor_get(v_s_1769_, 1);
v___x_1787_ = lean_nat_add(v_startInclusive_1786_, v_pos_1776_);
v___x_1799_ = lean_string_utf8_get_fast(v_str_1785_, v___x_1787_);
v___x_1812_ = 65;
v___x_1813_ = lean_uint32_dec_le(v___x_1812_, v___x_1799_);
if (v___x_1813_ == 0)
{
goto v___jp_1807_;
}
else
{
uint32_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = 90;
v___x_1815_ = lean_uint32_dec_le(v___x_1799_, v___x_1814_);
if (v___x_1815_ == 0)
{
goto v___jp_1807_;
}
else
{
lean_inc(v_col_1778_);
lean_inc(v_stop_1777_);
lean_dec(v_fst_1771_);
goto v___jp_1788_;
}
}
v___jp_1788_:
{
uint8_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1796_; 
v___x_1789_ = 0;
v___x_1790_ = lean_nat_add(v_snd_1772_, v___x_1779_);
lean_dec(v_snd_1772_);
v___x_1791_ = lean_string_utf8_next_fast(v_str_1785_, v___x_1787_);
lean_dec(v___x_1787_);
v___x_1792_ = lean_nat_sub(v___x_1791_, v_startInclusive_1786_);
v___x_1793_ = lean_nat_add(v_col_1778_, v___x_1779_);
lean_dec(v_col_1778_);
v___x_1794_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1794_, 0, v___x_1792_);
lean_ctor_set(v___x_1794_, 1, v_stop_1777_);
lean_ctor_set(v___x_1794_, 2, v___x_1793_);
lean_ctor_set_uint8(v___x_1794_, sizeof(void*)*3, v___x_1789_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 1, v___x_1790_);
lean_ctor_set(v___x_1774_, 0, v___x_1794_);
v___x_1796_ = v___x_1774_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___x_1794_);
lean_ctor_set(v_reuseFailAlloc_1798_, 1, v___x_1790_);
v___x_1796_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
v_a_1770_ = v___x_1796_;
goto _start;
}
}
v___jp_1800_:
{
uint32_t v___x_1801_; uint8_t v___x_1802_; 
v___x_1801_ = 48;
v___x_1802_ = lean_uint32_dec_le(v___x_1801_, v___x_1799_);
if (v___x_1802_ == 0)
{
lean_object* v___x_1803_; 
lean_dec(v___x_1787_);
lean_del_object(v___x_1774_);
v___x_1803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1803_, 0, v_fst_1771_);
lean_ctor_set(v___x_1803_, 1, v_snd_1772_);
return v___x_1803_;
}
else
{
uint32_t v___x_1804_; uint8_t v___x_1805_; 
v___x_1804_ = 57;
v___x_1805_ = lean_uint32_dec_le(v___x_1799_, v___x_1804_);
if (v___x_1805_ == 0)
{
lean_object* v___x_1806_; 
lean_dec(v___x_1787_);
lean_del_object(v___x_1774_);
v___x_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1806_, 0, v_fst_1771_);
lean_ctor_set(v___x_1806_, 1, v_snd_1772_);
return v___x_1806_;
}
else
{
lean_inc(v_col_1778_);
lean_inc(v_stop_1777_);
lean_dec(v_fst_1771_);
goto v___jp_1788_;
}
}
}
v___jp_1807_:
{
uint32_t v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = 97;
v___x_1809_ = lean_uint32_dec_le(v___x_1808_, v___x_1799_);
if (v___x_1809_ == 0)
{
goto v___jp_1800_;
}
else
{
uint32_t v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = 122;
v___x_1811_ = lean_uint32_dec_le(v___x_1799_, v___x_1810_);
if (v___x_1811_ == 0)
{
goto v___jp_1800_;
}
else
{
lean_inc(v_col_1778_);
lean_inc(v_stop_1777_);
lean_dec(v_fst_1771_);
goto v___jp_1788_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg___boxed(lean_object* v_s_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_1817_, v_a_1818_);
lean_dec_ref(v_s_1817_);
return v_res_1819_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1(void){
_start:
{
uint32_t v___x_1833_; lean_object* v___x_1834_; 
v___x_1833_ = 47;
v___x_1834_ = lean_box_uint32(v___x_1833_);
return v___x_1834_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5(void){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1;
v___x_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
return v___x_1836_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1(void){
_start:
{
uint32_t v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = 60;
v___x_1849_ = lean_box_uint32(v___x_1848_);
return v___x_1849_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11(void){
_start:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1850_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1;
v___x_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(lean_object* v_s_1852_, lean_object* v_line_1853_){
_start:
{
uint32_t v___y_1857_; lean_object* v_after_1868_; lean_object* v_indent_1869_; lean_object* v___x_1871_; uint8_t v_isShared_1872_; uint8_t v_isSharedCheck_2094_; 
v_after_1868_ = lean_ctor_get(v_line_1853_, 0);
v_indent_1869_ = lean_ctor_get(v_line_1853_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_line_1853_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_1871_ = v_line_1853_;
v_isShared_1872_ = v_isSharedCheck_2094_;
goto v_resetjp_1870_;
}
else
{
lean_inc(v_indent_1869_);
lean_inc(v_after_1868_);
lean_dec(v_line_1853_);
v___x_1871_ = lean_box(0);
v_isShared_1872_ = v_isSharedCheck_2094_;
goto v_resetjp_1870_;
}
v___jp_1854_:
{
lean_object* v___x_1855_; 
v___x_1855_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__0));
return v___x_1855_;
}
v___jp_1856_:
{
uint32_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 97;
v___x_1859_ = lean_uint32_dec_le(v___x_1858_, v___y_1857_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_box(0);
return v___x_1860_;
}
else
{
uint32_t v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = 122;
v___x_1862_ = lean_uint32_dec_le(v___y_1857_, v___x_1861_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_box(0);
return v___x_1863_;
}
else
{
goto v___jp_1854_;
}
}
}
v___jp_1864_:
{
lean_object* v___x_1865_; 
v___x_1865_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__1));
return v___x_1865_;
}
v___jp_1866_:
{
lean_object* v___x_1867_; 
v___x_1867_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__2));
return v___x_1867_;
}
v_resetjp_1870_:
{
lean_object* v___x_1873_; uint8_t v___x_1874_; 
v___x_1873_ = lean_unsigned_to_nat(3u);
v___x_1874_ = lean_nat_dec_le(v_indent_1869_, v___x_1873_);
lean_dec(v_indent_1869_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; 
lean_del_object(v___x_1871_);
lean_dec_ref(v_after_1868_);
v___x_1875_ = lean_box(0);
return v___x_1875_;
}
else
{
lean_object* v_pos_1876_; lean_object* v_stop_1877_; lean_object* v_col_1878_; lean_object* v___y_1880_; uint8_t v___y_1881_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; lean_object* v___y_1896_; uint8_t v___y_1897_; lean_object* v___y_1903_; lean_object* v___y_1904_; uint8_t v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; uint8_t v___y_1909_; lean_object* v___y_1914_; lean_object* v___y_1915_; uint8_t v___y_1916_; uint8_t v___y_1917_; lean_object* v___y_1945_; lean_object* v___y_1946_; uint8_t v___y_1947_; uint32_t v___y_1948_; lean_object* v___y_1956_; uint8_t v___y_1957_; lean_object* v___y_1958_; lean_object* v_pos_1959_; lean_object* v_stop_1960_; lean_object* v___y_1978_; lean_object* v___y_1979_; lean_object* v___y_1999_; lean_object* v_pos_2000_; lean_object* v_stop_2001_; lean_object* v___y_2017_; lean_object* v_pos_2018_; lean_object* v_stop_2019_; lean_object* v___y_2056_; lean_object* v___x_2080_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
v_pos_1876_ = lean_ctor_get(v_after_1868_, 0);
lean_inc(v_pos_1876_);
v_stop_1877_ = lean_ctor_get(v_after_1868_, 1);
lean_inc(v_stop_1877_);
v_col_1878_ = lean_ctor_get(v_after_1868_, 2);
v___x_2080_ = lean_unsigned_to_nat(1u);
v___x_2081_ = lean_nat_add(v_pos_1876_, v___x_2080_);
v___x_2082_ = lean_nat_dec_le(v___x_2081_, v_stop_1877_);
lean_dec(v___x_2081_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2083_; 
v___x_2083_ = lean_box(0);
v___y_2056_ = v___x_2083_;
goto v___jp_2055_;
}
else
{
lean_object* v_str_2084_; lean_object* v_startInclusive_2085_; lean_object* v_endExclusive_2086_; lean_object* v___x_2087_; uint8_t v_decide_2088_; 
v_str_2084_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_2085_ = lean_ctor_get(v_s_1852_, 1);
v_endExclusive_2086_ = lean_ctor_get(v_s_1852_, 2);
v___x_2087_ = lean_nat_sub(v_endExclusive_2086_, v_startInclusive_2085_);
v_decide_2088_ = lean_nat_dec_eq(v_pos_1876_, v___x_2087_);
lean_dec(v___x_2087_);
if (v_decide_2088_ == 0)
{
lean_object* v___x_2089_; uint32_t v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2089_ = lean_nat_add(v_startInclusive_2085_, v_pos_1876_);
v___x_2090_ = lean_string_utf8_get_fast(v_str_2084_, v___x_2089_);
lean_dec(v___x_2089_);
v___x_2091_ = lean_box_uint32(v___x_2090_);
v___x_2092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
v___y_2056_ = v___x_2092_;
goto v___jp_2055_;
}
else
{
lean_object* v___x_2093_; 
v___x_2093_ = lean_box(0);
v___y_2056_ = v___x_2093_;
goto v___jp_2055_;
}
}
v___jp_1879_:
{
lean_object* v_pos_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
v_pos_1882_ = lean_ctor_get(v___y_1880_, 0);
lean_inc(v_pos_1882_);
lean_dec_ref(v___y_1880_);
v___x_1883_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1882_, v_stop_1877_);
v___x_1884_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_1883_);
v___x_1885_ = l_Lean_Markdown_InlineSource_ofLines(v_s_1852_, v___x_1884_);
v___x_1886_ = l_Lean_Markdown_InlineSource_startPos___redArg(v___x_1885_);
v___x_1887_ = l_Lean_Markdown_InlineSource_stopPos___redArg(v___x_1885_);
v___x_1888_ = l_Lean_Markdown_InlineSource_cursor___redArg(v___x_1885_, v___x_1886_, v___x_1887_);
v___x_1889_ = l_Lean_Markdown_parseCompleteTagLine_x3f(v_s_1852_, v___x_1888_);
if (lean_obj_tag(v___x_1889_) == 0)
{
if (v___y_1881_ == 0)
{
lean_object* v___x_1890_; 
v___x_1890_ = lean_box(0);
return v___x_1890_;
}
else
{
goto v___jp_1866_;
}
}
else
{
lean_dec_ref_known(v___x_1889_, 1);
goto v___jp_1866_;
}
}
v___jp_1891_:
{
uint8_t v___x_1898_; 
v___x_1898_ = l_Lean_Markdown_isBlockTagName(v_s_1852_, v___y_1894_);
if (v___x_1898_ == 0)
{
lean_dec(v___y_1893_);
lean_dec(v___y_1892_);
v___y_1880_ = v___y_1896_;
v___y_1881_ = v___x_1898_;
goto v___jp_1879_;
}
else
{
if (v___y_1895_ == 0)
{
lean_object* v___x_1899_; lean_object* v___x_1900_; uint8_t v___x_1901_; 
v___x_1899_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_1893_, v___y_1892_);
v___x_1900_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__3));
v___x_1901_ = l_Lean_Markdown_startsWithAscii(v_s_1852_, v___x_1899_, v___x_1900_, v___y_1897_);
if (v___x_1901_ == 0)
{
v___y_1880_ = v___y_1896_;
v___y_1881_ = v___x_1901_;
goto v___jp_1879_;
}
else
{
lean_dec_ref(v___y_1896_);
lean_dec(v_stop_1877_);
goto v___jp_1864_;
}
}
else
{
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1893_);
lean_dec(v___y_1892_);
lean_dec(v_stop_1877_);
goto v___jp_1864_;
}
}
}
v___jp_1902_:
{
if (v___y_1908_ == 0)
{
if (v___y_1905_ == 0)
{
v___y_1892_ = v___y_1903_;
v___y_1893_ = v___y_1904_;
v___y_1894_ = v___y_1906_;
v___y_1895_ = v___y_1909_;
v___y_1896_ = v___y_1907_;
v___y_1897_ = v___y_1905_;
goto v___jp_1891_;
}
else
{
if (v___y_1909_ == 0)
{
v___y_1892_ = v___y_1903_;
v___y_1893_ = v___y_1904_;
v___y_1894_ = v___y_1906_;
v___y_1895_ = v___y_1909_;
v___y_1896_ = v___y_1907_;
v___y_1897_ = v___y_1909_;
goto v___jp_1891_;
}
else
{
uint8_t v___x_1910_; 
lean_inc_ref(v___y_1906_);
v___x_1910_ = l_Lean_Markdown_isRawTextTagName(v_s_1852_, v___y_1906_);
if (v___x_1910_ == 0)
{
v___y_1892_ = v___y_1903_;
v___y_1893_ = v___y_1904_;
v___y_1894_ = v___y_1906_;
v___y_1895_ = v___y_1909_;
v___y_1896_ = v___y_1907_;
v___y_1897_ = v___x_1910_;
goto v___jp_1891_;
}
else
{
lean_object* v___x_1911_; 
lean_dec_ref(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec(v_stop_1877_);
v___x_1911_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__4));
return v___x_1911_;
}
}
}
}
else
{
uint8_t v___x_1912_; 
v___x_1912_ = 0;
v___y_1892_ = v___y_1903_;
v___y_1893_ = v___y_1904_;
v___y_1894_ = v___y_1906_;
v___y_1895_ = v___y_1909_;
v___y_1896_ = v___y_1907_;
v___y_1897_ = v___x_1912_;
goto v___jp_1891_;
}
}
v___jp_1913_:
{
lean_object* v_count_1918_; lean_object* v___x_1920_; 
v_count_1918_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___y_1915_);
if (v_isShared_1872_ == 0)
{
lean_ctor_set(v___x_1871_, 1, v_count_1918_);
lean_ctor_set(v___x_1871_, 0, v___y_1915_);
v___x_1920_ = v___x_1871_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___y_1915_);
lean_ctor_set(v_reuseFailAlloc_1943_, 1, v_count_1918_);
v___x_1920_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1921_; lean_object* v_fst_1922_; lean_object* v_pos_1923_; lean_object* v_pos_1924_; lean_object* v_stop_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1921_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_1852_, v___x_1920_);
v_fst_1922_ = lean_ctor_get(v___x_1921_, 0);
lean_inc(v_fst_1922_);
lean_dec_ref(v___x_1921_);
v_pos_1923_ = lean_ctor_get(v___y_1915_, 0);
lean_inc(v_pos_1923_);
lean_dec_ref(v___y_1915_);
v_pos_1924_ = lean_ctor_get(v_fst_1922_, 0);
lean_inc_n(v_pos_1924_, 2);
v_stop_1925_ = lean_ctor_get(v_fst_1922_, 1);
lean_inc(v_stop_1925_);
lean_dec(v_fst_1922_);
v___x_1926_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1923_, v_pos_1924_);
v___x_1927_ = lean_unsigned_to_nat(1u);
v___x_1928_ = lean_nat_add(v_pos_1924_, v___x_1927_);
v___x_1929_ = lean_nat_dec_le(v___x_1928_, v_stop_1925_);
lean_dec(v___x_1928_);
if (v___x_1929_ == 0)
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1874_;
goto v___jp_1902_;
}
else
{
lean_object* v_str_1930_; lean_object* v_startInclusive_1931_; lean_object* v_endExclusive_1932_; lean_object* v___x_1933_; uint8_t v_decide_1934_; 
v_str_1930_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_1931_ = lean_ctor_get(v_s_1852_, 1);
v_endExclusive_1932_ = lean_ctor_get(v_s_1852_, 2);
v___x_1933_ = lean_nat_sub(v_endExclusive_1932_, v_startInclusive_1931_);
v_decide_1934_ = lean_nat_dec_eq(v_pos_1924_, v___x_1933_);
lean_dec(v___x_1933_);
if (v_decide_1934_ == 0)
{
lean_object* v___x_1935_; uint32_t v___x_1936_; uint32_t v___x_1937_; uint8_t v___x_1938_; 
v___x_1935_ = lean_nat_add(v_startInclusive_1931_, v_pos_1924_);
v___x_1936_ = lean_string_utf8_get_fast(v_str_1930_, v___x_1935_);
lean_dec(v___x_1935_);
v___x_1937_ = 32;
v___x_1938_ = lean_uint32_dec_eq(v___x_1936_, v___x_1937_);
if (v___x_1938_ == 0)
{
uint32_t v___x_1939_; uint8_t v___x_1940_; 
v___x_1939_ = 9;
v___x_1940_ = lean_uint32_dec_eq(v___x_1936_, v___x_1939_);
if (v___x_1940_ == 0)
{
uint32_t v___x_1941_; uint8_t v___x_1942_; 
v___x_1941_ = 62;
v___x_1942_ = lean_uint32_dec_eq(v___x_1936_, v___x_1941_);
if (v___x_1942_ == 0)
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1942_;
goto v___jp_1902_;
}
else
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1874_;
goto v___jp_1902_;
}
}
else
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1874_;
goto v___jp_1902_;
}
}
else
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1874_;
goto v___jp_1902_;
}
}
else
{
v___y_1903_ = v_stop_1925_;
v___y_1904_ = v_pos_1924_;
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___x_1926_;
v___y_1907_ = v___y_1914_;
v___y_1908_ = v___y_1916_;
v___y_1909_ = v___x_1874_;
goto v___jp_1902_;
}
}
}
}
v___jp_1944_:
{
uint32_t v___x_1949_; uint8_t v___x_1950_; 
v___x_1949_ = 97;
v___x_1950_ = lean_uint32_dec_le(v___x_1949_, v___y_1948_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1951_; 
lean_dec_ref(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_1951_ = lean_box(0);
return v___x_1951_;
}
else
{
uint32_t v___x_1952_; uint8_t v___x_1953_; 
v___x_1952_ = 122;
v___x_1953_ = lean_uint32_dec_le(v___y_1948_, v___x_1952_);
if (v___x_1953_ == 0)
{
lean_object* v___x_1954_; 
lean_dec_ref(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_1954_ = lean_box(0);
return v___x_1954_;
}
else
{
v___y_1914_ = v___y_1946_;
v___y_1915_ = v___y_1945_;
v___y_1916_ = v___y_1947_;
v___y_1917_ = v___x_1953_;
goto v___jp_1913_;
}
}
}
v___jp_1955_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1961_ = lean_unsigned_to_nat(1u);
v___x_1962_ = lean_nat_add(v_pos_1959_, v___x_1961_);
v___x_1963_ = lean_nat_dec_le(v___x_1962_, v_stop_1960_);
lean_dec(v_stop_1960_);
lean_dec(v___x_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; 
lean_dec(v_pos_1959_);
lean_dec_ref(v___y_1958_);
lean_dec_ref(v___y_1956_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_1964_ = lean_box(0);
return v___x_1964_;
}
else
{
lean_object* v_str_1965_; lean_object* v_startInclusive_1966_; lean_object* v_endExclusive_1967_; lean_object* v___x_1968_; uint8_t v_decide_1969_; 
v_str_1965_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_1966_ = lean_ctor_get(v_s_1852_, 1);
v_endExclusive_1967_ = lean_ctor_get(v_s_1852_, 2);
v___x_1968_ = lean_nat_sub(v_endExclusive_1967_, v_startInclusive_1966_);
v_decide_1969_ = lean_nat_dec_eq(v_pos_1959_, v___x_1968_);
lean_dec(v___x_1968_);
if (v_decide_1969_ == 0)
{
lean_object* v___x_1970_; uint32_t v___x_1971_; uint32_t v___x_1972_; uint8_t v___x_1973_; 
v___x_1970_ = lean_nat_add(v_startInclusive_1966_, v_pos_1959_);
lean_dec(v_pos_1959_);
v___x_1971_ = lean_string_utf8_get_fast(v_str_1965_, v___x_1970_);
lean_dec(v___x_1970_);
v___x_1972_ = 65;
v___x_1973_ = lean_uint32_dec_le(v___x_1972_, v___x_1971_);
if (v___x_1973_ == 0)
{
v___y_1945_ = v___y_1958_;
v___y_1946_ = v___y_1956_;
v___y_1947_ = v___y_1957_;
v___y_1948_ = v___x_1971_;
goto v___jp_1944_;
}
else
{
uint32_t v___x_1974_; uint8_t v___x_1975_; 
v___x_1974_ = 90;
v___x_1975_ = lean_uint32_dec_le(v___x_1971_, v___x_1974_);
if (v___x_1975_ == 0)
{
v___y_1945_ = v___y_1958_;
v___y_1946_ = v___y_1956_;
v___y_1947_ = v___y_1957_;
v___y_1948_ = v___x_1971_;
goto v___jp_1944_;
}
else
{
v___y_1914_ = v___y_1956_;
v___y_1915_ = v___y_1958_;
v___y_1916_ = v___y_1957_;
v___y_1917_ = v___x_1975_;
goto v___jp_1913_;
}
}
}
else
{
lean_object* v___x_1976_; 
lean_dec(v_pos_1959_);
lean_dec_ref(v___y_1958_);
lean_dec_ref(v___y_1956_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_1976_ = lean_box(0);
return v___x_1976_;
}
}
}
v___jp_1977_:
{
lean_object* v___x_1980_; uint8_t v___x_1981_; 
v___x_1980_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5);
v___x_1981_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1979_, v___x_1980_);
lean_dec(v___y_1979_);
if (v___x_1981_ == 0)
{
lean_object* v_pos_1982_; lean_object* v_stop_1983_; 
v_pos_1982_ = lean_ctor_get(v___y_1978_, 0);
lean_inc(v_pos_1982_);
v_stop_1983_ = lean_ctor_get(v___y_1978_, 1);
lean_inc(v_stop_1983_);
lean_inc_ref(v___y_1978_);
v___y_1956_ = v___y_1978_;
v___y_1957_ = v___x_1981_;
v___y_1958_ = v___y_1978_;
v_pos_1959_ = v_pos_1982_;
v_stop_1960_ = v_stop_1983_;
goto v___jp_1955_;
}
else
{
lean_object* v_pos_1984_; lean_object* v_stop_1985_; lean_object* v_col_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v_pos_1984_ = lean_ctor_get(v___y_1978_, 0);
v_stop_1985_ = lean_ctor_get(v___y_1978_, 1);
lean_inc(v_stop_1985_);
v_col_1986_ = lean_ctor_get(v___y_1978_, 2);
v___x_1987_ = lean_unsigned_to_nat(1u);
v___x_1988_ = lean_nat_add(v_pos_1984_, v___x_1987_);
v___x_1989_ = lean_nat_dec_le(v___x_1988_, v_stop_1985_);
lean_dec(v___x_1988_);
if (v___x_1989_ == 0)
{
lean_inc(v_pos_1984_);
lean_inc_ref(v___y_1978_);
v___y_1956_ = v___y_1978_;
v___y_1957_ = v___x_1981_;
v___y_1958_ = v___y_1978_;
v_pos_1959_ = v_pos_1984_;
v_stop_1960_ = v_stop_1985_;
goto v___jp_1955_;
}
else
{
lean_object* v_str_1990_; lean_object* v_startInclusive_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; lean_object* v___x_1997_; 
v_str_1990_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_1991_ = lean_ctor_get(v_s_1852_, 1);
v___x_1992_ = lean_nat_add(v_startInclusive_1991_, v_pos_1984_);
v___x_1993_ = lean_string_utf8_next_fast(v_str_1990_, v___x_1992_);
lean_dec(v___x_1992_);
v___x_1994_ = lean_nat_sub(v___x_1993_, v_startInclusive_1991_);
v___x_1995_ = lean_nat_add(v_col_1986_, v___x_1987_);
v___x_1996_ = 0;
lean_inc(v_stop_1985_);
lean_inc(v___x_1994_);
v___x_1997_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1997_, 0, v___x_1994_);
lean_ctor_set(v___x_1997_, 1, v_stop_1985_);
lean_ctor_set(v___x_1997_, 2, v___x_1995_);
lean_ctor_set_uint8(v___x_1997_, sizeof(void*)*3, v___x_1996_);
v___y_1956_ = v___y_1978_;
v___y_1957_ = v___x_1981_;
v___y_1958_ = v___x_1997_;
v_pos_1959_ = v___x_1994_;
v_stop_1960_ = v_stop_1985_;
goto v___jp_1955_;
}
}
}
v___jp_1998_:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; 
v___x_2002_ = lean_unsigned_to_nat(1u);
v___x_2003_ = lean_nat_add(v_pos_2000_, v___x_2002_);
v___x_2004_ = lean_nat_dec_le(v___x_2003_, v_stop_2001_);
lean_dec(v_stop_2001_);
lean_dec(v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; 
lean_dec(v_pos_2000_);
v___x_2005_ = lean_box(0);
v___y_1978_ = v___y_1999_;
v___y_1979_ = v___x_2005_;
goto v___jp_1977_;
}
else
{
lean_object* v_str_2006_; lean_object* v_startInclusive_2007_; lean_object* v_endExclusive_2008_; lean_object* v___x_2009_; uint8_t v_decide_2010_; 
v_str_2006_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_2007_ = lean_ctor_get(v_s_1852_, 1);
v_endExclusive_2008_ = lean_ctor_get(v_s_1852_, 2);
v___x_2009_ = lean_nat_sub(v_endExclusive_2008_, v_startInclusive_2007_);
v_decide_2010_ = lean_nat_dec_eq(v_pos_2000_, v___x_2009_);
lean_dec(v___x_2009_);
if (v_decide_2010_ == 0)
{
lean_object* v___x_2011_; uint32_t v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2011_ = lean_nat_add(v_startInclusive_2007_, v_pos_2000_);
lean_dec(v_pos_2000_);
v___x_2012_ = lean_string_utf8_get_fast(v_str_2006_, v___x_2011_);
lean_dec(v___x_2011_);
v___x_2013_ = lean_box_uint32(v___x_2012_);
v___x_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
v___y_1978_ = v___y_1999_;
v___y_1979_ = v___x_2014_;
goto v___jp_1977_;
}
else
{
lean_object* v___x_2015_; 
lean_dec(v_pos_2000_);
v___x_2015_ = lean_box(0);
v___y_1978_ = v___y_1999_;
v___y_1979_ = v___x_2015_;
goto v___jp_1977_;
}
}
}
v___jp_2016_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; 
v___x_2020_ = lean_unsigned_to_nat(1u);
v___x_2021_ = lean_nat_add(v_pos_2018_, v___x_2020_);
v___x_2022_ = lean_nat_dec_le(v___x_2021_, v_stop_2019_);
lean_dec(v___x_2021_);
if (v___x_2022_ == 0)
{
v___y_1999_ = v___y_2017_;
v_pos_2000_ = v_pos_2018_;
v_stop_2001_ = v_stop_2019_;
goto v___jp_1998_;
}
else
{
lean_object* v_str_2023_; lean_object* v_startInclusive_2024_; lean_object* v_endExclusive_2025_; lean_object* v___x_2026_; uint8_t v_decide_2027_; 
v_str_2023_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_2024_ = lean_ctor_get(v_s_1852_, 1);
v_endExclusive_2025_ = lean_ctor_get(v_s_1852_, 2);
v___x_2026_ = lean_nat_sub(v_endExclusive_2025_, v_startInclusive_2024_);
v_decide_2027_ = lean_nat_dec_eq(v_pos_2018_, v___x_2026_);
if (v_decide_2027_ == 0)
{
lean_object* v___x_2028_; uint32_t v___x_2029_; uint32_t v___x_2030_; uint8_t v___x_2031_; 
v___x_2028_ = lean_nat_add(v_startInclusive_2024_, v_pos_2018_);
v___x_2029_ = lean_string_utf8_get_fast(v_str_2023_, v___x_2028_);
v___x_2030_ = 33;
v___x_2031_ = lean_uint32_dec_eq(v___x_2029_, v___x_2030_);
if (v___x_2031_ == 0)
{
uint32_t v___x_2032_; uint8_t v___x_2033_; 
lean_dec(v___x_2028_);
lean_dec(v___x_2026_);
v___x_2032_ = 63;
v___x_2033_ = lean_uint32_dec_eq(v___x_2029_, v___x_2032_);
if (v___x_2033_ == 0)
{
v___y_1999_ = v___y_2017_;
v_pos_2000_ = v_pos_2018_;
v_stop_2001_ = v_stop_2019_;
goto v___jp_1998_;
}
else
{
lean_object* v___x_2034_; 
lean_dec(v_stop_2019_);
lean_dec(v_pos_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_2034_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__6));
return v___x_2034_;
}
}
else
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; uint8_t v___x_2039_; 
lean_dec(v_pos_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v_stop_1877_);
lean_del_object(v___x_1871_);
v___x_2035_ = lean_string_utf8_next_fast(v_str_2023_, v___x_2028_);
lean_dec(v___x_2028_);
v___x_2036_ = lean_nat_sub(v___x_2035_, v_startInclusive_2024_);
lean_inc(v_stop_2019_);
lean_inc(v___x_2036_);
v___x_2037_ = l_Lean_Markdown_subsliceClamped___redArg(v___x_2036_, v_stop_2019_);
v___x_2038_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__7));
lean_inc_ref(v___x_2037_);
v___x_2039_ = l_Lean_Markdown_startsWithAscii(v_s_1852_, v___x_2037_, v___x_2038_, v_decide_2027_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__8));
v___x_2041_ = l_Lean_Markdown_startsWithAscii(v_s_1852_, v___x_2037_, v___x_2040_, v_decide_2027_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = lean_nat_add(v___x_2036_, v___x_2020_);
v___x_2043_ = lean_nat_dec_le(v___x_2042_, v_stop_2019_);
lean_dec(v_stop_2019_);
lean_dec(v___x_2042_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; 
lean_dec(v___x_2036_);
lean_dec(v___x_2026_);
v___x_2044_ = lean_box(0);
return v___x_2044_;
}
else
{
uint8_t v_decide_2045_; 
v_decide_2045_ = lean_nat_dec_eq(v___x_2036_, v___x_2026_);
lean_dec(v___x_2026_);
if (v_decide_2045_ == 0)
{
lean_object* v___x_2046_; uint32_t v___x_2047_; uint32_t v___x_2048_; uint8_t v___x_2049_; 
v___x_2046_ = lean_nat_add(v_startInclusive_2024_, v___x_2036_);
lean_dec(v___x_2036_);
v___x_2047_ = lean_string_utf8_get_fast(v_str_2023_, v___x_2046_);
lean_dec(v___x_2046_);
v___x_2048_ = 65;
v___x_2049_ = lean_uint32_dec_le(v___x_2048_, v___x_2047_);
if (v___x_2049_ == 0)
{
v___y_1857_ = v___x_2047_;
goto v___jp_1856_;
}
else
{
uint32_t v___x_2050_; uint8_t v___x_2051_; 
v___x_2050_ = 90;
v___x_2051_ = lean_uint32_dec_le(v___x_2047_, v___x_2050_);
if (v___x_2051_ == 0)
{
v___y_1857_ = v___x_2047_;
goto v___jp_1856_;
}
else
{
goto v___jp_1854_;
}
}
}
else
{
lean_object* v___x_2052_; 
lean_dec(v___x_2036_);
v___x_2052_ = lean_box(0);
return v___x_2052_;
}
}
}
else
{
lean_object* v___x_2053_; 
lean_dec(v___x_2036_);
lean_dec(v___x_2026_);
lean_dec(v_stop_2019_);
v___x_2053_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__9));
return v___x_2053_;
}
}
else
{
lean_object* v___x_2054_; 
lean_dec_ref(v___x_2037_);
lean_dec(v___x_2036_);
lean_dec(v___x_2026_);
lean_dec(v_stop_2019_);
v___x_2054_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__10));
return v___x_2054_;
}
}
}
else
{
lean_dec(v___x_2026_);
v___y_1999_ = v___y_2017_;
v_pos_2000_ = v_pos_2018_;
v_stop_2001_ = v_stop_2019_;
goto v___jp_1998_;
}
}
}
v___jp_2055_:
{
lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11);
v___x_2058_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_2056_, v___x_2057_);
lean_dec(v___y_2056_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; 
lean_dec(v_stop_1877_);
lean_dec(v_pos_1876_);
lean_del_object(v___x_1871_);
lean_dec_ref(v_after_1868_);
v___x_2059_ = lean_box(0);
return v___x_2059_;
}
else
{
lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2060_ = lean_unsigned_to_nat(1u);
v___x_2061_ = lean_nat_add(v_pos_1876_, v___x_2060_);
v___x_2062_ = lean_nat_dec_le(v___x_2061_, v_stop_1877_);
lean_dec(v___x_2061_);
if (v___x_2062_ == 0)
{
lean_inc(v_stop_1877_);
v___y_2017_ = v_after_1868_;
v_pos_2018_ = v_pos_1876_;
v_stop_2019_ = v_stop_1877_;
goto v___jp_2016_;
}
else
{
lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2076_; 
lean_inc(v_col_1878_);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_after_1868_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; lean_object* v_unused_2078_; lean_object* v_unused_2079_; 
v_unused_2077_ = lean_ctor_get(v_after_1868_, 2);
lean_dec(v_unused_2077_);
v_unused_2078_ = lean_ctor_get(v_after_1868_, 1);
lean_dec(v_unused_2078_);
v_unused_2079_ = lean_ctor_get(v_after_1868_, 0);
lean_dec(v_unused_2079_);
v___x_2064_ = v_after_1868_;
v_isShared_2065_ = v_isSharedCheck_2076_;
goto v_resetjp_2063_;
}
else
{
lean_dec(v_after_1868_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2076_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v_str_2066_; lean_object* v_startInclusive_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; lean_object* v___x_2074_; 
v_str_2066_ = lean_ctor_get(v_s_1852_, 0);
v_startInclusive_2067_ = lean_ctor_get(v_s_1852_, 1);
v___x_2068_ = lean_nat_add(v_startInclusive_2067_, v_pos_1876_);
lean_dec(v_pos_1876_);
v___x_2069_ = lean_string_utf8_next_fast(v_str_2066_, v___x_2068_);
lean_dec(v___x_2068_);
v___x_2070_ = lean_nat_sub(v___x_2069_, v_startInclusive_2067_);
v___x_2071_ = lean_nat_add(v_col_1878_, v___x_2060_);
lean_dec(v_col_1878_);
v___x_2072_ = 0;
lean_inc(v_stop_1877_);
lean_inc(v___x_2070_);
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 2, v___x_2071_);
lean_ctor_set(v___x_2064_, 0, v___x_2070_);
v___x_2074_ = v___x_2064_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2070_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v_stop_1877_);
lean_ctor_set(v_reuseFailAlloc_2075_, 2, v___x_2071_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_ctor_set_uint8(v___x_2074_, sizeof(void*)*3, v___x_2072_);
lean_inc(v_stop_1877_);
v___y_2017_ = v___x_2074_;
v_pos_2018_ = v___x_2070_;
v_stop_2019_ = v_stop_1877_;
goto v___jp_2016_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___boxed(lean_object* v_s_2095_, lean_object* v_line_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_2095_, v_line_2096_);
lean_dec_ref(v_s_2095_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0(lean_object* v_s_2098_, lean_object* v_inst_2099_, lean_object* v_a_2100_){
_start:
{
lean_object* v___x_2101_; 
v___x_2101_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_2098_, v_a_2100_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___boxed(lean_object* v_s_2102_, lean_object* v_inst_2103_, lean_object* v_a_2104_){
_start:
{
lean_object* v_res_2105_; 
v_res_2105_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0(v_s_2102_, v_inst_2103_, v_a_2104_);
lean_dec_ref(v_s_2102_);
return v_res_2105_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(lean_object* v_s_2106_, lean_object* v_after_2107_, lean_object* v_kind_2108_){
_start:
{
uint8_t v___x_2109_; 
v___x_2109_ = l_Lean_Markdown_Cursor_isBlank(v_s_2106_, v_after_2107_);
if (v___x_2109_ == 0)
{
if (lean_obj_tag(v_kind_2108_) == 0)
{
uint8_t v___x_2110_; 
v___x_2110_ = 1;
return v___x_2110_;
}
else
{
lean_object* v_start_2111_; lean_object* v___x_2112_; uint8_t v___x_2113_; 
v_start_2111_ = lean_ctor_get(v_kind_2108_, 0);
v___x_2112_ = lean_unsigned_to_nat(1u);
v___x_2113_ = lean_nat_dec_eq(v_start_2111_, v___x_2112_);
return v___x_2113_;
}
}
else
{
uint8_t v___x_2114_; 
v___x_2114_ = 0;
return v___x_2114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph___boxed(lean_object* v_s_2115_, lean_object* v_after_2116_, lean_object* v_kind_2117_){
_start:
{
uint8_t v_res_2118_; lean_object* v_r_2119_; 
v_res_2118_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(v_s_2115_, v_after_2116_, v_kind_2117_);
lean_dec_ref(v_kind_2117_);
lean_dec_ref(v_s_2115_);
v_r_2119_ = lean_box(v_res_2118_);
return v_r_2119_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(lean_object* v_s_2120_, lean_object* v_line_2121_){
_start:
{
lean_object* v_after_2122_; lean_object* v_pos_2123_; lean_object* v_stop_2124_; uint8_t v___x_2125_; 
v_after_2122_ = lean_ctor_get(v_line_2121_, 0);
v_pos_2123_ = lean_ctor_get(v_after_2122_, 0);
v_stop_2124_ = lean_ctor_get(v_after_2122_, 1);
v___x_2125_ = lean_nat_dec_le(v_stop_2124_, v_pos_2123_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; 
lean_inc_ref(v_line_2121_);
v___x_2126_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2120_, v_line_2121_);
if (lean_obj_tag(v___x_2126_) == 0)
{
lean_object* v___x_2127_; 
lean_inc_ref(v_line_2121_);
v___x_2127_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_2120_, v_line_2121_);
if (lean_obj_tag(v___x_2127_) == 0)
{
lean_object* v___x_2128_; 
lean_inc_ref(v_line_2121_);
v___x_2128_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_2120_, v_line_2121_);
if (lean_obj_tag(v___x_2128_) == 0)
{
lean_object* v___x_2129_; 
lean_inc_ref(v_line_2121_);
v___x_2129_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_2120_, v_line_2121_);
if (lean_obj_tag(v___x_2129_) == 0)
{
lean_object* v___x_2130_; 
lean_inc_ref(v_line_2121_);
v___x_2130_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_2120_, v_line_2121_);
if (lean_obj_tag(v___x_2130_) == 0)
{
uint8_t v___x_2131_; 
v___x_2131_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_2120_, v_line_2121_);
return v___x_2131_;
}
else
{
lean_object* v_val_2132_; uint8_t v___x_2133_; uint8_t v___x_2134_; 
v_val_2132_ = lean_ctor_get(v___x_2130_, 0);
lean_inc(v_val_2132_);
lean_dec_ref_known(v___x_2130_, 1);
v___x_2133_ = lean_unbox(v_val_2132_);
lean_dec(v_val_2132_);
v___x_2134_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_2133_);
if (v___x_2134_ == 0)
{
uint8_t v___x_2135_; 
v___x_2135_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_2120_, v_line_2121_);
return v___x_2135_;
}
else
{
lean_dec_ref(v_line_2121_);
return v___x_2134_;
}
}
}
else
{
uint8_t v___x_2136_; 
lean_dec_ref_known(v___x_2129_, 1);
lean_dec_ref(v_line_2121_);
v___x_2136_ = 1;
return v___x_2136_;
}
}
else
{
uint8_t v___x_2137_; 
lean_dec_ref_known(v___x_2128_, 1);
lean_dec_ref(v_line_2121_);
v___x_2137_ = 1;
return v___x_2137_;
}
}
else
{
uint8_t v___x_2138_; 
lean_dec_ref_known(v___x_2127_, 1);
lean_dec_ref(v_line_2121_);
v___x_2138_ = 1;
return v___x_2138_;
}
}
else
{
uint8_t v___x_2139_; 
lean_dec_ref_known(v___x_2126_, 1);
lean_dec_ref(v_line_2121_);
v___x_2139_ = 1;
return v___x_2139_;
}
}
else
{
lean_dec_ref(v_line_2121_);
return v___x_2125_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt___boxed(lean_object* v_s_2140_, lean_object* v_line_2141_){
_start:
{
uint8_t v_res_2142_; lean_object* v_r_2143_; 
v_res_2142_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_2140_, v_line_2141_);
lean_dec_ref(v_s_2140_);
v_r_2143_ = lean_box(v_res_2142_);
return v_r_2143_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0(void){
_start:
{
lean_object* v___x_2144_; 
v___x_2144_ = l_Lean_Markdown_BlockZipper_empty___redArg();
return v___x_2144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg(lean_object* v_a_2145_){
_start:
{
lean_object* v_cursor_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v_cursor_2146_ = lean_ctor_get(v_a_2145_, 1);
v___x_2147_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2146_);
v___x_2148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2147_);
lean_ctor_set(v___x_2148_, 1, v_cursor_2146_);
v___x_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2149_, 0, v_a_2145_);
lean_ctor_set(v___x_2149_, 1, v___x_2148_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState(lean_object* v_s_2150_, lean_object* v_a_2151_){
_start:
{
lean_object* v_cursor_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; 
v_cursor_2152_ = lean_ctor_get(v_a_2151_, 1);
v___x_2153_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2152_);
v___x_2154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2153_);
lean_ctor_set(v___x_2154_, 1, v_cursor_2152_);
v___x_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2155_, 0, v_a_2151_);
lean_ctor_set(v___x_2155_, 1, v___x_2154_);
return v___x_2155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___boxed(lean_object* v_s_2156_, lean_object* v_a_2157_){
_start:
{
lean_object* v_res_2158_; 
v_res_2158_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState(v_s_2156_, v_a_2157_);
lean_dec_ref(v_s_2156_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___redArg(lean_object* v_a_2159_){
_start:
{
lean_object* v_toLineState_2160_; lean_object* v_cursor_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2172_; 
v_toLineState_2160_ = lean_ctor_get(v_a_2159_, 0);
lean_inc_ref(v_toLineState_2160_);
v_cursor_2161_ = lean_ctor_get(v_toLineState_2160_, 1);
v_isSharedCheck_2172_ = !lean_is_exclusive(v_toLineState_2160_);
if (v_isSharedCheck_2172_ == 0)
{
lean_object* v_unused_2173_; 
v_unused_2173_ = lean_ctor_get(v_toLineState_2160_, 0);
lean_dec(v_unused_2173_);
v___x_2163_ = v_toLineState_2160_;
v_isShared_2164_ = v_isSharedCheck_2172_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_cursor_2161_);
lean_dec(v_toLineState_2160_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2172_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2165_; lean_object* v___x_2167_; 
v___x_2165_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2164_ == 0)
{
lean_ctor_set(v___x_2163_, 0, v___x_2165_);
v___x_2167_ = v___x_2163_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v___x_2165_);
lean_ctor_set(v_reuseFailAlloc_2171_, 1, v_cursor_2161_);
v___x_2167_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2168_ = lean_unsigned_to_nat(0u);
v___x_2169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2167_);
lean_ctor_set(v___x_2169_, 1, v___x_2168_);
v___x_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2170_, 0, v_a_2159_);
lean_ctor_set(v___x_2170_, 1, v___x_2169_);
return v___x_2170_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState(lean_object* v_s_2174_, lean_object* v_a_2175_){
_start:
{
lean_object* v_toLineState_2176_; lean_object* v_cursor_2177_; lean_object* v___x_2179_; uint8_t v_isShared_2180_; uint8_t v_isSharedCheck_2188_; 
v_toLineState_2176_ = lean_ctor_get(v_a_2175_, 0);
lean_inc_ref(v_toLineState_2176_);
v_cursor_2177_ = lean_ctor_get(v_toLineState_2176_, 1);
v_isSharedCheck_2188_ = !lean_is_exclusive(v_toLineState_2176_);
if (v_isSharedCheck_2188_ == 0)
{
lean_object* v_unused_2189_; 
v_unused_2189_ = lean_ctor_get(v_toLineState_2176_, 0);
lean_dec(v_unused_2189_);
v___x_2179_ = v_toLineState_2176_;
v_isShared_2180_ = v_isSharedCheck_2188_;
goto v_resetjp_2178_;
}
else
{
lean_inc(v_cursor_2177_);
lean_dec(v_toLineState_2176_);
v___x_2179_ = lean_box(0);
v_isShared_2180_ = v_isSharedCheck_2188_;
goto v_resetjp_2178_;
}
v_resetjp_2178_:
{
lean_object* v___x_2181_; lean_object* v___x_2183_; 
v___x_2181_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2180_ == 0)
{
lean_ctor_set(v___x_2179_, 0, v___x_2181_);
v___x_2183_ = v___x_2179_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v___x_2181_);
lean_ctor_set(v_reuseFailAlloc_2187_, 1, v_cursor_2177_);
v___x_2183_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v___x_2184_ = lean_unsigned_to_nat(0u);
v___x_2185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2183_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
v___x_2186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2186_, 0, v_a_2175_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
return v___x_2186_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___boxed(lean_object* v_s_2190_, lean_object* v_a_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState(v_s_2190_, v_a_2191_);
lean_dec_ref(v_s_2190_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___redArg(lean_object* v_inst_2193_, lean_object* v_z_2194_){
_start:
{
lean_object* v_throw_2195_; lean_object* v___x_2196_; 
v_throw_2195_ = lean_ctor_get(v_inst_2193_, 0);
lean_inc(v_throw_2195_);
lean_dec_ref(v_inst_2193_);
v___x_2196_ = lean_apply_2(v_throw_2195_, lean_box(0), v_z_2194_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine(lean_object* v_s_2197_, lean_object* v_m_2198_, lean_object* v_00_u03b1_2199_, lean_object* v_inst_2200_, lean_object* v_z_2201_){
_start:
{
lean_object* v_throw_2202_; lean_object* v___x_2203_; 
v_throw_2202_ = lean_ctor_get(v_inst_2200_, 0);
lean_inc(v_throw_2202_);
lean_dec_ref(v_inst_2200_);
v___x_2203_ = lean_apply_2(v_throw_2202_, lean_box(0), v_z_2201_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___boxed(lean_object* v_s_2204_, lean_object* v_m_2205_, lean_object* v_00_u03b1_2206_, lean_object* v_inst_2207_, lean_object* v_z_2208_){
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine(v_s_2204_, v_m_2205_, v_00_u03b1_2206_, v_inst_2207_, v_z_2208_);
lean_dec_ref(v_s_2204_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___redArg(lean_object* v_f_2210_, lean_object* v_a_2211_){
_start:
{
lean_object* v_zipper_2212_; lean_object* v_cursor_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2223_; 
v_zipper_2212_ = lean_ctor_get(v_a_2211_, 0);
v_cursor_2213_ = lean_ctor_get(v_a_2211_, 1);
v_isSharedCheck_2223_ = !lean_is_exclusive(v_a_2211_);
if (v_isSharedCheck_2223_ == 0)
{
v___x_2215_ = v_a_2211_;
v_isShared_2216_ = v_isSharedCheck_2223_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_cursor_2213_);
lean_inc(v_zipper_2212_);
lean_dec(v_a_2211_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2223_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v___x_2217_; lean_object* v___x_2219_; 
v___x_2217_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2216_ == 0)
{
lean_ctor_set(v___x_2215_, 0, v___x_2217_);
v___x_2219_ = v___x_2215_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2217_);
lean_ctor_set(v_reuseFailAlloc_2222_, 1, v_cursor_2213_);
v___x_2219_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2220_ = lean_apply_1(v_f_2210_, v_zipper_2212_);
v___x_2221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2221_, 0, v___x_2220_);
lean_ctor_set(v___x_2221_, 1, v___x_2219_);
return v___x_2221_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith(lean_object* v_s_2224_, lean_object* v_f_2225_, lean_object* v_a_2226_){
_start:
{
lean_object* v_zipper_2227_; lean_object* v_cursor_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2238_; 
v_zipper_2227_ = lean_ctor_get(v_a_2226_, 0);
v_cursor_2228_ = lean_ctor_get(v_a_2226_, 1);
v_isSharedCheck_2238_ = !lean_is_exclusive(v_a_2226_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2230_ = v_a_2226_;
v_isShared_2231_ = v_isSharedCheck_2238_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_cursor_2228_);
lean_inc(v_zipper_2227_);
lean_dec(v_a_2226_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2238_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___x_2232_; lean_object* v___x_2234_; 
v___x_2232_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 0, v___x_2232_);
v___x_2234_ = v___x_2230_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v___x_2232_);
lean_ctor_set(v_reuseFailAlloc_2237_, 1, v_cursor_2228_);
v___x_2234_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2235_ = lean_apply_1(v_f_2225_, v_zipper_2227_);
v___x_2236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_ctor_set(v___x_2236_, 1, v___x_2234_);
return v___x_2236_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___boxed(lean_object* v_s_2239_, lean_object* v_f_2240_, lean_object* v_a_2241_){
_start:
{
lean_object* v_res_2242_; 
v_res_2242_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith(v_s_2239_, v_f_2240_, v_a_2241_);
lean_dec_ref(v_s_2239_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___redArg(lean_object* v_f_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v_toLineState_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2265_; 
v_toLineState_2245_ = lean_ctor_get(v_a_2244_, 0);
v_isSharedCheck_2265_ = !lean_is_exclusive(v_a_2244_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; 
v_unused_2266_ = lean_ctor_get(v_a_2244_, 1);
lean_dec(v_unused_2266_);
v___x_2247_ = v_a_2244_;
v_isShared_2248_ = v_isSharedCheck_2265_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_toLineState_2245_);
lean_dec(v_a_2244_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2265_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v_zipper_2249_; lean_object* v_cursor_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2264_; 
v_zipper_2249_ = lean_ctor_get(v_toLineState_2245_, 0);
v_cursor_2250_ = lean_ctor_get(v_toLineState_2245_, 1);
v_isSharedCheck_2264_ = !lean_is_exclusive(v_toLineState_2245_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2252_ = v_toLineState_2245_;
v_isShared_2253_ = v_isSharedCheck_2264_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_cursor_2250_);
lean_inc(v_zipper_2249_);
lean_dec(v_toLineState_2245_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2264_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 0, v___x_2254_);
v___x_2256_ = v___x_2252_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2254_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v_cursor_2250_);
v___x_2256_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
lean_object* v___x_2257_; lean_object* v___x_2259_; 
v___x_2257_ = lean_unsigned_to_nat(0u);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 1, v___x_2257_);
lean_ctor_set(v___x_2247_, 0, v___x_2256_);
v___x_2259_ = v___x_2247_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2262_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2262_, 1, v___x_2257_);
v___x_2259_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2260_ = lean_apply_1(v_f_2243_, v_zipper_2249_);
v___x_2261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2261_, 0, v___x_2260_);
lean_ctor_set(v___x_2261_, 1, v___x_2259_);
return v___x_2261_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith(lean_object* v_s_2267_, lean_object* v_f_2268_, lean_object* v_a_2269_){
_start:
{
lean_object* v_toLineState_2270_; lean_object* v___x_2272_; uint8_t v_isShared_2273_; uint8_t v_isSharedCheck_2290_; 
v_toLineState_2270_ = lean_ctor_get(v_a_2269_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v_a_2269_);
if (v_isSharedCheck_2290_ == 0)
{
lean_object* v_unused_2291_; 
v_unused_2291_ = lean_ctor_get(v_a_2269_, 1);
lean_dec(v_unused_2291_);
v___x_2272_ = v_a_2269_;
v_isShared_2273_ = v_isSharedCheck_2290_;
goto v_resetjp_2271_;
}
else
{
lean_inc(v_toLineState_2270_);
lean_dec(v_a_2269_);
v___x_2272_ = lean_box(0);
v_isShared_2273_ = v_isSharedCheck_2290_;
goto v_resetjp_2271_;
}
v_resetjp_2271_:
{
lean_object* v_zipper_2274_; lean_object* v_cursor_2275_; lean_object* v___x_2277_; uint8_t v_isShared_2278_; uint8_t v_isSharedCheck_2289_; 
v_zipper_2274_ = lean_ctor_get(v_toLineState_2270_, 0);
v_cursor_2275_ = lean_ctor_get(v_toLineState_2270_, 1);
v_isSharedCheck_2289_ = !lean_is_exclusive(v_toLineState_2270_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2277_ = v_toLineState_2270_;
v_isShared_2278_ = v_isSharedCheck_2289_;
goto v_resetjp_2276_;
}
else
{
lean_inc(v_cursor_2275_);
lean_inc(v_zipper_2274_);
lean_dec(v_toLineState_2270_);
v___x_2277_ = lean_box(0);
v_isShared_2278_ = v_isSharedCheck_2289_;
goto v_resetjp_2276_;
}
v_resetjp_2276_:
{
lean_object* v___x_2279_; lean_object* v___x_2281_; 
v___x_2279_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2278_ == 0)
{
lean_ctor_set(v___x_2277_, 0, v___x_2279_);
v___x_2281_ = v___x_2277_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2279_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v_cursor_2275_);
v___x_2281_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
lean_object* v___x_2282_; lean_object* v___x_2284_; 
v___x_2282_ = lean_unsigned_to_nat(0u);
if (v_isShared_2273_ == 0)
{
lean_ctor_set(v___x_2272_, 1, v___x_2282_);
lean_ctor_set(v___x_2272_, 0, v___x_2281_);
v___x_2284_ = v___x_2272_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v___x_2281_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v___x_2282_);
v___x_2284_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; 
v___x_2285_ = lean_apply_1(v_f_2268_, v_zipper_2274_);
v___x_2286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2285_);
lean_ctor_set(v___x_2286_, 1, v___x_2284_);
return v___x_2286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___boxed(lean_object* v_s_2292_, lean_object* v_f_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
v_res_2295_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith(v_s_2292_, v_f_2293_, v_a_2294_);
lean_dec_ref(v_s_2292_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___redArg(lean_object* v_act_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v_cursor_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; 
v_cursor_2298_ = lean_ctor_get(v_a_2297_, 1);
lean_inc_ref(v_cursor_2298_);
v___x_2299_ = lean_unsigned_to_nat(0u);
v___x_2300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2300_, 0, v_a_2297_);
lean_ctor_set(v___x_2300_, 1, v___x_2299_);
v___x_2301_ = lean_apply_1(v_act_2296_, v___x_2300_);
if (lean_obj_tag(v___x_2301_) == 0)
{
lean_object* v_a_2302_; lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2311_; 
lean_dec_ref(v_cursor_2298_);
v_a_2302_ = lean_ctor_get(v___x_2301_, 1);
v_isSharedCheck_2311_ = !lean_is_exclusive(v___x_2301_);
if (v_isSharedCheck_2311_ == 0)
{
lean_object* v_unused_2312_; 
v_unused_2312_ = lean_ctor_get(v___x_2301_, 0);
lean_dec(v_unused_2312_);
v___x_2304_ = v___x_2301_;
v_isShared_2305_ = v_isSharedCheck_2311_;
goto v_resetjp_2303_;
}
else
{
lean_inc(v_a_2302_);
lean_dec(v___x_2301_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2311_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v_toLineState_2306_; lean_object* v_matched_2307_; lean_object* v___x_2309_; 
v_toLineState_2306_ = lean_ctor_get(v_a_2302_, 0);
lean_inc_ref(v_toLineState_2306_);
v_matched_2307_ = lean_ctor_get(v_a_2302_, 1);
lean_inc(v_matched_2307_);
lean_dec(v_a_2302_);
if (v_isShared_2305_ == 0)
{
lean_ctor_set(v___x_2304_, 1, v_toLineState_2306_);
lean_ctor_set(v___x_2304_, 0, v_matched_2307_);
v___x_2309_ = v___x_2304_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v_matched_2307_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v_toLineState_2306_);
v___x_2309_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
return v___x_2309_;
}
}
}
else
{
lean_object* v_a_2313_; lean_object* v___x_2315_; uint8_t v_isShared_2316_; uint8_t v_isSharedCheck_2322_; 
v_a_2313_ = lean_ctor_get(v___x_2301_, 0);
v_isSharedCheck_2322_ = !lean_is_exclusive(v___x_2301_);
if (v_isSharedCheck_2322_ == 0)
{
lean_object* v_unused_2323_; 
v_unused_2323_ = lean_ctor_get(v___x_2301_, 1);
lean_dec(v_unused_2323_);
v___x_2315_ = v___x_2301_;
v_isShared_2316_ = v_isSharedCheck_2322_;
goto v_resetjp_2314_;
}
else
{
lean_inc(v_a_2313_);
lean_dec(v___x_2301_);
v___x_2315_ = lean_box(0);
v_isShared_2316_ = v_isSharedCheck_2322_;
goto v_resetjp_2314_;
}
v_resetjp_2314_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2320_; 
v___x_2317_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2317_);
lean_ctor_set(v___x_2318_, 1, v_cursor_2298_);
if (v_isShared_2316_ == 0)
{
lean_ctor_set(v___x_2315_, 1, v___x_2318_);
v___x_2320_ = v___x_2315_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2321_; 
v_reuseFailAlloc_2321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2321_, 0, v_a_2313_);
lean_ctor_set(v_reuseFailAlloc_2321_, 1, v___x_2318_);
v___x_2320_ = v_reuseFailAlloc_2321_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
return v___x_2320_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM(lean_object* v_s_2324_, lean_object* v_act_2325_, lean_object* v_a_2326_){
_start:
{
lean_object* v_cursor_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v_cursor_2327_ = lean_ctor_get(v_a_2326_, 1);
lean_inc_ref(v_cursor_2327_);
v___x_2328_ = lean_unsigned_to_nat(0u);
v___x_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2329_, 0, v_a_2326_);
lean_ctor_set(v___x_2329_, 1, v___x_2328_);
v___x_2330_ = lean_apply_1(v_act_2325_, v___x_2329_);
if (lean_obj_tag(v___x_2330_) == 0)
{
lean_object* v_a_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2340_; 
lean_dec_ref(v_cursor_2327_);
v_a_2331_ = lean_ctor_get(v___x_2330_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2340_ == 0)
{
lean_object* v_unused_2341_; 
v_unused_2341_ = lean_ctor_get(v___x_2330_, 0);
lean_dec(v_unused_2341_);
v___x_2333_ = v___x_2330_;
v_isShared_2334_ = v_isSharedCheck_2340_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_a_2331_);
lean_dec(v___x_2330_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2340_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v_toLineState_2335_; lean_object* v_matched_2336_; lean_object* v___x_2338_; 
v_toLineState_2335_ = lean_ctor_get(v_a_2331_, 0);
lean_inc_ref(v_toLineState_2335_);
v_matched_2336_ = lean_ctor_get(v_a_2331_, 1);
lean_inc(v_matched_2336_);
lean_dec(v_a_2331_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 1, v_toLineState_2335_);
lean_ctor_set(v___x_2333_, 0, v_matched_2336_);
v___x_2338_ = v___x_2333_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_matched_2336_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_toLineState_2335_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
else
{
lean_object* v_a_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2351_; 
v_a_2342_ = lean_ctor_get(v___x_2330_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2351_ == 0)
{
lean_object* v_unused_2352_; 
v_unused_2352_ = lean_ctor_get(v___x_2330_, 1);
lean_dec(v_unused_2352_);
v___x_2344_ = v___x_2330_;
v_isShared_2345_ = v_isSharedCheck_2351_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_a_2342_);
lean_dec(v___x_2330_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2351_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2346_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
lean_ctor_set(v___x_2347_, 1, v_cursor_2327_);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 1, v___x_2347_);
v___x_2349_ = v___x_2344_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_a_2342_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___boxed(lean_object* v_s_2353_, lean_object* v_act_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM(v_s_2353_, v_act_2354_, v_a_2355_);
lean_dec_ref(v_s_2353_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(lean_object* v_s_2357_, lean_object* v_a_2358_, lean_object* v___y_2359_){
_start:
{
lean_object* v_toLineState_2360_; lean_object* v_zipper_2361_; lean_object* v_matched_2362_; lean_object* v_cursor_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2447_; 
v_toLineState_2360_ = lean_ctor_get(v_a_2358_, 0);
lean_inc_ref(v_toLineState_2360_);
v_zipper_2361_ = lean_ctor_get(v_toLineState_2360_, 0);
lean_inc_ref(v_zipper_2361_);
v_matched_2362_ = lean_ctor_get(v_a_2358_, 1);
v_cursor_2363_ = lean_ctor_get(v_toLineState_2360_, 1);
v_isSharedCheck_2447_ = !lean_is_exclusive(v_toLineState_2360_);
if (v_isSharedCheck_2447_ == 0)
{
lean_object* v_unused_2448_; 
v_unused_2448_ = lean_ctor_get(v_toLineState_2360_, 0);
lean_dec(v_unused_2448_);
v___x_2365_ = v_toLineState_2360_;
v_isShared_2366_ = v_isSharedCheck_2447_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_cursor_2363_);
lean_dec(v_toLineState_2360_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2447_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v_spine_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; 
v_spine_2367_ = lean_ctor_get(v_zipper_2361_, 1);
v___x_2368_ = lean_array_get_size(v_spine_2367_);
v___x_2369_ = lean_nat_dec_lt(v_matched_2362_, v___x_2368_);
if (v___x_2369_ == 0)
{
lean_object* v___x_2370_; 
lean_del_object(v___x_2365_);
lean_dec_ref(v_cursor_2363_);
lean_dec_ref(v_zipper_2361_);
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_a_2358_);
lean_ctor_set(v___x_2370_, 1, v___y_2359_);
return v___x_2370_;
}
else
{
lean_object* v___x_2371_; lean_object* v_container_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2445_; 
v___x_2371_ = lean_array_fget(v_spine_2367_, v_matched_2362_);
v_container_2372_ = lean_ctor_get(v___x_2371_, 0);
v_isSharedCheck_2445_ = !lean_is_exclusive(v___x_2371_);
if (v_isSharedCheck_2445_ == 0)
{
lean_object* v_unused_2446_; 
v_unused_2446_ = lean_ctor_get(v___x_2371_, 1);
lean_dec(v_unused_2446_);
v___x_2374_ = v___x_2371_;
v_isShared_2375_ = v_isSharedCheck_2445_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_container_2372_);
lean_dec(v___x_2371_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2445_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
if (lean_obj_tag(v_container_2372_) == 0)
{
lean_object* v___x_2376_; lean_object* v___x_2377_; 
lean_dec_ref_known(v_container_2372_, 1);
v___x_2376_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2357_, v_cursor_2363_);
v___x_2377_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2357_, v___x_2376_);
if (lean_obj_tag(v___x_2377_) == 1)
{
lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2394_; 
lean_inc(v_matched_2362_);
lean_del_object(v___x_2374_);
v_isSharedCheck_2394_ = !lean_is_exclusive(v_a_2358_);
if (v_isSharedCheck_2394_ == 0)
{
lean_object* v_unused_2395_; lean_object* v_unused_2396_; 
v_unused_2395_ = lean_ctor_get(v_a_2358_, 1);
lean_dec(v_unused_2395_);
v_unused_2396_ = lean_ctor_get(v_a_2358_, 0);
lean_dec(v_unused_2396_);
v___x_2379_ = v_a_2358_;
v_isShared_2380_ = v_isSharedCheck_2394_;
goto v_resetjp_2378_;
}
else
{
lean_dec(v_a_2358_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2394_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v_val_2381_; lean_object* v_fst_2382_; lean_object* v_snd_2383_; lean_object* v___x_2384_; lean_object* v___x_2386_; 
v_val_2381_ = lean_ctor_get(v___x_2377_, 0);
lean_inc(v_val_2381_);
lean_dec_ref_known(v___x_2377_, 1);
v_fst_2382_ = lean_ctor_get(v_val_2381_, 0);
lean_inc(v_fst_2382_);
v_snd_2383_ = lean_ctor_get(v_val_2381_, 1);
lean_inc(v_snd_2383_);
lean_dec(v_val_2381_);
v___x_2384_ = l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(v_zipper_2361_, v_matched_2362_, v_fst_2382_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 1, v_snd_2383_);
lean_ctor_set(v___x_2365_, 0, v___x_2384_);
v___x_2386_ = v___x_2365_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2384_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v_snd_2383_);
v___x_2386_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2387_ = lean_unsigned_to_nat(1u);
v___x_2388_ = lean_nat_add(v_matched_2362_, v___x_2387_);
lean_dec(v_matched_2362_);
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 1, v___x_2388_);
lean_ctor_set(v___x_2379_, 0, v___x_2386_);
v___x_2390_ = v___x_2379_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v___x_2386_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v___x_2388_);
v___x_2390_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
v_a_2358_ = v___x_2390_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2398_; 
lean_dec(v___x_2377_);
lean_del_object(v___x_2365_);
lean_dec_ref(v_zipper_2361_);
if (v_isShared_2375_ == 0)
{
lean_ctor_set(v___x_2374_, 1, v___y_2359_);
lean_ctor_set(v___x_2374_, 0, v_a_2358_);
v___x_2398_ = v___x_2374_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v_a_2358_);
lean_ctor_set(v_reuseFailAlloc_2399_, 1, v___y_2359_);
v___x_2398_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
return v___x_2398_;
}
}
}
else
{
lean_object* v_contentColumn_2400_; lean_object* v___x_2401_; lean_object* v_fst_2402_; lean_object* v_snd_2403_; lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2444_; 
lean_del_object(v___x_2374_);
v_contentColumn_2400_ = lean_ctor_get(v_container_2372_, 2);
lean_inc_n(v_contentColumn_2400_, 2);
lean_dec_ref_known(v_container_2372_, 3);
lean_inc_ref(v_cursor_2363_);
v___x_2401_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_2357_, v_cursor_2363_, v_contentColumn_2400_);
v_fst_2402_ = lean_ctor_get(v___x_2401_, 0);
v_snd_2403_ = lean_ctor_get(v___x_2401_, 1);
v_isSharedCheck_2444_ = !lean_is_exclusive(v___x_2401_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2405_ = v___x_2401_;
v_isShared_2406_ = v_isSharedCheck_2444_;
goto v_resetjp_2404_;
}
else
{
lean_inc(v_snd_2403_);
lean_inc(v_fst_2402_);
lean_dec(v___x_2401_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2444_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
uint8_t v___x_2407_; 
v___x_2407_ = lean_nat_dec_le(v_contentColumn_2400_, v_snd_2403_);
lean_dec(v_snd_2403_);
lean_dec(v_contentColumn_2400_);
if (v___x_2407_ == 0)
{
uint8_t v___x_2408_; 
lean_dec(v_fst_2402_);
lean_inc_ref(v_cursor_2363_);
v___x_2408_ = l_Lean_Markdown_Cursor_isBlank(v_s_2357_, v_cursor_2363_);
if (v___x_2408_ == 0)
{
lean_object* v___x_2410_; 
lean_del_object(v___x_2365_);
lean_dec_ref(v_cursor_2363_);
lean_dec_ref(v_zipper_2361_);
if (v_isShared_2406_ == 0)
{
lean_ctor_set(v___x_2405_, 1, v___y_2359_);
lean_ctor_set(v___x_2405_, 0, v_a_2358_);
v___x_2410_ = v___x_2405_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v_a_2358_);
lean_ctor_set(v_reuseFailAlloc_2411_, 1, v___y_2359_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
else
{
lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2426_; 
lean_inc(v_matched_2362_);
lean_del_object(v___x_2405_);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_a_2358_);
if (v_isSharedCheck_2426_ == 0)
{
lean_object* v_unused_2427_; lean_object* v_unused_2428_; 
v_unused_2427_ = lean_ctor_get(v_a_2358_, 1);
lean_dec(v_unused_2427_);
v_unused_2428_ = lean_ctor_get(v_a_2358_, 0);
lean_dec(v_unused_2428_);
v___x_2413_ = v_a_2358_;
v_isShared_2414_ = v_isSharedCheck_2426_;
goto v_resetjp_2412_;
}
else
{
lean_dec(v_a_2358_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2426_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v_fst_2416_; lean_object* v___x_2418_; 
v___x_2415_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_2357_, v_cursor_2363_);
v_fst_2416_ = lean_ctor_get(v___x_2415_, 0);
lean_inc(v_fst_2416_);
lean_dec_ref(v___x_2415_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 1, v_fst_2416_);
v___x_2418_ = v___x_2365_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_zipper_2361_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_fst_2416_);
v___x_2418_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v___x_2419_ = lean_unsigned_to_nat(1u);
v___x_2420_ = lean_nat_add(v_matched_2362_, v___x_2419_);
lean_dec(v_matched_2362_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 1, v___x_2420_);
lean_ctor_set(v___x_2413_, 0, v___x_2418_);
v___x_2422_ = v___x_2413_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v___x_2420_);
v___x_2422_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
v_a_2358_ = v___x_2422_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2441_; 
lean_inc(v_matched_2362_);
lean_del_object(v___x_2405_);
lean_dec_ref(v_cursor_2363_);
v_isSharedCheck_2441_ = !lean_is_exclusive(v_a_2358_);
if (v_isSharedCheck_2441_ == 0)
{
lean_object* v_unused_2442_; lean_object* v_unused_2443_; 
v_unused_2442_ = lean_ctor_get(v_a_2358_, 1);
lean_dec(v_unused_2442_);
v_unused_2443_ = lean_ctor_get(v_a_2358_, 0);
lean_dec(v_unused_2443_);
v___x_2430_ = v_a_2358_;
v_isShared_2431_ = v_isSharedCheck_2441_;
goto v_resetjp_2429_;
}
else
{
lean_dec(v_a_2358_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2441_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v___x_2433_; 
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 1, v_fst_2402_);
v___x_2433_ = v___x_2365_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v_zipper_2361_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_fst_2402_);
v___x_2433_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2437_; 
v___x_2434_ = lean_unsigned_to_nat(1u);
v___x_2435_ = lean_nat_add(v_matched_2362_, v___x_2434_);
lean_dec(v_matched_2362_);
if (v_isShared_2431_ == 0)
{
lean_ctor_set(v___x_2430_, 1, v___x_2435_);
lean_ctor_set(v___x_2430_, 0, v___x_2433_);
v___x_2437_ = v___x_2430_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v___x_2433_);
lean_ctor_set(v_reuseFailAlloc_2439_, 1, v___x_2435_);
v___x_2437_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
v_a_2358_ = v___x_2437_;
goto _start;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg___boxed(lean_object* v_s_2449_, lean_object* v_a_2450_, lean_object* v___y_2451_){
_start:
{
lean_object* v_res_2452_; 
v_res_2452_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2449_, v_a_2450_, v___y_2451_);
lean_dec_ref(v_s_2449_);
return v_res_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(lean_object* v_s_2453_, lean_object* v_a_2454_){
_start:
{
lean_object* v_toLineState_2455_; lean_object* v_cursor_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2486_; 
v_toLineState_2455_ = lean_ctor_get(v_a_2454_, 0);
lean_inc_ref(v_toLineState_2455_);
v_cursor_2456_ = lean_ctor_get(v_toLineState_2455_, 1);
v_isSharedCheck_2486_ = !lean_is_exclusive(v_toLineState_2455_);
if (v_isSharedCheck_2486_ == 0)
{
lean_object* v_unused_2487_; 
v_unused_2487_ = lean_ctor_get(v_toLineState_2455_, 0);
lean_dec(v_unused_2487_);
v___x_2458_ = v_toLineState_2455_;
v_isShared_2459_ = v_isSharedCheck_2486_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_cursor_2456_);
lean_dec(v_toLineState_2455_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2486_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2460_; lean_object* v___x_2462_; 
v___x_2460_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 0, v___x_2460_);
v___x_2462_ = v___x_2458_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2460_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_cursor_2456_);
v___x_2462_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2463_ = lean_unsigned_to_nat(0u);
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2453_, v_a_2454_, v___x_2464_);
if (lean_obj_tag(v___x_2465_) == 0)
{
lean_object* v_a_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2474_; 
v_a_2466_ = lean_ctor_get(v___x_2465_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2465_);
if (v_isSharedCheck_2474_ == 0)
{
lean_object* v_unused_2475_; 
v_unused_2475_ = lean_ctor_get(v___x_2465_, 1);
lean_dec(v_unused_2475_);
v___x_2468_ = v___x_2465_;
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_a_2466_);
lean_dec(v___x_2465_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2470_ = lean_box(0);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 1, v_a_2466_);
lean_ctor_set(v___x_2468_, 0, v___x_2470_);
v___x_2472_ = v___x_2468_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2473_, 1, v_a_2466_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
else
{
lean_object* v_a_2476_; lean_object* v_a_2477_; lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2484_; 
v_a_2476_ = lean_ctor_get(v___x_2465_, 0);
v_a_2477_ = lean_ctor_get(v___x_2465_, 1);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___x_2465_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2479_ = v___x_2465_;
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
else
{
lean_inc(v_a_2477_);
lean_inc(v_a_2476_);
lean_dec(v___x_2465_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
lean_object* v___x_2482_; 
if (v_isShared_2480_ == 0)
{
v___x_2482_ = v___x_2479_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_a_2476_);
lean_ctor_set(v_reuseFailAlloc_2483_, 1, v_a_2477_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers___boxed(lean_object* v_s_2488_, lean_object* v_a_2489_){
_start:
{
lean_object* v_res_2490_; 
v_res_2490_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(v_s_2488_, v_a_2489_);
lean_dec_ref(v_s_2488_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0(lean_object* v_s_2491_, lean_object* v_inst_2492_, lean_object* v_a_2493_, lean_object* v___y_2494_){
_start:
{
lean_object* v___x_2495_; 
v___x_2495_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2491_, v_a_2493_, v___y_2494_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___boxed(lean_object* v_s_2496_, lean_object* v_inst_2497_, lean_object* v_a_2498_, lean_object* v___y_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0(v_s_2496_, v_inst_2497_, v_a_2498_, v___y_2499_);
lean_dec_ref(v_s_2496_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0(lean_object* v_s_2501_, lean_object* v_x1_2502_, lean_object* v_x2_2503_){
_start:
{
lean_object* v___x_2504_; 
v___x_2504_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_2501_, v_x1_2502_, v_x2_2503_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0___boxed(lean_object* v_s_2505_, lean_object* v_x1_2506_, lean_object* v_x2_2507_){
_start:
{
lean_object* v_res_2508_; 
v_res_2508_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0(v_s_2505_, v_x1_2506_, v_x2_2507_);
lean_dec_ref(v_s_2505_);
return v_res_2508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading(lean_object* v_s_2528_, lean_object* v_a_2529_){
_start:
{
lean_object* v___y_2531_; lean_object* v_toLineState_2534_; lean_object* v_zipper_2535_; lean_object* v_matched_2536_; lean_object* v_cursor_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2618_; 
v_toLineState_2534_ = lean_ctor_get(v_a_2529_, 0);
lean_inc_ref(v_toLineState_2534_);
v_zipper_2535_ = lean_ctor_get(v_toLineState_2534_, 0);
lean_inc_ref(v_zipper_2535_);
v_matched_2536_ = lean_ctor_get(v_a_2529_, 1);
v_cursor_2537_ = lean_ctor_get(v_toLineState_2534_, 1);
v_isSharedCheck_2618_ = !lean_is_exclusive(v_toLineState_2534_);
if (v_isSharedCheck_2618_ == 0)
{
lean_object* v_unused_2619_; 
v_unused_2619_ = lean_ctor_get(v_toLineState_2534_, 0);
lean_dec(v_unused_2619_);
v___x_2539_ = v_toLineState_2534_;
v_isShared_2540_ = v_isSharedCheck_2618_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_cursor_2537_);
lean_dec(v_toLineState_2534_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2618_;
goto v_resetjp_2538_;
}
v___jp_2530_:
{
lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2532_ = lean_box(0);
v___x_2533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
lean_ctor_set(v___x_2533_, 1, v___y_2531_);
return v___x_2533_;
}
v_resetjp_2538_:
{
lean_object* v_document_2541_; lean_object* v_spine_2542_; lean_object* v_openLeaf_x3f_2543_; lean_object* v_blankLineFloor_x3f_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2617_; 
v_document_2541_ = lean_ctor_get(v_zipper_2535_, 0);
v_spine_2542_ = lean_ctor_get(v_zipper_2535_, 1);
v_openLeaf_x3f_2543_ = lean_ctor_get(v_zipper_2535_, 2);
v_blankLineFloor_x3f_2544_ = lean_ctor_get(v_zipper_2535_, 3);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_zipper_2535_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2546_ = v_zipper_2535_;
v_isShared_2547_ = v_isSharedCheck_2617_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_blankLineFloor_x3f_2544_);
lean_inc(v_openLeaf_x3f_2543_);
lean_inc(v_spine_2542_);
lean_inc(v_document_2541_);
lean_dec(v_zipper_2535_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2617_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2548_; uint8_t v___x_2549_; 
v___x_2548_ = lean_array_get_size(v_spine_2542_);
v___x_2549_ = lean_nat_dec_eq(v___x_2548_, v_matched_2536_);
if (v___x_2549_ == 0)
{
lean_object* v___x_2550_; lean_object* v___x_2551_; 
lean_del_object(v___x_2546_);
lean_dec(v_blankLineFloor_x3f_2544_);
lean_dec(v_openLeaf_x3f_2543_);
lean_dec_ref(v_spine_2542_);
lean_dec_ref(v_document_2541_);
lean_del_object(v___x_2539_);
lean_dec_ref(v_cursor_2537_);
lean_dec_ref(v_s_2528_);
v___x_2550_ = lean_box(0);
v___x_2551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2551_, 0, v___x_2550_);
lean_ctor_set(v___x_2551_, 1, v_a_2529_);
return v___x_2551_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_2543_) == 1)
{
lean_object* v_val_2552_; 
v_val_2552_ = lean_ctor_get(v_openLeaf_x3f_2543_, 0);
lean_inc(v_val_2552_);
lean_dec_ref_known(v_openLeaf_x3f_2543_, 1);
if (lean_obj_tag(v_val_2552_) == 0)
{
lean_object* v_lines_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2616_; 
v_lines_2553_ = lean_ctor_get(v_val_2552_, 0);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_val_2552_);
if (v_isSharedCheck_2616_ == 0)
{
v___x_2555_ = v_val_2552_;
v_isShared_2556_ = v_isSharedCheck_2616_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_lines_2553_);
lean_dec(v_val_2552_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2616_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_inc_ref(v_cursor_2537_);
v___x_2557_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2528_, v_cursor_2537_);
v___x_2558_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_2528_, v___x_2557_);
if (lean_obj_tag(v___x_2558_) == 1)
{
lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2611_; 
v_isSharedCheck_2611_ = !lean_is_exclusive(v_a_2529_);
if (v_isSharedCheck_2611_ == 0)
{
lean_object* v_unused_2612_; lean_object* v_unused_2613_; 
v_unused_2612_ = lean_ctor_get(v_a_2529_, 1);
lean_dec(v_unused_2612_);
v_unused_2613_ = lean_ctor_get(v_a_2529_, 0);
lean_dec(v_unused_2613_);
v___x_2560_ = v_a_2529_;
v_isShared_2561_ = v_isSharedCheck_2611_;
goto v_resetjp_2559_;
}
else
{
lean_dec(v_a_2529_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2611_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
lean_object* v_val_2562_; lean_object* v_fst_2563_; lean_object* v_snd_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v_fst_2567_; lean_object* v_snd_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2610_; 
v_val_2562_ = lean_ctor_get(v___x_2558_, 0);
lean_inc(v_val_2562_);
lean_dec_ref_known(v___x_2558_, 1);
v_fst_2563_ = lean_ctor_get(v_val_2562_, 0);
lean_inc(v_fst_2563_);
v_snd_2564_ = lean_ctor_get(v_val_2562_, 1);
lean_inc(v_snd_2564_);
lean_dec(v_val_2562_);
v___x_2565_ = l_Lean_Markdown_InlineSource_ofLines(v_s_2528_, v_lines_2553_);
v___x_2566_ = l_Lean_Markdown_extractRefDefs(v_s_2528_, v___x_2565_);
v_fst_2567_ = lean_ctor_get(v___x_2566_, 0);
v_snd_2568_ = lean_ctor_get(v___x_2566_, 1);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2566_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2570_ = v___x_2566_;
v_isShared_2571_ = v_isSharedCheck_2610_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_snd_2568_);
lean_inc(v_fst_2567_);
lean_dec(v___x_2566_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2610_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v_pos_2572_; lean_object* v_stop_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2577_; 
v_pos_2572_ = lean_ctor_get(v_cursor_2537_, 0);
v_stop_2573_ = lean_ctor_get(v_cursor_2537_, 1);
lean_inc(v_stop_2573_);
lean_inc(v_pos_2572_);
v___x_2574_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_2572_, v_stop_2573_);
v___x_2575_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2540_ == 0)
{
lean_ctor_set(v___x_2539_, 0, v___x_2575_);
v___x_2577_ = v___x_2539_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2575_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_cursor_2537_);
v___x_2577_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
lean_object* v___x_2578_; lean_object* v___x_2580_; 
v___x_2578_ = lean_unsigned_to_nat(0u);
if (v_isShared_2561_ == 0)
{
lean_ctor_set(v___x_2560_, 1, v___x_2578_);
lean_ctor_set(v___x_2560_, 0, v___x_2577_);
v___x_2580_ = v___x_2560_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v___x_2577_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v___x_2578_);
v___x_2580_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___y_2582_; lean_object* v___x_2597_; lean_object* v___x_2599_; 
v___x_2597_ = lean_box(0);
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 2, v___x_2597_);
v___x_2599_ = v___x_2546_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v_document_2541_);
lean_ctor_set(v_reuseFailAlloc_2607_, 1, v_spine_2542_);
lean_ctor_set(v_reuseFailAlloc_2607_, 2, v___x_2597_);
lean_ctor_set(v_reuseFailAlloc_2607_, 3, v_blankLineFloor_x3f_2544_);
v___x_2599_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2598_;
}
v___jp_2581_:
{
if (lean_obj_tag(v_snd_2568_) == 0)
{
lean_object* v___x_2583_; lean_object* v___x_2585_; 
lean_dec(v_snd_2564_);
lean_dec(v_fst_2563_);
v___x_2583_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_2574_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v___x_2583_);
v___x_2585_ = v___x_2555_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v___x_2583_);
v___x_2585_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___x_2586_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_2528_, v___y_2582_, v___x_2585_);
lean_dec_ref(v_s_2528_);
if (v_isShared_2571_ == 0)
{
lean_ctor_set_tag(v___x_2570_, 1);
lean_ctor_set(v___x_2570_, 1, v___x_2580_);
lean_ctor_set(v___x_2570_, 0, v___x_2586_);
v___x_2588_ = v___x_2570_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2586_);
lean_ctor_set(v_reuseFailAlloc_2589_, 1, v___x_2580_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
else
{
lean_object* v_val_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2595_; 
lean_dec_ref(v___x_2574_);
lean_del_object(v___x_2555_);
v_val_2591_ = lean_ctor_get(v_snd_2568_, 0);
lean_inc(v_val_2591_);
lean_dec_ref_known(v_snd_2568_, 1);
v___x_2592_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2592_, 0, v_fst_2563_);
lean_ctor_set(v___x_2592_, 1, v_val_2591_);
lean_ctor_set(v___x_2592_, 2, v_snd_2564_);
v___x_2593_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_2528_, v___y_2582_, v___x_2592_);
lean_dec_ref(v_s_2528_);
if (v_isShared_2571_ == 0)
{
lean_ctor_set_tag(v___x_2570_, 1);
lean_ctor_set(v___x_2570_, 1, v___x_2580_);
lean_ctor_set(v___x_2570_, 0, v___x_2593_);
v___x_2595_ = v___x_2570_;
goto v_reusejp_2594_;
}
else
{
lean_object* v_reuseFailAlloc_2596_; 
v_reuseFailAlloc_2596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2596_, 0, v___x_2593_);
lean_ctor_set(v_reuseFailAlloc_2596_, 1, v___x_2580_);
v___x_2595_ = v_reuseFailAlloc_2596_;
goto v_reusejp_2594_;
}
v_reusejp_2594_:
{
return v___x_2595_;
}
}
}
v_reusejp_2598_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; uint8_t v___x_2602_; 
v___x_2600_ = lean_array_get_size(v_fst_2567_);
v___x_2601_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__9));
v___x_2602_ = lean_nat_dec_lt(v___x_2578_, v___x_2600_);
if (v___x_2602_ == 0)
{
lean_dec(v_fst_2567_);
v___y_2582_ = v___x_2599_;
goto v___jp_2581_;
}
else
{
lean_object* v___f_2603_; size_t v___x_2604_; size_t v___x_2605_; lean_object* v___x_2606_; 
lean_inc_ref(v_s_2528_);
v___f_2603_ = lean_alloc_closure((void*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2603_, 0, v_s_2528_);
v___x_2604_ = ((size_t)0ULL);
v___x_2605_ = lean_usize_of_nat(v___x_2600_);
v___x_2606_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2601_, v___f_2603_, v_fst_2567_, v___x_2604_, v___x_2605_, v___x_2599_);
v___y_2582_ = v___x_2606_;
goto v___jp_2581_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
lean_dec(v___x_2558_);
lean_del_object(v___x_2555_);
lean_dec_ref(v_lines_2553_);
lean_del_object(v___x_2546_);
lean_dec(v_blankLineFloor_x3f_2544_);
lean_dec_ref(v_spine_2542_);
lean_dec_ref(v_document_2541_);
lean_del_object(v___x_2539_);
lean_dec_ref(v_cursor_2537_);
lean_dec_ref(v_s_2528_);
v___x_2614_ = lean_box(0);
v___x_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2614_);
lean_ctor_set(v___x_2615_, 1, v_a_2529_);
return v___x_2615_;
}
}
}
else
{
lean_dec(v_val_2552_);
lean_del_object(v___x_2546_);
lean_dec(v_blankLineFloor_x3f_2544_);
lean_dec_ref(v_spine_2542_);
lean_dec_ref(v_document_2541_);
lean_del_object(v___x_2539_);
lean_dec_ref(v_cursor_2537_);
lean_dec_ref(v_s_2528_);
v___y_2531_ = v_a_2529_;
goto v___jp_2530_;
}
}
else
{
lean_del_object(v___x_2546_);
lean_dec(v_blankLineFloor_x3f_2544_);
lean_dec(v_openLeaf_x3f_2543_);
lean_dec_ref(v_spine_2542_);
lean_dec_ref(v_document_2541_);
lean_del_object(v___x_2539_);
lean_dec_ref(v_cursor_2537_);
lean_dec_ref(v_s_2528_);
v___y_2531_ = v_a_2529_;
goto v___jp_2530_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation(lean_object* v_s_2620_, lean_object* v_a_2621_){
_start:
{
lean_object* v___y_2623_; lean_object* v_toLineState_2626_; lean_object* v_zipper_2627_; lean_object* v_matched_2628_; lean_object* v_cursor_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2663_; 
v_toLineState_2626_ = lean_ctor_get(v_a_2621_, 0);
lean_inc_ref(v_toLineState_2626_);
v_zipper_2627_ = lean_ctor_get(v_toLineState_2626_, 0);
lean_inc_ref(v_zipper_2627_);
v_matched_2628_ = lean_ctor_get(v_a_2621_, 1);
v_cursor_2629_ = lean_ctor_get(v_toLineState_2626_, 1);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_toLineState_2626_);
if (v_isSharedCheck_2663_ == 0)
{
lean_object* v_unused_2664_; 
v_unused_2664_ = lean_ctor_get(v_toLineState_2626_, 0);
lean_dec(v_unused_2664_);
v___x_2631_ = v_toLineState_2626_;
v_isShared_2632_ = v_isSharedCheck_2663_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_cursor_2629_);
lean_dec(v_toLineState_2626_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2663_;
goto v_resetjp_2630_;
}
v___jp_2622_:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2624_ = lean_box(0);
v___x_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2624_);
lean_ctor_set(v___x_2625_, 1, v___y_2623_);
return v___x_2625_;
}
v_resetjp_2630_:
{
lean_object* v_spine_2633_; lean_object* v_openLeaf_x3f_2634_; lean_object* v___x_2635_; uint8_t v___x_2636_; 
v_spine_2633_ = lean_ctor_get(v_zipper_2627_, 1);
v_openLeaf_x3f_2634_ = lean_ctor_get(v_zipper_2627_, 2);
v___x_2635_ = lean_array_get_size(v_spine_2633_);
v___x_2636_ = lean_nat_dec_lt(v_matched_2628_, v___x_2635_);
if (v___x_2636_ == 0)
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
lean_del_object(v___x_2631_);
lean_dec_ref(v_cursor_2629_);
lean_dec_ref(v_zipper_2627_);
v___x_2637_ = lean_box(0);
v___x_2638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
lean_ctor_set(v___x_2638_, 1, v_a_2621_);
return v___x_2638_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_2634_) == 1)
{
lean_object* v_val_2639_; 
v_val_2639_ = lean_ctor_get(v_openLeaf_x3f_2634_, 0);
if (lean_obj_tag(v_val_2639_) == 0)
{
lean_object* v___x_2640_; uint8_t v___x_2641_; 
lean_inc_ref(v_cursor_2629_);
v___x_2640_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2620_, v_cursor_2629_);
v___x_2641_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_2620_, v___x_2640_);
if (v___x_2641_ == 0)
{
lean_object* v___x_2643_; uint8_t v_isShared_2644_; uint8_t v_isSharedCheck_2658_; 
v_isSharedCheck_2658_ = !lean_is_exclusive(v_a_2621_);
if (v_isSharedCheck_2658_ == 0)
{
lean_object* v_unused_2659_; lean_object* v_unused_2660_; 
v_unused_2659_ = lean_ctor_get(v_a_2621_, 1);
lean_dec(v_unused_2659_);
v_unused_2660_ = lean_ctor_get(v_a_2621_, 0);
lean_dec(v_unused_2660_);
v___x_2643_ = v_a_2621_;
v_isShared_2644_ = v_isSharedCheck_2658_;
goto v_resetjp_2642_;
}
else
{
lean_dec(v_a_2621_);
v___x_2643_ = lean_box(0);
v_isShared_2644_ = v_isSharedCheck_2658_;
goto v_resetjp_2642_;
}
v_resetjp_2642_:
{
lean_object* v_pos_2645_; lean_object* v_stop_2646_; lean_object* v___x_2647_; lean_object* v___x_2649_; 
v_pos_2645_ = lean_ctor_get(v_cursor_2629_, 0);
lean_inc(v_pos_2645_);
v_stop_2646_ = lean_ctor_get(v_cursor_2629_, 1);
lean_inc(v_stop_2646_);
v___x_2647_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2632_ == 0)
{
lean_ctor_set(v___x_2631_, 0, v___x_2647_);
v___x_2649_ = v___x_2631_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_cursor_2629_);
v___x_2649_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
lean_object* v___x_2650_; lean_object* v___x_2652_; 
v___x_2650_ = lean_unsigned_to_nat(0u);
if (v_isShared_2644_ == 0)
{
lean_ctor_set(v___x_2643_, 1, v___x_2650_);
lean_ctor_set(v___x_2643_, 0, v___x_2649_);
v___x_2652_ = v___x_2643_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2649_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v___x_2650_);
v___x_2652_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2653_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_2645_, v_stop_2646_);
v___x_2654_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_2627_, v___x_2653_);
v___x_2655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2654_);
lean_ctor_set(v___x_2655_, 1, v___x_2652_);
return v___x_2655_;
}
}
}
}
else
{
lean_object* v___x_2661_; lean_object* v___x_2662_; 
lean_del_object(v___x_2631_);
lean_dec_ref(v_cursor_2629_);
lean_dec_ref(v_zipper_2627_);
v___x_2661_ = lean_box(0);
v___x_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2661_);
lean_ctor_set(v___x_2662_, 1, v_a_2621_);
return v___x_2662_;
}
}
else
{
lean_del_object(v___x_2631_);
lean_dec_ref(v_cursor_2629_);
lean_dec_ref(v_zipper_2627_);
v___y_2623_ = v_a_2621_;
goto v___jp_2622_;
}
}
else
{
lean_del_object(v___x_2631_);
lean_dec_ref(v_cursor_2629_);
lean_dec_ref(v_zipper_2627_);
v___y_2623_ = v_a_2621_;
goto v___jp_2622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation___boxed(lean_object* v_s_2665_, lean_object* v_a_2666_){
_start:
{
lean_object* v_res_2667_; 
v_res_2667_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation(v_s_2665_, v_a_2666_);
lean_dec_ref(v_s_2665_);
return v_res_2667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(lean_object* v_matched_2668_, lean_object* v_s_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v_spine_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; 
v_spine_2671_ = lean_ctor_get(v_a_2670_, 1);
v___x_2672_ = lean_array_get_size(v_spine_2671_);
v___x_2673_ = lean_nat_dec_lt(v_matched_2668_, v___x_2672_);
if (v___x_2673_ == 0)
{
return v_a_2670_;
}
else
{
lean_object* v___x_2674_; 
v___x_2674_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_2669_, v_a_2670_);
v_a_2670_ = v___x_2674_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg___boxed(lean_object* v_matched_2676_, lean_object* v_s_2677_, lean_object* v_a_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2676_, v_s_2677_, v_a_2678_);
lean_dec_ref(v_s_2677_);
lean_dec(v_matched_2676_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove(lean_object* v_s_2680_, lean_object* v_matched_2681_, lean_object* v_z_2682_){
_start:
{
lean_object* v___x_2683_; 
v___x_2683_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2681_, v_s_2680_, v_z_2682_);
return v___x_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove___boxed(lean_object* v_s_2684_, lean_object* v_matched_2685_, lean_object* v_z_2686_){
_start:
{
lean_object* v_res_2687_; 
v_res_2687_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove(v_s_2684_, v_matched_2685_, v_z_2686_);
lean_dec(v_matched_2685_);
lean_dec_ref(v_s_2684_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0(lean_object* v_matched_2688_, lean_object* v_s_2689_, lean_object* v_inst_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v___x_2692_; 
v___x_2692_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2688_, v_s_2689_, v_a_2691_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___boxed(lean_object* v_matched_2693_, lean_object* v_s_2694_, lean_object* v_inst_2695_, lean_object* v_a_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0(v_matched_2693_, v_s_2694_, v_inst_2695_, v_a_2696_);
lean_dec_ref(v_s_2694_);
lean_dec(v_matched_2693_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers(lean_object* v_s_2698_, lean_object* v_matched_2699_, lean_object* v_a_2700_){
_start:
{
lean_object* v_zipper_2701_; lean_object* v_cursor_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2712_; 
v_zipper_2701_ = lean_ctor_get(v_a_2700_, 0);
v_cursor_2702_ = lean_ctor_get(v_a_2700_, 1);
v_isSharedCheck_2712_ = !lean_is_exclusive(v_a_2700_);
if (v_isSharedCheck_2712_ == 0)
{
v___x_2704_ = v_a_2700_;
v_isShared_2705_ = v_isSharedCheck_2712_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_cursor_2702_);
lean_inc(v_zipper_2701_);
lean_dec(v_a_2700_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2712_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2709_; 
v___x_2706_ = lean_box(0);
v___x_2707_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2699_, v_s_2698_, v_zipper_2701_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 0, v___x_2707_);
v___x_2709_ = v___x_2704_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_cursor_2702_);
v___x_2709_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2706_);
lean_ctor_set(v___x_2710_, 1, v___x_2709_);
return v___x_2710_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers___boxed(lean_object* v_s_2713_, lean_object* v_matched_2714_, lean_object* v_a_2715_){
_start:
{
lean_object* v_res_2716_; 
v_res_2716_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers(v_s_2713_, v_matched_2714_, v_a_2715_);
lean_dec(v_matched_2714_);
lean_dec_ref(v_s_2713_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode(lean_object* v_s_2717_, lean_object* v_a_2718_){
_start:
{
lean_object* v___y_2720_; lean_object* v_zipper_2723_; lean_object* v_openLeaf_x3f_2724_; 
v_zipper_2723_ = lean_ctor_get(v_a_2718_, 0);
v_openLeaf_x3f_2724_ = lean_ctor_get(v_zipper_2723_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2724_) == 1)
{
lean_object* v_val_2725_; 
v_val_2725_ = lean_ctor_get(v_openLeaf_x3f_2724_, 0);
if (lean_obj_tag(v_val_2725_) == 1)
{
lean_object* v_cursor_2726_; lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2759_; 
lean_inc_ref(v_zipper_2723_);
v_cursor_2726_ = lean_ctor_get(v_a_2718_, 1);
v_isSharedCheck_2759_ = !lean_is_exclusive(v_a_2718_);
if (v_isSharedCheck_2759_ == 0)
{
lean_object* v_unused_2760_; 
v_unused_2760_ = lean_ctor_get(v_a_2718_, 0);
lean_dec(v_unused_2760_);
v___x_2728_ = v_a_2718_;
v_isShared_2729_ = v_isSharedCheck_2759_;
goto v_resetjp_2727_;
}
else
{
lean_inc(v_cursor_2726_);
lean_dec(v_a_2718_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2759_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
lean_object* v_info_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v_info_2730_ = lean_ctor_get(v_val_2725_, 0);
lean_inc_ref(v_cursor_2726_);
v___x_2731_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2717_, v_cursor_2726_);
v___x_2732_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_2717_, v___x_2731_, v_info_2730_);
if (lean_obj_tag(v___x_2732_) == 0)
{
lean_object* v_openIndent_2733_; lean_object* v___x_2734_; lean_object* v_fst_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2749_; 
v_openIndent_2733_ = lean_ctor_get(v_info_2730_, 1);
lean_inc(v_openIndent_2733_);
lean_inc_ref(v_cursor_2726_);
v___x_2734_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_2717_, v_cursor_2726_, v_openIndent_2733_);
v_fst_2735_ = lean_ctor_get(v___x_2734_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2734_);
if (v_isSharedCheck_2749_ == 0)
{
lean_object* v_unused_2750_; 
v_unused_2750_ = lean_ctor_get(v___x_2734_, 1);
lean_dec(v_unused_2750_);
v___x_2737_ = v___x_2734_;
v_isShared_2738_ = v_isSharedCheck_2749_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_fst_2735_);
lean_dec(v___x_2734_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2749_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
v___x_2739_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 0, v___x_2739_);
v___x_2741_ = v___x_2728_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2748_, 1, v_cursor_2726_);
v___x_2741_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2746_; 
v___x_2742_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2717_, v_fst_2735_);
v___x_2743_ = l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(v_zipper_2723_, v___x_2742_);
v___x_2744_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2743_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set_tag(v___x_2737_, 1);
lean_ctor_set(v___x_2737_, 1, v___x_2741_);
lean_ctor_set(v___x_2737_, 0, v___x_2744_);
v___x_2746_ = v___x_2737_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2744_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v___x_2741_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
}
else
{
lean_object* v_val_2751_; lean_object* v___x_2752_; lean_object* v___x_2754_; 
v_val_2751_ = lean_ctor_get(v___x_2732_, 0);
lean_inc(v_val_2751_);
lean_dec_ref_known(v___x_2732_, 1);
v___x_2752_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 0, v___x_2752_);
v___x_2754_ = v___x_2728_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v_cursor_2726_);
v___x_2754_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2755_ = l_Lean_Markdown_BlockZipper_closeFencedCode(v_s_2717_, v_zipper_2723_, v_val_2751_);
v___x_2756_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2755_);
v___x_2757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2757_, 0, v___x_2756_);
lean_ctor_set(v___x_2757_, 1, v___x_2754_);
return v___x_2757_;
}
}
}
}
else
{
v___y_2720_ = v_a_2718_;
goto v___jp_2719_;
}
}
else
{
v___y_2720_ = v_a_2718_;
goto v___jp_2719_;
}
v___jp_2719_:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = lean_box(0);
v___x_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
lean_ctor_set(v___x_2722_, 1, v___y_2720_);
return v___x_2722_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode___boxed(lean_object* v_s_2761_, lean_object* v_a_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode(v_s_2761_, v_a_2762_);
lean_dec_ref(v_s_2761_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock(lean_object* v_s_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v___y_2767_; lean_object* v_zipper_2770_; lean_object* v_openLeaf_x3f_2771_; 
v_zipper_2770_ = lean_ctor_get(v_a_2765_, 0);
v_openLeaf_x3f_2771_ = lean_ctor_get(v_zipper_2770_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2771_) == 1)
{
lean_object* v_val_2772_; 
v_val_2772_ = lean_ctor_get(v_openLeaf_x3f_2771_, 0);
if (lean_obj_tag(v_val_2772_) == 3)
{
lean_object* v_cursor_2773_; lean_object* v___x_2775_; uint8_t v_isShared_2776_; uint8_t v_isSharedCheck_2820_; 
lean_inc_ref(v_zipper_2770_);
v_cursor_2773_ = lean_ctor_get(v_a_2765_, 1);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_a_2765_);
if (v_isSharedCheck_2820_ == 0)
{
lean_object* v_unused_2821_; 
v_unused_2821_ = lean_ctor_get(v_a_2765_, 0);
lean_dec(v_unused_2821_);
v___x_2775_ = v_a_2765_;
v_isShared_2776_ = v_isSharedCheck_2820_;
goto v_resetjp_2774_;
}
else
{
lean_inc(v_cursor_2773_);
lean_dec(v_a_2765_);
v___x_2775_ = lean_box(0);
v_isShared_2776_ = v_isSharedCheck_2820_;
goto v_resetjp_2774_;
}
v_resetjp_2774_:
{
uint8_t v_kind_2777_; uint8_t v___x_2778_; 
v_kind_2777_ = lean_ctor_get_uint8(v_val_2772_, sizeof(void*)*1);
v___x_2778_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_kind_2777_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2779_; lean_object* v_source_2780_; uint8_t v___x_2781_; 
lean_inc_ref(v_cursor_2773_);
v___x_2779_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2764_, v_cursor_2773_);
v_source_2780_ = lean_ctor_get(v___x_2779_, 0);
v___x_2781_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_2764_, v_kind_2777_, v_source_2780_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
lean_inc_ref(v_cursor_2773_);
v___x_2782_ = l_Lean_Markdown_Cursor_isBlank(v_s_2764_, v_cursor_2773_);
if (v___x_2782_ == 0)
{
lean_object* v___x_2783_; lean_object* v___x_2785_; 
v___x_2783_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2783_);
v___x_2785_ = v___x_2775_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_cursor_2773_);
v___x_2785_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2786_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2770_, v___x_2779_);
v___x_2787_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2786_);
v___x_2788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2787_);
lean_ctor_set(v___x_2788_, 1, v___x_2785_);
return v___x_2788_;
}
}
else
{
lean_object* v___x_2790_; lean_object* v___x_2792_; 
v___x_2790_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2790_);
v___x_2792_ = v___x_2775_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2790_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v_cursor_2773_);
v___x_2792_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2793_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2770_, v___x_2779_);
v___x_2794_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_2764_, v___x_2793_);
v___x_2795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2795_, 0, v___x_2794_);
lean_ctor_set(v___x_2795_, 1, v___x_2792_);
return v___x_2795_;
}
}
}
else
{
lean_object* v___x_2797_; lean_object* v___x_2799_; 
v___x_2797_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2797_);
v___x_2799_ = v___x_2775_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2804_, 1, v_cursor_2773_);
v___x_2799_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2800_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2770_, v___x_2779_);
v___x_2801_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2764_, v___x_2800_);
v___x_2802_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2801_);
v___x_2803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2803_, 0, v___x_2802_);
lean_ctor_set(v___x_2803_, 1, v___x_2799_);
return v___x_2803_;
}
}
}
else
{
uint8_t v___x_2805_; 
lean_inc_ref(v_cursor_2773_);
v___x_2805_ = l_Lean_Markdown_Cursor_isBlank(v_s_2764_, v_cursor_2773_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; lean_object* v___x_2808_; 
v___x_2806_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2773_);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2806_);
v___x_2808_ = v___x_2775_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v_cursor_2773_);
v___x_2808_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2809_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2764_, v_cursor_2773_);
v___x_2810_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2770_, v___x_2809_);
v___x_2811_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2810_);
v___x_2812_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2812_, 0, v___x_2811_);
lean_ctor_set(v___x_2812_, 1, v___x_2808_);
return v___x_2812_;
}
}
else
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2817_; 
v___x_2814_ = lean_box(0);
v___x_2815_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2764_, v_zipper_2770_);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 0, v___x_2815_);
v___x_2817_ = v___x_2775_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_cursor_2773_);
v___x_2817_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2818_; 
v___x_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2818_, 0, v___x_2814_);
lean_ctor_set(v___x_2818_, 1, v___x_2817_);
return v___x_2818_;
}
}
}
}
}
else
{
v___y_2767_ = v_a_2765_;
goto v___jp_2766_;
}
}
else
{
v___y_2767_ = v_a_2765_;
goto v___jp_2766_;
}
v___jp_2766_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2768_ = lean_box(0);
v___x_2769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2769_, 0, v___x_2768_);
lean_ctor_set(v___x_2769_, 1, v___y_2767_);
return v___x_2769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock___boxed(lean_object* v_s_2822_, lean_object* v_a_2823_){
_start:
{
lean_object* v_res_2824_; 
v_res_2824_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock(v_s_2822_, v_a_2823_);
lean_dec_ref(v_s_2822_);
return v_res_2824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode(lean_object* v_s_2825_, lean_object* v_a_2826_){
_start:
{
lean_object* v___y_2828_; lean_object* v_zipper_2831_; lean_object* v_openLeaf_x3f_2832_; 
v_zipper_2831_ = lean_ctor_get(v_a_2826_, 0);
v_openLeaf_x3f_2832_ = lean_ctor_get(v_zipper_2831_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2832_) == 1)
{
lean_object* v_val_2833_; 
v_val_2833_ = lean_ctor_get(v_openLeaf_x3f_2832_, 0);
if (lean_obj_tag(v_val_2833_) == 2)
{
lean_object* v_cursor_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2878_; 
lean_inc_ref(v_zipper_2831_);
v_cursor_2834_ = lean_ctor_get(v_a_2826_, 1);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_a_2826_);
if (v_isSharedCheck_2878_ == 0)
{
lean_object* v_unused_2879_; 
v_unused_2879_ = lean_ctor_get(v_a_2826_, 0);
lean_dec(v_unused_2879_);
v___x_2836_ = v_a_2826_;
v_isShared_2837_ = v_isSharedCheck_2878_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_cursor_2834_);
lean_dec(v_a_2826_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2878_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2838_; lean_object* v_after_2839_; lean_object* v_indent_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2877_; 
lean_inc_ref(v_cursor_2834_);
v___x_2838_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2825_, v_cursor_2834_);
v_after_2839_ = lean_ctor_get(v___x_2838_, 0);
v_indent_2840_ = lean_ctor_get(v___x_2838_, 1);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2838_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2842_ = v___x_2838_;
v_isShared_2843_ = v_isSharedCheck_2877_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_indent_2840_);
lean_inc(v_after_2839_);
lean_dec(v___x_2838_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2877_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v_pos_2844_; lean_object* v_stop_2845_; uint8_t v___x_2846_; 
v_pos_2844_ = lean_ctor_get(v_after_2839_, 0);
lean_inc(v_pos_2844_);
v_stop_2845_ = lean_ctor_get(v_after_2839_, 1);
lean_inc(v_stop_2845_);
lean_dec_ref(v_after_2839_);
v___x_2846_ = lean_nat_dec_le(v_stop_2845_, v_pos_2844_);
lean_dec(v_pos_2844_);
lean_dec(v_stop_2845_);
if (v___x_2846_ == 0)
{
lean_object* v___x_2847_; uint8_t v___x_2848_; 
v___x_2847_ = lean_unsigned_to_nat(4u);
v___x_2848_ = lean_nat_dec_le(v___x_2847_, v_indent_2840_);
lean_dec(v_indent_2840_);
if (v___x_2848_ == 0)
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2852_; 
v___x_2849_ = lean_box(0);
v___x_2850_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2825_, v_zipper_2831_);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 0, v___x_2850_);
v___x_2852_ = v___x_2836_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2850_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_cursor_2834_);
v___x_2852_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
lean_object* v___x_2854_; 
if (v_isShared_2843_ == 0)
{
lean_ctor_set(v___x_2842_, 1, v___x_2852_);
lean_ctor_set(v___x_2842_, 0, v___x_2849_);
v___x_2854_ = v___x_2842_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___x_2849_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v___x_2852_);
v___x_2854_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
return v___x_2854_;
}
}
}
else
{
lean_object* v___x_2857_; lean_object* v___x_2859_; 
v___x_2857_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2834_);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 0, v___x_2857_);
v___x_2859_ = v___x_2836_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v___x_2857_);
lean_ctor_set(v_reuseFailAlloc_2866_, 1, v_cursor_2834_);
v___x_2859_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2864_; 
v___x_2860_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_2825_, v_cursor_2834_);
v___x_2861_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(v_zipper_2831_, v___x_2860_);
v___x_2862_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2861_);
if (v_isShared_2843_ == 0)
{
lean_ctor_set_tag(v___x_2842_, 1);
lean_ctor_set(v___x_2842_, 1, v___x_2859_);
lean_ctor_set(v___x_2842_, 0, v___x_2862_);
v___x_2864_ = v___x_2842_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v___x_2862_);
lean_ctor_set(v_reuseFailAlloc_2865_, 1, v___x_2859_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
}
else
{
lean_object* v___x_2867_; lean_object* v___x_2869_; 
lean_dec(v_indent_2840_);
v___x_2867_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2834_);
if (v_isShared_2837_ == 0)
{
lean_ctor_set(v___x_2836_, 0, v___x_2867_);
v___x_2869_ = v___x_2836_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2867_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v_cursor_2834_);
v___x_2869_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2874_; 
v___x_2870_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_2825_, v_cursor_2834_);
v___x_2871_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(v_zipper_2831_, v___x_2870_);
v___x_2872_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_2825_, v___x_2871_);
if (v_isShared_2843_ == 0)
{
lean_ctor_set_tag(v___x_2842_, 1);
lean_ctor_set(v___x_2842_, 1, v___x_2869_);
lean_ctor_set(v___x_2842_, 0, v___x_2872_);
v___x_2874_ = v___x_2842_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v___x_2872_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v___x_2869_);
v___x_2874_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
return v___x_2874_;
}
}
}
}
}
}
else
{
v___y_2828_ = v_a_2826_;
goto v___jp_2827_;
}
}
else
{
v___y_2828_ = v_a_2826_;
goto v___jp_2827_;
}
v___jp_2827_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; 
v___x_2829_ = lean_box(0);
v___x_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2829_);
lean_ctor_set(v___x_2830_, 1, v___y_2828_);
return v___x_2830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode___boxed(lean_object* v_s_2880_, lean_object* v_a_2881_){
_start:
{
lean_object* v_res_2882_; 
v_res_2882_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode(v_s_2880_, v_a_2881_);
lean_dec_ref(v_s_2880_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(lean_object* v_s_2883_, lean_object* v_fst_2884_, lean_object* v_fst_2885_, lean_object* v_____r_2886_, lean_object* v_breakScanFailedAt_x3f_2887_, lean_object* v___y_2888_){
_start:
{
lean_object* v___x_2889_; 
lean_inc(v_fst_2884_);
v___x_2889_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2883_, v_fst_2884_);
if (lean_obj_tag(v___x_2889_) == 1)
{
lean_object* v_val_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2922_; 
lean_dec(v_fst_2884_);
v_val_2890_ = lean_ctor_get(v___x_2889_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2892_ = v___x_2889_;
v_isShared_2893_ = v_isSharedCheck_2922_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_val_2890_);
lean_dec(v___x_2889_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2922_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
lean_object* v_fst_2894_; lean_object* v_snd_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2921_; 
v_fst_2894_ = lean_ctor_get(v_val_2890_, 0);
v_snd_2895_ = lean_ctor_get(v_val_2890_, 1);
v_isSharedCheck_2921_ = !lean_is_exclusive(v_val_2890_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2897_ = v_val_2890_;
v_isShared_2898_ = v_isSharedCheck_2921_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_snd_2895_);
lean_inc(v_fst_2894_);
lean_dec(v_val_2890_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2921_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v_zipper_2899_; lean_object* v___x_2901_; uint8_t v_isShared_2902_; uint8_t v_isSharedCheck_2919_; 
v_zipper_2899_ = lean_ctor_get(v___y_2888_, 0);
v_isSharedCheck_2919_ = !lean_is_exclusive(v___y_2888_);
if (v_isSharedCheck_2919_ == 0)
{
lean_object* v_unused_2920_; 
v_unused_2920_ = lean_ctor_get(v___y_2888_, 1);
lean_dec(v_unused_2920_);
v___x_2901_ = v___y_2888_;
v_isShared_2902_ = v_isSharedCheck_2919_;
goto v_resetjp_2900_;
}
else
{
lean_inc(v_zipper_2899_);
lean_dec(v___y_2888_);
v___x_2901_ = lean_box(0);
v_isShared_2902_ = v_isSharedCheck_2919_;
goto v_resetjp_2900_;
}
v_resetjp_2900_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2908_; 
v___x_2903_ = lean_unsigned_to_nat(1u);
v___x_2904_ = lean_mk_empty_array_with_capacity(v___x_2903_);
v___x_2905_ = lean_array_push(v___x_2904_, v_fst_2894_);
v___x_2906_ = l_Lean_Markdown_BlockZipper_openBlockquote(v_s_2883_, v_zipper_2899_, v___x_2905_);
lean_inc(v_snd_2895_);
if (v_isShared_2902_ == 0)
{
lean_ctor_set(v___x_2901_, 1, v_snd_2895_);
lean_ctor_set(v___x_2901_, 0, v___x_2906_);
v___x_2908_ = v___x_2901_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v___x_2906_);
lean_ctor_set(v_reuseFailAlloc_2918_, 1, v_snd_2895_);
v___x_2908_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
lean_object* v___x_2909_; lean_object* v___x_2911_; 
v___x_2909_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2883_, v_snd_2895_);
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 1, v_breakScanFailedAt_x3f_2887_);
lean_ctor_set(v___x_2897_, 0, v_fst_2885_);
v___x_2911_ = v___x_2897_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_fst_2885_);
lean_ctor_set(v_reuseFailAlloc_2917_, 1, v_breakScanFailedAt_x3f_2887_);
v___x_2911_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
lean_object* v___x_2912_; lean_object* v___x_2914_; 
v___x_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2909_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v___x_2912_);
v___x_2914_ = v___x_2892_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v___x_2912_);
v___x_2914_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
lean_object* v___x_2915_; 
v___x_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2915_, 0, v___x_2914_);
lean_ctor_set(v___x_2915_, 1, v___x_2908_);
return v___x_2915_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2923_; 
lean_dec(v___x_2889_);
lean_inc(v_fst_2884_);
v___x_2923_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_2883_, v_fst_2884_);
if (lean_obj_tag(v___x_2923_) == 1)
{
lean_object* v_val_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2961_; 
v_val_2924_ = lean_ctor_get(v___x_2923_, 0);
v_isSharedCheck_2961_ = !lean_is_exclusive(v___x_2923_);
if (v_isSharedCheck_2961_ == 0)
{
v___x_2926_ = v___x_2923_;
v_isShared_2927_ = v_isSharedCheck_2961_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_val_2924_);
lean_dec(v___x_2923_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2961_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v_zipper_2928_; lean_object* v_openLeaf_x3f_2945_; 
v_zipper_2928_ = lean_ctor_get(v___y_2888_, 0);
v_openLeaf_x3f_2945_ = lean_ctor_get(v_zipper_2928_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2945_) == 1)
{
lean_object* v_val_2946_; 
v_val_2946_ = lean_ctor_get(v_openLeaf_x3f_2945_, 0);
lean_inc(v_val_2946_);
if (lean_obj_tag(v_val_2946_) == 0)
{
lean_object* v___x_2948_; uint8_t v_isShared_2949_; uint8_t v_isSharedCheck_2959_; 
v_isSharedCheck_2959_ = !lean_is_exclusive(v_val_2946_);
if (v_isSharedCheck_2959_ == 0)
{
lean_object* v_unused_2960_; 
v_unused_2960_ = lean_ctor_get(v_val_2946_, 0);
lean_dec(v_unused_2960_);
v___x_2948_ = v_val_2946_;
v_isShared_2949_ = v_isSharedCheck_2959_;
goto v_resetjp_2947_;
}
else
{
lean_dec(v_val_2946_);
v___x_2948_ = lean_box(0);
v_isShared_2949_ = v_isSharedCheck_2959_;
goto v_resetjp_2947_;
}
v_resetjp_2947_:
{
lean_object* v_after_2950_; lean_object* v_kind_2951_; uint8_t v___x_2952_; 
v_after_2950_ = lean_ctor_get(v_val_2924_, 1);
v_kind_2951_ = lean_ctor_get(v_val_2924_, 2);
lean_inc_ref(v_after_2950_);
v___x_2952_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(v_s_2883_, v_after_2950_, v_kind_2951_);
if (v___x_2952_ == 0)
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2956_; 
lean_del_object(v___x_2926_);
lean_dec(v_val_2924_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v_fst_2885_);
lean_ctor_set(v___x_2953_, 1, v_breakScanFailedAt_x3f_2887_);
v___x_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2954_, 0, v_fst_2884_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
if (v_isShared_2949_ == 0)
{
lean_ctor_set(v___x_2948_, 0, v___x_2954_);
v___x_2956_ = v___x_2948_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v___x_2954_);
v___x_2956_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
lean_object* v___x_2957_; 
v___x_2957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2956_);
lean_ctor_set(v___x_2957_, 1, v___y_2888_);
return v___x_2957_;
}
}
else
{
lean_inc_ref(v_zipper_2928_);
lean_del_object(v___x_2948_);
lean_dec_ref(v___y_2888_);
lean_dec(v_fst_2885_);
lean_dec(v_fst_2884_);
goto v___jp_2929_;
}
}
}
else
{
lean_inc_ref(v_zipper_2928_);
lean_dec(v_val_2946_);
lean_dec_ref(v___y_2888_);
lean_dec(v_fst_2885_);
lean_dec(v_fst_2884_);
goto v___jp_2929_;
}
}
else
{
lean_inc_ref(v_zipper_2928_);
lean_dec_ref(v___y_2888_);
lean_dec(v_fst_2885_);
lean_dec(v_fst_2884_);
goto v___jp_2929_;
}
v___jp_2929_:
{
lean_object* v_marker_2930_; lean_object* v_after_2931_; lean_object* v_kind_2932_; lean_object* v_contentColumn_2933_; uint8_t v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2942_; 
v_marker_2930_ = lean_ctor_get(v_val_2924_, 0);
lean_inc_ref(v_marker_2930_);
v_after_2931_ = lean_ctor_get(v_val_2924_, 1);
lean_inc_ref_n(v_after_2931_, 2);
v_kind_2932_ = lean_ctor_get(v_val_2924_, 2);
lean_inc_ref(v_kind_2932_);
v_contentColumn_2933_ = lean_ctor_get(v_val_2924_, 3);
lean_inc(v_contentColumn_2933_);
lean_dec(v_val_2924_);
v___x_2934_ = 1;
v___x_2935_ = l_Lean_Markdown_BlockZipper_openItem(v_s_2883_, v_zipper_2928_, v_kind_2932_, v_marker_2930_, v_contentColumn_2933_);
v___x_2936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2936_, 0, v___x_2935_);
lean_ctor_set(v___x_2936_, 1, v_after_2931_);
v___x_2937_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2883_, v_after_2931_);
v___x_2938_ = lean_box(v___x_2934_);
v___x_2939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2938_);
lean_ctor_set(v___x_2939_, 1, v_breakScanFailedAt_x3f_2887_);
v___x_2940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2937_);
lean_ctor_set(v___x_2940_, 1, v___x_2939_);
if (v_isShared_2927_ == 0)
{
lean_ctor_set(v___x_2926_, 0, v___x_2940_);
v___x_2942_ = v___x_2926_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v___x_2940_);
v___x_2942_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
lean_object* v___x_2943_; 
v___x_2943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v___x_2936_);
return v___x_2943_;
}
}
}
}
else
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; 
lean_dec(v___x_2923_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v_fst_2885_);
lean_ctor_set(v___x_2962_, 1, v_breakScanFailedAt_x3f_2887_);
v___x_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2963_, 0, v_fst_2884_);
lean_ctor_set(v___x_2963_, 1, v___x_2962_);
v___x_2964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2963_);
v___x_2965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2965_, 0, v___x_2964_);
lean_ctor_set(v___x_2965_, 1, v___y_2888_);
return v___x_2965_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0___boxed(lean_object* v_s_2966_, lean_object* v_fst_2967_, lean_object* v_fst_2968_, lean_object* v_____r_2969_, lean_object* v_breakScanFailedAt_x3f_2970_, lean_object* v___y_2971_){
_start:
{
lean_object* v_res_2972_; 
v_res_2972_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2966_, v_fst_2967_, v_fst_2968_, v_____r_2969_, v_breakScanFailedAt_x3f_2970_, v___y_2971_);
lean_dec_ref(v_s_2966_);
return v_res_2972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(lean_object* v_s_2973_, lean_object* v_a_2974_, lean_object* v___y_2975_){
_start:
{
lean_object* v___y_2977_; lean_object* v_snd_3001_; lean_object* v_fst_3002_; lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3041_; 
v_snd_3001_ = lean_ctor_get(v_a_2974_, 1);
v_fst_3002_ = lean_ctor_get(v_a_2974_, 0);
v_isSharedCheck_3041_ = !lean_is_exclusive(v_a_2974_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_3004_ = v_a_2974_;
v_isShared_3005_ = v_isSharedCheck_3041_;
goto v_resetjp_3003_;
}
else
{
lean_inc(v_snd_3001_);
lean_inc(v_fst_3002_);
lean_dec(v_a_2974_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3041_;
goto v_resetjp_3003_;
}
v___jp_2976_:
{
if (lean_obj_tag(v___y_2977_) == 0)
{
lean_object* v_a_2978_; 
v_a_2978_ = lean_ctor_get(v___y_2977_, 0);
lean_inc(v_a_2978_);
if (lean_obj_tag(v_a_2978_) == 0)
{
lean_object* v_a_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2987_; 
v_a_2979_ = lean_ctor_get(v___y_2977_, 1);
v_isSharedCheck_2987_ = !lean_is_exclusive(v___y_2977_);
if (v_isSharedCheck_2987_ == 0)
{
lean_object* v_unused_2988_; 
v_unused_2988_ = lean_ctor_get(v___y_2977_, 0);
lean_dec(v_unused_2988_);
v___x_2981_ = v___y_2977_;
v_isShared_2982_ = v_isSharedCheck_2987_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_a_2979_);
lean_dec(v___y_2977_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2987_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v_a_2983_; lean_object* v___x_2985_; 
v_a_2983_ = lean_ctor_get(v_a_2978_, 0);
lean_inc(v_a_2983_);
lean_dec_ref_known(v_a_2978_, 1);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v_a_2983_);
v___x_2985_ = v___x_2981_;
goto v_reusejp_2984_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v_a_2983_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_a_2979_);
v___x_2985_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2984_;
}
v_reusejp_2984_:
{
return v___x_2985_;
}
}
}
else
{
lean_object* v_a_2989_; lean_object* v_a_2990_; 
v_a_2989_ = lean_ctor_get(v___y_2977_, 1);
lean_inc(v_a_2989_);
lean_dec_ref_known(v___y_2977_, 2);
v_a_2990_ = lean_ctor_get(v_a_2978_, 0);
lean_inc(v_a_2990_);
lean_dec_ref_known(v_a_2978_, 1);
v_a_2974_ = v_a_2990_;
v___y_2975_ = v_a_2989_;
goto _start;
}
}
else
{
lean_object* v_a_2992_; lean_object* v_a_2993_; lean_object* v___x_2995_; uint8_t v_isShared_2996_; uint8_t v_isSharedCheck_3000_; 
v_a_2992_ = lean_ctor_get(v___y_2977_, 0);
v_a_2993_ = lean_ctor_get(v___y_2977_, 1);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___y_2977_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2995_ = v___y_2977_;
v_isShared_2996_ = v_isSharedCheck_3000_;
goto v_resetjp_2994_;
}
else
{
lean_inc(v_a_2993_);
lean_inc(v_a_2992_);
lean_dec(v___y_2977_);
v___x_2995_ = lean_box(0);
v_isShared_2996_ = v_isSharedCheck_3000_;
goto v_resetjp_2994_;
}
v_resetjp_2994_:
{
lean_object* v___x_2998_; 
if (v_isShared_2996_ == 0)
{
v___x_2998_ = v___x_2995_;
goto v_reusejp_2997_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v_a_2992_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_a_2993_);
v___x_2998_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2997_;
}
v_reusejp_2997_:
{
return v___x_2998_;
}
}
}
}
v_resetjp_3003_:
{
lean_object* v_fst_3006_; lean_object* v_snd_3007_; lean_object* v___x_3009_; uint8_t v_isShared_3010_; uint8_t v_isSharedCheck_3040_; 
v_fst_3006_ = lean_ctor_get(v_snd_3001_, 0);
v_snd_3007_ = lean_ctor_get(v_snd_3001_, 1);
v_isSharedCheck_3040_ = !lean_is_exclusive(v_snd_3001_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_3009_ = v_snd_3001_;
v_isShared_3010_ = v_isSharedCheck_3040_;
goto v_resetjp_3008_;
}
else
{
lean_inc(v_snd_3007_);
lean_inc(v_fst_3006_);
lean_dec(v_snd_3001_);
v___x_3009_ = lean_box(0);
v_isShared_3010_ = v_isSharedCheck_3040_;
goto v_resetjp_3008_;
}
v_resetjp_3008_:
{
if (lean_obj_tag(v_snd_3007_) == 0)
{
goto v___jp_3011_;
}
else
{
lean_object* v_after_3032_; lean_object* v_val_3033_; lean_object* v_pos_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
v_after_3032_ = lean_ctor_get(v_fst_3002_, 0);
v_val_3033_ = lean_ctor_get(v_snd_3007_, 0);
v_pos_3034_ = lean_ctor_get(v_after_3032_, 0);
v___x_3035_ = lean_unsigned_to_nat(1u);
v___x_3036_ = lean_nat_add(v_pos_3034_, v___x_3035_);
v___x_3037_ = lean_nat_dec_le(v___x_3036_, v_val_3033_);
lean_dec(v___x_3036_);
if (v___x_3037_ == 0)
{
goto v___jp_3011_;
}
else
{
lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_del_object(v___x_3009_);
lean_del_object(v___x_3004_);
v___x_3038_ = lean_box(0);
v___x_3039_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2973_, v_fst_3002_, v_fst_3006_, v___x_3038_, v_snd_3007_, v___y_2975_);
v___y_2977_ = v___x_3039_;
goto v___jp_2976_;
}
}
v___jp_3011_:
{
lean_object* v___x_3012_; 
lean_inc(v_fst_3002_);
v___x_3012_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_2973_, v_fst_3002_);
switch(lean_obj_tag(v___x_3012_))
{
case 0:
{
lean_object* v___x_3014_; 
if (v_isShared_3010_ == 0)
{
v___x_3014_ = v___x_3009_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v_fst_3006_);
lean_ctor_set(v_reuseFailAlloc_3019_, 1, v_snd_3007_);
v___x_3014_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
lean_object* v___x_3016_; 
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 1, v___x_3014_);
v___x_3016_ = v___x_3004_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_fst_3002_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v___x_3014_);
v___x_3016_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
lean_object* v___x_3017_; 
v___x_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3017_, 0, v___x_3016_);
lean_ctor_set(v___x_3017_, 1, v___y_2975_);
return v___x_3017_;
}
}
}
case 1:
{
lean_object* v_pos_3020_; lean_object* v___x_3022_; uint8_t v_isShared_3023_; uint8_t v_isSharedCheck_3029_; 
lean_del_object(v___x_3009_);
lean_dec(v_snd_3007_);
lean_del_object(v___x_3004_);
v_pos_3020_ = lean_ctor_get(v___x_3012_, 0);
v_isSharedCheck_3029_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3029_ == 0)
{
v___x_3022_ = v___x_3012_;
v_isShared_3023_ = v_isSharedCheck_3029_;
goto v_resetjp_3021_;
}
else
{
lean_inc(v_pos_3020_);
lean_dec(v___x_3012_);
v___x_3022_ = lean_box(0);
v_isShared_3023_ = v_isSharedCheck_3029_;
goto v_resetjp_3021_;
}
v_resetjp_3021_:
{
lean_object* v___x_3025_; 
if (v_isShared_3023_ == 0)
{
v___x_3025_ = v___x_3022_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_pos_3020_);
v___x_3025_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3026_ = lean_box(0);
v___x_3027_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2973_, v_fst_3002_, v_fst_3006_, v___x_3026_, v___x_3025_, v___y_2975_);
v___y_2977_ = v___x_3027_;
goto v___jp_2976_;
}
}
}
default: 
{
lean_object* v___x_3030_; lean_object* v___x_3031_; 
lean_del_object(v___x_3009_);
lean_del_object(v___x_3004_);
v___x_3030_ = lean_box(0);
v___x_3031_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2973_, v_fst_3002_, v_fst_3006_, v___x_3030_, v_snd_3007_, v___y_2975_);
v___y_2977_ = v___x_3031_;
goto v___jp_2976_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___boxed(lean_object* v_s_3042_, lean_object* v_a_3043_, lean_object* v___y_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_3042_, v_a_3043_, v___y_3044_);
lean_dec_ref(v_s_3042_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(lean_object* v_s_3050_, lean_object* v_line_3051_, lean_object* v_a_3052_){
_start:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3053_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___closed__0));
v___x_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3054_, 0, v_line_3051_);
lean_ctor_set(v___x_3054_, 1, v___x_3053_);
v___x_3055_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_3050_, v___x_3054_, v_a_3052_);
if (lean_obj_tag(v___x_3055_) == 0)
{
lean_object* v_a_3056_; lean_object* v_snd_3057_; lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3075_; 
v_a_3056_ = lean_ctor_get(v___x_3055_, 0);
lean_inc(v_a_3056_);
v_snd_3057_ = lean_ctor_get(v_a_3056_, 1);
lean_inc(v_snd_3057_);
v_a_3058_ = lean_ctor_get(v___x_3055_, 1);
v_isSharedCheck_3075_ = !lean_is_exclusive(v___x_3055_);
if (v_isSharedCheck_3075_ == 0)
{
lean_object* v_unused_3076_; 
v_unused_3076_ = lean_ctor_get(v___x_3055_, 0);
lean_dec(v_unused_3076_);
v___x_3060_ = v___x_3055_;
v_isShared_3061_ = v_isSharedCheck_3075_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v___x_3055_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3075_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v_fst_3062_; lean_object* v_fst_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3073_; 
v_fst_3062_ = lean_ctor_get(v_a_3056_, 0);
lean_inc(v_fst_3062_);
lean_dec(v_a_3056_);
v_fst_3063_ = lean_ctor_get(v_snd_3057_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_snd_3057_);
if (v_isSharedCheck_3073_ == 0)
{
lean_object* v_unused_3074_; 
v_unused_3074_ = lean_ctor_get(v_snd_3057_, 1);
lean_dec(v_unused_3074_);
v___x_3065_ = v_snd_3057_;
v_isShared_3066_ = v_isSharedCheck_3073_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_fst_3063_);
lean_dec(v_snd_3057_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3073_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3068_; 
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 1, v_fst_3062_);
v___x_3068_ = v___x_3065_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_fst_3063_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_fst_3062_);
v___x_3068_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
lean_object* v___x_3070_; 
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 0, v___x_3068_);
v___x_3070_ = v___x_3060_;
goto v_reusejp_3069_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v___x_3068_);
lean_ctor_set(v_reuseFailAlloc_3071_, 1, v_a_3058_);
v___x_3070_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3069_;
}
v_reusejp_3069_:
{
return v___x_3070_;
}
}
}
}
}
else
{
lean_object* v_a_3077_; lean_object* v_a_3078_; lean_object* v___x_3080_; uint8_t v_isShared_3081_; uint8_t v_isSharedCheck_3085_; 
v_a_3077_ = lean_ctor_get(v___x_3055_, 0);
v_a_3078_ = lean_ctor_get(v___x_3055_, 1);
v_isSharedCheck_3085_ = !lean_is_exclusive(v___x_3055_);
if (v_isSharedCheck_3085_ == 0)
{
v___x_3080_ = v___x_3055_;
v_isShared_3081_ = v_isSharedCheck_3085_;
goto v_resetjp_3079_;
}
else
{
lean_inc(v_a_3078_);
lean_inc(v_a_3077_);
lean_dec(v___x_3055_);
v___x_3080_ = lean_box(0);
v_isShared_3081_ = v_isSharedCheck_3085_;
goto v_resetjp_3079_;
}
v_resetjp_3079_:
{
lean_object* v___x_3083_; 
if (v_isShared_3081_ == 0)
{
v___x_3083_ = v___x_3080_;
goto v_reusejp_3082_;
}
else
{
lean_object* v_reuseFailAlloc_3084_; 
v_reuseFailAlloc_3084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3084_, 0, v_a_3077_);
lean_ctor_set(v_reuseFailAlloc_3084_, 1, v_a_3078_);
v___x_3083_ = v_reuseFailAlloc_3084_;
goto v_reusejp_3082_;
}
v_reusejp_3082_:
{
return v___x_3083_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___boxed(lean_object* v_s_3086_, lean_object* v_line_3087_, lean_object* v_a_3088_){
_start:
{
lean_object* v_res_3089_; 
v_res_3089_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(v_s_3086_, v_line_3087_, v_a_3088_);
lean_dec_ref(v_s_3086_);
return v_res_3089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0(lean_object* v_s_3090_, lean_object* v_inst_3091_, lean_object* v_a_3092_, lean_object* v___y_3093_){
_start:
{
lean_object* v___x_3094_; 
v___x_3094_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_3090_, v_a_3092_, v___y_3093_);
return v___x_3094_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___boxed(lean_object* v_s_3095_, lean_object* v_inst_3096_, lean_object* v_a_3097_, lean_object* v___y_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0(v_s_3095_, v_inst_3096_, v_a_3097_, v___y_3098_);
lean_dec_ref(v_s_3095_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak(lean_object* v_s_3100_, lean_object* v_a_3101_){
_start:
{
lean_object* v_zipper_3102_; lean_object* v_cursor_3103_; lean_object* v___x_3105_; uint8_t v_isShared_3106_; uint8_t v_isSharedCheck_3127_; 
v_zipper_3102_ = lean_ctor_get(v_a_3101_, 0);
v_cursor_3103_ = lean_ctor_get(v_a_3101_, 1);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_a_3101_);
if (v_isSharedCheck_3127_ == 0)
{
v___x_3105_ = v_a_3101_;
v_isShared_3106_ = v_isSharedCheck_3127_;
goto v_resetjp_3104_;
}
else
{
lean_inc(v_cursor_3103_);
lean_inc(v_zipper_3102_);
lean_dec(v_a_3101_);
v___x_3105_ = lean_box(0);
v_isShared_3106_ = v_isSharedCheck_3127_;
goto v_resetjp_3104_;
}
v_resetjp_3104_:
{
lean_object* v___x_3107_; lean_object* v_after_3108_; lean_object* v___x_3110_; uint8_t v_isShared_3111_; uint8_t v_isSharedCheck_3125_; 
lean_inc_ref(v_cursor_3103_);
v___x_3107_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3100_, v_cursor_3103_);
v_after_3108_ = lean_ctor_get(v___x_3107_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v___x_3107_);
if (v_isSharedCheck_3125_ == 0)
{
lean_object* v_unused_3126_; 
v_unused_3126_ = lean_ctor_get(v___x_3107_, 1);
lean_dec(v_unused_3126_);
v___x_3110_ = v___x_3107_;
v_isShared_3111_ = v_isSharedCheck_3125_;
goto v_resetjp_3109_;
}
else
{
lean_inc(v_after_3108_);
lean_dec(v___x_3107_);
v___x_3110_ = lean_box(0);
v_isShared_3111_ = v_isSharedCheck_3125_;
goto v_resetjp_3109_;
}
v_resetjp_3109_:
{
lean_object* v_pos_3112_; lean_object* v_stop_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3118_; 
v_pos_3112_ = lean_ctor_get(v_after_3108_, 0);
lean_inc(v_pos_3112_);
v_stop_3113_ = lean_ctor_get(v_after_3108_, 1);
lean_inc(v_stop_3113_);
lean_dec_ref(v_after_3108_);
v___x_3114_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3112_, v_stop_3113_);
v___x_3115_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3100_, v___x_3114_);
v___x_3116_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3106_ == 0)
{
lean_ctor_set(v___x_3105_, 0, v___x_3116_);
v___x_3118_ = v___x_3105_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3116_);
lean_ctor_set(v_reuseFailAlloc_3124_, 1, v_cursor_3103_);
v___x_3118_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3122_; 
v___x_3119_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3119_, 0, v___x_3115_);
v___x_3120_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3100_, v_zipper_3102_, v___x_3119_);
if (v_isShared_3111_ == 0)
{
lean_ctor_set_tag(v___x_3110_, 1);
lean_ctor_set(v___x_3110_, 1, v___x_3118_);
lean_ctor_set(v___x_3110_, 0, v___x_3120_);
v___x_3122_ = v___x_3110_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3120_);
lean_ctor_set(v_reuseFailAlloc_3123_, 1, v___x_3118_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
return v___x_3122_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak___boxed(lean_object* v_s_3128_, lean_object* v_a_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak(v_s_3128_, v_a_3129_);
lean_dec_ref(v_s_3128_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(uint8_t v_openedListItemThisLine_3131_, lean_object* v_s_3132_, lean_object* v_____r_3133_, lean_object* v_z_3134_){
_start:
{
if (v_openedListItemThisLine_3131_ == 0)
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3132_, v_z_3134_);
return v___x_3135_;
}
else
{
lean_object* v___x_3136_; 
v___x_3136_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v_z_3134_);
return v___x_3136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0___boxed(lean_object* v_openedListItemThisLine_3137_, lean_object* v_s_3138_, lean_object* v_____r_3139_, lean_object* v_z_3140_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3141_; lean_object* v_res_3142_; 
v_openedListItemThisLine_boxed_3141_ = lean_unbox(v_openedListItemThisLine_3137_);
v_res_3142_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_boxed_3141_, v_s_3138_, v_____r_3139_, v_z_3140_);
lean_dec_ref(v_s_3138_);
return v_res_3142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine(lean_object* v_s_3143_, uint8_t v_openedListItemThisLine_3144_, lean_object* v_a_3145_){
_start:
{
lean_object* v_zipper_3146_; lean_object* v_cursor_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3183_; 
v_zipper_3146_ = lean_ctor_get(v_a_3145_, 0);
v_cursor_3147_ = lean_ctor_get(v_a_3145_, 1);
v_isSharedCheck_3183_ = !lean_is_exclusive(v_a_3145_);
if (v_isSharedCheck_3183_ == 0)
{
v___x_3149_ = v_a_3145_;
v_isShared_3150_ = v_isSharedCheck_3183_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_cursor_3147_);
lean_inc(v_zipper_3146_);
lean_dec(v_a_3145_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3183_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3151_; lean_object* v___x_3153_; 
v___x_3151_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 0, v___x_3151_);
v___x_3153_ = v___x_3149_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3182_; 
v_reuseFailAlloc_3182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3182_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3182_, 1, v_cursor_3147_);
v___x_3153_ = v_reuseFailAlloc_3182_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v_z_3154_; 
v_z_3154_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3143_, v_zipper_3146_);
if (v_openedListItemThisLine_3144_ == 0)
{
lean_object* v_spine_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; uint8_t v___x_3163_; 
v_spine_3159_ = lean_ctor_get(v_z_3154_, 1);
v___x_3160_ = lean_array_get_size(v_spine_3159_);
v___x_3161_ = lean_unsigned_to_nat(1u);
v___x_3162_ = lean_nat_sub(v___x_3160_, v___x_3161_);
v___x_3163_ = lean_nat_dec_lt(v___x_3162_, v___x_3160_);
if (v___x_3163_ == 0)
{
lean_dec(v___x_3162_);
goto v___jp_3155_;
}
else
{
lean_object* v___x_3164_; lean_object* v_container_3165_; 
v___x_3164_ = lean_array_fget(v_spine_3159_, v___x_3162_);
lean_dec(v___x_3162_);
v_container_3165_ = lean_ctor_get(v___x_3164_, 0);
if (lean_obj_tag(v_container_3165_) == 1)
{
lean_object* v_children_3166_; lean_object* v___x_3168_; uint8_t v_isShared_3169_; uint8_t v_isSharedCheck_3177_; 
v_children_3166_ = lean_ctor_get(v___x_3164_, 1);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3164_);
if (v_isSharedCheck_3177_ == 0)
{
lean_object* v_unused_3178_; 
v_unused_3178_ = lean_ctor_get(v___x_3164_, 0);
lean_dec(v_unused_3178_);
v___x_3168_ = v___x_3164_;
v_isShared_3169_ = v_isSharedCheck_3177_;
goto v_resetjp_3167_;
}
else
{
lean_inc(v_children_3166_);
lean_dec(v___x_3164_);
v___x_3168_ = lean_box(0);
v_isShared_3169_ = v_isSharedCheck_3177_;
goto v_resetjp_3167_;
}
v_resetjp_3167_:
{
uint8_t v___x_3170_; 
v___x_3170_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3166_);
lean_dec_ref(v_children_3166_);
if (v___x_3170_ == 0)
{
lean_del_object(v___x_3168_);
goto v___jp_3155_;
}
else
{
lean_object* v_z_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3175_; 
v_z_3171_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3143_, v_z_3154_);
v___x_3172_ = lean_box(0);
v___x_3173_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3144_, v_s_3143_, v___x_3172_, v_z_3171_);
if (v_isShared_3169_ == 0)
{
lean_ctor_set_tag(v___x_3168_, 1);
lean_ctor_set(v___x_3168_, 1, v___x_3153_);
lean_ctor_set(v___x_3168_, 0, v___x_3173_);
v___x_3175_ = v___x_3168_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v___x_3173_);
lean_ctor_set(v_reuseFailAlloc_3176_, 1, v___x_3153_);
v___x_3175_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
return v___x_3175_;
}
}
}
}
else
{
lean_dec(v___x_3164_);
goto v___jp_3155_;
}
}
}
else
{
lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3179_ = lean_box(0);
v___x_3180_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3144_, v_s_3143_, v___x_3179_, v_z_3154_);
v___x_3181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
lean_ctor_set(v___x_3181_, 1, v___x_3153_);
return v___x_3181_;
}
v___jp_3155_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
v___x_3156_ = lean_box(0);
v___x_3157_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3144_, v_s_3143_, v___x_3156_, v_z_3154_);
v___x_3158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3157_);
lean_ctor_set(v___x_3158_, 1, v___x_3153_);
return v___x_3158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___boxed(lean_object* v_s_3184_, lean_object* v_openedListItemThisLine_3185_, lean_object* v_a_3186_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3187_; lean_object* v_res_3188_; 
v_openedListItemThisLine_boxed_3187_ = lean_unbox(v_openedListItemThisLine_3185_);
v_res_3188_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine(v_s_3184_, v_openedListItemThisLine_boxed_3187_, v_a_3186_);
lean_dec_ref(v_s_3184_);
return v_res_3188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading(lean_object* v_s_3189_, lean_object* v_line_3190_, lean_object* v_a_3191_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3189_, v_line_3190_);
if (lean_obj_tag(v___x_3192_) == 1)
{
lean_object* v_val_3193_; lean_object* v_level_3194_; lean_object* v_hashes_3195_; lean_object* v_content_3196_; lean_object* v_closeHashes_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3218_; 
v_val_3193_ = lean_ctor_get(v___x_3192_, 0);
lean_inc(v_val_3193_);
lean_dec_ref_known(v___x_3192_, 1);
v_level_3194_ = lean_ctor_get(v_val_3193_, 0);
v_hashes_3195_ = lean_ctor_get(v_val_3193_, 1);
v_content_3196_ = lean_ctor_get(v_val_3193_, 2);
v_closeHashes_3197_ = lean_ctor_get(v_val_3193_, 3);
v_isSharedCheck_3218_ = !lean_is_exclusive(v_val_3193_);
if (v_isSharedCheck_3218_ == 0)
{
v___x_3199_ = v_val_3193_;
v_isShared_3200_ = v_isSharedCheck_3218_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_closeHashes_3197_);
lean_inc(v_content_3196_);
lean_inc(v_hashes_3195_);
lean_inc(v_level_3194_);
lean_dec(v_val_3193_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3218_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v_zipper_3201_; lean_object* v_cursor_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3217_; 
v_zipper_3201_ = lean_ctor_get(v_a_3191_, 0);
v_cursor_3202_ = lean_ctor_get(v_a_3191_, 1);
v_isSharedCheck_3217_ = !lean_is_exclusive(v_a_3191_);
if (v_isSharedCheck_3217_ == 0)
{
v___x_3204_ = v_a_3191_;
v_isShared_3205_ = v_isSharedCheck_3217_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_cursor_3202_);
lean_inc(v_zipper_3201_);
lean_dec(v_a_3191_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3217_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v___x_3206_; lean_object* v_content_3207_; lean_object* v___x_3208_; lean_object* v___x_3210_; 
v___x_3206_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3196_);
v_content_3207_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3189_, v___x_3206_);
v___x_3208_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3205_ == 0)
{
lean_ctor_set(v___x_3204_, 0, v___x_3208_);
v___x_3210_ = v___x_3204_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v___x_3208_);
lean_ctor_set(v_reuseFailAlloc_3216_, 1, v_cursor_3202_);
v___x_3210_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
lean_object* v___x_3212_; 
if (v_isShared_3200_ == 0)
{
lean_ctor_set_tag(v___x_3199_, 1);
lean_ctor_set(v___x_3199_, 2, v_content_3207_);
v___x_3212_ = v___x_3199_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v_level_3194_);
lean_ctor_set(v_reuseFailAlloc_3215_, 1, v_hashes_3195_);
lean_ctor_set(v_reuseFailAlloc_3215_, 2, v_content_3207_);
lean_ctor_set(v_reuseFailAlloc_3215_, 3, v_closeHashes_3197_);
v___x_3212_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
lean_object* v___x_3213_; lean_object* v___x_3214_; 
v___x_3213_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3189_, v_zipper_3201_, v___x_3212_);
v___x_3214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
lean_ctor_set(v___x_3214_, 1, v___x_3210_);
return v___x_3214_;
}
}
}
}
}
else
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
lean_dec(v___x_3192_);
v___x_3219_ = lean_box(0);
v___x_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
lean_ctor_set(v___x_3220_, 1, v_a_3191_);
return v___x_3220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading___boxed(lean_object* v_s_3221_, lean_object* v_line_3222_, lean_object* v_a_3223_){
_start:
{
lean_object* v_res_3224_; 
v_res_3224_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading(v_s_3221_, v_line_3222_, v_a_3223_);
lean_dec_ref(v_s_3221_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener(lean_object* v_s_3227_, lean_object* v_line_3228_, lean_object* v_a_3229_){
_start:
{
lean_object* v___x_3230_; 
v___x_3230_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3227_, v_line_3228_);
if (lean_obj_tag(v___x_3230_) == 1)
{
lean_object* v_val_3231_; lean_object* v_fst_3232_; lean_object* v_snd_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3253_; 
v_val_3231_ = lean_ctor_get(v___x_3230_, 0);
lean_inc(v_val_3231_);
lean_dec_ref_known(v___x_3230_, 1);
v_fst_3232_ = lean_ctor_get(v_val_3231_, 0);
v_snd_3233_ = lean_ctor_get(v_val_3231_, 1);
v_isSharedCheck_3253_ = !lean_is_exclusive(v_val_3231_);
if (v_isSharedCheck_3253_ == 0)
{
v___x_3235_ = v_val_3231_;
v_isShared_3236_ = v_isSharedCheck_3253_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_snd_3233_);
lean_inc(v_fst_3232_);
lean_dec(v_val_3231_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3253_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v_zipper_3237_; lean_object* v_cursor_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3252_; 
v_zipper_3237_ = lean_ctor_get(v_a_3229_, 0);
v_cursor_3238_ = lean_ctor_get(v_a_3229_, 1);
v_isSharedCheck_3252_ = !lean_is_exclusive(v_a_3229_);
if (v_isSharedCheck_3252_ == 0)
{
v___x_3240_ = v_a_3229_;
v_isShared_3241_ = v_isSharedCheck_3252_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_cursor_3238_);
lean_inc(v_zipper_3237_);
lean_dec(v_a_3229_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3252_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3242_; lean_object* v___x_3244_; 
v___x_3242_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 0, v___x_3242_);
v___x_3244_ = v___x_3240_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v___x_3242_);
lean_ctor_set(v_reuseFailAlloc_3251_, 1, v_cursor_3238_);
v___x_3244_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3249_; 
v___x_3245_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3246_, 0, v_fst_3232_);
lean_ctor_set(v___x_3246_, 1, v_snd_3233_);
lean_ctor_set(v___x_3246_, 2, v___x_3245_);
v___x_3247_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3227_, v_zipper_3237_, v___x_3246_);
if (v_isShared_3236_ == 0)
{
lean_ctor_set_tag(v___x_3235_, 1);
lean_ctor_set(v___x_3235_, 1, v___x_3244_);
lean_ctor_set(v___x_3235_, 0, v___x_3247_);
v___x_3249_ = v___x_3235_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v___x_3247_);
lean_ctor_set(v_reuseFailAlloc_3250_, 1, v___x_3244_);
v___x_3249_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
return v___x_3249_;
}
}
}
}
}
else
{
lean_object* v___x_3254_; lean_object* v___x_3255_; 
lean_dec(v___x_3230_);
v___x_3254_ = lean_box(0);
v___x_3255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3255_, 0, v___x_3254_);
lean_ctor_set(v___x_3255_, 1, v_a_3229_);
return v___x_3255_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___boxed(lean_object* v_s_3256_, lean_object* v_line_3257_, lean_object* v_a_3258_){
_start:
{
lean_object* v_res_3259_; 
v_res_3259_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener(v_s_3256_, v_line_3257_, v_a_3258_);
lean_dec_ref(v_s_3256_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener(lean_object* v_s_3260_, lean_object* v_line_3261_, lean_object* v_a_3262_){
_start:
{
lean_object* v___x_3263_; 
v___x_3263_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3260_, v_line_3261_);
if (lean_obj_tag(v___x_3263_) == 1)
{
lean_object* v_val_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3317_; 
v_val_3264_ = lean_ctor_get(v___x_3263_, 0);
v_isSharedCheck_3317_ = !lean_is_exclusive(v___x_3263_);
if (v_isSharedCheck_3317_ == 0)
{
v___x_3266_ = v___x_3263_;
v_isShared_3267_ = v_isSharedCheck_3317_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_val_3264_);
lean_dec(v___x_3263_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3317_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v_zipper_3268_; lean_object* v_cursor_3269_; lean_object* v___y_3271_; lean_object* v_openLeaf_x3f_3311_; 
v_zipper_3268_ = lean_ctor_get(v_a_3262_, 0);
v_cursor_3269_ = lean_ctor_get(v_a_3262_, 1);
v_openLeaf_x3f_3311_ = lean_ctor_get(v_zipper_3268_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3311_) == 1)
{
lean_object* v_val_3312_; 
v_val_3312_ = lean_ctor_get(v_openLeaf_x3f_3311_, 0);
if (lean_obj_tag(v_val_3312_) == 0)
{
uint8_t v___x_3313_; uint8_t v___x_3314_; 
v___x_3313_ = lean_unbox(v_val_3264_);
v___x_3314_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3313_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; lean_object* v___x_3316_; 
lean_del_object(v___x_3266_);
lean_dec(v_val_3264_);
v___x_3315_ = lean_box(0);
v___x_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3316_, 0, v___x_3315_);
lean_ctor_set(v___x_3316_, 1, v_a_3262_);
return v___x_3316_;
}
else
{
lean_inc_ref(v_cursor_3269_);
v___y_3271_ = v_a_3262_;
goto v___jp_3270_;
}
}
else
{
lean_inc_ref(v_cursor_3269_);
v___y_3271_ = v_a_3262_;
goto v___jp_3270_;
}
}
else
{
lean_inc_ref(v_cursor_3269_);
v___y_3271_ = v_a_3262_;
goto v___jp_3270_;
}
v___jp_3270_:
{
lean_object* v___x_3272_; lean_object* v_source_3273_; uint8_t v___x_3274_; uint8_t v___x_3275_; 
v___x_3272_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3260_, v_cursor_3269_);
v_source_3273_ = lean_ctor_get(v___x_3272_, 0);
v___x_3274_ = lean_unbox(v_val_3264_);
v___x_3275_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3260_, v___x_3274_, v_source_3273_);
if (v___x_3275_ == 0)
{
lean_object* v_zipper_3276_; lean_object* v_cursor_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3292_; 
lean_del_object(v___x_3266_);
v_zipper_3276_ = lean_ctor_get(v___y_3271_, 0);
v_cursor_3277_ = lean_ctor_get(v___y_3271_, 1);
v_isSharedCheck_3292_ = !lean_is_exclusive(v___y_3271_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3279_ = v___y_3271_;
v_isShared_3280_ = v_isSharedCheck_3292_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_cursor_3277_);
lean_inc(v_zipper_3276_);
lean_dec(v___y_3271_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3292_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3281_; lean_object* v___x_3283_; 
v___x_3281_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3280_ == 0)
{
lean_ctor_set(v___x_3279_, 0, v___x_3281_);
v___x_3283_ = v___x_3279_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v___x_3281_);
lean_ctor_set(v_reuseFailAlloc_3291_, 1, v_cursor_3277_);
v___x_3283_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; uint8_t v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; 
v___x_3284_ = lean_unsigned_to_nat(1u);
v___x_3285_ = lean_mk_empty_array_with_capacity(v___x_3284_);
v___x_3286_ = lean_array_push(v___x_3285_, v___x_3272_);
v___x_3287_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3287_, 0, v___x_3286_);
v___x_3288_ = lean_unbox(v_val_3264_);
lean_dec(v_val_3264_);
lean_ctor_set_uint8(v___x_3287_, sizeof(void*)*1, v___x_3288_);
v___x_3289_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3260_, v_zipper_3276_, v___x_3287_);
v___x_3290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3290_, 0, v___x_3289_);
lean_ctor_set(v___x_3290_, 1, v___x_3283_);
return v___x_3290_;
}
}
}
else
{
lean_object* v_zipper_3293_; lean_object* v_cursor_3294_; lean_object* v___x_3296_; uint8_t v_isShared_3297_; uint8_t v_isSharedCheck_3310_; 
lean_dec(v_val_3264_);
v_zipper_3293_ = lean_ctor_get(v___y_3271_, 0);
v_cursor_3294_ = lean_ctor_get(v___y_3271_, 1);
v_isSharedCheck_3310_ = !lean_is_exclusive(v___y_3271_);
if (v_isSharedCheck_3310_ == 0)
{
v___x_3296_ = v___y_3271_;
v_isShared_3297_ = v_isSharedCheck_3310_;
goto v_resetjp_3295_;
}
else
{
lean_inc(v_cursor_3294_);
lean_inc(v_zipper_3293_);
lean_dec(v___y_3271_);
v___x_3296_ = lean_box(0);
v_isShared_3297_ = v_isSharedCheck_3310_;
goto v_resetjp_3295_;
}
v_resetjp_3295_:
{
lean_object* v___x_3298_; lean_object* v___x_3300_; 
v___x_3298_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3297_ == 0)
{
lean_ctor_set(v___x_3296_, 0, v___x_3298_);
v___x_3300_ = v___x_3296_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v___x_3298_);
lean_ctor_set(v_reuseFailAlloc_3309_, 1, v_cursor_3294_);
v___x_3300_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3305_; 
v___x_3301_ = lean_unsigned_to_nat(1u);
v___x_3302_ = lean_mk_empty_array_with_capacity(v___x_3301_);
v___x_3303_ = lean_array_push(v___x_3302_, v___x_3272_);
if (v_isShared_3267_ == 0)
{
lean_ctor_set_tag(v___x_3266_, 5);
lean_ctor_set(v___x_3266_, 0, v___x_3303_);
v___x_3305_ = v___x_3266_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3303_);
v___x_3305_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
lean_object* v___x_3306_; lean_object* v___x_3307_; 
v___x_3306_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3260_, v_zipper_3293_, v___x_3305_);
v___x_3307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3307_, 0, v___x_3306_);
lean_ctor_set(v___x_3307_, 1, v___x_3300_);
return v___x_3307_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec(v___x_3263_);
v___x_3318_ = lean_box(0);
v___x_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
lean_ctor_set(v___x_3319_, 1, v_a_3262_);
return v___x_3319_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener___boxed(lean_object* v_s_3320_, lean_object* v_line_3321_, lean_object* v_a_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener(v_s_3320_, v_line_3321_, v_a_3322_);
lean_dec_ref(v_s_3320_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener(lean_object* v_s_3324_, lean_object* v_line_3325_, lean_object* v_a_3326_){
_start:
{
lean_object* v_indent_3330_; lean_object* v___x_3332_; uint8_t v_isShared_3333_; uint8_t v_isSharedCheck_3358_; 
v_indent_3330_ = lean_ctor_get(v_line_3325_, 1);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_line_3325_);
if (v_isSharedCheck_3358_ == 0)
{
lean_object* v_unused_3359_; 
v_unused_3359_ = lean_ctor_get(v_line_3325_, 0);
lean_dec(v_unused_3359_);
v___x_3332_ = v_line_3325_;
v_isShared_3333_ = v_isSharedCheck_3358_;
goto v_resetjp_3331_;
}
else
{
lean_inc(v_indent_3330_);
lean_dec(v_line_3325_);
v___x_3332_ = lean_box(0);
v_isShared_3333_ = v_isSharedCheck_3358_;
goto v_resetjp_3331_;
}
v___jp_3327_:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3328_ = lean_box(0);
v___x_3329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3328_);
lean_ctor_set(v___x_3329_, 1, v_a_3326_);
return v___x_3329_;
}
v_resetjp_3331_:
{
lean_object* v___x_3334_; uint8_t v___x_3335_; 
v___x_3334_ = lean_unsigned_to_nat(4u);
v___x_3335_ = lean_nat_dec_le(v___x_3334_, v_indent_3330_);
lean_dec(v_indent_3330_);
if (v___x_3335_ == 0)
{
lean_del_object(v___x_3332_);
goto v___jp_3327_;
}
else
{
lean_object* v_zipper_3336_; lean_object* v_openLeaf_x3f_3337_; 
v_zipper_3336_ = lean_ctor_get(v_a_3326_, 0);
v_openLeaf_x3f_3337_ = lean_ctor_get(v_zipper_3336_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3337_) == 0)
{
lean_object* v_cursor_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3356_; 
lean_inc_ref(v_zipper_3336_);
v_cursor_3338_ = lean_ctor_get(v_a_3326_, 1);
v_isSharedCheck_3356_ = !lean_is_exclusive(v_a_3326_);
if (v_isSharedCheck_3356_ == 0)
{
lean_object* v_unused_3357_; 
v_unused_3357_ = lean_ctor_get(v_a_3326_, 0);
lean_dec(v_unused_3357_);
v___x_3340_ = v_a_3326_;
v_isShared_3341_ = v_isSharedCheck_3356_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_cursor_3338_);
lean_dec(v_a_3326_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3356_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3342_; lean_object* v___x_3344_; 
v___x_3342_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_3338_);
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 0, v___x_3342_);
v___x_3344_ = v___x_3340_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3355_, 1, v_cursor_3338_);
v___x_3344_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3351_; 
v___x_3345_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3324_, v_cursor_3338_);
v___x_3346_ = lean_unsigned_to_nat(1u);
v___x_3347_ = lean_mk_empty_array_with_capacity(v___x_3346_);
v___x_3348_ = lean_array_push(v___x_3347_, v___x_3345_);
v___x_3349_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3333_ == 0)
{
lean_ctor_set_tag(v___x_3332_, 2);
lean_ctor_set(v___x_3332_, 1, v___x_3349_);
lean_ctor_set(v___x_3332_, 0, v___x_3348_);
v___x_3351_ = v___x_3332_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v___x_3348_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v___x_3349_);
v___x_3351_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3352_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3324_, v_zipper_3336_, v___x_3351_);
v___x_3353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3353_, 0, v___x_3352_);
lean_ctor_set(v___x_3353_, 1, v___x_3344_);
return v___x_3353_;
}
}
}
}
else
{
lean_del_object(v___x_3332_);
goto v___jp_3327_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener___boxed(lean_object* v_s_3360_, lean_object* v_line_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener(v_s_3360_, v_line_3361_, v_a_3362_);
lean_dec_ref(v_s_3360_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph(lean_object* v_s_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v_cursor_3366_; lean_object* v_zipper_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3391_; 
v_cursor_3366_ = lean_ctor_get(v_a_3365_, 1);
v_zipper_3367_ = lean_ctor_get(v_a_3365_, 0);
v_isSharedCheck_3391_ = !lean_is_exclusive(v_a_3365_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3369_ = v_a_3365_;
v_isShared_3370_ = v_isSharedCheck_3391_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_cursor_3366_);
lean_inc(v_zipper_3367_);
lean_dec(v_a_3365_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3391_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v_pos_3371_; lean_object* v_stop_3372_; lean_object* v_openLeaf_x3f_3373_; lean_object* v___x_3374_; lean_object* v_zipper_3376_; lean_object* v_cursor_3377_; 
v_pos_3371_ = lean_ctor_get(v_cursor_3366_, 0);
v_stop_3372_ = lean_ctor_get(v_cursor_3366_, 1);
v_openLeaf_x3f_3373_ = lean_ctor_get(v_zipper_3367_, 2);
lean_inc(v_stop_3372_);
lean_inc(v_pos_3371_);
v___x_3374_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3371_, v_stop_3372_);
if (lean_obj_tag(v_openLeaf_x3f_3373_) == 1)
{
lean_object* v_val_3386_; 
v_val_3386_ = lean_ctor_get(v_openLeaf_x3f_3373_, 0);
if (lean_obj_tag(v_val_3386_) == 0)
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; 
lean_del_object(v___x_3369_);
v___x_3387_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3388_, 0, v___x_3387_);
lean_ctor_set(v___x_3388_, 1, v_cursor_3366_);
v___x_3389_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3367_, v___x_3374_);
v___x_3390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3389_);
lean_ctor_set(v___x_3390_, 1, v___x_3388_);
return v___x_3390_;
}
else
{
v_zipper_3376_ = v_zipper_3367_;
v_cursor_3377_ = v_cursor_3366_;
goto v___jp_3375_;
}
}
else
{
v_zipper_3376_ = v_zipper_3367_;
v_cursor_3377_ = v_cursor_3366_;
goto v___jp_3375_;
}
v___jp_3375_:
{
lean_object* v___x_3378_; lean_object* v___x_3380_; 
v___x_3378_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 1, v_cursor_3377_);
lean_ctor_set(v___x_3369_, 0, v___x_3378_);
v___x_3380_ = v___x_3369_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v___x_3378_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v_cursor_3377_);
v___x_3380_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3381_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_3374_);
v___x_3382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
v___x_3383_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3364_, v_zipper_3376_, v___x_3382_);
v___x_3384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3383_);
lean_ctor_set(v___x_3384_, 1, v___x_3380_);
return v___x_3384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph___boxed(lean_object* v_s_3392_, lean_object* v_a_3393_){
_start:
{
lean_object* v_res_3394_; 
v_res_3394_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph(v_s_3392_, v_a_3393_);
lean_dec_ref(v_s_3392_);
return v_res_3394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock(lean_object* v_s_3395_, uint8_t v_openedListItemThisLine_3396_, lean_object* v_line_3397_, lean_object* v_a_3398_){
_start:
{
lean_object* v___y_3400_; lean_object* v_zipper_3401_; lean_object* v_cursor_3402_; lean_object* v_zipper_3410_; lean_object* v_cursor_3411_; lean_object* v___y_3422_; lean_object* v_after_3478_; lean_object* v_indent_3479_; lean_object* v_pos_3480_; lean_object* v_stop_3481_; lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v___x_3523_; lean_object* v___x_3524_; uint8_t v___x_3525_; 
v_after_3478_ = lean_ctor_get(v_line_3397_, 0);
v_indent_3479_ = lean_ctor_get(v_line_3397_, 1);
v_pos_3480_ = lean_ctor_get(v_after_3478_, 0);
v_stop_3481_ = lean_ctor_get(v_after_3478_, 1);
v___x_3523_ = lean_unsigned_to_nat(1u);
v___x_3524_ = lean_nat_add(v_pos_3480_, v___x_3523_);
v___x_3525_ = lean_nat_dec_le(v___x_3524_, v_stop_3481_);
lean_dec(v___x_3524_);
if (v___x_3525_ == 0)
{
lean_dec_ref(v_line_3397_);
goto v___jp_3488_;
}
else
{
lean_object* v_str_3526_; lean_object* v_startInclusive_3527_; lean_object* v_endExclusive_3528_; lean_object* v___x_3529_; uint8_t v_decide_3530_; 
v_str_3526_ = lean_ctor_get(v_s_3395_, 0);
v_startInclusive_3527_ = lean_ctor_get(v_s_3395_, 1);
v_endExclusive_3528_ = lean_ctor_get(v_s_3395_, 2);
v___x_3529_ = lean_nat_sub(v_endExclusive_3528_, v_startInclusive_3527_);
v_decide_3530_ = lean_nat_dec_eq(v_pos_3480_, v___x_3529_);
lean_dec(v___x_3529_);
if (v_decide_3530_ == 0)
{
lean_object* v___x_3531_; uint8_t v___x_3532_; 
v___x_3531_ = lean_unsigned_to_nat(4u);
v___x_3532_ = lean_nat_dec_le(v___x_3531_, v_indent_3479_);
if (v___x_3532_ == 0)
{
lean_object* v___x_3533_; uint32_t v___x_3534_; uint32_t v___x_3535_; uint8_t v___x_3536_; 
v___x_3533_ = lean_nat_add(v_startInclusive_3527_, v_pos_3480_);
v___x_3534_ = lean_string_utf8_get_fast(v_str_3526_, v___x_3533_);
lean_dec(v___x_3533_);
v___x_3535_ = 35;
v___x_3536_ = lean_uint32_dec_eq(v___x_3534_, v___x_3535_);
if (v___x_3536_ == 0)
{
uint32_t v___x_3537_; uint8_t v___x_3538_; 
v___x_3537_ = 96;
v___x_3538_ = lean_uint32_dec_eq(v___x_3534_, v___x_3537_);
if (v___x_3538_ == 0)
{
uint32_t v___x_3539_; uint8_t v___x_3540_; 
v___x_3539_ = 126;
v___x_3540_ = lean_uint32_dec_eq(v___x_3534_, v___x_3539_);
if (v___x_3540_ == 0)
{
uint32_t v___x_3541_; uint8_t v___x_3542_; 
v___x_3541_ = 60;
v___x_3542_ = lean_uint32_dec_eq(v___x_3534_, v___x_3541_);
if (v___x_3542_ == 0)
{
uint32_t v___x_3543_; uint8_t v___x_3544_; 
v___x_3543_ = 42;
v___x_3544_ = lean_uint32_dec_eq(v___x_3534_, v___x_3543_);
if (v___x_3544_ == 0)
{
uint32_t v___x_3545_; uint8_t v___x_3546_; 
v___x_3545_ = 45;
v___x_3546_ = lean_uint32_dec_eq(v___x_3534_, v___x_3545_);
if (v___x_3546_ == 0)
{
uint32_t v___x_3547_; uint8_t v___x_3548_; 
v___x_3547_ = 95;
v___x_3548_ = lean_uint32_dec_eq(v___x_3534_, v___x_3547_);
if (v___x_3548_ == 0)
{
lean_dec_ref(v_line_3397_);
v___y_3422_ = v_a_3398_;
goto v___jp_3421_;
}
else
{
goto v___jp_3450_;
}
}
else
{
goto v___jp_3450_;
}
}
else
{
goto v___jp_3450_;
}
}
else
{
lean_object* v___x_3549_; 
v___x_3549_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3395_, v_line_3397_);
if (lean_obj_tag(v___x_3549_) == 1)
{
lean_object* v_val_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3599_; 
v_val_3550_ = lean_ctor_get(v___x_3549_, 0);
v_isSharedCheck_3599_ = !lean_is_exclusive(v___x_3549_);
if (v_isSharedCheck_3599_ == 0)
{
v___x_3552_ = v___x_3549_;
v_isShared_3553_ = v_isSharedCheck_3599_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_val_3550_);
lean_dec(v___x_3549_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3599_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v_zipper_3554_; lean_object* v_cursor_3555_; lean_object* v___y_3557_; lean_object* v_openLeaf_x3f_3595_; 
v_zipper_3554_ = lean_ctor_get(v_a_3398_, 0);
v_cursor_3555_ = lean_ctor_get(v_a_3398_, 1);
lean_inc_ref(v_cursor_3555_);
v_openLeaf_x3f_3595_ = lean_ctor_get(v_zipper_3554_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3595_) == 1)
{
lean_object* v_val_3596_; 
v_val_3596_ = lean_ctor_get(v_openLeaf_x3f_3595_, 0);
if (lean_obj_tag(v_val_3596_) == 0)
{
uint8_t v___x_3597_; uint8_t v___x_3598_; 
v___x_3597_ = lean_unbox(v_val_3550_);
v___x_3598_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3597_);
if (v___x_3598_ == 0)
{
lean_inc_ref(v_zipper_3554_);
lean_del_object(v___x_3552_);
lean_dec(v_val_3550_);
lean_dec_ref(v_a_3398_);
v_zipper_3410_ = v_zipper_3554_;
v_cursor_3411_ = v_cursor_3555_;
goto v___jp_3409_;
}
else
{
v___y_3557_ = v_a_3398_;
goto v___jp_3556_;
}
}
else
{
v___y_3557_ = v_a_3398_;
goto v___jp_3556_;
}
}
else
{
v___y_3557_ = v_a_3398_;
goto v___jp_3556_;
}
v___jp_3556_:
{
lean_object* v___x_3558_; lean_object* v_source_3559_; uint8_t v___x_3560_; uint8_t v___x_3561_; 
v___x_3558_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3395_, v_cursor_3555_);
v_source_3559_ = lean_ctor_get(v___x_3558_, 0);
v___x_3560_ = lean_unbox(v_val_3550_);
v___x_3561_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3395_, v___x_3560_, v_source_3559_);
if (v___x_3561_ == 0)
{
lean_object* v_zipper_3562_; lean_object* v_cursor_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3577_; 
lean_del_object(v___x_3552_);
v_zipper_3562_ = lean_ctor_get(v___y_3557_, 0);
v_cursor_3563_ = lean_ctor_get(v___y_3557_, 1);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___y_3557_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3565_ = v___y_3557_;
v_isShared_3566_ = v_isSharedCheck_3577_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_cursor_3563_);
lean_inc(v_zipper_3562_);
lean_dec(v___y_3557_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3577_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v___x_3567_; lean_object* v___x_3569_; 
v___x_3567_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3566_ == 0)
{
lean_ctor_set(v___x_3565_, 0, v___x_3567_);
v___x_3569_ = v___x_3565_;
goto v_reusejp_3568_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v___x_3567_);
lean_ctor_set(v_reuseFailAlloc_3576_, 1, v_cursor_3563_);
v___x_3569_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3568_;
}
v_reusejp_3568_:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; uint8_t v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; 
v___x_3570_ = lean_mk_empty_array_with_capacity(v___x_3523_);
v___x_3571_ = lean_array_push(v___x_3570_, v___x_3558_);
v___x_3572_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3572_, 0, v___x_3571_);
v___x_3573_ = lean_unbox(v_val_3550_);
lean_dec(v_val_3550_);
lean_ctor_set_uint8(v___x_3572_, sizeof(void*)*1, v___x_3573_);
v___x_3574_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3395_, v_zipper_3562_, v___x_3572_);
v___x_3575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3575_, 0, v___x_3574_);
lean_ctor_set(v___x_3575_, 1, v___x_3569_);
return v___x_3575_;
}
}
}
else
{
lean_object* v_zipper_3578_; lean_object* v_cursor_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3594_; 
lean_dec(v_val_3550_);
v_zipper_3578_ = lean_ctor_get(v___y_3557_, 0);
v_cursor_3579_ = lean_ctor_get(v___y_3557_, 1);
v_isSharedCheck_3594_ = !lean_is_exclusive(v___y_3557_);
if (v_isSharedCheck_3594_ == 0)
{
v___x_3581_ = v___y_3557_;
v_isShared_3582_ = v_isSharedCheck_3594_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_cursor_3579_);
lean_inc(v_zipper_3578_);
lean_dec(v___y_3557_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3594_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
lean_object* v___x_3583_; lean_object* v___x_3585_; 
v___x_3583_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3582_ == 0)
{
lean_ctor_set(v___x_3581_, 0, v___x_3583_);
v___x_3585_ = v___x_3581_;
goto v_reusejp_3584_;
}
else
{
lean_object* v_reuseFailAlloc_3593_; 
v_reuseFailAlloc_3593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3593_, 0, v___x_3583_);
lean_ctor_set(v_reuseFailAlloc_3593_, 1, v_cursor_3579_);
v___x_3585_ = v_reuseFailAlloc_3593_;
goto v_reusejp_3584_;
}
v_reusejp_3584_:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3589_; 
v___x_3586_ = lean_mk_empty_array_with_capacity(v___x_3523_);
v___x_3587_ = lean_array_push(v___x_3586_, v___x_3558_);
if (v_isShared_3553_ == 0)
{
lean_ctor_set_tag(v___x_3552_, 5);
lean_ctor_set(v___x_3552_, 0, v___x_3587_);
v___x_3589_ = v___x_3552_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v___x_3587_);
v___x_3589_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
lean_object* v___x_3590_; lean_object* v___x_3591_; 
v___x_3590_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3395_, v_zipper_3578_, v___x_3589_);
v___x_3591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3591_, 0, v___x_3590_);
lean_ctor_set(v___x_3591_, 1, v___x_3585_);
return v___x_3591_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_3549_);
v___y_3422_ = v_a_3398_;
goto v___jp_3421_;
}
}
}
else
{
goto v___jp_3425_;
}
}
else
{
goto v___jp_3425_;
}
}
else
{
lean_object* v___x_3600_; 
v___x_3600_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3395_, v_line_3397_);
if (lean_obj_tag(v___x_3600_) == 1)
{
lean_object* v_val_3601_; lean_object* v_level_3602_; lean_object* v_hashes_3603_; lean_object* v_content_3604_; lean_object* v_closeHashes_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3626_; 
v_val_3601_ = lean_ctor_get(v___x_3600_, 0);
lean_inc(v_val_3601_);
lean_dec_ref_known(v___x_3600_, 1);
v_level_3602_ = lean_ctor_get(v_val_3601_, 0);
v_hashes_3603_ = lean_ctor_get(v_val_3601_, 1);
v_content_3604_ = lean_ctor_get(v_val_3601_, 2);
v_closeHashes_3605_ = lean_ctor_get(v_val_3601_, 3);
v_isSharedCheck_3626_ = !lean_is_exclusive(v_val_3601_);
if (v_isSharedCheck_3626_ == 0)
{
v___x_3607_ = v_val_3601_;
v_isShared_3608_ = v_isSharedCheck_3626_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_closeHashes_3605_);
lean_inc(v_content_3604_);
lean_inc(v_hashes_3603_);
lean_inc(v_level_3602_);
lean_dec(v_val_3601_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3626_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v_zipper_3609_; lean_object* v_cursor_3610_; lean_object* v___x_3612_; uint8_t v_isShared_3613_; uint8_t v_isSharedCheck_3625_; 
v_zipper_3609_ = lean_ctor_get(v_a_3398_, 0);
v_cursor_3610_ = lean_ctor_get(v_a_3398_, 1);
v_isSharedCheck_3625_ = !lean_is_exclusive(v_a_3398_);
if (v_isSharedCheck_3625_ == 0)
{
v___x_3612_ = v_a_3398_;
v_isShared_3613_ = v_isSharedCheck_3625_;
goto v_resetjp_3611_;
}
else
{
lean_inc(v_cursor_3610_);
lean_inc(v_zipper_3609_);
lean_dec(v_a_3398_);
v___x_3612_ = lean_box(0);
v_isShared_3613_ = v_isSharedCheck_3625_;
goto v_resetjp_3611_;
}
v_resetjp_3611_:
{
lean_object* v___x_3614_; lean_object* v_content_3615_; lean_object* v___x_3616_; lean_object* v___x_3618_; 
v___x_3614_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3604_);
v_content_3615_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3395_, v___x_3614_);
v___x_3616_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 0, v___x_3616_);
v___x_3618_ = v___x_3612_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3624_; 
v_reuseFailAlloc_3624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v___x_3616_);
lean_ctor_set(v_reuseFailAlloc_3624_, 1, v_cursor_3610_);
v___x_3618_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
lean_object* v___x_3620_; 
if (v_isShared_3608_ == 0)
{
lean_ctor_set_tag(v___x_3607_, 1);
lean_ctor_set(v___x_3607_, 2, v_content_3615_);
v___x_3620_ = v___x_3607_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_level_3602_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v_hashes_3603_);
lean_ctor_set(v_reuseFailAlloc_3623_, 2, v_content_3615_);
lean_ctor_set(v_reuseFailAlloc_3623_, 3, v_closeHashes_3605_);
v___x_3620_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3621_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3395_, v_zipper_3609_, v___x_3620_);
v___x_3622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3622_, 0, v___x_3621_);
lean_ctor_set(v___x_3622_, 1, v___x_3618_);
return v___x_3622_;
}
}
}
}
}
else
{
lean_dec(v___x_3600_);
v___y_3422_ = v_a_3398_;
goto v___jp_3421_;
}
}
}
else
{
lean_object* v___x_3628_; uint8_t v_isShared_3629_; uint8_t v_isSharedCheck_3652_; 
v_isSharedCheck_3652_ = !lean_is_exclusive(v_line_3397_);
if (v_isSharedCheck_3652_ == 0)
{
lean_object* v_unused_3653_; lean_object* v_unused_3654_; 
v_unused_3653_ = lean_ctor_get(v_line_3397_, 1);
lean_dec(v_unused_3653_);
v_unused_3654_ = lean_ctor_get(v_line_3397_, 0);
lean_dec(v_unused_3654_);
v___x_3628_ = v_line_3397_;
v_isShared_3629_ = v_isSharedCheck_3652_;
goto v_resetjp_3627_;
}
else
{
lean_dec(v_line_3397_);
v___x_3628_ = lean_box(0);
v_isShared_3629_ = v_isSharedCheck_3652_;
goto v_resetjp_3627_;
}
v_resetjp_3627_:
{
lean_object* v_zipper_3630_; lean_object* v_openLeaf_x3f_3631_; 
v_zipper_3630_ = lean_ctor_get(v_a_3398_, 0);
lean_inc_ref(v_zipper_3630_);
v_openLeaf_x3f_3631_ = lean_ctor_get(v_zipper_3630_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3631_) == 0)
{
lean_object* v_cursor_3632_; lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3649_; 
v_cursor_3632_ = lean_ctor_get(v_a_3398_, 1);
v_isSharedCheck_3649_ = !lean_is_exclusive(v_a_3398_);
if (v_isSharedCheck_3649_ == 0)
{
lean_object* v_unused_3650_; 
v_unused_3650_ = lean_ctor_get(v_a_3398_, 0);
lean_dec(v_unused_3650_);
v___x_3634_ = v_a_3398_;
v_isShared_3635_ = v_isSharedCheck_3649_;
goto v_resetjp_3633_;
}
else
{
lean_inc(v_cursor_3632_);
lean_dec(v_a_3398_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3649_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3636_; lean_object* v___x_3638_; 
v___x_3636_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_3632_);
if (v_isShared_3635_ == 0)
{
lean_ctor_set(v___x_3634_, 0, v___x_3636_);
v___x_3638_ = v___x_3634_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v___x_3636_);
lean_ctor_set(v_reuseFailAlloc_3648_, 1, v_cursor_3632_);
v___x_3638_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3644_; 
v___x_3639_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3395_, v_cursor_3632_);
v___x_3640_ = lean_mk_empty_array_with_capacity(v___x_3523_);
v___x_3641_ = lean_array_push(v___x_3640_, v___x_3639_);
v___x_3642_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3629_ == 0)
{
lean_ctor_set_tag(v___x_3628_, 2);
lean_ctor_set(v___x_3628_, 1, v___x_3642_);
lean_ctor_set(v___x_3628_, 0, v___x_3641_);
v___x_3644_ = v___x_3628_;
goto v_reusejp_3643_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v___x_3641_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v___x_3642_);
v___x_3644_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3643_;
}
v_reusejp_3643_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3395_, v_zipper_3630_, v___x_3644_);
v___x_3646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3645_);
lean_ctor_set(v___x_3646_, 1, v___x_3638_);
return v___x_3646_;
}
}
}
}
else
{
lean_object* v_cursor_3651_; 
lean_del_object(v___x_3628_);
v_cursor_3651_ = lean_ctor_get(v_a_3398_, 1);
lean_inc_ref(v_cursor_3651_);
lean_dec_ref(v_a_3398_);
v_zipper_3410_ = v_zipper_3630_;
v_cursor_3411_ = v_cursor_3651_;
goto v___jp_3409_;
}
}
}
}
else
{
lean_dec_ref(v_line_3397_);
goto v___jp_3488_;
}
}
v___jp_3399_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3403_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
lean_ctor_set(v___x_3404_, 1, v_cursor_3402_);
v___x_3405_ = l_Lean_Markdown_Lines_singleton___redArg(v___y_3400_);
v___x_3406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3405_);
v___x_3407_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3395_, v_zipper_3401_, v___x_3406_);
v___x_3408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3407_);
lean_ctor_set(v___x_3408_, 1, v___x_3404_);
return v___x_3408_;
}
v___jp_3409_:
{
lean_object* v_pos_3412_; lean_object* v_stop_3413_; lean_object* v_openLeaf_x3f_3414_; lean_object* v___x_3415_; 
v_pos_3412_ = lean_ctor_get(v_cursor_3411_, 0);
v_stop_3413_ = lean_ctor_get(v_cursor_3411_, 1);
v_openLeaf_x3f_3414_ = lean_ctor_get(v_zipper_3410_, 2);
lean_inc(v_stop_3413_);
lean_inc(v_pos_3412_);
v___x_3415_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3412_, v_stop_3413_);
if (lean_obj_tag(v_openLeaf_x3f_3414_) == 1)
{
lean_object* v_val_3416_; 
v_val_3416_ = lean_ctor_get(v_openLeaf_x3f_3414_, 0);
if (lean_obj_tag(v_val_3416_) == 0)
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3417_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
lean_ctor_set(v___x_3418_, 1, v_cursor_3411_);
v___x_3419_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3410_, v___x_3415_);
v___x_3420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3419_);
lean_ctor_set(v___x_3420_, 1, v___x_3418_);
return v___x_3420_;
}
else
{
v___y_3400_ = v___x_3415_;
v_zipper_3401_ = v_zipper_3410_;
v_cursor_3402_ = v_cursor_3411_;
goto v___jp_3399_;
}
}
else
{
v___y_3400_ = v___x_3415_;
v_zipper_3401_ = v_zipper_3410_;
v_cursor_3402_ = v_cursor_3411_;
goto v___jp_3399_;
}
}
v___jp_3421_:
{
lean_object* v_zipper_3423_; lean_object* v_cursor_3424_; 
v_zipper_3423_ = lean_ctor_get(v___y_3422_, 0);
lean_inc_ref(v_zipper_3423_);
v_cursor_3424_ = lean_ctor_get(v___y_3422_, 1);
lean_inc_ref(v_cursor_3424_);
lean_dec_ref(v___y_3422_);
v_zipper_3410_ = v_zipper_3423_;
v_cursor_3411_ = v_cursor_3424_;
goto v___jp_3409_;
}
v___jp_3425_:
{
lean_object* v___x_3426_; 
v___x_3426_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3395_, v_line_3397_);
if (lean_obj_tag(v___x_3426_) == 1)
{
lean_object* v_val_3427_; lean_object* v_fst_3428_; lean_object* v_snd_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3449_; 
v_val_3427_ = lean_ctor_get(v___x_3426_, 0);
lean_inc(v_val_3427_);
lean_dec_ref_known(v___x_3426_, 1);
v_fst_3428_ = lean_ctor_get(v_val_3427_, 0);
v_snd_3429_ = lean_ctor_get(v_val_3427_, 1);
v_isSharedCheck_3449_ = !lean_is_exclusive(v_val_3427_);
if (v_isSharedCheck_3449_ == 0)
{
v___x_3431_ = v_val_3427_;
v_isShared_3432_ = v_isSharedCheck_3449_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_snd_3429_);
lean_inc(v_fst_3428_);
lean_dec(v_val_3427_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3449_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v_zipper_3433_; lean_object* v_cursor_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3448_; 
v_zipper_3433_ = lean_ctor_get(v_a_3398_, 0);
v_cursor_3434_ = lean_ctor_get(v_a_3398_, 1);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_a_3398_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3436_ = v_a_3398_;
v_isShared_3437_ = v_isSharedCheck_3448_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_cursor_3434_);
lean_inc(v_zipper_3433_);
lean_dec(v_a_3398_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3448_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3438_; lean_object* v___x_3440_; 
v___x_3438_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3437_ == 0)
{
lean_ctor_set(v___x_3436_, 0, v___x_3438_);
v___x_3440_ = v___x_3436_;
goto v_reusejp_3439_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v___x_3438_);
lean_ctor_set(v_reuseFailAlloc_3447_, 1, v_cursor_3434_);
v___x_3440_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3439_;
}
v_reusejp_3439_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3445_; 
v___x_3441_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3442_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3442_, 0, v_fst_3428_);
lean_ctor_set(v___x_3442_, 1, v_snd_3429_);
lean_ctor_set(v___x_3442_, 2, v___x_3441_);
v___x_3443_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3395_, v_zipper_3433_, v___x_3442_);
if (v_isShared_3432_ == 0)
{
lean_ctor_set_tag(v___x_3431_, 1);
lean_ctor_set(v___x_3431_, 1, v___x_3440_);
lean_ctor_set(v___x_3431_, 0, v___x_3443_);
v___x_3445_ = v___x_3431_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v___x_3443_);
lean_ctor_set(v_reuseFailAlloc_3446_, 1, v___x_3440_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
return v___x_3445_;
}
}
}
}
}
else
{
lean_dec(v___x_3426_);
v___y_3422_ = v_a_3398_;
goto v___jp_3421_;
}
}
v___jp_3450_:
{
uint8_t v___x_3451_; 
v___x_3451_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_3395_, v_line_3397_);
if (v___x_3451_ == 0)
{
v___y_3422_ = v_a_3398_;
goto v___jp_3421_;
}
else
{
lean_object* v_zipper_3452_; lean_object* v_cursor_3453_; lean_object* v___x_3455_; uint8_t v_isShared_3456_; uint8_t v_isSharedCheck_3477_; 
v_zipper_3452_ = lean_ctor_get(v_a_3398_, 0);
v_cursor_3453_ = lean_ctor_get(v_a_3398_, 1);
v_isSharedCheck_3477_ = !lean_is_exclusive(v_a_3398_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3455_ = v_a_3398_;
v_isShared_3456_ = v_isSharedCheck_3477_;
goto v_resetjp_3454_;
}
else
{
lean_inc(v_cursor_3453_);
lean_inc(v_zipper_3452_);
lean_dec(v_a_3398_);
v___x_3455_ = lean_box(0);
v_isShared_3456_ = v_isSharedCheck_3477_;
goto v_resetjp_3454_;
}
v_resetjp_3454_:
{
lean_object* v___x_3457_; lean_object* v_after_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3475_; 
lean_inc_ref(v_cursor_3453_);
v___x_3457_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3395_, v_cursor_3453_);
v_after_3458_ = lean_ctor_get(v___x_3457_, 0);
v_isSharedCheck_3475_ = !lean_is_exclusive(v___x_3457_);
if (v_isSharedCheck_3475_ == 0)
{
lean_object* v_unused_3476_; 
v_unused_3476_ = lean_ctor_get(v___x_3457_, 1);
lean_dec(v_unused_3476_);
v___x_3460_ = v___x_3457_;
v_isShared_3461_ = v_isSharedCheck_3475_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_after_3458_);
lean_dec(v___x_3457_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3475_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v_pos_3462_; lean_object* v_stop_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3468_; 
v_pos_3462_ = lean_ctor_get(v_after_3458_, 0);
lean_inc(v_pos_3462_);
v_stop_3463_ = lean_ctor_get(v_after_3458_, 1);
lean_inc(v_stop_3463_);
lean_dec_ref(v_after_3458_);
v___x_3464_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3462_, v_stop_3463_);
v___x_3465_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3395_, v___x_3464_);
v___x_3466_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 0, v___x_3466_);
v___x_3468_ = v___x_3455_;
goto v_reusejp_3467_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v___x_3466_);
lean_ctor_set(v_reuseFailAlloc_3474_, 1, v_cursor_3453_);
v___x_3468_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3467_;
}
v_reusejp_3467_:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3469_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3465_);
v___x_3470_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3395_, v_zipper_3452_, v___x_3469_);
if (v_isShared_3461_ == 0)
{
lean_ctor_set_tag(v___x_3460_, 1);
lean_ctor_set(v___x_3460_, 1, v___x_3468_);
lean_ctor_set(v___x_3460_, 0, v___x_3470_);
v___x_3472_ = v___x_3460_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v___x_3470_);
lean_ctor_set(v_reuseFailAlloc_3473_, 1, v___x_3468_);
v___x_3472_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
return v___x_3472_;
}
}
}
}
}
}
v___jp_3482_:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3485_ = lean_box(0);
v___x_3486_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3396_, v_s_3395_, v___x_3485_, v___y_3484_);
v___x_3487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3486_);
lean_ctor_set(v___x_3487_, 1, v___y_3483_);
return v___x_3487_;
}
v___jp_3488_:
{
lean_object* v_zipper_3489_; lean_object* v_cursor_3490_; lean_object* v___x_3492_; uint8_t v_isShared_3493_; uint8_t v_isSharedCheck_3522_; 
v_zipper_3489_ = lean_ctor_get(v_a_3398_, 0);
v_cursor_3490_ = lean_ctor_get(v_a_3398_, 1);
v_isSharedCheck_3522_ = !lean_is_exclusive(v_a_3398_);
if (v_isSharedCheck_3522_ == 0)
{
v___x_3492_ = v_a_3398_;
v_isShared_3493_ = v_isSharedCheck_3522_;
goto v_resetjp_3491_;
}
else
{
lean_inc(v_cursor_3490_);
lean_inc(v_zipper_3489_);
lean_dec(v_a_3398_);
v___x_3492_ = lean_box(0);
v_isShared_3493_ = v_isSharedCheck_3522_;
goto v_resetjp_3491_;
}
v_resetjp_3491_:
{
lean_object* v___x_3494_; lean_object* v___x_3496_; 
v___x_3494_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3493_ == 0)
{
lean_ctor_set(v___x_3492_, 0, v___x_3494_);
v___x_3496_ = v___x_3492_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v___x_3494_);
lean_ctor_set(v_reuseFailAlloc_3521_, 1, v_cursor_3490_);
v___x_3496_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
lean_object* v_z_3497_; 
v_z_3497_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3395_, v_zipper_3489_);
if (v_openedListItemThisLine_3396_ == 0)
{
lean_object* v_spine_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; uint8_t v___x_3502_; 
v_spine_3498_ = lean_ctor_get(v_z_3497_, 1);
v___x_3499_ = lean_array_get_size(v_spine_3498_);
v___x_3500_ = lean_unsigned_to_nat(1u);
v___x_3501_ = lean_nat_sub(v___x_3499_, v___x_3500_);
v___x_3502_ = lean_nat_dec_lt(v___x_3501_, v___x_3499_);
if (v___x_3502_ == 0)
{
lean_dec(v___x_3501_);
v___y_3483_ = v___x_3496_;
v___y_3484_ = v_z_3497_;
goto v___jp_3482_;
}
else
{
lean_object* v___x_3503_; lean_object* v_container_3504_; 
v___x_3503_ = lean_array_fget(v_spine_3498_, v___x_3501_);
lean_dec(v___x_3501_);
v_container_3504_ = lean_ctor_get(v___x_3503_, 0);
if (lean_obj_tag(v_container_3504_) == 1)
{
lean_object* v_children_3505_; lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3516_; 
v_children_3505_ = lean_ctor_get(v___x_3503_, 1);
v_isSharedCheck_3516_ = !lean_is_exclusive(v___x_3503_);
if (v_isSharedCheck_3516_ == 0)
{
lean_object* v_unused_3517_; 
v_unused_3517_ = lean_ctor_get(v___x_3503_, 0);
lean_dec(v_unused_3517_);
v___x_3507_ = v___x_3503_;
v_isShared_3508_ = v_isSharedCheck_3516_;
goto v_resetjp_3506_;
}
else
{
lean_inc(v_children_3505_);
lean_dec(v___x_3503_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3516_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
uint8_t v___x_3509_; 
v___x_3509_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3505_);
lean_dec_ref(v_children_3505_);
if (v___x_3509_ == 0)
{
lean_del_object(v___x_3507_);
v___y_3483_ = v___x_3496_;
v___y_3484_ = v_z_3497_;
goto v___jp_3482_;
}
else
{
lean_object* v_z_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3514_; 
v_z_3510_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3395_, v_z_3497_);
v___x_3511_ = lean_box(0);
v___x_3512_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3396_, v_s_3395_, v___x_3511_, v_z_3510_);
if (v_isShared_3508_ == 0)
{
lean_ctor_set_tag(v___x_3507_, 1);
lean_ctor_set(v___x_3507_, 1, v___x_3496_);
lean_ctor_set(v___x_3507_, 0, v___x_3512_);
v___x_3514_ = v___x_3507_;
goto v_reusejp_3513_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v___x_3512_);
lean_ctor_set(v_reuseFailAlloc_3515_, 1, v___x_3496_);
v___x_3514_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3513_;
}
v_reusejp_3513_:
{
return v___x_3514_;
}
}
}
}
else
{
lean_dec(v___x_3503_);
v___y_3483_ = v___x_3496_;
v___y_3484_ = v_z_3497_;
goto v___jp_3482_;
}
}
}
else
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3518_ = lean_box(0);
v___x_3519_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3396_, v_s_3395_, v___x_3518_, v_z_3497_);
v___x_3520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3520_, 0, v___x_3519_);
lean_ctor_set(v___x_3520_, 1, v___x_3496_);
return v___x_3520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock___boxed(lean_object* v_s_3655_, lean_object* v_openedListItemThisLine_3656_, lean_object* v_line_3657_, lean_object* v_a_3658_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3659_; lean_object* v_res_3660_; 
v_openedListItemThisLine_boxed_3659_ = lean_unbox(v_openedListItemThisLine_3656_);
v_res_3660_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock(v_s_3655_, v_openedListItemThisLine_boxed_3659_, v_line_3657_, v_a_3658_);
lean_dec_ref(v_s_3655_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(lean_object* v_s_3661_, lean_object* v_as_3662_, size_t v_i_3663_, size_t v_stop_3664_, lean_object* v_b_3665_){
_start:
{
uint8_t v___x_3666_; 
v___x_3666_ = lean_usize_dec_eq(v_i_3663_, v_stop_3664_);
if (v___x_3666_ == 0)
{
lean_object* v___x_3667_; lean_object* v___x_3668_; size_t v___x_3669_; size_t v___x_3670_; 
v___x_3667_ = lean_array_uget_borrowed(v_as_3662_, v_i_3663_);
lean_inc(v___x_3667_);
v___x_3668_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3661_, v_b_3665_, v___x_3667_);
v___x_3669_ = ((size_t)1ULL);
v___x_3670_ = lean_usize_add(v_i_3663_, v___x_3669_);
v_i_3663_ = v___x_3670_;
v_b_3665_ = v___x_3668_;
goto _start;
}
else
{
return v_b_3665_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0___boxed(lean_object* v_s_3672_, lean_object* v_as_3673_, lean_object* v_i_3674_, lean_object* v_stop_3675_, lean_object* v_b_3676_){
_start:
{
size_t v_i_boxed_3677_; size_t v_stop_boxed_3678_; lean_object* v_res_3679_; 
v_i_boxed_3677_ = lean_unbox_usize(v_i_3674_);
lean_dec(v_i_3674_);
v_stop_boxed_3678_ = lean_unbox_usize(v_stop_3675_);
lean_dec(v_stop_3675_);
v_res_3679_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(v_s_3672_, v_as_3673_, v_i_boxed_3677_, v_stop_boxed_3678_, v_b_3676_);
lean_dec_ref(v_as_3673_);
lean_dec_ref(v_s_3672_);
return v_res_3679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(lean_object* v_s_3680_, lean_object* v_z_3681_, lean_object* v_line_3682_){
_start:
{
lean_object* v___y_3684_; lean_object* v_zipper_3685_; lean_object* v_zipper_3690_; lean_object* v_cursor_3691_; lean_object* v___y_3699_; lean_object* v___y_3703_; lean_object* v___y_3704_; lean_object* v___y_3717_; lean_object* v___y_3718_; uint8_t v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3748_; uint8_t v___y_3749_; lean_object* v___y_3750_; lean_object* v_a_3767_; lean_object* v_cursor_3768_; lean_object* v_a_3858_; lean_object* v_zipper_3859_; lean_object* v_val_3860_; lean_object* v_cursor_3861_; lean_object* v_a_3885_; lean_object* v_zipper_3886_; lean_object* v_openLeaf_x3f_3887_; lean_object* v_cursor_3888_; lean_object* v_a_3891_; lean_object* v_zipper_3892_; lean_object* v_val_3893_; lean_object* v_cursor_3894_; lean_object* v_zipper_3916_; lean_object* v_cursor_3917_; lean_object* v_matched_3918_; lean_object* v_zipper_3937_; lean_object* v_spine_3938_; lean_object* v_openLeaf_x3f_3939_; lean_object* v_cursor_3940_; lean_object* v_matched_3941_; lean_object* v_startInclusive_3951_; lean_object* v_endExclusive_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_4021_; 
v_startInclusive_3951_ = lean_ctor_get(v_line_3682_, 0);
v_endExclusive_3952_ = lean_ctor_get(v_line_3682_, 1);
v_isSharedCheck_4021_ = !lean_is_exclusive(v_line_3682_);
if (v_isSharedCheck_4021_ == 0)
{
v___x_3954_ = v_line_3682_;
v_isShared_3955_ = v_isSharedCheck_4021_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_endExclusive_3952_);
lean_inc(v_startInclusive_3951_);
lean_dec(v_line_3682_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_4021_;
goto v_resetjp_3953_;
}
v___jp_3683_:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3686_ = l_Lean_Markdown_Lines_singleton___redArg(v___y_3684_);
v___x_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3686_);
v___x_3688_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3680_, v_zipper_3685_, v___x_3687_);
return v___x_3688_;
}
v___jp_3689_:
{
lean_object* v_pos_3692_; lean_object* v_stop_3693_; lean_object* v_openLeaf_x3f_3694_; lean_object* v___x_3695_; 
v_pos_3692_ = lean_ctor_get(v_cursor_3691_, 0);
lean_inc(v_pos_3692_);
v_stop_3693_ = lean_ctor_get(v_cursor_3691_, 1);
lean_inc(v_stop_3693_);
lean_dec_ref(v_cursor_3691_);
v_openLeaf_x3f_3694_ = lean_ctor_get(v_zipper_3690_, 2);
v___x_3695_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3692_, v_stop_3693_);
if (lean_obj_tag(v_openLeaf_x3f_3694_) == 1)
{
lean_object* v_val_3696_; 
v_val_3696_ = lean_ctor_get(v_openLeaf_x3f_3694_, 0);
if (lean_obj_tag(v_val_3696_) == 0)
{
lean_object* v___x_3697_; 
v___x_3697_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3690_, v___x_3695_);
return v___x_3697_;
}
else
{
v___y_3684_ = v___x_3695_;
v_zipper_3685_ = v_zipper_3690_;
goto v___jp_3683_;
}
}
else
{
v___y_3684_ = v___x_3695_;
v_zipper_3685_ = v_zipper_3690_;
goto v___jp_3683_;
}
}
v___jp_3698_:
{
lean_object* v_zipper_3700_; lean_object* v_cursor_3701_; 
v_zipper_3700_ = lean_ctor_get(v___y_3699_, 0);
lean_inc_ref(v_zipper_3700_);
v_cursor_3701_ = lean_ctor_get(v___y_3699_, 1);
lean_inc_ref(v_cursor_3701_);
lean_dec_ref(v___y_3699_);
v_zipper_3690_ = v_zipper_3700_;
v_cursor_3691_ = v_cursor_3701_;
goto v___jp_3689_;
}
v___jp_3702_:
{
uint8_t v___x_3705_; 
v___x_3705_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_3680_, v___y_3703_);
if (v___x_3705_ == 0)
{
v___y_3699_ = v___y_3704_;
goto v___jp_3698_;
}
else
{
lean_object* v_zipper_3706_; lean_object* v_cursor_3707_; lean_object* v___x_3708_; lean_object* v_after_3709_; lean_object* v_pos_3710_; lean_object* v_stop_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
v_zipper_3706_ = lean_ctor_get(v___y_3704_, 0);
lean_inc_ref(v_zipper_3706_);
v_cursor_3707_ = lean_ctor_get(v___y_3704_, 1);
lean_inc_ref(v_cursor_3707_);
lean_dec_ref(v___y_3704_);
v___x_3708_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3707_);
v_after_3709_ = lean_ctor_get(v___x_3708_, 0);
lean_inc_ref(v_after_3709_);
lean_dec_ref(v___x_3708_);
v_pos_3710_ = lean_ctor_get(v_after_3709_, 0);
lean_inc(v_pos_3710_);
v_stop_3711_ = lean_ctor_get(v_after_3709_, 1);
lean_inc(v_stop_3711_);
lean_dec_ref(v_after_3709_);
v___x_3712_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3710_, v_stop_3711_);
v___x_3713_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3680_, v___x_3712_);
v___x_3714_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3714_, 0, v___x_3713_);
v___x_3715_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3680_, v_zipper_3706_, v___x_3714_);
return v___x_3715_;
}
}
v___jp_3716_:
{
lean_object* v___x_3719_; 
v___x_3719_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3680_, v___y_3717_);
if (lean_obj_tag(v___x_3719_) == 1)
{
lean_object* v_val_3720_; lean_object* v_fst_3721_; lean_object* v_snd_3722_; lean_object* v_zipper_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v_val_3720_ = lean_ctor_get(v___x_3719_, 0);
lean_inc(v_val_3720_);
lean_dec_ref_known(v___x_3719_, 1);
v_fst_3721_ = lean_ctor_get(v_val_3720_, 0);
lean_inc(v_fst_3721_);
v_snd_3722_ = lean_ctor_get(v_val_3720_, 1);
lean_inc(v_snd_3722_);
lean_dec(v_val_3720_);
v_zipper_3723_ = lean_ctor_get(v___y_3718_, 0);
lean_inc_ref(v_zipper_3723_);
lean_dec_ref(v___y_3718_);
v___x_3724_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3725_, 0, v_fst_3721_);
lean_ctor_set(v___x_3725_, 1, v_snd_3722_);
lean_ctor_set(v___x_3725_, 2, v___x_3724_);
v___x_3726_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3680_, v_zipper_3723_, v___x_3725_);
return v___x_3726_;
}
else
{
lean_dec(v___x_3719_);
v___y_3699_ = v___y_3718_;
goto v___jp_3698_;
}
}
v___jp_3727_:
{
lean_object* v_zipper_3730_; lean_object* v_z_3731_; 
v_zipper_3730_ = lean_ctor_get(v___y_3729_, 0);
lean_inc_ref(v_zipper_3730_);
lean_dec_ref(v___y_3729_);
v_z_3731_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3680_, v_zipper_3730_);
if (v___y_3728_ == 0)
{
lean_object* v_spine_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; uint8_t v___x_3736_; 
v_spine_3732_ = lean_ctor_get(v_z_3731_, 1);
v___x_3733_ = lean_array_get_size(v_spine_3732_);
v___x_3734_ = lean_unsigned_to_nat(1u);
v___x_3735_ = lean_nat_sub(v___x_3733_, v___x_3734_);
v___x_3736_ = lean_nat_dec_lt(v___x_3735_, v___x_3733_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3737_; 
lean_dec(v___x_3735_);
v___x_3737_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v_z_3731_);
return v___x_3737_;
}
else
{
lean_object* v___x_3738_; lean_object* v_container_3739_; 
v___x_3738_ = lean_array_fget_borrowed(v_spine_3732_, v___x_3735_);
lean_dec(v___x_3735_);
v_container_3739_ = lean_ctor_get(v___x_3738_, 0);
if (lean_obj_tag(v_container_3739_) == 1)
{
lean_object* v_children_3740_; uint8_t v___x_3741_; 
v_children_3740_ = lean_ctor_get(v___x_3738_, 1);
v___x_3741_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3740_);
if (v___x_3741_ == 0)
{
lean_object* v___x_3742_; 
v___x_3742_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v_z_3731_);
return v___x_3742_;
}
else
{
lean_object* v_z_3743_; lean_object* v___x_3744_; 
v_z_3743_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3680_, v_z_3731_);
v___x_3744_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v_z_3743_);
return v___x_3744_;
}
}
else
{
lean_object* v___x_3745_; 
v___x_3745_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v_z_3731_);
return v___x_3745_;
}
}
}
else
{
lean_object* v___x_3746_; 
v___x_3746_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v_z_3731_);
return v___x_3746_;
}
}
v___jp_3747_:
{
lean_object* v___x_3751_; lean_object* v_source_3752_; uint8_t v___x_3753_; 
v___x_3751_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3680_, v___y_3748_);
v_source_3752_ = lean_ctor_get(v___x_3751_, 0);
v___x_3753_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3680_, v___y_3749_, v_source_3752_);
if (v___x_3753_ == 0)
{
lean_object* v_zipper_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; 
v_zipper_3754_ = lean_ctor_get(v___y_3750_, 0);
lean_inc_ref(v_zipper_3754_);
lean_dec_ref(v___y_3750_);
v___x_3755_ = lean_unsigned_to_nat(1u);
v___x_3756_ = lean_mk_empty_array_with_capacity(v___x_3755_);
v___x_3757_ = lean_array_push(v___x_3756_, v___x_3751_);
v___x_3758_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3758_, 0, v___x_3757_);
lean_ctor_set_uint8(v___x_3758_, sizeof(void*)*1, v___y_3749_);
v___x_3759_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3680_, v_zipper_3754_, v___x_3758_);
return v___x_3759_;
}
else
{
lean_object* v_zipper_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; 
v_zipper_3760_ = lean_ctor_get(v___y_3750_, 0);
lean_inc_ref(v_zipper_3760_);
lean_dec_ref(v___y_3750_);
v___x_3761_ = lean_unsigned_to_nat(1u);
v___x_3762_ = lean_mk_empty_array_with_capacity(v___x_3761_);
v___x_3763_ = lean_array_push(v___x_3762_, v___x_3751_);
v___x_3764_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3763_);
v___x_3765_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3680_, v_zipper_3760_, v___x_3764_);
return v___x_3765_;
}
}
v___jp_3766_:
{
lean_object* v___x_3769_; lean_object* v___x_3770_; 
v___x_3769_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3768_);
v___x_3770_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(v_s_3680_, v___x_3769_, v_a_3767_);
if (lean_obj_tag(v___x_3770_) == 0)
{
lean_object* v_a_3771_; lean_object* v_snd_3772_; lean_object* v_after_3773_; lean_object* v_a_3774_; lean_object* v_fst_3775_; lean_object* v_indent_3776_; lean_object* v_pos_3777_; lean_object* v_stop_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; uint8_t v___x_3781_; 
v_a_3771_ = lean_ctor_get(v___x_3770_, 0);
lean_inc(v_a_3771_);
v_snd_3772_ = lean_ctor_get(v_a_3771_, 1);
lean_inc(v_snd_3772_);
v_after_3773_ = lean_ctor_get(v_snd_3772_, 0);
v_a_3774_ = lean_ctor_get(v___x_3770_, 1);
lean_inc(v_a_3774_);
lean_dec_ref_known(v___x_3770_, 2);
v_fst_3775_ = lean_ctor_get(v_a_3771_, 0);
lean_inc(v_fst_3775_);
lean_dec(v_a_3771_);
v_indent_3776_ = lean_ctor_get(v_snd_3772_, 1);
v_pos_3777_ = lean_ctor_get(v_after_3773_, 0);
v_stop_3778_ = lean_ctor_get(v_after_3773_, 1);
v___x_3779_ = lean_unsigned_to_nat(1u);
v___x_3780_ = lean_nat_add(v_pos_3777_, v___x_3779_);
v___x_3781_ = lean_nat_dec_le(v___x_3780_, v_stop_3778_);
lean_dec(v___x_3780_);
if (v___x_3781_ == 0)
{
uint8_t v___x_3782_; 
lean_dec(v_snd_3772_);
v___x_3782_ = lean_unbox(v_fst_3775_);
lean_dec(v_fst_3775_);
v___y_3728_ = v___x_3782_;
v___y_3729_ = v_a_3774_;
goto v___jp_3727_;
}
else
{
lean_object* v_str_3783_; lean_object* v_startInclusive_3784_; lean_object* v_endExclusive_3785_; lean_object* v___x_3786_; uint8_t v_decide_3787_; 
v_str_3783_ = lean_ctor_get(v_s_3680_, 0);
v_startInclusive_3784_ = lean_ctor_get(v_s_3680_, 1);
v_endExclusive_3785_ = lean_ctor_get(v_s_3680_, 2);
v___x_3786_ = lean_nat_sub(v_endExclusive_3785_, v_startInclusive_3784_);
v_decide_3787_ = lean_nat_dec_eq(v_pos_3777_, v___x_3786_);
lean_dec(v___x_3786_);
if (v_decide_3787_ == 0)
{
lean_object* v___x_3788_; uint8_t v___x_3789_; 
lean_dec(v_fst_3775_);
v___x_3788_ = lean_unsigned_to_nat(4u);
v___x_3789_ = lean_nat_dec_le(v___x_3788_, v_indent_3776_);
if (v___x_3789_ == 0)
{
lean_object* v___x_3790_; uint32_t v___x_3791_; uint32_t v___x_3792_; uint8_t v___x_3793_; 
v___x_3790_ = lean_nat_add(v_startInclusive_3784_, v_pos_3777_);
v___x_3791_ = lean_string_utf8_get_fast(v_str_3783_, v___x_3790_);
lean_dec(v___x_3790_);
v___x_3792_ = 35;
v___x_3793_ = lean_uint32_dec_eq(v___x_3791_, v___x_3792_);
if (v___x_3793_ == 0)
{
uint32_t v___x_3794_; uint8_t v___x_3795_; 
v___x_3794_ = 96;
v___x_3795_ = lean_uint32_dec_eq(v___x_3791_, v___x_3794_);
if (v___x_3795_ == 0)
{
uint32_t v___x_3796_; uint8_t v___x_3797_; 
v___x_3796_ = 126;
v___x_3797_ = lean_uint32_dec_eq(v___x_3791_, v___x_3796_);
if (v___x_3797_ == 0)
{
uint32_t v___x_3798_; uint8_t v___x_3799_; 
v___x_3798_ = 60;
v___x_3799_ = lean_uint32_dec_eq(v___x_3791_, v___x_3798_);
if (v___x_3799_ == 0)
{
uint32_t v___x_3800_; uint8_t v___x_3801_; 
v___x_3800_ = 42;
v___x_3801_ = lean_uint32_dec_eq(v___x_3791_, v___x_3800_);
if (v___x_3801_ == 0)
{
uint32_t v___x_3802_; uint8_t v___x_3803_; 
v___x_3802_ = 45;
v___x_3803_ = lean_uint32_dec_eq(v___x_3791_, v___x_3802_);
if (v___x_3803_ == 0)
{
uint32_t v___x_3804_; uint8_t v___x_3805_; 
v___x_3804_ = 95;
v___x_3805_ = lean_uint32_dec_eq(v___x_3791_, v___x_3804_);
if (v___x_3805_ == 0)
{
lean_dec(v_snd_3772_);
v___y_3699_ = v_a_3774_;
goto v___jp_3698_;
}
else
{
v___y_3703_ = v_snd_3772_;
v___y_3704_ = v_a_3774_;
goto v___jp_3702_;
}
}
else
{
v___y_3703_ = v_snd_3772_;
v___y_3704_ = v_a_3774_;
goto v___jp_3702_;
}
}
else
{
v___y_3703_ = v_snd_3772_;
v___y_3704_ = v_a_3774_;
goto v___jp_3702_;
}
}
else
{
lean_object* v___x_3806_; 
v___x_3806_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3680_, v_snd_3772_);
if (lean_obj_tag(v___x_3806_) == 1)
{
lean_object* v_zipper_3807_; lean_object* v_openLeaf_x3f_3808_; 
v_zipper_3807_ = lean_ctor_get(v_a_3774_, 0);
v_openLeaf_x3f_3808_ = lean_ctor_get(v_zipper_3807_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3808_) == 1)
{
lean_object* v_val_3809_; 
v_val_3809_ = lean_ctor_get(v_openLeaf_x3f_3808_, 0);
if (lean_obj_tag(v_val_3809_) == 0)
{
lean_object* v_val_3810_; lean_object* v_cursor_3811_; uint8_t v___x_3812_; uint8_t v___x_3813_; 
v_val_3810_ = lean_ctor_get(v___x_3806_, 0);
lean_inc(v_val_3810_);
lean_dec_ref_known(v___x_3806_, 1);
v_cursor_3811_ = lean_ctor_get(v_a_3774_, 1);
lean_inc_ref(v_cursor_3811_);
v___x_3812_ = lean_unbox(v_val_3810_);
v___x_3813_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3812_);
if (v___x_3813_ == 0)
{
lean_inc_ref(v_zipper_3807_);
lean_dec(v_val_3810_);
lean_dec(v_a_3774_);
v_zipper_3690_ = v_zipper_3807_;
v_cursor_3691_ = v_cursor_3811_;
goto v___jp_3689_;
}
else
{
uint8_t v___x_3814_; 
v___x_3814_ = lean_unbox(v_val_3810_);
lean_dec(v_val_3810_);
v___y_3748_ = v_cursor_3811_;
v___y_3749_ = v___x_3814_;
v___y_3750_ = v_a_3774_;
goto v___jp_3747_;
}
}
else
{
lean_object* v_val_3815_; lean_object* v_cursor_3816_; uint8_t v___x_3817_; 
v_val_3815_ = lean_ctor_get(v___x_3806_, 0);
lean_inc(v_val_3815_);
lean_dec_ref_known(v___x_3806_, 1);
v_cursor_3816_ = lean_ctor_get(v_a_3774_, 1);
lean_inc_ref(v_cursor_3816_);
v___x_3817_ = lean_unbox(v_val_3815_);
lean_dec(v_val_3815_);
v___y_3748_ = v_cursor_3816_;
v___y_3749_ = v___x_3817_;
v___y_3750_ = v_a_3774_;
goto v___jp_3747_;
}
}
else
{
lean_object* v_val_3818_; lean_object* v_cursor_3819_; uint8_t v___x_3820_; 
v_val_3818_ = lean_ctor_get(v___x_3806_, 0);
lean_inc(v_val_3818_);
lean_dec_ref_known(v___x_3806_, 1);
v_cursor_3819_ = lean_ctor_get(v_a_3774_, 1);
lean_inc_ref(v_cursor_3819_);
v___x_3820_ = lean_unbox(v_val_3818_);
lean_dec(v_val_3818_);
v___y_3748_ = v_cursor_3819_;
v___y_3749_ = v___x_3820_;
v___y_3750_ = v_a_3774_;
goto v___jp_3747_;
}
}
else
{
lean_dec(v___x_3806_);
v___y_3699_ = v_a_3774_;
goto v___jp_3698_;
}
}
}
else
{
v___y_3717_ = v_snd_3772_;
v___y_3718_ = v_a_3774_;
goto v___jp_3716_;
}
}
else
{
v___y_3717_ = v_snd_3772_;
v___y_3718_ = v_a_3774_;
goto v___jp_3716_;
}
}
else
{
lean_object* v___x_3821_; 
v___x_3821_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3680_, v_snd_3772_);
if (lean_obj_tag(v___x_3821_) == 1)
{
lean_object* v_val_3822_; lean_object* v_level_3823_; lean_object* v_hashes_3824_; lean_object* v_content_3825_; lean_object* v_closeHashes_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3837_; 
v_val_3822_ = lean_ctor_get(v___x_3821_, 0);
lean_inc(v_val_3822_);
lean_dec_ref_known(v___x_3821_, 1);
v_level_3823_ = lean_ctor_get(v_val_3822_, 0);
v_hashes_3824_ = lean_ctor_get(v_val_3822_, 1);
v_content_3825_ = lean_ctor_get(v_val_3822_, 2);
v_closeHashes_3826_ = lean_ctor_get(v_val_3822_, 3);
v_isSharedCheck_3837_ = !lean_is_exclusive(v_val_3822_);
if (v_isSharedCheck_3837_ == 0)
{
v___x_3828_ = v_val_3822_;
v_isShared_3829_ = v_isSharedCheck_3837_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_closeHashes_3826_);
lean_inc(v_content_3825_);
lean_inc(v_hashes_3824_);
lean_inc(v_level_3823_);
lean_dec(v_val_3822_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3837_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v_zipper_3830_; lean_object* v___x_3831_; lean_object* v_content_3832_; lean_object* v___x_3834_; 
v_zipper_3830_ = lean_ctor_get(v_a_3774_, 0);
lean_inc_ref(v_zipper_3830_);
lean_dec(v_a_3774_);
v___x_3831_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3825_);
v_content_3832_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3680_, v___x_3831_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set_tag(v___x_3828_, 1);
lean_ctor_set(v___x_3828_, 2, v_content_3832_);
v___x_3834_ = v___x_3828_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v_level_3823_);
lean_ctor_set(v_reuseFailAlloc_3836_, 1, v_hashes_3824_);
lean_ctor_set(v_reuseFailAlloc_3836_, 2, v_content_3832_);
lean_ctor_set(v_reuseFailAlloc_3836_, 3, v_closeHashes_3826_);
v___x_3834_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
lean_object* v___x_3835_; 
v___x_3835_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3680_, v_zipper_3830_, v___x_3834_);
return v___x_3835_;
}
}
}
else
{
lean_dec(v___x_3821_);
v___y_3699_ = v_a_3774_;
goto v___jp_3698_;
}
}
}
else
{
lean_object* v_zipper_3838_; lean_object* v_openLeaf_x3f_3839_; 
lean_dec(v_snd_3772_);
v_zipper_3838_ = lean_ctor_get(v_a_3774_, 0);
lean_inc_ref(v_zipper_3838_);
v_openLeaf_x3f_3839_ = lean_ctor_get(v_zipper_3838_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3839_) == 0)
{
lean_object* v_cursor_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3852_; 
v_cursor_3840_ = lean_ctor_get(v_a_3774_, 1);
v_isSharedCheck_3852_ = !lean_is_exclusive(v_a_3774_);
if (v_isSharedCheck_3852_ == 0)
{
lean_object* v_unused_3853_; 
v_unused_3853_ = lean_ctor_get(v_a_3774_, 0);
lean_dec(v_unused_3853_);
v___x_3842_ = v_a_3774_;
v_isShared_3843_ = v_isSharedCheck_3852_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_cursor_3840_);
lean_dec(v_a_3774_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3852_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
lean_object* v___x_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3849_; 
v___x_3844_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3680_, v_cursor_3840_);
v___x_3845_ = lean_mk_empty_array_with_capacity(v___x_3779_);
v___x_3846_ = lean_array_push(v___x_3845_, v___x_3844_);
v___x_3847_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3843_ == 0)
{
lean_ctor_set_tag(v___x_3842_, 2);
lean_ctor_set(v___x_3842_, 1, v___x_3847_);
lean_ctor_set(v___x_3842_, 0, v___x_3846_);
v___x_3849_ = v___x_3842_;
goto v_reusejp_3848_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v___x_3846_);
lean_ctor_set(v_reuseFailAlloc_3851_, 1, v___x_3847_);
v___x_3849_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3848_;
}
v_reusejp_3848_:
{
lean_object* v___x_3850_; 
v___x_3850_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3680_, v_zipper_3838_, v___x_3849_);
return v___x_3850_;
}
}
}
else
{
lean_object* v_cursor_3854_; 
v_cursor_3854_ = lean_ctor_get(v_a_3774_, 1);
lean_inc_ref(v_cursor_3854_);
lean_dec(v_a_3774_);
v_zipper_3690_ = v_zipper_3838_;
v_cursor_3691_ = v_cursor_3854_;
goto v___jp_3689_;
}
}
}
else
{
uint8_t v___x_3855_; 
lean_dec(v_snd_3772_);
v___x_3855_ = lean_unbox(v_fst_3775_);
lean_dec(v_fst_3775_);
v___y_3728_ = v___x_3855_;
v___y_3729_ = v_a_3774_;
goto v___jp_3727_;
}
}
}
else
{
lean_object* v_a_3856_; 
v_a_3856_ = lean_ctor_get(v___x_3770_, 0);
lean_inc(v_a_3856_);
lean_dec_ref_known(v___x_3770_, 2);
return v_a_3856_;
}
}
v___jp_3857_:
{
if (lean_obj_tag(v_val_3860_) == 2)
{
lean_object* v___x_3862_; lean_object* v_after_3863_; lean_object* v_indent_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3883_; 
lean_dec_ref_known(v_val_3860_, 2);
lean_dec_ref(v_a_3858_);
lean_inc_ref(v_cursor_3861_);
v___x_3862_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3861_);
v_after_3863_ = lean_ctor_get(v___x_3862_, 0);
v_indent_3864_ = lean_ctor_get(v___x_3862_, 1);
v_isSharedCheck_3883_ = !lean_is_exclusive(v___x_3862_);
if (v_isSharedCheck_3883_ == 0)
{
v___x_3866_ = v___x_3862_;
v_isShared_3867_ = v_isSharedCheck_3883_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_indent_3864_);
lean_inc(v_after_3863_);
lean_dec(v___x_3862_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3883_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v_pos_3868_; lean_object* v_stop_3869_; uint8_t v___x_3870_; 
v_pos_3868_ = lean_ctor_get(v_after_3863_, 0);
lean_inc(v_pos_3868_);
v_stop_3869_ = lean_ctor_get(v_after_3863_, 1);
lean_inc(v_stop_3869_);
lean_dec_ref(v_after_3863_);
v___x_3870_ = lean_nat_dec_le(v_stop_3869_, v_pos_3868_);
lean_dec(v_pos_3868_);
lean_dec(v_stop_3869_);
if (v___x_3870_ == 0)
{
lean_object* v___x_3871_; uint8_t v___x_3872_; 
v___x_3871_ = lean_unsigned_to_nat(4u);
v___x_3872_ = lean_nat_dec_le(v___x_3871_, v_indent_3864_);
lean_dec(v_indent_3864_);
if (v___x_3872_ == 0)
{
lean_object* v___x_3873_; lean_object* v___x_3875_; 
v___x_3873_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3680_, v_zipper_3859_);
lean_inc_ref(v_cursor_3861_);
if (v_isShared_3867_ == 0)
{
lean_ctor_set(v___x_3866_, 1, v_cursor_3861_);
lean_ctor_set(v___x_3866_, 0, v___x_3873_);
v___x_3875_ = v___x_3866_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3876_; 
v_reuseFailAlloc_3876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3876_, 0, v___x_3873_);
lean_ctor_set(v_reuseFailAlloc_3876_, 1, v_cursor_3861_);
v___x_3875_ = v_reuseFailAlloc_3876_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
v_a_3767_ = v___x_3875_;
v_cursor_3768_ = v_cursor_3861_;
goto v___jp_3766_;
}
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; 
lean_del_object(v___x_3866_);
v___x_3877_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3680_, v_cursor_3861_);
v___x_3878_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(v_zipper_3859_, v___x_3877_);
v___x_3879_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3878_);
return v___x_3879_;
}
}
else
{
lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
lean_del_object(v___x_3866_);
lean_dec(v_indent_3864_);
v___x_3880_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3680_, v_cursor_3861_);
v___x_3881_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(v_zipper_3859_, v___x_3880_);
v___x_3882_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v___x_3881_);
return v___x_3882_;
}
}
}
else
{
lean_dec_ref(v_val_3860_);
lean_dec_ref(v_zipper_3859_);
v_a_3767_ = v_a_3858_;
v_cursor_3768_ = v_cursor_3861_;
goto v___jp_3766_;
}
}
v___jp_3884_:
{
if (lean_obj_tag(v_openLeaf_x3f_3887_) == 1)
{
lean_object* v_val_3889_; 
v_val_3889_ = lean_ctor_get(v_openLeaf_x3f_3887_, 0);
lean_inc(v_val_3889_);
lean_dec_ref_known(v_openLeaf_x3f_3887_, 1);
v_a_3858_ = v_a_3885_;
v_zipper_3859_ = v_zipper_3886_;
v_val_3860_ = v_val_3889_;
v_cursor_3861_ = v_cursor_3888_;
goto v___jp_3857_;
}
else
{
lean_dec(v_openLeaf_x3f_3887_);
lean_dec_ref(v_zipper_3886_);
v_a_3767_ = v_a_3885_;
v_cursor_3768_ = v_cursor_3888_;
goto v___jp_3766_;
}
}
v___jp_3890_:
{
if (lean_obj_tag(v_val_3893_) == 3)
{
uint8_t v_kind_3895_; uint8_t v___x_3896_; 
lean_dec_ref(v_a_3891_);
v_kind_3895_ = lean_ctor_get_uint8(v_val_3893_, sizeof(void*)*1);
lean_dec_ref_known(v_val_3893_, 1);
v___x_3896_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_kind_3895_);
if (v___x_3896_ == 0)
{
lean_object* v___x_3897_; lean_object* v_source_3898_; uint8_t v___x_3899_; 
lean_inc_ref(v_cursor_3894_);
v___x_3897_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3680_, v_cursor_3894_);
v_source_3898_ = lean_ctor_get(v___x_3897_, 0);
v___x_3899_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3680_, v_kind_3895_, v_source_3898_);
if (v___x_3899_ == 0)
{
uint8_t v___x_3900_; 
v___x_3900_ = l_Lean_Markdown_Cursor_isBlank(v_s_3680_, v_cursor_3894_);
if (v___x_3900_ == 0)
{
lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3901_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3892_, v___x_3897_);
v___x_3902_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3901_);
return v___x_3902_;
}
else
{
lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3903_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3892_, v___x_3897_);
v___x_3904_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3680_, v___x_3903_);
return v___x_3904_;
}
}
else
{
lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; 
lean_dec_ref(v_cursor_3894_);
v___x_3905_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3892_, v___x_3897_);
v___x_3906_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3680_, v___x_3905_);
v___x_3907_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3906_);
return v___x_3907_;
}
}
else
{
uint8_t v___x_3908_; 
lean_inc_ref(v_cursor_3894_);
v___x_3908_ = l_Lean_Markdown_Cursor_isBlank(v_s_3680_, v_cursor_3894_);
if (v___x_3908_ == 0)
{
lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; 
v___x_3909_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3680_, v_cursor_3894_);
v___x_3910_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3892_, v___x_3909_);
v___x_3911_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3910_);
return v___x_3911_;
}
else
{
lean_object* v___x_3912_; lean_object* v_openLeaf_x3f_3913_; lean_object* v___x_3914_; 
v___x_3912_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3680_, v_zipper_3892_);
v_openLeaf_x3f_3913_ = lean_ctor_get(v___x_3912_, 2);
lean_inc(v_openLeaf_x3f_3913_);
lean_inc_ref(v_cursor_3894_);
lean_inc_ref(v___x_3912_);
v___x_3914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3914_, 0, v___x_3912_);
lean_ctor_set(v___x_3914_, 1, v_cursor_3894_);
v_a_3885_ = v___x_3914_;
v_zipper_3886_ = v___x_3912_;
v_openLeaf_x3f_3887_ = v_openLeaf_x3f_3913_;
v_cursor_3888_ = v_cursor_3894_;
goto v___jp_3884_;
}
}
}
else
{
v_a_3858_ = v_a_3891_;
v_zipper_3859_ = v_zipper_3892_;
v_val_3860_ = v_val_3893_;
v_cursor_3861_ = v_cursor_3894_;
goto v___jp_3857_;
}
}
v___jp_3915_:
{
lean_object* v___x_3919_; lean_object* v_openLeaf_x3f_3920_; lean_object* v___x_3921_; 
v___x_3919_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_3918_, v_s_3680_, v_zipper_3916_);
lean_dec(v_matched_3918_);
v_openLeaf_x3f_3920_ = lean_ctor_get(v___x_3919_, 2);
lean_inc_ref(v_cursor_3917_);
lean_inc_ref(v___x_3919_);
v___x_3921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3921_, 0, v___x_3919_);
lean_ctor_set(v___x_3921_, 1, v_cursor_3917_);
if (lean_obj_tag(v_openLeaf_x3f_3920_) == 1)
{
lean_object* v_val_3922_; 
v_val_3922_ = lean_ctor_get(v_openLeaf_x3f_3920_, 0);
if (lean_obj_tag(v_val_3922_) == 1)
{
lean_object* v_info_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
lean_dec_ref_known(v___x_3921_, 2);
v_info_3923_ = lean_ctor_get(v_val_3922_, 0);
lean_inc_ref(v_cursor_3917_);
v___x_3924_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3917_);
v___x_3925_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_3680_, v___x_3924_, v_info_3923_);
if (lean_obj_tag(v___x_3925_) == 0)
{
lean_object* v_openIndent_3926_; lean_object* v___x_3927_; lean_object* v_fst_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v_openIndent_3926_ = lean_ctor_get(v_info_3923_, 1);
lean_inc(v_openIndent_3926_);
v___x_3927_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_3680_, v_cursor_3917_, v_openIndent_3926_);
v_fst_3928_ = lean_ctor_get(v___x_3927_, 0);
lean_inc(v_fst_3928_);
lean_dec_ref(v___x_3927_);
v___x_3929_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3680_, v_fst_3928_);
v___x_3930_ = l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(v___x_3919_, v___x_3929_);
v___x_3931_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3930_);
return v___x_3931_;
}
else
{
lean_object* v_val_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
lean_dec_ref(v_cursor_3917_);
v_val_3932_ = lean_ctor_get(v___x_3925_, 0);
lean_inc(v_val_3932_);
lean_dec_ref_known(v___x_3925_, 1);
v___x_3933_ = l_Lean_Markdown_BlockZipper_closeFencedCode(v_s_3680_, v___x_3919_, v_val_3932_);
v___x_3934_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3933_);
return v___x_3934_;
}
}
else
{
lean_inc(v_val_3922_);
v_a_3891_ = v___x_3921_;
v_zipper_3892_ = v___x_3919_;
v_val_3893_ = v_val_3922_;
v_cursor_3894_ = v_cursor_3917_;
goto v___jp_3890_;
}
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3920_) == 1)
{
lean_object* v_val_3935_; 
v_val_3935_ = lean_ctor_get(v_openLeaf_x3f_3920_, 0);
lean_inc(v_val_3935_);
v_a_3891_ = v___x_3921_;
v_zipper_3892_ = v___x_3919_;
v_val_3893_ = v_val_3935_;
v_cursor_3894_ = v_cursor_3917_;
goto v___jp_3890_;
}
else
{
lean_inc(v_openLeaf_x3f_3920_);
v_a_3885_ = v___x_3921_;
v_zipper_3886_ = v___x_3919_;
v_openLeaf_x3f_3887_ = v_openLeaf_x3f_3920_;
v_cursor_3888_ = v_cursor_3917_;
goto v___jp_3884_;
}
}
}
v___jp_3936_:
{
lean_object* v___x_3942_; uint8_t v___x_3943_; 
v___x_3942_ = lean_array_get_size(v_spine_3938_);
lean_dec_ref(v_spine_3938_);
v___x_3943_ = lean_nat_dec_lt(v_matched_3941_, v___x_3942_);
if (v___x_3943_ == 0)
{
lean_dec(v_openLeaf_x3f_3939_);
v_zipper_3916_ = v_zipper_3937_;
v_cursor_3917_ = v_cursor_3940_;
v_matched_3918_ = v_matched_3941_;
goto v___jp_3915_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3939_) == 1)
{
lean_object* v_val_3944_; 
v_val_3944_ = lean_ctor_get(v_openLeaf_x3f_3939_, 0);
lean_inc(v_val_3944_);
lean_dec_ref_known(v_openLeaf_x3f_3939_, 1);
if (lean_obj_tag(v_val_3944_) == 0)
{
lean_object* v___x_3945_; uint8_t v___x_3946_; 
lean_dec_ref_known(v_val_3944_, 1);
lean_inc_ref(v_cursor_3940_);
v___x_3945_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3940_);
v___x_3946_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_3680_, v___x_3945_);
if (v___x_3946_ == 0)
{
lean_object* v_pos_3947_; lean_object* v_stop_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; 
lean_dec(v_matched_3941_);
v_pos_3947_ = lean_ctor_get(v_cursor_3940_, 0);
lean_inc(v_pos_3947_);
v_stop_3948_ = lean_ctor_get(v_cursor_3940_, 1);
lean_inc(v_stop_3948_);
lean_dec_ref(v_cursor_3940_);
v___x_3949_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3947_, v_stop_3948_);
v___x_3950_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3937_, v___x_3949_);
return v___x_3950_;
}
else
{
v_zipper_3916_ = v_zipper_3937_;
v_cursor_3917_ = v_cursor_3940_;
v_matched_3918_ = v_matched_3941_;
goto v___jp_3915_;
}
}
else
{
lean_dec(v_val_3944_);
v_zipper_3916_ = v_zipper_3937_;
v_cursor_3917_ = v_cursor_3940_;
v_matched_3918_ = v_matched_3941_;
goto v___jp_3915_;
}
}
else
{
lean_dec(v_openLeaf_x3f_3939_);
v_zipper_3916_ = v_zipper_3937_;
v_cursor_3917_ = v_cursor_3940_;
v_matched_3918_ = v_matched_3941_;
goto v___jp_3915_;
}
}
}
v_resetjp_3953_:
{
lean_object* v___x_3956_; uint8_t v___x_3957_; lean_object* v___x_3958_; lean_object* v_init_3960_; 
v___x_3956_ = lean_unsigned_to_nat(0u);
v___x_3957_ = 0;
v___x_3958_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3958_, 0, v_startInclusive_3951_);
lean_ctor_set(v___x_3958_, 1, v_endExclusive_3952_);
lean_ctor_set(v___x_3958_, 2, v___x_3956_);
lean_ctor_set_uint8(v___x_3958_, sizeof(void*)*3, v___x_3957_);
if (v_isShared_3955_ == 0)
{
lean_ctor_set(v___x_3954_, 1, v___x_3958_);
lean_ctor_set(v___x_3954_, 0, v_z_3681_);
v_init_3960_ = v___x_3954_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_4020_; 
v_reuseFailAlloc_4020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4020_, 0, v_z_3681_);
lean_ctor_set(v_reuseFailAlloc_4020_, 1, v___x_3958_);
v_init_3960_ = v_reuseFailAlloc_4020_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; 
v___x_3961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3961_, 0, v_init_3960_);
lean_ctor_set(v___x_3961_, 1, v___x_3956_);
v___x_3962_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(v_s_3680_, v___x_3961_);
if (lean_obj_tag(v___x_3962_) == 0)
{
lean_object* v_a_3963_; lean_object* v_toLineState_3964_; lean_object* v_zipper_3965_; lean_object* v_matched_3966_; lean_object* v_cursor_3967_; lean_object* v_document_3968_; lean_object* v_spine_3969_; lean_object* v_openLeaf_x3f_3970_; lean_object* v_blankLineFloor_x3f_3971_; lean_object* v___x_3972_; uint8_t v___x_3973_; 
v_a_3963_ = lean_ctor_get(v___x_3962_, 1);
lean_inc(v_a_3963_);
lean_dec_ref_known(v___x_3962_, 2);
v_toLineState_3964_ = lean_ctor_get(v_a_3963_, 0);
lean_inc_ref(v_toLineState_3964_);
v_zipper_3965_ = lean_ctor_get(v_toLineState_3964_, 0);
lean_inc_ref(v_zipper_3965_);
v_matched_3966_ = lean_ctor_get(v_a_3963_, 1);
lean_inc(v_matched_3966_);
lean_dec(v_a_3963_);
v_cursor_3967_ = lean_ctor_get(v_toLineState_3964_, 1);
lean_inc_ref(v_cursor_3967_);
lean_dec_ref(v_toLineState_3964_);
v_document_3968_ = lean_ctor_get(v_zipper_3965_, 0);
v_spine_3969_ = lean_ctor_get(v_zipper_3965_, 1);
lean_inc_ref(v_spine_3969_);
v_openLeaf_x3f_3970_ = lean_ctor_get(v_zipper_3965_, 2);
v_blankLineFloor_x3f_3971_ = lean_ctor_get(v_zipper_3965_, 3);
v___x_3972_ = lean_array_get_size(v_spine_3969_);
v___x_3973_ = lean_nat_dec_eq(v___x_3972_, v_matched_3966_);
if (v___x_3973_ == 0)
{
lean_inc(v_openLeaf_x3f_3970_);
v_zipper_3937_ = v_zipper_3965_;
v_spine_3938_ = v_spine_3969_;
v_openLeaf_x3f_3939_ = v_openLeaf_x3f_3970_;
v_cursor_3940_ = v_cursor_3967_;
v_matched_3941_ = v_matched_3966_;
goto v___jp_3936_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3970_) == 1)
{
lean_object* v_val_3974_; 
v_val_3974_ = lean_ctor_get(v_openLeaf_x3f_3970_, 0);
lean_inc(v_val_3974_);
if (lean_obj_tag(v_val_3974_) == 0)
{
lean_object* v_lines_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_4018_; 
v_lines_3975_ = lean_ctor_get(v_val_3974_, 0);
v_isSharedCheck_4018_ = !lean_is_exclusive(v_val_3974_);
if (v_isSharedCheck_4018_ == 0)
{
v___x_3977_ = v_val_3974_;
v_isShared_3978_ = v_isSharedCheck_4018_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_lines_3975_);
lean_dec(v_val_3974_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_4018_;
goto v_resetjp_3976_;
}
v_resetjp_3976_:
{
lean_object* v___x_3979_; lean_object* v___x_3980_; 
lean_inc_ref(v_cursor_3967_);
v___x_3979_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3680_, v_cursor_3967_);
v___x_3980_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_3680_, v___x_3979_);
if (lean_obj_tag(v___x_3980_) == 1)
{
lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_4013_; 
lean_inc(v_blankLineFloor_x3f_3971_);
lean_inc_ref(v_document_3968_);
lean_dec(v_matched_3966_);
v_isSharedCheck_4013_ = !lean_is_exclusive(v_zipper_3965_);
if (v_isSharedCheck_4013_ == 0)
{
lean_object* v_unused_4014_; lean_object* v_unused_4015_; lean_object* v_unused_4016_; lean_object* v_unused_4017_; 
v_unused_4014_ = lean_ctor_get(v_zipper_3965_, 3);
lean_dec(v_unused_4014_);
v_unused_4015_ = lean_ctor_get(v_zipper_3965_, 2);
lean_dec(v_unused_4015_);
v_unused_4016_ = lean_ctor_get(v_zipper_3965_, 1);
lean_dec(v_unused_4016_);
v_unused_4017_ = lean_ctor_get(v_zipper_3965_, 0);
lean_dec(v_unused_4017_);
v___x_3982_ = v_zipper_3965_;
v_isShared_3983_ = v_isSharedCheck_4013_;
goto v_resetjp_3981_;
}
else
{
lean_dec(v_zipper_3965_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_4013_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
lean_object* v_val_3984_; lean_object* v_fst_3985_; lean_object* v_snd_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v_fst_3989_; lean_object* v_snd_3990_; lean_object* v_pos_3991_; lean_object* v_stop_3992_; lean_object* v___x_3993_; lean_object* v___y_3995_; lean_object* v___x_4004_; lean_object* v___x_4006_; 
v_val_3984_ = lean_ctor_get(v___x_3980_, 0);
lean_inc(v_val_3984_);
lean_dec_ref_known(v___x_3980_, 1);
v_fst_3985_ = lean_ctor_get(v_val_3984_, 0);
lean_inc(v_fst_3985_);
v_snd_3986_ = lean_ctor_get(v_val_3984_, 1);
lean_inc(v_snd_3986_);
lean_dec(v_val_3984_);
v___x_3987_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3680_, v_lines_3975_);
v___x_3988_ = l_Lean_Markdown_extractRefDefs(v_s_3680_, v___x_3987_);
v_fst_3989_ = lean_ctor_get(v___x_3988_, 0);
lean_inc(v_fst_3989_);
v_snd_3990_ = lean_ctor_get(v___x_3988_, 1);
lean_inc(v_snd_3990_);
lean_dec_ref(v___x_3988_);
v_pos_3991_ = lean_ctor_get(v_cursor_3967_, 0);
lean_inc(v_pos_3991_);
v_stop_3992_ = lean_ctor_get(v_cursor_3967_, 1);
lean_inc(v_stop_3992_);
lean_dec_ref(v_cursor_3967_);
v___x_3993_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3991_, v_stop_3992_);
v___x_4004_ = lean_box(0);
if (v_isShared_3983_ == 0)
{
lean_ctor_set(v___x_3982_, 2, v___x_4004_);
v___x_4006_ = v___x_3982_;
goto v_reusejp_4005_;
}
else
{
lean_object* v_reuseFailAlloc_4012_; 
v_reuseFailAlloc_4012_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4012_, 0, v_document_3968_);
lean_ctor_set(v_reuseFailAlloc_4012_, 1, v_spine_3969_);
lean_ctor_set(v_reuseFailAlloc_4012_, 2, v___x_4004_);
lean_ctor_set(v_reuseFailAlloc_4012_, 3, v_blankLineFloor_x3f_3971_);
v___x_4006_ = v_reuseFailAlloc_4012_;
goto v_reusejp_4005_;
}
v___jp_3994_:
{
if (lean_obj_tag(v_snd_3990_) == 0)
{
lean_object* v___x_3996_; lean_object* v___x_3998_; 
lean_dec(v_snd_3986_);
lean_dec(v_fst_3985_);
v___x_3996_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_3993_);
if (v_isShared_3978_ == 0)
{
lean_ctor_set(v___x_3977_, 0, v___x_3996_);
v___x_3998_ = v___x_3977_;
goto v_reusejp_3997_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v___x_3996_);
v___x_3998_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3997_;
}
v_reusejp_3997_:
{
lean_object* v___x_3999_; 
v___x_3999_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3680_, v___y_3995_, v___x_3998_);
return v___x_3999_;
}
}
else
{
lean_object* v_val_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
lean_dec_ref(v___x_3993_);
lean_del_object(v___x_3977_);
v_val_4001_ = lean_ctor_get(v_snd_3990_, 0);
lean_inc(v_val_4001_);
lean_dec_ref_known(v_snd_3990_, 1);
v___x_4002_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_4002_, 0, v_fst_3985_);
lean_ctor_set(v___x_4002_, 1, v_val_4001_);
lean_ctor_set(v___x_4002_, 2, v_snd_3986_);
v___x_4003_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3680_, v___y_3995_, v___x_4002_);
return v___x_4003_;
}
}
v_reusejp_4005_:
{
lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_4007_ = lean_array_get_size(v_fst_3989_);
v___x_4008_ = lean_nat_dec_lt(v___x_3956_, v___x_4007_);
if (v___x_4008_ == 0)
{
lean_dec(v_fst_3989_);
v___y_3995_ = v___x_4006_;
goto v___jp_3994_;
}
else
{
size_t v___x_4009_; size_t v___x_4010_; lean_object* v___x_4011_; 
v___x_4009_ = ((size_t)0ULL);
v___x_4010_ = lean_usize_of_nat(v___x_4007_);
v___x_4011_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(v_s_3680_, v_fst_3989_, v___x_4009_, v___x_4010_, v___x_4006_);
lean_dec(v_fst_3989_);
v___y_3995_ = v___x_4011_;
goto v___jp_3994_;
}
}
}
}
else
{
lean_inc_ref(v_openLeaf_x3f_3970_);
lean_dec(v___x_3980_);
lean_del_object(v___x_3977_);
lean_dec_ref(v_lines_3975_);
v_zipper_3937_ = v_zipper_3965_;
v_spine_3938_ = v_spine_3969_;
v_openLeaf_x3f_3939_ = v_openLeaf_x3f_3970_;
v_cursor_3940_ = v_cursor_3967_;
v_matched_3941_ = v_matched_3966_;
goto v___jp_3936_;
}
}
}
else
{
lean_inc_ref(v_openLeaf_x3f_3970_);
lean_dec(v_val_3974_);
v_zipper_3937_ = v_zipper_3965_;
v_spine_3938_ = v_spine_3969_;
v_openLeaf_x3f_3939_ = v_openLeaf_x3f_3970_;
v_cursor_3940_ = v_cursor_3967_;
v_matched_3941_ = v_matched_3966_;
goto v___jp_3936_;
}
}
else
{
lean_inc(v_openLeaf_x3f_3970_);
v_zipper_3937_ = v_zipper_3965_;
v_spine_3938_ = v_spine_3969_;
v_openLeaf_x3f_3939_ = v_openLeaf_x3f_3970_;
v_cursor_3940_ = v_cursor_3967_;
v_matched_3941_ = v_matched_3966_;
goto v___jp_3936_;
}
}
}
else
{
lean_object* v_a_4019_; 
v_a_4019_ = lean_ctor_get(v___x_3962_, 0);
lean_inc(v_a_4019_);
lean_dec_ref_known(v___x_3962_, 2);
return v_a_4019_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine___boxed(lean_object* v_s_4022_, lean_object* v_z_4023_, lean_object* v_line_4024_){
_start:
{
lean_object* v_res_4025_; 
v_res_4025_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(v_s_4022_, v_z_4023_, v_line_4024_);
lean_dec_ref(v_s_4022_);
return v_res_4025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(lean_object* v_s_4026_, lean_object* v_indent_4027_, lean_object* v_as_4028_, size_t v_sz_4029_, size_t v_i_4030_, lean_object* v_b_4031_){
_start:
{
uint8_t v___x_4032_; 
v___x_4032_ = lean_usize_dec_lt(v_i_4030_, v_sz_4029_);
if (v___x_4032_ == 0)
{
return v_b_4031_;
}
else
{
lean_object* v_a_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; size_t v___x_4036_; size_t v___x_4037_; 
v_a_4033_ = lean_array_uget_borrowed(v_as_4028_, v_i_4030_);
lean_inc(v_a_4033_);
v___x_4034_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(v_s_4026_, v_a_4033_, v_indent_4027_);
v___x_4035_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(v_s_4026_, v_b_4031_, v___x_4034_);
v___x_4036_ = ((size_t)1ULL);
v___x_4037_ = lean_usize_add(v_i_4030_, v___x_4036_);
v_i_4030_ = v___x_4037_;
v_b_4031_ = v___x_4035_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0___boxed(lean_object* v_s_4039_, lean_object* v_indent_4040_, lean_object* v_as_4041_, lean_object* v_sz_4042_, lean_object* v_i_4043_, lean_object* v_b_4044_){
_start:
{
size_t v_sz_boxed_4045_; size_t v_i_boxed_4046_; lean_object* v_res_4047_; 
v_sz_boxed_4045_ = lean_unbox_usize(v_sz_4042_);
lean_dec(v_sz_4042_);
v_i_boxed_4046_ = lean_unbox_usize(v_i_4043_);
lean_dec(v_i_4043_);
v_res_4047_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(v_s_4039_, v_indent_4040_, v_as_4041_, v_sz_boxed_4045_, v_i_boxed_4046_, v_b_4044_);
lean_dec_ref(v_as_4041_);
lean_dec(v_indent_4040_);
lean_dec_ref(v_s_4039_);
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(lean_object* v_s_4048_, lean_object* v_indent_4049_){
_start:
{
lean_object* v_startInclusive_4050_; lean_object* v_endExclusive_4051_; lean_object* v_z_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; size_t v_sz_4057_; size_t v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; 
v_startInclusive_4050_ = lean_ctor_get(v_s_4048_, 1);
v_endExclusive_4051_ = lean_ctor_get(v_s_4048_, 2);
v_z_4052_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_4053_ = lean_unsigned_to_nat(0u);
v___x_4054_ = lean_nat_sub(v_endExclusive_4051_, v_startInclusive_4050_);
v___x_4055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4055_, 0, v___x_4053_);
lean_ctor_set(v___x_4055_, 1, v___x_4054_);
v___x_4056_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(v_s_4048_, v___x_4055_);
v_sz_4057_ = lean_array_size(v___x_4056_);
v___x_4058_ = ((size_t)0ULL);
v___x_4059_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(v_s_4048_, v_indent_4049_, v___x_4056_, v_sz_4057_, v___x_4058_, v_z_4052_);
lean_dec_ref(v___x_4056_);
v___x_4060_ = l_Lean_Markdown_BlockZipper_finalize(v_s_4048_, v___x_4059_);
return v___x_4060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw___boxed(lean_object* v_s_4061_, lean_object* v_indent_4062_){
_start:
{
lean_object* v_res_4063_; 
v_res_4063_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(v_s_4061_, v_indent_4062_);
lean_dec(v_indent_4062_);
lean_dec_ref(v_s_4061_);
return v_res_4063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(lean_object* v_snd_4064_, lean_object* v_____r_4065_, lean_object* v_out_4066_){
_start:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4067_ = lean_unsigned_to_nat(1u);
v___x_4068_ = lean_nat_add(v_snd_4064_, v___x_4067_);
v___x_4069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4069_, 0, v_out_4066_);
lean_ctor_set(v___x_4069_, 1, v___x_4068_);
v___x_4070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4070_, 0, v___x_4069_);
return v___x_4070_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0___boxed(lean_object* v_snd_4071_, lean_object* v_____r_4072_, lean_object* v_out_4073_){
_start:
{
lean_object* v_res_4074_; 
v_res_4074_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4071_, v_____r_4072_, v_out_4073_);
lean_dec(v_snd_4071_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(lean_object* v_blocks_4080_, lean_object* v_s_4081_, lean_object* v_a_4082_){
_start:
{
lean_object* v___y_4084_; lean_object* v_fst_4088_; lean_object* v_snd_4089_; lean_object* v___x_4091_; uint8_t v_isShared_4092_; uint8_t v_isSharedCheck_4160_; 
v_fst_4088_ = lean_ctor_get(v_a_4082_, 0);
v_snd_4089_ = lean_ctor_get(v_a_4082_, 1);
v_isSharedCheck_4160_ = !lean_is_exclusive(v_a_4082_);
if (v_isSharedCheck_4160_ == 0)
{
v___x_4091_ = v_a_4082_;
v_isShared_4092_ = v_isSharedCheck_4160_;
goto v_resetjp_4090_;
}
else
{
lean_inc(v_snd_4089_);
lean_inc(v_fst_4088_);
lean_dec(v_a_4082_);
v___x_4091_ = lean_box(0);
v_isShared_4092_ = v_isSharedCheck_4160_;
goto v_resetjp_4090_;
}
v___jp_4083_:
{
if (lean_obj_tag(v___y_4084_) == 0)
{
lean_object* v_a_4085_; 
v_a_4085_ = lean_ctor_get(v___y_4084_, 0);
lean_inc(v_a_4085_);
lean_dec_ref_known(v___y_4084_, 1);
return v_a_4085_;
}
else
{
lean_object* v_a_4086_; 
v_a_4086_ = lean_ctor_get(v___y_4084_, 0);
lean_inc(v_a_4086_);
lean_dec_ref_known(v___y_4084_, 1);
v_a_4082_ = v_a_4086_;
goto _start;
}
}
v_resetjp_4090_:
{
lean_object* v___x_4093_; uint8_t v___x_4094_; 
v___x_4093_ = lean_array_get_size(v_blocks_4080_);
v___x_4094_ = lean_nat_dec_lt(v_snd_4089_, v___x_4093_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4096_; 
if (v_isShared_4092_ == 0)
{
v___x_4096_ = v___x_4091_;
goto v_reusejp_4095_;
}
else
{
lean_object* v_reuseFailAlloc_4097_; 
v_reuseFailAlloc_4097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4097_, 0, v_fst_4088_);
lean_ctor_set(v_reuseFailAlloc_4097_, 1, v_snd_4089_);
v___x_4096_ = v_reuseFailAlloc_4097_;
goto v_reusejp_4095_;
}
v_reusejp_4095_:
{
return v___x_4096_;
}
}
else
{
lean_object* v___x_4098_; 
lean_del_object(v___x_4091_);
v___x_4098_ = lean_array_fget(v_blocks_4080_, v_snd_4089_);
switch(lean_obj_tag(v___x_4098_))
{
case 0:
{
lean_object* v_content_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4116_; 
v_content_4099_ = lean_ctor_get(v___x_4098_, 0);
v_isSharedCheck_4116_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4116_ == 0)
{
v___x_4101_ = v___x_4098_;
v_isShared_4102_ = v_isSharedCheck_4116_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_content_4099_);
lean_dec(v___x_4098_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4116_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v___x_4103_; lean_object* v_fst_4104_; lean_object* v_snd_4105_; lean_object* v___x_4106_; 
v___x_4103_ = l_Lean_Markdown_extractRefDefs(v_s_4081_, v_content_4099_);
v_fst_4104_ = lean_ctor_get(v___x_4103_, 0);
lean_inc(v_fst_4104_);
v_snd_4105_ = lean_ctor_get(v___x_4103_, 1);
lean_inc(v_snd_4105_);
lean_dec_ref(v___x_4103_);
v___x_4106_ = l_Array_append___redArg(v_fst_4088_, v_fst_4104_);
lean_dec(v_fst_4104_);
if (lean_obj_tag(v_snd_4105_) == 1)
{
lean_object* v_val_4107_; lean_object* v___x_4109_; 
v_val_4107_ = lean_ctor_get(v_snd_4105_, 0);
lean_inc(v_val_4107_);
lean_dec_ref_known(v_snd_4105_, 1);
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 0, v_val_4107_);
v___x_4109_ = v___x_4101_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v_val_4107_);
v___x_4109_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4110_ = lean_array_push(v___x_4106_, v___x_4109_);
v___x_4111_ = lean_box(0);
v___x_4112_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4111_, v___x_4110_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4112_;
goto v___jp_4083_;
}
}
else
{
lean_object* v___x_4114_; lean_object* v___x_4115_; 
lean_dec(v_snd_4105_);
lean_del_object(v___x_4101_);
v___x_4114_ = lean_box(0);
v___x_4115_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4114_, v___x_4106_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4115_;
goto v___jp_4083_;
}
}
}
case 6:
{
lean_object* v_markers_4117_; lean_object* v_children_4118_; lean_object* v___x_4120_; uint8_t v_isShared_4121_; uint8_t v_isSharedCheck_4129_; 
v_markers_4117_ = lean_ctor_get(v___x_4098_, 0);
v_children_4118_ = lean_ctor_get(v___x_4098_, 1);
v_isSharedCheck_4129_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4129_ == 0)
{
v___x_4120_ = v___x_4098_;
v_isShared_4121_ = v_isSharedCheck_4129_;
goto v_resetjp_4119_;
}
else
{
lean_inc(v_children_4118_);
lean_inc(v_markers_4117_);
lean_dec(v___x_4098_);
v___x_4120_ = lean_box(0);
v_isShared_4121_ = v_isSharedCheck_4129_;
goto v_resetjp_4119_;
}
v_resetjp_4119_:
{
lean_object* v___x_4122_; lean_object* v___x_4124_; 
v___x_4122_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4081_, v_children_4118_);
lean_dec_ref(v_children_4118_);
if (v_isShared_4121_ == 0)
{
lean_ctor_set(v___x_4120_, 1, v___x_4122_);
v___x_4124_ = v___x_4120_;
goto v_reusejp_4123_;
}
else
{
lean_object* v_reuseFailAlloc_4128_; 
v_reuseFailAlloc_4128_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4128_, 0, v_markers_4117_);
lean_ctor_set(v_reuseFailAlloc_4128_, 1, v___x_4122_);
v___x_4124_ = v_reuseFailAlloc_4128_;
goto v_reusejp_4123_;
}
v_reusejp_4123_:
{
lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
v___x_4125_ = lean_array_push(v_fst_4088_, v___x_4124_);
v___x_4126_ = lean_box(0);
v___x_4127_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4126_, v___x_4125_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4127_;
goto v___jp_4083_;
}
}
}
case 7:
{
lean_object* v_kind_4130_; uint8_t v_tight_4131_; lean_object* v_items_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4143_; 
v_kind_4130_ = lean_ctor_get(v___x_4098_, 0);
v_tight_4131_ = lean_ctor_get_uint8(v___x_4098_, sizeof(void*)*2);
v_items_4132_ = lean_ctor_get(v___x_4098_, 1);
v_isSharedCheck_4143_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4143_ == 0)
{
v___x_4134_ = v___x_4098_;
v_isShared_4135_ = v_isSharedCheck_4143_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_items_4132_);
lean_inc(v_kind_4130_);
lean_dec(v___x_4098_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4143_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4136_; lean_object* v___x_4138_; 
v___x_4136_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4081_, v_items_4132_);
lean_dec_ref(v_items_4132_);
if (v_isShared_4135_ == 0)
{
lean_ctor_set(v___x_4134_, 1, v___x_4136_);
v___x_4138_ = v___x_4134_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(7, 2, 1);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_kind_4130_);
lean_ctor_set(v_reuseFailAlloc_4142_, 1, v___x_4136_);
lean_ctor_set_uint8(v_reuseFailAlloc_4142_, sizeof(void*)*2, v_tight_4131_);
v___x_4138_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4139_ = lean_array_push(v_fst_4088_, v___x_4138_);
v___x_4140_ = lean_box(0);
v___x_4141_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4140_, v___x_4139_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4141_;
goto v___jp_4083_;
}
}
}
case 8:
{
lean_object* v_marker_4144_; lean_object* v_children_4145_; lean_object* v___x_4147_; uint8_t v_isShared_4148_; uint8_t v_isSharedCheck_4156_; 
v_marker_4144_ = lean_ctor_get(v___x_4098_, 0);
v_children_4145_ = lean_ctor_get(v___x_4098_, 1);
v_isSharedCheck_4156_ = !lean_is_exclusive(v___x_4098_);
if (v_isSharedCheck_4156_ == 0)
{
v___x_4147_ = v___x_4098_;
v_isShared_4148_ = v_isSharedCheck_4156_;
goto v_resetjp_4146_;
}
else
{
lean_inc(v_children_4145_);
lean_inc(v_marker_4144_);
lean_dec(v___x_4098_);
v___x_4147_ = lean_box(0);
v_isShared_4148_ = v_isSharedCheck_4156_;
goto v_resetjp_4146_;
}
v_resetjp_4146_:
{
lean_object* v___x_4149_; lean_object* v___x_4151_; 
v___x_4149_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4081_, v_children_4145_);
lean_dec_ref(v_children_4145_);
if (v_isShared_4148_ == 0)
{
lean_ctor_set(v___x_4147_, 1, v___x_4149_);
v___x_4151_ = v___x_4147_;
goto v_reusejp_4150_;
}
else
{
lean_object* v_reuseFailAlloc_4155_; 
v_reuseFailAlloc_4155_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4155_, 0, v_marker_4144_);
lean_ctor_set(v_reuseFailAlloc_4155_, 1, v___x_4149_);
v___x_4151_ = v_reuseFailAlloc_4155_;
goto v_reusejp_4150_;
}
v_reusejp_4150_:
{
lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4152_ = lean_array_push(v_fst_4088_, v___x_4151_);
v___x_4153_ = lean_box(0);
v___x_4154_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4153_, v___x_4152_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4154_;
goto v___jp_4083_;
}
}
}
default: 
{
lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; 
v___x_4157_ = lean_array_push(v_fst_4088_, v___x_4098_);
v___x_4158_ = lean_box(0);
v___x_4159_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4089_, v___x_4158_, v___x_4157_);
lean_dec(v_snd_4089_);
v___y_4084_ = v___x_4159_;
goto v___jp_4083_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(lean_object* v_s_4161_, lean_object* v_blocks_4162_){
_start:
{
lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v_fst_4165_; 
v___x_4163_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__1));
v___x_4164_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4162_, v_s_4161_, v___x_4163_);
v_fst_4165_ = lean_ctor_get(v___x_4164_, 0);
lean_inc(v_fst_4165_);
lean_dec_ref(v___x_4164_);
return v_fst_4165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___boxed(lean_object* v_s_4166_, lean_object* v_blocks_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4166_, v_blocks_4167_);
lean_dec_ref(v_blocks_4167_);
lean_dec_ref(v_s_4166_);
return v_res_4168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___boxed(lean_object* v_blocks_4169_, lean_object* v_s_4170_, lean_object* v_a_4171_){
_start:
{
lean_object* v_res_4172_; 
v_res_4172_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4169_, v_s_4170_, v_a_4171_);
lean_dec_ref(v_s_4170_);
lean_dec_ref(v_blocks_4169_);
return v_res_4172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0(lean_object* v_blocks_4173_, lean_object* v_s_4174_, lean_object* v_inst_4175_, lean_object* v_a_4176_){
_start:
{
lean_object* v___x_4177_; 
v___x_4177_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4173_, v_s_4174_, v_a_4176_);
return v___x_4177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___boxed(lean_object* v_blocks_4178_, lean_object* v_s_4179_, lean_object* v_inst_4180_, lean_object* v_a_4181_){
_start:
{
lean_object* v_res_4182_; 
v_res_4182_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0(v_blocks_4178_, v_s_4179_, v_inst_4180_, v_a_4181_);
lean_dec_ref(v_s_4179_);
lean_dec_ref(v_blocks_4178_);
return v_res_4182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_4183_, lean_object* v_x_4184_){
_start:
{
if (lean_obj_tag(v_x_4184_) == 0)
{
return v_x_4183_;
}
else
{
lean_object* v_key_4185_; lean_object* v_value_4186_; lean_object* v_tail_4187_; lean_object* v___x_4189_; uint8_t v_isShared_4190_; uint8_t v_isSharedCheck_4210_; 
v_key_4185_ = lean_ctor_get(v_x_4184_, 0);
v_value_4186_ = lean_ctor_get(v_x_4184_, 1);
v_tail_4187_ = lean_ctor_get(v_x_4184_, 2);
v_isSharedCheck_4210_ = !lean_is_exclusive(v_x_4184_);
if (v_isSharedCheck_4210_ == 0)
{
v___x_4189_ = v_x_4184_;
v_isShared_4190_ = v_isSharedCheck_4210_;
goto v_resetjp_4188_;
}
else
{
lean_inc(v_tail_4187_);
lean_inc(v_value_4186_);
lean_inc(v_key_4185_);
lean_dec(v_x_4184_);
v___x_4189_ = lean_box(0);
v_isShared_4190_ = v_isSharedCheck_4210_;
goto v_resetjp_4188_;
}
v_resetjp_4188_:
{
lean_object* v___x_4191_; uint64_t v___x_4192_; uint64_t v___x_4193_; uint64_t v___x_4194_; uint64_t v_fold_4195_; uint64_t v___x_4196_; uint64_t v___x_4197_; uint64_t v___x_4198_; size_t v___x_4199_; size_t v___x_4200_; size_t v___x_4201_; size_t v___x_4202_; size_t v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4206_; 
v___x_4191_ = lean_array_get_size(v_x_4183_);
v___x_4192_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_key_4185_);
v___x_4193_ = 32ULL;
v___x_4194_ = lean_uint64_shift_right(v___x_4192_, v___x_4193_);
v_fold_4195_ = lean_uint64_xor(v___x_4192_, v___x_4194_);
v___x_4196_ = 16ULL;
v___x_4197_ = lean_uint64_shift_right(v_fold_4195_, v___x_4196_);
v___x_4198_ = lean_uint64_xor(v_fold_4195_, v___x_4197_);
v___x_4199_ = lean_uint64_to_usize(v___x_4198_);
v___x_4200_ = lean_usize_of_nat(v___x_4191_);
v___x_4201_ = ((size_t)1ULL);
v___x_4202_ = lean_usize_sub(v___x_4200_, v___x_4201_);
v___x_4203_ = lean_usize_land(v___x_4199_, v___x_4202_);
v___x_4204_ = lean_array_uget_borrowed(v_x_4183_, v___x_4203_);
lean_inc(v___x_4204_);
if (v_isShared_4190_ == 0)
{
lean_ctor_set(v___x_4189_, 2, v___x_4204_);
v___x_4206_ = v___x_4189_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4209_; 
v_reuseFailAlloc_4209_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4209_, 0, v_key_4185_);
lean_ctor_set(v_reuseFailAlloc_4209_, 1, v_value_4186_);
lean_ctor_set(v_reuseFailAlloc_4209_, 2, v___x_4204_);
v___x_4206_ = v_reuseFailAlloc_4209_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
lean_object* v___x_4207_; 
v___x_4207_ = lean_array_uset(v_x_4183_, v___x_4203_, v___x_4206_);
v_x_4183_ = v___x_4207_;
v_x_4184_ = v_tail_4187_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(lean_object* v_i_4211_, lean_object* v_source_4212_, lean_object* v_target_4213_){
_start:
{
lean_object* v___x_4214_; uint8_t v___x_4215_; 
v___x_4214_ = lean_array_get_size(v_source_4212_);
v___x_4215_ = lean_nat_dec_lt(v_i_4211_, v___x_4214_);
if (v___x_4215_ == 0)
{
lean_dec_ref(v_source_4212_);
lean_dec(v_i_4211_);
return v_target_4213_;
}
else
{
lean_object* v_es_4216_; lean_object* v___x_4217_; lean_object* v_source_4218_; lean_object* v_target_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; 
v_es_4216_ = lean_array_fget(v_source_4212_, v_i_4211_);
v___x_4217_ = lean_box(0);
v_source_4218_ = lean_array_fset(v_source_4212_, v_i_4211_, v___x_4217_);
v_target_4219_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_4213_, v_es_4216_);
v___x_4220_ = lean_unsigned_to_nat(1u);
v___x_4221_ = lean_nat_add(v_i_4211_, v___x_4220_);
lean_dec(v_i_4211_);
v_i_4211_ = v___x_4221_;
v_source_4212_ = v_source_4218_;
v_target_4213_ = v_target_4219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(lean_object* v_data_4223_){
_start:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v_nbuckets_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; 
v___x_4224_ = lean_array_get_size(v_data_4223_);
v___x_4225_ = lean_unsigned_to_nat(2u);
v_nbuckets_4226_ = lean_nat_mul(v___x_4224_, v___x_4225_);
v___x_4227_ = lean_unsigned_to_nat(0u);
v___x_4228_ = lean_box(0);
v___x_4229_ = lean_mk_array(v_nbuckets_4226_, v___x_4228_);
v___x_4230_ = lean_array_propagate_mark(v_data_4223_, v___x_4229_);
v___x_4231_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(v___x_4227_, v_data_4223_, v___x_4230_);
return v___x_4231_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(lean_object* v_a_4232_, lean_object* v_x_4233_){
_start:
{
if (lean_obj_tag(v_x_4233_) == 0)
{
uint8_t v___x_4234_; 
v___x_4234_ = 0;
return v___x_4234_;
}
else
{
lean_object* v_key_4235_; lean_object* v_tail_4236_; uint8_t v___x_4237_; 
v_key_4235_ = lean_ctor_get(v_x_4233_, 0);
v_tail_4236_ = lean_ctor_get(v_x_4233_, 2);
v___x_4237_ = l_Lean_Markdown_instBEqLinkLabel_beq(v_key_4235_, v_a_4232_);
if (v___x_4237_ == 0)
{
v_x_4233_ = v_tail_4236_;
goto _start;
}
else
{
return v___x_4237_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_4239_, lean_object* v_x_4240_){
_start:
{
uint8_t v_res_4241_; lean_object* v_r_4242_; 
v_res_4241_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4239_, v_x_4240_);
lean_dec(v_x_4240_);
lean_dec_ref(v_a_4239_);
v_r_4242_ = lean_box(v_res_4241_);
return v_r_4242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(lean_object* v_m_4243_, lean_object* v_a_4244_, lean_object* v_b_4245_){
_start:
{
lean_object* v_size_4246_; lean_object* v_buckets_4247_; lean_object* v___x_4248_; uint64_t v___x_4249_; uint64_t v___x_4250_; uint64_t v___x_4251_; uint64_t v_fold_4252_; uint64_t v___x_4253_; uint64_t v___x_4254_; uint64_t v___x_4255_; size_t v___x_4256_; size_t v___x_4257_; size_t v___x_4258_; size_t v___x_4259_; size_t v___x_4260_; lean_object* v_bkt_4261_; uint8_t v___x_4262_; 
v_size_4246_ = lean_ctor_get(v_m_4243_, 0);
v_buckets_4247_ = lean_ctor_get(v_m_4243_, 1);
v___x_4248_ = lean_array_get_size(v_buckets_4247_);
v___x_4249_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_a_4244_);
v___x_4250_ = 32ULL;
v___x_4251_ = lean_uint64_shift_right(v___x_4249_, v___x_4250_);
v_fold_4252_ = lean_uint64_xor(v___x_4249_, v___x_4251_);
v___x_4253_ = 16ULL;
v___x_4254_ = lean_uint64_shift_right(v_fold_4252_, v___x_4253_);
v___x_4255_ = lean_uint64_xor(v_fold_4252_, v___x_4254_);
v___x_4256_ = lean_uint64_to_usize(v___x_4255_);
v___x_4257_ = lean_usize_of_nat(v___x_4248_);
v___x_4258_ = ((size_t)1ULL);
v___x_4259_ = lean_usize_sub(v___x_4257_, v___x_4258_);
v___x_4260_ = lean_usize_land(v___x_4256_, v___x_4259_);
v_bkt_4261_ = lean_array_uget_borrowed(v_buckets_4247_, v___x_4260_);
v___x_4262_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4244_, v_bkt_4261_);
if (v___x_4262_ == 0)
{
lean_object* v___x_4264_; uint8_t v_isShared_4265_; uint8_t v_isSharedCheck_4283_; 
lean_inc_ref(v_buckets_4247_);
lean_inc(v_size_4246_);
v_isSharedCheck_4283_ = !lean_is_exclusive(v_m_4243_);
if (v_isSharedCheck_4283_ == 0)
{
lean_object* v_unused_4284_; lean_object* v_unused_4285_; 
v_unused_4284_ = lean_ctor_get(v_m_4243_, 1);
lean_dec(v_unused_4284_);
v_unused_4285_ = lean_ctor_get(v_m_4243_, 0);
lean_dec(v_unused_4285_);
v___x_4264_ = v_m_4243_;
v_isShared_4265_ = v_isSharedCheck_4283_;
goto v_resetjp_4263_;
}
else
{
lean_dec(v_m_4243_);
v___x_4264_ = lean_box(0);
v_isShared_4265_ = v_isSharedCheck_4283_;
goto v_resetjp_4263_;
}
v_resetjp_4263_:
{
lean_object* v___x_4266_; lean_object* v_size_x27_4267_; lean_object* v___x_4268_; lean_object* v_buckets_x27_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; uint8_t v___x_4275_; 
v___x_4266_ = lean_unsigned_to_nat(1u);
v_size_x27_4267_ = lean_nat_add(v_size_4246_, v___x_4266_);
lean_dec(v_size_4246_);
lean_inc(v_bkt_4261_);
v___x_4268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4268_, 0, v_a_4244_);
lean_ctor_set(v___x_4268_, 1, v_b_4245_);
lean_ctor_set(v___x_4268_, 2, v_bkt_4261_);
v_buckets_x27_4269_ = lean_array_uset(v_buckets_4247_, v___x_4260_, v___x_4268_);
v___x_4270_ = lean_unsigned_to_nat(4u);
v___x_4271_ = lean_nat_mul(v_size_x27_4267_, v___x_4270_);
v___x_4272_ = lean_unsigned_to_nat(3u);
v___x_4273_ = lean_nat_div(v___x_4271_, v___x_4272_);
lean_dec(v___x_4271_);
v___x_4274_ = lean_array_get_size(v_buckets_x27_4269_);
v___x_4275_ = lean_nat_dec_le(v___x_4273_, v___x_4274_);
lean_dec(v___x_4273_);
if (v___x_4275_ == 0)
{
lean_object* v_val_4276_; lean_object* v___x_4278_; 
v_val_4276_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_buckets_x27_4269_);
if (v_isShared_4265_ == 0)
{
lean_ctor_set(v___x_4264_, 1, v_val_4276_);
lean_ctor_set(v___x_4264_, 0, v_size_x27_4267_);
v___x_4278_ = v___x_4264_;
goto v_reusejp_4277_;
}
else
{
lean_object* v_reuseFailAlloc_4279_; 
v_reuseFailAlloc_4279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4279_, 0, v_size_x27_4267_);
lean_ctor_set(v_reuseFailAlloc_4279_, 1, v_val_4276_);
v___x_4278_ = v_reuseFailAlloc_4279_;
goto v_reusejp_4277_;
}
v_reusejp_4277_:
{
return v___x_4278_;
}
}
else
{
lean_object* v___x_4281_; 
if (v_isShared_4265_ == 0)
{
lean_ctor_set(v___x_4264_, 1, v_buckets_x27_4269_);
lean_ctor_set(v___x_4264_, 0, v_size_x27_4267_);
v___x_4281_ = v___x_4264_;
goto v_reusejp_4280_;
}
else
{
lean_object* v_reuseFailAlloc_4282_; 
v_reuseFailAlloc_4282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4282_, 0, v_size_x27_4267_);
lean_ctor_set(v_reuseFailAlloc_4282_, 1, v_buckets_x27_4269_);
v___x_4281_ = v_reuseFailAlloc_4282_;
goto v_reusejp_4280_;
}
v_reusejp_4280_:
{
return v___x_4281_;
}
}
}
}
else
{
lean_dec(v_b_4245_);
lean_dec_ref(v_a_4244_);
return v_m_4243_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(lean_object* v_s_4286_, lean_object* v_as_4287_, size_t v_i_4288_, size_t v_stop_4289_, lean_object* v_b_4290_, lean_object* v___y_4291_){
_start:
{
lean_object* v_fst_4293_; lean_object* v_snd_4294_; lean_object* v___y_4299_; uint8_t v___x_4302_; 
v___x_4302_ = lean_usize_dec_eq(v_i_4288_, v_stop_4289_);
if (v___x_4302_ == 0)
{
lean_object* v___x_4303_; 
v___x_4303_ = lean_array_uget(v_as_4287_, v_i_4288_);
switch(lean_obj_tag(v___x_4303_))
{
case 9:
{
lean_object* v_m_4304_; lean_object* v___x_4306_; uint8_t v_isShared_4307_; uint8_t v_isSharedCheck_4315_; 
v_m_4304_ = lean_ctor_get(v___x_4303_, 0);
v_isSharedCheck_4315_ = !lean_is_exclusive(v___x_4303_);
if (v_isSharedCheck_4315_ == 0)
{
v___x_4306_ = v___x_4303_;
v_isShared_4307_ = v_isSharedCheck_4315_;
goto v_resetjp_4305_;
}
else
{
lean_inc(v_m_4304_);
lean_dec(v___x_4303_);
v___x_4306_ = lean_box(0);
v_isShared_4307_ = v_isSharedCheck_4315_;
goto v_resetjp_4305_;
}
v_resetjp_4305_:
{
lean_object* v_label_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4312_; 
v_label_4308_ = lean_ctor_get(v_m_4304_, 1);
v___x_4309_ = lean_box(0);
v___x_4310_ = l_Lean_Markdown_normalizeLabel(v_s_4286_, v_label_4308_);
if (v_isShared_4307_ == 0)
{
lean_ctor_set_tag(v___x_4306_, 0);
v___x_4312_ = v___x_4306_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v_m_4304_);
v___x_4312_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
lean_object* v___x_4313_; 
v___x_4313_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v___y_4291_, v___x_4310_, v___x_4312_);
v_fst_4293_ = v___x_4309_;
v_snd_4294_ = v___x_4313_;
goto v___jp_4292_;
}
}
}
case 6:
{
lean_object* v_children_4316_; lean_object* v___x_4317_; 
v_children_4316_ = lean_ctor_get(v___x_4303_, 1);
lean_inc_ref(v_children_4316_);
lean_dec_ref_known(v___x_4303_, 2);
v___x_4317_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4286_, v_children_4316_, v___y_4291_);
lean_dec_ref(v_children_4316_);
v___y_4299_ = v___x_4317_;
goto v___jp_4298_;
}
case 7:
{
lean_object* v_items_4318_; lean_object* v___x_4319_; 
v_items_4318_ = lean_ctor_get(v___x_4303_, 1);
lean_inc_ref(v_items_4318_);
lean_dec_ref_known(v___x_4303_, 2);
v___x_4319_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4286_, v_items_4318_, v___y_4291_);
lean_dec_ref(v_items_4318_);
v___y_4299_ = v___x_4319_;
goto v___jp_4298_;
}
case 8:
{
lean_object* v_children_4320_; lean_object* v___x_4321_; 
v_children_4320_ = lean_ctor_get(v___x_4303_, 1);
lean_inc_ref(v_children_4320_);
lean_dec_ref_known(v___x_4303_, 2);
v___x_4321_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4286_, v_children_4320_, v___y_4291_);
lean_dec_ref(v_children_4320_);
v___y_4299_ = v___x_4321_;
goto v___jp_4298_;
}
default: 
{
lean_object* v___x_4322_; 
lean_dec(v___x_4303_);
v___x_4322_ = lean_box(0);
v_fst_4293_ = v___x_4322_;
v_snd_4294_ = v___y_4291_;
goto v___jp_4292_;
}
}
}
else
{
lean_object* v___x_4323_; 
v___x_4323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4323_, 0, v_b_4290_);
lean_ctor_set(v___x_4323_, 1, v___y_4291_);
return v___x_4323_;
}
v___jp_4292_:
{
size_t v___x_4295_; size_t v___x_4296_; 
v___x_4295_ = ((size_t)1ULL);
v___x_4296_ = lean_usize_add(v_i_4288_, v___x_4295_);
v_i_4288_ = v___x_4296_;
v_b_4290_ = v_fst_4293_;
v___y_4291_ = v_snd_4294_;
goto _start;
}
v___jp_4298_:
{
lean_object* v_fst_4300_; lean_object* v_snd_4301_; 
v_fst_4300_ = lean_ctor_get(v___y_4299_, 0);
lean_inc(v_fst_4300_);
v_snd_4301_ = lean_ctor_get(v___y_4299_, 1);
lean_inc(v_snd_4301_);
lean_dec_ref(v___y_4299_);
v_fst_4293_ = v_fst_4300_;
v_snd_4294_ = v_snd_4301_;
goto v___jp_4292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(lean_object* v_s_4324_, lean_object* v_bs_4325_, lean_object* v_a_4326_){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; uint8_t v___x_4330_; 
v___x_4327_ = lean_unsigned_to_nat(0u);
v___x_4328_ = lean_array_get_size(v_bs_4325_);
v___x_4329_ = lean_box(0);
v___x_4330_ = lean_nat_dec_lt(v___x_4327_, v___x_4328_);
if (v___x_4330_ == 0)
{
lean_object* v___x_4331_; 
v___x_4331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4331_, 0, v___x_4329_);
lean_ctor_set(v___x_4331_, 1, v_a_4326_);
return v___x_4331_;
}
else
{
size_t v___x_4332_; size_t v___x_4333_; lean_object* v___x_4334_; 
v___x_4332_ = ((size_t)0ULL);
v___x_4333_ = lean_usize_of_nat(v___x_4328_);
v___x_4334_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(v_s_4324_, v_bs_4325_, v___x_4332_, v___x_4333_, v___x_4329_, v_a_4326_);
return v___x_4334_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go___boxed(lean_object* v_s_4335_, lean_object* v_bs_4336_, lean_object* v_a_4337_){
_start:
{
lean_object* v_res_4338_; 
v_res_4338_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4335_, v_bs_4336_, v_a_4337_);
lean_dec_ref(v_bs_4336_);
lean_dec_ref(v_s_4335_);
return v_res_4338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1___boxed(lean_object* v_s_4339_, lean_object* v_as_4340_, lean_object* v_i_4341_, lean_object* v_stop_4342_, lean_object* v_b_4343_, lean_object* v___y_4344_){
_start:
{
size_t v_i_boxed_4345_; size_t v_stop_boxed_4346_; lean_object* v_res_4347_; 
v_i_boxed_4345_ = lean_unbox_usize(v_i_4341_);
lean_dec(v_i_4341_);
v_stop_boxed_4346_ = lean_unbox_usize(v_stop_4342_);
lean_dec(v_stop_4342_);
v_res_4347_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(v_s_4339_, v_as_4340_, v_i_boxed_4345_, v_stop_boxed_4346_, v_b_4343_, v___y_4344_);
lean_dec_ref(v_as_4340_);
lean_dec_ref(v_s_4339_);
return v_res_4347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0(lean_object* v_00_u03b2_4348_, lean_object* v_m_4349_, lean_object* v_a_4350_, lean_object* v_b_4351_){
_start:
{
lean_object* v___x_4352_; 
v___x_4352_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_m_4349_, v_a_4350_, v_b_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0(lean_object* v_00_u03b2_4353_, lean_object* v_a_4354_, lean_object* v_x_4355_){
_start:
{
uint8_t v___x_4356_; 
v___x_4356_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4354_, v_x_4355_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4357_, lean_object* v_a_4358_, lean_object* v_x_4359_){
_start:
{
uint8_t v_res_4360_; lean_object* v_r_4361_; 
v_res_4360_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0(v_00_u03b2_4357_, v_a_4358_, v_x_4359_);
lean_dec(v_x_4359_);
lean_dec_ref(v_a_4358_);
v_r_4361_ = lean_box(v_res_4360_);
return v_r_4361_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1(lean_object* v_00_u03b2_4362_, lean_object* v_data_4363_){
_start:
{
lean_object* v___x_4364_; 
v___x_4364_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_data_4363_);
return v___x_4364_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_4365_, lean_object* v_i_4366_, lean_object* v_source_4367_, lean_object* v_target_4368_){
_start:
{
lean_object* v___x_4369_; 
v___x_4369_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(v_i_4366_, v_source_4367_, v_target_4368_);
return v___x_4369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_4370_, lean_object* v_x_4371_, lean_object* v_x_4372_){
_start:
{
lean_object* v___x_4373_; 
v___x_4373_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_4371_, v_x_4372_);
return v___x_4373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(lean_object* v_hi_4374_, lean_object* v_pivot_4375_, lean_object* v_as_4376_, lean_object* v_i_4377_, lean_object* v_k_4378_){
_start:
{
uint8_t v___x_4379_; 
v___x_4379_ = lean_nat_dec_lt(v_k_4378_, v_hi_4374_);
if (v___x_4379_ == 0)
{
lean_object* v___x_4380_; lean_object* v___x_4381_; 
lean_dec(v_k_4378_);
v___x_4380_ = lean_array_fswap(v_as_4376_, v_i_4377_, v_hi_4374_);
v___x_4381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4381_, 0, v_i_4377_);
lean_ctor_set(v___x_4381_, 1, v___x_4380_);
return v___x_4381_;
}
else
{
lean_object* v___x_4382_; lean_object* v_fst_4383_; lean_object* v_fst_4384_; uint8_t v___x_4385_; 
v___x_4382_ = lean_array_fget_borrowed(v_as_4376_, v_k_4378_);
v_fst_4383_ = lean_ctor_get(v___x_4382_, 0);
v_fst_4384_ = lean_ctor_get(v_pivot_4375_, 0);
v___x_4385_ = lean_string_dec_lt(v_fst_4383_, v_fst_4384_);
if (v___x_4385_ == 0)
{
lean_object* v___x_4386_; lean_object* v___x_4387_; 
v___x_4386_ = lean_unsigned_to_nat(1u);
v___x_4387_ = lean_nat_add(v_k_4378_, v___x_4386_);
lean_dec(v_k_4378_);
v_k_4378_ = v___x_4387_;
goto _start;
}
else
{
lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; 
v___x_4389_ = lean_array_fswap(v_as_4376_, v_i_4377_, v_k_4378_);
v___x_4390_ = lean_unsigned_to_nat(1u);
v___x_4391_ = lean_nat_add(v_i_4377_, v___x_4390_);
lean_dec(v_i_4377_);
v___x_4392_ = lean_nat_add(v_k_4378_, v___x_4390_);
lean_dec(v_k_4378_);
v_as_4376_ = v___x_4389_;
v_i_4377_ = v___x_4391_;
v_k_4378_ = v___x_4392_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg___boxed(lean_object* v_hi_4394_, lean_object* v_pivot_4395_, lean_object* v_as_4396_, lean_object* v_i_4397_, lean_object* v_k_4398_){
_start:
{
lean_object* v_res_4399_; 
v_res_4399_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4394_, v_pivot_4395_, v_as_4396_, v_i_4397_, v_k_4398_);
lean_dec_ref(v_pivot_4395_);
lean_dec(v_hi_4394_);
return v_res_4399_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(lean_object* v_x1_4400_, lean_object* v_x2_4401_){
_start:
{
lean_object* v_fst_4402_; lean_object* v_fst_4403_; uint8_t v___x_4404_; 
v_fst_4402_ = lean_ctor_get(v_x1_4400_, 0);
v_fst_4403_ = lean_ctor_get(v_x2_4401_, 0);
v___x_4404_ = lean_string_dec_lt(v_fst_4402_, v_fst_4403_);
return v___x_4404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0___boxed(lean_object* v_x1_4405_, lean_object* v_x2_4406_){
_start:
{
uint8_t v_res_4407_; lean_object* v_r_4408_; 
v_res_4407_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v_x1_4405_, v_x2_4406_);
lean_dec_ref(v_x2_4406_);
lean_dec_ref(v_x1_4405_);
v_r_4408_ = lean_box(v_res_4407_);
return v_r_4408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(lean_object* v_n_4409_, lean_object* v_as_4410_, lean_object* v_lo_4411_, lean_object* v_hi_4412_){
_start:
{
lean_object* v___y_4414_; uint8_t v___x_4424_; 
v___x_4424_ = lean_nat_dec_lt(v_lo_4411_, v_hi_4412_);
if (v___x_4424_ == 0)
{
lean_dec(v_lo_4411_);
return v_as_4410_;
}
else
{
lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v_mid_4427_; lean_object* v___y_4429_; lean_object* v___y_4435_; lean_object* v___x_4440_; lean_object* v___x_4441_; uint8_t v___x_4442_; 
v___x_4425_ = lean_nat_add(v_lo_4411_, v_hi_4412_);
v___x_4426_ = lean_unsigned_to_nat(1u);
v_mid_4427_ = lean_nat_shiftr(v___x_4425_, v___x_4426_);
lean_dec(v___x_4425_);
v___x_4440_ = lean_array_fget_borrowed(v_as_4410_, v_mid_4427_);
v___x_4441_ = lean_array_fget_borrowed(v_as_4410_, v_lo_4411_);
v___x_4442_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4440_, v___x_4441_);
if (v___x_4442_ == 0)
{
v___y_4435_ = v_as_4410_;
goto v___jp_4434_;
}
else
{
lean_object* v___x_4443_; 
v___x_4443_ = lean_array_fswap(v_as_4410_, v_lo_4411_, v_mid_4427_);
v___y_4435_ = v___x_4443_;
goto v___jp_4434_;
}
v___jp_4428_:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; uint8_t v___x_4432_; 
v___x_4430_ = lean_array_fget_borrowed(v___y_4429_, v_mid_4427_);
v___x_4431_ = lean_array_fget_borrowed(v___y_4429_, v_hi_4412_);
v___x_4432_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4430_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_dec(v_mid_4427_);
v___y_4414_ = v___y_4429_;
goto v___jp_4413_;
}
else
{
lean_object* v___x_4433_; 
v___x_4433_ = lean_array_fswap(v___y_4429_, v_mid_4427_, v_hi_4412_);
lean_dec(v_mid_4427_);
v___y_4414_ = v___x_4433_;
goto v___jp_4413_;
}
}
v___jp_4434_:
{
lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4436_ = lean_array_fget_borrowed(v___y_4435_, v_hi_4412_);
v___x_4437_ = lean_array_fget_borrowed(v___y_4435_, v_lo_4411_);
v___x_4438_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4436_, v___x_4437_);
if (v___x_4438_ == 0)
{
v___y_4429_ = v___y_4435_;
goto v___jp_4428_;
}
else
{
lean_object* v___x_4439_; 
v___x_4439_ = lean_array_fswap(v___y_4435_, v_lo_4411_, v_hi_4412_);
v___y_4429_ = v___x_4439_;
goto v___jp_4428_;
}
}
}
v___jp_4413_:
{
lean_object* v_pivot_4415_; lean_object* v___x_4416_; lean_object* v_fst_4417_; lean_object* v_snd_4418_; uint8_t v___x_4419_; 
v_pivot_4415_ = lean_array_fget(v___y_4414_, v_hi_4412_);
lean_inc_n(v_lo_4411_, 2);
v___x_4416_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4412_, v_pivot_4415_, v___y_4414_, v_lo_4411_, v_lo_4411_);
lean_dec(v_pivot_4415_);
v_fst_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_fst_4417_);
v_snd_4418_ = lean_ctor_get(v___x_4416_, 1);
lean_inc(v_snd_4418_);
lean_dec_ref(v___x_4416_);
v___x_4419_ = lean_nat_dec_le(v_hi_4412_, v_fst_4417_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; 
v___x_4420_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4409_, v_snd_4418_, v_lo_4411_, v_fst_4417_);
v___x_4421_ = lean_unsigned_to_nat(1u);
v___x_4422_ = lean_nat_add(v_fst_4417_, v___x_4421_);
lean_dec(v_fst_4417_);
v_as_4410_ = v___x_4420_;
v_lo_4411_ = v___x_4422_;
goto _start;
}
else
{
lean_dec(v_fst_4417_);
lean_dec(v_lo_4411_);
return v_snd_4418_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___boxed(lean_object* v_n_4444_, lean_object* v_as_4445_, lean_object* v_lo_4446_, lean_object* v_hi_4447_){
_start:
{
lean_object* v_res_4448_; 
v_res_4448_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4444_, v_as_4445_, v_lo_4446_, v_hi_4447_);
lean_dec(v_hi_4447_);
lean_dec(v_n_4444_);
return v_res_4448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(lean_object* v_x_4449_, lean_object* v_x_4450_){
_start:
{
if (lean_obj_tag(v_x_4450_) == 0)
{
return v_x_4449_;
}
else
{
lean_object* v_key_4451_; lean_object* v_value_4452_; lean_object* v_tail_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; 
v_key_4451_ = lean_ctor_get(v_x_4450_, 0);
v_value_4452_ = lean_ctor_get(v_x_4450_, 1);
v_tail_4453_ = lean_ctor_get(v_x_4450_, 2);
lean_inc(v_value_4452_);
lean_inc(v_key_4451_);
v___x_4454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4454_, 0, v_key_4451_);
lean_ctor_set(v___x_4454_, 1, v_value_4452_);
v___x_4455_ = lean_array_push(v_x_4449_, v___x_4454_);
v_x_4449_ = v___x_4455_;
v_x_4450_ = v_tail_4453_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5___boxed(lean_object* v_x_4457_, lean_object* v_x_4458_){
_start:
{
lean_object* v_res_4459_; 
v_res_4459_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(v_x_4457_, v_x_4458_);
lean_dec(v_x_4458_);
return v_res_4459_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(lean_object* v_as_4460_, size_t v_i_4461_, size_t v_stop_4462_, lean_object* v_b_4463_){
_start:
{
uint8_t v___x_4464_; 
v___x_4464_ = lean_usize_dec_eq(v_i_4461_, v_stop_4462_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4465_; lean_object* v___x_4466_; size_t v___x_4467_; size_t v___x_4468_; 
v___x_4465_ = lean_array_uget_borrowed(v_as_4460_, v_i_4461_);
v___x_4466_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(v_b_4463_, v___x_4465_);
v___x_4467_ = ((size_t)1ULL);
v___x_4468_ = lean_usize_add(v_i_4461_, v___x_4467_);
v_i_4461_ = v___x_4468_;
v_b_4463_ = v___x_4466_;
goto _start;
}
else
{
return v_b_4463_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6___boxed(lean_object* v_as_4470_, lean_object* v_i_4471_, lean_object* v_stop_4472_, lean_object* v_b_4473_){
_start:
{
size_t v_i_boxed_4474_; size_t v_stop_boxed_4475_; lean_object* v_res_4476_; 
v_i_boxed_4474_ = lean_unbox_usize(v_i_4471_);
lean_dec(v_i_4471_);
v_stop_boxed_4475_ = lean_unbox_usize(v_stop_4472_);
lean_dec(v_stop_4472_);
v_res_4476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(v_as_4470_, v_i_boxed_4474_, v_stop_boxed_4475_, v_b_4473_);
lean_dec_ref(v_as_4470_);
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(lean_object* v_as_4477_, size_t v_i_4478_, size_t v_stop_4479_, lean_object* v_b_4480_){
_start:
{
uint8_t v___x_4481_; 
v___x_4481_ = lean_usize_dec_eq(v_i_4478_, v_stop_4479_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4482_; lean_object* v_fst_4483_; lean_object* v_snd_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; size_t v___x_4487_; size_t v___x_4488_; 
v___x_4482_ = lean_array_uget_borrowed(v_as_4477_, v_i_4478_);
v_fst_4483_ = lean_ctor_get(v___x_4482_, 0);
v_snd_4484_ = lean_ctor_get(v___x_4482_, 1);
lean_inc(v_fst_4483_);
v___x_4485_ = l_Lean_Markdown_LinkLabel_ofString(v_fst_4483_);
lean_inc(v_snd_4484_);
v___x_4486_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_b_4480_, v___x_4485_, v_snd_4484_);
v___x_4487_ = ((size_t)1ULL);
v___x_4488_ = lean_usize_add(v_i_4478_, v___x_4487_);
v_i_4478_ = v___x_4488_;
v_b_4480_ = v___x_4486_;
goto _start;
}
else
{
return v_b_4480_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3___boxed(lean_object* v_as_4490_, lean_object* v_i_4491_, lean_object* v_stop_4492_, lean_object* v_b_4493_){
_start:
{
size_t v_i_boxed_4494_; size_t v_stop_boxed_4495_; lean_object* v_res_4496_; 
v_i_boxed_4494_ = lean_unbox_usize(v_i_4491_);
lean_dec(v_i_4491_);
v_stop_boxed_4495_ = lean_unbox_usize(v_stop_4492_);
lean_dec(v_stop_4492_);
v_res_4496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(v_as_4490_, v_i_boxed_4494_, v_stop_boxed_4495_, v_b_4493_);
lean_dec_ref(v_as_4490_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(lean_object* v_a_4497_, lean_object* v_b_4498_, lean_object* v_x_4499_){
_start:
{
if (lean_obj_tag(v_x_4499_) == 0)
{
lean_dec(v_b_4498_);
lean_dec_ref(v_a_4497_);
return v_x_4499_;
}
else
{
lean_object* v_key_4500_; lean_object* v_value_4501_; lean_object* v_tail_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4514_; 
v_key_4500_ = lean_ctor_get(v_x_4499_, 0);
v_value_4501_ = lean_ctor_get(v_x_4499_, 1);
v_tail_4502_ = lean_ctor_get(v_x_4499_, 2);
v_isSharedCheck_4514_ = !lean_is_exclusive(v_x_4499_);
if (v_isSharedCheck_4514_ == 0)
{
v___x_4504_ = v_x_4499_;
v_isShared_4505_ = v_isSharedCheck_4514_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_tail_4502_);
lean_inc(v_value_4501_);
lean_inc(v_key_4500_);
lean_dec(v_x_4499_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4514_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
uint8_t v___x_4506_; 
v___x_4506_ = l_Lean_Markdown_instBEqLinkLabel_beq(v_key_4500_, v_a_4497_);
if (v___x_4506_ == 0)
{
lean_object* v___x_4507_; lean_object* v___x_4509_; 
v___x_4507_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4497_, v_b_4498_, v_tail_4502_);
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 2, v___x_4507_);
v___x_4509_ = v___x_4504_;
goto v_reusejp_4508_;
}
else
{
lean_object* v_reuseFailAlloc_4510_; 
v_reuseFailAlloc_4510_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4510_, 0, v_key_4500_);
lean_ctor_set(v_reuseFailAlloc_4510_, 1, v_value_4501_);
lean_ctor_set(v_reuseFailAlloc_4510_, 2, v___x_4507_);
v___x_4509_ = v_reuseFailAlloc_4510_;
goto v_reusejp_4508_;
}
v_reusejp_4508_:
{
return v___x_4509_;
}
}
else
{
lean_object* v___x_4512_; 
lean_dec(v_value_4501_);
lean_dec(v_key_4500_);
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 1, v_b_4498_);
lean_ctor_set(v___x_4504_, 0, v_a_4497_);
v___x_4512_ = v___x_4504_;
goto v_reusejp_4511_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v_a_4497_);
lean_ctor_set(v_reuseFailAlloc_4513_, 1, v_b_4498_);
lean_ctor_set(v_reuseFailAlloc_4513_, 2, v_tail_4502_);
v___x_4512_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4511_;
}
v_reusejp_4511_:
{
return v___x_4512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(lean_object* v_m_4515_, lean_object* v_a_4516_, lean_object* v_b_4517_){
_start:
{
lean_object* v_size_4518_; lean_object* v_buckets_4519_; lean_object* v___x_4521_; uint8_t v_isShared_4522_; uint8_t v_isSharedCheck_4562_; 
v_size_4518_ = lean_ctor_get(v_m_4515_, 0);
v_buckets_4519_ = lean_ctor_get(v_m_4515_, 1);
v_isSharedCheck_4562_ = !lean_is_exclusive(v_m_4515_);
if (v_isSharedCheck_4562_ == 0)
{
v___x_4521_ = v_m_4515_;
v_isShared_4522_ = v_isSharedCheck_4562_;
goto v_resetjp_4520_;
}
else
{
lean_inc(v_buckets_4519_);
lean_inc(v_size_4518_);
lean_dec(v_m_4515_);
v___x_4521_ = lean_box(0);
v_isShared_4522_ = v_isSharedCheck_4562_;
goto v_resetjp_4520_;
}
v_resetjp_4520_:
{
lean_object* v___x_4523_; uint64_t v___x_4524_; uint64_t v___x_4525_; uint64_t v___x_4526_; uint64_t v_fold_4527_; uint64_t v___x_4528_; uint64_t v___x_4529_; uint64_t v___x_4530_; size_t v___x_4531_; size_t v___x_4532_; size_t v___x_4533_; size_t v___x_4534_; size_t v___x_4535_; lean_object* v_bkt_4536_; uint8_t v___x_4537_; 
v___x_4523_ = lean_array_get_size(v_buckets_4519_);
v___x_4524_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_a_4516_);
v___x_4525_ = 32ULL;
v___x_4526_ = lean_uint64_shift_right(v___x_4524_, v___x_4525_);
v_fold_4527_ = lean_uint64_xor(v___x_4524_, v___x_4526_);
v___x_4528_ = 16ULL;
v___x_4529_ = lean_uint64_shift_right(v_fold_4527_, v___x_4528_);
v___x_4530_ = lean_uint64_xor(v_fold_4527_, v___x_4529_);
v___x_4531_ = lean_uint64_to_usize(v___x_4530_);
v___x_4532_ = lean_usize_of_nat(v___x_4523_);
v___x_4533_ = ((size_t)1ULL);
v___x_4534_ = lean_usize_sub(v___x_4532_, v___x_4533_);
v___x_4535_ = lean_usize_land(v___x_4531_, v___x_4534_);
v_bkt_4536_ = lean_array_uget_borrowed(v_buckets_4519_, v___x_4535_);
v___x_4537_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4516_, v_bkt_4536_);
if (v___x_4537_ == 0)
{
lean_object* v___x_4538_; lean_object* v_size_x27_4539_; lean_object* v___x_4540_; lean_object* v_buckets_x27_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; uint8_t v___x_4547_; 
v___x_4538_ = lean_unsigned_to_nat(1u);
v_size_x27_4539_ = lean_nat_add(v_size_4518_, v___x_4538_);
lean_dec(v_size_4518_);
lean_inc(v_bkt_4536_);
v___x_4540_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4540_, 0, v_a_4516_);
lean_ctor_set(v___x_4540_, 1, v_b_4517_);
lean_ctor_set(v___x_4540_, 2, v_bkt_4536_);
v_buckets_x27_4541_ = lean_array_uset(v_buckets_4519_, v___x_4535_, v___x_4540_);
v___x_4542_ = lean_unsigned_to_nat(4u);
v___x_4543_ = lean_nat_mul(v_size_x27_4539_, v___x_4542_);
v___x_4544_ = lean_unsigned_to_nat(3u);
v___x_4545_ = lean_nat_div(v___x_4543_, v___x_4544_);
lean_dec(v___x_4543_);
v___x_4546_ = lean_array_get_size(v_buckets_x27_4541_);
v___x_4547_ = lean_nat_dec_le(v___x_4545_, v___x_4546_);
lean_dec(v___x_4545_);
if (v___x_4547_ == 0)
{
lean_object* v_val_4548_; lean_object* v___x_4550_; 
v_val_4548_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_buckets_x27_4541_);
if (v_isShared_4522_ == 0)
{
lean_ctor_set(v___x_4521_, 1, v_val_4548_);
lean_ctor_set(v___x_4521_, 0, v_size_x27_4539_);
v___x_4550_ = v___x_4521_;
goto v_reusejp_4549_;
}
else
{
lean_object* v_reuseFailAlloc_4551_; 
v_reuseFailAlloc_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4551_, 0, v_size_x27_4539_);
lean_ctor_set(v_reuseFailAlloc_4551_, 1, v_val_4548_);
v___x_4550_ = v_reuseFailAlloc_4551_;
goto v_reusejp_4549_;
}
v_reusejp_4549_:
{
return v___x_4550_;
}
}
else
{
lean_object* v___x_4553_; 
if (v_isShared_4522_ == 0)
{
lean_ctor_set(v___x_4521_, 1, v_buckets_x27_4541_);
lean_ctor_set(v___x_4521_, 0, v_size_x27_4539_);
v___x_4553_ = v___x_4521_;
goto v_reusejp_4552_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v_size_x27_4539_);
lean_ctor_set(v_reuseFailAlloc_4554_, 1, v_buckets_x27_4541_);
v___x_4553_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4552_;
}
v_reusejp_4552_:
{
return v___x_4553_;
}
}
}
else
{
lean_object* v___x_4555_; lean_object* v_buckets_x27_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4560_; 
lean_inc(v_bkt_4536_);
v___x_4555_ = lean_box(0);
v_buckets_x27_4556_ = lean_array_uset(v_buckets_4519_, v___x_4535_, v___x_4555_);
v___x_4557_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4516_, v_b_4517_, v_bkt_4536_);
v___x_4558_ = lean_array_uset(v_buckets_x27_4556_, v___x_4535_, v___x_4557_);
if (v_isShared_4522_ == 0)
{
lean_ctor_set(v___x_4521_, 1, v___x_4558_);
v___x_4560_ = v___x_4521_;
goto v_reusejp_4559_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v_size_4518_);
lean_ctor_set(v_reuseFailAlloc_4561_, 1, v___x_4558_);
v___x_4560_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4559_;
}
v_reusejp_4559_:
{
return v___x_4560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(lean_object* v_x_4563_, lean_object* v_x_4564_){
_start:
{
if (lean_obj_tag(v_x_4564_) == 0)
{
return v_x_4563_;
}
else
{
lean_object* v_value_4565_; uint8_t v_overrideDocument_4566_; 
v_value_4565_ = lean_ctor_get(v_x_4564_, 1);
lean_inc(v_value_4565_);
v_overrideDocument_4566_ = lean_ctor_get_uint8(v_value_4565_, sizeof(void*)*2);
if (v_overrideDocument_4566_ == 0)
{
lean_object* v_key_4567_; lean_object* v_tail_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; 
v_key_4567_ = lean_ctor_get(v_x_4564_, 0);
lean_inc(v_key_4567_);
v_tail_4568_ = lean_ctor_get(v_x_4564_, 2);
lean_inc(v_tail_4568_);
lean_dec_ref_known(v_x_4564_, 3);
v___x_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4569_, 0, v_value_4565_);
v___x_4570_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_x_4563_, v_key_4567_, v___x_4569_);
v_x_4563_ = v___x_4570_;
v_x_4564_ = v_tail_4568_;
goto _start;
}
else
{
lean_object* v_key_4572_; lean_object* v_tail_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; 
v_key_4572_ = lean_ctor_get(v_x_4564_, 0);
lean_inc(v_key_4572_);
v_tail_4573_ = lean_ctor_get(v_x_4564_, 2);
lean_inc(v_tail_4573_);
lean_dec_ref_known(v_x_4564_, 3);
v___x_4574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4574_, 0, v_value_4565_);
v___x_4575_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(v_x_4563_, v_key_4572_, v___x_4574_);
v_x_4563_ = v___x_4575_;
v_x_4564_ = v_tail_4573_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(lean_object* v_s_4577_, lean_object* v_as_4578_, size_t v_i_4579_, size_t v_stop_4580_, lean_object* v_b_4581_){
_start:
{
uint8_t v___x_4582_; 
v___x_4582_ = lean_usize_dec_eq(v_i_4579_, v_stop_4580_);
if (v___x_4582_ == 0)
{
lean_object* v___x_4583_; lean_object* v___x_4584_; size_t v___x_4585_; size_t v___x_4586_; 
v___x_4583_ = lean_array_uget_borrowed(v_as_4578_, v_i_4579_);
lean_inc(v___x_4583_);
v___x_4584_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(v_b_4581_, v___x_4583_);
v___x_4585_ = ((size_t)1ULL);
v___x_4586_ = lean_usize_add(v_i_4579_, v___x_4585_);
v_i_4579_ = v___x_4586_;
v_b_4581_ = v___x_4584_;
goto _start;
}
else
{
return v_b_4581_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2___boxed(lean_object* v_s_4588_, lean_object* v_as_4589_, lean_object* v_i_4590_, lean_object* v_stop_4591_, lean_object* v_b_4592_){
_start:
{
size_t v_i_boxed_4593_; size_t v_stop_boxed_4594_; lean_object* v_res_4595_; 
v_i_boxed_4593_ = lean_unbox_usize(v_i_4590_);
lean_dec(v_i_4590_);
v_stop_boxed_4594_ = lean_unbox_usize(v_stop_4591_);
lean_dec(v_stop_4591_);
v_res_4595_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(v_s_4588_, v_as_4589_, v_i_boxed_4593_, v_stop_boxed_4594_, v_b_4592_);
lean_dec_ref(v_as_4589_);
lean_dec_ref(v_s_4588_);
return v_res_4595_;
}
}
static lean_object* _init_l_Lean_Markdown_buildRefTable___closed__0(void){
_start:
{
lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; 
v___x_4596_ = lean_box(0);
v___x_4597_ = lean_unsigned_to_nat(16u);
v___x_4598_ = lean_mk_array(v___x_4597_, v___x_4596_);
return v___x_4598_;
}
}
static lean_object* _init_l_Lean_Markdown_buildRefTable___closed__1(void){
_start:
{
lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; 
v___x_4599_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__0, &l_Lean_Markdown_buildRefTable___closed__0_once, _init_l_Lean_Markdown_buildRefTable___closed__0);
v___x_4600_ = lean_unsigned_to_nat(0u);
v___x_4601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4601_, 0, v___x_4600_);
lean_ctor_set(v___x_4601_, 1, v___x_4599_);
return v___x_4601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable(lean_object* v_s_4602_, lean_object* v_blocks_4603_, lean_object* v_externalRefs_4604_){
_start:
{
lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v_snd_4609_; lean_object* v_buckets_4611_; lean_object* v___y_4618_; lean_object* v___y_4626_; lean_object* v___y_4627_; lean_object* v___y_4628_; lean_object* v___y_4629_; lean_object* v___y_4632_; lean_object* v___y_4633_; lean_object* v___y_4634_; lean_object* v___y_4635_; lean_object* v___y_4638_; lean_object* v_size_4644_; lean_object* v_buckets_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; uint8_t v___x_4648_; 
v___x_4605_ = lean_unsigned_to_nat(0u);
v___x_4606_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__0, &l_Lean_Markdown_buildRefTable___closed__0_once, _init_l_Lean_Markdown_buildRefTable___closed__0);
v___x_4607_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__1, &l_Lean_Markdown_buildRefTable___closed__1_once, _init_l_Lean_Markdown_buildRefTable___closed__1);
v___x_4608_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4602_, v_blocks_4603_, v___x_4607_);
v_snd_4609_ = lean_ctor_get(v___x_4608_, 1);
lean_inc(v_snd_4609_);
lean_dec_ref(v___x_4608_);
v_size_4644_ = lean_ctor_get(v_externalRefs_4604_, 0);
v_buckets_4645_ = lean_ctor_get(v_externalRefs_4604_, 1);
v___x_4646_ = lean_mk_empty_array_with_capacity(v_size_4644_);
v___x_4647_ = lean_array_get_size(v_buckets_4645_);
v___x_4648_ = lean_nat_dec_lt(v___x_4605_, v___x_4647_);
if (v___x_4648_ == 0)
{
v___y_4638_ = v___x_4646_;
goto v___jp_4637_;
}
else
{
size_t v___x_4649_; size_t v___x_4650_; lean_object* v___x_4651_; 
v___x_4649_ = ((size_t)0ULL);
v___x_4650_ = lean_usize_of_nat(v___x_4647_);
v___x_4651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(v_buckets_4645_, v___x_4649_, v___x_4650_, v___x_4646_);
v___y_4638_ = v___x_4651_;
goto v___jp_4637_;
}
v___jp_4610_:
{
lean_object* v___x_4612_; uint8_t v___x_4613_; 
v___x_4612_ = lean_array_get_size(v_buckets_4611_);
v___x_4613_ = lean_nat_dec_lt(v___x_4605_, v___x_4612_);
if (v___x_4613_ == 0)
{
lean_dec_ref(v_buckets_4611_);
return v_snd_4609_;
}
else
{
size_t v___x_4614_; size_t v___x_4615_; lean_object* v___x_4616_; 
v___x_4614_ = ((size_t)0ULL);
v___x_4615_ = lean_usize_of_nat(v___x_4612_);
v___x_4616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(v_s_4602_, v_buckets_4611_, v___x_4614_, v___x_4615_, v_snd_4609_);
lean_dec_ref(v_buckets_4611_);
return v___x_4616_;
}
}
v___jp_4617_:
{
lean_object* v___x_4619_; uint8_t v___x_4620_; 
v___x_4619_ = lean_array_get_size(v___y_4618_);
v___x_4620_ = lean_nat_dec_lt(v___x_4605_, v___x_4619_);
if (v___x_4620_ == 0)
{
lean_dec_ref(v___y_4618_);
v_buckets_4611_ = v___x_4606_;
goto v___jp_4610_;
}
else
{
size_t v___x_4621_; size_t v___x_4622_; lean_object* v___x_4623_; lean_object* v_buckets_4624_; 
v___x_4621_ = ((size_t)0ULL);
v___x_4622_ = lean_usize_of_nat(v___x_4619_);
v___x_4623_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(v___y_4618_, v___x_4621_, v___x_4622_, v___x_4607_);
lean_dec_ref(v___y_4618_);
v_buckets_4624_ = lean_ctor_get(v___x_4623_, 1);
lean_inc_ref(v_buckets_4624_);
lean_dec_ref(v___x_4623_);
v_buckets_4611_ = v_buckets_4624_;
goto v___jp_4610_;
}
}
v___jp_4625_:
{
lean_object* v___x_4630_; 
v___x_4630_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v___y_4626_, v___y_4628_, v___y_4627_, v___y_4629_);
lean_dec(v___y_4629_);
lean_dec(v___y_4626_);
v___y_4618_ = v___x_4630_;
goto v___jp_4617_;
}
v___jp_4631_:
{
uint8_t v___x_4636_; 
v___x_4636_ = lean_nat_dec_le(v___y_4635_, v___y_4633_);
if (v___x_4636_ == 0)
{
lean_dec(v___y_4633_);
lean_inc(v___y_4635_);
v___y_4626_ = v___y_4632_;
v___y_4627_ = v___y_4635_;
v___y_4628_ = v___y_4634_;
v___y_4629_ = v___y_4635_;
goto v___jp_4625_;
}
else
{
v___y_4626_ = v___y_4632_;
v___y_4627_ = v___y_4635_;
v___y_4628_ = v___y_4634_;
v___y_4629_ = v___y_4633_;
goto v___jp_4625_;
}
}
v___jp_4637_:
{
lean_object* v___x_4639_; uint8_t v___x_4640_; 
v___x_4639_ = lean_array_get_size(v___y_4638_);
v___x_4640_ = lean_nat_dec_eq(v___x_4639_, v___x_4605_);
if (v___x_4640_ == 0)
{
lean_object* v___x_4641_; lean_object* v___x_4642_; uint8_t v___x_4643_; 
v___x_4641_ = lean_unsigned_to_nat(1u);
v___x_4642_ = lean_nat_sub(v___x_4639_, v___x_4641_);
v___x_4643_ = lean_nat_dec_le(v___x_4605_, v___x_4642_);
if (v___x_4643_ == 0)
{
lean_inc(v___x_4642_);
v___y_4632_ = v___x_4639_;
v___y_4633_ = v___x_4642_;
v___y_4634_ = v___y_4638_;
v___y_4635_ = v___x_4642_;
goto v___jp_4631_;
}
else
{
v___y_4632_ = v___x_4639_;
v___y_4633_ = v___x_4642_;
v___y_4634_ = v___y_4638_;
v___y_4635_ = v___x_4605_;
goto v___jp_4631_;
}
}
else
{
v___y_4618_ = v___y_4638_;
goto v___jp_4617_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable___boxed(lean_object* v_s_4652_, lean_object* v_blocks_4653_, lean_object* v_externalRefs_4654_){
_start:
{
lean_object* v_res_4655_; 
v_res_4655_ = l_Lean_Markdown_buildRefTable(v_s_4652_, v_blocks_4653_, v_externalRefs_4654_);
lean_dec_ref(v_externalRefs_4654_);
lean_dec_ref(v_blocks_4653_);
lean_dec_ref(v_s_4652_);
return v_res_4655_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0(lean_object* v_00_u03b2_4656_, lean_object* v_m_4657_, lean_object* v_a_4658_, lean_object* v_b_4659_){
_start:
{
lean_object* v___x_4660_; 
v___x_4660_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(v_m_4657_, v_a_4658_, v_b_4659_);
return v___x_4660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1(lean_object* v_s_4661_, lean_object* v_x_4662_, lean_object* v_x_4663_){
_start:
{
lean_object* v___x_4664_; 
v___x_4664_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(v_x_4662_, v_x_4663_);
return v___x_4664_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___boxed(lean_object* v_s_4665_, lean_object* v_x_4666_, lean_object* v_x_4667_){
_start:
{
lean_object* v_res_4668_; 
v_res_4668_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1(v_s_4665_, v_x_4666_, v_x_4667_);
lean_dec_ref(v_s_4665_);
return v_res_4668_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4(lean_object* v_n_4669_, lean_object* v_as_4670_, lean_object* v_lo_4671_, lean_object* v_hi_4672_, lean_object* v_w_4673_, lean_object* v_hlo_4674_, lean_object* v_hhi_4675_){
_start:
{
lean_object* v___x_4676_; 
v___x_4676_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4669_, v_as_4670_, v_lo_4671_, v_hi_4672_);
return v___x_4676_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___boxed(lean_object* v_n_4677_, lean_object* v_as_4678_, lean_object* v_lo_4679_, lean_object* v_hi_4680_, lean_object* v_w_4681_, lean_object* v_hlo_4682_, lean_object* v_hhi_4683_){
_start:
{
lean_object* v_res_4684_; 
v_res_4684_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4(v_n_4677_, v_as_4678_, v_lo_4679_, v_hi_4680_, v_w_4681_, v_hlo_4682_, v_hhi_4683_);
lean_dec(v_hi_4680_);
lean_dec(v_n_4677_);
return v_res_4684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0(lean_object* v_00_u03b2_4685_, lean_object* v_a_4686_, lean_object* v_b_4687_, lean_object* v_x_4688_){
_start:
{
lean_object* v___x_4689_; 
v___x_4689_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4686_, v_b_4687_, v_x_4688_);
return v___x_4689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5(lean_object* v_n_4690_, lean_object* v_lo_4691_, lean_object* v_hi_4692_, lean_object* v_hhi_4693_, lean_object* v_pivot_4694_, lean_object* v_as_4695_, lean_object* v_i_4696_, lean_object* v_k_4697_, lean_object* v_ilo_4698_, lean_object* v_ik_4699_, lean_object* v_w_4700_){
_start:
{
lean_object* v___x_4701_; 
v___x_4701_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4692_, v_pivot_4694_, v_as_4695_, v_i_4696_, v_k_4697_);
return v___x_4701_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___boxed(lean_object* v_n_4702_, lean_object* v_lo_4703_, lean_object* v_hi_4704_, lean_object* v_hhi_4705_, lean_object* v_pivot_4706_, lean_object* v_as_4707_, lean_object* v_i_4708_, lean_object* v_k_4709_, lean_object* v_ilo_4710_, lean_object* v_ik_4711_, lean_object* v_w_4712_){
_start:
{
lean_object* v_res_4713_; 
v_res_4713_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5(v_n_4702_, v_lo_4703_, v_hi_4704_, v_hhi_4705_, v_pivot_4706_, v_as_4707_, v_i_4708_, v_k_4709_, v_ilo_4710_, v_ik_4711_, v_w_4712_);
lean_dec_ref(v_pivot_4706_);
lean_dec(v_hi_4704_);
lean_dec(v_lo_4703_);
lean_dec(v_n_4702_);
return v_res_4713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks(lean_object* v_s_4714_, lean_object* v_indent_4715_){
_start:
{
lean_object* v___x_4716_; lean_object* v___x_4717_; 
v___x_4716_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(v_s_4714_, v_indent_4715_);
v___x_4717_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4714_, v___x_4716_);
lean_dec_ref(v___x_4716_);
return v___x_4717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks___boxed(lean_object* v_s_4718_, lean_object* v_indent_4719_){
_start:
{
lean_object* v_res_4720_; 
v_res_4720_ = l_Lean_Markdown_parseBlocks(v_s_4718_, v_indent_4719_);
lean_dec(v_indent_4719_);
lean_dec_ref(v_s_4718_);
return v_res_4720_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_QSort_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Compare(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Block(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_RefDef(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Cursor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_BlockZipper(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Block(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_QSort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_RefDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Cursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_BlockZipper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1 = _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1);
l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1 = _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_Block(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* initialize_Init_Data_Array_QSort_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Compare(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Block(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_RefDef(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_Cursor(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_BlockZipper(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_Block(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_QSort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_RefDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_Cursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_BlockZipper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_Block(builtin);
}
#ifdef __cplusplus
}
#endif
