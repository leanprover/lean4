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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_67_; 
v_fst_3_ = lean_ctor_get(v_a_2_, 0);
v_snd_4_ = lean_ctor_get(v_a_2_, 1);
v_isSharedCheck_67_ = !lean_is_exclusive(v_a_2_);
if (v_isSharedCheck_67_ == 0)
{
v___x_6_ = v_a_2_;
v_isShared_7_ = v_isSharedCheck_67_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_snd_4_);
lean_inc(v_fst_3_);
lean_dec(v_a_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_67_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v_pos_8_; lean_object* v_stop_9_; lean_object* v_col_10_; uint8_t v___x_11_; 
v_pos_8_ = lean_ctor_get(v_fst_3_, 0);
v_stop_9_ = lean_ctor_get(v_fst_3_, 1);
v_col_10_ = lean_ctor_get(v_fst_3_, 2);
v___x_11_ = lean_nat_dec_lt(v_pos_8_, v_stop_9_);
if (v___x_11_ == 0)
{
lean_object* v___x_13_; 
if (v_isShared_7_ == 0)
{
v___x_13_ = v___x_6_;
goto v_reusejp_12_;
}
else
{
lean_object* v_reuseFailAlloc_14_; 
v_reuseFailAlloc_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_14_, 0, v_fst_3_);
lean_ctor_set(v_reuseFailAlloc_14_, 1, v_snd_4_);
v___x_13_ = v_reuseFailAlloc_14_;
goto v_reusejp_12_;
}
v_reusejp_12_:
{
return v___x_13_;
}
}
else
{
lean_object* v_str_15_; lean_object* v_startInclusive_16_; lean_object* v___x_17_; uint32_t v___x_18_; uint32_t v___x_19_; uint8_t v___x_20_; 
v_str_15_ = lean_ctor_get(v_s_1_, 0);
v_startInclusive_16_ = lean_ctor_get(v_s_1_, 1);
v___x_17_ = lean_nat_add(v_startInclusive_16_, v_pos_8_);
v___x_18_ = lean_string_utf8_get_fast(v_str_15_, v___x_17_);
v___x_19_ = 32;
v___x_20_ = lean_uint32_dec_eq(v___x_18_, v___x_19_);
if (v___x_20_ == 0)
{
uint32_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 9;
v___x_22_ = lean_uint32_dec_eq(v___x_18_, v___x_21_);
if (v___x_22_ == 0)
{
lean_object* v___x_24_; 
lean_dec(v___x_17_);
if (v_isShared_7_ == 0)
{
v___x_24_ = v___x_6_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_fst_3_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_snd_4_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
else
{
lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_43_; 
lean_inc(v_col_10_);
lean_inc(v_stop_9_);
v_isSharedCheck_43_ = !lean_is_exclusive(v_fst_3_);
if (v_isSharedCheck_43_ == 0)
{
lean_object* v_unused_44_; lean_object* v_unused_45_; lean_object* v_unused_46_; 
v_unused_44_ = lean_ctor_get(v_fst_3_, 2);
lean_dec(v_unused_44_);
v_unused_45_ = lean_ctor_get(v_fst_3_, 1);
lean_dec(v_unused_45_);
v_unused_46_ = lean_ctor_get(v_fst_3_, 0);
lean_dec(v_unused_46_);
v___x_27_ = v_fst_3_;
v_isShared_28_ = v_isSharedCheck_43_;
goto v_resetjp_26_;
}
else
{
lean_dec(v_fst_3_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_43_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_29_ = lean_unsigned_to_nat(4u);
v___x_30_ = lean_nat_mod(v_col_10_, v___x_29_);
v___x_31_ = lean_nat_sub(v___x_29_, v___x_30_);
lean_dec(v___x_30_);
v___x_32_ = lean_nat_add(v_snd_4_, v___x_31_);
lean_dec(v_snd_4_);
v___x_33_ = lean_string_utf8_next_fast(v_str_15_, v___x_17_);
lean_dec(v___x_17_);
v___x_34_ = lean_nat_sub(v___x_33_, v_startInclusive_16_);
v___x_35_ = lean_nat_add(v_col_10_, v___x_31_);
lean_dec(v___x_31_);
lean_dec(v_col_10_);
if (v_isShared_28_ == 0)
{
lean_ctor_set(v___x_27_, 2, v___x_35_);
lean_ctor_set(v___x_27_, 0, v___x_34_);
v___x_37_ = v___x_27_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_34_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v_stop_9_);
lean_ctor_set(v_reuseFailAlloc_42_, 2, v___x_35_);
v___x_37_ = v_reuseFailAlloc_42_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_39_; 
lean_ctor_set_uint8(v___x_37_, sizeof(void*)*3, v___x_20_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_32_);
lean_ctor_set(v___x_6_, 0, v___x_37_);
v___x_39_ = v___x_6_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_37_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v___x_32_);
v___x_39_ = v_reuseFailAlloc_41_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
v_a_2_ = v___x_39_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_63_; 
lean_inc(v_col_10_);
lean_inc(v_stop_9_);
v_isSharedCheck_63_ = !lean_is_exclusive(v_fst_3_);
if (v_isSharedCheck_63_ == 0)
{
lean_object* v_unused_64_; lean_object* v_unused_65_; lean_object* v_unused_66_; 
v_unused_64_ = lean_ctor_get(v_fst_3_, 2);
lean_dec(v_unused_64_);
v_unused_65_ = lean_ctor_get(v_fst_3_, 1);
lean_dec(v_unused_65_);
v_unused_66_ = lean_ctor_get(v_fst_3_, 0);
lean_dec(v_unused_66_);
v___x_48_ = v_fst_3_;
v_isShared_49_ = v_isSharedCheck_63_;
goto v_resetjp_47_;
}
else
{
lean_dec(v_fst_3_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_63_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; lean_object* v___x_57_; 
v___x_50_ = lean_unsigned_to_nat(1u);
v___x_51_ = lean_nat_add(v_snd_4_, v___x_50_);
lean_dec(v_snd_4_);
v___x_52_ = lean_string_utf8_next_fast(v_str_15_, v___x_17_);
lean_dec(v___x_17_);
v___x_53_ = lean_nat_sub(v___x_52_, v_startInclusive_16_);
v___x_54_ = lean_nat_add(v_col_10_, v___x_50_);
lean_dec(v_col_10_);
v___x_55_ = 0;
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 2, v___x_54_);
lean_ctor_set(v___x_48_, 0, v___x_53_);
v___x_57_ = v___x_48_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_stop_9_);
lean_ctor_set(v_reuseFailAlloc_62_, 2, v___x_54_);
v___x_57_ = v_reuseFailAlloc_62_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
lean_object* v___x_59_; 
lean_ctor_set_uint8(v___x_57_, sizeof(void*)*3, v___x_55_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_51_);
lean_ctor_set(v___x_6_, 0, v___x_57_);
v___x_59_ = v___x_6_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v___x_51_);
v___x_59_ = v_reuseFailAlloc_61_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
v_a_2_ = v___x_59_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg___boxed(lean_object* v_s_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_68_, v_a_69_);
lean_dec_ref(v_s_68_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(lean_object* v_s_71_, lean_object* v_c_72_){
_start:
{
lean_object* v_cols_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_fst_76_; lean_object* v_snd_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
v_cols_73_ = lean_unsigned_to_nat(0u);
v___x_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_74_, 0, v_c_72_);
lean_ctor_set(v___x_74_, 1, v_cols_73_);
v___x_75_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_71_, v___x_74_);
v_fst_76_ = lean_ctor_get(v___x_75_, 0);
v_snd_77_ = lean_ctor_get(v___x_75_, 1);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v___x_75_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_snd_77_);
lean_inc(v_fst_76_);
lean_dec(v___x_75_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_fst_76_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_snd_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols___boxed(lean_object* v_s_85_, lean_object* v_c_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_85_, v_c_86_);
lean_dec_ref(v_s_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0(lean_object* v_s_88_, lean_object* v_inst_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___redArg(v_s_88_, v_a_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0___boxed(lean_object* v_s_92_, lean_object* v_inst_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols_spec__0(v_s_92_, v_inst_93_, v_a_94_);
lean_dec_ref(v_s_92_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(lean_object* v_s_96_, lean_object* v_c_97_){
_start:
{
lean_object* v___x_98_; lean_object* v_fst_99_; lean_object* v_snd_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_107_; 
v___x_98_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_96_, v_c_97_);
v_fst_99_ = lean_ctor_get(v___x_98_, 0);
v_snd_100_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_107_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_107_ == 0)
{
v___x_102_ = v___x_98_;
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_snd_100_);
lean_inc(v_fst_99_);
lean_dec(v___x_98_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_105_; 
if (v_isShared_103_ == 0)
{
v___x_105_ = v___x_102_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_fst_99_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_snd_100_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent___boxed(lean_object* v_s_108_, lean_object* v_c_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_108_, v_c_109_);
lean_dec_ref(v_s_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(lean_object* v_maxCols_111_, lean_object* v_s_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_fst_114_; lean_object* v_snd_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_191_; 
v_fst_114_ = lean_ctor_get(v_a_113_, 0);
v_snd_115_ = lean_ctor_get(v_a_113_, 1);
v_isSharedCheck_191_ = !lean_is_exclusive(v_a_113_);
if (v_isSharedCheck_191_ == 0)
{
v___x_117_ = v_a_113_;
v_isShared_118_ = v_isSharedCheck_191_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_snd_115_);
lean_inc(v_fst_114_);
lean_dec(v_a_113_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_191_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v_pos_119_; lean_object* v_stop_120_; lean_object* v_col_121_; uint8_t v___x_122_; 
v_pos_119_ = lean_ctor_get(v_fst_114_, 0);
v_stop_120_ = lean_ctor_get(v_fst_114_, 1);
v_col_121_ = lean_ctor_get(v_fst_114_, 2);
v___x_122_ = lean_nat_dec_lt(v_pos_119_, v_stop_120_);
if (v___x_122_ == 0)
{
lean_object* v___x_124_; 
lean_dec(v_maxCols_111_);
if (v_isShared_118_ == 0)
{
v___x_124_ = v___x_117_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_fst_114_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_snd_115_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = lean_nat_dec_le(v_maxCols_111_, v_snd_115_);
if (v___x_126_ == 0)
{
lean_object* v_str_127_; lean_object* v_startInclusive_128_; lean_object* v___x_129_; uint32_t v___x_130_; uint32_t v___x_131_; uint8_t v___x_132_; 
v_str_127_ = lean_ctor_get(v_s_112_, 0);
v_startInclusive_128_ = lean_ctor_get(v_s_112_, 1);
v___x_129_ = lean_nat_add(v_startInclusive_128_, v_pos_119_);
v___x_130_ = lean_string_utf8_get_fast(v_str_127_, v___x_129_);
v___x_131_ = 32;
v___x_132_ = lean_uint32_dec_eq(v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
uint32_t v___x_133_; uint8_t v___x_134_; 
v___x_133_ = 9;
v___x_134_ = lean_uint32_dec_eq(v___x_130_, v___x_133_);
if (v___x_134_ == 0)
{
lean_object* v___x_136_; 
lean_dec(v___x_129_);
lean_dec(v_maxCols_111_);
if (v_isShared_118_ == 0)
{
v___x_136_ = v___x_117_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_fst_114_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v_snd_115_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
return v___x_136_;
}
}
else
{
lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_165_; 
lean_inc(v_col_121_);
lean_inc(v_stop_120_);
lean_inc(v_pos_119_);
v_isSharedCheck_165_ = !lean_is_exclusive(v_fst_114_);
if (v_isSharedCheck_165_ == 0)
{
lean_object* v_unused_166_; lean_object* v_unused_167_; lean_object* v_unused_168_; 
v_unused_166_ = lean_ctor_get(v_fst_114_, 2);
lean_dec(v_unused_166_);
v_unused_167_ = lean_ctor_get(v_fst_114_, 1);
lean_dec(v_unused_167_);
v_unused_168_ = lean_ctor_get(v_fst_114_, 0);
lean_dec(v_unused_168_);
v___x_139_ = v_fst_114_;
v_isShared_140_ = v_isSharedCheck_165_;
goto v_resetjp_138_;
}
else
{
lean_dec(v_fst_114_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_165_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_141_ = lean_unsigned_to_nat(4u);
v___x_142_ = lean_nat_mod(v_col_121_, v___x_141_);
v___x_143_ = lean_nat_sub(v___x_141_, v___x_142_);
lean_dec(v___x_142_);
v___x_144_ = lean_nat_add(v_snd_115_, v___x_143_);
v___x_145_ = lean_nat_dec_lt(v_maxCols_111_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
lean_dec(v_pos_119_);
lean_dec(v_snd_115_);
v___x_146_ = lean_string_utf8_next_fast(v_str_127_, v___x_129_);
lean_dec(v___x_129_);
v___x_147_ = lean_nat_sub(v___x_146_, v_startInclusive_128_);
v___x_148_ = lean_nat_add(v_col_121_, v___x_143_);
lean_dec(v___x_143_);
lean_dec(v_col_121_);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 2, v___x_148_);
lean_ctor_set(v___x_139_, 0, v___x_147_);
v___x_150_ = v___x_139_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_stop_120_);
lean_ctor_set(v_reuseFailAlloc_155_, 2, v___x_148_);
v___x_150_ = v_reuseFailAlloc_155_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_152_; 
lean_ctor_set_uint8(v___x_150_, sizeof(void*)*3, v___x_145_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v___x_144_);
lean_ctor_set(v___x_117_, 0, v___x_150_);
v___x_152_ = v___x_117_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_150_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_144_);
v___x_152_ = v_reuseFailAlloc_154_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
v_a_113_ = v___x_152_;
goto _start;
}
}
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_159_; 
lean_dec(v___x_144_);
lean_dec(v___x_143_);
lean_dec(v___x_129_);
v___x_156_ = lean_nat_sub(v_maxCols_111_, v_snd_115_);
lean_dec(v_snd_115_);
v___x_157_ = lean_nat_add(v_col_121_, v___x_156_);
lean_dec(v___x_156_);
lean_dec(v_col_121_);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 2, v___x_157_);
v___x_159_ = v___x_139_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v_pos_119_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v_stop_120_);
lean_ctor_set(v_reuseFailAlloc_164_, 2, v___x_157_);
v___x_159_ = v_reuseFailAlloc_164_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
lean_object* v___x_161_; 
lean_ctor_set_uint8(v___x_159_, sizeof(void*)*3, v___x_145_);
lean_inc(v_maxCols_111_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v_maxCols_111_);
lean_ctor_set(v___x_117_, 0, v___x_159_);
v___x_161_ = v___x_117_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_maxCols_111_);
v___x_161_ = v_reuseFailAlloc_163_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
v_a_113_ = v___x_161_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_184_; 
lean_inc(v_col_121_);
lean_inc(v_stop_120_);
v_isSharedCheck_184_ = !lean_is_exclusive(v_fst_114_);
if (v_isSharedCheck_184_ == 0)
{
lean_object* v_unused_185_; lean_object* v_unused_186_; lean_object* v_unused_187_; 
v_unused_185_ = lean_ctor_get(v_fst_114_, 2);
lean_dec(v_unused_185_);
v_unused_186_ = lean_ctor_get(v_fst_114_, 1);
lean_dec(v_unused_186_);
v_unused_187_ = lean_ctor_get(v_fst_114_, 0);
lean_dec(v_unused_187_);
v___x_170_ = v_fst_114_;
v_isShared_171_ = v_isSharedCheck_184_;
goto v_resetjp_169_;
}
else
{
lean_dec(v_fst_114_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_184_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v___x_173_ = lean_nat_add(v_snd_115_, v___x_172_);
lean_dec(v_snd_115_);
v___x_174_ = lean_string_utf8_next_fast(v_str_127_, v___x_129_);
lean_dec(v___x_129_);
v___x_175_ = lean_nat_sub(v___x_174_, v_startInclusive_128_);
v___x_176_ = lean_nat_add(v_col_121_, v___x_172_);
lean_dec(v_col_121_);
if (v_isShared_171_ == 0)
{
lean_ctor_set(v___x_170_, 2, v___x_176_);
lean_ctor_set(v___x_170_, 0, v___x_175_);
v___x_178_ = v___x_170_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_stop_120_);
lean_ctor_set(v_reuseFailAlloc_183_, 2, v___x_176_);
v___x_178_ = v_reuseFailAlloc_183_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_180_; 
lean_ctor_set_uint8(v___x_178_, sizeof(void*)*3, v___x_126_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v___x_173_);
lean_ctor_set(v___x_117_, 0, v___x_178_);
v___x_180_ = v___x_117_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v___x_173_);
v___x_180_ = v_reuseFailAlloc_182_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
v_a_113_ = v___x_180_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_189_; 
lean_dec(v_maxCols_111_);
if (v_isShared_118_ == 0)
{
v___x_189_ = v___x_117_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_fst_114_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_snd_115_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg___boxed(lean_object* v_maxCols_192_, lean_object* v_s_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_192_, v_s_193_, v_a_194_);
lean_dec_ref(v_s_193_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(lean_object* v_s_196_, lean_object* v_c_197_, lean_object* v_maxCols_198_){
_start:
{
lean_object* v_cols_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v_fst_202_; lean_object* v_snd_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_210_; 
v_cols_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v_c_197_);
lean_ctor_set(v___x_200_, 1, v_cols_199_);
v___x_201_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_198_, v_s_196_, v___x_200_);
v_fst_202_ = lean_ctor_get(v___x_201_, 0);
v_snd_203_ = lean_ctor_get(v___x_201_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_201_);
if (v_isSharedCheck_210_ == 0)
{
v___x_205_ = v___x_201_;
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_snd_203_);
lean_inc(v_fst_202_);
lean_dec(v___x_201_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_208_; 
if (v_isShared_206_ == 0)
{
v___x_208_ = v___x_205_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_fst_202_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_snd_203_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped___boxed(lean_object* v_s_211_, lean_object* v_c_212_, lean_object* v_maxCols_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_211_, v_c_212_, v_maxCols_213_);
lean_dec_ref(v_s_211_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0(lean_object* v_maxCols_215_, lean_object* v_s_216_, lean_object* v_inst_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___redArg(v_maxCols_215_, v_s_216_, v_a_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0___boxed(lean_object* v_maxCols_220_, lean_object* v_s_221_, lean_object* v_inst_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped_spec__0(v_maxCols_220_, v_s_221_, v_inst_222_, v_a_223_);
lean_dec_ref(v_s_221_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(lean_object* v_s_225_, lean_object* v_c_226_){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v_fst_229_; lean_object* v___x_230_; 
v___x_227_ = lean_unsigned_to_nat(4u);
v___x_228_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_225_, v_c_226_, v___x_227_);
v_fst_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_fst_229_);
lean_dec_ref(v___x_228_);
v___x_230_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_225_, v_fst_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine___boxed(lean_object* v_s_231_, lean_object* v_c_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_231_, v_c_232_);
lean_dec_ref(v_s_231_);
return v_res_233_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0(uint32_t v_c_234_){
_start:
{
uint32_t v___x_235_; uint8_t v___x_236_; 
v___x_235_ = 32;
v___x_236_ = lean_uint32_dec_eq(v_c_234_, v___x_235_);
if (v___x_236_ == 0)
{
uint32_t v___x_237_; uint8_t v___x_238_; 
v___x_237_ = 9;
v___x_238_ = lean_uint32_dec_eq(v_c_234_, v___x_237_);
return v___x_238_;
}
else
{
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0___boxed(lean_object* v_c_239_){
_start:
{
uint32_t v_c_boxed_240_; uint8_t v_res_241_; lean_object* v_r_242_; 
v_c_boxed_240_ = lean_unbox_uint32(v_c_239_);
lean_dec(v_c_239_);
v_res_241_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___lam__0(v_c_boxed_240_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(lean_object* v_s_244_, lean_object* v_text_245_){
_start:
{
lean_object* v___f_246_; lean_object* v___x_247_; 
v___f_246_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___closed__0));
v___x_247_ = l_Lean_Markdown_trimTrailing(v_s_244_, v_text_245_, v___f_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs___boxed(lean_object* v_s_248_, lean_object* v_text_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_248_, v_text_249_);
lean_dec_ref(v_s_248_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(lean_object* v_upperBound_251_, lean_object* v_line_252_, lean_object* v_s_253_, lean_object* v_a_254_, lean_object* v_b_255_){
_start:
{
uint8_t v___x_256_; 
v___x_256_ = lean_nat_dec_lt(v_a_254_, v_upperBound_251_);
if (v___x_256_ == 0)
{
lean_dec(v_a_254_);
return v_b_255_;
}
else
{
lean_object* v_endExclusive_257_; uint8_t v___x_258_; 
v_endExclusive_257_ = lean_ctor_get(v_line_252_, 1);
v___x_258_ = lean_nat_dec_lt(v_b_255_, v_endExclusive_257_);
if (v___x_258_ == 0)
{
lean_dec(v_a_254_);
return v_b_255_;
}
else
{
lean_object* v_str_259_; lean_object* v_startInclusive_260_; lean_object* v___x_261_; uint32_t v___x_262_; uint32_t v___x_263_; uint8_t v___x_264_; 
v_str_259_ = lean_ctor_get(v_s_253_, 0);
v_startInclusive_260_ = lean_ctor_get(v_s_253_, 1);
v___x_261_ = lean_nat_add(v_startInclusive_260_, v_b_255_);
v___x_262_ = lean_string_utf8_get_fast(v_str_259_, v___x_261_);
v___x_263_ = 32;
v___x_264_ = lean_uint32_dec_eq(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
lean_dec(v___x_261_);
lean_dec(v_a_254_);
return v_b_255_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
lean_dec(v_b_255_);
v___x_265_ = lean_string_utf8_next_fast(v_str_259_, v___x_261_);
lean_dec(v___x_261_);
v___x_266_ = lean_nat_sub(v___x_265_, v_startInclusive_260_);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = lean_nat_add(v_a_254_, v___x_267_);
lean_dec(v_a_254_);
v_a_254_ = v___x_268_;
v_b_255_ = v___x_266_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg___boxed(lean_object* v_upperBound_270_, lean_object* v_line_271_, lean_object* v_s_272_, lean_object* v_a_273_, lean_object* v_b_274_){
_start:
{
lean_object* v_res_275_; 
v_res_275_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_upperBound_270_, v_line_271_, v_s_272_, v_a_273_, v_b_274_);
lean_dec_ref(v_s_272_);
lean_dec_ref(v_line_271_);
lean_dec(v_upperBound_270_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(lean_object* v_s_276_, lean_object* v_line_277_, lean_object* v_indent_278_){
_start:
{
lean_object* v_startInclusive_279_; lean_object* v_endExclusive_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v_startInclusive_279_ = lean_ctor_get(v_line_277_, 0);
lean_inc(v_startInclusive_279_);
v_endExclusive_280_ = lean_ctor_get(v_line_277_, 1);
lean_inc(v_endExclusive_280_);
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_indent_278_, v_line_277_, v_s_276_, v___x_281_, v_startInclusive_279_);
lean_dec_ref(v_line_277_);
v___x_283_ = l_Lean_Markdown_subsliceClamped___redArg(v___x_282_, v_endExclusive_280_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent___boxed(lean_object* v_s_284_, lean_object* v_line_285_, lean_object* v_indent_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(v_s_284_, v_line_285_, v_indent_286_);
lean_dec(v_indent_286_);
lean_dec_ref(v_s_284_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0(lean_object* v_upperBound_288_, lean_object* v_line_289_, lean_object* v_s_290_, lean_object* v_inst_291_, lean_object* v_R_292_, lean_object* v_a_293_, lean_object* v_b_294_, lean_object* v_c_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___redArg(v_upperBound_288_, v_line_289_, v_s_290_, v_a_293_, v_b_294_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0___boxed(lean_object* v_upperBound_297_, lean_object* v_line_298_, lean_object* v_s_299_, lean_object* v_inst_300_, lean_object* v_R_301_, lean_object* v_a_302_, lean_object* v_b_303_, lean_object* v_c_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent_spec__0(v_upperBound_297_, v_line_298_, v_s_299_, v_inst_300_, v_R_301_, v_a_302_, v_b_303_, v_c_304_);
lean_dec_ref(v_s_299_);
lean_dec_ref(v_line_298_);
lean_dec(v_upperBound_297_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(lean_object* v_s_306_, lean_object* v_text_307_, lean_object* v_p_308_, lean_object* v_lineStart_309_, lean_object* v_lines_310_){
_start:
{
lean_object* v___y_312_; lean_object* v_endExclusive_316_; uint8_t v___x_317_; 
v_endExclusive_316_ = lean_ctor_get(v_text_307_, 1);
v___x_317_ = lean_nat_dec_lt(v_p_308_, v_endExclusive_316_);
if (v___x_317_ == 0)
{
uint8_t v___x_318_; 
v___x_318_ = lean_nat_dec_lt(v_lineStart_309_, v_p_308_);
if (v___x_318_ == 0)
{
lean_dec(v_lineStart_309_);
lean_dec(v_p_308_);
return v_lines_310_;
}
else
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = l_Lean_Markdown_subsliceClamped___redArg(v_lineStart_309_, v_p_308_);
v___x_320_ = lean_array_push(v_lines_310_, v___x_319_);
return v___x_320_;
}
}
else
{
lean_object* v_str_321_; lean_object* v_startInclusive_322_; lean_object* v___x_329_; uint32_t v_c_330_; uint32_t v___x_331_; uint8_t v___x_332_; 
v_str_321_ = lean_ctor_get(v_s_306_, 0);
v_startInclusive_322_ = lean_ctor_get(v_s_306_, 1);
v___x_329_ = lean_nat_add(v_startInclusive_322_, v_p_308_);
v_c_330_ = lean_string_utf8_get_fast(v_str_321_, v___x_329_);
v___x_331_ = 10;
v___x_332_ = lean_uint32_dec_eq(v_c_330_, v___x_331_);
if (v___x_332_ == 0)
{
uint32_t v___x_333_; uint8_t v___x_334_; 
v___x_333_ = 13;
v___x_334_ = lean_uint32_dec_eq(v_c_330_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; 
lean_dec(v_p_308_);
v___x_335_ = lean_string_utf8_next_fast(v_str_321_, v___x_329_);
lean_dec(v___x_329_);
v___x_336_ = lean_nat_sub(v___x_335_, v_startInclusive_322_);
v_p_308_ = v___x_336_;
goto _start;
}
else
{
lean_dec(v___x_329_);
goto v___jp_323_;
}
}
else
{
lean_dec(v___x_329_);
goto v___jp_323_;
}
v___jp_323_:
{
lean_object* v___x_324_; 
v___x_324_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_306_, v_text_307_, v_p_308_);
if (!lean_is_scalar(v___x_324_))
{
lean_object* v_val_328_; 
v_val_328_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_val_328_);
lean_dec_ref_known(v___x_324_, 1);
v___y_312_ = v_val_328_;
goto v___jp_311_;
}
else
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_325_ = lean_nat_add(v_startInclusive_322_, v_p_308_);
v___x_326_ = lean_string_utf8_next_fast(v_str_321_, v___x_325_);
lean_dec(v___x_325_);
v___x_327_ = lean_nat_sub(v___x_326_, v_startInclusive_322_);
v___y_312_ = v___x_327_;
goto v___jp_311_;
}
}
}
v___jp_311_:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = l_Lean_Markdown_subsliceClamped___redArg(v_lineStart_309_, v_p_308_);
v___x_314_ = lean_array_push(v_lines_310_, v___x_313_);
lean_inc(v___y_312_);
v_p_308_ = v___y_312_;
v_lineStart_309_ = v___y_312_;
v_lines_310_ = v___x_314_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go___boxed(lean_object* v_s_338_, lean_object* v_text_339_, lean_object* v_p_340_, lean_object* v_lineStart_341_, lean_object* v_lines_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(v_s_338_, v_text_339_, v_p_340_, v_lineStart_341_, v_lines_342_);
lean_dec_ref(v_text_339_);
lean_dec_ref(v_s_338_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(lean_object* v_s_346_, lean_object* v_text_347_){
_start:
{
lean_object* v_startInclusive_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_startInclusive_348_ = lean_ctor_get(v_text_347_, 0);
lean_inc_n(v_startInclusive_348_, 2);
v___x_349_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___closed__0));
v___x_350_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines_go(v_s_346_, v_text_347_, v_startInclusive_348_, v_startInclusive_348_, v___x_349_);
lean_dec_ref(v_text_347_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines___boxed(lean_object* v_s_351_, lean_object* v_text_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(v_s_351_, v_text_352_);
lean_dec_ref(v_s_351_);
return v_res_353_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(lean_object* v_x_354_, lean_object* v_x_355_){
_start:
{
if (!lean_is_scalar(v_x_354_))
{
if (!lean_is_scalar(v_x_355_))
{
lean_object* v_val_359_; lean_object* v_val_360_; uint32_t v___x_361_; uint32_t v___x_362_; uint8_t v___x_363_; 
v_val_359_ = lean_ctor_get(v_x_354_, 0);
v_val_360_ = lean_ctor_get(v_x_355_, 0);
v___x_361_ = lean_unbox_uint32(v_val_359_);
v___x_362_ = lean_unbox_uint32(v_val_360_);
v___x_363_ = lean_uint32_dec_eq(v___x_361_, v___x_362_);
return v___x_363_;
}
else
{
uint8_t v___x_358_; 
v___x_358_ = 0;
return v___x_358_;
}
}
else
{
if (!lean_is_scalar(v_x_355_))
{
uint8_t v___x_357_; 
v___x_357_ = 0;
return v___x_357_;
}
else
{
uint8_t v___x_356_; 
v___x_356_ = 1;
return v___x_356_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0___boxed(lean_object* v_x_364_, lean_object* v_x_365_){
_start:
{
uint8_t v_res_366_; lean_object* v_r_367_; 
v_res_366_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v_x_364_, v_x_365_);
lean_dec(v_x_365_);
lean_dec(v_x_364_);
v_r_367_ = lean_box(v_res_366_);
return v_r_367_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_368_; lean_object* v___x_369_; 
v___x_368_ = 35;
v___x_369_ = lean_box_uint32(v___x_368_);
return v___x_369_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0___boxed__const__1;
v___x_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(lean_object* v_s_372_, lean_object* v_a_373_){
_start:
{
lean_object* v___y_375_; lean_object* v___y_376_; lean_object* v_fst_379_; lean_object* v_snd_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_430_; 
v_fst_379_ = lean_ctor_get(v_a_373_, 0);
v_snd_380_ = lean_ctor_get(v_a_373_, 1);
v_isSharedCheck_430_ = !lean_is_exclusive(v_a_373_);
if (v_isSharedCheck_430_ == 0)
{
v___x_382_ = v_a_373_;
v_isShared_383_ = v_isSharedCheck_430_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_snd_380_);
lean_inc(v_fst_379_);
lean_dec(v_a_373_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_430_;
goto v_resetjp_381_;
}
v___jp_374_:
{
lean_object* v___x_377_; 
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___y_376_);
lean_ctor_set(v___x_377_, 1, v___y_375_);
v_a_373_ = v___x_377_;
goto _start;
}
v_resetjp_381_:
{
lean_object* v_pos_389_; lean_object* v_stop_390_; lean_object* v_col_391_; lean_object* v___y_393_; uint8_t v___x_418_; 
v_pos_389_ = lean_ctor_get(v_fst_379_, 0);
v_stop_390_ = lean_ctor_get(v_fst_379_, 1);
v_col_391_ = lean_ctor_get(v_fst_379_, 2);
v___x_418_ = lean_nat_dec_lt(v_pos_389_, v_stop_390_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; 
v___x_419_ = lean_box(0);
v___y_393_ = v___x_419_;
goto v___jp_392_;
}
else
{
lean_object* v_str_420_; lean_object* v_startInclusive_421_; lean_object* v_endExclusive_422_; lean_object* v___x_423_; uint8_t v_decide_424_; 
v_str_420_ = lean_ctor_get(v_s_372_, 0);
v_startInclusive_421_ = lean_ctor_get(v_s_372_, 1);
v_endExclusive_422_ = lean_ctor_get(v_s_372_, 2);
v___x_423_ = lean_nat_sub(v_endExclusive_422_, v_startInclusive_421_);
v_decide_424_ = lean_nat_dec_eq(v_pos_389_, v___x_423_);
lean_dec(v___x_423_);
if (v_decide_424_ == 0)
{
lean_object* v___x_425_; uint32_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_425_ = lean_nat_add(v_startInclusive_421_, v_pos_389_);
v___x_426_ = lean_string_utf8_get_fast(v_str_420_, v___x_425_);
lean_dec(v___x_425_);
v___x_427_ = lean_box_uint32(v___x_426_);
v___x_428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_428_, 0, v___x_427_);
v___y_393_ = v___x_428_;
goto v___jp_392_;
}
else
{
lean_object* v___x_429_; 
v___x_429_ = lean_box(0);
v___y_393_ = v___x_429_;
goto v___jp_392_;
}
}
v___jp_384_:
{
lean_object* v___x_386_; 
if (v_isShared_383_ == 0)
{
v___x_386_ = v___x_382_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_fst_379_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_snd_380_);
v___x_386_ = v_reuseFailAlloc_388_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
lean_object* v___x_387_; 
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
return v___x_387_;
}
}
v___jp_392_:
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0);
v___x_395_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_393_, v___x_394_);
lean_dec(v___y_393_);
if (v___x_395_ == 0)
{
goto v___jp_384_;
}
else
{
lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_396_ = lean_unsigned_to_nat(7u);
v___x_397_ = lean_nat_dec_lt(v_snd_380_, v___x_396_);
if (v___x_397_ == 0)
{
goto v___jp_384_;
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; 
lean_del_object(v___x_382_);
v___x_398_ = lean_unsigned_to_nat(1u);
v___x_399_ = lean_nat_add(v_snd_380_, v___x_398_);
lean_dec(v_snd_380_);
v___x_400_ = lean_nat_dec_lt(v_pos_389_, v_stop_390_);
if (v___x_400_ == 0)
{
v___y_375_ = v___x_399_;
v___y_376_ = v_fst_379_;
goto v___jp_374_;
}
else
{
lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_414_; 
lean_inc(v_col_391_);
lean_inc(v_stop_390_);
lean_inc(v_pos_389_);
v_isSharedCheck_414_ = !lean_is_exclusive(v_fst_379_);
if (v_isSharedCheck_414_ == 0)
{
lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; 
v_unused_415_ = lean_ctor_get(v_fst_379_, 2);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_fst_379_, 1);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_fst_379_, 0);
lean_dec(v_unused_417_);
v___x_402_ = v_fst_379_;
v_isShared_403_ = v_isSharedCheck_414_;
goto v_resetjp_401_;
}
else
{
lean_dec(v_fst_379_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_414_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v_str_404_; lean_object* v_startInclusive_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v___x_410_; lean_object* v___x_412_; 
v_str_404_ = lean_ctor_get(v_s_372_, 0);
v_startInclusive_405_ = lean_ctor_get(v_s_372_, 1);
v___x_406_ = lean_nat_add(v_startInclusive_405_, v_pos_389_);
lean_dec(v_pos_389_);
v___x_407_ = lean_string_utf8_next_fast(v_str_404_, v___x_406_);
lean_dec(v___x_406_);
v___x_408_ = lean_nat_sub(v___x_407_, v_startInclusive_405_);
v___x_409_ = lean_nat_add(v_col_391_, v___x_398_);
lean_dec(v_col_391_);
v___x_410_ = 0;
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 2, v___x_409_);
lean_ctor_set(v___x_402_, 0, v___x_408_);
v___x_412_ = v___x_402_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_408_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_stop_390_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v___x_409_);
v___x_412_ = v_reuseFailAlloc_413_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_ctor_set_uint8(v___x_412_, sizeof(void*)*3, v___x_410_);
v___y_375_ = v___x_399_;
v___y_376_ = v___x_412_;
goto v___jp_374_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___boxed(lean_object* v_s_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_431_, v_a_432_);
lean_dec_ref(v_s_431_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(lean_object* v___x_434_, lean_object* v_s_435_, lean_object* v_a_436_){
_start:
{
uint8_t v___x_437_; 
v___x_437_ = lean_nat_dec_lt(v___x_434_, v_a_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; 
v___x_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_438_, 0, v_a_436_);
return v___x_438_;
}
else
{
lean_object* v___x_439_; 
v___x_439_ = l_String_Slice_Pos_prev_x3f(v_s_435_, v_a_436_);
if (!lean_is_scalar(v___x_439_))
{
lean_object* v_val_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_463_; 
v_val_441_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_463_ == 0)
{
v___x_443_ = v___x_439_;
v_isShared_444_ = v_isSharedCheck_463_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_val_441_);
lean_dec(v___x_439_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_463_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___y_446_; lean_object* v_str_453_; lean_object* v_startInclusive_454_; lean_object* v_endExclusive_455_; lean_object* v___x_456_; uint8_t v_decide_457_; 
v_str_453_ = lean_ctor_get(v_s_435_, 0);
v_startInclusive_454_ = lean_ctor_get(v_s_435_, 1);
v_endExclusive_455_ = lean_ctor_get(v_s_435_, 2);
v___x_456_ = lean_nat_sub(v_endExclusive_455_, v_startInclusive_454_);
v_decide_457_ = lean_nat_dec_eq(v_val_441_, v___x_456_);
lean_dec(v___x_456_);
if (v_decide_457_ == 0)
{
lean_object* v___x_458_; uint32_t v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_458_ = lean_nat_add(v_startInclusive_454_, v_val_441_);
v___x_459_ = lean_string_utf8_get_fast(v_str_453_, v___x_458_);
lean_dec(v___x_458_);
v___x_460_ = lean_box_uint32(v___x_459_);
v___x_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
v___y_446_ = v___x_461_;
goto v___jp_445_;
}
else
{
lean_object* v___x_462_; 
v___x_462_ = lean_box(0);
v___y_446_ = v___x_462_;
goto v___jp_445_;
}
v___jp_445_:
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg___closed__0);
v___x_448_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_446_, v___x_447_);
lean_dec(v___y_446_);
if (v___x_448_ == 0)
{
lean_object* v___x_450_; 
lean_dec(v_val_441_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 0, v_a_436_);
v___x_450_ = v___x_443_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_a_436_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
else
{
lean_del_object(v___x_443_);
lean_dec(v_a_436_);
v_a_436_ = v_val_441_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_440_; 
v___x_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_440_, 0, v_a_436_);
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg___boxed(lean_object* v___x_464_, lean_object* v_s_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v___x_464_, v_s_465_, v_a_466_);
lean_dec_ref(v_s_465_);
lean_dec(v___x_464_);
return v_res_467_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_468_; lean_object* v___x_469_; 
v___x_468_ = 32;
v___x_469_ = lean_box_uint32(v___x_468_);
return v___x_469_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0(void){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0___boxed__const__1;
v___x_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
return v___x_471_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_472_; lean_object* v___x_473_; 
v___x_472_ = 9;
v___x_473_ = lean_box_uint32(v___x_472_);
return v___x_473_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1(void){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1___boxed__const__1;
v___x_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(lean_object* v_s_476_, lean_object* v_line_477_){
_start:
{
lean_object* v_after_478_; lean_object* v_indent_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_590_; 
v_after_478_ = lean_ctor_get(v_line_477_, 0);
v_indent_479_ = lean_ctor_get(v_line_477_, 1);
v_isSharedCheck_590_ = !lean_is_exclusive(v_line_477_);
if (v_isSharedCheck_590_ == 0)
{
v___x_481_ = v_line_477_;
v_isShared_482_ = v_isSharedCheck_590_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_indent_479_);
lean_inc(v_after_478_);
lean_dec(v_line_477_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_590_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = lean_unsigned_to_nat(3u);
v___x_484_ = lean_nat_dec_le(v_indent_479_, v___x_483_);
lean_dec(v_indent_479_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; 
lean_del_object(v___x_481_);
lean_dec_ref(v_after_478_);
v___x_485_ = lean_box(0);
return v___x_485_;
}
else
{
lean_object* v_pos_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
v_pos_486_ = lean_ctor_get(v_after_478_, 0);
lean_inc(v_pos_486_);
v___x_487_ = lean_unsigned_to_nat(0u);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v___x_487_);
v___x_489_ = v___x_481_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_after_478_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v___x_487_);
v___x_489_ = v_reuseFailAlloc_589_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; 
v___x_490_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_476_, v___x_489_);
if (!lean_is_scalar(v___x_490_))
{
lean_object* v_val_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_588_; 
v_val_492_ = lean_ctor_get(v___x_490_, 0);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_588_ == 0)
{
v___x_494_ = v___x_490_;
v_isShared_495_ = v_isSharedCheck_588_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_val_492_);
lean_dec(v___x_490_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_588_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v_fst_496_; lean_object* v_snd_497_; lean_object* v___y_499_; lean_object* v_content_500_; lean_object* v_closeHashes_x3f_501_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; uint8_t v___x_527_; 
v_fst_496_ = lean_ctor_get(v_val_492_, 0);
lean_inc(v_fst_496_);
v_snd_497_ = lean_ctor_get(v_val_492_, 1);
lean_inc(v_snd_497_);
lean_dec(v_val_492_);
v___x_527_ = lean_nat_dec_lt(v___x_487_, v_snd_497_);
if (v___x_527_ == 0)
{
lean_object* v___x_528_; 
lean_dec(v_snd_497_);
lean_dec(v_fst_496_);
lean_del_object(v___x_494_);
lean_dec(v_pos_486_);
v___x_528_ = lean_box(0);
return v___x_528_;
}
else
{
lean_object* v___x_529_; uint8_t v___x_530_; 
v___x_529_ = lean_unsigned_to_nat(6u);
v___x_530_ = lean_nat_dec_le(v_snd_497_, v___x_529_);
if (v___x_530_ == 0)
{
lean_object* v___x_531_; 
lean_dec(v_snd_497_);
lean_dec(v_fst_496_);
lean_del_object(v___x_494_);
lean_dec(v_pos_486_);
v___x_531_ = lean_box(0);
return v___x_531_;
}
else
{
lean_object* v_pos_532_; lean_object* v_stop_533_; uint8_t v___x_575_; 
v_pos_532_ = lean_ctor_get(v_fst_496_, 0);
lean_inc(v_pos_532_);
v_stop_533_ = lean_ctor_get(v_fst_496_, 1);
v___x_575_ = lean_nat_dec_lt(v_pos_532_, v_stop_533_);
if (v___x_575_ == 0)
{
goto v___jp_534_;
}
else
{
lean_object* v_str_576_; lean_object* v_startInclusive_577_; lean_object* v_endExclusive_578_; lean_object* v___x_579_; uint8_t v_decide_580_; 
v_str_576_ = lean_ctor_get(v_s_476_, 0);
v_startInclusive_577_ = lean_ctor_get(v_s_476_, 1);
v_endExclusive_578_ = lean_ctor_get(v_s_476_, 2);
v___x_579_ = lean_nat_sub(v_endExclusive_578_, v_startInclusive_577_);
v_decide_580_ = lean_nat_dec_eq(v_pos_532_, v___x_579_);
lean_dec(v___x_579_);
if (v_decide_580_ == 0)
{
lean_object* v___x_581_; uint32_t v___x_582_; uint32_t v___x_583_; uint8_t v___x_584_; 
v___x_581_ = lean_nat_add(v_startInclusive_577_, v_pos_532_);
v___x_582_ = lean_string_utf8_get_fast(v_str_576_, v___x_581_);
lean_dec(v___x_581_);
v___x_583_ = 32;
v___x_584_ = lean_uint32_dec_eq(v___x_582_, v___x_583_);
if (v___x_584_ == 0)
{
uint32_t v___x_585_; uint8_t v___x_586_; 
v___x_585_ = 9;
v___x_586_ = lean_uint32_dec_eq(v___x_582_, v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; 
lean_dec(v_pos_532_);
lean_dec(v_snd_497_);
lean_dec(v_fst_496_);
lean_del_object(v___x_494_);
lean_dec(v_pos_486_);
v___x_587_ = lean_box(0);
return v___x_587_;
}
else
{
goto v___jp_534_;
}
}
else
{
goto v___jp_534_;
}
}
else
{
goto v___jp_534_;
}
}
v___jp_534_:
{
lean_object* v___x_535_; lean_object* v_fst_536_; lean_object* v_pos_537_; lean_object* v_stop_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v_endExclusive_541_; lean_object* v___x_542_; 
v___x_535_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_476_, v_fst_496_);
v_fst_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_fst_536_);
lean_dec_ref(v___x_535_);
v_pos_537_ = lean_ctor_get(v_fst_536_, 0);
lean_inc_n(v_pos_537_, 2);
v_stop_538_ = lean_ctor_get(v_fst_536_, 1);
lean_inc(v_stop_538_);
lean_dec(v_fst_536_);
v___x_539_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_537_, v_stop_538_);
v___x_540_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_476_, v___x_539_);
v_endExclusive_541_ = lean_ctor_get(v___x_540_, 1);
lean_inc(v_endExclusive_541_);
v___x_542_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v_pos_537_, v_s_476_, v_endExclusive_541_);
if (!lean_is_scalar(v___x_542_))
{
lean_object* v_val_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_574_; 
v_val_544_ = lean_ctor_get(v___x_542_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_542_);
if (v_isSharedCheck_574_ == 0)
{
v___x_546_ = v___x_542_;
v_isShared_547_ = v_isSharedCheck_574_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_val_544_);
lean_dec(v___x_542_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_574_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v___x_548_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_486_, v_pos_532_);
v___x_549_ = lean_box(0);
v___x_550_ = lean_nat_dec_lt(v_val_544_, v_endExclusive_541_);
if (v___x_550_ == 0)
{
lean_del_object(v___x_546_);
lean_dec(v_val_544_);
lean_dec(v_pos_537_);
v___y_499_ = v___x_548_;
v_content_500_ = v___x_540_;
v_closeHashes_x3f_501_ = v___x_549_;
goto v___jp_498_;
}
else
{
uint8_t v_decide_551_; 
v_decide_551_ = lean_nat_dec_eq(v_val_544_, v_pos_537_);
if (v_decide_551_ == 0)
{
lean_object* v___x_552_; 
lean_del_object(v___x_546_);
v___x_552_ = l_String_Slice_Pos_prev_x3f(v_s_476_, v_val_544_);
if (lean_obj_tag(v___x_552_) == 1)
{
lean_object* v_val_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_568_; 
lean_inc(v_endExclusive_541_);
v_val_553_ = lean_ctor_get(v___x_552_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_552_);
if (v_isSharedCheck_568_ == 0)
{
v___x_555_ = v___x_552_;
v_isShared_556_ = v_isSharedCheck_568_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_val_553_);
lean_dec(v___x_552_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_568_;
goto v_resetjp_554_;
}
v_resetjp_554_:
{
lean_object* v_str_557_; lean_object* v_startInclusive_558_; lean_object* v_endExclusive_559_; lean_object* v___x_560_; uint8_t v_decide_561_; 
v_str_557_ = lean_ctor_get(v_s_476_, 0);
v_startInclusive_558_ = lean_ctor_get(v_s_476_, 1);
v_endExclusive_559_ = lean_ctor_get(v_s_476_, 2);
v___x_560_ = lean_nat_sub(v_endExclusive_559_, v_startInclusive_558_);
v_decide_561_ = lean_nat_dec_eq(v_val_553_, v___x_560_);
lean_dec(v___x_560_);
if (v_decide_561_ == 0)
{
lean_object* v___x_562_; uint32_t v___x_563_; lean_object* v___x_564_; lean_object* v___x_566_; 
v___x_562_ = lean_nat_add(v_startInclusive_558_, v_val_553_);
lean_dec(v_val_553_);
v___x_563_ = lean_string_utf8_get_fast(v_str_557_, v___x_562_);
lean_dec(v___x_562_);
v___x_564_ = lean_box_uint32(v___x_563_);
if (v_isShared_556_ == 0)
{
lean_ctor_set(v___x_555_, 0, v___x_564_);
v___x_566_ = v___x_555_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_564_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
v___y_516_ = v_val_544_;
v___y_517_ = v___x_540_;
v___y_518_ = v_endExclusive_541_;
v___y_519_ = v___x_549_;
v___y_520_ = v___x_548_;
v___y_521_ = v_pos_537_;
v___y_522_ = v___x_566_;
goto v___jp_515_;
}
}
else
{
lean_del_object(v___x_555_);
lean_dec(v_val_553_);
v___y_516_ = v_val_544_;
v___y_517_ = v___x_540_;
v___y_518_ = v_endExclusive_541_;
v___y_519_ = v___x_549_;
v___y_520_ = v___x_548_;
v___y_521_ = v_pos_537_;
v___y_522_ = v___x_549_;
goto v___jp_515_;
}
}
}
else
{
lean_dec(v___x_552_);
lean_dec(v_val_544_);
lean_dec(v_pos_537_);
v___y_499_ = v___x_548_;
v_content_500_ = v___x_540_;
v_closeHashes_x3f_501_ = v___x_549_;
goto v___jp_498_;
}
}
else
{
lean_object* v___x_569_; lean_object* v___x_571_; 
lean_inc(v_endExclusive_541_);
lean_dec_ref(v___x_540_);
lean_inc(v_val_544_);
v___x_569_ = l_Lean_Markdown_subsliceClamped___redArg(v_val_544_, v_endExclusive_541_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 0, v___x_569_);
v___x_571_ = v___x_546_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_569_);
v___x_571_ = v_reuseFailAlloc_573_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_537_, v_val_544_);
v___y_499_ = v___x_548_;
v_content_500_ = v___x_572_;
v_closeHashes_x3f_501_ = v___x_571_;
goto v___jp_498_;
}
}
}
}
}
else
{
lean_object* v___x_543_; 
lean_dec_ref(v___x_540_);
lean_dec(v_pos_537_);
lean_dec(v_pos_532_);
lean_dec(v_snd_497_);
lean_del_object(v___x_494_);
lean_dec(v_pos_486_);
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
}
}
v___jp_498_:
{
lean_object* v___x_502_; lean_object* v___x_504_; 
v___x_502_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_502_, 0, v_snd_497_);
lean_ctor_set(v___x_502_, 1, v___y_499_);
lean_ctor_set(v___x_502_, 2, v_content_500_);
lean_ctor_set(v___x_502_, 3, v_closeHashes_x3f_501_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 0, v___x_502_);
v___x_504_ = v___x_494_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_502_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
v___jp_506_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
lean_inc(v___y_507_);
v___x_511_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_507_, v___y_508_);
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
v___x_513_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_510_, v___y_507_);
v___x_514_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_476_, v___x_513_);
v___y_499_ = v___y_509_;
v_content_500_ = v___x_514_;
v_closeHashes_x3f_501_ = v___x_512_;
goto v___jp_498_;
}
v___jp_515_:
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__0);
v___x_524_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___closed__1);
v___x_526_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_522_, v___x_525_);
lean_dec(v___y_522_);
if (v___x_526_ == 0)
{
lean_dec(v___y_521_);
lean_dec(v___y_518_);
lean_dec(v___y_516_);
v___y_499_ = v___y_520_;
v_content_500_ = v___y_517_;
v_closeHashes_x3f_501_ = v___y_519_;
goto v___jp_498_;
}
else
{
lean_dec(v___y_519_);
lean_dec_ref(v___y_517_);
v___y_507_ = v___y_516_;
v___y_508_ = v___y_518_;
v___y_509_ = v___y_520_;
v___y_510_ = v___y_521_;
goto v___jp_506_;
}
}
else
{
lean_dec(v___y_522_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_517_);
v___y_507_ = v___y_516_;
v___y_508_ = v___y_518_;
v___y_509_ = v___y_520_;
v___y_510_ = v___y_521_;
goto v___jp_506_;
}
}
}
}
else
{
lean_object* v___x_491_; 
lean_dec(v_pos_486_);
v___x_491_ = lean_box(0);
return v___x_491_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f___boxed(lean_object* v_s_591_, lean_object* v_line_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_591_, v_line_592_);
lean_dec_ref(v_s_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1(lean_object* v_s_594_, lean_object* v_inst_595_, lean_object* v_a_596_){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___redArg(v_s_594_, v_a_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1___boxed(lean_object* v_s_598_, lean_object* v_inst_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__1(v_s_598_, v_inst_599_, v_a_600_);
lean_dec_ref(v_s_598_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2(lean_object* v___x_602_, lean_object* v_s_603_, lean_object* v_inst_604_, lean_object* v_a_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___redArg(v___x_602_, v_s_603_, v_a_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2___boxed(lean_object* v___x_607_, lean_object* v_s_608_, lean_object* v_inst_609_, lean_object* v_a_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__2(v___x_607_, v_s_608_, v_inst_609_, v_a_610_);
lean_dec_ref(v_s_608_);
lean_dec(v___x_607_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg(lean_object* v_x_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = lean_obj_tag_nat(v_x_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg___boxed(lean_object* v_x_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___redArg(v_x_614_);
lean_dec(v_x_614_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl(lean_object* v_s_616_, lean_object* v_x_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = lean_obj_tag_nat(v_x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl___boxed(lean_object* v_s_619_, lean_object* v_x_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorIdx___impl(v_s_619_, v_x_620_);
lean_dec(v_x_620_);
lean_dec_ref(v_s_619_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(lean_object* v_t_622_, lean_object* v_k_623_){
_start:
{
if (lean_obj_tag(v_t_622_) == 1)
{
lean_object* v_pos_624_; lean_object* v___x_625_; 
v_pos_624_ = lean_ctor_get(v_t_622_, 0);
lean_inc(v_pos_624_);
lean_dec_ref_known(v_t_622_, 1);
v___x_625_ = lean_apply_1(v_k_623_, v_pos_624_);
return v___x_625_;
}
else
{
lean_dec(v_t_622_);
return v_k_623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim(lean_object* v_s_626_, lean_object* v_motive_627_, lean_object* v_ctorIdx_628_, lean_object* v_t_629_, lean_object* v_h_630_, lean_object* v_k_631_){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_629_, v_k_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___boxed(lean_object* v_s_633_, lean_object* v_motive_634_, lean_object* v_ctorIdx_635_, lean_object* v_t_636_, lean_object* v_h_637_, lean_object* v_k_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim(v_s_633_, v_motive_634_, v_ctorIdx_635_, v_t_636_, v_h_637_, v_k_638_);
lean_dec(v_ctorIdx_635_);
lean_dec_ref(v_s_633_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___redArg(lean_object* v_t_640_, lean_object* v_isBreak_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_640_, v_isBreak_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim(lean_object* v_s_643_, lean_object* v_motive_644_, lean_object* v_t_645_, lean_object* v_h_646_, lean_object* v_isBreak_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_645_, v_isBreak_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim___boxed(lean_object* v_s_649_, lean_object* v_motive_650_, lean_object* v_t_651_, lean_object* v_h_652_, lean_object* v_isBreak_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_isBreak_elim(v_s_649_, v_motive_650_, v_t_651_, v_h_652_, v_isBreak_653_);
lean_dec_ref(v_s_649_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___redArg(lean_object* v_t_655_, lean_object* v_failsAt_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_655_, v_failsAt_656_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim(lean_object* v_s_658_, lean_object* v_motive_659_, lean_object* v_t_660_, lean_object* v_h_661_, lean_object* v_failsAt_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_660_, v_failsAt_662_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim___boxed(lean_object* v_s_664_, lean_object* v_motive_665_, lean_object* v_t_666_, lean_object* v_h_667_, lean_object* v_failsAt_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_failsAt_elim(v_s_664_, v_motive_665_, v_t_666_, v_h_667_, v_failsAt_668_);
lean_dec_ref(v_s_664_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___redArg(lean_object* v_t_670_, lean_object* v_notCandidate_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_670_, v_notCandidate_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim(lean_object* v_s_673_, lean_object* v_motive_674_, lean_object* v_t_675_, lean_object* v_h_676_, lean_object* v_notCandidate_677_){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_ctorElim___redArg(v_t_675_, v_notCandidate_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim___boxed(lean_object* v_s_679_, lean_object* v_motive_680_, lean_object* v_t_681_, lean_object* v_h_682_, lean_object* v_notCandidate_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ThematicBreakCheck_notCandidate_elim(v_s_679_, v_motive_680_, v_t_681_, v_h_682_, v_notCandidate_683_);
lean_dec_ref(v_s_679_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(lean_object* v_s_685_, uint32_t v___x_686_, uint8_t v___y_687_, lean_object* v_a_688_){
_start:
{
lean_object* v_snd_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_754_; 
v_snd_689_ = lean_ctor_get(v_a_688_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_a_688_);
if (v_isSharedCheck_754_ == 0)
{
lean_object* v_unused_755_; 
v_unused_755_ = lean_ctor_get(v_a_688_, 0);
lean_dec(v_unused_755_);
v___x_691_ = v_a_688_;
v_isShared_692_ = v_isSharedCheck_754_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_snd_689_);
lean_dec(v_a_688_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_754_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v_fst_693_; lean_object* v_snd_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_753_; 
v_fst_693_ = lean_ctor_get(v_snd_689_, 0);
v_snd_694_ = lean_ctor_get(v_snd_689_, 1);
v_isSharedCheck_753_ = !lean_is_exclusive(v_snd_689_);
if (v_isSharedCheck_753_ == 0)
{
v___x_696_ = v_snd_689_;
v_isShared_697_ = v_isSharedCheck_753_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_snd_694_);
lean_inc(v_fst_693_);
lean_dec(v_snd_689_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_753_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v_pos_698_; lean_object* v_stop_699_; lean_object* v_col_700_; lean_object* v___x_701_; uint8_t v___x_709_; 
v_pos_698_ = lean_ctor_get(v_fst_693_, 0);
v_stop_699_ = lean_ctor_get(v_fst_693_, 1);
v_col_700_ = lean_ctor_get(v_fst_693_, 2);
v___x_701_ = lean_box(0);
v___x_709_ = lean_nat_dec_lt(v_pos_698_, v_stop_699_);
if (v___x_709_ == 0)
{
goto v___jp_702_;
}
else
{
lean_object* v_str_710_; lean_object* v_startInclusive_711_; lean_object* v_endExclusive_712_; lean_object* v___x_713_; uint8_t v_decide_714_; 
v_str_710_ = lean_ctor_get(v_s_685_, 0);
v_startInclusive_711_ = lean_ctor_get(v_s_685_, 1);
v_endExclusive_712_ = lean_ctor_get(v_s_685_, 2);
v___x_713_ = lean_nat_sub(v_endExclusive_712_, v_startInclusive_711_);
v_decide_714_ = lean_nat_dec_eq(v_pos_698_, v___x_713_);
lean_dec(v___x_713_);
if (v_decide_714_ == 0)
{
lean_object* v___x_715_; uint32_t v___x_716_; uint8_t v___x_717_; 
lean_del_object(v___x_696_);
lean_del_object(v___x_691_);
v___x_715_ = lean_nat_add(v_startInclusive_711_, v_pos_698_);
v___x_716_ = lean_string_utf8_get_fast(v_str_710_, v___x_715_);
v___x_717_ = lean_uint32_dec_eq(v___x_716_, v___x_686_);
if (v___x_717_ == 0)
{
uint32_t v___x_727_; uint8_t v___x_728_; 
v___x_727_ = 32;
v___x_728_ = lean_uint32_dec_eq(v___x_716_, v___x_727_);
if (v___x_728_ == 0)
{
uint32_t v___x_729_; uint8_t v___x_730_; 
v___x_729_ = 9;
v___x_730_ = lean_uint32_dec_eq(v___x_716_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
lean_dec(v___x_715_);
lean_inc(v_pos_698_);
v___x_731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_731_, 0, v_pos_698_);
v___x_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v_fst_693_);
lean_ctor_set(v___x_733_, 1, v_snd_694_);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_732_);
lean_ctor_set(v___x_734_, 1, v___x_733_);
return v___x_734_;
}
else
{
lean_inc(v_col_700_);
lean_inc(v_stop_699_);
lean_dec(v_fst_693_);
goto v___jp_718_;
}
}
else
{
lean_inc(v_col_700_);
lean_inc(v_stop_699_);
lean_dec(v_fst_693_);
goto v___jp_718_;
}
}
else
{
lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_749_; 
lean_inc(v_col_700_);
lean_inc(v_stop_699_);
v_isSharedCheck_749_ = !lean_is_exclusive(v_fst_693_);
if (v_isSharedCheck_749_ == 0)
{
lean_object* v_unused_750_; lean_object* v_unused_751_; lean_object* v_unused_752_; 
v_unused_750_ = lean_ctor_get(v_fst_693_, 2);
lean_dec(v_unused_750_);
v_unused_751_ = lean_ctor_get(v_fst_693_, 1);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_fst_693_, 0);
lean_dec(v_unused_752_);
v___x_736_ = v_fst_693_;
v_isShared_737_ = v_isSharedCheck_749_;
goto v_resetjp_735_;
}
else
{
lean_dec(v_fst_693_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_749_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_738_ = lean_unsigned_to_nat(1u);
v___x_739_ = lean_nat_add(v_snd_694_, v___x_738_);
lean_dec(v_snd_694_);
v___x_740_ = lean_string_utf8_next_fast(v_str_710_, v___x_715_);
lean_dec(v___x_715_);
v___x_741_ = lean_nat_sub(v___x_740_, v_startInclusive_711_);
v___x_742_ = lean_nat_add(v_col_700_, v___x_738_);
lean_dec(v_col_700_);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 2, v___x_742_);
lean_ctor_set(v___x_736_, 0, v___x_741_);
v___x_744_ = v___x_736_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_stop_699_);
lean_ctor_set(v_reuseFailAlloc_748_, 2, v___x_742_);
v___x_744_ = v_reuseFailAlloc_748_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_745_; lean_object* v___x_746_; 
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*3, v___y_687_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v___x_739_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v___x_701_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
v_a_688_ = v___x_746_;
goto _start;
}
}
}
v___jp_718_:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_719_ = lean_string_utf8_next_fast(v_str_710_, v___x_715_);
lean_dec(v___x_715_);
v___x_720_ = lean_nat_sub(v___x_719_, v_startInclusive_711_);
v___x_721_ = lean_unsigned_to_nat(1u);
v___x_722_ = lean_nat_add(v_col_700_, v___x_721_);
lean_dec(v_col_700_);
v___x_723_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_723_, 0, v___x_720_);
lean_ctor_set(v___x_723_, 1, v_stop_699_);
lean_ctor_set(v___x_723_, 2, v___x_722_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*3, v___x_717_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v_snd_694_);
v___x_725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_701_);
lean_ctor_set(v___x_725_, 1, v___x_724_);
v_a_688_ = v___x_725_;
goto _start;
}
}
else
{
goto v___jp_702_;
}
}
v___jp_702_:
{
lean_object* v___x_704_; 
if (v_isShared_697_ == 0)
{
v___x_704_ = v___x_696_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v_fst_693_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v_snd_694_);
v___x_704_ = v_reuseFailAlloc_708_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
lean_object* v___x_706_; 
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 1, v___x_704_);
lean_ctor_set(v___x_691_, 0, v___x_701_);
v___x_706_ = v___x_691_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg___boxed(lean_object* v_s_756_, lean_object* v___x_757_, lean_object* v___y_758_, lean_object* v_a_759_){
_start:
{
uint32_t v___x_2311__boxed_760_; uint8_t v___y_2312__boxed_761_; lean_object* v_res_762_; 
v___x_2311__boxed_760_ = lean_unbox_uint32(v___x_757_);
lean_dec(v___x_757_);
v___y_2312__boxed_761_ = lean_unbox(v___y_758_);
v_res_762_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_756_, v___x_2311__boxed_760_, v___y_2312__boxed_761_, v_a_759_);
lean_dec_ref(v_s_756_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(lean_object* v_s_763_, lean_object* v_line_764_){
_start:
{
lean_object* v_after_765_; lean_object* v_indent_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_811_; 
v_after_765_ = lean_ctor_get(v_line_764_, 0);
v_indent_766_ = lean_ctor_get(v_line_764_, 1);
v_isSharedCheck_811_ = !lean_is_exclusive(v_line_764_);
if (v_isSharedCheck_811_ == 0)
{
v___x_768_ = v_line_764_;
v_isShared_769_ = v_isSharedCheck_811_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_indent_766_);
lean_inc(v_after_765_);
lean_dec(v_line_764_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_811_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = lean_unsigned_to_nat(4u);
v___x_771_ = lean_nat_dec_le(v___x_770_, v_indent_766_);
lean_dec(v_indent_766_);
if (v___x_771_ == 0)
{
lean_object* v_pos_772_; lean_object* v_stop_773_; uint8_t v___x_774_; 
v_pos_772_ = lean_ctor_get(v_after_765_, 0);
v_stop_773_ = lean_ctor_get(v_after_765_, 1);
v___x_774_ = lean_nat_dec_lt(v_pos_772_, v_stop_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; 
lean_del_object(v___x_768_);
lean_dec_ref(v_after_765_);
v___x_775_ = lean_box(2);
return v___x_775_;
}
else
{
lean_object* v_str_776_; lean_object* v_startInclusive_777_; lean_object* v_endExclusive_778_; lean_object* v___x_779_; uint8_t v_decide_780_; 
v_str_776_ = lean_ctor_get(v_s_763_, 0);
v_startInclusive_777_ = lean_ctor_get(v_s_763_, 1);
v_endExclusive_778_ = lean_ctor_get(v_s_763_, 2);
v___x_779_ = lean_nat_sub(v_endExclusive_778_, v_startInclusive_777_);
v_decide_780_ = lean_nat_dec_eq(v_pos_772_, v___x_779_);
lean_dec(v___x_779_);
if (v_decide_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_782_; uint32_t v___x_783_; uint8_t v___y_785_; uint32_t v___x_802_; uint8_t v___x_803_; 
v___x_781_ = lean_unsigned_to_nat(3u);
v___x_782_ = lean_nat_add(v_startInclusive_777_, v_pos_772_);
v___x_783_ = lean_string_utf8_get_fast(v_str_776_, v___x_782_);
lean_dec(v___x_782_);
v___x_802_ = 42;
v___x_803_ = lean_uint32_dec_eq(v___x_783_, v___x_802_);
if (v___x_803_ == 0)
{
uint32_t v___x_804_; uint8_t v___x_805_; 
v___x_804_ = 45;
v___x_805_ = lean_uint32_dec_eq(v___x_783_, v___x_804_);
if (v___x_805_ == 0)
{
uint32_t v___x_806_; uint8_t v___x_807_; 
v___x_806_ = 95;
v___x_807_ = lean_uint32_dec_eq(v___x_783_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; 
lean_del_object(v___x_768_);
lean_dec_ref(v_after_765_);
v___x_808_ = lean_box(2);
return v___x_808_;
}
else
{
v___y_785_ = v___x_771_;
goto v___jp_784_;
}
}
else
{
v___y_785_ = v___x_771_;
goto v___jp_784_;
}
}
else
{
v___y_785_ = v___x_771_;
goto v___jp_784_;
}
v___jp_784_:
{
lean_object* v_markerCount_786_; lean_object* v___x_787_; lean_object* v___x_789_; 
v_markerCount_786_ = lean_unsigned_to_nat(0u);
v___x_787_ = lean_box(0);
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 1, v_markerCount_786_);
v___x_789_ = v___x_768_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_after_765_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_markerCount_786_);
v___x_789_ = v_reuseFailAlloc_801_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v_fst_792_; 
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v___x_787_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_763_, v___x_783_, v___y_785_, v___x_790_);
v_fst_792_ = lean_ctor_get(v___x_791_, 0);
if (!lean_is_scalar(v_fst_792_))
{
lean_object* v_val_800_; 
lean_inc_ref(v_fst_792_);
lean_dec_ref(v___x_791_);
v_val_800_ = lean_ctor_get(v_fst_792_, 0);
lean_inc(v_val_800_);
lean_dec_ref_known(v_fst_792_, 1);
return v_val_800_;
}
else
{
lean_object* v_snd_793_; lean_object* v_fst_794_; lean_object* v_snd_795_; uint8_t v___x_796_; 
v_snd_793_ = lean_ctor_get(v___x_791_, 1);
lean_inc(v_snd_793_);
lean_dec_ref(v___x_791_);
v_fst_794_ = lean_ctor_get(v_snd_793_, 0);
lean_inc(v_fst_794_);
v_snd_795_ = lean_ctor_get(v_snd_793_, 1);
lean_inc(v_snd_795_);
lean_dec(v_snd_793_);
v___x_796_ = lean_nat_dec_le(v___x_781_, v_snd_795_);
lean_dec(v_snd_795_);
if (v___x_796_ == 0)
{
lean_object* v_pos_797_; lean_object* v___x_798_; 
v_pos_797_ = lean_ctor_get(v_fst_794_, 0);
lean_inc(v_pos_797_);
lean_dec(v_fst_794_);
v___x_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_798_, 0, v_pos_797_);
return v___x_798_;
}
else
{
lean_object* v___x_799_; 
lean_dec(v_fst_794_);
v___x_799_ = lean_box(0);
return v___x_799_;
}
}
}
}
}
else
{
lean_object* v___x_809_; 
lean_del_object(v___x_768_);
lean_dec_ref(v_after_765_);
v___x_809_ = lean_box(2);
return v___x_809_;
}
}
}
else
{
lean_object* v___x_810_; 
lean_del_object(v___x_768_);
lean_dec_ref(v_after_765_);
v___x_810_ = lean_box(2);
return v___x_810_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak___boxed(lean_object* v_s_812_, lean_object* v_line_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_812_, v_line_813_);
lean_dec_ref(v_s_812_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0(lean_object* v_s_815_, uint32_t v___x_816_, uint8_t v___y_817_, lean_object* v_inst_818_, lean_object* v_a_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___redArg(v_s_815_, v___x_816_, v___y_817_, v_a_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0___boxed(lean_object* v_s_821_, lean_object* v___x_822_, lean_object* v___y_823_, lean_object* v_inst_824_, lean_object* v_a_825_){
_start:
{
uint32_t v___x_2505__boxed_826_; uint8_t v___y_2506__boxed_827_; lean_object* v_res_828_; 
v___x_2505__boxed_826_ = lean_unbox_uint32(v___x_822_);
lean_dec(v___x_822_);
v___y_2506__boxed_827_ = lean_unbox(v___y_823_);
v_res_828_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak_spec__0(v_s_821_, v___x_2505__boxed_826_, v___y_2506__boxed_827_, v_inst_824_, v_a_825_);
lean_dec_ref(v_s_821_);
return v_res_828_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(lean_object* v_s_829_, lean_object* v_line_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_829_, v_line_830_);
if (lean_obj_tag(v___x_831_) == 0)
{
uint8_t v___x_832_; 
v___x_832_ = 1;
return v___x_832_;
}
else
{
uint8_t v___x_833_; 
lean_dec(v___x_831_);
v___x_833_ = 0;
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak___boxed(lean_object* v_s_834_, lean_object* v_line_835_){
_start:
{
uint8_t v_res_836_; lean_object* v_r_837_; 
v_res_836_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_834_, v_line_835_);
lean_dec_ref(v_s_834_);
v_r_837_ = lean_box(v_res_836_);
return v_r_837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(lean_object* v_s_838_, uint32_t v___x_839_, lean_object* v___x_840_, lean_object* v___x_841_, lean_object* v_a_842_){
_start:
{
lean_object* v_fst_843_; lean_object* v_snd_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_883_; 
v_fst_843_ = lean_ctor_get(v_a_842_, 0);
v_snd_844_ = lean_ctor_get(v_a_842_, 1);
v_isSharedCheck_883_ = !lean_is_exclusive(v_a_842_);
if (v_isSharedCheck_883_ == 0)
{
v___x_846_ = v_a_842_;
v_isShared_847_ = v_isSharedCheck_883_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_snd_844_);
lean_inc(v_fst_843_);
lean_dec(v_a_842_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_883_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v_pos_848_; lean_object* v_stop_849_; lean_object* v_col_850_; uint8_t v___x_851_; 
v_pos_848_ = lean_ctor_get(v_fst_843_, 0);
v_stop_849_ = lean_ctor_get(v_fst_843_, 1);
v_col_850_ = lean_ctor_get(v_fst_843_, 2);
v___x_851_ = lean_nat_dec_lt(v_pos_848_, v_stop_849_);
if (v___x_851_ == 0)
{
lean_object* v___x_853_; 
if (v_isShared_847_ == 0)
{
v___x_853_ = v___x_846_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_fst_843_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_snd_844_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
else
{
lean_object* v_str_855_; lean_object* v_startInclusive_856_; lean_object* v___x_857_; uint32_t v___x_858_; uint8_t v___x_859_; 
v_str_855_ = lean_ctor_get(v_s_838_, 0);
v_startInclusive_856_ = lean_ctor_get(v_s_838_, 1);
v___x_857_ = lean_nat_add(v_startInclusive_856_, v_pos_848_);
v___x_858_ = lean_string_utf8_get_fast(v_str_855_, v___x_857_);
v___x_859_ = lean_uint32_dec_eq(v___x_858_, v___x_839_);
if (v___x_859_ == 0)
{
lean_object* v___x_861_; 
lean_dec(v___x_857_);
if (v_isShared_847_ == 0)
{
v___x_861_ = v___x_846_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_fst_843_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_snd_844_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
else
{
lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_879_; 
lean_inc(v_col_850_);
lean_inc(v_stop_849_);
v_isSharedCheck_879_ = !lean_is_exclusive(v_fst_843_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; lean_object* v_unused_881_; lean_object* v_unused_882_; 
v_unused_880_ = lean_ctor_get(v_fst_843_, 2);
lean_dec(v_unused_880_);
v_unused_881_ = lean_ctor_get(v_fst_843_, 1);
lean_dec(v_unused_881_);
v_unused_882_ = lean_ctor_get(v_fst_843_, 0);
lean_dec(v_unused_882_);
v___x_864_ = v_fst_843_;
v_isShared_865_ = v_isSharedCheck_879_;
goto v_resetjp_863_;
}
else
{
lean_dec(v_fst_843_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_879_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
uint8_t v_decide_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_873_; 
v_decide_866_ = lean_nat_dec_eq(v___x_840_, v___x_841_);
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_nat_add(v_snd_844_, v___x_867_);
lean_dec(v_snd_844_);
v___x_869_ = lean_string_utf8_next_fast(v_str_855_, v___x_857_);
lean_dec(v___x_857_);
v___x_870_ = lean_nat_sub(v___x_869_, v_startInclusive_856_);
v___x_871_ = lean_nat_add(v_col_850_, v___x_867_);
lean_dec(v_col_850_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 2, v___x_871_);
lean_ctor_set(v___x_864_, 0, v___x_870_);
v___x_873_ = v___x_864_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_stop_849_);
lean_ctor_set(v_reuseFailAlloc_878_, 2, v___x_871_);
v___x_873_ = v_reuseFailAlloc_878_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
lean_ctor_set_uint8(v___x_873_, sizeof(void*)*3, v_decide_866_);
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 1, v___x_868_);
lean_ctor_set(v___x_846_, 0, v___x_873_);
v___x_875_ = v___x_846_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_868_);
v___x_875_ = v_reuseFailAlloc_877_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
v_a_842_ = v___x_875_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg___boxed(lean_object* v_s_884_, lean_object* v___x_885_, lean_object* v___x_886_, lean_object* v___x_887_, lean_object* v_a_888_){
_start:
{
uint32_t v___x_2744__boxed_889_; lean_object* v_res_890_; 
v___x_2744__boxed_889_ = lean_unbox_uint32(v___x_885_);
lean_dec(v___x_885_);
v_res_890_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_884_, v___x_2744__boxed_889_, v___x_886_, v___x_887_, v_a_888_);
lean_dec(v___x_887_);
lean_dec(v___x_886_);
lean_dec_ref(v_s_884_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(lean_object* v_s_891_, lean_object* v___x_892_, lean_object* v___x_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_fst_895_; lean_object* v_snd_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_928_; 
v_fst_895_ = lean_ctor_get(v_a_894_, 0);
v_snd_896_ = lean_ctor_get(v_a_894_, 1);
v_isSharedCheck_928_ = !lean_is_exclusive(v_a_894_);
if (v_isSharedCheck_928_ == 0)
{
v___x_898_ = v_a_894_;
v_isShared_899_ = v_isSharedCheck_928_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_snd_896_);
lean_inc(v_fst_895_);
lean_dec(v_a_894_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_928_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v_pos_900_; lean_object* v_stop_901_; lean_object* v_col_902_; uint8_t v___x_903_; 
v_pos_900_ = lean_ctor_get(v_fst_895_, 0);
v_stop_901_ = lean_ctor_get(v_fst_895_, 1);
v_col_902_ = lean_ctor_get(v_fst_895_, 2);
v___x_903_ = lean_nat_dec_lt(v_pos_900_, v_stop_901_);
if (v___x_903_ == 0)
{
lean_object* v___x_905_; 
if (v_isShared_899_ == 0)
{
v___x_905_ = v___x_898_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v_fst_895_);
lean_ctor_set(v_reuseFailAlloc_906_, 1, v_snd_896_);
v___x_905_ = v_reuseFailAlloc_906_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
return v___x_905_;
}
}
else
{
lean_object* v_str_907_; lean_object* v_startInclusive_908_; uint8_t v_decide_909_; lean_object* v___x_910_; uint32_t v___x_922_; uint32_t v___x_923_; uint8_t v___x_924_; 
v_str_907_ = lean_ctor_get(v_s_891_, 0);
v_startInclusive_908_ = lean_ctor_get(v_s_891_, 1);
v_decide_909_ = lean_nat_dec_eq(v___x_892_, v___x_893_);
v___x_910_ = lean_nat_add(v_startInclusive_908_, v_pos_900_);
v___x_922_ = lean_string_utf8_get_fast(v_str_907_, v___x_910_);
v___x_923_ = 32;
v___x_924_ = lean_uint32_dec_eq(v___x_922_, v___x_923_);
if (v___x_924_ == 0)
{
uint32_t v___x_925_; uint8_t v___x_926_; 
v___x_925_ = 9;
v___x_926_ = lean_uint32_dec_eq(v___x_922_, v___x_925_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; 
lean_dec(v___x_910_);
lean_del_object(v___x_898_);
v___x_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_927_, 0, v_fst_895_);
lean_ctor_set(v___x_927_, 1, v_snd_896_);
return v___x_927_;
}
else
{
lean_inc(v_col_902_);
lean_inc(v_stop_901_);
lean_dec(v_fst_895_);
goto v___jp_911_;
}
}
else
{
lean_inc(v_col_902_);
lean_inc(v_stop_901_);
lean_dec(v_fst_895_);
goto v___jp_911_;
}
v___jp_911_:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_919_; 
v___x_912_ = lean_unsigned_to_nat(1u);
v___x_913_ = lean_nat_add(v_snd_896_, v___x_912_);
lean_dec(v_snd_896_);
v___x_914_ = lean_string_utf8_next_fast(v_str_907_, v___x_910_);
lean_dec(v___x_910_);
v___x_915_ = lean_nat_sub(v___x_914_, v_startInclusive_908_);
v___x_916_ = lean_nat_add(v_col_902_, v___x_912_);
lean_dec(v_col_902_);
v___x_917_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_917_, 0, v___x_915_);
lean_ctor_set(v___x_917_, 1, v_stop_901_);
lean_ctor_set(v___x_917_, 2, v___x_916_);
lean_ctor_set_uint8(v___x_917_, sizeof(void*)*3, v_decide_909_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 1, v___x_913_);
lean_ctor_set(v___x_898_, 0, v___x_917_);
v___x_919_ = v___x_898_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_913_);
v___x_919_ = v_reuseFailAlloc_921_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
v_a_894_ = v___x_919_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg___boxed(lean_object* v_s_929_, lean_object* v___x_930_, lean_object* v___x_931_, lean_object* v_a_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_929_, v___x_930_, v___x_931_, v_a_932_);
lean_dec(v___x_931_);
lean_dec(v___x_930_);
lean_dec_ref(v_s_929_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(lean_object* v_s_934_, lean_object* v_line_935_){
_start:
{
lean_object* v_after_936_; lean_object* v_indent_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_991_; 
v_after_936_ = lean_ctor_get(v_line_935_, 0);
v_indent_937_ = lean_ctor_get(v_line_935_, 1);
v_isSharedCheck_991_ = !lean_is_exclusive(v_line_935_);
if (v_isSharedCheck_991_ == 0)
{
v___x_939_ = v_line_935_;
v_isShared_940_ = v_isSharedCheck_991_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_indent_937_);
lean_inc(v_after_936_);
lean_dec(v_line_935_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_991_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_941_ = lean_unsigned_to_nat(3u);
v___x_942_ = lean_nat_dec_le(v_indent_937_, v___x_941_);
lean_dec(v_indent_937_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; 
lean_del_object(v___x_939_);
lean_dec_ref(v_after_936_);
v___x_943_ = lean_box(0);
return v___x_943_;
}
else
{
lean_object* v_pos_944_; lean_object* v_stop_945_; lean_object* v___y_947_; lean_object* v___y_948_; uint8_t v___x_955_; 
v_pos_944_ = lean_ctor_get(v_after_936_, 0);
lean_inc(v_pos_944_);
v_stop_945_ = lean_ctor_get(v_after_936_, 1);
v___x_955_ = lean_nat_dec_lt(v_pos_944_, v_stop_945_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; 
lean_dec(v_pos_944_);
lean_del_object(v___x_939_);
lean_dec_ref(v_after_936_);
v___x_956_ = lean_box(0);
return v___x_956_;
}
else
{
lean_object* v_str_957_; lean_object* v_startInclusive_958_; lean_object* v_endExclusive_959_; lean_object* v___x_960_; uint8_t v_decide_961_; 
v_str_957_ = lean_ctor_get(v_s_934_, 0);
v_startInclusive_958_ = lean_ctor_get(v_s_934_, 1);
v_endExclusive_959_ = lean_ctor_get(v_s_934_, 2);
v___x_960_ = lean_nat_sub(v_endExclusive_959_, v_startInclusive_958_);
v_decide_961_ = lean_nat_dec_eq(v_pos_944_, v___x_960_);
if (v_decide_961_ == 0)
{
lean_object* v___x_962_; uint32_t v___x_963_; uint32_t v___x_964_; uint8_t v___x_965_; 
v___x_962_ = lean_nat_add(v_startInclusive_958_, v_pos_944_);
v___x_963_ = lean_string_utf8_get_fast(v_str_957_, v___x_962_);
lean_dec(v___x_962_);
v___x_964_ = 61;
v___x_965_ = lean_uint32_dec_eq(v___x_963_, v___x_964_);
if (v___x_965_ == 0)
{
uint32_t v___x_987_; uint8_t v___x_988_; 
v___x_987_ = 45;
v___x_988_ = lean_uint32_dec_eq(v___x_963_, v___x_987_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
lean_dec(v___x_960_);
lean_dec(v_pos_944_);
lean_del_object(v___x_939_);
lean_dec_ref(v_after_936_);
v___x_989_ = lean_box(0);
return v___x_989_;
}
else
{
goto v___jp_966_;
}
}
else
{
goto v___jp_966_;
}
v___jp_966_:
{
lean_object* v_count_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v_fst_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_985_; 
v_count_967_ = lean_unsigned_to_nat(0u);
v___x_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_968_, 0, v_after_936_);
lean_ctor_set(v___x_968_, 1, v_count_967_);
v___x_969_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_934_, v___x_963_, v_pos_944_, v___x_960_, v___x_968_);
v_fst_970_ = lean_ctor_get(v___x_969_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_969_);
if (v_isSharedCheck_985_ == 0)
{
lean_object* v_unused_986_; 
v_unused_986_ = lean_ctor_get(v___x_969_, 1);
lean_dec(v_unused_986_);
v___x_972_ = v___x_969_;
v_isShared_973_ = v_isSharedCheck_985_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_fst_970_);
lean_dec(v___x_969_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_985_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_975_; 
lean_inc(v_fst_970_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 1, v_count_967_);
v___x_975_ = v___x_972_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_fst_970_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_count_967_);
v___x_975_ = v_reuseFailAlloc_984_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
lean_object* v___x_976_; lean_object* v_fst_977_; lean_object* v_pos_978_; lean_object* v_stop_979_; uint8_t v___x_980_; 
v___x_976_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_934_, v_pos_944_, v___x_960_, v___x_975_);
lean_dec(v___x_960_);
v_fst_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_fst_977_);
lean_dec_ref(v___x_976_);
v_pos_978_ = lean_ctor_get(v_fst_977_, 0);
lean_inc(v_pos_978_);
v_stop_979_ = lean_ctor_get(v_fst_977_, 1);
lean_inc(v_stop_979_);
lean_dec(v_fst_977_);
v___x_980_ = lean_nat_dec_le(v_stop_979_, v_pos_978_);
lean_dec(v_pos_978_);
lean_dec(v_stop_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; 
lean_dec(v_fst_970_);
lean_dec(v_pos_944_);
lean_del_object(v___x_939_);
v___x_981_ = lean_box(0);
return v___x_981_;
}
else
{
if (v___x_965_ == 0)
{
lean_object* v___x_982_; 
v___x_982_ = lean_unsigned_to_nat(2u);
v___y_947_ = v_fst_970_;
v___y_948_ = v___x_982_;
goto v___jp_946_;
}
else
{
lean_object* v___x_983_; 
v___x_983_ = lean_unsigned_to_nat(1u);
v___y_947_ = v_fst_970_;
v___y_948_ = v___x_983_;
goto v___jp_946_;
}
}
}
}
}
}
else
{
lean_object* v___x_990_; 
lean_dec(v___x_960_);
lean_dec(v_pos_944_);
lean_del_object(v___x_939_);
lean_dec_ref(v_after_936_);
v___x_990_ = lean_box(0);
return v___x_990_;
}
}
v___jp_946_:
{
lean_object* v_pos_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
v_pos_949_ = lean_ctor_get(v___y_947_, 0);
lean_inc(v_pos_949_);
lean_dec(v___y_947_);
v___x_950_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_944_, v_pos_949_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v___x_950_);
lean_ctor_set(v___x_939_, 0, v___y_948_);
v___x_952_ = v___x_939_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___y_948_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v___x_950_);
v___x_952_ = v_reuseFailAlloc_954_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_953_; 
v___x_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
return v___x_953_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f___boxed(lean_object* v_s_992_, lean_object* v_line_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_992_, v_line_993_);
lean_dec_ref(v_s_992_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0(lean_object* v_s_995_, uint32_t v___x_996_, lean_object* v___x_997_, lean_object* v___x_998_, lean_object* v_inst_999_, lean_object* v_a_1000_){
_start:
{
lean_object* v___x_1001_; 
v___x_1001_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___redArg(v_s_995_, v___x_996_, v___x_997_, v___x_998_, v_a_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0___boxed(lean_object* v_s_1002_, lean_object* v___x_1003_, lean_object* v___x_1004_, lean_object* v___x_1005_, lean_object* v_inst_1006_, lean_object* v_a_1007_){
_start:
{
uint32_t v___x_2971__boxed_1008_; lean_object* v_res_1009_; 
v___x_2971__boxed_1008_ = lean_unbox_uint32(v___x_1003_);
lean_dec(v___x_1003_);
v_res_1009_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__0(v_s_1002_, v___x_2971__boxed_1008_, v___x_1004_, v___x_1005_, v_inst_1006_, v_a_1007_);
lean_dec(v___x_1005_);
lean_dec(v___x_1004_);
lean_dec_ref(v_s_1002_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1(lean_object* v_s_1010_, lean_object* v___x_1011_, lean_object* v___x_1012_, lean_object* v_inst_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_1010_, v___x_1011_, v___x_1012_, v_a_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___boxed(lean_object* v_s_1016_, lean_object* v___x_1017_, lean_object* v___x_1018_, lean_object* v_inst_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1(v_s_1016_, v___x_1017_, v___x_1018_, v_inst_1019_, v_a_1020_);
lean_dec(v___x_1018_);
lean_dec(v___x_1017_);
lean_dec_ref(v_s_1016_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(lean_object* v_s_1022_, uint8_t v_val_1023_, lean_object* v___x_1024_, lean_object* v___x_1025_, lean_object* v_a_1026_){
_start:
{
lean_object* v_fst_1027_; lean_object* v_snd_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1068_; 
v_fst_1027_ = lean_ctor_get(v_a_1026_, 0);
v_snd_1028_ = lean_ctor_get(v_a_1026_, 1);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_a_1026_);
if (v_isSharedCheck_1068_ == 0)
{
v___x_1030_ = v_a_1026_;
v_isShared_1031_ = v_isSharedCheck_1068_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_snd_1028_);
lean_inc(v_fst_1027_);
lean_dec(v_a_1026_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1068_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v_pos_1032_; lean_object* v_stop_1033_; lean_object* v_col_1034_; uint8_t v___x_1035_; 
v_pos_1032_ = lean_ctor_get(v_fst_1027_, 0);
v_stop_1033_ = lean_ctor_get(v_fst_1027_, 1);
v_col_1034_ = lean_ctor_get(v_fst_1027_, 2);
v___x_1035_ = lean_nat_dec_lt(v_pos_1032_, v_stop_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1037_; 
if (v_isShared_1031_ == 0)
{
v___x_1037_ = v___x_1030_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_fst_1027_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_snd_1028_);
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
lean_object* v_str_1039_; lean_object* v_startInclusive_1040_; lean_object* v___x_1041_; uint32_t v___x_1042_; uint32_t v___x_1043_; uint8_t v___x_1044_; 
v_str_1039_ = lean_ctor_get(v_s_1022_, 0);
v_startInclusive_1040_ = lean_ctor_get(v_s_1022_, 1);
v___x_1041_ = lean_nat_add(v_startInclusive_1040_, v_pos_1032_);
v___x_1042_ = lean_string_utf8_get_fast(v_str_1039_, v___x_1041_);
v___x_1043_ = l_Lean_Markdown_FenceChar_toChar(v_val_1023_);
v___x_1044_ = lean_uint32_dec_eq(v___x_1042_, v___x_1043_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1046_; 
lean_dec(v___x_1041_);
if (v_isShared_1031_ == 0)
{
v___x_1046_ = v___x_1030_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_fst_1027_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_snd_1028_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
else
{
lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1064_; 
lean_inc(v_col_1034_);
lean_inc(v_stop_1033_);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_fst_1027_);
if (v_isSharedCheck_1064_ == 0)
{
lean_object* v_unused_1065_; lean_object* v_unused_1066_; lean_object* v_unused_1067_; 
v_unused_1065_ = lean_ctor_get(v_fst_1027_, 2);
lean_dec(v_unused_1065_);
v_unused_1066_ = lean_ctor_get(v_fst_1027_, 1);
lean_dec(v_unused_1066_);
v_unused_1067_ = lean_ctor_get(v_fst_1027_, 0);
lean_dec(v_unused_1067_);
v___x_1049_ = v_fst_1027_;
v_isShared_1050_ = v_isSharedCheck_1064_;
goto v_resetjp_1048_;
}
else
{
lean_dec(v_fst_1027_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1064_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
uint8_t v_decide_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v_decide_1051_ = lean_nat_dec_eq(v___x_1024_, v___x_1025_);
v___x_1052_ = lean_unsigned_to_nat(1u);
v___x_1053_ = lean_nat_add(v_snd_1028_, v___x_1052_);
lean_dec(v_snd_1028_);
v___x_1054_ = lean_string_utf8_next_fast(v_str_1039_, v___x_1041_);
lean_dec(v___x_1041_);
v___x_1055_ = lean_nat_sub(v___x_1054_, v_startInclusive_1040_);
v___x_1056_ = lean_nat_add(v_col_1034_, v___x_1052_);
lean_dec(v_col_1034_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 2, v___x_1056_);
lean_ctor_set(v___x_1049_, 0, v___x_1055_);
v___x_1058_ = v___x_1049_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_stop_1033_);
lean_ctor_set(v_reuseFailAlloc_1063_, 2, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1060_; 
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*3, v_decide_1051_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 1, v___x_1053_);
lean_ctor_set(v___x_1030_, 0, v___x_1058_);
v___x_1060_ = v___x_1030_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1058_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v___x_1053_);
v___x_1060_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
v_a_1026_ = v___x_1060_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg___boxed(lean_object* v_s_1069_, lean_object* v_val_1070_, lean_object* v___x_1071_, lean_object* v___x_1072_, lean_object* v_a_1073_){
_start:
{
uint8_t v_val_4942__boxed_1074_; lean_object* v_res_1075_; 
v_val_4942__boxed_1074_ = lean_unbox(v_val_1070_);
v_res_1075_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1069_, v_val_4942__boxed_1074_, v___x_1071_, v___x_1072_, v_a_1073_);
lean_dec(v___x_1072_);
lean_dec(v___x_1071_);
lean_dec_ref(v_s_1069_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(lean_object* v___x_1076_, lean_object* v___x_1077_, lean_object* v___x_1078_, lean_object* v_a_1079_, lean_object* v_b_1080_){
_start:
{
lean_object* v___x_1081_; uint8_t v_decide_1082_; 
v___x_1081_ = lean_nat_sub(v___x_1076_, v___x_1077_);
v_decide_1082_ = lean_nat_dec_eq(v_a_1079_, v___x_1081_);
lean_dec(v___x_1081_);
if (v_decide_1082_ == 0)
{
lean_object* v___x_1083_; uint32_t v___x_1084_; uint32_t v___x_1085_; uint8_t v___x_1086_; 
v___x_1083_ = lean_nat_add(v___x_1077_, v_a_1079_);
lean_dec(v_a_1079_);
v___x_1084_ = lean_string_utf8_get_fast(v___x_1078_, v___x_1083_);
v___x_1085_ = 96;
v___x_1086_ = lean_uint32_dec_eq(v___x_1084_, v___x_1085_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1087_ = lean_box(0);
v___x_1088_ = lean_string_utf8_next_fast(v___x_1078_, v___x_1083_);
lean_dec(v___x_1083_);
v___x_1089_ = lean_nat_sub(v___x_1088_, v___x_1077_);
v_a_1079_ = v___x_1089_;
v_b_1080_ = v___x_1087_;
goto _start;
}
else
{
lean_object* v___x_1091_; 
lean_dec(v___x_1083_);
v___x_1091_ = lean_box(0);
return v___x_1091_;
}
}
else
{
lean_object* v___x_1092_; 
lean_dec(v_a_1079_);
v___x_1092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1092_, 0, v_b_1080_);
return v___x_1092_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg___boxed(lean_object* v___x_1093_, lean_object* v___x_1094_, lean_object* v___x_1095_, lean_object* v_a_1096_, lean_object* v_b_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1093_, v___x_1094_, v___x_1095_, v_a_1096_, v_b_1097_);
lean_dec_ref(v___x_1095_);
lean_dec(v___x_1094_);
lean_dec(v___x_1093_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(lean_object* v_s_1099_, lean_object* v_line_1100_){
_start:
{
lean_object* v_after_1101_; lean_object* v_indent_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1194_; 
v_after_1101_ = lean_ctor_get(v_line_1100_, 0);
v_indent_1102_ = lean_ctor_get(v_line_1100_, 1);
v_isSharedCheck_1194_ = !lean_is_exclusive(v_line_1100_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1104_ = v_line_1100_;
v_isShared_1105_ = v_isSharedCheck_1194_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_indent_1102_);
lean_inc(v_after_1101_);
lean_dec(v_line_1100_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1194_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = lean_unsigned_to_nat(3u);
v___x_1107_ = lean_nat_dec_le(v_indent_1102_, v___x_1106_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; 
lean_del_object(v___x_1104_);
lean_dec(v_indent_1102_);
lean_dec_ref(v_after_1101_);
v___x_1108_ = lean_box(0);
return v___x_1108_;
}
else
{
lean_object* v_pos_1109_; lean_object* v_stop_1110_; uint8_t v___x_1111_; 
v_pos_1109_ = lean_ctor_get(v_after_1101_, 0);
lean_inc(v_pos_1109_);
v_stop_1110_ = lean_ctor_get(v_after_1101_, 1);
v___x_1111_ = lean_nat_dec_lt(v_pos_1109_, v_stop_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; 
lean_dec(v_pos_1109_);
lean_del_object(v___x_1104_);
lean_dec(v_indent_1102_);
lean_dec_ref(v_after_1101_);
v___x_1112_ = lean_box(0);
return v___x_1112_;
}
else
{
lean_object* v_str_1113_; lean_object* v_startInclusive_1114_; lean_object* v_endExclusive_1115_; lean_object* v___x_1116_; uint8_t v_decide_1117_; 
v_str_1113_ = lean_ctor_get(v_s_1099_, 0);
v_startInclusive_1114_ = lean_ctor_get(v_s_1099_, 1);
v_endExclusive_1115_ = lean_ctor_get(v_s_1099_, 2);
v___x_1116_ = lean_nat_sub(v_endExclusive_1115_, v_startInclusive_1114_);
v_decide_1117_ = lean_nat_dec_eq(v_pos_1109_, v___x_1116_);
if (v_decide_1117_ == 0)
{
lean_object* v___x_1118_; uint32_t v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = lean_nat_add(v_startInclusive_1114_, v_pos_1109_);
v___x_1119_ = lean_string_utf8_get_fast(v_str_1113_, v___x_1118_);
lean_dec(v___x_1118_);
v___x_1120_ = l_Lean_Markdown_FenceChar_ofChar_x3f(v___x_1119_);
if (!lean_is_scalar(v___x_1120_))
{
lean_object* v_val_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1192_; 
v_val_1122_ = lean_ctor_get(v___x_1120_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1124_ = v___x_1120_;
v_isShared_1125_ = v_isSharedCheck_1192_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_val_1122_);
lean_dec(v___x_1120_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1192_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v_count_1126_; lean_object* v___x_1128_; 
v_count_1126_ = lean_unsigned_to_nat(0u);
if (v_isShared_1105_ == 0)
{
lean_ctor_set(v___x_1104_, 1, v_count_1126_);
v___x_1128_ = v___x_1104_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_after_1101_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_count_1126_);
v___x_1128_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
uint8_t v___x_1129_; lean_object* v___x_1130_; lean_object* v_fst_1131_; lean_object* v_snd_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1190_; 
v___x_1129_ = lean_unbox(v_val_1122_);
v___x_1130_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1099_, v___x_1129_, v_pos_1109_, v___x_1116_, v___x_1128_);
v_fst_1131_ = lean_ctor_get(v___x_1130_, 0);
v_snd_1132_ = lean_ctor_get(v___x_1130_, 1);
v_isSharedCheck_1190_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1134_ = v___x_1130_;
v_isShared_1135_ = v_isSharedCheck_1190_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_snd_1132_);
lean_inc(v_fst_1131_);
lean_dec(v___x_1130_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1190_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
uint8_t v___x_1136_; 
v___x_1136_ = lean_nat_dec_le(v___x_1106_, v_snd_1132_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; 
lean_del_object(v___x_1134_);
lean_dec(v_snd_1132_);
lean_dec(v_fst_1131_);
lean_del_object(v___x_1124_);
lean_dec(v_val_1122_);
lean_dec(v___x_1116_);
lean_dec(v_pos_1109_);
lean_dec(v_indent_1102_);
v___x_1137_ = lean_box(0);
return v___x_1137_;
}
else
{
lean_object* v_pos_1138_; lean_object* v___x_1140_; 
v_pos_1138_ = lean_ctor_get(v_fst_1131_, 0);
lean_inc(v_pos_1138_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v_count_1126_);
v___x_1140_ = v___x_1134_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_fst_1131_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_count_1126_);
v___x_1140_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
lean_object* v___x_1141_; lean_object* v_fst_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1187_; 
v___x_1141_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f_spec__1___redArg(v_s_1099_, v_pos_1109_, v___x_1116_, v___x_1140_);
lean_dec(v___x_1116_);
v_fst_1142_ = lean_ctor_get(v___x_1141_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1187_ == 0)
{
lean_object* v_unused_1188_; 
v_unused_1188_ = lean_ctor_get(v___x_1141_, 1);
lean_dec(v_unused_1188_);
v___x_1144_ = v___x_1141_;
v_isShared_1145_ = v_isSharedCheck_1187_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_fst_1142_);
lean_dec(v___x_1141_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1187_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v_pos_1146_; lean_object* v_stop_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1185_; 
v_pos_1146_ = lean_ctor_get(v_fst_1142_, 0);
v_stop_1147_ = lean_ctor_get(v_fst_1142_, 1);
v_isSharedCheck_1185_ = !lean_is_exclusive(v_fst_1142_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v_fst_1142_, 2);
lean_dec(v_unused_1186_);
v___x_1149_ = v_fst_1142_;
v_isShared_1150_ = v_isSharedCheck_1185_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_stop_1147_);
lean_inc(v_pos_1146_);
lean_dec(v_fst_1142_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1185_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1151_; lean_object* v___y_1153_; lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1175_; uint8_t v___x_1176_; uint8_t v___x_1177_; 
v___x_1151_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1109_, v_pos_1138_);
v___x_1164_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1146_, v_stop_1147_);
v___x_1165_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_1099_, v___x_1164_);
v___x_1175_ = 0;
v___x_1176_ = lean_unbox(v_val_1122_);
v___x_1177_ = l_Lean_Markdown_instBEqFenceChar_beq(v___x_1176_, v___x_1175_);
if (v___x_1177_ == 0)
{
goto v___jp_1166_;
}
else
{
lean_object* v_startInclusive_1178_; lean_object* v_endExclusive_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v_startInclusive_1178_ = lean_ctor_get(v___x_1165_, 0);
v_endExclusive_1179_ = lean_ctor_get(v___x_1165_, 1);
v___x_1180_ = lean_nat_add(v_startInclusive_1114_, v_startInclusive_1178_);
v___x_1181_ = lean_nat_add(v_startInclusive_1114_, v_endExclusive_1179_);
v___x_1182_ = lean_box(0);
v___x_1183_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1181_, v___x_1180_, v_str_1113_, v_count_1126_, v___x_1182_);
lean_dec(v___x_1180_);
lean_dec(v___x_1181_);
if (!lean_is_scalar(v___x_1183_))
{
lean_dec_ref_known(v___x_1183_, 1);
goto v___jp_1166_;
}
else
{
lean_object* v___x_1184_; 
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1151_);
lean_del_object(v___x_1149_);
lean_del_object(v___x_1144_);
lean_dec(v_snd_1132_);
lean_del_object(v___x_1124_);
lean_dec(v_val_1122_);
lean_dec(v_indent_1102_);
v___x_1184_ = lean_box(0);
return v___x_1184_;
}
}
v___jp_1152_:
{
lean_object* v___x_1155_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 2, v___y_1153_);
lean_ctor_set(v___x_1149_, 1, v_indent_1102_);
lean_ctor_set(v___x_1149_, 0, v_snd_1132_);
v___x_1155_ = v___x_1149_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_snd_1132_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_indent_1102_);
lean_ctor_set(v_reuseFailAlloc_1163_, 2, v___y_1153_);
v___x_1155_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
uint8_t v___x_1156_; lean_object* v___x_1158_; 
v___x_1156_ = lean_unbox(v_val_1122_);
lean_dec(v_val_1122_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*3, v___x_1156_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 1, v___x_1151_);
lean_ctor_set(v___x_1144_, 0, v___x_1155_);
v___x_1158_ = v___x_1144_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1162_, 1, v___x_1151_);
v___x_1158_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1160_; 
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v___x_1158_);
v___x_1160_ = v___x_1124_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
}
}
v___jp_1166_:
{
lean_object* v_startInclusive_1167_; lean_object* v_endExclusive_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v_startInclusive_1167_ = lean_ctor_get(v___x_1165_, 0);
v_endExclusive_1168_ = lean_ctor_get(v___x_1165_, 1);
v___x_1169_ = lean_nat_add(v_startInclusive_1114_, v_startInclusive_1167_);
v___x_1170_ = lean_nat_add(v_startInclusive_1114_, v_endExclusive_1168_);
v___x_1171_ = lean_nat_sub(v___x_1170_, v___x_1169_);
lean_dec(v___x_1169_);
lean_dec(v___x_1170_);
v___x_1172_ = lean_nat_dec_eq(v___x_1171_, v_count_1126_);
lean_dec(v___x_1171_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; 
v___x_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1165_);
v___y_1153_ = v___x_1173_;
goto v___jp_1152_;
}
else
{
lean_object* v___x_1174_; 
lean_dec_ref(v___x_1165_);
v___x_1174_ = lean_box(0);
v___y_1153_ = v___x_1174_;
goto v___jp_1152_;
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
lean_object* v___x_1121_; 
lean_dec(v___x_1116_);
lean_dec(v_pos_1109_);
lean_del_object(v___x_1104_);
lean_dec(v_indent_1102_);
lean_dec_ref(v_after_1101_);
v___x_1121_ = lean_box(0);
return v___x_1121_;
}
}
else
{
lean_object* v___x_1193_; 
lean_dec(v___x_1116_);
lean_dec(v_pos_1109_);
lean_del_object(v___x_1104_);
lean_dec(v_indent_1102_);
lean_dec_ref(v_after_1101_);
v___x_1193_ = lean_box(0);
return v___x_1193_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f___boxed(lean_object* v_s_1195_, lean_object* v_line_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_1195_, v_line_1196_);
lean_dec_ref(v_s_1195_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0(lean_object* v_s_1198_, uint8_t v_val_1199_, lean_object* v___x_1200_, lean_object* v___x_1201_, lean_object* v_inst_1202_, lean_object* v_a_1203_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___redArg(v_s_1198_, v_val_1199_, v___x_1200_, v___x_1201_, v_a_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0___boxed(lean_object* v_s_1205_, lean_object* v_val_1206_, lean_object* v___x_1207_, lean_object* v___x_1208_, lean_object* v_inst_1209_, lean_object* v_a_1210_){
_start:
{
uint8_t v_val_5211__boxed_1211_; lean_object* v_res_1212_; 
v_val_5211__boxed_1211_ = lean_unbox(v_val_1206_);
v_res_1212_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__0(v_s_1205_, v_val_5211__boxed_1211_, v___x_1207_, v___x_1208_, v_inst_1209_, v_a_1210_);
lean_dec(v___x_1208_);
lean_dec(v___x_1207_);
lean_dec_ref(v_s_1205_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1(lean_object* v___x_1213_, lean_object* v___x_1214_, lean_object* v___x_1215_, lean_object* v___x_1216_, lean_object* v_inst_1217_, lean_object* v_R_1218_, lean_object* v_a_1219_, lean_object* v_b_1220_, lean_object* v_c_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___redArg(v___x_1213_, v___x_1214_, v___x_1216_, v_a_1219_, v_b_1220_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1___boxed(lean_object* v___x_1223_, lean_object* v___x_1224_, lean_object* v___x_1225_, lean_object* v___x_1226_, lean_object* v_inst_1227_, lean_object* v_R_1228_, lean_object* v_a_1229_, lean_object* v_b_1230_, lean_object* v_c_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f_spec__1(v___x_1223_, v___x_1224_, v___x_1225_, v___x_1226_, v_inst_1227_, v_R_1228_, v_a_1229_, v_b_1230_, v_c_1231_);
lean_dec_ref(v___x_1226_);
lean_dec_ref(v___x_1225_);
lean_dec(v___x_1224_);
lean_dec(v___x_1223_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(lean_object* v_s_1233_, uint32_t v___x_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v_fst_1236_; lean_object* v_snd_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1276_; 
v_fst_1236_ = lean_ctor_get(v_a_1235_, 0);
v_snd_1237_ = lean_ctor_get(v_a_1235_, 1);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_a_1235_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1239_ = v_a_1235_;
v_isShared_1240_ = v_isSharedCheck_1276_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_snd_1237_);
lean_inc(v_fst_1236_);
lean_dec(v_a_1235_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1276_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v_pos_1241_; lean_object* v_stop_1242_; lean_object* v_col_1243_; uint8_t v___x_1244_; 
v_pos_1241_ = lean_ctor_get(v_fst_1236_, 0);
v_stop_1242_ = lean_ctor_get(v_fst_1236_, 1);
v_col_1243_ = lean_ctor_get(v_fst_1236_, 2);
v___x_1244_ = lean_nat_dec_lt(v_pos_1241_, v_stop_1242_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1246_; 
if (v_isShared_1240_ == 0)
{
v___x_1246_ = v___x_1239_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_fst_1236_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v_snd_1237_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
else
{
lean_object* v_str_1248_; lean_object* v_startInclusive_1249_; lean_object* v___x_1250_; uint32_t v___x_1251_; uint8_t v___x_1252_; 
v_str_1248_ = lean_ctor_get(v_s_1233_, 0);
v_startInclusive_1249_ = lean_ctor_get(v_s_1233_, 1);
v___x_1250_ = lean_nat_add(v_startInclusive_1249_, v_pos_1241_);
v___x_1251_ = lean_string_utf8_get_fast(v_str_1248_, v___x_1250_);
v___x_1252_ = lean_uint32_dec_eq(v___x_1251_, v___x_1234_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1254_; 
lean_dec(v___x_1250_);
if (v_isShared_1240_ == 0)
{
v___x_1254_ = v___x_1239_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_fst_1236_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_snd_1237_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
else
{
lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1272_; 
lean_inc(v_col_1243_);
lean_inc(v_stop_1242_);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_fst_1236_);
if (v_isSharedCheck_1272_ == 0)
{
lean_object* v_unused_1273_; lean_object* v_unused_1274_; lean_object* v_unused_1275_; 
v_unused_1273_ = lean_ctor_get(v_fst_1236_, 2);
lean_dec(v_unused_1273_);
v_unused_1274_ = lean_ctor_get(v_fst_1236_, 1);
lean_dec(v_unused_1274_);
v_unused_1275_ = lean_ctor_get(v_fst_1236_, 0);
lean_dec(v_unused_1275_);
v___x_1257_ = v_fst_1236_;
v_isShared_1258_ = v_isSharedCheck_1272_;
goto v_resetjp_1256_;
}
else
{
lean_dec(v_fst_1236_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1272_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
uint8_t v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1266_; 
v___x_1259_ = 0;
v___x_1260_ = lean_unsigned_to_nat(1u);
v___x_1261_ = lean_nat_add(v_snd_1237_, v___x_1260_);
lean_dec(v_snd_1237_);
v___x_1262_ = lean_string_utf8_next_fast(v_str_1248_, v___x_1250_);
lean_dec(v___x_1250_);
v___x_1263_ = lean_nat_sub(v___x_1262_, v_startInclusive_1249_);
v___x_1264_ = lean_nat_add(v_col_1243_, v___x_1260_);
lean_dec(v_col_1243_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 2, v___x_1264_);
lean_ctor_set(v___x_1257_, 0, v___x_1263_);
v___x_1266_ = v___x_1257_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_stop_1242_);
lean_ctor_set(v_reuseFailAlloc_1271_, 2, v___x_1264_);
v___x_1266_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1268_; 
lean_ctor_set_uint8(v___x_1266_, sizeof(void*)*3, v___x_1259_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 1, v___x_1261_);
lean_ctor_set(v___x_1239_, 0, v___x_1266_);
v___x_1268_ = v___x_1239_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v___x_1266_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v___x_1261_);
v___x_1268_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
v_a_1235_ = v___x_1268_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg___boxed(lean_object* v_s_1277_, lean_object* v___x_1278_, lean_object* v_a_1279_){
_start:
{
uint32_t v___x_1231__boxed_1280_; lean_object* v_res_1281_; 
v___x_1231__boxed_1280_ = lean_unbox_uint32(v___x_1278_);
lean_dec(v___x_1278_);
v_res_1281_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1277_, v___x_1231__boxed_1280_, v_a_1279_);
lean_dec_ref(v_s_1277_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(lean_object* v_s_1282_, lean_object* v_line_1283_, lean_object* v_info_1284_){
_start:
{
lean_object* v_after_1285_; lean_object* v_indent_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1330_; 
v_after_1285_ = lean_ctor_get(v_line_1283_, 0);
v_indent_1286_ = lean_ctor_get(v_line_1283_, 1);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_line_1283_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1288_ = v_line_1283_;
v_isShared_1289_ = v_isSharedCheck_1330_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_indent_1286_);
lean_inc(v_after_1285_);
lean_dec(v_line_1283_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1330_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1290_ = lean_unsigned_to_nat(3u);
v___x_1291_ = lean_nat_dec_le(v_indent_1286_, v___x_1290_);
lean_dec(v_indent_1286_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; 
lean_del_object(v___x_1288_);
lean_dec_ref(v_after_1285_);
v___x_1292_ = lean_box(0);
return v___x_1292_;
}
else
{
lean_object* v_pos_1293_; lean_object* v_stop_1294_; lean_object* v___y_1296_; uint8_t v___x_1318_; 
v_pos_1293_ = lean_ctor_get(v_after_1285_, 0);
lean_inc(v_pos_1293_);
v_stop_1294_ = lean_ctor_get(v_after_1285_, 1);
v___x_1318_ = lean_nat_dec_lt(v_pos_1293_, v_stop_1294_);
if (v___x_1318_ == 0)
{
lean_object* v___x_1319_; 
v___x_1319_ = lean_box(0);
v___y_1296_ = v___x_1319_;
goto v___jp_1295_;
}
else
{
lean_object* v_str_1320_; lean_object* v_startInclusive_1321_; lean_object* v_endExclusive_1322_; lean_object* v___x_1323_; uint8_t v_decide_1324_; 
v_str_1320_ = lean_ctor_get(v_s_1282_, 0);
v_startInclusive_1321_ = lean_ctor_get(v_s_1282_, 1);
v_endExclusive_1322_ = lean_ctor_get(v_s_1282_, 2);
v___x_1323_ = lean_nat_sub(v_endExclusive_1322_, v_startInclusive_1321_);
v_decide_1324_ = lean_nat_dec_eq(v_pos_1293_, v___x_1323_);
lean_dec(v___x_1323_);
if (v_decide_1324_ == 0)
{
lean_object* v___x_1325_; uint32_t v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1325_ = lean_nat_add(v_startInclusive_1321_, v_pos_1293_);
v___x_1326_ = lean_string_utf8_get_fast(v_str_1320_, v___x_1325_);
lean_dec(v___x_1325_);
v___x_1327_ = lean_box_uint32(v___x_1326_);
v___x_1328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1327_);
v___y_1296_ = v___x_1328_;
goto v___jp_1295_;
}
else
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_box(0);
v___y_1296_ = v___x_1329_;
goto v___jp_1295_;
}
}
v___jp_1295_:
{
uint8_t v_fenceChar_1297_; lean_object* v_fenceLen_1298_; uint32_t v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; 
v_fenceChar_1297_ = lean_ctor_get_uint8(v_info_1284_, sizeof(void*)*3);
v_fenceLen_1298_ = lean_ctor_get(v_info_1284_, 0);
v___x_1299_ = l_Lean_Markdown_FenceChar_toChar(v_fenceChar_1297_);
v___x_1300_ = lean_box_uint32(v___x_1299_);
v___x_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
v___x_1302_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1296_, v___x_1301_);
lean_dec_ref_known(v___x_1301_, 1);
lean_dec(v___y_1296_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; 
lean_dec(v_pos_1293_);
lean_del_object(v___x_1288_);
lean_dec_ref(v_after_1285_);
v___x_1303_ = lean_box(0);
return v___x_1303_;
}
else
{
lean_object* v_count_1304_; lean_object* v___x_1306_; 
v_count_1304_ = lean_unsigned_to_nat(0u);
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 1, v_count_1304_);
v___x_1306_ = v___x_1288_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_after_1285_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_count_1304_);
v___x_1306_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; lean_object* v_fst_1308_; lean_object* v_snd_1309_; uint8_t v___x_1310_; 
v___x_1307_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1282_, v___x_1299_, v___x_1306_);
v_fst_1308_ = lean_ctor_get(v___x_1307_, 0);
lean_inc(v_fst_1308_);
v_snd_1309_ = lean_ctor_get(v___x_1307_, 1);
lean_inc(v_snd_1309_);
lean_dec_ref(v___x_1307_);
v___x_1310_ = lean_nat_dec_le(v_fenceLen_1298_, v_snd_1309_);
lean_dec(v_snd_1309_);
if (v___x_1310_ == 0)
{
lean_object* v___x_1311_; 
lean_dec(v_fst_1308_);
lean_dec(v_pos_1293_);
v___x_1311_ = lean_box(0);
return v___x_1311_;
}
else
{
uint8_t v___x_1312_; 
lean_inc(v_fst_1308_);
v___x_1312_ = l_Lean_Markdown_Cursor_isBlank(v_s_1282_, v_fst_1308_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; 
lean_dec(v_fst_1308_);
lean_dec(v_pos_1293_);
v___x_1313_ = lean_box(0);
return v___x_1313_;
}
else
{
lean_object* v_pos_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_pos_1314_ = lean_ctor_get(v_fst_1308_, 0);
lean_inc(v_pos_1314_);
lean_dec(v_fst_1308_);
v___x_1315_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1293_, v_pos_1314_);
v___x_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
return v___x_1316_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f___boxed(lean_object* v_s_1331_, lean_object* v_line_1332_, lean_object* v_info_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_1331_, v_line_1332_, v_info_1333_);
lean_dec_ref(v_info_1333_);
lean_dec_ref(v_s_1331_);
return v_res_1334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0(lean_object* v_s_1335_, uint32_t v___x_1336_, lean_object* v_inst_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___redArg(v_s_1335_, v___x_1336_, v_a_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0___boxed(lean_object* v_s_1340_, lean_object* v___x_1341_, lean_object* v_inst_1342_, lean_object* v_a_1343_){
_start:
{
uint32_t v___x_1372__boxed_1344_; lean_object* v_res_1345_; 
v___x_1372__boxed_1344_ = lean_unbox_uint32(v___x_1341_);
lean_dec(v___x_1341_);
v_res_1345_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f_spec__0(v_s_1340_, v___x_1372__boxed_1344_, v_inst_1342_, v_a_1343_);
lean_dec_ref(v_s_1340_);
return v_res_1345_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = 62;
v___x_1347_ = lean_box_uint32(v___x_1346_);
return v___x_1347_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1348_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0___boxed__const__1;
v___x_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(lean_object* v_s_1350_, lean_object* v_line_1351_){
_start:
{
lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v_after_1357_; lean_object* v_indent_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1450_; 
v_after_1357_ = lean_ctor_get(v_line_1351_, 0);
v_indent_1358_ = lean_ctor_get(v_line_1351_, 1);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_line_1351_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1360_ = v_line_1351_;
v_isShared_1361_ = v_isSharedCheck_1450_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_indent_1358_);
lean_inc(v_after_1357_);
lean_dec(v_line_1351_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1450_;
goto v_resetjp_1359_;
}
v___jp_1352_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___y_1353_);
lean_ctor_set(v___x_1355_, 1, v___y_1354_);
v___x_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1355_);
return v___x_1356_;
}
v_resetjp_1359_:
{
lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = lean_unsigned_to_nat(3u);
v___x_1363_ = lean_nat_dec_le(v_indent_1358_, v___x_1362_);
lean_dec(v_indent_1358_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; 
lean_del_object(v___x_1360_);
lean_dec_ref(v_after_1357_);
v___x_1364_ = lean_box(0);
return v___x_1364_;
}
else
{
lean_object* v_pos_1365_; lean_object* v_stop_1366_; lean_object* v_col_1367_; lean_object* v___y_1369_; lean_object* v_pos_1370_; lean_object* v_stop_1371_; lean_object* v_col_1372_; lean_object* v___y_1415_; uint8_t v___x_1438_; 
v_pos_1365_ = lean_ctor_get(v_after_1357_, 0);
lean_inc(v_pos_1365_);
v_stop_1366_ = lean_ctor_get(v_after_1357_, 1);
lean_inc(v_stop_1366_);
v_col_1367_ = lean_ctor_get(v_after_1357_, 2);
lean_inc(v_col_1367_);
v___x_1438_ = lean_nat_dec_lt(v_pos_1365_, v_stop_1366_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_box(0);
v___y_1415_ = v___x_1439_;
goto v___jp_1414_;
}
else
{
lean_object* v_str_1440_; lean_object* v_startInclusive_1441_; lean_object* v_endExclusive_1442_; lean_object* v___x_1443_; uint8_t v_decide_1444_; 
v_str_1440_ = lean_ctor_get(v_s_1350_, 0);
v_startInclusive_1441_ = lean_ctor_get(v_s_1350_, 1);
v_endExclusive_1442_ = lean_ctor_get(v_s_1350_, 2);
v___x_1443_ = lean_nat_sub(v_endExclusive_1442_, v_startInclusive_1441_);
v_decide_1444_ = lean_nat_dec_eq(v_pos_1365_, v___x_1443_);
lean_dec(v___x_1443_);
if (v_decide_1444_ == 0)
{
lean_object* v___x_1445_; uint32_t v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1445_ = lean_nat_add(v_startInclusive_1441_, v_pos_1365_);
v___x_1446_ = lean_string_utf8_get_fast(v_str_1440_, v___x_1445_);
lean_dec(v___x_1445_);
v___x_1447_ = lean_box_uint32(v___x_1446_);
v___x_1448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1447_);
v___y_1415_ = v___x_1448_;
goto v___jp_1414_;
}
else
{
lean_object* v___x_1449_; 
v___x_1449_ = lean_box(0);
v___y_1415_ = v___x_1449_;
goto v___jp_1414_;
}
}
v___jp_1368_:
{
lean_object* v___x_1373_; uint8_t v___x_1374_; 
lean_inc(v_pos_1370_);
v___x_1373_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1365_, v_pos_1370_);
v___x_1374_ = lean_nat_dec_lt(v_pos_1370_, v_stop_1371_);
if (v___x_1374_ == 0)
{
lean_dec(v_col_1372_);
lean_dec(v_stop_1371_);
lean_dec(v_pos_1370_);
lean_del_object(v___x_1360_);
v___y_1353_ = v___x_1373_;
v___y_1354_ = v___y_1369_;
goto v___jp_1352_;
}
else
{
lean_object* v_str_1375_; lean_object* v_startInclusive_1376_; lean_object* v_endExclusive_1377_; lean_object* v___x_1378_; uint8_t v_decide_1379_; 
v_str_1375_ = lean_ctor_get(v_s_1350_, 0);
v_startInclusive_1376_ = lean_ctor_get(v_s_1350_, 1);
v_endExclusive_1377_ = lean_ctor_get(v_s_1350_, 2);
v___x_1378_ = lean_nat_sub(v_endExclusive_1377_, v_startInclusive_1376_);
v_decide_1379_ = lean_nat_dec_eq(v_pos_1370_, v___x_1378_);
lean_dec(v___x_1378_);
if (v_decide_1379_ == 0)
{
lean_object* v___x_1380_; uint32_t v___x_1381_; uint32_t v___x_1382_; uint8_t v___x_1383_; 
v___x_1380_ = lean_nat_add(v_startInclusive_1376_, v_pos_1370_);
v___x_1381_ = lean_string_utf8_get_fast(v_str_1375_, v___x_1380_);
v___x_1382_ = 32;
v___x_1383_ = lean_uint32_dec_eq(v___x_1381_, v___x_1382_);
if (v___x_1383_ == 0)
{
uint32_t v___x_1384_; uint8_t v___x_1385_; 
v___x_1384_ = 9;
v___x_1385_ = lean_uint32_dec_eq(v___x_1381_, v___x_1384_);
if (v___x_1385_ == 0)
{
lean_dec(v___x_1380_);
lean_dec(v_col_1372_);
lean_dec(v_stop_1371_);
lean_dec(v_pos_1370_);
lean_del_object(v___x_1360_);
v___y_1353_ = v___x_1373_;
v___y_1354_ = v___y_1369_;
goto v___jp_1352_;
}
else
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; 
lean_dec_ref(v___y_1369_);
v___x_1386_ = lean_unsigned_to_nat(4u);
v___x_1387_ = lean_nat_mod(v_col_1372_, v___x_1386_);
v___x_1388_ = lean_nat_sub(v___x_1386_, v___x_1387_);
lean_dec(v___x_1387_);
v___x_1389_ = lean_unsigned_to_nat(1u);
v___x_1390_ = lean_nat_dec_eq(v___x_1388_, v___x_1389_);
lean_dec(v___x_1388_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1394_; 
lean_dec(v___x_1380_);
v___x_1391_ = lean_nat_add(v_col_1372_, v___x_1389_);
lean_dec(v_col_1372_);
v___x_1392_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1392_, 0, v_pos_1370_);
lean_ctor_set(v___x_1392_, 1, v_stop_1371_);
lean_ctor_set(v___x_1392_, 2, v___x_1391_);
lean_ctor_set_uint8(v___x_1392_, sizeof(void*)*3, v___x_1385_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___x_1392_);
lean_ctor_set(v___x_1360_, 0, v___x_1373_);
v___x_1394_ = v___x_1360_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1373_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v___x_1392_);
v___x_1394_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
return v___x_1395_;
}
}
else
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1402_; 
lean_dec(v_pos_1370_);
v___x_1397_ = lean_string_utf8_next_fast(v_str_1375_, v___x_1380_);
lean_dec(v___x_1380_);
v___x_1398_ = lean_nat_sub(v___x_1397_, v_startInclusive_1376_);
v___x_1399_ = lean_nat_add(v_col_1372_, v___x_1389_);
lean_dec(v_col_1372_);
v___x_1400_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1400_, 0, v___x_1398_);
lean_ctor_set(v___x_1400_, 1, v_stop_1371_);
lean_ctor_set(v___x_1400_, 2, v___x_1399_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*3, v___x_1383_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___x_1400_);
lean_ctor_set(v___x_1360_, 0, v___x_1373_);
v___x_1402_ = v___x_1360_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1373_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v___x_1400_);
v___x_1402_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v___x_1403_; 
v___x_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
return v___x_1403_;
}
}
}
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
lean_dec(v_pos_1370_);
lean_dec_ref(v___y_1369_);
v___x_1405_ = lean_string_utf8_next_fast(v_str_1375_, v___x_1380_);
lean_dec(v___x_1380_);
v___x_1406_ = lean_nat_sub(v___x_1405_, v_startInclusive_1376_);
v___x_1407_ = lean_unsigned_to_nat(1u);
v___x_1408_ = lean_nat_add(v_col_1372_, v___x_1407_);
lean_dec(v_col_1372_);
v___x_1409_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1409_, 0, v___x_1406_);
lean_ctor_set(v___x_1409_, 1, v_stop_1371_);
lean_ctor_set(v___x_1409_, 2, v___x_1408_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*3, v_decide_1379_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 1, v___x_1409_);
lean_ctor_set(v___x_1360_, 0, v___x_1373_);
v___x_1411_ = v___x_1360_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1373_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v___x_1409_);
v___x_1411_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
return v___x_1412_;
}
}
}
else
{
lean_dec(v_col_1372_);
lean_dec(v_stop_1371_);
lean_dec(v_pos_1370_);
lean_del_object(v___x_1360_);
v___y_1353_ = v___x_1373_;
v___y_1354_ = v___y_1369_;
goto v___jp_1352_;
}
}
}
v___jp_1414_:
{
lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___x_1416_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___closed__0);
v___x_1417_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1415_, v___x_1416_);
lean_dec(v___y_1415_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; 
lean_dec(v_col_1367_);
lean_dec(v_stop_1366_);
lean_dec(v_pos_1365_);
lean_del_object(v___x_1360_);
lean_dec_ref(v_after_1357_);
v___x_1418_ = lean_box(0);
return v___x_1418_;
}
else
{
uint8_t v___x_1419_; 
v___x_1419_ = lean_nat_dec_lt(v_pos_1365_, v_stop_1366_);
if (v___x_1419_ == 0)
{
lean_inc(v_pos_1365_);
v___y_1369_ = v_after_1357_;
v_pos_1370_ = v_pos_1365_;
v_stop_1371_ = v_stop_1366_;
v_col_1372_ = v_col_1367_;
goto v___jp_1368_;
}
else
{
lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1434_; 
v_isSharedCheck_1434_ = !lean_is_exclusive(v_after_1357_);
if (v_isSharedCheck_1434_ == 0)
{
lean_object* v_unused_1435_; lean_object* v_unused_1436_; lean_object* v_unused_1437_; 
v_unused_1435_ = lean_ctor_get(v_after_1357_, 2);
lean_dec(v_unused_1435_);
v_unused_1436_ = lean_ctor_get(v_after_1357_, 1);
lean_dec(v_unused_1436_);
v_unused_1437_ = lean_ctor_get(v_after_1357_, 0);
lean_dec(v_unused_1437_);
v___x_1421_ = v_after_1357_;
v_isShared_1422_ = v_isSharedCheck_1434_;
goto v_resetjp_1420_;
}
else
{
lean_dec(v_after_1357_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1434_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v_str_1423_; lean_object* v_startInclusive_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; lean_object* v___x_1432_; 
v_str_1423_ = lean_ctor_get(v_s_1350_, 0);
v_startInclusive_1424_ = lean_ctor_get(v_s_1350_, 1);
v___x_1425_ = lean_nat_add(v_startInclusive_1424_, v_pos_1365_);
v___x_1426_ = lean_string_utf8_next_fast(v_str_1423_, v___x_1425_);
lean_dec(v___x_1425_);
v___x_1427_ = lean_nat_sub(v___x_1426_, v_startInclusive_1424_);
v___x_1428_ = lean_unsigned_to_nat(1u);
v___x_1429_ = lean_nat_add(v_col_1367_, v___x_1428_);
lean_dec(v_col_1367_);
v___x_1430_ = 0;
lean_inc(v___x_1429_);
lean_inc(v_stop_1366_);
lean_inc(v___x_1427_);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 2, v___x_1429_);
lean_ctor_set(v___x_1421_, 0, v___x_1427_);
v___x_1432_ = v___x_1421_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_stop_1366_);
lean_ctor_set(v_reuseFailAlloc_1433_, 2, v___x_1429_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_ctor_set_uint8(v___x_1432_, sizeof(void*)*3, v___x_1430_);
v___y_1369_ = v___x_1432_;
v_pos_1370_ = v___x_1427_;
v_stop_1371_ = v_stop_1366_;
v_col_1372_ = v___x_1429_;
goto v___jp_1368_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f___boxed(lean_object* v_s_1451_, lean_object* v_line_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_1451_, v_line_1452_);
lean_dec_ref(v_s_1451_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(lean_object* v_endExclusive_1454_, lean_object* v_startInclusive_1455_, lean_object* v_s_1456_, lean_object* v_str_1457_, lean_object* v_afterMarker_1458_){
_start:
{
lean_object* v___y_1460_; lean_object* v_pos_1475_; lean_object* v_stop_1476_; lean_object* v_col_1477_; uint8_t v_partialTab_1478_; uint8_t v___x_1479_; 
v_pos_1475_ = lean_ctor_get(v_afterMarker_1458_, 0);
v_stop_1476_ = lean_ctor_get(v_afterMarker_1458_, 1);
v_col_1477_ = lean_ctor_get(v_afterMarker_1458_, 2);
v_partialTab_1478_ = lean_ctor_get_uint8(v_afterMarker_1458_, sizeof(void*)*3);
v___x_1479_ = lean_nat_dec_le(v_stop_1476_, v_pos_1475_);
if (v___x_1479_ == 0)
{
uint8_t v___x_1480_; 
v___x_1480_ = lean_nat_dec_lt(v_pos_1475_, v_stop_1476_);
if (v___x_1480_ == 0)
{
lean_object* v___x_1481_; 
lean_dec_ref(v_afterMarker_1458_);
v___x_1481_ = lean_box(0);
return v___x_1481_;
}
else
{
lean_object* v___x_1482_; uint8_t v_decide_1483_; 
v___x_1482_ = lean_nat_sub(v_endExclusive_1454_, v_startInclusive_1455_);
v_decide_1483_ = lean_nat_dec_eq(v_pos_1475_, v___x_1482_);
lean_dec(v___x_1482_);
if (v_decide_1483_ == 0)
{
lean_object* v___x_1484_; uint32_t v___x_1485_; uint32_t v___x_1486_; uint8_t v___x_1487_; 
v___x_1484_ = lean_nat_add(v_startInclusive_1455_, v_pos_1475_);
v___x_1485_ = lean_string_utf8_get_fast(v_str_1457_, v___x_1484_);
lean_dec(v___x_1484_);
v___x_1486_ = 32;
v___x_1487_ = lean_uint32_dec_eq(v___x_1485_, v___x_1486_);
if (v___x_1487_ == 0)
{
uint32_t v___x_1488_; uint8_t v___x_1489_; 
v___x_1488_ = 9;
v___x_1489_ = lean_uint32_dec_eq(v___x_1485_, v___x_1488_);
if (v___x_1489_ == 0)
{
lean_object* v___x_1490_; 
lean_dec_ref(v_afterMarker_1458_);
v___x_1490_ = lean_box(0);
return v___x_1490_;
}
else
{
goto v___jp_1466_;
}
}
else
{
goto v___jp_1466_;
}
}
else
{
lean_object* v___x_1491_; 
lean_dec_ref(v_afterMarker_1458_);
v___x_1491_ = lean_box(0);
return v___x_1491_;
}
}
}
else
{
lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1501_; 
lean_inc(v_col_1477_);
lean_inc(v_stop_1476_);
lean_inc(v_pos_1475_);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_afterMarker_1458_);
if (v_isSharedCheck_1501_ == 0)
{
lean_object* v_unused_1502_; lean_object* v_unused_1503_; lean_object* v_unused_1504_; 
v_unused_1502_ = lean_ctor_get(v_afterMarker_1458_, 2);
lean_dec(v_unused_1502_);
v_unused_1503_ = lean_ctor_get(v_afterMarker_1458_, 1);
lean_dec(v_unused_1503_);
v_unused_1504_ = lean_ctor_get(v_afterMarker_1458_, 0);
lean_dec(v_unused_1504_);
v___x_1493_ = v_afterMarker_1458_;
v_isShared_1494_ = v_isSharedCheck_1501_;
goto v_resetjp_1492_;
}
else
{
lean_dec(v_afterMarker_1458_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1501_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1498_; 
v___x_1495_ = lean_unsigned_to_nat(1u);
v___x_1496_ = lean_nat_add(v_col_1477_, v___x_1495_);
lean_dec(v_col_1477_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 2, v___x_1496_);
v___x_1498_ = v___x_1493_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_pos_1475_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_stop_1476_);
lean_ctor_set(v_reuseFailAlloc_1500_, 2, v___x_1496_);
lean_ctor_set_uint8(v_reuseFailAlloc_1500_, sizeof(void*)*3, v_partialTab_1478_);
v___x_1498_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
lean_object* v___x_1499_; 
v___x_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1498_);
return v___x_1499_;
}
}
}
v___jp_1459_:
{
lean_object* v___x_1461_; lean_object* v_fst_1462_; lean_object* v___x_1463_; 
v___x_1461_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_1456_, v_afterMarker_1458_, v___y_1460_);
v_fst_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_fst_1462_);
lean_dec_ref(v___x_1461_);
v___x_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1463_, 0, v_fst_1462_);
return v___x_1463_;
}
v___jp_1464_:
{
lean_object* v___x_1465_; 
v___x_1465_ = lean_unsigned_to_nat(1u);
v___y_1460_ = v___x_1465_;
goto v___jp_1459_;
}
v___jp_1466_:
{
lean_object* v___x_1467_; lean_object* v_fst_1468_; lean_object* v_snd_1469_; lean_object* v_pos_1470_; lean_object* v_stop_1471_; uint8_t v___x_1472_; 
lean_inc_ref(v_afterMarker_1458_);
v___x_1467_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_1456_, v_afterMarker_1458_);
v_fst_1468_ = lean_ctor_get(v___x_1467_, 0);
lean_inc(v_fst_1468_);
v_snd_1469_ = lean_ctor_get(v___x_1467_, 1);
lean_inc(v_snd_1469_);
lean_dec_ref(v___x_1467_);
v_pos_1470_ = lean_ctor_get(v_fst_1468_, 0);
lean_inc(v_pos_1470_);
v_stop_1471_ = lean_ctor_get(v_fst_1468_, 1);
lean_inc(v_stop_1471_);
lean_dec(v_fst_1468_);
v___x_1472_ = lean_nat_dec_le(v_stop_1471_, v_pos_1470_);
lean_dec(v_pos_1470_);
lean_dec(v_stop_1471_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; uint8_t v___x_1474_; 
v___x_1473_ = lean_unsigned_to_nat(5u);
v___x_1474_ = lean_nat_dec_le(v___x_1473_, v_snd_1469_);
if (v___x_1474_ == 0)
{
v___y_1460_ = v_snd_1469_;
goto v___jp_1459_;
}
else
{
lean_dec(v_snd_1469_);
goto v___jp_1464_;
}
}
else
{
lean_dec(v_snd_1469_);
goto v___jp_1464_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0___boxed(lean_object* v_endExclusive_1505_, lean_object* v_startInclusive_1506_, lean_object* v_s_1507_, lean_object* v_str_1508_, lean_object* v_afterMarker_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1505_, v_startInclusive_1506_, v_s_1507_, v_str_1508_, v_afterMarker_1509_);
lean_dec_ref(v_str_1508_);
lean_dec_ref(v_s_1507_);
lean_dec(v_startInclusive_1506_);
lean_dec(v_endExclusive_1505_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(lean_object* v_s_1511_, uint32_t v___x_1512_, lean_object* v_a_1513_){
_start:
{
lean_object* v_snd_1514_; lean_object* v_fst_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1582_; 
v_snd_1514_ = lean_ctor_get(v_a_1513_, 1);
v_fst_1515_ = lean_ctor_get(v_a_1513_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v_a_1513_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1517_ = v_a_1513_;
v_isShared_1518_ = v_isSharedCheck_1582_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_snd_1514_);
lean_inc(v_fst_1515_);
lean_dec(v_a_1513_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1582_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v_fst_1519_; lean_object* v_snd_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1581_; 
v_fst_1519_ = lean_ctor_get(v_snd_1514_, 0);
v_snd_1520_ = lean_ctor_get(v_snd_1514_, 1);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_snd_1514_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1522_ = v_snd_1514_;
v_isShared_1523_ = v_isSharedCheck_1581_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_snd_1520_);
lean_inc(v_fst_1519_);
lean_dec(v_snd_1514_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1581_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___x_1536_ = lean_unsigned_to_nat(10u);
v___x_1537_ = lean_nat_dec_lt(v_fst_1519_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_del_object(v___x_1522_);
lean_del_object(v___x_1517_);
v___x_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1538_, 0, v_fst_1519_);
lean_ctor_set(v___x_1538_, 1, v_snd_1520_);
v___x_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1539_, 0, v_fst_1515_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1539_);
return v___x_1540_;
}
else
{
lean_object* v_pos_1541_; lean_object* v_stop_1542_; lean_object* v_col_1543_; uint8_t v___x_1544_; 
v_pos_1541_ = lean_ctor_get(v_fst_1515_, 0);
v_stop_1542_ = lean_ctor_get(v_fst_1515_, 1);
v_col_1543_ = lean_ctor_get(v_fst_1515_, 2);
v___x_1544_ = lean_nat_dec_lt(v_pos_1541_, v_stop_1542_);
if (v___x_1544_ == 0)
{
lean_del_object(v___x_1522_);
lean_del_object(v___x_1517_);
goto v___jp_1532_;
}
else
{
lean_object* v_str_1545_; lean_object* v_startInclusive_1546_; lean_object* v_endExclusive_1547_; lean_object* v___x_1548_; uint8_t v_decide_1549_; 
v_str_1545_ = lean_ctor_get(v_s_1511_, 0);
v_startInclusive_1546_ = lean_ctor_get(v_s_1511_, 1);
v_endExclusive_1547_ = lean_ctor_get(v_s_1511_, 2);
v___x_1548_ = lean_nat_sub(v_endExclusive_1547_, v_startInclusive_1546_);
v_decide_1549_ = lean_nat_dec_eq(v_pos_1541_, v___x_1548_);
lean_dec(v___x_1548_);
if (v_decide_1549_ == 0)
{
lean_object* v___x_1550_; uint32_t v___x_1551_; uint32_t v___x_1552_; uint8_t v___x_1553_; 
v___x_1550_ = lean_nat_add(v_startInclusive_1546_, v_pos_1541_);
v___x_1551_ = lean_string_utf8_get_fast(v_str_1545_, v___x_1550_);
v___x_1552_ = 48;
v___x_1553_ = lean_uint32_dec_le(v___x_1552_, v___x_1551_);
if (v___x_1553_ == 0)
{
lean_dec(v___x_1550_);
goto v___jp_1524_;
}
else
{
uint32_t v___x_1554_; uint8_t v___x_1555_; 
v___x_1554_ = 57;
v___x_1555_ = lean_uint32_dec_le(v___x_1551_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_dec(v___x_1550_);
goto v___jp_1524_;
}
else
{
lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1577_; 
lean_inc(v_col_1543_);
lean_inc(v_stop_1542_);
lean_del_object(v___x_1522_);
lean_del_object(v___x_1517_);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_fst_1515_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; lean_object* v_unused_1579_; lean_object* v_unused_1580_; 
v_unused_1578_ = lean_ctor_get(v_fst_1515_, 2);
lean_dec(v_unused_1578_);
v_unused_1579_ = lean_ctor_get(v_fst_1515_, 1);
lean_dec(v_unused_1579_);
v_unused_1580_ = lean_ctor_get(v_fst_1515_, 0);
lean_dec(v_unused_1580_);
v___x_1557_ = v_fst_1515_;
v_isShared_1558_ = v_isSharedCheck_1577_;
goto v_resetjp_1556_;
}
else
{
lean_dec(v_fst_1515_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1577_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
uint32_t v___x_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1559_ = 43;
v___x_1560_ = lean_uint32_dec_eq(v___x_1512_, v___x_1559_);
v___x_1561_ = lean_nat_mul(v_snd_1520_, v___x_1536_);
lean_dec(v_snd_1520_);
v___x_1562_ = lean_uint32_to_nat(v___x_1551_);
v___x_1563_ = lean_unsigned_to_nat(48u);
v___x_1564_ = lean_nat_sub(v___x_1562_, v___x_1563_);
lean_dec(v___x_1562_);
v___x_1565_ = lean_nat_add(v___x_1561_, v___x_1564_);
lean_dec(v___x_1564_);
lean_dec(v___x_1561_);
v___x_1566_ = lean_unsigned_to_nat(1u);
v___x_1567_ = lean_nat_add(v_fst_1519_, v___x_1566_);
lean_dec(v_fst_1519_);
v___x_1568_ = lean_string_utf8_next_fast(v_str_1545_, v___x_1550_);
lean_dec(v___x_1550_);
v___x_1569_ = lean_nat_sub(v___x_1568_, v_startInclusive_1546_);
v___x_1570_ = lean_nat_add(v_col_1543_, v___x_1566_);
lean_dec(v_col_1543_);
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 2, v___x_1570_);
lean_ctor_set(v___x_1557_, 0, v___x_1569_);
v___x_1572_ = v___x_1557_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_stop_1542_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v___x_1570_);
v___x_1572_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
lean_ctor_set_uint8(v___x_1572_, sizeof(void*)*3, v___x_1560_);
v___x_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1567_);
lean_ctor_set(v___x_1573_, 1, v___x_1565_);
v___x_1574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1572_);
lean_ctor_set(v___x_1574_, 1, v___x_1573_);
v_a_1513_ = v___x_1574_;
goto _start;
}
}
}
}
}
else
{
lean_del_object(v___x_1522_);
lean_del_object(v___x_1517_);
goto v___jp_1532_;
}
}
}
v___jp_1524_:
{
lean_object* v___x_1526_; 
if (v_isShared_1523_ == 0)
{
v___x_1526_ = v___x_1522_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_fst_1519_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_snd_1520_);
v___x_1526_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set(v___x_1517_, 1, v___x_1526_);
v___x_1528_ = v___x_1517_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v_fst_1515_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v___x_1526_);
v___x_1528_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
return v___x_1529_;
}
}
}
v___jp_1532_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v_fst_1519_);
lean_ctor_set(v___x_1533_, 1, v_snd_1520_);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v_fst_1515_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
v___x_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
return v___x_1535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg___boxed(lean_object* v_s_1583_, lean_object* v___x_1584_, lean_object* v_a_1585_){
_start:
{
uint32_t v___x_7978__boxed_1586_; lean_object* v_res_1587_; 
v___x_7978__boxed_1586_ = lean_unbox_uint32(v___x_1584_);
lean_dec(v___x_1584_);
v_res_1587_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1583_, v___x_7978__boxed_1586_, v_a_1585_);
lean_dec_ref(v_s_1583_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(lean_object* v_s_1590_, lean_object* v_line_1591_){
_start:
{
lean_object* v_after_1592_; lean_object* v_indent_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1720_; 
v_after_1592_ = lean_ctor_get(v_line_1591_, 0);
v_indent_1593_ = lean_ctor_get(v_line_1591_, 1);
v_isSharedCheck_1720_ = !lean_is_exclusive(v_line_1591_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1595_ = v_line_1591_;
v_isShared_1596_ = v_isSharedCheck_1720_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_indent_1593_);
lean_inc(v_after_1592_);
lean_dec(v_line_1591_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1720_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = lean_unsigned_to_nat(3u);
v___x_1598_ = lean_nat_dec_le(v_indent_1593_, v___x_1597_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1599_; 
lean_del_object(v___x_1595_);
lean_dec(v_indent_1593_);
lean_dec_ref(v_after_1592_);
v___x_1599_ = lean_box(0);
return v___x_1599_;
}
else
{
lean_object* v_pos_1600_; lean_object* v_stop_1601_; lean_object* v_col_1602_; uint8_t v___x_1603_; 
v_pos_1600_ = lean_ctor_get(v_after_1592_, 0);
lean_inc(v_pos_1600_);
v_stop_1601_ = lean_ctor_get(v_after_1592_, 1);
v_col_1602_ = lean_ctor_get(v_after_1592_, 2);
v___x_1603_ = lean_nat_dec_lt(v_pos_1600_, v_stop_1601_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; 
lean_dec(v_pos_1600_);
lean_del_object(v___x_1595_);
lean_dec(v_indent_1593_);
lean_dec_ref(v_after_1592_);
v___x_1604_ = lean_box(0);
return v___x_1604_;
}
else
{
lean_object* v_str_1605_; lean_object* v_startInclusive_1606_; lean_object* v_endExclusive_1607_; lean_object* v___x_1608_; uint8_t v_decide_1609_; 
v_str_1605_ = lean_ctor_get(v_s_1590_, 0);
v_startInclusive_1606_ = lean_ctor_get(v_s_1590_, 1);
v_endExclusive_1607_ = lean_ctor_get(v_s_1590_, 2);
v___x_1608_ = lean_nat_sub(v_endExclusive_1607_, v_startInclusive_1606_);
v_decide_1609_ = lean_nat_dec_eq(v_pos_1600_, v___x_1608_);
if (v_decide_1609_ == 0)
{
lean_object* v___x_1610_; lean_object* v___y_1612_; lean_object* v___y_1613_; uint8_t v___y_1614_; lean_object* v___x_1630_; uint32_t v___x_1631_; uint32_t v___x_1632_; uint8_t v___x_1633_; 
v___x_1610_ = lean_nat_sub(v_col_1602_, v_indent_1593_);
lean_dec(v_indent_1593_);
v___x_1630_ = lean_nat_add(v_startInclusive_1606_, v_pos_1600_);
v___x_1631_ = lean_string_utf8_get_fast(v_str_1605_, v___x_1630_);
v___x_1632_ = 42;
v___x_1633_ = lean_uint32_dec_eq(v___x_1631_, v___x_1632_);
if (v___x_1633_ == 0)
{
uint32_t v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = 45;
v___x_1646_ = lean_uint32_dec_eq(v___x_1631_, v___x_1645_);
if (v___x_1646_ == 0)
{
uint32_t v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = 43;
v___x_1648_ = lean_uint32_dec_eq(v___x_1631_, v___x_1647_);
if (v___x_1648_ == 0)
{
uint32_t v___x_1649_; uint8_t v___x_1650_; 
lean_dec(v___x_1630_);
v___x_1649_ = 48;
v___x_1650_ = lean_uint32_dec_le(v___x_1649_, v___x_1631_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; 
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_after_1592_);
v___x_1651_ = lean_box(0);
return v___x_1651_;
}
else
{
uint32_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = 57;
v___x_1653_ = lean_uint32_dec_le(v___x_1631_, v___x_1652_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; 
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_after_1592_);
v___x_1654_ = lean_box(0);
return v___x_1654_;
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1658_; 
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___closed__0));
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 1, v___x_1656_);
v___x_1658_ = v___x_1595_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_after_1592_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v___x_1656_);
v___x_1658_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1659_; 
v___x_1659_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1590_, v___x_1631_, v___x_1658_);
if (!lean_is_scalar(v___x_1659_))
{
lean_object* v_val_1661_; lean_object* v_snd_1662_; lean_object* v_fst_1663_; lean_object* v_fst_1664_; lean_object* v_snd_1665_; lean_object* v___y_1667_; lean_object* v___y_1668_; uint8_t v___y_1669_; uint8_t v___x_1685_; 
v_val_1661_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_val_1661_);
lean_dec_ref_known(v___x_1659_, 1);
v_snd_1662_ = lean_ctor_get(v_val_1661_, 1);
lean_inc(v_snd_1662_);
v_fst_1663_ = lean_ctor_get(v_val_1661_, 0);
lean_inc(v_fst_1663_);
lean_dec(v_val_1661_);
v_fst_1664_ = lean_ctor_get(v_snd_1662_, 0);
lean_inc(v_fst_1664_);
v_snd_1665_ = lean_ctor_get(v_snd_1662_, 1);
lean_inc(v_snd_1665_);
lean_dec(v_snd_1662_);
v___x_1685_ = lean_nat_dec_eq(v_fst_1664_, v___x_1655_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1686_ = lean_unsigned_to_nat(9u);
v___x_1687_ = lean_nat_dec_le(v_fst_1664_, v___x_1686_);
lean_dec(v_fst_1664_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; 
lean_dec(v_snd_1665_);
lean_dec(v_fst_1663_);
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
v___x_1688_ = lean_box(0);
return v___x_1688_;
}
else
{
lean_object* v_pos_1689_; lean_object* v_stop_1690_; lean_object* v_col_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1716_; 
v_pos_1689_ = lean_ctor_get(v_fst_1663_, 0);
v_stop_1690_ = lean_ctor_get(v_fst_1663_, 1);
v_col_1691_ = lean_ctor_get(v_fst_1663_, 2);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_fst_1663_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1693_ = v_fst_1663_;
v_isShared_1694_ = v_isSharedCheck_1716_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_col_1691_);
lean_inc(v_stop_1690_);
lean_inc(v_pos_1689_);
lean_dec(v_fst_1663_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1716_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
uint8_t v___x_1695_; 
v___x_1695_ = lean_nat_dec_lt(v_pos_1689_, v_stop_1690_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1696_; 
lean_del_object(v___x_1693_);
lean_dec(v_col_1691_);
lean_dec(v_stop_1690_);
lean_dec(v_pos_1689_);
lean_dec(v_snd_1665_);
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
v___x_1696_ = lean_box(0);
return v___x_1696_;
}
else
{
uint8_t v_decide_1697_; 
v_decide_1697_ = lean_nat_dec_eq(v_pos_1689_, v___x_1608_);
lean_dec(v___x_1608_);
if (v_decide_1697_ == 0)
{
lean_object* v___x_1698_; uint32_t v___x_1699_; uint32_t v___x_1700_; uint8_t v___x_1701_; 
v___x_1698_ = lean_nat_add(v_startInclusive_1606_, v_pos_1689_);
lean_dec(v_pos_1689_);
v___x_1699_ = lean_string_utf8_get_fast(v_str_1605_, v___x_1698_);
v___x_1700_ = 46;
v___x_1701_ = lean_uint32_dec_eq(v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
uint32_t v___x_1712_; uint8_t v___x_1713_; 
v___x_1712_ = 41;
v___x_1713_ = lean_uint32_dec_eq(v___x_1699_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; 
lean_dec(v___x_1698_);
lean_del_object(v___x_1693_);
lean_dec(v_col_1691_);
lean_dec(v_stop_1690_);
lean_dec(v_snd_1665_);
lean_dec(v___x_1610_);
lean_dec(v_pos_1600_);
v___x_1714_ = lean_box(0);
return v___x_1714_;
}
else
{
goto v___jp_1702_;
}
}
else
{
goto v___jp_1702_;
}
v___jp_1702_:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1708_; 
v___x_1703_ = lean_string_utf8_next_fast(v_str_1605_, v___x_1698_);
lean_dec(v___x_1698_);
v___x_1704_ = lean_nat_sub(v___x_1703_, v_startInclusive_1606_);
v___x_1705_ = lean_unsigned_to_nat(1u);
v___x_1706_ = lean_nat_add(v_col_1691_, v___x_1705_);
lean_dec(v_col_1691_);
lean_inc(v___x_1704_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 2, v___x_1706_);
lean_ctor_set(v___x_1693_, 0, v___x_1704_);
v___x_1708_ = v___x_1693_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v_stop_1690_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_ctor_set_uint8(v___x_1708_, sizeof(void*)*3, v___x_1648_);
if (v___x_1701_ == 0)
{
uint8_t v___x_1709_; 
v___x_1709_ = 1;
v___y_1667_ = v___x_1708_;
v___y_1668_ = v___x_1704_;
v___y_1669_ = v___x_1709_;
goto v___jp_1666_;
}
else
{
uint8_t v___x_1710_; 
v___x_1710_ = 0;
v___y_1667_ = v___x_1708_;
v___y_1668_ = v___x_1704_;
v___y_1669_ = v___x_1710_;
goto v___jp_1666_;
}
}
}
}
else
{
lean_object* v___x_1715_; 
lean_del_object(v___x_1693_);
lean_dec(v_col_1691_);
lean_dec(v_stop_1690_);
lean_dec(v_pos_1689_);
lean_dec(v_snd_1665_);
lean_dec(v___x_1610_);
lean_dec(v_pos_1600_);
v___x_1715_ = lean_box(0);
return v___x_1715_;
}
}
}
}
}
else
{
lean_object* v___x_1717_; 
lean_dec(v_snd_1665_);
lean_dec(v_fst_1664_);
lean_dec(v_fst_1663_);
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
v___x_1717_ = lean_box(0);
return v___x_1717_;
}
v___jp_1666_:
{
lean_object* v___x_1670_; 
v___x_1670_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1607_, v_startInclusive_1606_, v_s_1590_, v_str_1605_, v___y_1667_);
if (!lean_is_scalar(v___x_1670_))
{
lean_object* v_val_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1684_; 
v_val_1672_ = lean_ctor_get(v___x_1670_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v___x_1670_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1674_ = v___x_1670_;
v_isShared_1675_ = v_isSharedCheck_1684_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_val_1672_);
lean_dec(v___x_1670_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1684_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v_col_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1682_; 
v_col_1676_ = lean_ctor_get(v_val_1672_, 2);
v___x_1677_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1600_, v___y_1668_);
v___x_1678_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_1678_, 0, v_snd_1665_);
lean_ctor_set_uint8(v___x_1678_, sizeof(void*)*1, v___y_1669_);
v___x_1679_ = lean_nat_sub(v_col_1676_, v___x_1610_);
lean_dec(v___x_1610_);
v___x_1680_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1677_);
lean_ctor_set(v___x_1680_, 1, v_val_1672_);
lean_ctor_set(v___x_1680_, 2, v___x_1678_);
lean_ctor_set(v___x_1680_, 3, v___x_1679_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 0, v___x_1680_);
v___x_1682_ = v___x_1674_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v___x_1680_);
v___x_1682_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
return v___x_1682_;
}
}
}
else
{
lean_object* v___x_1671_; 
lean_dec(v___y_1668_);
lean_dec(v_snd_1665_);
lean_dec(v___x_1610_);
lean_dec(v_pos_1600_);
v___x_1671_ = lean_box(0);
return v___x_1671_;
}
}
}
else
{
lean_object* v___x_1660_; 
lean_dec(v___x_1610_);
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
v___x_1660_ = lean_box(0);
return v___x_1660_;
}
}
}
}
}
else
{
lean_inc(v_col_1602_);
lean_inc(v_stop_1601_);
lean_dec(v___x_1608_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_after_1592_);
goto v___jp_1634_;
}
}
else
{
lean_inc(v_col_1602_);
lean_inc(v_stop_1601_);
lean_dec(v___x_1608_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_after_1592_);
goto v___jp_1634_;
}
}
else
{
lean_inc(v_col_1602_);
lean_inc(v_stop_1601_);
lean_dec(v___x_1608_);
lean_del_object(v___x_1595_);
lean_dec_ref(v_after_1592_);
goto v___jp_1634_;
}
v___jp_1611_:
{
lean_object* v___x_1615_; 
v___x_1615_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___lam__0(v_endExclusive_1607_, v_startInclusive_1606_, v_s_1590_, v_str_1605_, v___y_1613_);
if (!lean_is_scalar(v___x_1615_))
{
lean_object* v_val_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1629_; 
v_val_1617_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1619_ = v___x_1615_;
v_isShared_1620_ = v_isSharedCheck_1629_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_val_1617_);
lean_dec(v___x_1615_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1629_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v_col_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1627_; 
v_col_1621_ = lean_ctor_get(v_val_1617_, 2);
v___x_1622_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1600_, v___y_1612_);
v___x_1623_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_1623_, 0, v___y_1614_);
v___x_1624_ = lean_nat_sub(v_col_1621_, v___x_1610_);
lean_dec(v___x_1610_);
v___x_1625_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1622_);
lean_ctor_set(v___x_1625_, 1, v_val_1617_);
lean_ctor_set(v___x_1625_, 2, v___x_1623_);
lean_ctor_set(v___x_1625_, 3, v___x_1624_);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1625_);
v___x_1627_ = v___x_1619_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
else
{
lean_object* v___x_1616_; 
lean_dec(v___y_1612_);
lean_dec(v___x_1610_);
lean_dec(v_pos_1600_);
v___x_1616_ = lean_box(0);
return v___x_1616_;
}
}
v___jp_1634_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1635_ = lean_string_utf8_next_fast(v_str_1605_, v___x_1630_);
lean_dec(v___x_1630_);
v___x_1636_ = lean_nat_sub(v___x_1635_, v_startInclusive_1606_);
v___x_1637_ = lean_unsigned_to_nat(1u);
v___x_1638_ = lean_nat_add(v_col_1602_, v___x_1637_);
lean_dec(v_col_1602_);
lean_inc(v___x_1636_);
v___x_1639_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1639_, 0, v___x_1636_);
lean_ctor_set(v___x_1639_, 1, v_stop_1601_);
lean_ctor_set(v___x_1639_, 2, v___x_1638_);
lean_ctor_set_uint8(v___x_1639_, sizeof(void*)*3, v_decide_1609_);
if (v___x_1633_ == 0)
{
uint32_t v___x_1640_; uint8_t v___x_1641_; 
v___x_1640_ = 45;
v___x_1641_ = lean_uint32_dec_eq(v___x_1631_, v___x_1640_);
if (v___x_1641_ == 0)
{
uint8_t v___x_1642_; 
v___x_1642_ = 2;
v___y_1612_ = v___x_1636_;
v___y_1613_ = v___x_1639_;
v___y_1614_ = v___x_1642_;
goto v___jp_1611_;
}
else
{
uint8_t v___x_1643_; 
v___x_1643_ = 1;
v___y_1612_ = v___x_1636_;
v___y_1613_ = v___x_1639_;
v___y_1614_ = v___x_1643_;
goto v___jp_1611_;
}
}
else
{
uint8_t v___x_1644_; 
v___x_1644_ = 0;
v___y_1612_ = v___x_1636_;
v___y_1613_ = v___x_1639_;
v___y_1614_ = v___x_1644_;
goto v___jp_1611_;
}
}
}
else
{
lean_object* v___x_1719_; 
lean_dec(v___x_1608_);
lean_dec(v_pos_1600_);
lean_del_object(v___x_1595_);
lean_dec(v_indent_1593_);
lean_dec_ref(v_after_1592_);
v___x_1719_ = lean_box(0);
return v___x_1719_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f___boxed(lean_object* v_s_1721_, lean_object* v_line_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_1721_, v_line_1722_);
lean_dec_ref(v_s_1721_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0(lean_object* v_s_1724_, uint32_t v___x_1725_, lean_object* v_inst_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___redArg(v_s_1724_, v___x_1725_, v_a_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0___boxed(lean_object* v_s_1729_, lean_object* v___x_1730_, lean_object* v_inst_1731_, lean_object* v_a_1732_){
_start:
{
uint32_t v___x_8335__boxed_1733_; lean_object* v_res_1734_; 
v___x_8335__boxed_1733_ = lean_unbox_uint32(v___x_1730_);
lean_dec(v___x_1730_);
v_res_1734_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f_spec__0(v_s_1729_, v___x_8335__boxed_1733_, v_inst_1731_, v_a_1732_);
lean_dec_ref(v_s_1729_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(lean_object* v_s_1735_, lean_object* v_a_1736_){
_start:
{
lean_object* v_fst_1737_; lean_object* v_snd_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1781_; 
v_fst_1737_ = lean_ctor_get(v_a_1736_, 0);
v_snd_1738_ = lean_ctor_get(v_a_1736_, 1);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_a_1736_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1740_ = v_a_1736_;
v_isShared_1741_ = v_isSharedCheck_1781_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_snd_1738_);
lean_inc(v_fst_1737_);
lean_dec(v_a_1736_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1781_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v_pos_1742_; lean_object* v_stop_1743_; lean_object* v_col_1744_; uint8_t v___x_1745_; 
v_pos_1742_ = lean_ctor_get(v_fst_1737_, 0);
v_stop_1743_ = lean_ctor_get(v_fst_1737_, 1);
v_col_1744_ = lean_ctor_get(v_fst_1737_, 2);
v___x_1745_ = lean_nat_dec_lt(v_pos_1742_, v_stop_1743_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1747_; 
if (v_isShared_1741_ == 0)
{
v___x_1747_ = v___x_1740_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_fst_1737_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_snd_1738_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
else
{
lean_object* v_str_1749_; lean_object* v_startInclusive_1750_; lean_object* v___x_1751_; uint32_t v___x_1764_; uint32_t v___x_1777_; uint8_t v___x_1778_; 
v_str_1749_ = lean_ctor_get(v_s_1735_, 0);
v_startInclusive_1750_ = lean_ctor_get(v_s_1735_, 1);
v___x_1751_ = lean_nat_add(v_startInclusive_1750_, v_pos_1742_);
v___x_1764_ = lean_string_utf8_get_fast(v_str_1749_, v___x_1751_);
v___x_1777_ = 65;
v___x_1778_ = lean_uint32_dec_le(v___x_1777_, v___x_1764_);
if (v___x_1778_ == 0)
{
goto v___jp_1772_;
}
else
{
uint32_t v___x_1779_; uint8_t v___x_1780_; 
v___x_1779_ = 90;
v___x_1780_ = lean_uint32_dec_le(v___x_1764_, v___x_1779_);
if (v___x_1780_ == 0)
{
goto v___jp_1772_;
}
else
{
lean_inc(v_col_1744_);
lean_inc(v_stop_1743_);
lean_dec(v_fst_1737_);
goto v___jp_1752_;
}
}
v___jp_1752_:
{
uint8_t v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1761_; 
v___x_1753_ = 0;
v___x_1754_ = lean_unsigned_to_nat(1u);
v___x_1755_ = lean_nat_add(v_snd_1738_, v___x_1754_);
lean_dec(v_snd_1738_);
v___x_1756_ = lean_string_utf8_next_fast(v_str_1749_, v___x_1751_);
lean_dec(v___x_1751_);
v___x_1757_ = lean_nat_sub(v___x_1756_, v_startInclusive_1750_);
v___x_1758_ = lean_nat_add(v_col_1744_, v___x_1754_);
lean_dec(v_col_1744_);
v___x_1759_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1759_, 0, v___x_1757_);
lean_ctor_set(v___x_1759_, 1, v_stop_1743_);
lean_ctor_set(v___x_1759_, 2, v___x_1758_);
lean_ctor_set_uint8(v___x_1759_, sizeof(void*)*3, v___x_1753_);
if (v_isShared_1741_ == 0)
{
lean_ctor_set(v___x_1740_, 1, v___x_1755_);
lean_ctor_set(v___x_1740_, 0, v___x_1759_);
v___x_1761_ = v___x_1740_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1759_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v___x_1755_);
v___x_1761_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
v_a_1736_ = v___x_1761_;
goto _start;
}
}
v___jp_1765_:
{
uint32_t v___x_1766_; uint8_t v___x_1767_; 
v___x_1766_ = 48;
v___x_1767_ = lean_uint32_dec_le(v___x_1766_, v___x_1764_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; 
lean_dec(v___x_1751_);
lean_del_object(v___x_1740_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v_fst_1737_);
lean_ctor_set(v___x_1768_, 1, v_snd_1738_);
return v___x_1768_;
}
else
{
uint32_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = 57;
v___x_1770_ = lean_uint32_dec_le(v___x_1764_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; 
lean_dec(v___x_1751_);
lean_del_object(v___x_1740_);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v_fst_1737_);
lean_ctor_set(v___x_1771_, 1, v_snd_1738_);
return v___x_1771_;
}
else
{
lean_inc(v_col_1744_);
lean_inc(v_stop_1743_);
lean_dec(v_fst_1737_);
goto v___jp_1752_;
}
}
}
v___jp_1772_:
{
uint32_t v___x_1773_; uint8_t v___x_1774_; 
v___x_1773_ = 97;
v___x_1774_ = lean_uint32_dec_le(v___x_1773_, v___x_1764_);
if (v___x_1774_ == 0)
{
goto v___jp_1765_;
}
else
{
uint32_t v___x_1775_; uint8_t v___x_1776_; 
v___x_1775_ = 122;
v___x_1776_ = lean_uint32_dec_le(v___x_1764_, v___x_1775_);
if (v___x_1776_ == 0)
{
goto v___jp_1765_;
}
else
{
lean_inc(v_col_1744_);
lean_inc(v_stop_1743_);
lean_dec(v_fst_1737_);
goto v___jp_1752_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg___boxed(lean_object* v_s_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_1782_, v_a_1783_);
lean_dec_ref(v_s_1782_);
return v_res_1784_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1(void){
_start:
{
uint32_t v___x_1798_; lean_object* v___x_1799_; 
v___x_1798_ = 47;
v___x_1799_ = lean_box_uint32(v___x_1798_);
return v___x_1799_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5(void){
_start:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5___boxed__const__1;
v___x_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
return v___x_1801_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1(void){
_start:
{
uint32_t v___x_1813_; lean_object* v___x_1814_; 
v___x_1813_ = 60;
v___x_1814_ = lean_box_uint32(v___x_1813_);
return v___x_1814_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11(void){
_start:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1815_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11___boxed__const__1;
v___x_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(lean_object* v_s_1817_, lean_object* v_line_1818_){
_start:
{
uint32_t v___y_1822_; lean_object* v_after_1833_; lean_object* v_indent_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_2046_; 
v_after_1833_ = lean_ctor_get(v_line_1818_, 0);
v_indent_1834_ = lean_ctor_get(v_line_1818_, 1);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_line_1818_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_1836_ = v_line_1818_;
v_isShared_1837_ = v_isSharedCheck_2046_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_indent_1834_);
lean_inc(v_after_1833_);
lean_dec(v_line_1818_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_2046_;
goto v_resetjp_1835_;
}
v___jp_1819_:
{
lean_object* v___x_1820_; 
v___x_1820_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__0));
return v___x_1820_;
}
v___jp_1821_:
{
uint32_t v___x_1823_; uint8_t v___x_1824_; 
v___x_1823_ = 97;
v___x_1824_ = lean_uint32_dec_le(v___x_1823_, v___y_1822_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_box(0);
return v___x_1825_;
}
else
{
uint32_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = 122;
v___x_1827_ = lean_uint32_dec_le(v___y_1822_, v___x_1826_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_box(0);
return v___x_1828_;
}
else
{
goto v___jp_1819_;
}
}
}
v___jp_1829_:
{
lean_object* v___x_1830_; 
v___x_1830_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__1));
return v___x_1830_;
}
v___jp_1831_:
{
lean_object* v___x_1832_; 
v___x_1832_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__2));
return v___x_1832_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = lean_unsigned_to_nat(3u);
v___x_1839_ = lean_nat_dec_le(v_indent_1834_, v___x_1838_);
lean_dec(v_indent_1834_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; 
lean_del_object(v___x_1836_);
lean_dec_ref(v_after_1833_);
v___x_1840_ = lean_box(0);
return v___x_1840_;
}
else
{
lean_object* v_pos_1841_; lean_object* v_stop_1842_; lean_object* v_col_1843_; lean_object* v___y_1845_; uint8_t v___y_1846_; uint8_t v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; uint8_t v___y_1862_; uint8_t v___y_1868_; uint8_t v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v___y_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; uint8_t v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; uint8_t v___y_1882_; uint8_t v___y_1908_; lean_object* v___y_1909_; uint32_t v___y_1910_; lean_object* v___y_1911_; uint8_t v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v_pos_1922_; lean_object* v_stop_1923_; lean_object* v___y_1939_; lean_object* v___y_1940_; lean_object* v___y_1959_; lean_object* v_pos_1960_; lean_object* v_stop_1961_; lean_object* v___y_1975_; lean_object* v_pos_1976_; lean_object* v_stop_1977_; lean_object* v___y_2011_; uint8_t v___x_2034_; 
v_pos_1841_ = lean_ctor_get(v_after_1833_, 0);
lean_inc(v_pos_1841_);
v_stop_1842_ = lean_ctor_get(v_after_1833_, 1);
lean_inc(v_stop_1842_);
v_col_1843_ = lean_ctor_get(v_after_1833_, 2);
v___x_2034_ = lean_nat_dec_lt(v_pos_1841_, v_stop_1842_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; 
v___x_2035_ = lean_box(0);
v___y_2011_ = v___x_2035_;
goto v___jp_2010_;
}
else
{
lean_object* v_str_2036_; lean_object* v_startInclusive_2037_; lean_object* v_endExclusive_2038_; lean_object* v___x_2039_; uint8_t v_decide_2040_; 
v_str_2036_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_2037_ = lean_ctor_get(v_s_1817_, 1);
v_endExclusive_2038_ = lean_ctor_get(v_s_1817_, 2);
v___x_2039_ = lean_nat_sub(v_endExclusive_2038_, v_startInclusive_2037_);
v_decide_2040_ = lean_nat_dec_eq(v_pos_1841_, v___x_2039_);
lean_dec(v___x_2039_);
if (v_decide_2040_ == 0)
{
lean_object* v___x_2041_; uint32_t v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2041_ = lean_nat_add(v_startInclusive_2037_, v_pos_1841_);
v___x_2042_ = lean_string_utf8_get_fast(v_str_2036_, v___x_2041_);
lean_dec(v___x_2041_);
v___x_2043_ = lean_box_uint32(v___x_2042_);
v___x_2044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2043_);
v___y_2011_ = v___x_2044_;
goto v___jp_2010_;
}
else
{
lean_object* v___x_2045_; 
v___x_2045_ = lean_box(0);
v___y_2011_ = v___x_2045_;
goto v___jp_2010_;
}
}
v___jp_1844_:
{
lean_object* v_pos_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v_pos_1847_ = lean_ctor_get(v___y_1845_, 0);
lean_inc(v_pos_1847_);
lean_dec_ref(v___y_1845_);
v___x_1848_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1847_, v_stop_1842_);
v___x_1849_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_1848_);
v___x_1850_ = l_Lean_Markdown_InlineSource_ofLines(v_s_1817_, v___x_1849_);
v___x_1851_ = l_Lean_Markdown_InlineSource_startPos___redArg(v___x_1850_);
v___x_1852_ = l_Lean_Markdown_InlineSource_stopPos___redArg(v___x_1850_);
v___x_1853_ = l_Lean_Markdown_InlineSource_cursor___redArg(v___x_1850_, v___x_1851_, v___x_1852_);
v___x_1854_ = l_Lean_Markdown_parseCompleteTagLine_x3f(v_s_1817_, v___x_1853_);
if (!lean_is_scalar(v___x_1854_))
{
lean_dec_ref_known(v___x_1854_, 1);
goto v___jp_1831_;
}
else
{
if (v___y_1846_ == 0)
{
lean_object* v___x_1855_; 
v___x_1855_ = lean_box(0);
return v___x_1855_;
}
else
{
goto v___jp_1831_;
}
}
}
v___jp_1856_:
{
uint8_t v___x_1863_; 
v___x_1863_ = l_Lean_Markdown_isBlockTagName(v_s_1817_, v___y_1858_);
if (v___x_1863_ == 0)
{
lean_dec(v___y_1860_);
lean_dec(v___y_1859_);
v___y_1845_ = v___y_1861_;
v___y_1846_ = v___x_1863_;
goto v___jp_1844_;
}
else
{
if (v___y_1857_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1864_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_1860_, v___y_1859_);
v___x_1865_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__3));
v___x_1866_ = l_Lean_Markdown_startsWithAscii(v_s_1817_, v___x_1864_, v___x_1865_, v___y_1862_);
if (v___x_1866_ == 0)
{
v___y_1845_ = v___y_1861_;
v___y_1846_ = v___x_1866_;
goto v___jp_1844_;
}
else
{
lean_dec_ref(v___y_1861_);
lean_dec(v_stop_1842_);
goto v___jp_1829_;
}
}
else
{
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec(v_stop_1842_);
goto v___jp_1829_;
}
}
}
v___jp_1867_:
{
if (v___y_1868_ == 0)
{
if (v___y_1869_ == 0)
{
v___y_1857_ = v___y_1874_;
v___y_1858_ = v___y_1870_;
v___y_1859_ = v___y_1871_;
v___y_1860_ = v___y_1873_;
v___y_1861_ = v___y_1872_;
v___y_1862_ = v___y_1869_;
goto v___jp_1856_;
}
else
{
if (v___y_1874_ == 0)
{
v___y_1857_ = v___y_1874_;
v___y_1858_ = v___y_1870_;
v___y_1859_ = v___y_1871_;
v___y_1860_ = v___y_1873_;
v___y_1861_ = v___y_1872_;
v___y_1862_ = v___y_1874_;
goto v___jp_1856_;
}
else
{
uint8_t v___x_1875_; 
lean_inc_ref(v___y_1870_);
v___x_1875_ = l_Lean_Markdown_isRawTextTagName(v_s_1817_, v___y_1870_);
if (v___x_1875_ == 0)
{
v___y_1857_ = v___y_1874_;
v___y_1858_ = v___y_1870_;
v___y_1859_ = v___y_1871_;
v___y_1860_ = v___y_1873_;
v___y_1861_ = v___y_1872_;
v___y_1862_ = v___x_1875_;
goto v___jp_1856_;
}
else
{
lean_object* v___x_1876_; 
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v_stop_1842_);
v___x_1876_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__4));
return v___x_1876_;
}
}
}
}
else
{
uint8_t v___x_1877_; 
v___x_1877_ = 0;
v___y_1857_ = v___y_1874_;
v___y_1858_ = v___y_1870_;
v___y_1859_ = v___y_1871_;
v___y_1860_ = v___y_1873_;
v___y_1861_ = v___y_1872_;
v___y_1862_ = v___x_1877_;
goto v___jp_1856_;
}
}
v___jp_1878_:
{
lean_object* v_count_1883_; lean_object* v___x_1885_; 
v_count_1883_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___y_1880_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 1, v_count_1883_);
lean_ctor_set(v___x_1836_, 0, v___y_1880_);
v___x_1885_ = v___x_1836_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___y_1880_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_count_1883_);
v___x_1885_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1886_; lean_object* v_fst_1887_; lean_object* v_pos_1888_; lean_object* v_pos_1889_; lean_object* v_stop_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v___x_1886_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_1817_, v___x_1885_);
v_fst_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc(v_fst_1887_);
lean_dec_ref(v___x_1886_);
v_pos_1888_ = lean_ctor_get(v___y_1880_, 0);
lean_inc(v_pos_1888_);
lean_dec_ref(v___y_1880_);
v_pos_1889_ = lean_ctor_get(v_fst_1887_, 0);
lean_inc_n(v_pos_1889_, 2);
v_stop_1890_ = lean_ctor_get(v_fst_1887_, 1);
lean_inc(v_stop_1890_);
lean_dec(v_fst_1887_);
v___x_1891_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_1888_, v_pos_1889_);
v___x_1892_ = lean_nat_dec_lt(v_pos_1889_, v_stop_1890_);
if (v___x_1892_ == 0)
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1839_;
goto v___jp_1867_;
}
else
{
lean_object* v_str_1893_; lean_object* v_startInclusive_1894_; lean_object* v_endExclusive_1895_; lean_object* v___x_1896_; uint8_t v_decide_1897_; 
v_str_1893_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_1894_ = lean_ctor_get(v_s_1817_, 1);
v_endExclusive_1895_ = lean_ctor_get(v_s_1817_, 2);
v___x_1896_ = lean_nat_sub(v_endExclusive_1895_, v_startInclusive_1894_);
v_decide_1897_ = lean_nat_dec_eq(v_pos_1889_, v___x_1896_);
lean_dec(v___x_1896_);
if (v_decide_1897_ == 0)
{
lean_object* v___x_1898_; uint32_t v___x_1899_; uint32_t v___x_1900_; uint8_t v___x_1901_; 
v___x_1898_ = lean_nat_add(v_startInclusive_1894_, v_pos_1889_);
v___x_1899_ = lean_string_utf8_get_fast(v_str_1893_, v___x_1898_);
lean_dec(v___x_1898_);
v___x_1900_ = 32;
v___x_1901_ = lean_uint32_dec_eq(v___x_1899_, v___x_1900_);
if (v___x_1901_ == 0)
{
uint32_t v___x_1902_; uint8_t v___x_1903_; 
v___x_1902_ = 9;
v___x_1903_ = lean_uint32_dec_eq(v___x_1899_, v___x_1902_);
if (v___x_1903_ == 0)
{
uint32_t v___x_1904_; uint8_t v___x_1905_; 
v___x_1904_ = 62;
v___x_1905_ = lean_uint32_dec_eq(v___x_1899_, v___x_1904_);
if (v___x_1905_ == 0)
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1905_;
goto v___jp_1867_;
}
else
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1839_;
goto v___jp_1867_;
}
}
else
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1839_;
goto v___jp_1867_;
}
}
else
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1839_;
goto v___jp_1867_;
}
}
else
{
v___y_1868_ = v___y_1879_;
v___y_1869_ = v___y_1882_;
v___y_1870_ = v___x_1891_;
v___y_1871_ = v_stop_1890_;
v___y_1872_ = v___y_1881_;
v___y_1873_ = v_pos_1889_;
v___y_1874_ = v___x_1839_;
goto v___jp_1867_;
}
}
}
}
v___jp_1907_:
{
uint32_t v___x_1912_; uint8_t v___x_1913_; 
v___x_1912_ = 97;
v___x_1913_ = lean_uint32_dec_le(v___x_1912_, v___y_1910_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; 
lean_dec_ref(v___y_1911_);
lean_dec_ref(v___y_1909_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1914_ = lean_box(0);
return v___x_1914_;
}
else
{
uint32_t v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = 122;
v___x_1916_ = lean_uint32_dec_le(v___y_1910_, v___x_1915_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; 
lean_dec_ref(v___y_1911_);
lean_dec_ref(v___y_1909_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1917_ = lean_box(0);
return v___x_1917_;
}
else
{
v___y_1879_ = v___y_1908_;
v___y_1880_ = v___y_1909_;
v___y_1881_ = v___y_1911_;
v___y_1882_ = v___x_1916_;
goto v___jp_1878_;
}
}
}
v___jp_1918_:
{
uint8_t v___x_1924_; 
v___x_1924_ = lean_nat_dec_lt(v_pos_1922_, v_stop_1923_);
lean_dec(v_stop_1923_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; 
lean_dec(v_pos_1922_);
lean_dec_ref(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1925_ = lean_box(0);
return v___x_1925_;
}
else
{
lean_object* v_str_1926_; lean_object* v_startInclusive_1927_; lean_object* v_endExclusive_1928_; lean_object* v___x_1929_; uint8_t v_decide_1930_; 
v_str_1926_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_1927_ = lean_ctor_get(v_s_1817_, 1);
v_endExclusive_1928_ = lean_ctor_get(v_s_1817_, 2);
v___x_1929_ = lean_nat_sub(v_endExclusive_1928_, v_startInclusive_1927_);
v_decide_1930_ = lean_nat_dec_eq(v_pos_1922_, v___x_1929_);
lean_dec(v___x_1929_);
if (v_decide_1930_ == 0)
{
lean_object* v___x_1931_; uint32_t v___x_1932_; uint32_t v___x_1933_; uint8_t v___x_1934_; 
v___x_1931_ = lean_nat_add(v_startInclusive_1927_, v_pos_1922_);
lean_dec(v_pos_1922_);
v___x_1932_ = lean_string_utf8_get_fast(v_str_1926_, v___x_1931_);
lean_dec(v___x_1931_);
v___x_1933_ = 65;
v___x_1934_ = lean_uint32_dec_le(v___x_1933_, v___x_1932_);
if (v___x_1934_ == 0)
{
v___y_1908_ = v___y_1919_;
v___y_1909_ = v___y_1921_;
v___y_1910_ = v___x_1932_;
v___y_1911_ = v___y_1920_;
goto v___jp_1907_;
}
else
{
uint32_t v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = 90;
v___x_1936_ = lean_uint32_dec_le(v___x_1932_, v___x_1935_);
if (v___x_1936_ == 0)
{
v___y_1908_ = v___y_1919_;
v___y_1909_ = v___y_1921_;
v___y_1910_ = v___x_1932_;
v___y_1911_ = v___y_1920_;
goto v___jp_1907_;
}
else
{
v___y_1879_ = v___y_1919_;
v___y_1880_ = v___y_1921_;
v___y_1881_ = v___y_1920_;
v___y_1882_ = v___x_1936_;
goto v___jp_1878_;
}
}
}
else
{
lean_object* v___x_1937_; 
lean_dec(v_pos_1922_);
lean_dec_ref(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1937_ = lean_box(0);
return v___x_1937_;
}
}
}
v___jp_1938_:
{
lean_object* v___x_1941_; uint8_t v___x_1942_; 
v___x_1941_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__5);
v___x_1942_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_1940_, v___x_1941_);
lean_dec(v___y_1940_);
if (v___x_1942_ == 0)
{
lean_object* v_pos_1943_; lean_object* v_stop_1944_; 
v_pos_1943_ = lean_ctor_get(v___y_1939_, 0);
lean_inc(v_pos_1943_);
v_stop_1944_ = lean_ctor_get(v___y_1939_, 1);
lean_inc(v_stop_1944_);
lean_inc_ref(v___y_1939_);
v___y_1919_ = v___x_1942_;
v___y_1920_ = v___y_1939_;
v___y_1921_ = v___y_1939_;
v_pos_1922_ = v_pos_1943_;
v_stop_1923_ = v_stop_1944_;
goto v___jp_1918_;
}
else
{
lean_object* v_pos_1945_; lean_object* v_stop_1946_; lean_object* v_col_1947_; uint8_t v___x_1948_; 
v_pos_1945_ = lean_ctor_get(v___y_1939_, 0);
v_stop_1946_ = lean_ctor_get(v___y_1939_, 1);
lean_inc(v_stop_1946_);
v_col_1947_ = lean_ctor_get(v___y_1939_, 2);
v___x_1948_ = lean_nat_dec_lt(v_pos_1945_, v_stop_1946_);
if (v___x_1948_ == 0)
{
lean_inc(v_pos_1945_);
lean_inc_ref(v___y_1939_);
v___y_1919_ = v___x_1942_;
v___y_1920_ = v___y_1939_;
v___y_1921_ = v___y_1939_;
v_pos_1922_ = v_pos_1945_;
v_stop_1923_ = v_stop_1946_;
goto v___jp_1918_;
}
else
{
lean_object* v_str_1949_; lean_object* v_startInclusive_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; uint8_t v___x_1956_; lean_object* v___x_1957_; 
v_str_1949_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_1950_ = lean_ctor_get(v_s_1817_, 1);
v___x_1951_ = lean_nat_add(v_startInclusive_1950_, v_pos_1945_);
v___x_1952_ = lean_string_utf8_next_fast(v_str_1949_, v___x_1951_);
lean_dec(v___x_1951_);
v___x_1953_ = lean_nat_sub(v___x_1952_, v_startInclusive_1950_);
v___x_1954_ = lean_unsigned_to_nat(1u);
v___x_1955_ = lean_nat_add(v_col_1947_, v___x_1954_);
v___x_1956_ = 0;
lean_inc(v_stop_1946_);
lean_inc(v___x_1953_);
v___x_1957_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1957_, 0, v___x_1953_);
lean_ctor_set(v___x_1957_, 1, v_stop_1946_);
lean_ctor_set(v___x_1957_, 2, v___x_1955_);
lean_ctor_set_uint8(v___x_1957_, sizeof(void*)*3, v___x_1956_);
v___y_1919_ = v___x_1942_;
v___y_1920_ = v___y_1939_;
v___y_1921_ = v___x_1957_;
v_pos_1922_ = v___x_1953_;
v_stop_1923_ = v_stop_1946_;
goto v___jp_1918_;
}
}
}
v___jp_1958_:
{
uint8_t v___x_1962_; 
v___x_1962_ = lean_nat_dec_lt(v_pos_1960_, v_stop_1961_);
lean_dec(v_stop_1961_);
if (v___x_1962_ == 0)
{
lean_object* v___x_1963_; 
lean_dec(v_pos_1960_);
v___x_1963_ = lean_box(0);
v___y_1939_ = v___y_1959_;
v___y_1940_ = v___x_1963_;
goto v___jp_1938_;
}
else
{
lean_object* v_str_1964_; lean_object* v_startInclusive_1965_; lean_object* v_endExclusive_1966_; lean_object* v___x_1967_; uint8_t v_decide_1968_; 
v_str_1964_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_1965_ = lean_ctor_get(v_s_1817_, 1);
v_endExclusive_1966_ = lean_ctor_get(v_s_1817_, 2);
v___x_1967_ = lean_nat_sub(v_endExclusive_1966_, v_startInclusive_1965_);
v_decide_1968_ = lean_nat_dec_eq(v_pos_1960_, v___x_1967_);
lean_dec(v___x_1967_);
if (v_decide_1968_ == 0)
{
lean_object* v___x_1969_; uint32_t v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1969_ = lean_nat_add(v_startInclusive_1965_, v_pos_1960_);
lean_dec(v_pos_1960_);
v___x_1970_ = lean_string_utf8_get_fast(v_str_1964_, v___x_1969_);
lean_dec(v___x_1969_);
v___x_1971_ = lean_box_uint32(v___x_1970_);
v___x_1972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
v___y_1939_ = v___y_1959_;
v___y_1940_ = v___x_1972_;
goto v___jp_1938_;
}
else
{
lean_object* v___x_1973_; 
lean_dec(v_pos_1960_);
v___x_1973_ = lean_box(0);
v___y_1939_ = v___y_1959_;
v___y_1940_ = v___x_1973_;
goto v___jp_1938_;
}
}
}
v___jp_1974_:
{
uint8_t v___x_1978_; 
v___x_1978_ = lean_nat_dec_lt(v_pos_1976_, v_stop_1977_);
if (v___x_1978_ == 0)
{
v___y_1959_ = v___y_1975_;
v_pos_1960_ = v_pos_1976_;
v_stop_1961_ = v_stop_1977_;
goto v___jp_1958_;
}
else
{
lean_object* v_str_1979_; lean_object* v_startInclusive_1980_; lean_object* v_endExclusive_1981_; lean_object* v___x_1982_; uint8_t v_decide_1983_; 
v_str_1979_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_1980_ = lean_ctor_get(v_s_1817_, 1);
v_endExclusive_1981_ = lean_ctor_get(v_s_1817_, 2);
v___x_1982_ = lean_nat_sub(v_endExclusive_1981_, v_startInclusive_1980_);
v_decide_1983_ = lean_nat_dec_eq(v_pos_1976_, v___x_1982_);
if (v_decide_1983_ == 0)
{
lean_object* v___x_1984_; uint32_t v___x_1985_; uint32_t v___x_1986_; uint8_t v___x_1987_; 
v___x_1984_ = lean_nat_add(v_startInclusive_1980_, v_pos_1976_);
v___x_1985_ = lean_string_utf8_get_fast(v_str_1979_, v___x_1984_);
v___x_1986_ = 33;
v___x_1987_ = lean_uint32_dec_eq(v___x_1985_, v___x_1986_);
if (v___x_1987_ == 0)
{
uint32_t v___x_1988_; uint8_t v___x_1989_; 
lean_dec(v___x_1984_);
lean_dec(v___x_1982_);
v___x_1988_ = 63;
v___x_1989_ = lean_uint32_dec_eq(v___x_1985_, v___x_1988_);
if (v___x_1989_ == 0)
{
v___y_1959_ = v___y_1975_;
v_pos_1960_ = v_pos_1976_;
v_stop_1961_ = v_stop_1977_;
goto v___jp_1958_;
}
else
{
lean_object* v___x_1990_; 
lean_dec(v_stop_1977_);
lean_dec(v_pos_1976_);
lean_dec_ref(v___y_1975_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1990_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__6));
return v___x_1990_;
}
}
else
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; uint8_t v___x_1995_; 
lean_dec(v_pos_1976_);
lean_dec_ref(v___y_1975_);
lean_dec(v_stop_1842_);
lean_del_object(v___x_1836_);
v___x_1991_ = lean_string_utf8_next_fast(v_str_1979_, v___x_1984_);
lean_dec(v___x_1984_);
v___x_1992_ = lean_nat_sub(v___x_1991_, v_startInclusive_1980_);
lean_inc(v_stop_1977_);
lean_inc(v___x_1992_);
v___x_1993_ = l_Lean_Markdown_subsliceClamped___redArg(v___x_1992_, v_stop_1977_);
v___x_1994_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__7));
lean_inc_ref(v___x_1993_);
v___x_1995_ = l_Lean_Markdown_startsWithAscii(v_s_1817_, v___x_1993_, v___x_1994_, v_decide_1983_);
if (v___x_1995_ == 0)
{
lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1996_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__8));
v___x_1997_ = l_Lean_Markdown_startsWithAscii(v_s_1817_, v___x_1993_, v___x_1996_, v_decide_1983_);
if (v___x_1997_ == 0)
{
uint8_t v___x_1998_; 
v___x_1998_ = lean_nat_dec_lt(v___x_1992_, v_stop_1977_);
lean_dec(v_stop_1977_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; 
lean_dec(v___x_1992_);
lean_dec(v___x_1982_);
v___x_1999_ = lean_box(0);
return v___x_1999_;
}
else
{
uint8_t v_decide_2000_; 
v_decide_2000_ = lean_nat_dec_eq(v___x_1992_, v___x_1982_);
lean_dec(v___x_1982_);
if (v_decide_2000_ == 0)
{
lean_object* v___x_2001_; uint32_t v___x_2002_; uint32_t v___x_2003_; uint8_t v___x_2004_; 
v___x_2001_ = lean_nat_add(v_startInclusive_1980_, v___x_1992_);
lean_dec(v___x_1992_);
v___x_2002_ = lean_string_utf8_get_fast(v_str_1979_, v___x_2001_);
lean_dec(v___x_2001_);
v___x_2003_ = 65;
v___x_2004_ = lean_uint32_dec_le(v___x_2003_, v___x_2002_);
if (v___x_2004_ == 0)
{
v___y_1822_ = v___x_2002_;
goto v___jp_1821_;
}
else
{
uint32_t v___x_2005_; uint8_t v___x_2006_; 
v___x_2005_ = 90;
v___x_2006_ = lean_uint32_dec_le(v___x_2002_, v___x_2005_);
if (v___x_2006_ == 0)
{
v___y_1822_ = v___x_2002_;
goto v___jp_1821_;
}
else
{
goto v___jp_1819_;
}
}
}
else
{
lean_object* v___x_2007_; 
lean_dec(v___x_1992_);
v___x_2007_ = lean_box(0);
return v___x_2007_;
}
}
}
else
{
lean_object* v___x_2008_; 
lean_dec(v___x_1992_);
lean_dec(v___x_1982_);
lean_dec(v_stop_1977_);
v___x_2008_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__9));
return v___x_2008_;
}
}
else
{
lean_object* v___x_2009_; 
lean_dec_ref(v___x_1993_);
lean_dec(v___x_1992_);
lean_dec(v___x_1982_);
lean_dec(v_stop_1977_);
v___x_2009_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__10));
return v___x_2009_;
}
}
}
else
{
lean_dec(v___x_1982_);
v___y_1959_ = v___y_1975_;
v_pos_1960_ = v_pos_1976_;
v_stop_1961_ = v_stop_1977_;
goto v___jp_1958_;
}
}
}
v___jp_2010_:
{
lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2012_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___closed__11);
v___x_2013_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f_spec__0(v___y_2011_, v___x_2012_);
lean_dec(v___y_2011_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; 
lean_dec(v_stop_1842_);
lean_dec(v_pos_1841_);
lean_del_object(v___x_1836_);
lean_dec_ref(v_after_1833_);
v___x_2014_ = lean_box(0);
return v___x_2014_;
}
else
{
uint8_t v___x_2015_; 
v___x_2015_ = lean_nat_dec_lt(v_pos_1841_, v_stop_1842_);
if (v___x_2015_ == 0)
{
lean_inc(v_stop_1842_);
v___y_1975_ = v_after_1833_;
v_pos_1976_ = v_pos_1841_;
v_stop_1977_ = v_stop_1842_;
goto v___jp_1974_;
}
else
{
lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2030_; 
lean_inc(v_col_1843_);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_after_1833_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; lean_object* v_unused_2032_; lean_object* v_unused_2033_; 
v_unused_2031_ = lean_ctor_get(v_after_1833_, 2);
lean_dec(v_unused_2031_);
v_unused_2032_ = lean_ctor_get(v_after_1833_, 1);
lean_dec(v_unused_2032_);
v_unused_2033_ = lean_ctor_get(v_after_1833_, 0);
lean_dec(v_unused_2033_);
v___x_2017_ = v_after_1833_;
v_isShared_2018_ = v_isSharedCheck_2030_;
goto v_resetjp_2016_;
}
else
{
lean_dec(v_after_1833_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2030_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v_str_2019_; lean_object* v_startInclusive_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; lean_object* v___x_2028_; 
v_str_2019_ = lean_ctor_get(v_s_1817_, 0);
v_startInclusive_2020_ = lean_ctor_get(v_s_1817_, 1);
v___x_2021_ = lean_nat_add(v_startInclusive_2020_, v_pos_1841_);
lean_dec(v_pos_1841_);
v___x_2022_ = lean_string_utf8_next_fast(v_str_2019_, v___x_2021_);
lean_dec(v___x_2021_);
v___x_2023_ = lean_nat_sub(v___x_2022_, v_startInclusive_2020_);
v___x_2024_ = lean_unsigned_to_nat(1u);
v___x_2025_ = lean_nat_add(v_col_1843_, v___x_2024_);
lean_dec(v_col_1843_);
v___x_2026_ = 0;
lean_inc(v_stop_1842_);
lean_inc(v___x_2023_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 2, v___x_2025_);
lean_ctor_set(v___x_2017_, 0, v___x_2023_);
v___x_2028_ = v___x_2017_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_stop_1842_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v___x_2025_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
lean_ctor_set_uint8(v___x_2028_, sizeof(void*)*3, v___x_2026_);
lean_inc(v_stop_1842_);
v___y_1975_ = v___x_2028_;
v_pos_1976_ = v___x_2023_;
v_stop_1977_ = v_stop_1842_;
goto v___jp_1974_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f___boxed(lean_object* v_s_2047_, lean_object* v_line_2048_){
_start:
{
lean_object* v_res_2049_; 
v_res_2049_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_2047_, v_line_2048_);
lean_dec_ref(v_s_2047_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0(lean_object* v_s_2050_, lean_object* v_inst_2051_, lean_object* v_a_2052_){
_start:
{
lean_object* v___x_2053_; 
v___x_2053_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___redArg(v_s_2050_, v_a_2052_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0___boxed(lean_object* v_s_2054_, lean_object* v_inst_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f_spec__0(v_s_2054_, v_inst_2055_, v_a_2056_);
lean_dec_ref(v_s_2054_);
return v_res_2057_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(lean_object* v_s_2058_, lean_object* v_after_2059_, lean_object* v_kind_2060_){
_start:
{
uint8_t v___x_2061_; 
v___x_2061_ = l_Lean_Markdown_Cursor_isBlank(v_s_2058_, v_after_2059_);
if (v___x_2061_ == 0)
{
if (lean_ptr_tag(v_kind_2060_) == 0)
{
uint8_t v___x_2062_; 
v___x_2062_ = 1;
return v___x_2062_;
}
else
{
lean_object* v_start_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v_start_2063_ = lean_ctor_get(v_kind_2060_, 0);
v___x_2064_ = lean_unsigned_to_nat(1u);
v___x_2065_ = lean_nat_dec_eq(v_start_2063_, v___x_2064_);
return v___x_2065_;
}
}
else
{
uint8_t v___x_2066_; 
v___x_2066_ = 0;
return v___x_2066_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph___boxed(lean_object* v_s_2067_, lean_object* v_after_2068_, lean_object* v_kind_2069_){
_start:
{
uint8_t v_res_2070_; lean_object* v_r_2071_; 
v_res_2070_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(v_s_2067_, v_after_2068_, v_kind_2069_);
lean_dec_ref(v_kind_2069_);
lean_dec_ref(v_s_2067_);
v_r_2071_ = lean_box(v_res_2070_);
return v_r_2071_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(lean_object* v_s_2072_, lean_object* v_line_2073_){
_start:
{
lean_object* v_after_2074_; lean_object* v_pos_2075_; lean_object* v_stop_2076_; uint8_t v___x_2077_; 
v_after_2074_ = lean_ctor_get(v_line_2073_, 0);
v_pos_2075_ = lean_ctor_get(v_after_2074_, 0);
v_stop_2076_ = lean_ctor_get(v_after_2074_, 1);
v___x_2077_ = lean_nat_dec_le(v_stop_2076_, v_pos_2075_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
lean_inc_ref(v_line_2073_);
v___x_2078_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2072_, v_line_2073_);
if (!lean_is_scalar(v___x_2078_))
{
uint8_t v___x_2091_; 
lean_dec_ref_known(v___x_2078_, 1);
lean_dec_ref(v_line_2073_);
v___x_2091_ = 1;
return v___x_2091_;
}
else
{
lean_object* v___x_2079_; 
lean_inc_ref(v_line_2073_);
v___x_2079_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_2072_, v_line_2073_);
if (!lean_is_scalar(v___x_2079_))
{
uint8_t v___x_2090_; 
lean_dec_ref_known(v___x_2079_, 1);
lean_dec_ref(v_line_2073_);
v___x_2090_ = 1;
return v___x_2090_;
}
else
{
lean_object* v___x_2080_; 
lean_inc_ref(v_line_2073_);
v___x_2080_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_2072_, v_line_2073_);
if (!lean_is_scalar(v___x_2080_))
{
uint8_t v___x_2089_; 
lean_dec_ref_known(v___x_2080_, 1);
lean_dec_ref(v_line_2073_);
v___x_2089_ = 1;
return v___x_2089_;
}
else
{
lean_object* v___x_2081_; 
lean_inc_ref(v_line_2073_);
v___x_2081_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_2072_, v_line_2073_);
if (!lean_is_scalar(v___x_2081_))
{
uint8_t v___x_2088_; 
lean_dec_ref_known(v___x_2081_, 1);
lean_dec_ref(v_line_2073_);
v___x_2088_ = 1;
return v___x_2088_;
}
else
{
lean_object* v___x_2082_; 
lean_inc_ref(v_line_2073_);
v___x_2082_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_2072_, v_line_2073_);
if (!lean_is_scalar(v___x_2082_))
{
lean_object* v_val_2084_; uint8_t v___x_2085_; uint8_t v___x_2086_; 
v_val_2084_ = lean_ctor_get(v___x_2082_, 0);
lean_inc(v_val_2084_);
lean_dec_ref_known(v___x_2082_, 1);
v___x_2085_ = lean_unbox(v_val_2084_);
lean_dec(v_val_2084_);
v___x_2086_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_2085_);
if (v___x_2086_ == 0)
{
uint8_t v___x_2087_; 
v___x_2087_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_2072_, v_line_2073_);
return v___x_2087_;
}
else
{
lean_dec_ref(v_line_2073_);
return v___x_2086_;
}
}
else
{
uint8_t v___x_2083_; 
v___x_2083_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_2072_, v_line_2073_);
return v___x_2083_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_line_2073_);
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt___boxed(lean_object* v_s_2092_, lean_object* v_line_2093_){
_start:
{
uint8_t v_res_2094_; lean_object* v_r_2095_; 
v_res_2094_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_2092_, v_line_2093_);
lean_dec_ref(v_s_2092_);
v_r_2095_ = lean_box(v_res_2094_);
return v_r_2095_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0(void){
_start:
{
lean_object* v___x_2096_; 
v___x_2096_ = l_Lean_Markdown_BlockZipper_empty___redArg();
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg(lean_object* v_a_2097_){
_start:
{
lean_object* v_cursor_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
v_cursor_2098_ = lean_ctor_get(v_a_2097_, 1);
v___x_2099_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2098_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2099_);
lean_ctor_set(v___x_2100_, 1, v_cursor_2098_);
v___x_2101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2101_, 0, v_a_2097_);
lean_ctor_set(v___x_2101_, 1, v___x_2100_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState(lean_object* v_s_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v_cursor_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; 
v_cursor_2104_ = lean_ctor_get(v_a_2103_, 1);
v___x_2105_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2104_);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v_cursor_2104_);
v___x_2107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2107_, 0, v_a_2103_);
lean_ctor_set(v___x_2107_, 1, v___x_2106_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___boxed(lean_object* v_s_2108_, lean_object* v_a_2109_){
_start:
{
lean_object* v_res_2110_; 
v_res_2110_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState(v_s_2108_, v_a_2109_);
lean_dec_ref(v_s_2108_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___redArg(lean_object* v_a_2111_){
_start:
{
lean_object* v_toLineState_2112_; lean_object* v_cursor_2113_; lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2124_; 
v_toLineState_2112_ = lean_ctor_get(v_a_2111_, 0);
lean_inc_ref(v_toLineState_2112_);
v_cursor_2113_ = lean_ctor_get(v_toLineState_2112_, 1);
v_isSharedCheck_2124_ = !lean_is_exclusive(v_toLineState_2112_);
if (v_isSharedCheck_2124_ == 0)
{
lean_object* v_unused_2125_; 
v_unused_2125_ = lean_ctor_get(v_toLineState_2112_, 0);
lean_dec(v_unused_2125_);
v___x_2115_ = v_toLineState_2112_;
v_isShared_2116_ = v_isSharedCheck_2124_;
goto v_resetjp_2114_;
}
else
{
lean_inc(v_cursor_2113_);
lean_dec(v_toLineState_2112_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2124_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2117_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 0, v___x_2117_);
v___x_2119_ = v___x_2115_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2117_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_cursor_2113_);
v___x_2119_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2120_ = lean_unsigned_to_nat(0u);
v___x_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2119_);
lean_ctor_set(v___x_2121_, 1, v___x_2120_);
v___x_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2122_, 0, v_a_2111_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
return v___x_2122_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState(lean_object* v_s_2126_, lean_object* v_a_2127_){
_start:
{
lean_object* v_toLineState_2128_; lean_object* v_cursor_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2140_; 
v_toLineState_2128_ = lean_ctor_get(v_a_2127_, 0);
lean_inc_ref(v_toLineState_2128_);
v_cursor_2129_ = lean_ctor_get(v_toLineState_2128_, 1);
v_isSharedCheck_2140_ = !lean_is_exclusive(v_toLineState_2128_);
if (v_isSharedCheck_2140_ == 0)
{
lean_object* v_unused_2141_; 
v_unused_2141_ = lean_ctor_get(v_toLineState_2128_, 0);
lean_dec(v_unused_2141_);
v___x_2131_ = v_toLineState_2128_;
v_isShared_2132_ = v_isSharedCheck_2140_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_cursor_2129_);
lean_dec(v_toLineState_2128_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2140_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2133_; lean_object* v___x_2135_; 
v___x_2133_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v___x_2133_);
v___x_2135_ = v___x_2131_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v___x_2133_);
lean_ctor_set(v_reuseFailAlloc_2139_, 1, v_cursor_2129_);
v___x_2135_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2136_ = lean_unsigned_to_nat(0u);
v___x_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2135_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v_a_2127_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
return v___x_2138_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState___boxed(lean_object* v_s_2142_, lean_object* v_a_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_takeState(v_s_2142_, v_a_2143_);
lean_dec_ref(v_s_2142_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___redArg(lean_object* v_inst_2145_, lean_object* v_z_2146_){
_start:
{
lean_object* v_throw_2147_; lean_object* v___x_2148_; 
v_throw_2147_ = lean_ctor_get(v_inst_2145_, 0);
lean_inc(v_throw_2147_);
lean_dec_ref(v_inst_2145_);
v___x_2148_ = lean_apply_2(v_throw_2147_, lean_box(0), v_z_2146_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine(lean_object* v_s_2149_, lean_object* v_m_2150_, lean_object* v_00_u03b1_2151_, lean_object* v_inst_2152_, lean_object* v_z_2153_){
_start:
{
lean_object* v_throw_2154_; lean_object* v___x_2155_; 
v_throw_2154_ = lean_ctor_get(v_inst_2152_, 0);
lean_inc(v_throw_2154_);
lean_dec_ref(v_inst_2152_);
v___x_2155_ = lean_apply_2(v_throw_2154_, lean_box(0), v_z_2153_);
return v___x_2155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine___boxed(lean_object* v_s_2156_, lean_object* v_m_2157_, lean_object* v_00_u03b1_2158_, lean_object* v_inst_2159_, lean_object* v_z_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLine(v_s_2156_, v_m_2157_, v_00_u03b1_2158_, v_inst_2159_, v_z_2160_);
lean_dec_ref(v_s_2156_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___redArg(lean_object* v_f_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v_zipper_2164_; lean_object* v_cursor_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2175_; 
v_zipper_2164_ = lean_ctor_get(v_a_2163_, 0);
v_cursor_2165_ = lean_ctor_get(v_a_2163_, 1);
v_isSharedCheck_2175_ = !lean_is_exclusive(v_a_2163_);
if (v_isSharedCheck_2175_ == 0)
{
v___x_2167_ = v_a_2163_;
v_isShared_2168_ = v_isSharedCheck_2175_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_cursor_2165_);
lean_inc(v_zipper_2164_);
lean_dec(v_a_2163_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2175_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2169_; lean_object* v___x_2171_; 
v___x_2169_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 0, v___x_2169_);
v___x_2171_ = v___x_2167_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2174_, 1, v_cursor_2165_);
v___x_2171_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = lean_apply_1(v_f_2162_, v_zipper_2164_);
v___x_2173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2172_);
lean_ctor_set(v___x_2173_, 1, v___x_2171_);
return v___x_2173_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith(lean_object* v_s_2176_, lean_object* v_f_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_zipper_2179_; lean_object* v_cursor_2180_; lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2190_; 
v_zipper_2179_ = lean_ctor_get(v_a_2178_, 0);
v_cursor_2180_ = lean_ctor_get(v_a_2178_, 1);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_a_2178_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2182_ = v_a_2178_;
v_isShared_2183_ = v_isSharedCheck_2190_;
goto v_resetjp_2181_;
}
else
{
lean_inc(v_cursor_2180_);
lean_inc(v_zipper_2179_);
lean_dec(v_a_2178_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2190_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2184_; lean_object* v___x_2186_; 
v___x_2184_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 0, v___x_2184_);
v___x_2186_ = v___x_2182_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v___x_2184_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_cursor_2180_);
v___x_2186_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2187_ = lean_apply_1(v_f_2177_, v_zipper_2179_);
v___x_2188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
lean_ctor_set(v___x_2188_, 1, v___x_2186_);
return v___x_2188_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith___boxed(lean_object* v_s_2191_, lean_object* v_f_2192_, lean_object* v_a_2193_){
_start:
{
lean_object* v_res_2194_; 
v_res_2194_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishLineWith(v_s_2191_, v_f_2192_, v_a_2193_);
lean_dec_ref(v_s_2191_);
return v_res_2194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___redArg(lean_object* v_f_2195_, lean_object* v_a_2196_){
_start:
{
lean_object* v_toLineState_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2217_; 
v_toLineState_2197_ = lean_ctor_get(v_a_2196_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v_a_2196_);
if (v_isSharedCheck_2217_ == 0)
{
lean_object* v_unused_2218_; 
v_unused_2218_ = lean_ctor_get(v_a_2196_, 1);
lean_dec(v_unused_2218_);
v___x_2199_ = v_a_2196_;
v_isShared_2200_ = v_isSharedCheck_2217_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_toLineState_2197_);
lean_dec(v_a_2196_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2217_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v_zipper_2201_; lean_object* v_cursor_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2216_; 
v_zipper_2201_ = lean_ctor_get(v_toLineState_2197_, 0);
v_cursor_2202_ = lean_ctor_get(v_toLineState_2197_, 1);
v_isSharedCheck_2216_ = !lean_is_exclusive(v_toLineState_2197_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2204_ = v_toLineState_2197_;
v_isShared_2205_ = v_isSharedCheck_2216_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_cursor_2202_);
lean_inc(v_zipper_2201_);
lean_dec(v_toLineState_2197_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2216_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2206_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 0, v___x_2206_);
v___x_2208_ = v___x_2204_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v_cursor_2202_);
v___x_2208_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2209_; lean_object* v___x_2211_; 
v___x_2209_ = lean_unsigned_to_nat(0u);
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 1, v___x_2209_);
lean_ctor_set(v___x_2199_, 0, v___x_2208_);
v___x_2211_ = v___x_2199_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2214_; 
v_reuseFailAlloc_2214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2214_, 0, v___x_2208_);
lean_ctor_set(v_reuseFailAlloc_2214_, 1, v___x_2209_);
v___x_2211_ = v_reuseFailAlloc_2214_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2212_ = lean_apply_1(v_f_2195_, v_zipper_2201_);
v___x_2213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v___x_2211_);
return v___x_2213_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith(lean_object* v_s_2219_, lean_object* v_f_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v_toLineState_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2242_; 
v_toLineState_2222_ = lean_ctor_get(v_a_2221_, 0);
v_isSharedCheck_2242_ = !lean_is_exclusive(v_a_2221_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; 
v_unused_2243_ = lean_ctor_get(v_a_2221_, 1);
lean_dec(v_unused_2243_);
v___x_2224_ = v_a_2221_;
v_isShared_2225_ = v_isSharedCheck_2242_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_toLineState_2222_);
lean_dec(v_a_2221_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2242_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v_zipper_2226_; lean_object* v_cursor_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2241_; 
v_zipper_2226_ = lean_ctor_get(v_toLineState_2222_, 0);
v_cursor_2227_ = lean_ctor_get(v_toLineState_2222_, 1);
v_isSharedCheck_2241_ = !lean_is_exclusive(v_toLineState_2222_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2229_ = v_toLineState_2222_;
v_isShared_2230_ = v_isSharedCheck_2241_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_cursor_2227_);
lean_inc(v_zipper_2226_);
lean_dec(v_toLineState_2222_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2241_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v___x_2231_; lean_object* v___x_2233_; 
v___x_2231_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 0, v___x_2231_);
v___x_2233_ = v___x_2229_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2231_);
lean_ctor_set(v_reuseFailAlloc_2240_, 1, v_cursor_2227_);
v___x_2233_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2234_ = lean_unsigned_to_nat(0u);
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 1, v___x_2234_);
lean_ctor_set(v___x_2224_, 0, v___x_2233_);
v___x_2236_ = v___x_2224_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2239_; 
v_reuseFailAlloc_2239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2239_, 0, v___x_2233_);
lean_ctor_set(v_reuseFailAlloc_2239_, 1, v___x_2234_);
v___x_2236_ = v_reuseFailAlloc_2239_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = lean_apply_1(v_f_2220_, v_zipper_2226_);
v___x_2238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2237_);
lean_ctor_set(v___x_2238_, 1, v___x_2236_);
return v___x_2238_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith___boxed(lean_object* v_s_2244_, lean_object* v_f_2245_, lean_object* v_a_2246_){
_start:
{
lean_object* v_res_2247_; 
v_res_2247_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_ContainerM_finishLineWith(v_s_2244_, v_f_2245_, v_a_2246_);
lean_dec_ref(v_s_2244_);
return v_res_2247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___redArg(lean_object* v_act_2248_, lean_object* v_a_2249_){
_start:
{
lean_object* v_cursor_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; 
v_cursor_2250_ = lean_ctor_get(v_a_2249_, 1);
lean_inc_ref(v_cursor_2250_);
v___x_2251_ = lean_unsigned_to_nat(0u);
v___x_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2252_, 0, v_a_2249_);
lean_ctor_set(v___x_2252_, 1, v___x_2251_);
v___x_2253_ = lean_apply_1(v_act_2248_, v___x_2252_);
if (lean_ptr_tag(v___x_2253_) == 0)
{
lean_object* v_a_2254_; lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2263_; 
lean_dec_ref(v_cursor_2250_);
v_a_2254_ = lean_ctor_get(v___x_2253_, 1);
v_isSharedCheck_2263_ = !lean_is_exclusive(v___x_2253_);
if (v_isSharedCheck_2263_ == 0)
{
lean_object* v_unused_2264_; 
v_unused_2264_ = lean_ctor_get(v___x_2253_, 0);
lean_dec(v_unused_2264_);
v___x_2256_ = v___x_2253_;
v_isShared_2257_ = v_isSharedCheck_2263_;
goto v_resetjp_2255_;
}
else
{
lean_inc(v_a_2254_);
lean_dec(v___x_2253_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2263_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
lean_object* v_toLineState_2258_; lean_object* v_matched_2259_; lean_object* v___x_2261_; 
v_toLineState_2258_ = lean_ctor_get(v_a_2254_, 0);
lean_inc_ref(v_toLineState_2258_);
v_matched_2259_ = lean_ctor_get(v_a_2254_, 1);
lean_inc(v_matched_2259_);
lean_dec(v_a_2254_);
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 1, v_toLineState_2258_);
lean_ctor_set(v___x_2256_, 0, v_matched_2259_);
v___x_2261_ = v___x_2256_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2262_, 0, v_matched_2259_);
lean_ctor_set(v_reuseFailAlloc_2262_, 1, v_toLineState_2258_);
v___x_2261_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
return v___x_2261_;
}
}
}
else
{
lean_object* v_a_2265_; lean_object* v___x_2267_; uint8_t v_isShared_2268_; uint8_t v_isSharedCheck_2274_; 
v_a_2265_ = lean_ctor_get(v___x_2253_, 0);
v_isSharedCheck_2274_ = !lean_is_exclusive(v___x_2253_);
if (v_isSharedCheck_2274_ == 0)
{
lean_object* v_unused_2275_; 
v_unused_2275_ = lean_ctor_get(v___x_2253_, 1);
lean_dec(v_unused_2275_);
v___x_2267_ = v___x_2253_;
v_isShared_2268_ = v_isSharedCheck_2274_;
goto v_resetjp_2266_;
}
else
{
lean_inc(v_a_2265_);
lean_dec(v___x_2253_);
v___x_2267_ = lean_box(0);
v_isShared_2268_ = v_isSharedCheck_2274_;
goto v_resetjp_2266_;
}
v_resetjp_2266_:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2272_; 
v___x_2269_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_2270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2269_);
lean_ctor_set(v___x_2270_, 1, v_cursor_2250_);
if (v_isShared_2268_ == 0)
{
lean_ctor_set(v___x_2267_, 1, v___x_2270_);
v___x_2272_ = v___x_2267_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v_a_2265_);
lean_ctor_set(v_reuseFailAlloc_2273_, 1, v___x_2270_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM(lean_object* v_s_2276_, lean_object* v_act_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v_cursor_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_cursor_2279_ = lean_ctor_get(v_a_2278_, 1);
lean_inc_ref(v_cursor_2279_);
v___x_2280_ = lean_unsigned_to_nat(0u);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v_a_2278_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v___x_2282_ = lean_apply_1(v_act_2277_, v___x_2281_);
if (lean_ptr_tag(v___x_2282_) == 0)
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2292_; 
lean_dec_ref(v_cursor_2279_);
v_a_2283_ = lean_ctor_get(v___x_2282_, 1);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; 
v_unused_2293_ = lean_ctor_get(v___x_2282_, 0);
lean_dec(v_unused_2293_);
v___x_2285_ = v___x_2282_;
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2282_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v_toLineState_2287_; lean_object* v_matched_2288_; lean_object* v___x_2290_; 
v_toLineState_2287_ = lean_ctor_get(v_a_2283_, 0);
lean_inc_ref(v_toLineState_2287_);
v_matched_2288_ = lean_ctor_get(v_a_2283_, 1);
lean_inc(v_matched_2288_);
lean_dec(v_a_2283_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 1, v_toLineState_2287_);
lean_ctor_set(v___x_2285_, 0, v_matched_2288_);
v___x_2290_ = v___x_2285_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_matched_2288_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_toLineState_2287_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
else
{
lean_object* v_a_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2303_; 
v_a_2294_ = lean_ctor_get(v___x_2282_, 0);
v_isSharedCheck_2303_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2303_ == 0)
{
lean_object* v_unused_2304_; 
v_unused_2304_ = lean_ctor_get(v___x_2282_, 1);
lean_dec(v_unused_2304_);
v___x_2296_ = v___x_2282_;
v_isShared_2297_ = v_isSharedCheck_2303_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_a_2294_);
lean_dec(v___x_2282_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2303_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2301_; 
v___x_2298_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2298_);
lean_ctor_set(v___x_2299_, 1, v_cursor_2279_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 1, v___x_2299_);
v___x_2301_ = v___x_2296_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v_a_2294_);
lean_ctor_set(v_reuseFailAlloc_2302_, 1, v___x_2299_);
v___x_2301_ = v_reuseFailAlloc_2302_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
return v___x_2301_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM___boxed(lean_object* v_s_2305_, lean_object* v_act_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_runContainerM(v_s_2305_, v_act_2306_, v_a_2307_);
lean_dec_ref(v_s_2305_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(lean_object* v_s_2309_, lean_object* v_a_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v_toLineState_2312_; lean_object* v_zipper_2313_; lean_object* v_matched_2314_; lean_object* v_cursor_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2399_; 
v_toLineState_2312_ = lean_ctor_get(v_a_2310_, 0);
lean_inc_ref(v_toLineState_2312_);
v_zipper_2313_ = lean_ctor_get(v_toLineState_2312_, 0);
lean_inc_ref(v_zipper_2313_);
v_matched_2314_ = lean_ctor_get(v_a_2310_, 1);
v_cursor_2315_ = lean_ctor_get(v_toLineState_2312_, 1);
v_isSharedCheck_2399_ = !lean_is_exclusive(v_toLineState_2312_);
if (v_isSharedCheck_2399_ == 0)
{
lean_object* v_unused_2400_; 
v_unused_2400_ = lean_ctor_get(v_toLineState_2312_, 0);
lean_dec(v_unused_2400_);
v___x_2317_ = v_toLineState_2312_;
v_isShared_2318_ = v_isSharedCheck_2399_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_cursor_2315_);
lean_dec(v_toLineState_2312_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2399_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v_spine_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v_spine_2319_ = lean_ctor_get(v_zipper_2313_, 1);
v___x_2320_ = lean_array_get_size(v_spine_2319_);
v___x_2321_ = lean_nat_dec_lt(v_matched_2314_, v___x_2320_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2322_; 
lean_del_object(v___x_2317_);
lean_dec_ref(v_cursor_2315_);
lean_dec_ref(v_zipper_2313_);
v___x_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2322_, 0, v_a_2310_);
lean_ctor_set(v___x_2322_, 1, v___y_2311_);
return v___x_2322_;
}
else
{
lean_object* v___x_2323_; lean_object* v_container_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2397_; 
v___x_2323_ = lean_array_fget(v_spine_2319_, v_matched_2314_);
v_container_2324_ = lean_ctor_get(v___x_2323_, 0);
v_isSharedCheck_2397_ = !lean_is_exclusive(v___x_2323_);
if (v_isSharedCheck_2397_ == 0)
{
lean_object* v_unused_2398_; 
v_unused_2398_ = lean_ctor_get(v___x_2323_, 1);
lean_dec(v_unused_2398_);
v___x_2326_ = v___x_2323_;
v_isShared_2327_ = v_isSharedCheck_2397_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_container_2324_);
lean_dec(v___x_2323_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2397_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
if (lean_ptr_tag(v_container_2324_) == 0)
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_dec_ref_known(v_container_2324_, 1);
v___x_2328_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2309_, v_cursor_2315_);
v___x_2329_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2309_, v___x_2328_);
if (lean_obj_tag(v___x_2329_) == 1)
{
lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2346_; 
lean_inc(v_matched_2314_);
lean_del_object(v___x_2326_);
v_isSharedCheck_2346_ = !lean_is_exclusive(v_a_2310_);
if (v_isSharedCheck_2346_ == 0)
{
lean_object* v_unused_2347_; lean_object* v_unused_2348_; 
v_unused_2347_ = lean_ctor_get(v_a_2310_, 1);
lean_dec(v_unused_2347_);
v_unused_2348_ = lean_ctor_get(v_a_2310_, 0);
lean_dec(v_unused_2348_);
v___x_2331_ = v_a_2310_;
v_isShared_2332_ = v_isSharedCheck_2346_;
goto v_resetjp_2330_;
}
else
{
lean_dec(v_a_2310_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2346_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v_val_2333_; lean_object* v_fst_2334_; lean_object* v_snd_2335_; lean_object* v___x_2336_; lean_object* v___x_2338_; 
v_val_2333_ = lean_ctor_get(v___x_2329_, 0);
lean_inc(v_val_2333_);
lean_dec_ref_known(v___x_2329_, 1);
v_fst_2334_ = lean_ctor_get(v_val_2333_, 0);
lean_inc(v_fst_2334_);
v_snd_2335_ = lean_ctor_get(v_val_2333_, 1);
lean_inc(v_snd_2335_);
lean_dec(v_val_2333_);
v___x_2336_ = l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(v_zipper_2313_, v_matched_2314_, v_fst_2334_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 1, v_snd_2335_);
lean_ctor_set(v___x_2317_, 0, v___x_2336_);
v___x_2338_ = v___x_2317_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v_snd_2335_);
v___x_2338_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2342_; 
v___x_2339_ = lean_unsigned_to_nat(1u);
v___x_2340_ = lean_nat_add(v_matched_2314_, v___x_2339_);
lean_dec(v_matched_2314_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 1, v___x_2340_);
lean_ctor_set(v___x_2331_, 0, v___x_2338_);
v___x_2342_ = v___x_2331_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v___x_2340_);
v___x_2342_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
v_a_2310_ = v___x_2342_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2350_; 
lean_dec(v___x_2329_);
lean_del_object(v___x_2317_);
lean_dec_ref(v_zipper_2313_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v___y_2311_);
lean_ctor_set(v___x_2326_, 0, v_a_2310_);
v___x_2350_ = v___x_2326_;
goto v_reusejp_2349_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v_a_2310_);
lean_ctor_set(v_reuseFailAlloc_2351_, 1, v___y_2311_);
v___x_2350_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2349_;
}
v_reusejp_2349_:
{
return v___x_2350_;
}
}
}
else
{
lean_object* v_contentColumn_2352_; lean_object* v___x_2353_; lean_object* v_fst_2354_; lean_object* v_snd_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2396_; 
lean_del_object(v___x_2326_);
v_contentColumn_2352_ = lean_ctor_get(v_container_2324_, 2);
lean_inc_n(v_contentColumn_2352_, 2);
lean_dec_ref_known(v_container_2324_, 3);
lean_inc_ref(v_cursor_2315_);
v___x_2353_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_2309_, v_cursor_2315_, v_contentColumn_2352_);
v_fst_2354_ = lean_ctor_get(v___x_2353_, 0);
v_snd_2355_ = lean_ctor_get(v___x_2353_, 1);
v_isSharedCheck_2396_ = !lean_is_exclusive(v___x_2353_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2357_ = v___x_2353_;
v_isShared_2358_ = v_isSharedCheck_2396_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_snd_2355_);
lean_inc(v_fst_2354_);
lean_dec(v___x_2353_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2396_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
uint8_t v___x_2359_; 
v___x_2359_ = lean_nat_dec_le(v_contentColumn_2352_, v_snd_2355_);
lean_dec(v_snd_2355_);
lean_dec(v_contentColumn_2352_);
if (v___x_2359_ == 0)
{
uint8_t v___x_2360_; 
lean_dec(v_fst_2354_);
lean_inc_ref(v_cursor_2315_);
v___x_2360_ = l_Lean_Markdown_Cursor_isBlank(v_s_2309_, v_cursor_2315_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2362_; 
lean_del_object(v___x_2317_);
lean_dec_ref(v_cursor_2315_);
lean_dec_ref(v_zipper_2313_);
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 1, v___y_2311_);
lean_ctor_set(v___x_2357_, 0, v_a_2310_);
v___x_2362_ = v___x_2357_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_a_2310_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v___y_2311_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
return v___x_2362_;
}
}
else
{
lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2378_; 
lean_inc(v_matched_2314_);
lean_del_object(v___x_2357_);
v_isSharedCheck_2378_ = !lean_is_exclusive(v_a_2310_);
if (v_isSharedCheck_2378_ == 0)
{
lean_object* v_unused_2379_; lean_object* v_unused_2380_; 
v_unused_2379_ = lean_ctor_get(v_a_2310_, 1);
lean_dec(v_unused_2379_);
v_unused_2380_ = lean_ctor_get(v_a_2310_, 0);
lean_dec(v_unused_2380_);
v___x_2365_ = v_a_2310_;
v_isShared_2366_ = v_isSharedCheck_2378_;
goto v_resetjp_2364_;
}
else
{
lean_dec(v_a_2310_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2378_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2367_; lean_object* v_fst_2368_; lean_object* v___x_2370_; 
v___x_2367_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_countIndentCols(v_s_2309_, v_cursor_2315_);
v_fst_2368_ = lean_ctor_get(v___x_2367_, 0);
lean_inc(v_fst_2368_);
lean_dec_ref(v___x_2367_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 1, v_fst_2368_);
v___x_2370_ = v___x_2317_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v_zipper_2313_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v_fst_2368_);
v___x_2370_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2374_; 
v___x_2371_ = lean_unsigned_to_nat(1u);
v___x_2372_ = lean_nat_add(v_matched_2314_, v___x_2371_);
lean_dec(v_matched_2314_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 1, v___x_2372_);
lean_ctor_set(v___x_2365_, 0, v___x_2370_);
v___x_2374_ = v___x_2365_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v___x_2370_);
lean_ctor_set(v_reuseFailAlloc_2376_, 1, v___x_2372_);
v___x_2374_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
v_a_2310_ = v___x_2374_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2393_; 
lean_inc(v_matched_2314_);
lean_del_object(v___x_2357_);
lean_dec_ref(v_cursor_2315_);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_a_2310_);
if (v_isSharedCheck_2393_ == 0)
{
lean_object* v_unused_2394_; lean_object* v_unused_2395_; 
v_unused_2394_ = lean_ctor_get(v_a_2310_, 1);
lean_dec(v_unused_2394_);
v_unused_2395_ = lean_ctor_get(v_a_2310_, 0);
lean_dec(v_unused_2395_);
v___x_2382_ = v_a_2310_;
v_isShared_2383_ = v_isSharedCheck_2393_;
goto v_resetjp_2381_;
}
else
{
lean_dec(v_a_2310_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2393_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2385_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 1, v_fst_2354_);
v___x_2385_ = v___x_2317_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_zipper_2313_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_fst_2354_);
v___x_2385_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2389_; 
v___x_2386_ = lean_unsigned_to_nat(1u);
v___x_2387_ = lean_nat_add(v_matched_2314_, v___x_2386_);
lean_dec(v_matched_2314_);
if (v_isShared_2383_ == 0)
{
lean_ctor_set(v___x_2382_, 1, v___x_2387_);
lean_ctor_set(v___x_2382_, 0, v___x_2385_);
v___x_2389_ = v___x_2382_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2385_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
v_a_2310_ = v___x_2389_;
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg___boxed(lean_object* v_s_2401_, lean_object* v_a_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2401_, v_a_2402_, v___y_2403_);
lean_dec_ref(v_s_2401_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(lean_object* v_s_2405_, lean_object* v_a_2406_){
_start:
{
lean_object* v_toLineState_2407_; lean_object* v_cursor_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2438_; 
v_toLineState_2407_ = lean_ctor_get(v_a_2406_, 0);
lean_inc_ref(v_toLineState_2407_);
v_cursor_2408_ = lean_ctor_get(v_toLineState_2407_, 1);
v_isSharedCheck_2438_ = !lean_is_exclusive(v_toLineState_2407_);
if (v_isSharedCheck_2438_ == 0)
{
lean_object* v_unused_2439_; 
v_unused_2439_ = lean_ctor_get(v_toLineState_2407_, 0);
lean_dec(v_unused_2439_);
v___x_2410_ = v_toLineState_2407_;
v_isShared_2411_ = v_isSharedCheck_2438_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_cursor_2408_);
lean_dec(v_toLineState_2407_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2438_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v___x_2412_; lean_object* v___x_2414_; 
v___x_2412_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2411_ == 0)
{
lean_ctor_set(v___x_2410_, 0, v___x_2412_);
v___x_2414_ = v___x_2410_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v___x_2412_);
lean_ctor_set(v_reuseFailAlloc_2437_, 1, v_cursor_2408_);
v___x_2414_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2415_ = lean_unsigned_to_nat(0u);
v___x_2416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2416_, 0, v___x_2414_);
lean_ctor_set(v___x_2416_, 1, v___x_2415_);
v___x_2417_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2405_, v_a_2406_, v___x_2416_);
if (lean_ptr_tag(v___x_2417_) == 0)
{
lean_object* v_a_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2426_; 
v_a_2418_ = lean_ctor_get(v___x_2417_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2417_);
if (v_isSharedCheck_2426_ == 0)
{
lean_object* v_unused_2427_; 
v_unused_2427_ = lean_ctor_get(v___x_2417_, 1);
lean_dec(v_unused_2427_);
v___x_2420_ = v___x_2417_;
v_isShared_2421_ = v_isSharedCheck_2426_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_a_2418_);
lean_dec(v___x_2417_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2426_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v___x_2422_; lean_object* v___x_2424_; 
v___x_2422_ = lean_box(0);
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 1, v_a_2418_);
lean_ctor_set(v___x_2420_, 0, v___x_2422_);
v___x_2424_ = v___x_2420_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_a_2418_);
v___x_2424_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
return v___x_2424_;
}
}
}
else
{
lean_object* v_a_2428_; lean_object* v_a_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2436_; 
v_a_2428_ = lean_ctor_get(v___x_2417_, 0);
v_a_2429_ = lean_ctor_get(v___x_2417_, 1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v___x_2417_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2431_ = v___x_2417_;
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_a_2429_);
lean_inc(v_a_2428_);
lean_dec(v___x_2417_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2434_; 
if (v_isShared_2432_ == 0)
{
v___x_2434_ = v___x_2431_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v_a_2428_);
lean_ctor_set(v_reuseFailAlloc_2435_, 1, v_a_2429_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers___boxed(lean_object* v_s_2440_, lean_object* v_a_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(v_s_2440_, v_a_2441_);
lean_dec_ref(v_s_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0(lean_object* v_s_2443_, lean_object* v_inst_2444_, lean_object* v_a_2445_, lean_object* v___y_2446_){
_start:
{
lean_object* v___x_2447_; 
v___x_2447_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___redArg(v_s_2443_, v_a_2445_, v___y_2446_);
return v___x_2447_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0___boxed(lean_object* v_s_2448_, lean_object* v_inst_2449_, lean_object* v_a_2450_, lean_object* v___y_2451_){
_start:
{
lean_object* v_res_2452_; 
v_res_2452_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers_spec__0(v_s_2448_, v_inst_2449_, v_a_2450_, v___y_2451_);
lean_dec_ref(v_s_2448_);
return v_res_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0(lean_object* v_s_2453_, lean_object* v_x1_2454_, lean_object* v_x2_2455_){
_start:
{
lean_object* v___x_2456_; 
v___x_2456_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_2453_, v_x1_2454_, v_x2_2455_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0___boxed(lean_object* v_s_2457_, lean_object* v_x1_2458_, lean_object* v_x2_2459_){
_start:
{
lean_object* v_res_2460_; 
v_res_2460_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0(v_s_2457_, v_x1_2458_, v_x2_2459_);
lean_dec_ref(v_s_2457_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading(lean_object* v_s_2480_, lean_object* v_a_2481_){
_start:
{
lean_object* v___y_2483_; lean_object* v_toLineState_2486_; lean_object* v_zipper_2487_; lean_object* v_matched_2488_; lean_object* v_cursor_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2570_; 
v_toLineState_2486_ = lean_ctor_get(v_a_2481_, 0);
lean_inc_ref(v_toLineState_2486_);
v_zipper_2487_ = lean_ctor_get(v_toLineState_2486_, 0);
lean_inc_ref(v_zipper_2487_);
v_matched_2488_ = lean_ctor_get(v_a_2481_, 1);
v_cursor_2489_ = lean_ctor_get(v_toLineState_2486_, 1);
v_isSharedCheck_2570_ = !lean_is_exclusive(v_toLineState_2486_);
if (v_isSharedCheck_2570_ == 0)
{
lean_object* v_unused_2571_; 
v_unused_2571_ = lean_ctor_get(v_toLineState_2486_, 0);
lean_dec(v_unused_2571_);
v___x_2491_ = v_toLineState_2486_;
v_isShared_2492_ = v_isSharedCheck_2570_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_cursor_2489_);
lean_dec(v_toLineState_2486_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2570_;
goto v_resetjp_2490_;
}
v___jp_2482_:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = lean_box(0);
v___x_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
lean_ctor_set(v___x_2485_, 1, v___y_2483_);
return v___x_2485_;
}
v_resetjp_2490_:
{
lean_object* v_document_2493_; lean_object* v_spine_2494_; lean_object* v_openLeaf_x3f_2495_; lean_object* v_blankLineFloor_x3f_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2569_; 
v_document_2493_ = lean_ctor_get(v_zipper_2487_, 0);
v_spine_2494_ = lean_ctor_get(v_zipper_2487_, 1);
v_openLeaf_x3f_2495_ = lean_ctor_get(v_zipper_2487_, 2);
v_blankLineFloor_x3f_2496_ = lean_ctor_get(v_zipper_2487_, 3);
v_isSharedCheck_2569_ = !lean_is_exclusive(v_zipper_2487_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2498_ = v_zipper_2487_;
v_isShared_2499_ = v_isSharedCheck_2569_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_blankLineFloor_x3f_2496_);
lean_inc(v_openLeaf_x3f_2495_);
lean_inc(v_spine_2494_);
lean_inc(v_document_2493_);
lean_dec(v_zipper_2487_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2569_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2500_; uint8_t v___x_2501_; 
v___x_2500_ = lean_array_get_size(v_spine_2494_);
v___x_2501_ = lean_nat_dec_eq(v___x_2500_, v_matched_2488_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
lean_del_object(v___x_2498_);
lean_dec(v_blankLineFloor_x3f_2496_);
lean_dec(v_openLeaf_x3f_2495_);
lean_dec_ref(v_spine_2494_);
lean_dec_ref(v_document_2493_);
lean_del_object(v___x_2491_);
lean_dec_ref(v_cursor_2489_);
lean_dec_ref(v_s_2480_);
v___x_2502_ = lean_box(0);
v___x_2503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v_a_2481_);
return v___x_2503_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_2495_) == 1)
{
lean_object* v_val_2504_; 
v_val_2504_ = lean_ctor_get(v_openLeaf_x3f_2495_, 0);
lean_inc(v_val_2504_);
lean_dec_ref_known(v_openLeaf_x3f_2495_, 1);
if (lean_obj_tag(v_val_2504_) == 0)
{
lean_object* v_lines_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2568_; 
v_lines_2505_ = lean_ctor_get(v_val_2504_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v_val_2504_);
if (v_isSharedCheck_2568_ == 0)
{
v___x_2507_ = v_val_2504_;
v_isShared_2508_ = v_isSharedCheck_2568_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_lines_2505_);
lean_dec(v_val_2504_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2568_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
lean_inc_ref(v_cursor_2489_);
v___x_2509_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2480_, v_cursor_2489_);
v___x_2510_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_2480_, v___x_2509_);
if (lean_obj_tag(v___x_2510_) == 1)
{
lean_object* v___x_2512_; uint8_t v_isShared_2513_; uint8_t v_isSharedCheck_2563_; 
v_isSharedCheck_2563_ = !lean_is_exclusive(v_a_2481_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; lean_object* v_unused_2565_; 
v_unused_2564_ = lean_ctor_get(v_a_2481_, 1);
lean_dec(v_unused_2564_);
v_unused_2565_ = lean_ctor_get(v_a_2481_, 0);
lean_dec(v_unused_2565_);
v___x_2512_ = v_a_2481_;
v_isShared_2513_ = v_isSharedCheck_2563_;
goto v_resetjp_2511_;
}
else
{
lean_dec(v_a_2481_);
v___x_2512_ = lean_box(0);
v_isShared_2513_ = v_isSharedCheck_2563_;
goto v_resetjp_2511_;
}
v_resetjp_2511_:
{
lean_object* v_val_2514_; lean_object* v_fst_2515_; lean_object* v_snd_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v_fst_2519_; lean_object* v_snd_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2562_; 
v_val_2514_ = lean_ctor_get(v___x_2510_, 0);
lean_inc(v_val_2514_);
lean_dec_ref_known(v___x_2510_, 1);
v_fst_2515_ = lean_ctor_get(v_val_2514_, 0);
lean_inc(v_fst_2515_);
v_snd_2516_ = lean_ctor_get(v_val_2514_, 1);
lean_inc(v_snd_2516_);
lean_dec(v_val_2514_);
v___x_2517_ = l_Lean_Markdown_InlineSource_ofLines(v_s_2480_, v_lines_2505_);
v___x_2518_ = l_Lean_Markdown_extractRefDefs(v_s_2480_, v___x_2517_);
v_fst_2519_ = lean_ctor_get(v___x_2518_, 0);
v_snd_2520_ = lean_ctor_get(v___x_2518_, 1);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2518_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2522_ = v___x_2518_;
v_isShared_2523_ = v_isSharedCheck_2562_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_snd_2520_);
lean_inc(v_fst_2519_);
lean_dec(v___x_2518_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2562_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v_pos_2524_; lean_object* v_stop_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2529_; 
v_pos_2524_ = lean_ctor_get(v_cursor_2489_, 0);
v_stop_2525_ = lean_ctor_get(v_cursor_2489_, 1);
lean_inc(v_stop_2525_);
lean_inc(v_pos_2524_);
v___x_2526_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_2524_, v_stop_2525_);
v___x_2527_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 0, v___x_2527_);
v___x_2529_ = v___x_2491_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v___x_2527_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v_cursor_2489_);
v___x_2529_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
lean_object* v___x_2530_; lean_object* v___x_2532_; 
v___x_2530_ = lean_unsigned_to_nat(0u);
if (v_isShared_2513_ == 0)
{
lean_ctor_set(v___x_2512_, 1, v___x_2530_);
lean_ctor_set(v___x_2512_, 0, v___x_2529_);
v___x_2532_ = v___x_2512_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v___x_2530_);
v___x_2532_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___y_2534_; lean_object* v___x_2549_; lean_object* v___x_2551_; 
v___x_2549_ = lean_box(0);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 2, v___x_2549_);
v___x_2551_ = v___x_2498_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_document_2493_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_spine_2494_);
lean_ctor_set(v_reuseFailAlloc_2559_, 2, v___x_2549_);
lean_ctor_set(v_reuseFailAlloc_2559_, 3, v_blankLineFloor_x3f_2496_);
v___x_2551_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2550_;
}
v___jp_2533_:
{
if (!lean_is_scalar(v_snd_2520_))
{
lean_object* v_val_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2547_; 
lean_dec_ref(v___x_2526_);
lean_del_object(v___x_2507_);
v_val_2543_ = lean_ctor_get(v_snd_2520_, 0);
lean_inc(v_val_2543_);
lean_dec_ref_known(v_snd_2520_, 1);
v___x_2544_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2544_, 0, v_fst_2515_);
lean_ctor_set(v___x_2544_, 1, v_val_2543_);
lean_ctor_set(v___x_2544_, 2, v_snd_2516_);
v___x_2545_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_2480_, v___y_2534_, v___x_2544_);
lean_dec_ref(v_s_2480_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set_tag(v___x_2522_, 1);
lean_ctor_set(v___x_2522_, 1, v___x_2532_);
lean_ctor_set(v___x_2522_, 0, v___x_2545_);
v___x_2547_ = v___x_2522_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v___x_2532_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
return v___x_2547_;
}
}
else
{
lean_object* v___x_2535_; lean_object* v___x_2537_; 
lean_dec(v_snd_2516_);
lean_dec(v_fst_2515_);
v___x_2535_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_2526_);
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 0, v___x_2535_);
v___x_2537_ = v___x_2507_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2535_);
v___x_2537_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
lean_object* v___x_2538_; lean_object* v___x_2540_; 
v___x_2538_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_2480_, v___y_2534_, v___x_2537_);
lean_dec_ref(v_s_2480_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set_tag(v___x_2522_, 1);
lean_ctor_set(v___x_2522_, 1, v___x_2532_);
lean_ctor_set(v___x_2522_, 0, v___x_2538_);
v___x_2540_ = v___x_2522_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v___x_2532_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
v_reusejp_2550_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; uint8_t v___x_2554_; 
v___x_2552_ = lean_array_get_size(v_fst_2519_);
v___x_2553_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___closed__9));
v___x_2554_ = lean_nat_dec_lt(v___x_2530_, v___x_2552_);
if (v___x_2554_ == 0)
{
lean_dec(v_fst_2519_);
v___y_2534_ = v___x_2551_;
goto v___jp_2533_;
}
else
{
lean_object* v___f_2555_; size_t v___x_2556_; size_t v___x_2557_; lean_object* v___x_2558_; 
lean_inc_ref(v_s_2480_);
v___f_2555_ = lean_alloc_closure((void*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trySetextHeading___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2555_, 0, v_s_2480_);
v___x_2556_ = ((size_t)0ULL);
v___x_2557_ = lean_usize_of_nat(v___x_2552_);
v___x_2558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2553_, v___f_2555_, v_fst_2519_, v___x_2556_, v___x_2557_, v___x_2551_);
v___y_2534_ = v___x_2558_;
goto v___jp_2533_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2566_; lean_object* v___x_2567_; 
lean_dec(v___x_2510_);
lean_del_object(v___x_2507_);
lean_dec_ref(v_lines_2505_);
lean_del_object(v___x_2498_);
lean_dec(v_blankLineFloor_x3f_2496_);
lean_dec_ref(v_spine_2494_);
lean_dec_ref(v_document_2493_);
lean_del_object(v___x_2491_);
lean_dec_ref(v_cursor_2489_);
lean_dec_ref(v_s_2480_);
v___x_2566_ = lean_box(0);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
lean_ctor_set(v___x_2567_, 1, v_a_2481_);
return v___x_2567_;
}
}
}
else
{
lean_dec(v_val_2504_);
lean_del_object(v___x_2498_);
lean_dec(v_blankLineFloor_x3f_2496_);
lean_dec_ref(v_spine_2494_);
lean_dec_ref(v_document_2493_);
lean_del_object(v___x_2491_);
lean_dec_ref(v_cursor_2489_);
lean_dec_ref(v_s_2480_);
v___y_2483_ = v_a_2481_;
goto v___jp_2482_;
}
}
else
{
lean_del_object(v___x_2498_);
lean_dec(v_blankLineFloor_x3f_2496_);
lean_dec(v_openLeaf_x3f_2495_);
lean_dec_ref(v_spine_2494_);
lean_dec_ref(v_document_2493_);
lean_del_object(v___x_2491_);
lean_dec_ref(v_cursor_2489_);
lean_dec_ref(v_s_2480_);
v___y_2483_ = v_a_2481_;
goto v___jp_2482_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation(lean_object* v_s_2572_, lean_object* v_a_2573_){
_start:
{
lean_object* v___y_2575_; lean_object* v_toLineState_2578_; lean_object* v_zipper_2579_; lean_object* v_matched_2580_; lean_object* v_cursor_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2615_; 
v_toLineState_2578_ = lean_ctor_get(v_a_2573_, 0);
lean_inc_ref(v_toLineState_2578_);
v_zipper_2579_ = lean_ctor_get(v_toLineState_2578_, 0);
lean_inc_ref(v_zipper_2579_);
v_matched_2580_ = lean_ctor_get(v_a_2573_, 1);
v_cursor_2581_ = lean_ctor_get(v_toLineState_2578_, 1);
v_isSharedCheck_2615_ = !lean_is_exclusive(v_toLineState_2578_);
if (v_isSharedCheck_2615_ == 0)
{
lean_object* v_unused_2616_; 
v_unused_2616_ = lean_ctor_get(v_toLineState_2578_, 0);
lean_dec(v_unused_2616_);
v___x_2583_ = v_toLineState_2578_;
v_isShared_2584_ = v_isSharedCheck_2615_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_cursor_2581_);
lean_dec(v_toLineState_2578_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2615_;
goto v_resetjp_2582_;
}
v___jp_2574_:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; 
v___x_2576_ = lean_box(0);
v___x_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2576_);
lean_ctor_set(v___x_2577_, 1, v___y_2575_);
return v___x_2577_;
}
v_resetjp_2582_:
{
lean_object* v_spine_2585_; lean_object* v_openLeaf_x3f_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v_spine_2585_ = lean_ctor_get(v_zipper_2579_, 1);
v_openLeaf_x3f_2586_ = lean_ctor_get(v_zipper_2579_, 2);
v___x_2587_ = lean_array_get_size(v_spine_2585_);
v___x_2588_ = lean_nat_dec_lt(v_matched_2580_, v___x_2587_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
lean_del_object(v___x_2583_);
lean_dec_ref(v_cursor_2581_);
lean_dec_ref(v_zipper_2579_);
v___x_2589_ = lean_box(0);
v___x_2590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2589_);
lean_ctor_set(v___x_2590_, 1, v_a_2573_);
return v___x_2590_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_2586_) == 1)
{
lean_object* v_val_2591_; 
v_val_2591_ = lean_ctor_get(v_openLeaf_x3f_2586_, 0);
if (lean_obj_tag(v_val_2591_) == 0)
{
lean_object* v___x_2592_; uint8_t v___x_2593_; 
lean_inc_ref(v_cursor_2581_);
v___x_2592_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2572_, v_cursor_2581_);
v___x_2593_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_2572_, v___x_2592_);
if (v___x_2593_ == 0)
{
lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2610_; 
v_isSharedCheck_2610_ = !lean_is_exclusive(v_a_2573_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; lean_object* v_unused_2612_; 
v_unused_2611_ = lean_ctor_get(v_a_2573_, 1);
lean_dec(v_unused_2611_);
v_unused_2612_ = lean_ctor_get(v_a_2573_, 0);
lean_dec(v_unused_2612_);
v___x_2595_ = v_a_2573_;
v_isShared_2596_ = v_isSharedCheck_2610_;
goto v_resetjp_2594_;
}
else
{
lean_dec(v_a_2573_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2610_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v_pos_2597_; lean_object* v_stop_2598_; lean_object* v___x_2599_; lean_object* v___x_2601_; 
v_pos_2597_ = lean_ctor_get(v_cursor_2581_, 0);
lean_inc(v_pos_2597_);
v_stop_2598_ = lean_ctor_get(v_cursor_2581_, 1);
lean_inc(v_stop_2598_);
v___x_2599_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 0, v___x_2599_);
v___x_2601_ = v___x_2583_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2599_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_cursor_2581_);
v___x_2601_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
lean_object* v___x_2602_; lean_object* v___x_2604_; 
v___x_2602_ = lean_unsigned_to_nat(0u);
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 1, v___x_2602_);
lean_ctor_set(v___x_2595_, 0, v___x_2601_);
v___x_2604_ = v___x_2595_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v___x_2601_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v___x_2602_);
v___x_2604_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2605_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_2597_, v_stop_2598_);
v___x_2606_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_2579_, v___x_2605_);
v___x_2607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
lean_ctor_set(v___x_2607_, 1, v___x_2604_);
return v___x_2607_;
}
}
}
}
else
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
lean_del_object(v___x_2583_);
lean_dec_ref(v_cursor_2581_);
lean_dec_ref(v_zipper_2579_);
v___x_2613_ = lean_box(0);
v___x_2614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2613_);
lean_ctor_set(v___x_2614_, 1, v_a_2573_);
return v___x_2614_;
}
}
else
{
lean_del_object(v___x_2583_);
lean_dec_ref(v_cursor_2581_);
lean_dec_ref(v_zipper_2579_);
v___y_2575_ = v_a_2573_;
goto v___jp_2574_;
}
}
else
{
lean_del_object(v___x_2583_);
lean_dec_ref(v_cursor_2581_);
lean_dec_ref(v_zipper_2579_);
v___y_2575_ = v_a_2573_;
goto v___jp_2574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation___boxed(lean_object* v_s_2617_, lean_object* v_a_2618_){
_start:
{
lean_object* v_res_2619_; 
v_res_2619_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryLazyContinuation(v_s_2617_, v_a_2618_);
lean_dec_ref(v_s_2617_);
return v_res_2619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(lean_object* v_matched_2620_, lean_object* v_s_2621_, lean_object* v_a_2622_){
_start:
{
lean_object* v_spine_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v_spine_2623_ = lean_ctor_get(v_a_2622_, 1);
v___x_2624_ = lean_array_get_size(v_spine_2623_);
v___x_2625_ = lean_nat_dec_lt(v_matched_2620_, v___x_2624_);
if (v___x_2625_ == 0)
{
return v_a_2622_;
}
else
{
lean_object* v___x_2626_; 
v___x_2626_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_2621_, v_a_2622_);
v_a_2622_ = v___x_2626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg___boxed(lean_object* v_matched_2628_, lean_object* v_s_2629_, lean_object* v_a_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2628_, v_s_2629_, v_a_2630_);
lean_dec_ref(v_s_2629_);
lean_dec(v_matched_2628_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove(lean_object* v_s_2632_, lean_object* v_matched_2633_, lean_object* v_z_2634_){
_start:
{
lean_object* v___x_2635_; 
v___x_2635_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2633_, v_s_2632_, v_z_2634_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove___boxed(lean_object* v_s_2636_, lean_object* v_matched_2637_, lean_object* v_z_2638_){
_start:
{
lean_object* v_res_2639_; 
v_res_2639_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove(v_s_2636_, v_matched_2637_, v_z_2638_);
lean_dec(v_matched_2637_);
lean_dec_ref(v_s_2636_);
return v_res_2639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0(lean_object* v_matched_2640_, lean_object* v_s_2641_, lean_object* v_inst_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v___x_2644_; 
v___x_2644_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2640_, v_s_2641_, v_a_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___boxed(lean_object* v_matched_2645_, lean_object* v_s_2646_, lean_object* v_inst_2647_, lean_object* v_a_2648_){
_start:
{
lean_object* v_res_2649_; 
v_res_2649_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0(v_matched_2645_, v_s_2646_, v_inst_2647_, v_a_2648_);
lean_dec_ref(v_s_2646_);
lean_dec(v_matched_2645_);
return v_res_2649_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers(lean_object* v_s_2650_, lean_object* v_matched_2651_, lean_object* v_a_2652_){
_start:
{
lean_object* v_zipper_2653_; lean_object* v_cursor_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2664_; 
v_zipper_2653_ = lean_ctor_get(v_a_2652_, 0);
v_cursor_2654_ = lean_ctor_get(v_a_2652_, 1);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_a_2652_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2656_ = v_a_2652_;
v_isShared_2657_ = v_isSharedCheck_2664_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_cursor_2654_);
lean_inc(v_zipper_2653_);
lean_dec(v_a_2652_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2664_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2661_; 
v___x_2658_ = lean_box(0);
v___x_2659_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_2651_, v_s_2650_, v_zipper_2653_);
if (v_isShared_2657_ == 0)
{
lean_ctor_set(v___x_2656_, 0, v___x_2659_);
v___x_2661_ = v___x_2656_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v___x_2659_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v_cursor_2654_);
v___x_2661_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
lean_object* v___x_2662_; 
v___x_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2658_);
lean_ctor_set(v___x_2662_, 1, v___x_2661_);
return v___x_2662_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers___boxed(lean_object* v_s_2665_, lean_object* v_matched_2666_, lean_object* v_a_2667_){
_start:
{
lean_object* v_res_2668_; 
v_res_2668_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers(v_s_2665_, v_matched_2666_, v_a_2667_);
lean_dec(v_matched_2666_);
lean_dec_ref(v_s_2665_);
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode(lean_object* v_s_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v___y_2672_; lean_object* v_zipper_2675_; lean_object* v_openLeaf_x3f_2676_; 
v_zipper_2675_ = lean_ctor_get(v_a_2670_, 0);
v_openLeaf_x3f_2676_ = lean_ctor_get(v_zipper_2675_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2676_) == 1)
{
lean_object* v_val_2677_; 
v_val_2677_ = lean_ctor_get(v_openLeaf_x3f_2676_, 0);
if (lean_obj_tag(v_val_2677_) == 1)
{
lean_object* v_cursor_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2711_; 
lean_inc_ref(v_zipper_2675_);
v_cursor_2678_ = lean_ctor_get(v_a_2670_, 1);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_a_2670_);
if (v_isSharedCheck_2711_ == 0)
{
lean_object* v_unused_2712_; 
v_unused_2712_ = lean_ctor_get(v_a_2670_, 0);
lean_dec(v_unused_2712_);
v___x_2680_ = v_a_2670_;
v_isShared_2681_ = v_isSharedCheck_2711_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_cursor_2678_);
lean_dec(v_a_2670_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2711_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v_info_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; 
v_info_2682_ = lean_ctor_get(v_val_2677_, 0);
lean_inc_ref(v_cursor_2678_);
v___x_2683_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2669_, v_cursor_2678_);
v___x_2684_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_2669_, v___x_2683_, v_info_2682_);
if (!lean_is_scalar(v___x_2684_))
{
lean_object* v_val_2703_; lean_object* v___x_2704_; lean_object* v___x_2706_; 
v_val_2703_ = lean_ctor_get(v___x_2684_, 0);
lean_inc(v_val_2703_);
lean_dec_ref_known(v___x_2684_, 1);
v___x_2704_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 0, v___x_2704_);
v___x_2706_ = v___x_2680_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2704_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v_cursor_2678_);
v___x_2706_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; 
v___x_2707_ = l_Lean_Markdown_BlockZipper_closeFencedCode(v_s_2669_, v_zipper_2675_, v_val_2703_);
v___x_2708_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2707_);
v___x_2709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2708_);
lean_ctor_set(v___x_2709_, 1, v___x_2706_);
return v___x_2709_;
}
}
else
{
lean_object* v_openIndent_2685_; lean_object* v___x_2686_; lean_object* v_fst_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2701_; 
v_openIndent_2685_ = lean_ctor_get(v_info_2682_, 1);
lean_inc(v_openIndent_2685_);
lean_inc_ref(v_cursor_2678_);
v___x_2686_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_2669_, v_cursor_2678_, v_openIndent_2685_);
v_fst_2687_ = lean_ctor_get(v___x_2686_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v___x_2686_);
if (v_isSharedCheck_2701_ == 0)
{
lean_object* v_unused_2702_; 
v_unused_2702_ = lean_ctor_get(v___x_2686_, 1);
lean_dec(v_unused_2702_);
v___x_2689_ = v___x_2686_;
v_isShared_2690_ = v_isSharedCheck_2701_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_fst_2687_);
lean_dec(v___x_2686_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2701_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v___x_2691_; lean_object* v___x_2693_; 
v___x_2691_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 0, v___x_2691_);
v___x_2693_ = v___x_2680_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2691_);
lean_ctor_set(v_reuseFailAlloc_2700_, 1, v_cursor_2678_);
v___x_2693_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2698_; 
v___x_2694_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2669_, v_fst_2687_);
v___x_2695_ = l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(v_zipper_2675_, v___x_2694_);
v___x_2696_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2695_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set_tag(v___x_2689_, 1);
lean_ctor_set(v___x_2689_, 1, v___x_2693_);
lean_ctor_set(v___x_2689_, 0, v___x_2696_);
v___x_2698_ = v___x_2689_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2699_; 
v_reuseFailAlloc_2699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2699_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2699_, 1, v___x_2693_);
v___x_2698_ = v_reuseFailAlloc_2699_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
return v___x_2698_;
}
}
}
}
}
}
else
{
v___y_2672_ = v_a_2670_;
goto v___jp_2671_;
}
}
else
{
v___y_2672_ = v_a_2670_;
goto v___jp_2671_;
}
v___jp_2671_:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2673_ = lean_box(0);
v___x_2674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2673_);
lean_ctor_set(v___x_2674_, 1, v___y_2672_);
return v___x_2674_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode___boxed(lean_object* v_s_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v_res_2715_; 
v_res_2715_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeFencedCode(v_s_2713_, v_a_2714_);
lean_dec_ref(v_s_2713_);
return v_res_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock(lean_object* v_s_2716_, lean_object* v_a_2717_){
_start:
{
lean_object* v___y_2719_; lean_object* v_zipper_2722_; lean_object* v_openLeaf_x3f_2723_; 
v_zipper_2722_ = lean_ctor_get(v_a_2717_, 0);
v_openLeaf_x3f_2723_ = lean_ctor_get(v_zipper_2722_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2723_) == 1)
{
lean_object* v_val_2724_; 
v_val_2724_ = lean_ctor_get(v_openLeaf_x3f_2723_, 0);
if (lean_obj_tag(v_val_2724_) == 3)
{
lean_object* v_cursor_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2772_; 
lean_inc_ref(v_zipper_2722_);
v_cursor_2725_ = lean_ctor_get(v_a_2717_, 1);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_a_2717_);
if (v_isSharedCheck_2772_ == 0)
{
lean_object* v_unused_2773_; 
v_unused_2773_ = lean_ctor_get(v_a_2717_, 0);
lean_dec(v_unused_2773_);
v___x_2727_ = v_a_2717_;
v_isShared_2728_ = v_isSharedCheck_2772_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_cursor_2725_);
lean_dec(v_a_2717_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2772_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
uint8_t v_kind_2729_; uint8_t v___x_2730_; 
v_kind_2729_ = lean_ctor_get_uint8(v_val_2724_, sizeof(void*)*1);
v___x_2730_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_kind_2729_);
if (v___x_2730_ == 0)
{
lean_object* v___x_2731_; lean_object* v_source_2732_; uint8_t v___x_2733_; 
lean_inc_ref(v_cursor_2725_);
v___x_2731_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2716_, v_cursor_2725_);
v_source_2732_ = lean_ctor_get(v___x_2731_, 0);
v___x_2733_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_2716_, v_kind_2729_, v_source_2732_);
if (v___x_2733_ == 0)
{
uint8_t v___x_2734_; 
lean_inc_ref(v_cursor_2725_);
v___x_2734_ = l_Lean_Markdown_Cursor_isBlank(v_s_2716_, v_cursor_2725_);
if (v___x_2734_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2737_; 
v___x_2735_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2735_);
v___x_2737_ = v___x_2727_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2741_; 
v_reuseFailAlloc_2741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2741_, 0, v___x_2735_);
lean_ctor_set(v_reuseFailAlloc_2741_, 1, v_cursor_2725_);
v___x_2737_ = v_reuseFailAlloc_2741_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___x_2738_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2722_, v___x_2731_);
v___x_2739_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2738_);
v___x_2740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2739_);
lean_ctor_set(v___x_2740_, 1, v___x_2737_);
return v___x_2740_;
}
}
else
{
lean_object* v___x_2742_; lean_object* v___x_2744_; 
v___x_2742_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2742_);
v___x_2744_ = v___x_2727_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v___x_2742_);
lean_ctor_set(v_reuseFailAlloc_2748_, 1, v_cursor_2725_);
v___x_2744_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2722_, v___x_2731_);
v___x_2746_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_2716_, v___x_2745_);
v___x_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v___x_2744_);
return v___x_2747_;
}
}
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2751_; 
v___x_2749_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2749_);
v___x_2751_ = v___x_2727_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v_cursor_2725_);
v___x_2751_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2752_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2722_, v___x_2731_);
v___x_2753_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2716_, v___x_2752_);
v___x_2754_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2753_);
v___x_2755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2754_);
lean_ctor_set(v___x_2755_, 1, v___x_2751_);
return v___x_2755_;
}
}
}
else
{
uint8_t v___x_2757_; 
lean_inc_ref(v_cursor_2725_);
v___x_2757_ = l_Lean_Markdown_Cursor_isBlank(v_s_2716_, v_cursor_2725_);
if (v___x_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2760_; 
v___x_2758_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2725_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2758_);
v___x_2760_ = v___x_2727_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2758_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_cursor_2725_);
v___x_2760_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2761_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_2716_, v_cursor_2725_);
v___x_2762_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_2722_, v___x_2761_);
v___x_2763_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2762_);
v___x_2764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2763_);
lean_ctor_set(v___x_2764_, 1, v___x_2760_);
return v___x_2764_;
}
}
else
{
lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2769_; 
v___x_2766_ = lean_box(0);
v___x_2767_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2716_, v_zipper_2722_);
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 0, v___x_2767_);
v___x_2769_ = v___x_2727_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v___x_2767_);
lean_ctor_set(v_reuseFailAlloc_2771_, 1, v_cursor_2725_);
v___x_2769_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
lean_object* v___x_2770_; 
v___x_2770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2766_);
lean_ctor_set(v___x_2770_, 1, v___x_2769_);
return v___x_2770_;
}
}
}
}
}
else
{
v___y_2719_ = v_a_2717_;
goto v___jp_2718_;
}
}
else
{
v___y_2719_ = v_a_2717_;
goto v___jp_2718_;
}
v___jp_2718_:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; 
v___x_2720_ = lean_box(0);
v___x_2721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2720_);
lean_ctor_set(v___x_2721_, 1, v___y_2719_);
return v___x_2721_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock___boxed(lean_object* v_s_2774_, lean_object* v_a_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeHtmlBlock(v_s_2774_, v_a_2775_);
lean_dec_ref(v_s_2774_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode(lean_object* v_s_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v___y_2780_; lean_object* v_zipper_2783_; lean_object* v_openLeaf_x3f_2784_; 
v_zipper_2783_ = lean_ctor_get(v_a_2778_, 0);
v_openLeaf_x3f_2784_ = lean_ctor_get(v_zipper_2783_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2784_) == 1)
{
lean_object* v_val_2785_; 
v_val_2785_ = lean_ctor_get(v_openLeaf_x3f_2784_, 0);
if (lean_obj_tag(v_val_2785_) == 2)
{
lean_object* v_cursor_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2830_; 
lean_inc_ref(v_zipper_2783_);
v_cursor_2786_ = lean_ctor_get(v_a_2778_, 1);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_a_2778_);
if (v_isSharedCheck_2830_ == 0)
{
lean_object* v_unused_2831_; 
v_unused_2831_ = lean_ctor_get(v_a_2778_, 0);
lean_dec(v_unused_2831_);
v___x_2788_ = v_a_2778_;
v_isShared_2789_ = v_isSharedCheck_2830_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_cursor_2786_);
lean_dec(v_a_2778_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2830_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2790_; lean_object* v_after_2791_; lean_object* v_indent_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2829_; 
lean_inc_ref(v_cursor_2786_);
v___x_2790_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2777_, v_cursor_2786_);
v_after_2791_ = lean_ctor_get(v___x_2790_, 0);
v_indent_2792_ = lean_ctor_get(v___x_2790_, 1);
v_isSharedCheck_2829_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2829_ == 0)
{
v___x_2794_ = v___x_2790_;
v_isShared_2795_ = v_isSharedCheck_2829_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_indent_2792_);
lean_inc(v_after_2791_);
lean_dec(v___x_2790_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2829_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v_pos_2796_; lean_object* v_stop_2797_; uint8_t v___x_2798_; 
v_pos_2796_ = lean_ctor_get(v_after_2791_, 0);
lean_inc(v_pos_2796_);
v_stop_2797_ = lean_ctor_get(v_after_2791_, 1);
lean_inc(v_stop_2797_);
lean_dec_ref(v_after_2791_);
v___x_2798_ = lean_nat_dec_le(v_stop_2797_, v_pos_2796_);
lean_dec(v_pos_2796_);
lean_dec(v_stop_2797_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2799_; uint8_t v___x_2800_; 
v___x_2799_ = lean_unsigned_to_nat(4u);
v___x_2800_ = lean_nat_dec_le(v___x_2799_, v_indent_2792_);
lean_dec(v_indent_2792_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2804_; 
v___x_2801_ = lean_box(0);
v___x_2802_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_2777_, v_zipper_2783_);
if (v_isShared_2789_ == 0)
{
lean_ctor_set(v___x_2788_, 0, v___x_2802_);
v___x_2804_ = v___x_2788_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2808_, 1, v_cursor_2786_);
v___x_2804_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2806_; 
if (v_isShared_2795_ == 0)
{
lean_ctor_set(v___x_2794_, 1, v___x_2804_);
lean_ctor_set(v___x_2794_, 0, v___x_2801_);
v___x_2806_ = v___x_2794_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v___x_2801_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v___x_2804_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
}
else
{
lean_object* v___x_2809_; lean_object* v___x_2811_; 
v___x_2809_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2786_);
if (v_isShared_2789_ == 0)
{
lean_ctor_set(v___x_2788_, 0, v___x_2809_);
v___x_2811_ = v___x_2788_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2818_; 
v_reuseFailAlloc_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2818_, 0, v___x_2809_);
lean_ctor_set(v_reuseFailAlloc_2818_, 1, v_cursor_2786_);
v___x_2811_ = v_reuseFailAlloc_2818_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2816_; 
v___x_2812_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_2777_, v_cursor_2786_);
v___x_2813_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(v_zipper_2783_, v___x_2812_);
v___x_2814_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_2813_);
if (v_isShared_2795_ == 0)
{
lean_ctor_set_tag(v___x_2794_, 1);
lean_ctor_set(v___x_2794_, 1, v___x_2811_);
lean_ctor_set(v___x_2794_, 0, v___x_2814_);
v___x_2816_ = v___x_2794_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2817_, 1, v___x_2811_);
v___x_2816_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
return v___x_2816_;
}
}
}
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2821_; 
lean_dec(v_indent_2792_);
v___x_2819_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_2786_);
if (v_isShared_2789_ == 0)
{
lean_ctor_set(v___x_2788_, 0, v___x_2819_);
v___x_2821_ = v___x_2788_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2828_, 1, v_cursor_2786_);
v___x_2821_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2826_; 
v___x_2822_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_2777_, v_cursor_2786_);
v___x_2823_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(v_zipper_2783_, v___x_2822_);
v___x_2824_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_2777_, v___x_2823_);
if (v_isShared_2795_ == 0)
{
lean_ctor_set_tag(v___x_2794_, 1);
lean_ctor_set(v___x_2794_, 1, v___x_2821_);
lean_ctor_set(v___x_2794_, 0, v___x_2824_);
v___x_2826_ = v___x_2794_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v___x_2821_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
}
}
}
}
else
{
v___y_2780_ = v_a_2778_;
goto v___jp_2779_;
}
}
else
{
v___y_2780_ = v_a_2778_;
goto v___jp_2779_;
}
v___jp_2779_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = lean_box(0);
v___x_2782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2781_);
lean_ctor_set(v___x_2782_, 1, v___y_2780_);
return v___x_2782_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode___boxed(lean_object* v_s_2832_, lean_object* v_a_2833_){
_start:
{
lean_object* v_res_2834_; 
v_res_2834_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentedCode(v_s_2832_, v_a_2833_);
lean_dec_ref(v_s_2832_);
return v_res_2834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(lean_object* v_s_2835_, lean_object* v_fst_2836_, lean_object* v_fst_2837_, lean_object* v_____r_2838_, lean_object* v_breakScanFailedAt_x3f_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v___x_2841_; 
lean_inc(v_fst_2836_);
v___x_2841_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlockquoteMarker_x3f(v_s_2835_, v_fst_2836_);
if (lean_obj_tag(v___x_2841_) == 1)
{
lean_object* v_val_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2874_; 
lean_dec(v_fst_2836_);
v_val_2842_ = lean_ctor_get(v___x_2841_, 0);
v_isSharedCheck_2874_ = !lean_is_exclusive(v___x_2841_);
if (v_isSharedCheck_2874_ == 0)
{
v___x_2844_ = v___x_2841_;
v_isShared_2845_ = v_isSharedCheck_2874_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_val_2842_);
lean_dec(v___x_2841_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2874_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v_fst_2846_; lean_object* v_snd_2847_; lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_2873_; 
v_fst_2846_ = lean_ctor_get(v_val_2842_, 0);
v_snd_2847_ = lean_ctor_get(v_val_2842_, 1);
v_isSharedCheck_2873_ = !lean_is_exclusive(v_val_2842_);
if (v_isSharedCheck_2873_ == 0)
{
v___x_2849_ = v_val_2842_;
v_isShared_2850_ = v_isSharedCheck_2873_;
goto v_resetjp_2848_;
}
else
{
lean_inc(v_snd_2847_);
lean_inc(v_fst_2846_);
lean_dec(v_val_2842_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_2873_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
lean_object* v_zipper_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2871_; 
v_zipper_2851_ = lean_ctor_get(v___y_2840_, 0);
v_isSharedCheck_2871_ = !lean_is_exclusive(v___y_2840_);
if (v_isSharedCheck_2871_ == 0)
{
lean_object* v_unused_2872_; 
v_unused_2872_ = lean_ctor_get(v___y_2840_, 1);
lean_dec(v_unused_2872_);
v___x_2853_ = v___y_2840_;
v_isShared_2854_ = v_isSharedCheck_2871_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_zipper_2851_);
lean_dec(v___y_2840_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2871_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2860_; 
v___x_2855_ = lean_unsigned_to_nat(1u);
v___x_2856_ = lean_mk_empty_array_with_capacity(v___x_2855_);
v___x_2857_ = lean_array_push(v___x_2856_, v_fst_2846_);
v___x_2858_ = l_Lean_Markdown_BlockZipper_openBlockquote(v_s_2835_, v_zipper_2851_, v___x_2857_);
lean_inc(v_snd_2847_);
if (v_isShared_2854_ == 0)
{
lean_ctor_set(v___x_2853_, 1, v_snd_2847_);
lean_ctor_set(v___x_2853_, 0, v___x_2858_);
v___x_2860_ = v___x_2853_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v___x_2858_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_snd_2847_);
v___x_2860_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
lean_object* v___x_2861_; lean_object* v___x_2863_; 
v___x_2861_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2835_, v_snd_2847_);
if (v_isShared_2850_ == 0)
{
lean_ctor_set(v___x_2849_, 1, v_breakScanFailedAt_x3f_2839_);
lean_ctor_set(v___x_2849_, 0, v_fst_2837_);
v___x_2863_ = v___x_2849_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_fst_2837_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v_breakScanFailedAt_x3f_2839_);
v___x_2863_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
lean_object* v___x_2864_; lean_object* v___x_2866_; 
v___x_2864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2864_, 0, v___x_2861_);
lean_ctor_set(v___x_2864_, 1, v___x_2863_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 0, v___x_2864_);
v___x_2866_ = v___x_2844_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2864_);
v___x_2866_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
lean_object* v___x_2867_; 
v___x_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2867_, 0, v___x_2866_);
lean_ctor_set(v___x_2867_, 1, v___x_2860_);
return v___x_2867_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2875_; 
lean_dec(v___x_2841_);
lean_inc(v_fst_2836_);
v___x_2875_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseListMarker_x3f(v_s_2835_, v_fst_2836_);
if (lean_obj_tag(v___x_2875_) == 1)
{
lean_object* v_val_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2913_; 
v_val_2876_ = lean_ctor_get(v___x_2875_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2878_ = v___x_2875_;
v_isShared_2879_ = v_isSharedCheck_2913_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_val_2876_);
lean_dec(v___x_2875_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2913_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v_zipper_2880_; lean_object* v_openLeaf_x3f_2897_; 
v_zipper_2880_ = lean_ctor_get(v___y_2840_, 0);
v_openLeaf_x3f_2897_ = lean_ctor_get(v_zipper_2880_, 2);
if (lean_obj_tag(v_openLeaf_x3f_2897_) == 1)
{
lean_object* v_val_2898_; 
v_val_2898_ = lean_ctor_get(v_openLeaf_x3f_2897_, 0);
lean_inc(v_val_2898_);
if (lean_obj_tag(v_val_2898_) == 0)
{
lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2911_; 
v_isSharedCheck_2911_ = !lean_is_exclusive(v_val_2898_);
if (v_isSharedCheck_2911_ == 0)
{
lean_object* v_unused_2912_; 
v_unused_2912_ = lean_ctor_get(v_val_2898_, 0);
lean_dec(v_unused_2912_);
v___x_2900_ = v_val_2898_;
v_isShared_2901_ = v_isSharedCheck_2911_;
goto v_resetjp_2899_;
}
else
{
lean_dec(v_val_2898_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2911_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v_after_2902_; lean_object* v_kind_2903_; uint8_t v___x_2904_; 
v_after_2902_ = lean_ctor_get(v_val_2876_, 1);
v_kind_2903_ = lean_ctor_get(v_val_2876_, 2);
lean_inc_ref(v_after_2902_);
v___x_2904_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_listMarkerInterruptsParagraph(v_s_2835_, v_after_2902_, v_kind_2903_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2908_; 
lean_del_object(v___x_2878_);
lean_dec(v_val_2876_);
v___x_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2905_, 0, v_fst_2837_);
lean_ctor_set(v___x_2905_, 1, v_breakScanFailedAt_x3f_2839_);
v___x_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2906_, 0, v_fst_2836_);
lean_ctor_set(v___x_2906_, 1, v___x_2905_);
if (v_isShared_2901_ == 0)
{
lean_ctor_set(v___x_2900_, 0, v___x_2906_);
v___x_2908_ = v___x_2900_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2906_);
v___x_2908_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2909_, 0, v___x_2908_);
lean_ctor_set(v___x_2909_, 1, v___y_2840_);
return v___x_2909_;
}
}
else
{
lean_inc_ref(v_zipper_2880_);
lean_del_object(v___x_2900_);
lean_dec_ref(v___y_2840_);
lean_dec(v_fst_2837_);
lean_dec(v_fst_2836_);
goto v___jp_2881_;
}
}
}
else
{
lean_inc_ref(v_zipper_2880_);
lean_dec(v_val_2898_);
lean_dec_ref(v___y_2840_);
lean_dec(v_fst_2837_);
lean_dec(v_fst_2836_);
goto v___jp_2881_;
}
}
else
{
lean_inc_ref(v_zipper_2880_);
lean_dec_ref(v___y_2840_);
lean_dec(v_fst_2837_);
lean_dec(v_fst_2836_);
goto v___jp_2881_;
}
v___jp_2881_:
{
lean_object* v_marker_2882_; lean_object* v_after_2883_; lean_object* v_kind_2884_; lean_object* v_contentColumn_2885_; uint8_t v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2894_; 
v_marker_2882_ = lean_ctor_get(v_val_2876_, 0);
lean_inc_ref(v_marker_2882_);
v_after_2883_ = lean_ctor_get(v_val_2876_, 1);
lean_inc_ref_n(v_after_2883_, 2);
v_kind_2884_ = lean_ctor_get(v_val_2876_, 2);
lean_inc_ref(v_kind_2884_);
v_contentColumn_2885_ = lean_ctor_get(v_val_2876_, 3);
lean_inc(v_contentColumn_2885_);
lean_dec(v_val_2876_);
v___x_2886_ = 1;
v___x_2887_ = l_Lean_Markdown_BlockZipper_openItem(v_s_2835_, v_zipper_2880_, v_kind_2884_, v_marker_2882_, v_contentColumn_2885_);
v___x_2888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2888_, 0, v___x_2887_);
lean_ctor_set(v___x_2888_, 1, v_after_2883_);
v___x_2889_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_2835_, v_after_2883_);
v___x_2890_ = lean_box(v___x_2886_);
v___x_2891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2890_);
lean_ctor_set(v___x_2891_, 1, v_breakScanFailedAt_x3f_2839_);
v___x_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2889_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
if (v_isShared_2879_ == 0)
{
lean_ctor_set(v___x_2878_, 0, v___x_2892_);
v___x_2894_ = v___x_2878_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v___x_2892_);
v___x_2894_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
lean_object* v___x_2895_; 
v___x_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2895_, 0, v___x_2894_);
lean_ctor_set(v___x_2895_, 1, v___x_2888_);
return v___x_2895_;
}
}
}
}
else
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
lean_dec(v___x_2875_);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v_fst_2837_);
lean_ctor_set(v___x_2914_, 1, v_breakScanFailedAt_x3f_2839_);
v___x_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2915_, 0, v_fst_2836_);
lean_ctor_set(v___x_2915_, 1, v___x_2914_);
v___x_2916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2915_);
v___x_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
lean_ctor_set(v___x_2917_, 1, v___y_2840_);
return v___x_2917_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0___boxed(lean_object* v_s_2918_, lean_object* v_fst_2919_, lean_object* v_fst_2920_, lean_object* v_____r_2921_, lean_object* v_breakScanFailedAt_x3f_2922_, lean_object* v___y_2923_){
_start:
{
lean_object* v_res_2924_; 
v_res_2924_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2918_, v_fst_2919_, v_fst_2920_, v_____r_2921_, v_breakScanFailedAt_x3f_2922_, v___y_2923_);
lean_dec_ref(v_s_2918_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(lean_object* v_s_2925_, lean_object* v_a_2926_, lean_object* v___y_2927_){
_start:
{
lean_object* v___y_2929_; lean_object* v_snd_2953_; lean_object* v_fst_2954_; lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_2991_; 
v_snd_2953_ = lean_ctor_get(v_a_2926_, 1);
v_fst_2954_ = lean_ctor_get(v_a_2926_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v_a_2926_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2956_ = v_a_2926_;
v_isShared_2957_ = v_isSharedCheck_2991_;
goto v_resetjp_2955_;
}
else
{
lean_inc(v_snd_2953_);
lean_inc(v_fst_2954_);
lean_dec(v_a_2926_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_2991_;
goto v_resetjp_2955_;
}
v___jp_2928_:
{
if (lean_ptr_tag(v___y_2929_) == 0)
{
lean_object* v_a_2930_; 
v_a_2930_ = lean_ctor_get(v___y_2929_, 0);
lean_inc(v_a_2930_);
if (lean_obj_tag(v_a_2930_) == 0)
{
lean_object* v_a_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2939_; 
v_a_2931_ = lean_ctor_get(v___y_2929_, 1);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___y_2929_);
if (v_isSharedCheck_2939_ == 0)
{
lean_object* v_unused_2940_; 
v_unused_2940_ = lean_ctor_get(v___y_2929_, 0);
lean_dec(v_unused_2940_);
v___x_2933_ = v___y_2929_;
v_isShared_2934_ = v_isSharedCheck_2939_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_a_2931_);
lean_dec(v___y_2929_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2939_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v_a_2935_; lean_object* v___x_2937_; 
v_a_2935_ = lean_ctor_get(v_a_2930_, 0);
lean_inc(v_a_2935_);
lean_dec_ref_known(v_a_2930_, 1);
if (v_isShared_2934_ == 0)
{
lean_ctor_set(v___x_2933_, 0, v_a_2935_);
v___x_2937_ = v___x_2933_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_a_2935_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_a_2931_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
else
{
lean_object* v_a_2941_; lean_object* v_a_2942_; 
v_a_2941_ = lean_ctor_get(v___y_2929_, 1);
lean_inc(v_a_2941_);
lean_dec_ref_known(v___y_2929_, 2);
v_a_2942_ = lean_ctor_get(v_a_2930_, 0);
lean_inc(v_a_2942_);
lean_dec_ref_known(v_a_2930_, 1);
v_a_2926_ = v_a_2942_;
v___y_2927_ = v_a_2941_;
goto _start;
}
}
else
{
lean_object* v_a_2944_; lean_object* v_a_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2952_; 
v_a_2944_ = lean_ctor_get(v___y_2929_, 0);
v_a_2945_ = lean_ctor_get(v___y_2929_, 1);
v_isSharedCheck_2952_ = !lean_is_exclusive(v___y_2929_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2947_ = v___y_2929_;
v_isShared_2948_ = v_isSharedCheck_2952_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_a_2945_);
lean_inc(v_a_2944_);
lean_dec(v___y_2929_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2952_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v___x_2950_; 
if (v_isShared_2948_ == 0)
{
v___x_2950_ = v___x_2947_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_a_2944_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v_a_2945_);
v___x_2950_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
return v___x_2950_;
}
}
}
}
v_resetjp_2955_:
{
lean_object* v_fst_2958_; lean_object* v_snd_2959_; lean_object* v___x_2961_; uint8_t v_isShared_2962_; uint8_t v_isSharedCheck_2990_; 
v_fst_2958_ = lean_ctor_get(v_snd_2953_, 0);
v_snd_2959_ = lean_ctor_get(v_snd_2953_, 1);
v_isSharedCheck_2990_ = !lean_is_exclusive(v_snd_2953_);
if (v_isSharedCheck_2990_ == 0)
{
v___x_2961_ = v_snd_2953_;
v_isShared_2962_ = v_isSharedCheck_2990_;
goto v_resetjp_2960_;
}
else
{
lean_inc(v_snd_2959_);
lean_inc(v_fst_2958_);
lean_dec(v_snd_2953_);
v___x_2961_ = lean_box(0);
v_isShared_2962_ = v_isSharedCheck_2990_;
goto v_resetjp_2960_;
}
v_resetjp_2960_:
{
if (!lean_is_scalar(v_snd_2959_))
{
lean_object* v_after_2984_; lean_object* v_val_2985_; lean_object* v_pos_2986_; uint8_t v___x_2987_; 
v_after_2984_ = lean_ctor_get(v_fst_2954_, 0);
v_val_2985_ = lean_ctor_get(v_snd_2959_, 0);
v_pos_2986_ = lean_ctor_get(v_after_2984_, 0);
v___x_2987_ = lean_nat_dec_lt(v_pos_2986_, v_val_2985_);
if (v___x_2987_ == 0)
{
goto v___jp_2963_;
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2989_; 
lean_del_object(v___x_2961_);
lean_del_object(v___x_2956_);
v___x_2988_ = lean_box(0);
v___x_2989_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2925_, v_fst_2954_, v_fst_2958_, v___x_2988_, v_snd_2959_, v___y_2927_);
v___y_2929_ = v___x_2989_;
goto v___jp_2928_;
}
}
else
{
goto v___jp_2963_;
}
v___jp_2963_:
{
lean_object* v___x_2964_; 
lean_inc(v_fst_2954_);
v___x_2964_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_checkThematicBreak(v_s_2925_, v_fst_2954_);
if (!lean_is_scalar(v___x_2964_))
{
lean_object* v_pos_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_2981_; 
lean_del_object(v___x_2961_);
lean_dec(v_snd_2959_);
lean_del_object(v___x_2956_);
v_pos_2972_ = lean_ctor_get(v___x_2964_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v___x_2964_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2974_ = v___x_2964_;
v_isShared_2975_ = v_isSharedCheck_2981_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_pos_2972_);
lean_dec(v___x_2964_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_2981_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
lean_object* v___x_2977_; 
if (v_isShared_2975_ == 0)
{
v___x_2977_ = v___x_2974_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_pos_2972_);
v___x_2977_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
v___x_2978_ = lean_box(0);
v___x_2979_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2925_, v_fst_2954_, v_fst_2958_, v___x_2978_, v___x_2977_, v___y_2927_);
v___y_2929_ = v___x_2979_;
goto v___jp_2928_;
}
}
}
else
switch(lean_unbox(v___x_2964_))
{
case 0:
{
lean_object* v___x_2966_; 
if (v_isShared_2962_ == 0)
{
v___x_2966_ = v___x_2961_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_fst_2958_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v_snd_2959_);
v___x_2966_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
lean_object* v___x_2968_; 
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 1, v___x_2966_);
v___x_2968_ = v___x_2956_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v_fst_2954_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v___x_2966_);
v___x_2968_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; 
v___x_2969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
lean_ctor_set(v___x_2969_, 1, v___y_2927_);
return v___x_2969_;
}
}
}
default: 
{
lean_object* v___x_2982_; lean_object* v___x_2983_; 
lean_del_object(v___x_2961_);
lean_del_object(v___x_2956_);
v___x_2982_ = lean_box(0);
v___x_2983_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___lam__0(v_s_2925_, v_fst_2954_, v_fst_2958_, v___x_2982_, v_snd_2959_, v___y_2927_);
v___y_2929_ = v___x_2983_;
goto v___jp_2928_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg___boxed(lean_object* v_s_2992_, lean_object* v_a_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v_res_2995_; 
v_res_2995_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_2992_, v_a_2993_, v___y_2994_);
lean_dec_ref(v_s_2992_);
return v_res_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(lean_object* v_s_3000_, lean_object* v_line_3001_, lean_object* v_a_3002_){
_start:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3003_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___closed__0));
v___x_3004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3004_, 0, v_line_3001_);
lean_ctor_set(v___x_3004_, 1, v___x_3003_);
v___x_3005_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_3000_, v___x_3004_, v_a_3002_);
if (lean_ptr_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; lean_object* v_snd_3007_; lean_object* v_a_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3025_; 
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
v_snd_3007_ = lean_ctor_get(v_a_3006_, 1);
lean_inc(v_snd_3007_);
v_a_3008_ = lean_ctor_get(v___x_3005_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_3005_);
if (v_isSharedCheck_3025_ == 0)
{
lean_object* v_unused_3026_; 
v_unused_3026_ = lean_ctor_get(v___x_3005_, 0);
lean_dec(v_unused_3026_);
v___x_3010_ = v___x_3005_;
v_isShared_3011_ = v_isSharedCheck_3025_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_a_3008_);
lean_dec(v___x_3005_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3025_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v_fst_3012_; lean_object* v_fst_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3023_; 
v_fst_3012_ = lean_ctor_get(v_a_3006_, 0);
lean_inc(v_fst_3012_);
lean_dec(v_a_3006_);
v_fst_3013_ = lean_ctor_get(v_snd_3007_, 0);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_snd_3007_);
if (v_isSharedCheck_3023_ == 0)
{
lean_object* v_unused_3024_; 
v_unused_3024_ = lean_ctor_get(v_snd_3007_, 1);
lean_dec(v_unused_3024_);
v___x_3015_ = v_snd_3007_;
v_isShared_3016_ = v_isSharedCheck_3023_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_fst_3013_);
lean_dec(v_snd_3007_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3023_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
lean_object* v___x_3018_; 
if (v_isShared_3016_ == 0)
{
lean_ctor_set(v___x_3015_, 1, v_fst_3012_);
v___x_3018_ = v___x_3015_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_fst_3013_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_fst_3012_);
v___x_3018_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
lean_object* v___x_3020_; 
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 0, v___x_3018_);
v___x_3020_ = v___x_3010_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v___x_3018_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_a_3008_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
}
}
}
else
{
lean_object* v_a_3027_; lean_object* v_a_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3035_; 
v_a_3027_ = lean_ctor_get(v___x_3005_, 0);
v_a_3028_ = lean_ctor_get(v___x_3005_, 1);
v_isSharedCheck_3035_ = !lean_is_exclusive(v___x_3005_);
if (v_isSharedCheck_3035_ == 0)
{
v___x_3030_ = v___x_3005_;
v_isShared_3031_ = v_isSharedCheck_3035_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_a_3028_);
lean_inc(v_a_3027_);
lean_dec(v___x_3005_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3035_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3033_; 
if (v_isShared_3031_ == 0)
{
v___x_3033_ = v___x_3030_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_a_3027_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v_a_3028_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes___boxed(lean_object* v_s_3036_, lean_object* v_line_3037_, lean_object* v_a_3038_){
_start:
{
lean_object* v_res_3039_; 
v_res_3039_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(v_s_3036_, v_line_3037_, v_a_3038_);
lean_dec_ref(v_s_3036_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0(lean_object* v_s_3040_, lean_object* v_inst_3041_, lean_object* v_a_3042_, lean_object* v___y_3043_){
_start:
{
lean_object* v___x_3044_; 
v___x_3044_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___redArg(v_s_3040_, v_a_3042_, v___y_3043_);
return v___x_3044_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0___boxed(lean_object* v_s_3045_, lean_object* v_inst_3046_, lean_object* v_a_3047_, lean_object* v___y_3048_){
_start:
{
lean_object* v_res_3049_; 
v_res_3049_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes_spec__0(v_s_3045_, v_inst_3046_, v_a_3047_, v___y_3048_);
lean_dec_ref(v_s_3045_);
return v_res_3049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak(lean_object* v_s_3050_, lean_object* v_a_3051_){
_start:
{
lean_object* v_zipper_3052_; lean_object* v_cursor_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3077_; 
v_zipper_3052_ = lean_ctor_get(v_a_3051_, 0);
v_cursor_3053_ = lean_ctor_get(v_a_3051_, 1);
v_isSharedCheck_3077_ = !lean_is_exclusive(v_a_3051_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3055_ = v_a_3051_;
v_isShared_3056_ = v_isSharedCheck_3077_;
goto v_resetjp_3054_;
}
else
{
lean_inc(v_cursor_3053_);
lean_inc(v_zipper_3052_);
lean_dec(v_a_3051_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3077_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
lean_object* v___x_3057_; lean_object* v_after_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3075_; 
lean_inc_ref(v_cursor_3053_);
v___x_3057_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3050_, v_cursor_3053_);
v_after_3058_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3075_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3075_ == 0)
{
lean_object* v_unused_3076_; 
v_unused_3076_ = lean_ctor_get(v___x_3057_, 1);
lean_dec(v_unused_3076_);
v___x_3060_ = v___x_3057_;
v_isShared_3061_ = v_isSharedCheck_3075_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_after_3058_);
lean_dec(v___x_3057_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3075_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v_pos_3062_; lean_object* v_stop_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3068_; 
v_pos_3062_ = lean_ctor_get(v_after_3058_, 0);
lean_inc(v_pos_3062_);
v_stop_3063_ = lean_ctor_get(v_after_3058_, 1);
lean_inc(v_stop_3063_);
lean_dec_ref(v_after_3058_);
v___x_3064_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3062_, v_stop_3063_);
v___x_3065_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3050_, v___x_3064_);
v___x_3066_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3056_ == 0)
{
lean_ctor_set(v___x_3055_, 0, v___x_3066_);
v___x_3068_ = v___x_3055_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3066_);
lean_ctor_set(v_reuseFailAlloc_3074_, 1, v_cursor_3053_);
v___x_3068_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3072_; 
v___x_3069_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3069_, 0, v___x_3065_);
v___x_3070_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3050_, v_zipper_3052_, v___x_3069_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set_tag(v___x_3060_, 1);
lean_ctor_set(v___x_3060_, 1, v___x_3068_);
lean_ctor_set(v___x_3060_, 0, v___x_3070_);
v___x_3072_ = v___x_3060_;
goto v_reusejp_3071_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_3070_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v___x_3068_);
v___x_3072_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3071_;
}
v_reusejp_3071_:
{
return v___x_3072_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak___boxed(lean_object* v_s_3078_, lean_object* v_a_3079_){
_start:
{
lean_object* v_res_3080_; 
v_res_3080_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishThematicBreak(v_s_3078_, v_a_3079_);
lean_dec_ref(v_s_3078_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(uint8_t v_openedListItemThisLine_3081_, lean_object* v_s_3082_, lean_object* v_____r_3083_, lean_object* v_z_3084_){
_start:
{
if (v_openedListItemThisLine_3081_ == 0)
{
lean_object* v___x_3085_; 
v___x_3085_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3082_, v_z_3084_);
return v___x_3085_;
}
else
{
lean_object* v___x_3086_; 
v___x_3086_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v_z_3084_);
return v___x_3086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0___boxed(lean_object* v_openedListItemThisLine_3087_, lean_object* v_s_3088_, lean_object* v_____r_3089_, lean_object* v_z_3090_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3091_; lean_object* v_res_3092_; 
v_openedListItemThisLine_boxed_3091_ = lean_unbox(v_openedListItemThisLine_3087_);
v_res_3092_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_boxed_3091_, v_s_3088_, v_____r_3089_, v_z_3090_);
lean_dec_ref(v_s_3088_);
return v_res_3092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine(lean_object* v_s_3093_, uint8_t v_openedListItemThisLine_3094_, lean_object* v_a_3095_){
_start:
{
lean_object* v_zipper_3096_; lean_object* v_cursor_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3133_; 
v_zipper_3096_ = lean_ctor_get(v_a_3095_, 0);
v_cursor_3097_ = lean_ctor_get(v_a_3095_, 1);
v_isSharedCheck_3133_ = !lean_is_exclusive(v_a_3095_);
if (v_isSharedCheck_3133_ == 0)
{
v___x_3099_ = v_a_3095_;
v_isShared_3100_ = v_isSharedCheck_3133_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_cursor_3097_);
lean_inc(v_zipper_3096_);
lean_dec(v_a_3095_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3133_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3101_; lean_object* v___x_3103_; 
v___x_3101_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v___x_3101_);
v___x_3103_ = v___x_3099_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v___x_3101_);
lean_ctor_set(v_reuseFailAlloc_3132_, 1, v_cursor_3097_);
v___x_3103_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
lean_object* v_z_3104_; 
v_z_3104_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3093_, v_zipper_3096_);
if (v_openedListItemThisLine_3094_ == 0)
{
lean_object* v_spine_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; uint8_t v___x_3113_; 
v_spine_3109_ = lean_ctor_get(v_z_3104_, 1);
v___x_3110_ = lean_array_get_size(v_spine_3109_);
v___x_3111_ = lean_unsigned_to_nat(1u);
v___x_3112_ = lean_nat_sub(v___x_3110_, v___x_3111_);
v___x_3113_ = lean_nat_dec_lt(v___x_3112_, v___x_3110_);
if (v___x_3113_ == 0)
{
lean_dec(v___x_3112_);
goto v___jp_3105_;
}
else
{
lean_object* v___x_3114_; lean_object* v_container_3115_; 
v___x_3114_ = lean_array_fget(v_spine_3109_, v___x_3112_);
lean_dec(v___x_3112_);
v_container_3115_ = lean_ctor_get(v___x_3114_, 0);
if (lean_ptr_tag(v_container_3115_) == 1)
{
lean_object* v_children_3116_; lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3127_; 
v_children_3116_ = lean_ctor_get(v___x_3114_, 1);
v_isSharedCheck_3127_ = !lean_is_exclusive(v___x_3114_);
if (v_isSharedCheck_3127_ == 0)
{
lean_object* v_unused_3128_; 
v_unused_3128_ = lean_ctor_get(v___x_3114_, 0);
lean_dec(v_unused_3128_);
v___x_3118_ = v___x_3114_;
v_isShared_3119_ = v_isSharedCheck_3127_;
goto v_resetjp_3117_;
}
else
{
lean_inc(v_children_3116_);
lean_dec(v___x_3114_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3127_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
uint8_t v___x_3120_; 
v___x_3120_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3116_);
lean_dec_ref(v_children_3116_);
if (v___x_3120_ == 0)
{
lean_del_object(v___x_3118_);
goto v___jp_3105_;
}
else
{
lean_object* v_z_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3125_; 
v_z_3121_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3093_, v_z_3104_);
v___x_3122_ = lean_box(0);
v___x_3123_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3094_, v_s_3093_, v___x_3122_, v_z_3121_);
if (v_isShared_3119_ == 0)
{
lean_ctor_set_tag(v___x_3118_, 1);
lean_ctor_set(v___x_3118_, 1, v___x_3103_);
lean_ctor_set(v___x_3118_, 0, v___x_3123_);
v___x_3125_ = v___x_3118_;
goto v_reusejp_3124_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v___x_3123_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v___x_3103_);
v___x_3125_ = v_reuseFailAlloc_3126_;
goto v_reusejp_3124_;
}
v_reusejp_3124_:
{
return v___x_3125_;
}
}
}
}
else
{
lean_dec(v___x_3114_);
goto v___jp_3105_;
}
}
}
else
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = lean_box(0);
v___x_3130_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3094_, v_s_3093_, v___x_3129_, v_z_3104_);
v___x_3131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3130_);
lean_ctor_set(v___x_3131_, 1, v___x_3103_);
return v___x_3131_;
}
v___jp_3105_:
{
lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3106_ = lean_box(0);
v___x_3107_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3094_, v_s_3093_, v___x_3106_, v_z_3104_);
v___x_3108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3107_);
lean_ctor_set(v___x_3108_, 1, v___x_3103_);
return v___x_3108_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___boxed(lean_object* v_s_3134_, lean_object* v_openedListItemThisLine_3135_, lean_object* v_a_3136_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3137_; lean_object* v_res_3138_; 
v_openedListItemThisLine_boxed_3137_ = lean_unbox(v_openedListItemThisLine_3135_);
v_res_3138_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine(v_s_3134_, v_openedListItemThisLine_boxed_3137_, v_a_3136_);
lean_dec_ref(v_s_3134_);
return v_res_3138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading(lean_object* v_s_3139_, lean_object* v_line_3140_, lean_object* v_a_3141_){
_start:
{
lean_object* v___x_3142_; 
v___x_3142_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3139_, v_line_3140_);
if (lean_obj_tag(v___x_3142_) == 1)
{
lean_object* v_val_3143_; lean_object* v_level_3144_; lean_object* v_hashes_3145_; lean_object* v_content_3146_; lean_object* v_closeHashes_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3168_; 
v_val_3143_ = lean_ctor_get(v___x_3142_, 0);
lean_inc(v_val_3143_);
lean_dec_ref_known(v___x_3142_, 1);
v_level_3144_ = lean_ctor_get(v_val_3143_, 0);
v_hashes_3145_ = lean_ctor_get(v_val_3143_, 1);
v_content_3146_ = lean_ctor_get(v_val_3143_, 2);
v_closeHashes_3147_ = lean_ctor_get(v_val_3143_, 3);
v_isSharedCheck_3168_ = !lean_is_exclusive(v_val_3143_);
if (v_isSharedCheck_3168_ == 0)
{
v___x_3149_ = v_val_3143_;
v_isShared_3150_ = v_isSharedCheck_3168_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_closeHashes_3147_);
lean_inc(v_content_3146_);
lean_inc(v_hashes_3145_);
lean_inc(v_level_3144_);
lean_dec(v_val_3143_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3168_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v_zipper_3151_; lean_object* v_cursor_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3167_; 
v_zipper_3151_ = lean_ctor_get(v_a_3141_, 0);
v_cursor_3152_ = lean_ctor_get(v_a_3141_, 1);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_a_3141_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3154_ = v_a_3141_;
v_isShared_3155_ = v_isSharedCheck_3167_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_cursor_3152_);
lean_inc(v_zipper_3151_);
lean_dec(v_a_3141_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3167_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3156_; lean_object* v_content_3157_; lean_object* v___x_3158_; lean_object* v___x_3160_; 
v___x_3156_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3146_);
v_content_3157_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3139_, v___x_3156_);
v___x_3158_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3155_ == 0)
{
lean_ctor_set(v___x_3154_, 0, v___x_3158_);
v___x_3160_ = v___x_3154_;
goto v_reusejp_3159_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v___x_3158_);
lean_ctor_set(v_reuseFailAlloc_3166_, 1, v_cursor_3152_);
v___x_3160_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3159_;
}
v_reusejp_3159_:
{
lean_object* v___x_3162_; 
if (v_isShared_3150_ == 0)
{
lean_ctor_set_tag(v___x_3149_, 1);
lean_ctor_set(v___x_3149_, 2, v_content_3157_);
v___x_3162_ = v___x_3149_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v_level_3144_);
lean_ctor_set(v_reuseFailAlloc_3165_, 1, v_hashes_3145_);
lean_ctor_set(v_reuseFailAlloc_3165_, 2, v_content_3157_);
lean_ctor_set(v_reuseFailAlloc_3165_, 3, v_closeHashes_3147_);
v___x_3162_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3163_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3139_, v_zipper_3151_, v___x_3162_);
v___x_3164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3164_, 0, v___x_3163_);
lean_ctor_set(v___x_3164_, 1, v___x_3160_);
return v___x_3164_;
}
}
}
}
}
else
{
lean_object* v___x_3169_; lean_object* v___x_3170_; 
lean_dec(v___x_3142_);
v___x_3169_ = lean_box(0);
v___x_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3169_);
lean_ctor_set(v___x_3170_, 1, v_a_3141_);
return v___x_3170_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading___boxed(lean_object* v_s_3171_, lean_object* v_line_3172_, lean_object* v_a_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryAtxHeading(v_s_3171_, v_line_3172_, v_a_3173_);
lean_dec_ref(v_s_3171_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener(lean_object* v_s_3177_, lean_object* v_line_3178_, lean_object* v_a_3179_){
_start:
{
lean_object* v___x_3180_; 
v___x_3180_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3177_, v_line_3178_);
if (lean_obj_tag(v___x_3180_) == 1)
{
lean_object* v_val_3181_; lean_object* v_fst_3182_; lean_object* v_snd_3183_; lean_object* v___x_3185_; uint8_t v_isShared_3186_; uint8_t v_isSharedCheck_3203_; 
v_val_3181_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_val_3181_);
lean_dec_ref_known(v___x_3180_, 1);
v_fst_3182_ = lean_ctor_get(v_val_3181_, 0);
v_snd_3183_ = lean_ctor_get(v_val_3181_, 1);
v_isSharedCheck_3203_ = !lean_is_exclusive(v_val_3181_);
if (v_isSharedCheck_3203_ == 0)
{
v___x_3185_ = v_val_3181_;
v_isShared_3186_ = v_isSharedCheck_3203_;
goto v_resetjp_3184_;
}
else
{
lean_inc(v_snd_3183_);
lean_inc(v_fst_3182_);
lean_dec(v_val_3181_);
v___x_3185_ = lean_box(0);
v_isShared_3186_ = v_isSharedCheck_3203_;
goto v_resetjp_3184_;
}
v_resetjp_3184_:
{
lean_object* v_zipper_3187_; lean_object* v_cursor_3188_; lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3202_; 
v_zipper_3187_ = lean_ctor_get(v_a_3179_, 0);
v_cursor_3188_ = lean_ctor_get(v_a_3179_, 1);
v_isSharedCheck_3202_ = !lean_is_exclusive(v_a_3179_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3190_ = v_a_3179_;
v_isShared_3191_ = v_isSharedCheck_3202_;
goto v_resetjp_3189_;
}
else
{
lean_inc(v_cursor_3188_);
lean_inc(v_zipper_3187_);
lean_dec(v_a_3179_);
v___x_3190_ = lean_box(0);
v_isShared_3191_ = v_isSharedCheck_3202_;
goto v_resetjp_3189_;
}
v_resetjp_3189_:
{
lean_object* v___x_3192_; lean_object* v___x_3194_; 
v___x_3192_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3191_ == 0)
{
lean_ctor_set(v___x_3190_, 0, v___x_3192_);
v___x_3194_ = v___x_3190_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3192_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_cursor_3188_);
v___x_3194_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3199_; 
v___x_3195_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3196_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3196_, 0, v_fst_3182_);
lean_ctor_set(v___x_3196_, 1, v_snd_3183_);
lean_ctor_set(v___x_3196_, 2, v___x_3195_);
v___x_3197_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3177_, v_zipper_3187_, v___x_3196_);
if (v_isShared_3186_ == 0)
{
lean_ctor_set_tag(v___x_3185_, 1);
lean_ctor_set(v___x_3185_, 1, v___x_3194_);
lean_ctor_set(v___x_3185_, 0, v___x_3197_);
v___x_3199_ = v___x_3185_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v___x_3197_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v___x_3194_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
}
}
else
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
lean_dec(v___x_3180_);
v___x_3204_ = lean_box(0);
v___x_3205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
lean_ctor_set(v___x_3205_, 1, v_a_3179_);
return v___x_3205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___boxed(lean_object* v_s_3206_, lean_object* v_line_3207_, lean_object* v_a_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener(v_s_3206_, v_line_3207_, v_a_3208_);
lean_dec_ref(v_s_3206_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener(lean_object* v_s_3210_, lean_object* v_line_3211_, lean_object* v_a_3212_){
_start:
{
lean_object* v___x_3213_; 
v___x_3213_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3210_, v_line_3211_);
if (lean_obj_tag(v___x_3213_) == 1)
{
lean_object* v_val_3214_; lean_object* v___x_3216_; uint8_t v_isShared_3217_; uint8_t v_isSharedCheck_3267_; 
v_val_3214_ = lean_ctor_get(v___x_3213_, 0);
v_isSharedCheck_3267_ = !lean_is_exclusive(v___x_3213_);
if (v_isSharedCheck_3267_ == 0)
{
v___x_3216_ = v___x_3213_;
v_isShared_3217_ = v_isSharedCheck_3267_;
goto v_resetjp_3215_;
}
else
{
lean_inc(v_val_3214_);
lean_dec(v___x_3213_);
v___x_3216_ = lean_box(0);
v_isShared_3217_ = v_isSharedCheck_3267_;
goto v_resetjp_3215_;
}
v_resetjp_3215_:
{
lean_object* v_zipper_3218_; lean_object* v_cursor_3219_; lean_object* v___y_3221_; lean_object* v_openLeaf_x3f_3261_; 
v_zipper_3218_ = lean_ctor_get(v_a_3212_, 0);
v_cursor_3219_ = lean_ctor_get(v_a_3212_, 1);
v_openLeaf_x3f_3261_ = lean_ctor_get(v_zipper_3218_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3261_) == 1)
{
lean_object* v_val_3262_; 
v_val_3262_ = lean_ctor_get(v_openLeaf_x3f_3261_, 0);
if (lean_obj_tag(v_val_3262_) == 0)
{
uint8_t v___x_3263_; uint8_t v___x_3264_; 
v___x_3263_ = lean_unbox(v_val_3214_);
v___x_3264_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3263_);
if (v___x_3264_ == 0)
{
lean_object* v___x_3265_; lean_object* v___x_3266_; 
lean_del_object(v___x_3216_);
lean_dec(v_val_3214_);
v___x_3265_ = lean_box(0);
v___x_3266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
lean_ctor_set(v___x_3266_, 1, v_a_3212_);
return v___x_3266_;
}
else
{
lean_inc_ref(v_cursor_3219_);
v___y_3221_ = v_a_3212_;
goto v___jp_3220_;
}
}
else
{
lean_inc_ref(v_cursor_3219_);
v___y_3221_ = v_a_3212_;
goto v___jp_3220_;
}
}
else
{
lean_inc_ref(v_cursor_3219_);
v___y_3221_ = v_a_3212_;
goto v___jp_3220_;
}
v___jp_3220_:
{
lean_object* v___x_3222_; lean_object* v_source_3223_; uint8_t v___x_3224_; uint8_t v___x_3225_; 
v___x_3222_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3210_, v_cursor_3219_);
v_source_3223_ = lean_ctor_get(v___x_3222_, 0);
v___x_3224_ = lean_unbox(v_val_3214_);
v___x_3225_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3210_, v___x_3224_, v_source_3223_);
if (v___x_3225_ == 0)
{
lean_object* v_zipper_3226_; lean_object* v_cursor_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3242_; 
lean_del_object(v___x_3216_);
v_zipper_3226_ = lean_ctor_get(v___y_3221_, 0);
v_cursor_3227_ = lean_ctor_get(v___y_3221_, 1);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___y_3221_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3229_ = v___y_3221_;
v_isShared_3230_ = v_isSharedCheck_3242_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_cursor_3227_);
lean_inc(v_zipper_3226_);
lean_dec(v___y_3221_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3242_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v___x_3231_; lean_object* v___x_3233_; 
v___x_3231_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3230_ == 0)
{
lean_ctor_set(v___x_3229_, 0, v___x_3231_);
v___x_3233_ = v___x_3229_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v___x_3231_);
lean_ctor_set(v_reuseFailAlloc_3241_, 1, v_cursor_3227_);
v___x_3233_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3232_;
}
v_reusejp_3232_:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; uint8_t v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3234_ = lean_unsigned_to_nat(1u);
v___x_3235_ = lean_mk_empty_array_with_capacity(v___x_3234_);
v___x_3236_ = lean_array_push(v___x_3235_, v___x_3222_);
v___x_3237_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
v___x_3238_ = lean_unbox(v_val_3214_);
lean_dec(v_val_3214_);
lean_ctor_set_uint8(v___x_3237_, sizeof(void*)*1, v___x_3238_);
v___x_3239_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3210_, v_zipper_3226_, v___x_3237_);
v___x_3240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3239_);
lean_ctor_set(v___x_3240_, 1, v___x_3233_);
return v___x_3240_;
}
}
}
else
{
lean_object* v_zipper_3243_; lean_object* v_cursor_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3260_; 
lean_dec(v_val_3214_);
v_zipper_3243_ = lean_ctor_get(v___y_3221_, 0);
v_cursor_3244_ = lean_ctor_get(v___y_3221_, 1);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___y_3221_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3246_ = v___y_3221_;
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_cursor_3244_);
lean_inc(v_zipper_3243_);
lean_dec(v___y_3221_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3248_; lean_object* v___x_3250_; 
v___x_3248_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v___x_3248_);
v___x_3250_ = v___x_3246_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3248_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_cursor_3244_);
v___x_3250_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3255_; 
v___x_3251_ = lean_unsigned_to_nat(1u);
v___x_3252_ = lean_mk_empty_array_with_capacity(v___x_3251_);
v___x_3253_ = lean_array_push(v___x_3252_, v___x_3222_);
if (v_isShared_3217_ == 0)
{
lean_ctor_set_tag(v___x_3216_, 5);
lean_ctor_set(v___x_3216_, 0, v___x_3253_);
v___x_3255_ = v___x_3216_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3253_);
v___x_3255_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; lean_object* v___x_3257_; 
v___x_3256_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3210_, v_zipper_3243_, v___x_3255_);
v___x_3257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3256_);
lean_ctor_set(v___x_3257_, 1, v___x_3250_);
return v___x_3257_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3268_; lean_object* v___x_3269_; 
lean_dec(v___x_3213_);
v___x_3268_ = lean_box(0);
v___x_3269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3268_);
lean_ctor_set(v___x_3269_, 1, v_a_3212_);
return v___x_3269_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener___boxed(lean_object* v_s_3270_, lean_object* v_line_3271_, lean_object* v_a_3272_){
_start:
{
lean_object* v_res_3273_; 
v_res_3273_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryHtmlBlockOpener(v_s_3270_, v_line_3271_, v_a_3272_);
lean_dec_ref(v_s_3270_);
return v_res_3273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener(lean_object* v_s_3274_, lean_object* v_line_3275_, lean_object* v_a_3276_){
_start:
{
lean_object* v_indent_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3308_; 
v_indent_3280_ = lean_ctor_get(v_line_3275_, 1);
v_isSharedCheck_3308_ = !lean_is_exclusive(v_line_3275_);
if (v_isSharedCheck_3308_ == 0)
{
lean_object* v_unused_3309_; 
v_unused_3309_ = lean_ctor_get(v_line_3275_, 0);
lean_dec(v_unused_3309_);
v___x_3282_ = v_line_3275_;
v_isShared_3283_ = v_isSharedCheck_3308_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_indent_3280_);
lean_dec(v_line_3275_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3308_;
goto v_resetjp_3281_;
}
v___jp_3277_:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3278_ = lean_box(0);
v___x_3279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3279_, 0, v___x_3278_);
lean_ctor_set(v___x_3279_, 1, v_a_3276_);
return v___x_3279_;
}
v_resetjp_3281_:
{
lean_object* v___x_3284_; uint8_t v___x_3285_; 
v___x_3284_ = lean_unsigned_to_nat(4u);
v___x_3285_ = lean_nat_dec_le(v___x_3284_, v_indent_3280_);
lean_dec(v_indent_3280_);
if (v___x_3285_ == 0)
{
lean_del_object(v___x_3282_);
goto v___jp_3277_;
}
else
{
lean_object* v_zipper_3286_; lean_object* v_openLeaf_x3f_3287_; 
v_zipper_3286_ = lean_ctor_get(v_a_3276_, 0);
v_openLeaf_x3f_3287_ = lean_ctor_get(v_zipper_3286_, 2);
if (!lean_is_scalar(v_openLeaf_x3f_3287_))
{
lean_del_object(v___x_3282_);
goto v___jp_3277_;
}
else
{
lean_object* v_cursor_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3306_; 
lean_inc_ref(v_zipper_3286_);
v_cursor_3288_ = lean_ctor_get(v_a_3276_, 1);
v_isSharedCheck_3306_ = !lean_is_exclusive(v_a_3276_);
if (v_isSharedCheck_3306_ == 0)
{
lean_object* v_unused_3307_; 
v_unused_3307_ = lean_ctor_get(v_a_3276_, 0);
lean_dec(v_unused_3307_);
v___x_3290_ = v_a_3276_;
v_isShared_3291_ = v_isSharedCheck_3306_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_cursor_3288_);
lean_dec(v_a_3276_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3306_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
lean_object* v___x_3292_; lean_object* v___x_3294_; 
v___x_3292_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_3288_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 0, v___x_3292_);
v___x_3294_ = v___x_3290_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v___x_3292_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v_cursor_3288_);
v___x_3294_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3301_; 
v___x_3295_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3274_, v_cursor_3288_);
v___x_3296_ = lean_unsigned_to_nat(1u);
v___x_3297_ = lean_mk_empty_array_with_capacity(v___x_3296_);
v___x_3298_ = lean_array_push(v___x_3297_, v___x_3295_);
v___x_3299_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3283_ == 0)
{
lean_ctor_set_tag(v___x_3282_, 2);
lean_ctor_set(v___x_3282_, 1, v___x_3299_);
lean_ctor_set(v___x_3282_, 0, v___x_3298_);
v___x_3301_ = v___x_3282_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3304_; 
v_reuseFailAlloc_3304_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3304_, 0, v___x_3298_);
lean_ctor_set(v_reuseFailAlloc_3304_, 1, v___x_3299_);
v___x_3301_ = v_reuseFailAlloc_3304_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3302_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3274_, v_zipper_3286_, v___x_3301_);
v___x_3303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3303_, 0, v___x_3302_);
lean_ctor_set(v___x_3303_, 1, v___x_3294_);
return v___x_3303_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener___boxed(lean_object* v_s_3310_, lean_object* v_line_3311_, lean_object* v_a_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryIndentedCodeOpener(v_s_3310_, v_line_3311_, v_a_3312_);
lean_dec_ref(v_s_3310_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph(lean_object* v_s_3314_, lean_object* v_a_3315_){
_start:
{
lean_object* v_cursor_3316_; lean_object* v_zipper_3317_; lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3341_; 
v_cursor_3316_ = lean_ctor_get(v_a_3315_, 1);
v_zipper_3317_ = lean_ctor_get(v_a_3315_, 0);
v_isSharedCheck_3341_ = !lean_is_exclusive(v_a_3315_);
if (v_isSharedCheck_3341_ == 0)
{
v___x_3319_ = v_a_3315_;
v_isShared_3320_ = v_isSharedCheck_3341_;
goto v_resetjp_3318_;
}
else
{
lean_inc(v_cursor_3316_);
lean_inc(v_zipper_3317_);
lean_dec(v_a_3315_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3341_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v_pos_3321_; lean_object* v_stop_3322_; lean_object* v_openLeaf_x3f_3323_; lean_object* v___x_3324_; lean_object* v_zipper_3326_; lean_object* v_cursor_3327_; 
v_pos_3321_ = lean_ctor_get(v_cursor_3316_, 0);
v_stop_3322_ = lean_ctor_get(v_cursor_3316_, 1);
v_openLeaf_x3f_3323_ = lean_ctor_get(v_zipper_3317_, 2);
lean_inc(v_stop_3322_);
lean_inc(v_pos_3321_);
v___x_3324_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3321_, v_stop_3322_);
if (lean_obj_tag(v_openLeaf_x3f_3323_) == 1)
{
lean_object* v_val_3336_; 
v_val_3336_ = lean_ctor_get(v_openLeaf_x3f_3323_, 0);
if (lean_obj_tag(v_val_3336_) == 0)
{
lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
lean_del_object(v___x_3319_);
v___x_3337_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3338_, 0, v___x_3337_);
lean_ctor_set(v___x_3338_, 1, v_cursor_3316_);
v___x_3339_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3317_, v___x_3324_);
v___x_3340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3340_, 0, v___x_3339_);
lean_ctor_set(v___x_3340_, 1, v___x_3338_);
return v___x_3340_;
}
else
{
v_zipper_3326_ = v_zipper_3317_;
v_cursor_3327_ = v_cursor_3316_;
goto v___jp_3325_;
}
}
else
{
v_zipper_3326_ = v_zipper_3317_;
v_cursor_3327_ = v_cursor_3316_;
goto v___jp_3325_;
}
v___jp_3325_:
{
lean_object* v___x_3328_; lean_object* v___x_3330_; 
v___x_3328_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 1, v_cursor_3327_);
lean_ctor_set(v___x_3319_, 0, v___x_3328_);
v___x_3330_ = v___x_3319_;
goto v_reusejp_3329_;
}
else
{
lean_object* v_reuseFailAlloc_3335_; 
v_reuseFailAlloc_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3335_, 0, v___x_3328_);
lean_ctor_set(v_reuseFailAlloc_3335_, 1, v_cursor_3327_);
v___x_3330_ = v_reuseFailAlloc_3335_;
goto v_reusejp_3329_;
}
v_reusejp_3329_:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; 
v___x_3331_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_3324_);
v___x_3332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3332_, 0, v___x_3331_);
v___x_3333_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3314_, v_zipper_3326_, v___x_3332_);
v___x_3334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3334_, 0, v___x_3333_);
lean_ctor_set(v___x_3334_, 1, v___x_3330_);
return v___x_3334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph___boxed(lean_object* v_s_3342_, lean_object* v_a_3343_){
_start:
{
lean_object* v_res_3344_; 
v_res_3344_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_emitParagraph(v_s_3342_, v_a_3343_);
lean_dec_ref(v_s_3342_);
return v_res_3344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock(lean_object* v_s_3345_, uint8_t v_openedListItemThisLine_3346_, lean_object* v_line_3347_, lean_object* v_a_3348_){
_start:
{
lean_object* v___y_3350_; lean_object* v_zipper_3351_; lean_object* v_cursor_3352_; lean_object* v_zipper_3360_; lean_object* v_cursor_3361_; lean_object* v___y_3372_; lean_object* v_after_3428_; lean_object* v_indent_3429_; lean_object* v_pos_3430_; lean_object* v_stop_3431_; lean_object* v___y_3433_; lean_object* v___y_3434_; uint8_t v___x_3473_; 
v_after_3428_ = lean_ctor_get(v_line_3347_, 0);
v_indent_3429_ = lean_ctor_get(v_line_3347_, 1);
v_pos_3430_ = lean_ctor_get(v_after_3428_, 0);
v_stop_3431_ = lean_ctor_get(v_after_3428_, 1);
v___x_3473_ = lean_nat_dec_lt(v_pos_3430_, v_stop_3431_);
if (v___x_3473_ == 0)
{
lean_dec_ref(v_line_3347_);
goto v___jp_3438_;
}
else
{
lean_object* v_str_3474_; lean_object* v_startInclusive_3475_; lean_object* v_endExclusive_3476_; lean_object* v___x_3477_; uint8_t v_decide_3478_; 
v_str_3474_ = lean_ctor_get(v_s_3345_, 0);
v_startInclusive_3475_ = lean_ctor_get(v_s_3345_, 1);
v_endExclusive_3476_ = lean_ctor_get(v_s_3345_, 2);
v___x_3477_ = lean_nat_sub(v_endExclusive_3476_, v_startInclusive_3475_);
v_decide_3478_ = lean_nat_dec_eq(v_pos_3430_, v___x_3477_);
lean_dec(v___x_3477_);
if (v_decide_3478_ == 0)
{
lean_object* v___x_3479_; uint8_t v___x_3480_; 
v___x_3479_ = lean_unsigned_to_nat(4u);
v___x_3480_ = lean_nat_dec_le(v___x_3479_, v_indent_3429_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3481_; uint32_t v___x_3482_; uint32_t v___x_3483_; uint8_t v___x_3484_; 
v___x_3481_ = lean_nat_add(v_startInclusive_3475_, v_pos_3430_);
v___x_3482_ = lean_string_utf8_get_fast(v_str_3474_, v___x_3481_);
lean_dec(v___x_3481_);
v___x_3483_ = 35;
v___x_3484_ = lean_uint32_dec_eq(v___x_3482_, v___x_3483_);
if (v___x_3484_ == 0)
{
uint32_t v___x_3485_; uint8_t v___x_3486_; 
v___x_3485_ = 96;
v___x_3486_ = lean_uint32_dec_eq(v___x_3482_, v___x_3485_);
if (v___x_3486_ == 0)
{
uint32_t v___x_3487_; uint8_t v___x_3488_; 
v___x_3487_ = 126;
v___x_3488_ = lean_uint32_dec_eq(v___x_3482_, v___x_3487_);
if (v___x_3488_ == 0)
{
uint32_t v___x_3489_; uint8_t v___x_3490_; 
v___x_3489_ = 60;
v___x_3490_ = lean_uint32_dec_eq(v___x_3482_, v___x_3489_);
if (v___x_3490_ == 0)
{
uint32_t v___x_3491_; uint8_t v___x_3492_; 
v___x_3491_ = 42;
v___x_3492_ = lean_uint32_dec_eq(v___x_3482_, v___x_3491_);
if (v___x_3492_ == 0)
{
uint32_t v___x_3493_; uint8_t v___x_3494_; 
v___x_3493_ = 45;
v___x_3494_ = lean_uint32_dec_eq(v___x_3482_, v___x_3493_);
if (v___x_3494_ == 0)
{
uint32_t v___x_3495_; uint8_t v___x_3496_; 
v___x_3495_ = 95;
v___x_3496_ = lean_uint32_dec_eq(v___x_3482_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_dec_ref(v_line_3347_);
v___y_3372_ = v_a_3348_;
goto v___jp_3371_;
}
else
{
goto v___jp_3400_;
}
}
else
{
goto v___jp_3400_;
}
}
else
{
goto v___jp_3400_;
}
}
else
{
lean_object* v___x_3497_; 
v___x_3497_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3345_, v_line_3347_);
if (lean_obj_tag(v___x_3497_) == 1)
{
lean_object* v_val_3498_; lean_object* v___x_3500_; uint8_t v_isShared_3501_; uint8_t v_isSharedCheck_3549_; 
v_val_3498_ = lean_ctor_get(v___x_3497_, 0);
v_isSharedCheck_3549_ = !lean_is_exclusive(v___x_3497_);
if (v_isSharedCheck_3549_ == 0)
{
v___x_3500_ = v___x_3497_;
v_isShared_3501_ = v_isSharedCheck_3549_;
goto v_resetjp_3499_;
}
else
{
lean_inc(v_val_3498_);
lean_dec(v___x_3497_);
v___x_3500_ = lean_box(0);
v_isShared_3501_ = v_isSharedCheck_3549_;
goto v_resetjp_3499_;
}
v_resetjp_3499_:
{
lean_object* v_zipper_3502_; lean_object* v_cursor_3503_; lean_object* v___y_3505_; lean_object* v_openLeaf_x3f_3545_; 
v_zipper_3502_ = lean_ctor_get(v_a_3348_, 0);
v_cursor_3503_ = lean_ctor_get(v_a_3348_, 1);
lean_inc_ref(v_cursor_3503_);
v_openLeaf_x3f_3545_ = lean_ctor_get(v_zipper_3502_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3545_) == 1)
{
lean_object* v_val_3546_; 
v_val_3546_ = lean_ctor_get(v_openLeaf_x3f_3545_, 0);
if (lean_obj_tag(v_val_3546_) == 0)
{
uint8_t v___x_3547_; uint8_t v___x_3548_; 
v___x_3547_ = lean_unbox(v_val_3498_);
v___x_3548_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3547_);
if (v___x_3548_ == 0)
{
lean_inc_ref(v_zipper_3502_);
lean_del_object(v___x_3500_);
lean_dec(v_val_3498_);
lean_dec_ref(v_a_3348_);
v_zipper_3360_ = v_zipper_3502_;
v_cursor_3361_ = v_cursor_3503_;
goto v___jp_3359_;
}
else
{
v___y_3505_ = v_a_3348_;
goto v___jp_3504_;
}
}
else
{
v___y_3505_ = v_a_3348_;
goto v___jp_3504_;
}
}
else
{
v___y_3505_ = v_a_3348_;
goto v___jp_3504_;
}
v___jp_3504_:
{
lean_object* v___x_3506_; lean_object* v_source_3507_; uint8_t v___x_3508_; uint8_t v___x_3509_; 
v___x_3506_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3345_, v_cursor_3503_);
v_source_3507_ = lean_ctor_get(v___x_3506_, 0);
v___x_3508_ = lean_unbox(v_val_3498_);
v___x_3509_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3345_, v___x_3508_, v_source_3507_);
if (v___x_3509_ == 0)
{
lean_object* v_zipper_3510_; lean_object* v_cursor_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3526_; 
lean_del_object(v___x_3500_);
v_zipper_3510_ = lean_ctor_get(v___y_3505_, 0);
v_cursor_3511_ = lean_ctor_get(v___y_3505_, 1);
v_isSharedCheck_3526_ = !lean_is_exclusive(v___y_3505_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3513_ = v___y_3505_;
v_isShared_3514_ = v_isSharedCheck_3526_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_cursor_3511_);
lean_inc(v_zipper_3510_);
lean_dec(v___y_3505_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3526_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v___x_3515_; lean_object* v___x_3517_; 
v___x_3515_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 0, v___x_3515_);
v___x_3517_ = v___x_3513_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v___x_3515_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v_cursor_3511_);
v___x_3517_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; uint8_t v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; 
v___x_3518_ = lean_unsigned_to_nat(1u);
v___x_3519_ = lean_mk_empty_array_with_capacity(v___x_3518_);
v___x_3520_ = lean_array_push(v___x_3519_, v___x_3506_);
v___x_3521_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3521_, 0, v___x_3520_);
v___x_3522_ = lean_unbox(v_val_3498_);
lean_dec(v_val_3498_);
lean_ctor_set_uint8(v___x_3521_, sizeof(void*)*1, v___x_3522_);
v___x_3523_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3345_, v_zipper_3510_, v___x_3521_);
v___x_3524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3524_, 0, v___x_3523_);
lean_ctor_set(v___x_3524_, 1, v___x_3517_);
return v___x_3524_;
}
}
}
else
{
lean_object* v_zipper_3527_; lean_object* v_cursor_3528_; lean_object* v___x_3530_; uint8_t v_isShared_3531_; uint8_t v_isSharedCheck_3544_; 
lean_dec(v_val_3498_);
v_zipper_3527_ = lean_ctor_get(v___y_3505_, 0);
v_cursor_3528_ = lean_ctor_get(v___y_3505_, 1);
v_isSharedCheck_3544_ = !lean_is_exclusive(v___y_3505_);
if (v_isSharedCheck_3544_ == 0)
{
v___x_3530_ = v___y_3505_;
v_isShared_3531_ = v_isSharedCheck_3544_;
goto v_resetjp_3529_;
}
else
{
lean_inc(v_cursor_3528_);
lean_inc(v_zipper_3527_);
lean_dec(v___y_3505_);
v___x_3530_ = lean_box(0);
v_isShared_3531_ = v_isSharedCheck_3544_;
goto v_resetjp_3529_;
}
v_resetjp_3529_:
{
lean_object* v___x_3532_; lean_object* v___x_3534_; 
v___x_3532_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3531_ == 0)
{
lean_ctor_set(v___x_3530_, 0, v___x_3532_);
v___x_3534_ = v___x_3530_;
goto v_reusejp_3533_;
}
else
{
lean_object* v_reuseFailAlloc_3543_; 
v_reuseFailAlloc_3543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3543_, 0, v___x_3532_);
lean_ctor_set(v_reuseFailAlloc_3543_, 1, v_cursor_3528_);
v___x_3534_ = v_reuseFailAlloc_3543_;
goto v_reusejp_3533_;
}
v_reusejp_3533_:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3539_; 
v___x_3535_ = lean_unsigned_to_nat(1u);
v___x_3536_ = lean_mk_empty_array_with_capacity(v___x_3535_);
v___x_3537_ = lean_array_push(v___x_3536_, v___x_3506_);
if (v_isShared_3501_ == 0)
{
lean_ctor_set_tag(v___x_3500_, 5);
lean_ctor_set(v___x_3500_, 0, v___x_3537_);
v___x_3539_ = v___x_3500_;
goto v_reusejp_3538_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3537_);
v___x_3539_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3538_;
}
v_reusejp_3538_:
{
lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3540_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3345_, v_zipper_3527_, v___x_3539_);
v___x_3541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3541_, 0, v___x_3540_);
lean_ctor_set(v___x_3541_, 1, v___x_3534_);
return v___x_3541_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_3497_);
v___y_3372_ = v_a_3348_;
goto v___jp_3371_;
}
}
}
else
{
goto v___jp_3375_;
}
}
else
{
goto v___jp_3375_;
}
}
else
{
lean_object* v___x_3550_; 
v___x_3550_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3345_, v_line_3347_);
if (lean_obj_tag(v___x_3550_) == 1)
{
lean_object* v_val_3551_; lean_object* v_level_3552_; lean_object* v_hashes_3553_; lean_object* v_content_3554_; lean_object* v_closeHashes_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3576_; 
v_val_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc(v_val_3551_);
lean_dec_ref_known(v___x_3550_, 1);
v_level_3552_ = lean_ctor_get(v_val_3551_, 0);
v_hashes_3553_ = lean_ctor_get(v_val_3551_, 1);
v_content_3554_ = lean_ctor_get(v_val_3551_, 2);
v_closeHashes_3555_ = lean_ctor_get(v_val_3551_, 3);
v_isSharedCheck_3576_ = !lean_is_exclusive(v_val_3551_);
if (v_isSharedCheck_3576_ == 0)
{
v___x_3557_ = v_val_3551_;
v_isShared_3558_ = v_isSharedCheck_3576_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_closeHashes_3555_);
lean_inc(v_content_3554_);
lean_inc(v_hashes_3553_);
lean_inc(v_level_3552_);
lean_dec(v_val_3551_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3576_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v_zipper_3559_; lean_object* v_cursor_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3575_; 
v_zipper_3559_ = lean_ctor_get(v_a_3348_, 0);
v_cursor_3560_ = lean_ctor_get(v_a_3348_, 1);
v_isSharedCheck_3575_ = !lean_is_exclusive(v_a_3348_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3562_ = v_a_3348_;
v_isShared_3563_ = v_isSharedCheck_3575_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_cursor_3560_);
lean_inc(v_zipper_3559_);
lean_dec(v_a_3348_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3575_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v___x_3564_; lean_object* v_content_3565_; lean_object* v___x_3566_; lean_object* v___x_3568_; 
v___x_3564_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3554_);
v_content_3565_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3345_, v___x_3564_);
v___x_3566_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3563_ == 0)
{
lean_ctor_set(v___x_3562_, 0, v___x_3566_);
v___x_3568_ = v___x_3562_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v___x_3566_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v_cursor_3560_);
v___x_3568_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
lean_object* v___x_3570_; 
if (v_isShared_3558_ == 0)
{
lean_ctor_set_tag(v___x_3557_, 1);
lean_ctor_set(v___x_3557_, 2, v_content_3565_);
v___x_3570_ = v___x_3557_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v_level_3552_);
lean_ctor_set(v_reuseFailAlloc_3573_, 1, v_hashes_3553_);
lean_ctor_set(v_reuseFailAlloc_3573_, 2, v_content_3565_);
lean_ctor_set(v_reuseFailAlloc_3573_, 3, v_closeHashes_3555_);
v___x_3570_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3571_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3345_, v_zipper_3559_, v___x_3570_);
v___x_3572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3572_, 0, v___x_3571_);
lean_ctor_set(v___x_3572_, 1, v___x_3568_);
return v___x_3572_;
}
}
}
}
}
else
{
lean_dec(v___x_3550_);
v___y_3372_ = v_a_3348_;
goto v___jp_3371_;
}
}
}
else
{
lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3603_; 
v_isSharedCheck_3603_ = !lean_is_exclusive(v_line_3347_);
if (v_isSharedCheck_3603_ == 0)
{
lean_object* v_unused_3604_; lean_object* v_unused_3605_; 
v_unused_3604_ = lean_ctor_get(v_line_3347_, 1);
lean_dec(v_unused_3604_);
v_unused_3605_ = lean_ctor_get(v_line_3347_, 0);
lean_dec(v_unused_3605_);
v___x_3578_ = v_line_3347_;
v_isShared_3579_ = v_isSharedCheck_3603_;
goto v_resetjp_3577_;
}
else
{
lean_dec(v_line_3347_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3603_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v_zipper_3580_; lean_object* v_openLeaf_x3f_3581_; 
v_zipper_3580_ = lean_ctor_get(v_a_3348_, 0);
lean_inc_ref(v_zipper_3580_);
v_openLeaf_x3f_3581_ = lean_ctor_get(v_zipper_3580_, 2);
if (!lean_is_scalar(v_openLeaf_x3f_3581_))
{
lean_object* v_cursor_3602_; 
lean_del_object(v___x_3578_);
v_cursor_3602_ = lean_ctor_get(v_a_3348_, 1);
lean_inc_ref(v_cursor_3602_);
lean_dec_ref(v_a_3348_);
v_zipper_3360_ = v_zipper_3580_;
v_cursor_3361_ = v_cursor_3602_;
goto v___jp_3359_;
}
else
{
lean_object* v_cursor_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3600_; 
v_cursor_3582_ = lean_ctor_get(v_a_3348_, 1);
v_isSharedCheck_3600_ = !lean_is_exclusive(v_a_3348_);
if (v_isSharedCheck_3600_ == 0)
{
lean_object* v_unused_3601_; 
v_unused_3601_ = lean_ctor_get(v_a_3348_, 0);
lean_dec(v_unused_3601_);
v___x_3584_ = v_a_3348_;
v_isShared_3585_ = v_isSharedCheck_3600_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_cursor_3582_);
lean_dec(v_a_3348_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3600_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v___x_3586_; lean_object* v___x_3588_; 
v___x_3586_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
lean_inc_ref(v_cursor_3582_);
if (v_isShared_3585_ == 0)
{
lean_ctor_set(v___x_3584_, 0, v___x_3586_);
v___x_3588_ = v___x_3584_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3599_; 
v_reuseFailAlloc_3599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3599_, 0, v___x_3586_);
lean_ctor_set(v_reuseFailAlloc_3599_, 1, v_cursor_3582_);
v___x_3588_ = v_reuseFailAlloc_3599_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3595_; 
v___x_3589_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3345_, v_cursor_3582_);
v___x_3590_ = lean_unsigned_to_nat(1u);
v___x_3591_ = lean_mk_empty_array_with_capacity(v___x_3590_);
v___x_3592_ = lean_array_push(v___x_3591_, v___x_3589_);
v___x_3593_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3579_ == 0)
{
lean_ctor_set_tag(v___x_3578_, 2);
lean_ctor_set(v___x_3578_, 1, v___x_3593_);
lean_ctor_set(v___x_3578_, 0, v___x_3592_);
v___x_3595_ = v___x_3578_;
goto v_reusejp_3594_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v___x_3592_);
lean_ctor_set(v_reuseFailAlloc_3598_, 1, v___x_3593_);
v___x_3595_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3594_;
}
v_reusejp_3594_:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
v___x_3596_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3345_, v_zipper_3580_, v___x_3595_);
v___x_3597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3596_);
lean_ctor_set(v___x_3597_, 1, v___x_3588_);
return v___x_3597_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_line_3347_);
goto v___jp_3438_;
}
}
v___jp_3349_:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3353_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3354_, 0, v___x_3353_);
lean_ctor_set(v___x_3354_, 1, v_cursor_3352_);
v___x_3355_ = l_Lean_Markdown_Lines_singleton___redArg(v___y_3350_);
v___x_3356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3356_, 0, v___x_3355_);
v___x_3357_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3345_, v_zipper_3351_, v___x_3356_);
v___x_3358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
lean_ctor_set(v___x_3358_, 1, v___x_3354_);
return v___x_3358_;
}
v___jp_3359_:
{
lean_object* v_pos_3362_; lean_object* v_stop_3363_; lean_object* v_openLeaf_x3f_3364_; lean_object* v___x_3365_; 
v_pos_3362_ = lean_ctor_get(v_cursor_3361_, 0);
v_stop_3363_ = lean_ctor_get(v_cursor_3361_, 1);
v_openLeaf_x3f_3364_ = lean_ctor_get(v_zipper_3360_, 2);
lean_inc(v_stop_3363_);
lean_inc(v_pos_3362_);
v___x_3365_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3362_, v_stop_3363_);
if (lean_obj_tag(v_openLeaf_x3f_3364_) == 1)
{
lean_object* v_val_3366_; 
v_val_3366_ = lean_ctor_get(v_openLeaf_x3f_3364_, 0);
if (lean_obj_tag(v_val_3366_) == 0)
{
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3367_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_3368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3367_);
lean_ctor_set(v___x_3368_, 1, v_cursor_3361_);
v___x_3369_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3360_, v___x_3365_);
v___x_3370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3369_);
lean_ctor_set(v___x_3370_, 1, v___x_3368_);
return v___x_3370_;
}
else
{
v___y_3350_ = v___x_3365_;
v_zipper_3351_ = v_zipper_3360_;
v_cursor_3352_ = v_cursor_3361_;
goto v___jp_3349_;
}
}
else
{
v___y_3350_ = v___x_3365_;
v_zipper_3351_ = v_zipper_3360_;
v_cursor_3352_ = v_cursor_3361_;
goto v___jp_3349_;
}
}
v___jp_3371_:
{
lean_object* v_zipper_3373_; lean_object* v_cursor_3374_; 
v_zipper_3373_ = lean_ctor_get(v___y_3372_, 0);
lean_inc_ref(v_zipper_3373_);
v_cursor_3374_ = lean_ctor_get(v___y_3372_, 1);
lean_inc_ref(v_cursor_3374_);
lean_dec_ref(v___y_3372_);
v_zipper_3360_ = v_zipper_3373_;
v_cursor_3361_ = v_cursor_3374_;
goto v___jp_3359_;
}
v___jp_3375_:
{
lean_object* v___x_3376_; 
v___x_3376_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3345_, v_line_3347_);
if (lean_obj_tag(v___x_3376_) == 1)
{
lean_object* v_val_3377_; lean_object* v_fst_3378_; lean_object* v_snd_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3399_; 
v_val_3377_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_val_3377_);
lean_dec_ref_known(v___x_3376_, 1);
v_fst_3378_ = lean_ctor_get(v_val_3377_, 0);
v_snd_3379_ = lean_ctor_get(v_val_3377_, 1);
v_isSharedCheck_3399_ = !lean_is_exclusive(v_val_3377_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3381_ = v_val_3377_;
v_isShared_3382_ = v_isSharedCheck_3399_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_snd_3379_);
lean_inc(v_fst_3378_);
lean_dec(v_val_3377_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3399_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v_zipper_3383_; lean_object* v_cursor_3384_; lean_object* v___x_3386_; uint8_t v_isShared_3387_; uint8_t v_isSharedCheck_3398_; 
v_zipper_3383_ = lean_ctor_get(v_a_3348_, 0);
v_cursor_3384_ = lean_ctor_get(v_a_3348_, 1);
v_isSharedCheck_3398_ = !lean_is_exclusive(v_a_3348_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3386_ = v_a_3348_;
v_isShared_3387_ = v_isSharedCheck_3398_;
goto v_resetjp_3385_;
}
else
{
lean_inc(v_cursor_3384_);
lean_inc(v_zipper_3383_);
lean_dec(v_a_3348_);
v___x_3386_ = lean_box(0);
v_isShared_3387_ = v_isSharedCheck_3398_;
goto v_resetjp_3385_;
}
v_resetjp_3385_:
{
lean_object* v___x_3388_; lean_object* v___x_3390_; 
v___x_3388_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3387_ == 0)
{
lean_ctor_set(v___x_3386_, 0, v___x_3388_);
v___x_3390_ = v___x_3386_;
goto v_reusejp_3389_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v___x_3388_);
lean_ctor_set(v_reuseFailAlloc_3397_, 1, v_cursor_3384_);
v___x_3390_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3389_;
}
v_reusejp_3389_:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3395_; 
v___x_3391_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3392_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3392_, 0, v_fst_3378_);
lean_ctor_set(v___x_3392_, 1, v_snd_3379_);
lean_ctor_set(v___x_3392_, 2, v___x_3391_);
v___x_3393_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3345_, v_zipper_3383_, v___x_3392_);
if (v_isShared_3382_ == 0)
{
lean_ctor_set_tag(v___x_3381_, 1);
lean_ctor_set(v___x_3381_, 1, v___x_3390_);
lean_ctor_set(v___x_3381_, 0, v___x_3393_);
v___x_3395_ = v___x_3381_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v___x_3393_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v___x_3390_);
v___x_3395_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
return v___x_3395_;
}
}
}
}
}
else
{
lean_dec(v___x_3376_);
v___y_3372_ = v_a_3348_;
goto v___jp_3371_;
}
}
v___jp_3400_:
{
uint8_t v___x_3401_; 
v___x_3401_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_3345_, v_line_3347_);
if (v___x_3401_ == 0)
{
v___y_3372_ = v_a_3348_;
goto v___jp_3371_;
}
else
{
lean_object* v_zipper_3402_; lean_object* v_cursor_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3427_; 
v_zipper_3402_ = lean_ctor_get(v_a_3348_, 0);
v_cursor_3403_ = lean_ctor_get(v_a_3348_, 1);
v_isSharedCheck_3427_ = !lean_is_exclusive(v_a_3348_);
if (v_isSharedCheck_3427_ == 0)
{
v___x_3405_ = v_a_3348_;
v_isShared_3406_ = v_isSharedCheck_3427_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_cursor_3403_);
lean_inc(v_zipper_3402_);
lean_dec(v_a_3348_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3427_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v_after_3408_; lean_object* v___x_3410_; uint8_t v_isShared_3411_; uint8_t v_isSharedCheck_3425_; 
lean_inc_ref(v_cursor_3403_);
v___x_3407_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3345_, v_cursor_3403_);
v_after_3408_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3425_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3425_ == 0)
{
lean_object* v_unused_3426_; 
v_unused_3426_ = lean_ctor_get(v___x_3407_, 1);
lean_dec(v_unused_3426_);
v___x_3410_ = v___x_3407_;
v_isShared_3411_ = v_isSharedCheck_3425_;
goto v_resetjp_3409_;
}
else
{
lean_inc(v_after_3408_);
lean_dec(v___x_3407_);
v___x_3410_ = lean_box(0);
v_isShared_3411_ = v_isSharedCheck_3425_;
goto v_resetjp_3409_;
}
v_resetjp_3409_:
{
lean_object* v_pos_3412_; lean_object* v_stop_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3418_; 
v_pos_3412_ = lean_ctor_get(v_after_3408_, 0);
lean_inc(v_pos_3412_);
v_stop_3413_ = lean_ctor_get(v_after_3408_, 1);
lean_inc(v_stop_3413_);
lean_dec_ref(v_after_3408_);
v___x_3414_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3412_, v_stop_3413_);
v___x_3415_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3345_, v___x_3414_);
v___x_3416_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 0, v___x_3416_);
v___x_3418_ = v___x_3405_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v___x_3416_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_cursor_3403_);
v___x_3418_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3422_; 
v___x_3419_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3415_);
v___x_3420_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3345_, v_zipper_3402_, v___x_3419_);
if (v_isShared_3411_ == 0)
{
lean_ctor_set_tag(v___x_3410_, 1);
lean_ctor_set(v___x_3410_, 1, v___x_3418_);
lean_ctor_set(v___x_3410_, 0, v___x_3420_);
v___x_3422_ = v___x_3410_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v___x_3420_);
lean_ctor_set(v_reuseFailAlloc_3423_, 1, v___x_3418_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
}
}
v___jp_3432_:
{
lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3435_ = lean_box(0);
v___x_3436_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3346_, v_s_3345_, v___x_3435_, v___y_3433_);
v___x_3437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3436_);
lean_ctor_set(v___x_3437_, 1, v___y_3434_);
return v___x_3437_;
}
v___jp_3438_:
{
lean_object* v_zipper_3439_; lean_object* v_cursor_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3472_; 
v_zipper_3439_ = lean_ctor_get(v_a_3348_, 0);
v_cursor_3440_ = lean_ctor_get(v_a_3348_, 1);
v_isSharedCheck_3472_ = !lean_is_exclusive(v_a_3348_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3442_ = v_a_3348_;
v_isShared_3443_ = v_isSharedCheck_3472_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_cursor_3440_);
lean_inc(v_zipper_3439_);
lean_dec(v_a_3348_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3472_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3444_; lean_object* v___x_3446_; 
v___x_3444_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 0, v___x_3444_);
v___x_3446_ = v___x_3442_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3471_; 
v_reuseFailAlloc_3471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3471_, 0, v___x_3444_);
lean_ctor_set(v_reuseFailAlloc_3471_, 1, v_cursor_3440_);
v___x_3446_ = v_reuseFailAlloc_3471_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
lean_object* v_z_3447_; 
v_z_3447_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3345_, v_zipper_3439_);
if (v_openedListItemThisLine_3346_ == 0)
{
lean_object* v_spine_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; uint8_t v___x_3452_; 
v_spine_3448_ = lean_ctor_get(v_z_3447_, 1);
v___x_3449_ = lean_array_get_size(v_spine_3448_);
v___x_3450_ = lean_unsigned_to_nat(1u);
v___x_3451_ = lean_nat_sub(v___x_3449_, v___x_3450_);
v___x_3452_ = lean_nat_dec_lt(v___x_3451_, v___x_3449_);
if (v___x_3452_ == 0)
{
lean_dec(v___x_3451_);
v___y_3433_ = v_z_3447_;
v___y_3434_ = v___x_3446_;
goto v___jp_3432_;
}
else
{
lean_object* v___x_3453_; lean_object* v_container_3454_; 
v___x_3453_ = lean_array_fget(v_spine_3448_, v___x_3451_);
lean_dec(v___x_3451_);
v_container_3454_ = lean_ctor_get(v___x_3453_, 0);
if (lean_ptr_tag(v_container_3454_) == 1)
{
lean_object* v_children_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3466_; 
v_children_3455_ = lean_ctor_get(v___x_3453_, 1);
v_isSharedCheck_3466_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3466_ == 0)
{
lean_object* v_unused_3467_; 
v_unused_3467_ = lean_ctor_get(v___x_3453_, 0);
lean_dec(v_unused_3467_);
v___x_3457_ = v___x_3453_;
v_isShared_3458_ = v_isSharedCheck_3466_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_children_3455_);
lean_dec(v___x_3453_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3466_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
uint8_t v___x_3459_; 
v___x_3459_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3455_);
lean_dec_ref(v_children_3455_);
if (v___x_3459_ == 0)
{
lean_del_object(v___x_3457_);
v___y_3433_ = v_z_3447_;
v___y_3434_ = v___x_3446_;
goto v___jp_3432_;
}
else
{
lean_object* v_z_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3464_; 
v_z_3460_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3345_, v_z_3447_);
v___x_3461_ = lean_box(0);
v___x_3462_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3346_, v_s_3345_, v___x_3461_, v_z_3460_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set_tag(v___x_3457_, 1);
lean_ctor_set(v___x_3457_, 1, v___x_3446_);
lean_ctor_set(v___x_3457_, 0, v___x_3462_);
v___x_3464_ = v___x_3457_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3465_; 
v_reuseFailAlloc_3465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3465_, 0, v___x_3462_);
lean_ctor_set(v_reuseFailAlloc_3465_, 1, v___x_3446_);
v___x_3464_ = v_reuseFailAlloc_3465_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
return v___x_3464_;
}
}
}
}
else
{
lean_dec(v___x_3453_);
v___y_3433_ = v_z_3447_;
v___y_3434_ = v___x_3446_;
goto v___jp_3432_;
}
}
}
else
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; 
v___x_3468_ = lean_box(0);
v___x_3469_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_finishBlankLine___lam__0(v_openedListItemThisLine_3346_, v_s_3345_, v___x_3468_, v_z_3447_);
v___x_3470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3470_, 0, v___x_3469_);
lean_ctor_set(v___x_3470_, 1, v___x_3446_);
return v___x_3470_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock___boxed(lean_object* v_s_3606_, lean_object* v_openedListItemThisLine_3607_, lean_object* v_line_3608_, lean_object* v_a_3609_){
_start:
{
uint8_t v_openedListItemThisLine_boxed_3610_; lean_object* v_res_3611_; 
v_openedListItemThisLine_boxed_3610_ = lean_unbox(v_openedListItemThisLine_3607_);
v_res_3611_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openLeafBlock(v_s_3606_, v_openedListItemThisLine_boxed_3610_, v_line_3608_, v_a_3609_);
lean_dec_ref(v_s_3606_);
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(lean_object* v_s_3612_, lean_object* v_as_3613_, size_t v_i_3614_, size_t v_stop_3615_, lean_object* v_b_3616_){
_start:
{
uint8_t v___x_3617_; 
v___x_3617_ = lean_usize_dec_eq(v_i_3614_, v_stop_3615_);
if (v___x_3617_ == 0)
{
lean_object* v___x_3618_; lean_object* v___x_3619_; size_t v___x_3620_; size_t v___x_3621_; 
v___x_3618_ = lean_array_uget_borrowed(v_as_3613_, v_i_3614_);
lean_inc(v___x_3618_);
v___x_3619_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3612_, v_b_3616_, v___x_3618_);
v___x_3620_ = ((size_t)1ULL);
v___x_3621_ = lean_usize_add(v_i_3614_, v___x_3620_);
v_i_3614_ = v___x_3621_;
v_b_3616_ = v___x_3619_;
goto _start;
}
else
{
return v_b_3616_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0___boxed(lean_object* v_s_3623_, lean_object* v_as_3624_, lean_object* v_i_3625_, lean_object* v_stop_3626_, lean_object* v_b_3627_){
_start:
{
size_t v_i_boxed_3628_; size_t v_stop_boxed_3629_; lean_object* v_res_3630_; 
v_i_boxed_3628_ = lean_unbox_usize(v_i_3625_);
lean_dec(v_i_3625_);
v_stop_boxed_3629_ = lean_unbox_usize(v_stop_3626_);
lean_dec(v_stop_3626_);
v_res_3630_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(v_s_3623_, v_as_3624_, v_i_boxed_3628_, v_stop_boxed_3629_, v_b_3627_);
lean_dec_ref(v_as_3624_);
lean_dec_ref(v_s_3623_);
return v_res_3630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(lean_object* v_s_3631_, lean_object* v_z_3632_, lean_object* v_line_3633_){
_start:
{
lean_object* v___y_3635_; lean_object* v_zipper_3636_; lean_object* v_zipper_3641_; lean_object* v_cursor_3642_; lean_object* v___y_3650_; lean_object* v___y_3654_; lean_object* v___y_3655_; lean_object* v___y_3668_; lean_object* v___y_3669_; uint8_t v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3699_; uint8_t v___y_3700_; lean_object* v___y_3701_; lean_object* v_a_3718_; lean_object* v_cursor_3719_; lean_object* v_a_3808_; lean_object* v_zipper_3809_; lean_object* v_val_3810_; lean_object* v_cursor_3811_; lean_object* v_a_3835_; lean_object* v_zipper_3836_; lean_object* v_openLeaf_x3f_3837_; lean_object* v_cursor_3838_; lean_object* v_a_3841_; lean_object* v_zipper_3842_; lean_object* v_val_3843_; lean_object* v_cursor_3844_; lean_object* v_zipper_3866_; lean_object* v_cursor_3867_; lean_object* v_matched_3868_; lean_object* v_zipper_3887_; lean_object* v_spine_3888_; lean_object* v_openLeaf_x3f_3889_; lean_object* v_cursor_3890_; lean_object* v_matched_3891_; lean_object* v_startInclusive_3901_; lean_object* v_endExclusive_3902_; lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3971_; 
v_startInclusive_3901_ = lean_ctor_get(v_line_3633_, 0);
v_endExclusive_3902_ = lean_ctor_get(v_line_3633_, 1);
v_isSharedCheck_3971_ = !lean_is_exclusive(v_line_3633_);
if (v_isSharedCheck_3971_ == 0)
{
v___x_3904_ = v_line_3633_;
v_isShared_3905_ = v_isSharedCheck_3971_;
goto v_resetjp_3903_;
}
else
{
lean_inc(v_endExclusive_3902_);
lean_inc(v_startInclusive_3901_);
lean_dec(v_line_3633_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3971_;
goto v_resetjp_3903_;
}
v___jp_3634_:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3637_ = l_Lean_Markdown_Lines_singleton___redArg(v___y_3635_);
v___x_3638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
v___x_3639_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3631_, v_zipper_3636_, v___x_3638_);
return v___x_3639_;
}
v___jp_3640_:
{
lean_object* v_pos_3643_; lean_object* v_stop_3644_; lean_object* v_openLeaf_x3f_3645_; lean_object* v___x_3646_; 
v_pos_3643_ = lean_ctor_get(v_cursor_3642_, 0);
lean_inc(v_pos_3643_);
v_stop_3644_ = lean_ctor_get(v_cursor_3642_, 1);
lean_inc(v_stop_3644_);
lean_dec_ref(v_cursor_3642_);
v_openLeaf_x3f_3645_ = lean_ctor_get(v_zipper_3641_, 2);
v___x_3646_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3643_, v_stop_3644_);
if (lean_obj_tag(v_openLeaf_x3f_3645_) == 1)
{
lean_object* v_val_3647_; 
v_val_3647_ = lean_ctor_get(v_openLeaf_x3f_3645_, 0);
if (lean_obj_tag(v_val_3647_) == 0)
{
lean_object* v___x_3648_; 
v___x_3648_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3641_, v___x_3646_);
return v___x_3648_;
}
else
{
v___y_3635_ = v___x_3646_;
v_zipper_3636_ = v_zipper_3641_;
goto v___jp_3634_;
}
}
else
{
v___y_3635_ = v___x_3646_;
v_zipper_3636_ = v_zipper_3641_;
goto v___jp_3634_;
}
}
v___jp_3649_:
{
lean_object* v_zipper_3651_; lean_object* v_cursor_3652_; 
v_zipper_3651_ = lean_ctor_get(v___y_3650_, 0);
lean_inc_ref(v_zipper_3651_);
v_cursor_3652_ = lean_ctor_get(v___y_3650_, 1);
lean_inc_ref(v_cursor_3652_);
lean_dec_ref(v___y_3650_);
v_zipper_3641_ = v_zipper_3651_;
v_cursor_3642_ = v_cursor_3652_;
goto v___jp_3640_;
}
v___jp_3653_:
{
uint8_t v___x_3656_; 
v___x_3656_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isThematicBreak(v_s_3631_, v___y_3654_);
if (v___x_3656_ == 0)
{
v___y_3650_ = v___y_3655_;
goto v___jp_3649_;
}
else
{
lean_object* v_zipper_3657_; lean_object* v_cursor_3658_; lean_object* v___x_3659_; lean_object* v_after_3660_; lean_object* v_pos_3661_; lean_object* v_stop_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; 
v_zipper_3657_ = lean_ctor_get(v___y_3655_, 0);
lean_inc_ref(v_zipper_3657_);
v_cursor_3658_ = lean_ctor_get(v___y_3655_, 1);
lean_inc_ref(v_cursor_3658_);
lean_dec_ref(v___y_3655_);
v___x_3659_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3658_);
v_after_3660_ = lean_ctor_get(v___x_3659_, 0);
lean_inc_ref(v_after_3660_);
lean_dec_ref(v___x_3659_);
v_pos_3661_ = lean_ctor_get(v_after_3660_, 0);
lean_inc(v_pos_3661_);
v_stop_3662_ = lean_ctor_get(v_after_3660_, 1);
lean_inc(v_stop_3662_);
lean_dec_ref(v_after_3660_);
v___x_3663_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3661_, v_stop_3662_);
v___x_3664_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_trimTrailingWs(v_s_3631_, v___x_3663_);
v___x_3665_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
v___x_3666_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3631_, v_zipper_3657_, v___x_3665_);
return v___x_3666_;
}
}
v___jp_3667_:
{
lean_object* v___x_3670_; 
v___x_3670_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceOpen_x3f(v_s_3631_, v___y_3668_);
if (lean_obj_tag(v___x_3670_) == 1)
{
lean_object* v_val_3671_; lean_object* v_fst_3672_; lean_object* v_snd_3673_; lean_object* v_zipper_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; 
v_val_3671_ = lean_ctor_get(v___x_3670_, 0);
lean_inc(v_val_3671_);
lean_dec_ref_known(v___x_3670_, 1);
v_fst_3672_ = lean_ctor_get(v_val_3671_, 0);
lean_inc(v_fst_3672_);
v_snd_3673_ = lean_ctor_get(v_val_3671_, 1);
lean_inc(v_snd_3673_);
lean_dec(v_val_3671_);
v_zipper_3674_ = lean_ctor_get(v___y_3669_, 0);
lean_inc_ref(v_zipper_3674_);
lean_dec_ref(v___y_3669_);
v___x_3675_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
v___x_3676_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3676_, 0, v_fst_3672_);
lean_ctor_set(v___x_3676_, 1, v_snd_3673_);
lean_ctor_set(v___x_3676_, 2, v___x_3675_);
v___x_3677_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3631_, v_zipper_3674_, v___x_3676_);
return v___x_3677_;
}
else
{
lean_dec(v___x_3670_);
v___y_3650_ = v___y_3669_;
goto v___jp_3649_;
}
}
v___jp_3678_:
{
lean_object* v_zipper_3681_; lean_object* v_z_3682_; 
v_zipper_3681_ = lean_ctor_get(v___y_3680_, 0);
lean_inc_ref(v_zipper_3681_);
lean_dec_ref(v___y_3680_);
v_z_3682_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3631_, v_zipper_3681_);
if (v___y_3679_ == 0)
{
lean_object* v_spine_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; uint8_t v___x_3687_; 
v_spine_3683_ = lean_ctor_get(v_z_3682_, 1);
v___x_3684_ = lean_array_get_size(v_spine_3683_);
v___x_3685_ = lean_unsigned_to_nat(1u);
v___x_3686_ = lean_nat_sub(v___x_3684_, v___x_3685_);
v___x_3687_ = lean_nat_dec_lt(v___x_3686_, v___x_3684_);
if (v___x_3687_ == 0)
{
lean_object* v___x_3688_; 
lean_dec(v___x_3686_);
v___x_3688_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v_z_3682_);
return v___x_3688_;
}
else
{
lean_object* v___x_3689_; lean_object* v_container_3690_; 
v___x_3689_ = lean_array_fget_borrowed(v_spine_3683_, v___x_3686_);
lean_dec(v___x_3686_);
v_container_3690_ = lean_ctor_get(v___x_3689_, 0);
if (lean_ptr_tag(v_container_3690_) == 1)
{
lean_object* v_children_3691_; uint8_t v___x_3692_; 
v_children_3691_ = lean_ctor_get(v___x_3689_, 1);
v___x_3692_ = l_Lean_Markdown_Children_isEmpty___redArg(v_children_3691_);
if (v___x_3692_ == 0)
{
lean_object* v___x_3693_; 
v___x_3693_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v_z_3682_);
return v___x_3693_;
}
else
{
lean_object* v_z_3694_; lean_object* v___x_3695_; 
v_z_3694_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_3631_, v_z_3682_);
v___x_3695_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v_z_3694_);
return v___x_3695_;
}
}
else
{
lean_object* v___x_3696_; 
v___x_3696_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v_z_3682_);
return v___x_3696_;
}
}
}
else
{
lean_object* v___x_3697_; 
v___x_3697_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v_z_3682_);
return v___x_3697_;
}
}
v___jp_3698_:
{
lean_object* v___x_3702_; lean_object* v_source_3703_; uint8_t v___x_3704_; 
v___x_3702_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3631_, v___y_3699_);
v_source_3703_ = lean_ctor_get(v___x_3702_, 0);
v___x_3704_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3631_, v___y_3700_, v_source_3703_);
if (v___x_3704_ == 0)
{
lean_object* v_zipper_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v_zipper_3705_ = lean_ctor_get(v___y_3701_, 0);
lean_inc_ref(v_zipper_3705_);
lean_dec_ref(v___y_3701_);
v___x_3706_ = lean_unsigned_to_nat(1u);
v___x_3707_ = lean_mk_empty_array_with_capacity(v___x_3706_);
v___x_3708_ = lean_array_push(v___x_3707_, v___x_3702_);
v___x_3709_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_3709_, 0, v___x_3708_);
lean_ctor_set_uint8(v___x_3709_, sizeof(void*)*1, v___y_3700_);
v___x_3710_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3631_, v_zipper_3705_, v___x_3709_);
return v___x_3710_;
}
else
{
lean_object* v_zipper_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; 
v_zipper_3711_ = lean_ctor_get(v___y_3701_, 0);
lean_inc_ref(v_zipper_3711_);
lean_dec_ref(v___y_3701_);
v___x_3712_ = lean_unsigned_to_nat(1u);
v___x_3713_ = lean_mk_empty_array_with_capacity(v___x_3712_);
v___x_3714_ = lean_array_push(v___x_3713_, v___x_3702_);
v___x_3715_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
v___x_3716_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3631_, v_zipper_3711_, v___x_3715_);
return v___x_3716_;
}
}
v___jp_3717_:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; 
v___x_3720_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3719_);
v___x_3721_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_openContainerPrefixes(v_s_3631_, v___x_3720_, v_a_3718_);
if (lean_ptr_tag(v___x_3721_) == 0)
{
lean_object* v_a_3722_; lean_object* v_snd_3723_; lean_object* v_after_3724_; lean_object* v_a_3725_; lean_object* v_fst_3726_; lean_object* v_indent_3727_; lean_object* v_pos_3728_; lean_object* v_stop_3729_; uint8_t v___x_3730_; 
v_a_3722_ = lean_ctor_get(v___x_3721_, 0);
lean_inc(v_a_3722_);
v_snd_3723_ = lean_ctor_get(v_a_3722_, 1);
lean_inc(v_snd_3723_);
v_after_3724_ = lean_ctor_get(v_snd_3723_, 0);
v_a_3725_ = lean_ctor_get(v___x_3721_, 1);
lean_inc(v_a_3725_);
lean_dec_ref_known(v___x_3721_, 2);
v_fst_3726_ = lean_ctor_get(v_a_3722_, 0);
lean_inc(v_fst_3726_);
lean_dec(v_a_3722_);
v_indent_3727_ = lean_ctor_get(v_snd_3723_, 1);
v_pos_3728_ = lean_ctor_get(v_after_3724_, 0);
v_stop_3729_ = lean_ctor_get(v_after_3724_, 1);
v___x_3730_ = lean_nat_dec_lt(v_pos_3728_, v_stop_3729_);
if (v___x_3730_ == 0)
{
uint8_t v___x_3731_; 
lean_dec(v_snd_3723_);
v___x_3731_ = lean_unbox(v_fst_3726_);
lean_dec(v_fst_3726_);
v___y_3679_ = v___x_3731_;
v___y_3680_ = v_a_3725_;
goto v___jp_3678_;
}
else
{
lean_object* v_str_3732_; lean_object* v_startInclusive_3733_; lean_object* v_endExclusive_3734_; lean_object* v___x_3735_; uint8_t v_decide_3736_; 
v_str_3732_ = lean_ctor_get(v_s_3631_, 0);
v_startInclusive_3733_ = lean_ctor_get(v_s_3631_, 1);
v_endExclusive_3734_ = lean_ctor_get(v_s_3631_, 2);
v___x_3735_ = lean_nat_sub(v_endExclusive_3734_, v_startInclusive_3733_);
v_decide_3736_ = lean_nat_dec_eq(v_pos_3728_, v___x_3735_);
lean_dec(v___x_3735_);
if (v_decide_3736_ == 0)
{
lean_object* v___x_3737_; uint8_t v___x_3738_; 
lean_dec(v_fst_3726_);
v___x_3737_ = lean_unsigned_to_nat(4u);
v___x_3738_ = lean_nat_dec_le(v___x_3737_, v_indent_3727_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; uint32_t v___x_3740_; uint32_t v___x_3741_; uint8_t v___x_3742_; 
v___x_3739_ = lean_nat_add(v_startInclusive_3733_, v_pos_3728_);
v___x_3740_ = lean_string_utf8_get_fast(v_str_3732_, v___x_3739_);
lean_dec(v___x_3739_);
v___x_3741_ = 35;
v___x_3742_ = lean_uint32_dec_eq(v___x_3740_, v___x_3741_);
if (v___x_3742_ == 0)
{
uint32_t v___x_3743_; uint8_t v___x_3744_; 
v___x_3743_ = 96;
v___x_3744_ = lean_uint32_dec_eq(v___x_3740_, v___x_3743_);
if (v___x_3744_ == 0)
{
uint32_t v___x_3745_; uint8_t v___x_3746_; 
v___x_3745_ = 126;
v___x_3746_ = lean_uint32_dec_eq(v___x_3740_, v___x_3745_);
if (v___x_3746_ == 0)
{
uint32_t v___x_3747_; uint8_t v___x_3748_; 
v___x_3747_ = 60;
v___x_3748_ = lean_uint32_dec_eq(v___x_3740_, v___x_3747_);
if (v___x_3748_ == 0)
{
uint32_t v___x_3749_; uint8_t v___x_3750_; 
v___x_3749_ = 42;
v___x_3750_ = lean_uint32_dec_eq(v___x_3740_, v___x_3749_);
if (v___x_3750_ == 0)
{
uint32_t v___x_3751_; uint8_t v___x_3752_; 
v___x_3751_ = 45;
v___x_3752_ = lean_uint32_dec_eq(v___x_3740_, v___x_3751_);
if (v___x_3752_ == 0)
{
uint32_t v___x_3753_; uint8_t v___x_3754_; 
v___x_3753_ = 95;
v___x_3754_ = lean_uint32_dec_eq(v___x_3740_, v___x_3753_);
if (v___x_3754_ == 0)
{
lean_dec(v_snd_3723_);
v___y_3650_ = v_a_3725_;
goto v___jp_3649_;
}
else
{
v___y_3654_ = v_snd_3723_;
v___y_3655_ = v_a_3725_;
goto v___jp_3653_;
}
}
else
{
v___y_3654_ = v_snd_3723_;
v___y_3655_ = v_a_3725_;
goto v___jp_3653_;
}
}
else
{
v___y_3654_ = v_snd_3723_;
v___y_3655_ = v_a_3725_;
goto v___jp_3653_;
}
}
else
{
lean_object* v___x_3755_; 
v___x_3755_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseHtmlBlockStart_x3f(v_s_3631_, v_snd_3723_);
if (lean_obj_tag(v___x_3755_) == 1)
{
lean_object* v_zipper_3756_; lean_object* v_openLeaf_x3f_3757_; 
v_zipper_3756_ = lean_ctor_get(v_a_3725_, 0);
v_openLeaf_x3f_3757_ = lean_ctor_get(v_zipper_3756_, 2);
if (lean_obj_tag(v_openLeaf_x3f_3757_) == 1)
{
lean_object* v_val_3758_; 
v_val_3758_ = lean_ctor_get(v_openLeaf_x3f_3757_, 0);
if (lean_obj_tag(v_val_3758_) == 0)
{
lean_object* v_val_3759_; lean_object* v_cursor_3760_; uint8_t v___x_3761_; uint8_t v___x_3762_; 
v_val_3759_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_val_3759_);
lean_dec_ref_known(v___x_3755_, 1);
v_cursor_3760_ = lean_ctor_get(v_a_3725_, 1);
lean_inc_ref(v_cursor_3760_);
v___x_3761_ = lean_unbox(v_val_3759_);
v___x_3762_ = l_Lean_Markdown_HtmlBlockKind_interruptsParagraph(v___x_3761_);
if (v___x_3762_ == 0)
{
lean_inc_ref(v_zipper_3756_);
lean_dec(v_val_3759_);
lean_dec(v_a_3725_);
v_zipper_3641_ = v_zipper_3756_;
v_cursor_3642_ = v_cursor_3760_;
goto v___jp_3640_;
}
else
{
uint8_t v___x_3763_; 
v___x_3763_ = lean_unbox(v_val_3759_);
lean_dec(v_val_3759_);
v___y_3699_ = v_cursor_3760_;
v___y_3700_ = v___x_3763_;
v___y_3701_ = v_a_3725_;
goto v___jp_3698_;
}
}
else
{
lean_object* v_val_3764_; lean_object* v_cursor_3765_; uint8_t v___x_3766_; 
v_val_3764_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_val_3764_);
lean_dec_ref_known(v___x_3755_, 1);
v_cursor_3765_ = lean_ctor_get(v_a_3725_, 1);
lean_inc_ref(v_cursor_3765_);
v___x_3766_ = lean_unbox(v_val_3764_);
lean_dec(v_val_3764_);
v___y_3699_ = v_cursor_3765_;
v___y_3700_ = v___x_3766_;
v___y_3701_ = v_a_3725_;
goto v___jp_3698_;
}
}
else
{
lean_object* v_val_3767_; lean_object* v_cursor_3768_; uint8_t v___x_3769_; 
v_val_3767_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_val_3767_);
lean_dec_ref_known(v___x_3755_, 1);
v_cursor_3768_ = lean_ctor_get(v_a_3725_, 1);
lean_inc_ref(v_cursor_3768_);
v___x_3769_ = lean_unbox(v_val_3767_);
lean_dec(v_val_3767_);
v___y_3699_ = v_cursor_3768_;
v___y_3700_ = v___x_3769_;
v___y_3701_ = v_a_3725_;
goto v___jp_3698_;
}
}
else
{
lean_dec(v___x_3755_);
v___y_3650_ = v_a_3725_;
goto v___jp_3649_;
}
}
}
else
{
v___y_3668_ = v_snd_3723_;
v___y_3669_ = v_a_3725_;
goto v___jp_3667_;
}
}
else
{
v___y_3668_ = v_snd_3723_;
v___y_3669_ = v_a_3725_;
goto v___jp_3667_;
}
}
else
{
lean_object* v___x_3770_; 
v___x_3770_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseAtxHeading_x3f(v_s_3631_, v_snd_3723_);
if (lean_obj_tag(v___x_3770_) == 1)
{
lean_object* v_val_3771_; lean_object* v_level_3772_; lean_object* v_hashes_3773_; lean_object* v_content_3774_; lean_object* v_closeHashes_3775_; lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3786_; 
v_val_3771_ = lean_ctor_get(v___x_3770_, 0);
lean_inc(v_val_3771_);
lean_dec_ref_known(v___x_3770_, 1);
v_level_3772_ = lean_ctor_get(v_val_3771_, 0);
v_hashes_3773_ = lean_ctor_get(v_val_3771_, 1);
v_content_3774_ = lean_ctor_get(v_val_3771_, 2);
v_closeHashes_3775_ = lean_ctor_get(v_val_3771_, 3);
v_isSharedCheck_3786_ = !lean_is_exclusive(v_val_3771_);
if (v_isSharedCheck_3786_ == 0)
{
v___x_3777_ = v_val_3771_;
v_isShared_3778_ = v_isSharedCheck_3786_;
goto v_resetjp_3776_;
}
else
{
lean_inc(v_closeHashes_3775_);
lean_inc(v_content_3774_);
lean_inc(v_hashes_3773_);
lean_inc(v_level_3772_);
lean_dec(v_val_3771_);
v___x_3777_ = lean_box(0);
v_isShared_3778_ = v_isSharedCheck_3786_;
goto v_resetjp_3776_;
}
v_resetjp_3776_:
{
lean_object* v_zipper_3779_; lean_object* v___x_3780_; lean_object* v_content_3781_; lean_object* v___x_3783_; 
v_zipper_3779_ = lean_ctor_get(v_a_3725_, 0);
lean_inc_ref(v_zipper_3779_);
lean_dec(v_a_3725_);
v___x_3780_ = l_Lean_Markdown_Lines_singleton___redArg(v_content_3774_);
v_content_3781_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3631_, v___x_3780_);
if (v_isShared_3778_ == 0)
{
lean_ctor_set_tag(v___x_3777_, 1);
lean_ctor_set(v___x_3777_, 2, v_content_3781_);
v___x_3783_ = v___x_3777_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v_level_3772_);
lean_ctor_set(v_reuseFailAlloc_3785_, 1, v_hashes_3773_);
lean_ctor_set(v_reuseFailAlloc_3785_, 2, v_content_3781_);
lean_ctor_set(v_reuseFailAlloc_3785_, 3, v_closeHashes_3775_);
v___x_3783_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
lean_object* v___x_3784_; 
v___x_3784_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3631_, v_zipper_3779_, v___x_3783_);
return v___x_3784_;
}
}
}
else
{
lean_dec(v___x_3770_);
v___y_3650_ = v_a_3725_;
goto v___jp_3649_;
}
}
}
else
{
lean_object* v_zipper_3787_; lean_object* v_openLeaf_x3f_3788_; 
lean_dec(v_snd_3723_);
v_zipper_3787_ = lean_ctor_get(v_a_3725_, 0);
lean_inc_ref(v_zipper_3787_);
v_openLeaf_x3f_3788_ = lean_ctor_get(v_zipper_3787_, 2);
if (!lean_is_scalar(v_openLeaf_x3f_3788_))
{
lean_object* v_cursor_3804_; 
v_cursor_3804_ = lean_ctor_get(v_a_3725_, 1);
lean_inc_ref(v_cursor_3804_);
lean_dec(v_a_3725_);
v_zipper_3641_ = v_zipper_3787_;
v_cursor_3642_ = v_cursor_3804_;
goto v___jp_3640_;
}
else
{
lean_object* v_cursor_3789_; lean_object* v___x_3791_; uint8_t v_isShared_3792_; uint8_t v_isSharedCheck_3802_; 
v_cursor_3789_ = lean_ctor_get(v_a_3725_, 1);
v_isSharedCheck_3802_ = !lean_is_exclusive(v_a_3725_);
if (v_isSharedCheck_3802_ == 0)
{
lean_object* v_unused_3803_; 
v_unused_3803_ = lean_ctor_get(v_a_3725_, 0);
lean_dec(v_unused_3803_);
v___x_3791_ = v_a_3725_;
v_isShared_3792_ = v_isSharedCheck_3802_;
goto v_resetjp_3790_;
}
else
{
lean_inc(v_cursor_3789_);
lean_dec(v_a_3725_);
v___x_3791_ = lean_box(0);
v_isShared_3792_ = v_isSharedCheck_3802_;
goto v_resetjp_3790_;
}
v_resetjp_3790_:
{
lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3799_; 
v___x_3793_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3631_, v_cursor_3789_);
v___x_3794_ = lean_unsigned_to_nat(1u);
v___x_3795_ = lean_mk_empty_array_with_capacity(v___x_3794_);
v___x_3796_ = lean_array_push(v___x_3795_, v___x_3793_);
v___x_3797_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_tryFencedCodeOpener___closed__0));
if (v_isShared_3792_ == 0)
{
lean_ctor_set_tag(v___x_3791_, 2);
lean_ctor_set(v___x_3791_, 1, v___x_3797_);
lean_ctor_set(v___x_3791_, 0, v___x_3796_);
v___x_3799_ = v___x_3791_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v___x_3796_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v___x_3797_);
v___x_3799_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
lean_object* v___x_3800_; 
v___x_3800_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3631_, v_zipper_3787_, v___x_3799_);
return v___x_3800_;
}
}
}
}
}
else
{
uint8_t v___x_3805_; 
lean_dec(v_snd_3723_);
v___x_3805_ = lean_unbox(v_fst_3726_);
lean_dec(v_fst_3726_);
v___y_3679_ = v___x_3805_;
v___y_3680_ = v_a_3725_;
goto v___jp_3678_;
}
}
}
else
{
lean_object* v_a_3806_; 
v_a_3806_ = lean_ctor_get(v___x_3721_, 0);
lean_inc(v_a_3806_);
lean_dec_ref_known(v___x_3721_, 2);
return v_a_3806_;
}
}
v___jp_3807_:
{
if (lean_ptr_tag(v_val_3810_) == 2)
{
lean_object* v___x_3812_; lean_object* v_after_3813_; lean_object* v_indent_3814_; lean_object* v___x_3816_; uint8_t v_isShared_3817_; uint8_t v_isSharedCheck_3833_; 
lean_dec_ref_known(v_val_3810_, 2);
lean_dec_ref(v_a_3808_);
lean_inc_ref(v_cursor_3811_);
v___x_3812_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3811_);
v_after_3813_ = lean_ctor_get(v___x_3812_, 0);
v_indent_3814_ = lean_ctor_get(v___x_3812_, 1);
v_isSharedCheck_3833_ = !lean_is_exclusive(v___x_3812_);
if (v_isSharedCheck_3833_ == 0)
{
v___x_3816_ = v___x_3812_;
v_isShared_3817_ = v_isSharedCheck_3833_;
goto v_resetjp_3815_;
}
else
{
lean_inc(v_indent_3814_);
lean_inc(v_after_3813_);
lean_dec(v___x_3812_);
v___x_3816_ = lean_box(0);
v_isShared_3817_ = v_isSharedCheck_3833_;
goto v_resetjp_3815_;
}
v_resetjp_3815_:
{
lean_object* v_pos_3818_; lean_object* v_stop_3819_; uint8_t v___x_3820_; 
v_pos_3818_ = lean_ctor_get(v_after_3813_, 0);
lean_inc(v_pos_3818_);
v_stop_3819_ = lean_ctor_get(v_after_3813_, 1);
lean_inc(v_stop_3819_);
lean_dec_ref(v_after_3813_);
v___x_3820_ = lean_nat_dec_le(v_stop_3819_, v_pos_3818_);
lean_dec(v_pos_3818_);
lean_dec(v_stop_3819_);
if (v___x_3820_ == 0)
{
lean_object* v___x_3821_; uint8_t v___x_3822_; 
v___x_3821_ = lean_unsigned_to_nat(4u);
v___x_3822_ = lean_nat_dec_le(v___x_3821_, v_indent_3814_);
lean_dec(v_indent_3814_);
if (v___x_3822_ == 0)
{
lean_object* v___x_3823_; lean_object* v___x_3825_; 
v___x_3823_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3631_, v_zipper_3809_);
lean_inc_ref(v_cursor_3811_);
if (v_isShared_3817_ == 0)
{
lean_ctor_set(v___x_3816_, 1, v_cursor_3811_);
lean_ctor_set(v___x_3816_, 0, v___x_3823_);
v___x_3825_ = v___x_3816_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v___x_3823_);
lean_ctor_set(v_reuseFailAlloc_3826_, 1, v_cursor_3811_);
v___x_3825_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3824_;
}
v_reusejp_3824_:
{
v_a_3718_ = v___x_3825_;
v_cursor_3719_ = v_cursor_3811_;
goto v___jp_3717_;
}
}
else
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
lean_del_object(v___x_3816_);
v___x_3827_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3631_, v_cursor_3811_);
v___x_3828_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(v_zipper_3809_, v___x_3827_);
v___x_3829_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3828_);
return v___x_3829_;
}
}
else
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
lean_del_object(v___x_3816_);
lean_dec(v_indent_3814_);
v___x_3830_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_indentedCodeLine(v_s_3631_, v_cursor_3811_);
v___x_3831_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(v_zipper_3809_, v___x_3830_);
v___x_3832_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v___x_3831_);
return v___x_3832_;
}
}
}
else
{
lean_dec_ref(v_val_3810_);
lean_dec_ref(v_zipper_3809_);
v_a_3718_ = v_a_3808_;
v_cursor_3719_ = v_cursor_3811_;
goto v___jp_3717_;
}
}
v___jp_3834_:
{
if (lean_obj_tag(v_openLeaf_x3f_3837_) == 1)
{
lean_object* v_val_3839_; 
v_val_3839_ = lean_ctor_get(v_openLeaf_x3f_3837_, 0);
lean_inc(v_val_3839_);
lean_dec_ref_known(v_openLeaf_x3f_3837_, 1);
v_a_3808_ = v_a_3835_;
v_zipper_3809_ = v_zipper_3836_;
v_val_3810_ = v_val_3839_;
v_cursor_3811_ = v_cursor_3838_;
goto v___jp_3807_;
}
else
{
lean_dec(v_openLeaf_x3f_3837_);
lean_dec_ref(v_zipper_3836_);
v_a_3718_ = v_a_3835_;
v_cursor_3719_ = v_cursor_3838_;
goto v___jp_3717_;
}
}
v___jp_3840_:
{
if (lean_ptr_tag(v_val_3843_) == 3)
{
uint8_t v_kind_3845_; uint8_t v___x_3846_; 
lean_dec_ref(v_a_3841_);
v_kind_3845_ = lean_ctor_get_uint8(v_val_3843_, sizeof(void*)*1);
lean_dec_ref_known(v_val_3843_, 1);
v___x_3846_ = l_Lean_Markdown_HtmlBlockKind_endsAtBlankLine(v_kind_3845_);
if (v___x_3846_ == 0)
{
lean_object* v___x_3847_; lean_object* v_source_3848_; uint8_t v___x_3849_; 
lean_inc_ref(v_cursor_3844_);
v___x_3847_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3631_, v_cursor_3844_);
v_source_3848_ = lean_ctor_get(v___x_3847_, 0);
v___x_3849_ = l_Lean_Markdown_HtmlBlockKind_endConditionMet(v_s_3631_, v_kind_3845_, v_source_3848_);
if (v___x_3849_ == 0)
{
uint8_t v___x_3850_; 
v___x_3850_ = l_Lean_Markdown_Cursor_isBlank(v_s_3631_, v_cursor_3844_);
if (v___x_3850_ == 0)
{
lean_object* v___x_3851_; lean_object* v___x_3852_; 
v___x_3851_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3842_, v___x_3847_);
v___x_3852_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3851_);
return v___x_3852_;
}
else
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3853_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3842_, v___x_3847_);
v___x_3854_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_3631_, v___x_3853_);
return v___x_3854_;
}
}
else
{
lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
lean_dec_ref(v_cursor_3844_);
v___x_3855_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3842_, v___x_3847_);
v___x_3856_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3631_, v___x_3855_);
v___x_3857_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3856_);
return v___x_3857_;
}
}
else
{
uint8_t v___x_3858_; 
lean_inc_ref(v_cursor_3844_);
v___x_3858_ = l_Lean_Markdown_Cursor_isBlank(v_s_3631_, v_cursor_3844_);
if (v___x_3858_ == 0)
{
lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v___x_3859_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3631_, v_cursor_3844_);
v___x_3860_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_zipper_3842_, v___x_3859_);
v___x_3861_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3860_);
return v___x_3861_;
}
else
{
lean_object* v___x_3862_; lean_object* v_openLeaf_x3f_3863_; lean_object* v___x_3864_; 
v___x_3862_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_3631_, v_zipper_3842_);
v_openLeaf_x3f_3863_ = lean_ctor_get(v___x_3862_, 2);
lean_inc(v_openLeaf_x3f_3863_);
lean_inc_ref(v_cursor_3844_);
lean_inc_ref(v___x_3862_);
v___x_3864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3864_, 0, v___x_3862_);
lean_ctor_set(v___x_3864_, 1, v_cursor_3844_);
v_a_3835_ = v___x_3864_;
v_zipper_3836_ = v___x_3862_;
v_openLeaf_x3f_3837_ = v_openLeaf_x3f_3863_;
v_cursor_3838_ = v_cursor_3844_;
goto v___jp_3834_;
}
}
}
else
{
v_a_3808_ = v_a_3841_;
v_zipper_3809_ = v_zipper_3842_;
v_val_3810_ = v_val_3843_;
v_cursor_3811_ = v_cursor_3844_;
goto v___jp_3807_;
}
}
v___jp_3865_:
{
lean_object* v___x_3869_; lean_object* v_openLeaf_x3f_3870_; lean_object* v___x_3871_; 
v___x_3869_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_closeNonContinuingContainers_closeAbove_spec__0___redArg(v_matched_3868_, v_s_3631_, v_zipper_3866_);
lean_dec(v_matched_3868_);
v_openLeaf_x3f_3870_ = lean_ctor_get(v___x_3869_, 2);
lean_inc_ref(v_cursor_3867_);
lean_inc_ref(v___x_3869_);
v___x_3871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3869_);
lean_ctor_set(v___x_3871_, 1, v_cursor_3867_);
if (lean_obj_tag(v_openLeaf_x3f_3870_) == 1)
{
lean_object* v_val_3872_; 
v_val_3872_ = lean_ctor_get(v_openLeaf_x3f_3870_, 0);
if (lean_obj_tag(v_val_3872_) == 1)
{
lean_object* v_info_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; 
lean_dec_ref_known(v___x_3871_, 2);
v_info_3873_ = lean_ctor_get(v_val_3872_, 0);
lean_inc_ref(v_cursor_3867_);
v___x_3874_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3867_);
v___x_3875_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseFenceClose_x3f(v_s_3631_, v___x_3874_, v_info_3873_);
if (!lean_is_scalar(v___x_3875_))
{
lean_object* v_val_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
lean_dec_ref(v_cursor_3867_);
v_val_3882_ = lean_ctor_get(v___x_3875_, 0);
lean_inc(v_val_3882_);
lean_dec_ref_known(v___x_3875_, 1);
v___x_3883_ = l_Lean_Markdown_BlockZipper_closeFencedCode(v_s_3631_, v___x_3869_, v_val_3882_);
v___x_3884_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3883_);
return v___x_3884_;
}
else
{
lean_object* v_openIndent_3876_; lean_object* v___x_3877_; lean_object* v_fst_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; 
v_openIndent_3876_ = lean_ctor_get(v_info_3873_, 1);
lean_inc(v_openIndent_3876_);
v___x_3877_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_consumeIndentCapped(v_s_3631_, v_cursor_3867_, v_openIndent_3876_);
v_fst_3878_ = lean_ctor_get(v___x_3877_, 0);
lean_inc(v_fst_3878_);
lean_dec_ref(v___x_3877_);
v___x_3879_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_3631_, v_fst_3878_);
v___x_3880_ = l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(v___x_3869_, v___x_3879_);
v___x_3881_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v___x_3880_);
return v___x_3881_;
}
}
else
{
lean_inc(v_val_3872_);
v_a_3841_ = v___x_3871_;
v_zipper_3842_ = v___x_3869_;
v_val_3843_ = v_val_3872_;
v_cursor_3844_ = v_cursor_3867_;
goto v___jp_3840_;
}
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3870_) == 1)
{
lean_object* v_val_3885_; 
v_val_3885_ = lean_ctor_get(v_openLeaf_x3f_3870_, 0);
lean_inc(v_val_3885_);
v_a_3841_ = v___x_3871_;
v_zipper_3842_ = v___x_3869_;
v_val_3843_ = v_val_3885_;
v_cursor_3844_ = v_cursor_3867_;
goto v___jp_3840_;
}
else
{
lean_inc(v_openLeaf_x3f_3870_);
v_a_3835_ = v___x_3871_;
v_zipper_3836_ = v___x_3869_;
v_openLeaf_x3f_3837_ = v_openLeaf_x3f_3870_;
v_cursor_3838_ = v_cursor_3867_;
goto v___jp_3834_;
}
}
}
v___jp_3886_:
{
lean_object* v___x_3892_; uint8_t v___x_3893_; 
v___x_3892_ = lean_array_get_size(v_spine_3888_);
lean_dec_ref(v_spine_3888_);
v___x_3893_ = lean_nat_dec_lt(v_matched_3891_, v___x_3892_);
if (v___x_3893_ == 0)
{
lean_dec(v_openLeaf_x3f_3889_);
v_zipper_3866_ = v_zipper_3887_;
v_cursor_3867_ = v_cursor_3890_;
v_matched_3868_ = v_matched_3891_;
goto v___jp_3865_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3889_) == 1)
{
lean_object* v_val_3894_; 
v_val_3894_ = lean_ctor_get(v_openLeaf_x3f_3889_, 0);
lean_inc(v_val_3894_);
lean_dec_ref_known(v_openLeaf_x3f_3889_, 1);
if (lean_obj_tag(v_val_3894_) == 0)
{
lean_object* v___x_3895_; uint8_t v___x_3896_; 
lean_dec_ref_known(v_val_3894_, 1);
lean_inc_ref(v_cursor_3890_);
v___x_3895_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3890_);
v___x_3896_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_isInterrupt(v_s_3631_, v___x_3895_);
if (v___x_3896_ == 0)
{
lean_object* v_pos_3897_; lean_object* v_stop_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; 
lean_dec(v_matched_3891_);
v_pos_3897_ = lean_ctor_get(v_cursor_3890_, 0);
lean_inc(v_pos_3897_);
v_stop_3898_ = lean_ctor_get(v_cursor_3890_, 1);
lean_inc(v_stop_3898_);
lean_dec_ref(v_cursor_3890_);
v___x_3899_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3897_, v_stop_3898_);
v___x_3900_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_zipper_3887_, v___x_3899_);
return v___x_3900_;
}
else
{
v_zipper_3866_ = v_zipper_3887_;
v_cursor_3867_ = v_cursor_3890_;
v_matched_3868_ = v_matched_3891_;
goto v___jp_3865_;
}
}
else
{
lean_dec(v_val_3894_);
v_zipper_3866_ = v_zipper_3887_;
v_cursor_3867_ = v_cursor_3890_;
v_matched_3868_ = v_matched_3891_;
goto v___jp_3865_;
}
}
else
{
lean_dec(v_openLeaf_x3f_3889_);
v_zipper_3866_ = v_zipper_3887_;
v_cursor_3867_ = v_cursor_3890_;
v_matched_3868_ = v_matched_3891_;
goto v___jp_3865_;
}
}
}
v_resetjp_3903_:
{
lean_object* v___x_3906_; uint8_t v___x_3907_; lean_object* v___x_3908_; lean_object* v_init_3910_; 
v___x_3906_ = lean_unsigned_to_nat(0u);
v___x_3907_ = 0;
v___x_3908_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3908_, 0, v_startInclusive_3901_);
lean_ctor_set(v___x_3908_, 1, v_endExclusive_3902_);
lean_ctor_set(v___x_3908_, 2, v___x_3906_);
lean_ctor_set_uint8(v___x_3908_, sizeof(void*)*3, v___x_3907_);
if (v_isShared_3905_ == 0)
{
lean_ctor_set(v___x_3904_, 1, v___x_3908_);
lean_ctor_set(v___x_3904_, 0, v_z_3632_);
v_init_3910_ = v___x_3904_;
goto v_reusejp_3909_;
}
else
{
lean_object* v_reuseFailAlloc_3970_; 
v_reuseFailAlloc_3970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3970_, 0, v_z_3632_);
lean_ctor_set(v_reuseFailAlloc_3970_, 1, v___x_3908_);
v_init_3910_ = v_reuseFailAlloc_3970_;
goto v_reusejp_3909_;
}
v_reusejp_3909_:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; 
v___x_3911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3911_, 0, v_init_3910_);
lean_ctor_set(v___x_3911_, 1, v___x_3906_);
v___x_3912_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_continueContainers(v_s_3631_, v___x_3911_);
if (lean_ptr_tag(v___x_3912_) == 0)
{
lean_object* v_a_3913_; lean_object* v_toLineState_3914_; lean_object* v_zipper_3915_; lean_object* v_matched_3916_; lean_object* v_cursor_3917_; lean_object* v_document_3918_; lean_object* v_spine_3919_; lean_object* v_openLeaf_x3f_3920_; lean_object* v_blankLineFloor_x3f_3921_; lean_object* v___x_3922_; uint8_t v___x_3923_; 
v_a_3913_ = lean_ctor_get(v___x_3912_, 1);
lean_inc(v_a_3913_);
lean_dec_ref_known(v___x_3912_, 2);
v_toLineState_3914_ = lean_ctor_get(v_a_3913_, 0);
lean_inc_ref(v_toLineState_3914_);
v_zipper_3915_ = lean_ctor_get(v_toLineState_3914_, 0);
lean_inc_ref(v_zipper_3915_);
v_matched_3916_ = lean_ctor_get(v_a_3913_, 1);
lean_inc(v_matched_3916_);
lean_dec(v_a_3913_);
v_cursor_3917_ = lean_ctor_get(v_toLineState_3914_, 1);
lean_inc_ref(v_cursor_3917_);
lean_dec_ref(v_toLineState_3914_);
v_document_3918_ = lean_ctor_get(v_zipper_3915_, 0);
v_spine_3919_ = lean_ctor_get(v_zipper_3915_, 1);
lean_inc_ref(v_spine_3919_);
v_openLeaf_x3f_3920_ = lean_ctor_get(v_zipper_3915_, 2);
v_blankLineFloor_x3f_3921_ = lean_ctor_get(v_zipper_3915_, 3);
v___x_3922_ = lean_array_get_size(v_spine_3919_);
v___x_3923_ = lean_nat_dec_eq(v___x_3922_, v_matched_3916_);
if (v___x_3923_ == 0)
{
lean_inc(v_openLeaf_x3f_3920_);
v_zipper_3887_ = v_zipper_3915_;
v_spine_3888_ = v_spine_3919_;
v_openLeaf_x3f_3889_ = v_openLeaf_x3f_3920_;
v_cursor_3890_ = v_cursor_3917_;
v_matched_3891_ = v_matched_3916_;
goto v___jp_3886_;
}
else
{
if (lean_obj_tag(v_openLeaf_x3f_3920_) == 1)
{
lean_object* v_val_3924_; 
v_val_3924_ = lean_ctor_get(v_openLeaf_x3f_3920_, 0);
lean_inc(v_val_3924_);
if (lean_obj_tag(v_val_3924_) == 0)
{
lean_object* v_lines_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3968_; 
v_lines_3925_ = lean_ctor_get(v_val_3924_, 0);
v_isSharedCheck_3968_ = !lean_is_exclusive(v_val_3924_);
if (v_isSharedCheck_3968_ == 0)
{
v___x_3927_ = v_val_3924_;
v_isShared_3928_ = v_isSharedCheck_3968_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_lines_3925_);
lean_dec(v_val_3924_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3968_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; 
lean_inc_ref(v_cursor_3917_);
v___x_3929_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_Cursor_skipIndent(v_s_3631_, v_cursor_3917_);
v___x_3930_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseSetextUnderline_x3f(v_s_3631_, v___x_3929_);
if (lean_obj_tag(v___x_3930_) == 1)
{
lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3963_; 
lean_inc(v_blankLineFloor_x3f_3921_);
lean_inc_ref(v_document_3918_);
lean_dec(v_matched_3916_);
v_isSharedCheck_3963_ = !lean_is_exclusive(v_zipper_3915_);
if (v_isSharedCheck_3963_ == 0)
{
lean_object* v_unused_3964_; lean_object* v_unused_3965_; lean_object* v_unused_3966_; lean_object* v_unused_3967_; 
v_unused_3964_ = lean_ctor_get(v_zipper_3915_, 3);
lean_dec(v_unused_3964_);
v_unused_3965_ = lean_ctor_get(v_zipper_3915_, 2);
lean_dec(v_unused_3965_);
v_unused_3966_ = lean_ctor_get(v_zipper_3915_, 1);
lean_dec(v_unused_3966_);
v_unused_3967_ = lean_ctor_get(v_zipper_3915_, 0);
lean_dec(v_unused_3967_);
v___x_3932_ = v_zipper_3915_;
v_isShared_3933_ = v_isSharedCheck_3963_;
goto v_resetjp_3931_;
}
else
{
lean_dec(v_zipper_3915_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3963_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v_val_3934_; lean_object* v_fst_3935_; lean_object* v_snd_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v_fst_3939_; lean_object* v_snd_3940_; lean_object* v_pos_3941_; lean_object* v_stop_3942_; lean_object* v___x_3943_; lean_object* v___y_3945_; lean_object* v___x_3954_; lean_object* v___x_3956_; 
v_val_3934_ = lean_ctor_get(v___x_3930_, 0);
lean_inc(v_val_3934_);
lean_dec_ref_known(v___x_3930_, 1);
v_fst_3935_ = lean_ctor_get(v_val_3934_, 0);
lean_inc(v_fst_3935_);
v_snd_3936_ = lean_ctor_get(v_val_3934_, 1);
lean_inc(v_snd_3936_);
lean_dec(v_val_3934_);
v___x_3937_ = l_Lean_Markdown_InlineSource_ofLines(v_s_3631_, v_lines_3925_);
v___x_3938_ = l_Lean_Markdown_extractRefDefs(v_s_3631_, v___x_3937_);
v_fst_3939_ = lean_ctor_get(v___x_3938_, 0);
lean_inc(v_fst_3939_);
v_snd_3940_ = lean_ctor_get(v___x_3938_, 1);
lean_inc(v_snd_3940_);
lean_dec_ref(v___x_3938_);
v_pos_3941_ = lean_ctor_get(v_cursor_3917_, 0);
lean_inc(v_pos_3941_);
v_stop_3942_ = lean_ctor_get(v_cursor_3917_, 1);
lean_inc(v_stop_3942_);
lean_dec_ref(v_cursor_3917_);
v___x_3943_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_3941_, v_stop_3942_);
v___x_3954_ = lean_box(0);
if (v_isShared_3933_ == 0)
{
lean_ctor_set(v___x_3932_, 2, v___x_3954_);
v___x_3956_ = v___x_3932_;
goto v_reusejp_3955_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v_document_3918_);
lean_ctor_set(v_reuseFailAlloc_3962_, 1, v_spine_3919_);
lean_ctor_set(v_reuseFailAlloc_3962_, 2, v___x_3954_);
lean_ctor_set(v_reuseFailAlloc_3962_, 3, v_blankLineFloor_x3f_3921_);
v___x_3956_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3955_;
}
v___jp_3944_:
{
if (!lean_is_scalar(v_snd_3940_))
{
lean_object* v_val_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
lean_dec_ref(v___x_3943_);
lean_del_object(v___x_3927_);
v_val_3951_ = lean_ctor_get(v_snd_3940_, 0);
lean_inc(v_val_3951_);
lean_dec_ref_known(v_snd_3940_, 1);
v___x_3952_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_3952_, 0, v_fst_3935_);
lean_ctor_set(v___x_3952_, 1, v_val_3951_);
lean_ctor_set(v___x_3952_, 2, v_snd_3936_);
v___x_3953_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_3631_, v___y_3945_, v___x_3952_);
return v___x_3953_;
}
else
{
lean_object* v___x_3946_; lean_object* v___x_3948_; 
lean_dec(v_snd_3936_);
lean_dec(v_fst_3935_);
v___x_3946_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_3943_);
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 0, v___x_3946_);
v___x_3948_ = v___x_3927_;
goto v_reusejp_3947_;
}
else
{
lean_object* v_reuseFailAlloc_3950_; 
v_reuseFailAlloc_3950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3950_, 0, v___x_3946_);
v___x_3948_ = v_reuseFailAlloc_3950_;
goto v_reusejp_3947_;
}
v_reusejp_3947_:
{
lean_object* v___x_3949_; 
v___x_3949_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_3631_, v___y_3945_, v___x_3948_);
return v___x_3949_;
}
}
}
v_reusejp_3955_:
{
lean_object* v___x_3957_; uint8_t v___x_3958_; 
v___x_3957_ = lean_array_get_size(v_fst_3939_);
v___x_3958_ = lean_nat_dec_lt(v___x_3906_, v___x_3957_);
if (v___x_3958_ == 0)
{
lean_dec(v_fst_3939_);
v___y_3945_ = v___x_3956_;
goto v___jp_3944_;
}
else
{
size_t v___x_3959_; size_t v___x_3960_; lean_object* v___x_3961_; 
v___x_3959_ = ((size_t)0ULL);
v___x_3960_ = lean_usize_of_nat(v___x_3957_);
v___x_3961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine_spec__0(v_s_3631_, v_fst_3939_, v___x_3959_, v___x_3960_, v___x_3956_);
lean_dec(v_fst_3939_);
v___y_3945_ = v___x_3961_;
goto v___jp_3944_;
}
}
}
}
else
{
lean_inc_ref(v_openLeaf_x3f_3920_);
lean_dec(v___x_3930_);
lean_del_object(v___x_3927_);
lean_dec_ref(v_lines_3925_);
v_zipper_3887_ = v_zipper_3915_;
v_spine_3888_ = v_spine_3919_;
v_openLeaf_x3f_3889_ = v_openLeaf_x3f_3920_;
v_cursor_3890_ = v_cursor_3917_;
v_matched_3891_ = v_matched_3916_;
goto v___jp_3886_;
}
}
}
else
{
lean_inc_ref(v_openLeaf_x3f_3920_);
lean_dec(v_val_3924_);
v_zipper_3887_ = v_zipper_3915_;
v_spine_3888_ = v_spine_3919_;
v_openLeaf_x3f_3889_ = v_openLeaf_x3f_3920_;
v_cursor_3890_ = v_cursor_3917_;
v_matched_3891_ = v_matched_3916_;
goto v___jp_3886_;
}
}
else
{
lean_inc(v_openLeaf_x3f_3920_);
v_zipper_3887_ = v_zipper_3915_;
v_spine_3888_ = v_spine_3919_;
v_openLeaf_x3f_3889_ = v_openLeaf_x3f_3920_;
v_cursor_3890_ = v_cursor_3917_;
v_matched_3891_ = v_matched_3916_;
goto v___jp_3886_;
}
}
}
else
{
lean_object* v_a_3969_; 
v_a_3969_ = lean_ctor_get(v___x_3912_, 0);
lean_inc(v_a_3969_);
lean_dec_ref_known(v___x_3912_, 2);
return v_a_3969_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine___boxed(lean_object* v_s_3972_, lean_object* v_z_3973_, lean_object* v_line_3974_){
_start:
{
lean_object* v_res_3975_; 
v_res_3975_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(v_s_3972_, v_z_3973_, v_line_3974_);
lean_dec_ref(v_s_3972_);
return v_res_3975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(lean_object* v_s_3976_, lean_object* v_indent_3977_, lean_object* v_as_3978_, size_t v_sz_3979_, size_t v_i_3980_, lean_object* v_b_3981_){
_start:
{
uint8_t v___x_3982_; 
v___x_3982_ = lean_usize_dec_lt(v_i_3980_, v_sz_3979_);
if (v___x_3982_ == 0)
{
return v_b_3981_;
}
else
{
lean_object* v_a_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; size_t v___x_3986_; size_t v___x_3987_; 
v_a_3983_ = lean_array_uget_borrowed(v_as_3978_, v_i_3980_);
lean_inc(v_a_3983_);
v___x_3984_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_dropIndent(v_s_3976_, v_a_3983_, v_indent_3977_);
v___x_3985_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_processLine(v_s_3976_, v_b_3981_, v___x_3984_);
v___x_3986_ = ((size_t)1ULL);
v___x_3987_ = lean_usize_add(v_i_3980_, v___x_3986_);
v_i_3980_ = v___x_3987_;
v_b_3981_ = v___x_3985_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0___boxed(lean_object* v_s_3989_, lean_object* v_indent_3990_, lean_object* v_as_3991_, lean_object* v_sz_3992_, lean_object* v_i_3993_, lean_object* v_b_3994_){
_start:
{
size_t v_sz_boxed_3995_; size_t v_i_boxed_3996_; lean_object* v_res_3997_; 
v_sz_boxed_3995_ = lean_unbox_usize(v_sz_3992_);
lean_dec(v_sz_3992_);
v_i_boxed_3996_ = lean_unbox_usize(v_i_3993_);
lean_dec(v_i_3993_);
v_res_3997_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(v_s_3989_, v_indent_3990_, v_as_3991_, v_sz_boxed_3995_, v_i_boxed_3996_, v_b_3994_);
lean_dec_ref(v_as_3991_);
lean_dec(v_indent_3990_);
lean_dec_ref(v_s_3989_);
return v_res_3997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(lean_object* v_s_3998_, lean_object* v_indent_3999_){
_start:
{
lean_object* v_startInclusive_4000_; lean_object* v_endExclusive_4001_; lean_object* v_z_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; size_t v_sz_4007_; size_t v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; 
v_startInclusive_4000_ = lean_ctor_get(v_s_3998_, 1);
v_endExclusive_4001_ = lean_ctor_get(v_s_3998_, 2);
v_z_4002_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0, &l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_takeState___redArg___closed__0);
v___x_4003_ = lean_unsigned_to_nat(0u);
v___x_4004_ = lean_nat_sub(v_endExclusive_4001_, v_startInclusive_4000_);
v___x_4005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4003_);
lean_ctor_set(v___x_4005_, 1, v___x_4004_);
v___x_4006_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_splitLines(v_s_3998_, v___x_4005_);
v_sz_4007_ = lean_array_size(v___x_4006_);
v___x_4008_ = ((size_t)0ULL);
v___x_4009_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw_spec__0(v_s_3998_, v_indent_3999_, v___x_4006_, v_sz_4007_, v___x_4008_, v_z_4002_);
lean_dec_ref(v___x_4006_);
v___x_4010_ = l_Lean_Markdown_BlockZipper_finalize(v_s_3998_, v___x_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw___boxed(lean_object* v_s_4011_, lean_object* v_indent_4012_){
_start:
{
lean_object* v_res_4013_; 
v_res_4013_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(v_s_4011_, v_indent_4012_);
lean_dec(v_indent_4012_);
lean_dec_ref(v_s_4011_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(lean_object* v_snd_4014_, lean_object* v_____r_4015_, lean_object* v_out_4016_){
_start:
{
lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; 
v___x_4017_ = lean_unsigned_to_nat(1u);
v___x_4018_ = lean_nat_add(v_snd_4014_, v___x_4017_);
v___x_4019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4019_, 0, v_out_4016_);
lean_ctor_set(v___x_4019_, 1, v___x_4018_);
v___x_4020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4020_, 0, v___x_4019_);
return v___x_4020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0___boxed(lean_object* v_snd_4021_, lean_object* v_____r_4022_, lean_object* v_out_4023_){
_start:
{
lean_object* v_res_4024_; 
v_res_4024_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4021_, v_____r_4022_, v_out_4023_);
lean_dec(v_snd_4021_);
return v_res_4024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(lean_object* v_blocks_4030_, lean_object* v_s_4031_, lean_object* v_a_4032_){
_start:
{
lean_object* v___y_4034_; lean_object* v_fst_4038_; lean_object* v_snd_4039_; lean_object* v___x_4041_; uint8_t v_isShared_4042_; uint8_t v_isSharedCheck_4110_; 
v_fst_4038_ = lean_ctor_get(v_a_4032_, 0);
v_snd_4039_ = lean_ctor_get(v_a_4032_, 1);
v_isSharedCheck_4110_ = !lean_is_exclusive(v_a_4032_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4041_ = v_a_4032_;
v_isShared_4042_ = v_isSharedCheck_4110_;
goto v_resetjp_4040_;
}
else
{
lean_inc(v_snd_4039_);
lean_inc(v_fst_4038_);
lean_dec(v_a_4032_);
v___x_4041_ = lean_box(0);
v_isShared_4042_ = v_isSharedCheck_4110_;
goto v_resetjp_4040_;
}
v___jp_4033_:
{
if (lean_ptr_tag(v___y_4034_) == 0)
{
lean_object* v_a_4035_; 
v_a_4035_ = lean_ctor_get(v___y_4034_, 0);
lean_inc(v_a_4035_);
lean_dec_ref_known(v___y_4034_, 1);
return v_a_4035_;
}
else
{
lean_object* v_a_4036_; 
v_a_4036_ = lean_ctor_get(v___y_4034_, 0);
lean_inc(v_a_4036_);
lean_dec_ref_known(v___y_4034_, 1);
v_a_4032_ = v_a_4036_;
goto _start;
}
}
v_resetjp_4040_:
{
lean_object* v___x_4043_; uint8_t v___x_4044_; 
v___x_4043_ = lean_array_get_size(v_blocks_4030_);
v___x_4044_ = lean_nat_dec_lt(v_snd_4039_, v___x_4043_);
if (v___x_4044_ == 0)
{
lean_object* v___x_4046_; 
if (v_isShared_4042_ == 0)
{
v___x_4046_ = v___x_4041_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v_fst_4038_);
lean_ctor_set(v_reuseFailAlloc_4047_, 1, v_snd_4039_);
v___x_4046_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
return v___x_4046_;
}
}
else
{
lean_object* v___x_4048_; 
lean_del_object(v___x_4041_);
v___x_4048_ = lean_array_fget(v_blocks_4030_, v_snd_4039_);
switch(lean_obj_tag(v___x_4048_))
{
case 0:
{
lean_object* v_content_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4066_; 
v_content_4049_ = lean_ctor_get(v___x_4048_, 0);
v_isSharedCheck_4066_ = !lean_is_exclusive(v___x_4048_);
if (v_isSharedCheck_4066_ == 0)
{
v___x_4051_ = v___x_4048_;
v_isShared_4052_ = v_isSharedCheck_4066_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_content_4049_);
lean_dec(v___x_4048_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4066_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4053_; lean_object* v_fst_4054_; lean_object* v_snd_4055_; lean_object* v___x_4056_; 
v___x_4053_ = l_Lean_Markdown_extractRefDefs(v_s_4031_, v_content_4049_);
v_fst_4054_ = lean_ctor_get(v___x_4053_, 0);
lean_inc(v_fst_4054_);
v_snd_4055_ = lean_ctor_get(v___x_4053_, 1);
lean_inc(v_snd_4055_);
lean_dec_ref(v___x_4053_);
v___x_4056_ = l_Array_append___redArg(v_fst_4038_, v_fst_4054_);
lean_dec(v_fst_4054_);
if (lean_obj_tag(v_snd_4055_) == 1)
{
lean_object* v_val_4057_; lean_object* v___x_4059_; 
v_val_4057_ = lean_ctor_get(v_snd_4055_, 0);
lean_inc(v_val_4057_);
lean_dec_ref_known(v_snd_4055_, 1);
if (v_isShared_4052_ == 0)
{
lean_ctor_set(v___x_4051_, 0, v_val_4057_);
v___x_4059_ = v___x_4051_;
goto v_reusejp_4058_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v_val_4057_);
v___x_4059_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4058_;
}
v_reusejp_4058_:
{
lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; 
v___x_4060_ = lean_array_push(v___x_4056_, v___x_4059_);
v___x_4061_ = lean_box(0);
v___x_4062_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4061_, v___x_4060_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4062_;
goto v___jp_4033_;
}
}
else
{
lean_object* v___x_4064_; lean_object* v___x_4065_; 
lean_dec(v_snd_4055_);
lean_del_object(v___x_4051_);
v___x_4064_ = lean_box(0);
v___x_4065_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4064_, v___x_4056_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4065_;
goto v___jp_4033_;
}
}
}
case 6:
{
lean_object* v_markers_4067_; lean_object* v_children_4068_; lean_object* v___x_4070_; uint8_t v_isShared_4071_; uint8_t v_isSharedCheck_4079_; 
v_markers_4067_ = lean_ctor_get(v___x_4048_, 0);
v_children_4068_ = lean_ctor_get(v___x_4048_, 1);
v_isSharedCheck_4079_ = !lean_is_exclusive(v___x_4048_);
if (v_isSharedCheck_4079_ == 0)
{
v___x_4070_ = v___x_4048_;
v_isShared_4071_ = v_isSharedCheck_4079_;
goto v_resetjp_4069_;
}
else
{
lean_inc(v_children_4068_);
lean_inc(v_markers_4067_);
lean_dec(v___x_4048_);
v___x_4070_ = lean_box(0);
v_isShared_4071_ = v_isSharedCheck_4079_;
goto v_resetjp_4069_;
}
v_resetjp_4069_:
{
lean_object* v___x_4072_; lean_object* v___x_4074_; 
v___x_4072_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4031_, v_children_4068_);
lean_dec_ref(v_children_4068_);
if (v_isShared_4071_ == 0)
{
lean_ctor_set(v___x_4070_, 1, v___x_4072_);
v___x_4074_ = v___x_4070_;
goto v_reusejp_4073_;
}
else
{
lean_object* v_reuseFailAlloc_4078_; 
v_reuseFailAlloc_4078_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4078_, 0, v_markers_4067_);
lean_ctor_set(v_reuseFailAlloc_4078_, 1, v___x_4072_);
v___x_4074_ = v_reuseFailAlloc_4078_;
goto v_reusejp_4073_;
}
v_reusejp_4073_:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; 
v___x_4075_ = lean_array_push(v_fst_4038_, v___x_4074_);
v___x_4076_ = lean_box(0);
v___x_4077_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4076_, v___x_4075_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4077_;
goto v___jp_4033_;
}
}
}
case 7:
{
lean_object* v_kind_4080_; uint8_t v_tight_4081_; lean_object* v_items_4082_; lean_object* v___x_4084_; uint8_t v_isShared_4085_; uint8_t v_isSharedCheck_4093_; 
v_kind_4080_ = lean_ctor_get(v___x_4048_, 0);
v_tight_4081_ = lean_ctor_get_uint8(v___x_4048_, sizeof(void*)*2);
v_items_4082_ = lean_ctor_get(v___x_4048_, 1);
v_isSharedCheck_4093_ = !lean_is_exclusive(v___x_4048_);
if (v_isSharedCheck_4093_ == 0)
{
v___x_4084_ = v___x_4048_;
v_isShared_4085_ = v_isSharedCheck_4093_;
goto v_resetjp_4083_;
}
else
{
lean_inc(v_items_4082_);
lean_inc(v_kind_4080_);
lean_dec(v___x_4048_);
v___x_4084_ = lean_box(0);
v_isShared_4085_ = v_isSharedCheck_4093_;
goto v_resetjp_4083_;
}
v_resetjp_4083_:
{
lean_object* v___x_4086_; lean_object* v___x_4088_; 
v___x_4086_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4031_, v_items_4082_);
lean_dec_ref(v_items_4082_);
if (v_isShared_4085_ == 0)
{
lean_ctor_set(v___x_4084_, 1, v___x_4086_);
v___x_4088_ = v___x_4084_;
goto v_reusejp_4087_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(7, 2, 1);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_kind_4080_);
lean_ctor_set(v_reuseFailAlloc_4092_, 1, v___x_4086_);
lean_ctor_set_uint8(v_reuseFailAlloc_4092_, sizeof(void*)*2, v_tight_4081_);
v___x_4088_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4087_;
}
v_reusejp_4087_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; 
v___x_4089_ = lean_array_push(v_fst_4038_, v___x_4088_);
v___x_4090_ = lean_box(0);
v___x_4091_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4090_, v___x_4089_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4091_;
goto v___jp_4033_;
}
}
}
case 8:
{
lean_object* v_marker_4094_; lean_object* v_children_4095_; lean_object* v___x_4097_; uint8_t v_isShared_4098_; uint8_t v_isSharedCheck_4106_; 
v_marker_4094_ = lean_ctor_get(v___x_4048_, 0);
v_children_4095_ = lean_ctor_get(v___x_4048_, 1);
v_isSharedCheck_4106_ = !lean_is_exclusive(v___x_4048_);
if (v_isSharedCheck_4106_ == 0)
{
v___x_4097_ = v___x_4048_;
v_isShared_4098_ = v_isSharedCheck_4106_;
goto v_resetjp_4096_;
}
else
{
lean_inc(v_children_4095_);
lean_inc(v_marker_4094_);
lean_dec(v___x_4048_);
v___x_4097_ = lean_box(0);
v_isShared_4098_ = v_isSharedCheck_4106_;
goto v_resetjp_4096_;
}
v_resetjp_4096_:
{
lean_object* v___x_4099_; lean_object* v___x_4101_; 
v___x_4099_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4031_, v_children_4095_);
lean_dec_ref(v_children_4095_);
if (v_isShared_4098_ == 0)
{
lean_ctor_set(v___x_4097_, 1, v___x_4099_);
v___x_4101_ = v___x_4097_;
goto v_reusejp_4100_;
}
else
{
lean_object* v_reuseFailAlloc_4105_; 
v_reuseFailAlloc_4105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4105_, 0, v_marker_4094_);
lean_ctor_set(v_reuseFailAlloc_4105_, 1, v___x_4099_);
v___x_4101_ = v_reuseFailAlloc_4105_;
goto v_reusejp_4100_;
}
v_reusejp_4100_:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4102_ = lean_array_push(v_fst_4038_, v___x_4101_);
v___x_4103_ = lean_box(0);
v___x_4104_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4103_, v___x_4102_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4104_;
goto v___jp_4033_;
}
}
}
default: 
{
lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; 
v___x_4107_ = lean_array_push(v_fst_4038_, v___x_4048_);
v___x_4108_ = lean_box(0);
v___x_4109_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___lam__0(v_snd_4039_, v___x_4108_, v___x_4107_);
lean_dec(v_snd_4039_);
v___y_4034_ = v___x_4109_;
goto v___jp_4033_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(lean_object* v_s_4111_, lean_object* v_blocks_4112_){
_start:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v_fst_4115_; 
v___x_4113_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___closed__1));
v___x_4114_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4112_, v_s_4111_, v___x_4113_);
v_fst_4115_ = lean_ctor_get(v___x_4114_, 0);
lean_inc(v_fst_4115_);
lean_dec_ref(v___x_4114_);
return v_fst_4115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs___boxed(lean_object* v_s_4116_, lean_object* v_blocks_4117_){
_start:
{
lean_object* v_res_4118_; 
v_res_4118_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4116_, v_blocks_4117_);
lean_dec_ref(v_blocks_4117_);
lean_dec_ref(v_s_4116_);
return v_res_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg___boxed(lean_object* v_blocks_4119_, lean_object* v_s_4120_, lean_object* v_a_4121_){
_start:
{
lean_object* v_res_4122_; 
v_res_4122_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4119_, v_s_4120_, v_a_4121_);
lean_dec_ref(v_s_4120_);
lean_dec_ref(v_blocks_4119_);
return v_res_4122_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0(lean_object* v_blocks_4123_, lean_object* v_s_4124_, lean_object* v_inst_4125_, lean_object* v_a_4126_){
_start:
{
lean_object* v___x_4127_; 
v___x_4127_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___redArg(v_blocks_4123_, v_s_4124_, v_a_4126_);
return v___x_4127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0___boxed(lean_object* v_blocks_4128_, lean_object* v_s_4129_, lean_object* v_inst_4130_, lean_object* v_a_4131_){
_start:
{
lean_object* v_res_4132_; 
v_res_4132_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs_spec__0(v_blocks_4128_, v_s_4129_, v_inst_4130_, v_a_4131_);
lean_dec_ref(v_s_4129_);
lean_dec_ref(v_blocks_4128_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_4133_, lean_object* v_x_4134_){
_start:
{
if (!lean_is_scalar(v_x_4134_))
{
lean_object* v_key_4135_; lean_object* v_value_4136_; lean_object* v_tail_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4160_; 
v_key_4135_ = lean_ctor_get(v_x_4134_, 0);
v_value_4136_ = lean_ctor_get(v_x_4134_, 1);
v_tail_4137_ = lean_ctor_get(v_x_4134_, 2);
v_isSharedCheck_4160_ = !lean_is_exclusive(v_x_4134_);
if (v_isSharedCheck_4160_ == 0)
{
v___x_4139_ = v_x_4134_;
v_isShared_4140_ = v_isSharedCheck_4160_;
goto v_resetjp_4138_;
}
else
{
lean_inc(v_tail_4137_);
lean_inc(v_value_4136_);
lean_inc(v_key_4135_);
lean_dec(v_x_4134_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4160_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4141_; uint64_t v___x_4142_; uint64_t v___x_4143_; uint64_t v___x_4144_; uint64_t v_fold_4145_; uint64_t v___x_4146_; uint64_t v___x_4147_; uint64_t v___x_4148_; size_t v___x_4149_; size_t v___x_4150_; size_t v___x_4151_; size_t v___x_4152_; size_t v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4156_; 
v___x_4141_ = lean_array_get_size(v_x_4133_);
v___x_4142_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_key_4135_);
v___x_4143_ = 32ULL;
v___x_4144_ = lean_uint64_shift_right(v___x_4142_, v___x_4143_);
v_fold_4145_ = lean_uint64_xor(v___x_4142_, v___x_4144_);
v___x_4146_ = 16ULL;
v___x_4147_ = lean_uint64_shift_right(v_fold_4145_, v___x_4146_);
v___x_4148_ = lean_uint64_xor(v_fold_4145_, v___x_4147_);
v___x_4149_ = lean_uint64_to_usize(v___x_4148_);
v___x_4150_ = lean_usize_of_nat(v___x_4141_);
v___x_4151_ = ((size_t)1ULL);
v___x_4152_ = lean_usize_sub(v___x_4150_, v___x_4151_);
v___x_4153_ = lean_usize_land(v___x_4149_, v___x_4152_);
v___x_4154_ = lean_array_uget_borrowed(v_x_4133_, v___x_4153_);
lean_inc(v___x_4154_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 2, v___x_4154_);
v___x_4156_ = v___x_4139_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4159_; 
v_reuseFailAlloc_4159_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4159_, 0, v_key_4135_);
lean_ctor_set(v_reuseFailAlloc_4159_, 1, v_value_4136_);
lean_ctor_set(v_reuseFailAlloc_4159_, 2, v___x_4154_);
v___x_4156_ = v_reuseFailAlloc_4159_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
lean_object* v___x_4157_; 
v___x_4157_ = lean_array_uset(v_x_4133_, v___x_4153_, v___x_4156_);
v_x_4133_ = v___x_4157_;
v_x_4134_ = v_tail_4137_;
goto _start;
}
}
}
else
{
return v_x_4133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(lean_object* v_i_4161_, lean_object* v_source_4162_, lean_object* v_target_4163_){
_start:
{
lean_object* v___x_4164_; uint8_t v___x_4165_; 
v___x_4164_ = lean_array_get_size(v_source_4162_);
v___x_4165_ = lean_nat_dec_lt(v_i_4161_, v___x_4164_);
if (v___x_4165_ == 0)
{
lean_dec_ref(v_source_4162_);
lean_dec(v_i_4161_);
return v_target_4163_;
}
else
{
lean_object* v_xs_4166_; lean_object* v_es_4167_; lean_object* v___x_4168_; lean_object* v_source_4169_; lean_object* v_target_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; 
v_xs_4166_ = lean_ensure_exclusive_array(v_source_4162_);
v_es_4167_ = lean_array_fget_borrowed(v_xs_4166_, v_i_4161_);
v___x_4168_ = lean_box(0);
v_source_4169_ = lean_array_fset_exclusive_no_dec(v_xs_4166_, v_i_4161_, v___x_4168_);
v_target_4170_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(v_target_4163_, v_es_4167_);
v___x_4171_ = lean_unsigned_to_nat(1u);
v___x_4172_ = lean_nat_add(v_i_4161_, v___x_4171_);
lean_dec(v_i_4161_);
v_i_4161_ = v___x_4172_;
v_source_4162_ = v_source_4169_;
v_target_4163_ = v_target_4170_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(lean_object* v_data_4174_){
_start:
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v_nbuckets_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; 
v___x_4175_ = lean_array_get_size(v_data_4174_);
v___x_4176_ = lean_unsigned_to_nat(2u);
v_nbuckets_4177_ = lean_nat_mul(v___x_4175_, v___x_4176_);
v___x_4178_ = lean_unsigned_to_nat(0u);
v___x_4179_ = lean_box(0);
v___x_4180_ = lean_mk_array(v_nbuckets_4177_, v___x_4179_);
v___x_4181_ = lean_array_propagate_mark(v_data_4174_, v___x_4180_);
v___x_4182_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(v___x_4178_, v_data_4174_, v___x_4181_);
return v___x_4182_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(lean_object* v_a_4183_, lean_object* v_x_4184_){
_start:
{
if (!lean_is_scalar(v_x_4184_))
{
lean_object* v_key_4186_; lean_object* v_tail_4187_; uint8_t v___x_4188_; 
v_key_4186_ = lean_ctor_get(v_x_4184_, 0);
v_tail_4187_ = lean_ctor_get(v_x_4184_, 2);
v___x_4188_ = l_Lean_Markdown_instBEqLinkLabel_beq(v_key_4186_, v_a_4183_);
if (v___x_4188_ == 0)
{
v_x_4184_ = v_tail_4187_;
goto _start;
}
else
{
return v___x_4188_;
}
}
else
{
uint8_t v___x_4185_; 
v___x_4185_ = 0;
return v___x_4185_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_4190_, lean_object* v_x_4191_){
_start:
{
uint8_t v_res_4192_; lean_object* v_r_4193_; 
v_res_4192_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4190_, v_x_4191_);
lean_dec(v_x_4191_);
lean_dec_ref(v_a_4190_);
v_r_4193_ = lean_box(v_res_4192_);
return v_r_4193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(lean_object* v_m_4194_, lean_object* v_a_4195_, lean_object* v_b_4196_){
_start:
{
lean_object* v_size_4197_; lean_object* v_buckets_4198_; lean_object* v___x_4199_; uint64_t v___x_4200_; uint64_t v___x_4201_; uint64_t v___x_4202_; uint64_t v_fold_4203_; uint64_t v___x_4204_; uint64_t v___x_4205_; uint64_t v___x_4206_; size_t v___x_4207_; size_t v___x_4208_; size_t v___x_4209_; size_t v___x_4210_; size_t v___x_4211_; lean_object* v_bkt_4212_; uint8_t v___x_4213_; 
v_size_4197_ = lean_ctor_get(v_m_4194_, 0);
v_buckets_4198_ = lean_ctor_get(v_m_4194_, 1);
v___x_4199_ = lean_array_get_size(v_buckets_4198_);
v___x_4200_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_a_4195_);
v___x_4201_ = 32ULL;
v___x_4202_ = lean_uint64_shift_right(v___x_4200_, v___x_4201_);
v_fold_4203_ = lean_uint64_xor(v___x_4200_, v___x_4202_);
v___x_4204_ = 16ULL;
v___x_4205_ = lean_uint64_shift_right(v_fold_4203_, v___x_4204_);
v___x_4206_ = lean_uint64_xor(v_fold_4203_, v___x_4205_);
v___x_4207_ = lean_uint64_to_usize(v___x_4206_);
v___x_4208_ = lean_usize_of_nat(v___x_4199_);
v___x_4209_ = ((size_t)1ULL);
v___x_4210_ = lean_usize_sub(v___x_4208_, v___x_4209_);
v___x_4211_ = lean_usize_land(v___x_4207_, v___x_4210_);
v_bkt_4212_ = lean_array_uget_borrowed(v_buckets_4198_, v___x_4211_);
v___x_4213_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4195_, v_bkt_4212_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4215_; uint8_t v_isShared_4216_; uint8_t v_isSharedCheck_4234_; 
lean_inc_ref(v_buckets_4198_);
lean_inc(v_size_4197_);
v_isSharedCheck_4234_ = !lean_is_exclusive(v_m_4194_);
if (v_isSharedCheck_4234_ == 0)
{
lean_object* v_unused_4235_; lean_object* v_unused_4236_; 
v_unused_4235_ = lean_ctor_get(v_m_4194_, 1);
lean_dec(v_unused_4235_);
v_unused_4236_ = lean_ctor_get(v_m_4194_, 0);
lean_dec(v_unused_4236_);
v___x_4215_ = v_m_4194_;
v_isShared_4216_ = v_isSharedCheck_4234_;
goto v_resetjp_4214_;
}
else
{
lean_dec(v_m_4194_);
v___x_4215_ = lean_box(0);
v_isShared_4216_ = v_isSharedCheck_4234_;
goto v_resetjp_4214_;
}
v_resetjp_4214_:
{
lean_object* v___x_4217_; lean_object* v_size_x27_4218_; lean_object* v___x_4219_; lean_object* v_buckets_x27_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; uint8_t v___x_4226_; 
v___x_4217_ = lean_unsigned_to_nat(1u);
v_size_x27_4218_ = lean_nat_add(v_size_4197_, v___x_4217_);
lean_dec(v_size_4197_);
lean_inc(v_bkt_4212_);
v___x_4219_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4219_, 0, v_a_4195_);
lean_ctor_set(v___x_4219_, 1, v_b_4196_);
lean_ctor_set(v___x_4219_, 2, v_bkt_4212_);
v_buckets_x27_4220_ = lean_array_uset(v_buckets_4198_, v___x_4211_, v___x_4219_);
v___x_4221_ = lean_unsigned_to_nat(4u);
v___x_4222_ = lean_nat_mul(v_size_x27_4218_, v___x_4221_);
v___x_4223_ = lean_unsigned_to_nat(3u);
v___x_4224_ = lean_nat_div(v___x_4222_, v___x_4223_);
lean_dec(v___x_4222_);
v___x_4225_ = lean_array_get_size(v_buckets_x27_4220_);
v___x_4226_ = lean_nat_dec_le(v___x_4224_, v___x_4225_);
lean_dec(v___x_4224_);
if (v___x_4226_ == 0)
{
lean_object* v_val_4227_; lean_object* v___x_4229_; 
v_val_4227_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_buckets_x27_4220_);
if (v_isShared_4216_ == 0)
{
lean_ctor_set(v___x_4215_, 1, v_val_4227_);
lean_ctor_set(v___x_4215_, 0, v_size_x27_4218_);
v___x_4229_ = v___x_4215_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_size_x27_4218_);
lean_ctor_set(v_reuseFailAlloc_4230_, 1, v_val_4227_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
else
{
lean_object* v___x_4232_; 
if (v_isShared_4216_ == 0)
{
lean_ctor_set(v___x_4215_, 1, v_buckets_x27_4220_);
lean_ctor_set(v___x_4215_, 0, v_size_x27_4218_);
v___x_4232_ = v___x_4215_;
goto v_reusejp_4231_;
}
else
{
lean_object* v_reuseFailAlloc_4233_; 
v_reuseFailAlloc_4233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4233_, 0, v_size_x27_4218_);
lean_ctor_set(v_reuseFailAlloc_4233_, 1, v_buckets_x27_4220_);
v___x_4232_ = v_reuseFailAlloc_4233_;
goto v_reusejp_4231_;
}
v_reusejp_4231_:
{
return v___x_4232_;
}
}
}
}
else
{
lean_dec(v_b_4196_);
lean_dec_ref(v_a_4195_);
return v_m_4194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(lean_object* v_s_4237_, lean_object* v_as_4238_, size_t v_i_4239_, size_t v_stop_4240_, lean_object* v_b_4241_, lean_object* v___y_4242_){
_start:
{
lean_object* v_fst_4244_; lean_object* v_snd_4245_; lean_object* v___y_4250_; uint8_t v___x_4253_; 
v___x_4253_ = lean_usize_dec_eq(v_i_4239_, v_stop_4240_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; 
v___x_4254_ = lean_array_uget(v_as_4238_, v_i_4239_);
switch(lean_obj_tag(v___x_4254_))
{
case 9:
{
lean_object* v_m_4255_; lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4266_; 
v_m_4255_ = lean_ctor_get(v___x_4254_, 0);
v_isSharedCheck_4266_ = !lean_is_exclusive(v___x_4254_);
if (v_isSharedCheck_4266_ == 0)
{
v___x_4257_ = v___x_4254_;
v_isShared_4258_ = v_isSharedCheck_4266_;
goto v_resetjp_4256_;
}
else
{
lean_inc(v_m_4255_);
lean_dec(v___x_4254_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4266_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
lean_object* v_label_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4263_; 
v_label_4259_ = lean_ctor_get(v_m_4255_, 1);
v___x_4260_ = lean_box(0);
v___x_4261_ = l_Lean_Markdown_normalizeLabel(v_s_4237_, v_label_4259_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set_tag(v___x_4257_, 0);
v___x_4263_ = v___x_4257_;
goto v_reusejp_4262_;
}
else
{
lean_object* v_reuseFailAlloc_4265_; 
v_reuseFailAlloc_4265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4265_, 0, v_m_4255_);
v___x_4263_ = v_reuseFailAlloc_4265_;
goto v_reusejp_4262_;
}
v_reusejp_4262_:
{
lean_object* v___x_4264_; 
v___x_4264_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v___y_4242_, v___x_4261_, v___x_4263_);
v_fst_4244_ = v___x_4260_;
v_snd_4245_ = v___x_4264_;
goto v___jp_4243_;
}
}
}
case 6:
{
lean_object* v_children_4267_; lean_object* v___x_4268_; 
v_children_4267_ = lean_ctor_get(v___x_4254_, 1);
lean_inc_ref(v_children_4267_);
lean_dec_ref_known(v___x_4254_, 2);
v___x_4268_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4237_, v_children_4267_, v___y_4242_);
lean_dec_ref(v_children_4267_);
v___y_4250_ = v___x_4268_;
goto v___jp_4249_;
}
case 7:
{
lean_object* v_items_4269_; lean_object* v___x_4270_; 
v_items_4269_ = lean_ctor_get(v___x_4254_, 1);
lean_inc_ref(v_items_4269_);
lean_dec_ref_known(v___x_4254_, 2);
v___x_4270_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4237_, v_items_4269_, v___y_4242_);
lean_dec_ref(v_items_4269_);
v___y_4250_ = v___x_4270_;
goto v___jp_4249_;
}
case 8:
{
lean_object* v_children_4271_; lean_object* v___x_4272_; 
v_children_4271_ = lean_ctor_get(v___x_4254_, 1);
lean_inc_ref(v_children_4271_);
lean_dec_ref_known(v___x_4254_, 2);
v___x_4272_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4237_, v_children_4271_, v___y_4242_);
lean_dec_ref(v_children_4271_);
v___y_4250_ = v___x_4272_;
goto v___jp_4249_;
}
default: 
{
lean_object* v___x_4273_; 
lean_dec(v___x_4254_);
v___x_4273_ = lean_box(0);
v_fst_4244_ = v___x_4273_;
v_snd_4245_ = v___y_4242_;
goto v___jp_4243_;
}
}
}
else
{
lean_object* v___x_4274_; 
v___x_4274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4274_, 0, v_b_4241_);
lean_ctor_set(v___x_4274_, 1, v___y_4242_);
return v___x_4274_;
}
v___jp_4243_:
{
size_t v___x_4246_; size_t v___x_4247_; 
v___x_4246_ = ((size_t)1ULL);
v___x_4247_ = lean_usize_add(v_i_4239_, v___x_4246_);
v_i_4239_ = v___x_4247_;
v_b_4241_ = v_fst_4244_;
v___y_4242_ = v_snd_4245_;
goto _start;
}
v___jp_4249_:
{
lean_object* v_fst_4251_; lean_object* v_snd_4252_; 
v_fst_4251_ = lean_ctor_get(v___y_4250_, 0);
lean_inc(v_fst_4251_);
v_snd_4252_ = lean_ctor_get(v___y_4250_, 1);
lean_inc(v_snd_4252_);
lean_dec_ref(v___y_4250_);
v_fst_4244_ = v_fst_4251_;
v_snd_4245_ = v_snd_4252_;
goto v___jp_4243_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(lean_object* v_s_4275_, lean_object* v_bs_4276_, lean_object* v_a_4277_){
_start:
{
lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; uint8_t v___x_4281_; 
v___x_4278_ = lean_unsigned_to_nat(0u);
v___x_4279_ = lean_array_get_size(v_bs_4276_);
v___x_4280_ = lean_box(0);
v___x_4281_ = lean_nat_dec_lt(v___x_4278_, v___x_4279_);
if (v___x_4281_ == 0)
{
lean_object* v___x_4282_; 
v___x_4282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4280_);
lean_ctor_set(v___x_4282_, 1, v_a_4277_);
return v___x_4282_;
}
else
{
size_t v___x_4283_; size_t v___x_4284_; lean_object* v___x_4285_; 
v___x_4283_ = ((size_t)0ULL);
v___x_4284_ = lean_usize_of_nat(v___x_4279_);
v___x_4285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(v_s_4275_, v_bs_4276_, v___x_4283_, v___x_4284_, v___x_4280_, v_a_4277_);
return v___x_4285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go___boxed(lean_object* v_s_4286_, lean_object* v_bs_4287_, lean_object* v_a_4288_){
_start:
{
lean_object* v_res_4289_; 
v_res_4289_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4286_, v_bs_4287_, v_a_4288_);
lean_dec_ref(v_bs_4287_);
lean_dec_ref(v_s_4286_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1___boxed(lean_object* v_s_4290_, lean_object* v_as_4291_, lean_object* v_i_4292_, lean_object* v_stop_4293_, lean_object* v_b_4294_, lean_object* v___y_4295_){
_start:
{
size_t v_i_boxed_4296_; size_t v_stop_boxed_4297_; lean_object* v_res_4298_; 
v_i_boxed_4296_ = lean_unbox_usize(v_i_4292_);
lean_dec(v_i_4292_);
v_stop_boxed_4297_ = lean_unbox_usize(v_stop_4293_);
lean_dec(v_stop_4293_);
v_res_4298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__1(v_s_4290_, v_as_4291_, v_i_boxed_4296_, v_stop_boxed_4297_, v_b_4294_, v___y_4295_);
lean_dec_ref(v_as_4291_);
lean_dec_ref(v_s_4290_);
return v_res_4298_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0(lean_object* v_00_u03b2_4299_, lean_object* v_m_4300_, lean_object* v_a_4301_, lean_object* v_b_4302_){
_start:
{
lean_object* v___x_4303_; 
v___x_4303_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_m_4300_, v_a_4301_, v_b_4302_);
return v___x_4303_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0(lean_object* v_00_u03b2_4304_, lean_object* v_a_4305_, lean_object* v_x_4306_){
_start:
{
uint8_t v___x_4307_; 
v___x_4307_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4305_, v_x_4306_);
return v___x_4307_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4308_, lean_object* v_a_4309_, lean_object* v_x_4310_){
_start:
{
uint8_t v_res_4311_; lean_object* v_r_4312_; 
v_res_4311_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0(v_00_u03b2_4308_, v_a_4309_, v_x_4310_);
lean_dec(v_x_4310_);
lean_dec_ref(v_a_4309_);
v_r_4312_ = lean_box(v_res_4311_);
return v_r_4312_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1(lean_object* v_00_u03b2_4313_, lean_object* v_data_4314_){
_start:
{
lean_object* v___x_4315_; 
v___x_4315_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_data_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_4316_, lean_object* v_i_4317_, lean_object* v_source_4318_, lean_object* v_target_4319_){
_start:
{
lean_object* v___x_4320_; 
v___x_4320_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2___redArg(v_i_4317_, v_source_4318_, v_target_4319_);
return v___x_4320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_4321_, lean_object* v_x_4322_, lean_object* v_x_4323_){
_start:
{
lean_object* v___x_4324_; 
v___x_4324_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1_spec__2_spec__4___redArg(v_x_4322_, v_x_4323_);
return v___x_4324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(lean_object* v_hi_4325_, lean_object* v_pivot_4326_, lean_object* v_as_4327_, lean_object* v_i_4328_, lean_object* v_k_4329_){
_start:
{
uint8_t v___x_4330_; 
v___x_4330_ = lean_nat_dec_lt(v_k_4329_, v_hi_4325_);
if (v___x_4330_ == 0)
{
lean_object* v___x_4331_; lean_object* v___x_4332_; 
lean_dec(v_k_4329_);
v___x_4331_ = lean_array_fswap(v_as_4327_, v_i_4328_, v_hi_4325_);
v___x_4332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4332_, 0, v_i_4328_);
lean_ctor_set(v___x_4332_, 1, v___x_4331_);
return v___x_4332_;
}
else
{
lean_object* v___x_4333_; lean_object* v_fst_4334_; lean_object* v_fst_4335_; uint8_t v___x_4336_; 
v___x_4333_ = lean_array_fget_borrowed(v_as_4327_, v_k_4329_);
v_fst_4334_ = lean_ctor_get(v___x_4333_, 0);
v_fst_4335_ = lean_ctor_get(v_pivot_4326_, 0);
v___x_4336_ = lean_string_dec_lt(v_fst_4334_, v_fst_4335_);
if (v___x_4336_ == 0)
{
lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4337_ = lean_unsigned_to_nat(1u);
v___x_4338_ = lean_nat_add(v_k_4329_, v___x_4337_);
lean_dec(v_k_4329_);
v_k_4329_ = v___x_4338_;
goto _start;
}
else
{
lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; 
v___x_4340_ = lean_array_fswap(v_as_4327_, v_i_4328_, v_k_4329_);
v___x_4341_ = lean_unsigned_to_nat(1u);
v___x_4342_ = lean_nat_add(v_i_4328_, v___x_4341_);
lean_dec(v_i_4328_);
v___x_4343_ = lean_nat_add(v_k_4329_, v___x_4341_);
lean_dec(v_k_4329_);
v_as_4327_ = v___x_4340_;
v_i_4328_ = v___x_4342_;
v_k_4329_ = v___x_4343_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg___boxed(lean_object* v_hi_4345_, lean_object* v_pivot_4346_, lean_object* v_as_4347_, lean_object* v_i_4348_, lean_object* v_k_4349_){
_start:
{
lean_object* v_res_4350_; 
v_res_4350_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4345_, v_pivot_4346_, v_as_4347_, v_i_4348_, v_k_4349_);
lean_dec_ref(v_pivot_4346_);
lean_dec(v_hi_4345_);
return v_res_4350_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(lean_object* v_x1_4351_, lean_object* v_x2_4352_){
_start:
{
lean_object* v_fst_4353_; lean_object* v_fst_4354_; uint8_t v___x_4355_; 
v_fst_4353_ = lean_ctor_get(v_x1_4351_, 0);
v_fst_4354_ = lean_ctor_get(v_x2_4352_, 0);
v___x_4355_ = lean_string_dec_lt(v_fst_4353_, v_fst_4354_);
return v___x_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0___boxed(lean_object* v_x1_4356_, lean_object* v_x2_4357_){
_start:
{
uint8_t v_res_4358_; lean_object* v_r_4359_; 
v_res_4358_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v_x1_4356_, v_x2_4357_);
lean_dec_ref(v_x2_4357_);
lean_dec_ref(v_x1_4356_);
v_r_4359_ = lean_box(v_res_4358_);
return v_r_4359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(lean_object* v_n_4360_, lean_object* v_as_4361_, lean_object* v_lo_4362_, lean_object* v_hi_4363_){
_start:
{
lean_object* v___y_4365_; uint8_t v___x_4375_; 
v___x_4375_ = lean_nat_dec_lt(v_lo_4362_, v_hi_4363_);
if (v___x_4375_ == 0)
{
lean_dec(v_lo_4362_);
return v_as_4361_;
}
else
{
lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v_mid_4378_; lean_object* v___y_4380_; lean_object* v___y_4386_; lean_object* v___x_4391_; lean_object* v___x_4392_; uint8_t v___x_4393_; 
v___x_4376_ = lean_nat_add(v_lo_4362_, v_hi_4363_);
v___x_4377_ = lean_unsigned_to_nat(1u);
v_mid_4378_ = lean_nat_shiftr(v___x_4376_, v___x_4377_);
lean_dec(v___x_4376_);
v___x_4391_ = lean_array_fget_borrowed(v_as_4361_, v_mid_4378_);
v___x_4392_ = lean_array_fget_borrowed(v_as_4361_, v_lo_4362_);
v___x_4393_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4391_, v___x_4392_);
if (v___x_4393_ == 0)
{
v___y_4386_ = v_as_4361_;
goto v___jp_4385_;
}
else
{
lean_object* v___x_4394_; 
v___x_4394_ = lean_array_fswap(v_as_4361_, v_lo_4362_, v_mid_4378_);
v___y_4386_ = v___x_4394_;
goto v___jp_4385_;
}
v___jp_4379_:
{
lean_object* v___x_4381_; lean_object* v___x_4382_; uint8_t v___x_4383_; 
v___x_4381_ = lean_array_fget_borrowed(v___y_4380_, v_mid_4378_);
v___x_4382_ = lean_array_fget_borrowed(v___y_4380_, v_hi_4363_);
v___x_4383_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4381_, v___x_4382_);
if (v___x_4383_ == 0)
{
lean_dec(v_mid_4378_);
v___y_4365_ = v___y_4380_;
goto v___jp_4364_;
}
else
{
lean_object* v___x_4384_; 
v___x_4384_ = lean_array_fswap(v___y_4380_, v_mid_4378_, v_hi_4363_);
lean_dec(v_mid_4378_);
v___y_4365_ = v___x_4384_;
goto v___jp_4364_;
}
}
v___jp_4385_:
{
lean_object* v___x_4387_; lean_object* v___x_4388_; uint8_t v___x_4389_; 
v___x_4387_ = lean_array_fget_borrowed(v___y_4386_, v_hi_4363_);
v___x_4388_ = lean_array_fget_borrowed(v___y_4386_, v_lo_4362_);
v___x_4389_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___lam__0(v___x_4387_, v___x_4388_);
if (v___x_4389_ == 0)
{
v___y_4380_ = v___y_4386_;
goto v___jp_4379_;
}
else
{
lean_object* v___x_4390_; 
v___x_4390_ = lean_array_fswap(v___y_4386_, v_lo_4362_, v_hi_4363_);
v___y_4380_ = v___x_4390_;
goto v___jp_4379_;
}
}
}
v___jp_4364_:
{
lean_object* v_pivot_4366_; lean_object* v___x_4367_; lean_object* v_fst_4368_; lean_object* v_snd_4369_; uint8_t v___x_4370_; 
v_pivot_4366_ = lean_array_fget(v___y_4365_, v_hi_4363_);
lean_inc_n(v_lo_4362_, 2);
v___x_4367_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4363_, v_pivot_4366_, v___y_4365_, v_lo_4362_, v_lo_4362_);
lean_dec(v_pivot_4366_);
v_fst_4368_ = lean_ctor_get(v___x_4367_, 0);
lean_inc(v_fst_4368_);
v_snd_4369_ = lean_ctor_get(v___x_4367_, 1);
lean_inc(v_snd_4369_);
lean_dec_ref(v___x_4367_);
v___x_4370_ = lean_nat_dec_le(v_hi_4363_, v_fst_4368_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; 
v___x_4371_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4360_, v_snd_4369_, v_lo_4362_, v_fst_4368_);
v___x_4372_ = lean_unsigned_to_nat(1u);
v___x_4373_ = lean_nat_add(v_fst_4368_, v___x_4372_);
lean_dec(v_fst_4368_);
v_as_4361_ = v___x_4371_;
v_lo_4362_ = v___x_4373_;
goto _start;
}
else
{
lean_dec(v_fst_4368_);
lean_dec(v_lo_4362_);
return v_snd_4369_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg___boxed(lean_object* v_n_4395_, lean_object* v_as_4396_, lean_object* v_lo_4397_, lean_object* v_hi_4398_){
_start:
{
lean_object* v_res_4399_; 
v_res_4399_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4395_, v_as_4396_, v_lo_4397_, v_hi_4398_);
lean_dec(v_hi_4398_);
lean_dec(v_n_4395_);
return v_res_4399_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(lean_object* v_x_4400_, lean_object* v_x_4401_){
_start:
{
if (!lean_is_scalar(v_x_4401_))
{
lean_object* v_key_4402_; lean_object* v_value_4403_; lean_object* v_tail_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
v_key_4402_ = lean_ctor_get(v_x_4401_, 0);
v_value_4403_ = lean_ctor_get(v_x_4401_, 1);
v_tail_4404_ = lean_ctor_get(v_x_4401_, 2);
lean_inc(v_value_4403_);
lean_inc(v_key_4402_);
v___x_4405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4405_, 0, v_key_4402_);
lean_ctor_set(v___x_4405_, 1, v_value_4403_);
v___x_4406_ = lean_array_push(v_x_4400_, v___x_4405_);
v_x_4400_ = v___x_4406_;
v_x_4401_ = v_tail_4404_;
goto _start;
}
else
{
return v_x_4400_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5___boxed(lean_object* v_x_4408_, lean_object* v_x_4409_){
_start:
{
lean_object* v_res_4410_; 
v_res_4410_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(v_x_4408_, v_x_4409_);
lean_dec(v_x_4409_);
return v_res_4410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(lean_object* v_as_4411_, size_t v_i_4412_, size_t v_stop_4413_, lean_object* v_b_4414_){
_start:
{
uint8_t v___x_4415_; 
v___x_4415_ = lean_usize_dec_eq(v_i_4412_, v_stop_4413_);
if (v___x_4415_ == 0)
{
lean_object* v___x_4416_; lean_object* v___x_4417_; size_t v___x_4418_; size_t v___x_4419_; 
v___x_4416_ = lean_array_uget_borrowed(v_as_4411_, v_i_4412_);
v___x_4417_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__5(v_b_4414_, v___x_4416_);
v___x_4418_ = ((size_t)1ULL);
v___x_4419_ = lean_usize_add(v_i_4412_, v___x_4418_);
v_i_4412_ = v___x_4419_;
v_b_4414_ = v___x_4417_;
goto _start;
}
else
{
return v_b_4414_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6___boxed(lean_object* v_as_4421_, lean_object* v_i_4422_, lean_object* v_stop_4423_, lean_object* v_b_4424_){
_start:
{
size_t v_i_boxed_4425_; size_t v_stop_boxed_4426_; lean_object* v_res_4427_; 
v_i_boxed_4425_ = lean_unbox_usize(v_i_4422_);
lean_dec(v_i_4422_);
v_stop_boxed_4426_ = lean_unbox_usize(v_stop_4423_);
lean_dec(v_stop_4423_);
v_res_4427_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(v_as_4421_, v_i_boxed_4425_, v_stop_boxed_4426_, v_b_4424_);
lean_dec_ref(v_as_4421_);
return v_res_4427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(lean_object* v_as_4428_, size_t v_i_4429_, size_t v_stop_4430_, lean_object* v_b_4431_){
_start:
{
uint8_t v___x_4432_; 
v___x_4432_ = lean_usize_dec_eq(v_i_4429_, v_stop_4430_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; lean_object* v_fst_4434_; lean_object* v_snd_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; size_t v___x_4438_; size_t v___x_4439_; 
v___x_4433_ = lean_array_uget_borrowed(v_as_4428_, v_i_4429_);
v_fst_4434_ = lean_ctor_get(v___x_4433_, 0);
v_snd_4435_ = lean_ctor_get(v___x_4433_, 1);
lean_inc(v_fst_4434_);
v___x_4436_ = l_Lean_Markdown_LinkLabel_ofString(v_fst_4434_);
lean_inc(v_snd_4435_);
v___x_4437_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_b_4431_, v___x_4436_, v_snd_4435_);
v___x_4438_ = ((size_t)1ULL);
v___x_4439_ = lean_usize_add(v_i_4429_, v___x_4438_);
v_i_4429_ = v___x_4439_;
v_b_4431_ = v___x_4437_;
goto _start;
}
else
{
return v_b_4431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3___boxed(lean_object* v_as_4441_, lean_object* v_i_4442_, lean_object* v_stop_4443_, lean_object* v_b_4444_){
_start:
{
size_t v_i_boxed_4445_; size_t v_stop_boxed_4446_; lean_object* v_res_4447_; 
v_i_boxed_4445_ = lean_unbox_usize(v_i_4442_);
lean_dec(v_i_4442_);
v_stop_boxed_4446_ = lean_unbox_usize(v_stop_4443_);
lean_dec(v_stop_4443_);
v_res_4447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(v_as_4441_, v_i_boxed_4445_, v_stop_boxed_4446_, v_b_4444_);
lean_dec_ref(v_as_4441_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(lean_object* v_a_4448_, lean_object* v_b_4449_, lean_object* v_x_4450_){
_start:
{
if (!lean_is_scalar(v_x_4450_))
{
lean_object* v_key_4451_; lean_object* v_value_4452_; lean_object* v_tail_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4465_; 
v_key_4451_ = lean_ctor_get(v_x_4450_, 0);
v_value_4452_ = lean_ctor_get(v_x_4450_, 1);
v_tail_4453_ = lean_ctor_get(v_x_4450_, 2);
v_isSharedCheck_4465_ = !lean_is_exclusive(v_x_4450_);
if (v_isSharedCheck_4465_ == 0)
{
v___x_4455_ = v_x_4450_;
v_isShared_4456_ = v_isSharedCheck_4465_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_tail_4453_);
lean_inc(v_value_4452_);
lean_inc(v_key_4451_);
lean_dec(v_x_4450_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4465_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
uint8_t v___x_4457_; 
v___x_4457_ = l_Lean_Markdown_instBEqLinkLabel_beq(v_key_4451_, v_a_4448_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; lean_object* v___x_4460_; 
v___x_4458_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4448_, v_b_4449_, v_tail_4453_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 2, v___x_4458_);
v___x_4460_ = v___x_4455_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v_key_4451_);
lean_ctor_set(v_reuseFailAlloc_4461_, 1, v_value_4452_);
lean_ctor_set(v_reuseFailAlloc_4461_, 2, v___x_4458_);
v___x_4460_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
return v___x_4460_;
}
}
else
{
lean_object* v___x_4463_; 
lean_dec(v_value_4452_);
lean_dec(v_key_4451_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 1, v_b_4449_);
lean_ctor_set(v___x_4455_, 0, v_a_4448_);
v___x_4463_ = v___x_4455_;
goto v_reusejp_4462_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v_a_4448_);
lean_ctor_set(v_reuseFailAlloc_4464_, 1, v_b_4449_);
lean_ctor_set(v_reuseFailAlloc_4464_, 2, v_tail_4453_);
v___x_4463_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4462_;
}
v_reusejp_4462_:
{
return v___x_4463_;
}
}
}
}
else
{
lean_dec(v_b_4449_);
lean_dec_ref(v_a_4448_);
return v_x_4450_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(lean_object* v_m_4466_, lean_object* v_a_4467_, lean_object* v_b_4468_){
_start:
{
lean_object* v_size_4469_; lean_object* v_buckets_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4513_; 
v_size_4469_ = lean_ctor_get(v_m_4466_, 0);
v_buckets_4470_ = lean_ctor_get(v_m_4466_, 1);
v_isSharedCheck_4513_ = !lean_is_exclusive(v_m_4466_);
if (v_isSharedCheck_4513_ == 0)
{
v___x_4472_ = v_m_4466_;
v_isShared_4473_ = v_isSharedCheck_4513_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_buckets_4470_);
lean_inc(v_size_4469_);
lean_dec(v_m_4466_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4513_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4474_; uint64_t v___x_4475_; uint64_t v___x_4476_; uint64_t v___x_4477_; uint64_t v_fold_4478_; uint64_t v___x_4479_; uint64_t v___x_4480_; uint64_t v___x_4481_; size_t v___x_4482_; size_t v___x_4483_; size_t v___x_4484_; size_t v___x_4485_; size_t v___x_4486_; lean_object* v_bkt_4487_; uint8_t v___x_4488_; 
v___x_4474_ = lean_array_get_size(v_buckets_4470_);
v___x_4475_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_a_4467_);
v___x_4476_ = 32ULL;
v___x_4477_ = lean_uint64_shift_right(v___x_4475_, v___x_4476_);
v_fold_4478_ = lean_uint64_xor(v___x_4475_, v___x_4477_);
v___x_4479_ = 16ULL;
v___x_4480_ = lean_uint64_shift_right(v_fold_4478_, v___x_4479_);
v___x_4481_ = lean_uint64_xor(v_fold_4478_, v___x_4480_);
v___x_4482_ = lean_uint64_to_usize(v___x_4481_);
v___x_4483_ = lean_usize_of_nat(v___x_4474_);
v___x_4484_ = ((size_t)1ULL);
v___x_4485_ = lean_usize_sub(v___x_4483_, v___x_4484_);
v___x_4486_ = lean_usize_land(v___x_4482_, v___x_4485_);
v_bkt_4487_ = lean_array_uget_borrowed(v_buckets_4470_, v___x_4486_);
v___x_4488_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__0___redArg(v_a_4467_, v_bkt_4487_);
if (v___x_4488_ == 0)
{
lean_object* v___x_4489_; lean_object* v_size_x27_4490_; lean_object* v___x_4491_; lean_object* v_buckets_x27_4492_; lean_object* v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; uint8_t v___x_4498_; 
v___x_4489_ = lean_unsigned_to_nat(1u);
v_size_x27_4490_ = lean_nat_add(v_size_4469_, v___x_4489_);
lean_dec(v_size_4469_);
lean_inc(v_bkt_4487_);
v___x_4491_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4491_, 0, v_a_4467_);
lean_ctor_set(v___x_4491_, 1, v_b_4468_);
lean_ctor_set(v___x_4491_, 2, v_bkt_4487_);
v_buckets_x27_4492_ = lean_array_uset(v_buckets_4470_, v___x_4486_, v___x_4491_);
v___x_4493_ = lean_unsigned_to_nat(4u);
v___x_4494_ = lean_nat_mul(v_size_x27_4490_, v___x_4493_);
v___x_4495_ = lean_unsigned_to_nat(3u);
v___x_4496_ = lean_nat_div(v___x_4494_, v___x_4495_);
lean_dec(v___x_4494_);
v___x_4497_ = lean_array_get_size(v_buckets_x27_4492_);
v___x_4498_ = lean_nat_dec_le(v___x_4496_, v___x_4497_);
lean_dec(v___x_4496_);
if (v___x_4498_ == 0)
{
lean_object* v_val_4499_; lean_object* v___x_4501_; 
v_val_4499_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0_spec__1___redArg(v_buckets_x27_4492_);
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 1, v_val_4499_);
lean_ctor_set(v___x_4472_, 0, v_size_x27_4490_);
v___x_4501_ = v___x_4472_;
goto v_reusejp_4500_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v_size_x27_4490_);
lean_ctor_set(v_reuseFailAlloc_4502_, 1, v_val_4499_);
v___x_4501_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4500_;
}
v_reusejp_4500_:
{
return v___x_4501_;
}
}
else
{
lean_object* v___x_4504_; 
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 1, v_buckets_x27_4492_);
lean_ctor_set(v___x_4472_, 0, v_size_x27_4490_);
v___x_4504_ = v___x_4472_;
goto v_reusejp_4503_;
}
else
{
lean_object* v_reuseFailAlloc_4505_; 
v_reuseFailAlloc_4505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4505_, 0, v_size_x27_4490_);
lean_ctor_set(v_reuseFailAlloc_4505_, 1, v_buckets_x27_4492_);
v___x_4504_ = v_reuseFailAlloc_4505_;
goto v_reusejp_4503_;
}
v_reusejp_4503_:
{
return v___x_4504_;
}
}
}
else
{
lean_object* v___x_4506_; lean_object* v_buckets_x27_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4511_; 
lean_inc(v_bkt_4487_);
v___x_4506_ = lean_box(0);
v_buckets_x27_4507_ = lean_array_uset(v_buckets_4470_, v___x_4486_, v___x_4506_);
v___x_4508_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4467_, v_b_4468_, v_bkt_4487_);
v___x_4509_ = lean_array_uset(v_buckets_x27_4507_, v___x_4486_, v___x_4508_);
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 1, v___x_4509_);
v___x_4511_ = v___x_4472_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4512_; 
v_reuseFailAlloc_4512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4512_, 0, v_size_4469_);
lean_ctor_set(v_reuseFailAlloc_4512_, 1, v___x_4509_);
v___x_4511_ = v_reuseFailAlloc_4512_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
return v___x_4511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(lean_object* v_x_4514_, lean_object* v_x_4515_){
_start:
{
if (!lean_is_scalar(v_x_4515_))
{
lean_object* v_value_4516_; uint8_t v_overrideDocument_4517_; 
v_value_4516_ = lean_ctor_get(v_x_4515_, 1);
lean_inc(v_value_4516_);
v_overrideDocument_4517_ = lean_ctor_get_uint8(v_value_4516_, sizeof(void*)*2);
if (v_overrideDocument_4517_ == 0)
{
lean_object* v_key_4518_; lean_object* v_tail_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; 
v_key_4518_ = lean_ctor_get(v_x_4515_, 0);
lean_inc(v_key_4518_);
v_tail_4519_ = lean_ctor_get(v_x_4515_, 2);
lean_inc(v_tail_4519_);
lean_dec_ref_known(v_x_4515_, 3);
v___x_4520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4520_, 0, v_value_4516_);
v___x_4521_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go_spec__0___redArg(v_x_4514_, v_key_4518_, v___x_4520_);
v_x_4514_ = v___x_4521_;
v_x_4515_ = v_tail_4519_;
goto _start;
}
else
{
lean_object* v_key_4523_; lean_object* v_tail_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; 
v_key_4523_ = lean_ctor_get(v_x_4515_, 0);
lean_inc(v_key_4523_);
v_tail_4524_ = lean_ctor_get(v_x_4515_, 2);
lean_inc(v_tail_4524_);
lean_dec_ref_known(v_x_4515_, 3);
v___x_4525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4525_, 0, v_value_4516_);
v___x_4526_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(v_x_4514_, v_key_4523_, v___x_4525_);
v_x_4514_ = v___x_4526_;
v_x_4515_ = v_tail_4524_;
goto _start;
}
}
else
{
return v_x_4514_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(lean_object* v_s_4528_, lean_object* v_as_4529_, size_t v_i_4530_, size_t v_stop_4531_, lean_object* v_b_4532_){
_start:
{
uint8_t v___x_4533_; 
v___x_4533_ = lean_usize_dec_eq(v_i_4530_, v_stop_4531_);
if (v___x_4533_ == 0)
{
lean_object* v___x_4534_; lean_object* v___x_4535_; size_t v___x_4536_; size_t v___x_4537_; 
v___x_4534_ = lean_array_uget_borrowed(v_as_4529_, v_i_4530_);
lean_inc(v___x_4534_);
v___x_4535_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(v_b_4532_, v___x_4534_);
v___x_4536_ = ((size_t)1ULL);
v___x_4537_ = lean_usize_add(v_i_4530_, v___x_4536_);
v_i_4530_ = v___x_4537_;
v_b_4532_ = v___x_4535_;
goto _start;
}
else
{
return v_b_4532_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2___boxed(lean_object* v_s_4539_, lean_object* v_as_4540_, lean_object* v_i_4541_, lean_object* v_stop_4542_, lean_object* v_b_4543_){
_start:
{
size_t v_i_boxed_4544_; size_t v_stop_boxed_4545_; lean_object* v_res_4546_; 
v_i_boxed_4544_ = lean_unbox_usize(v_i_4541_);
lean_dec(v_i_4541_);
v_stop_boxed_4545_ = lean_unbox_usize(v_stop_4542_);
lean_dec(v_stop_4542_);
v_res_4546_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(v_s_4539_, v_as_4540_, v_i_boxed_4544_, v_stop_boxed_4545_, v_b_4543_);
lean_dec_ref(v_as_4540_);
lean_dec_ref(v_s_4539_);
return v_res_4546_;
}
}
static lean_object* _init_l_Lean_Markdown_buildRefTable___closed__0(void){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4547_ = lean_box(0);
v___x_4548_ = lean_unsigned_to_nat(16u);
v___x_4549_ = lean_mk_array(v___x_4548_, v___x_4547_);
return v___x_4549_;
}
}
static lean_object* _init_l_Lean_Markdown_buildRefTable___closed__1(void){
_start:
{
lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; 
v___x_4550_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__0, &l_Lean_Markdown_buildRefTable___closed__0_once, _init_l_Lean_Markdown_buildRefTable___closed__0);
v___x_4551_ = lean_unsigned_to_nat(0u);
v___x_4552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4552_, 0, v___x_4551_);
lean_ctor_set(v___x_4552_, 1, v___x_4550_);
return v___x_4552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable(lean_object* v_s_4553_, lean_object* v_blocks_4554_, lean_object* v_externalRefs_4555_){
_start:
{
lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v_snd_4560_; lean_object* v_buckets_4562_; lean_object* v___y_4569_; lean_object* v___y_4577_; lean_object* v___y_4578_; lean_object* v___y_4579_; lean_object* v___y_4580_; lean_object* v___y_4583_; lean_object* v___y_4584_; lean_object* v___y_4585_; lean_object* v___y_4586_; lean_object* v___y_4589_; lean_object* v_size_4595_; lean_object* v_buckets_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; uint8_t v___x_4599_; 
v___x_4556_ = lean_unsigned_to_nat(0u);
v___x_4557_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__0, &l_Lean_Markdown_buildRefTable___closed__0_once, _init_l_Lean_Markdown_buildRefTable___closed__0);
v___x_4558_ = lean_obj_once(&l_Lean_Markdown_buildRefTable___closed__1, &l_Lean_Markdown_buildRefTable___closed__1_once, _init_l_Lean_Markdown_buildRefTable___closed__1);
v___x_4559_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_buildRefTable_go(v_s_4553_, v_blocks_4554_, v___x_4558_);
v_snd_4560_ = lean_ctor_get(v___x_4559_, 1);
lean_inc(v_snd_4560_);
lean_dec_ref(v___x_4559_);
v_size_4595_ = lean_ctor_get(v_externalRefs_4555_, 0);
v_buckets_4596_ = lean_ctor_get(v_externalRefs_4555_, 1);
v___x_4597_ = lean_mk_empty_array_with_capacity(v_size_4595_);
v___x_4598_ = lean_array_get_size(v_buckets_4596_);
v___x_4599_ = lean_nat_dec_lt(v___x_4556_, v___x_4598_);
if (v___x_4599_ == 0)
{
v___y_4589_ = v___x_4597_;
goto v___jp_4588_;
}
else
{
size_t v___x_4600_; size_t v___x_4601_; lean_object* v___x_4602_; 
v___x_4600_ = ((size_t)0ULL);
v___x_4601_ = lean_usize_of_nat(v___x_4598_);
v___x_4602_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__6(v_buckets_4596_, v___x_4600_, v___x_4601_, v___x_4597_);
v___y_4589_ = v___x_4602_;
goto v___jp_4588_;
}
v___jp_4561_:
{
lean_object* v___x_4563_; uint8_t v___x_4564_; 
v___x_4563_ = lean_array_get_size(v_buckets_4562_);
v___x_4564_ = lean_nat_dec_lt(v___x_4556_, v___x_4563_);
if (v___x_4564_ == 0)
{
lean_dec_ref(v_buckets_4562_);
return v_snd_4560_;
}
else
{
size_t v___x_4565_; size_t v___x_4566_; lean_object* v___x_4567_; 
v___x_4565_ = ((size_t)0ULL);
v___x_4566_ = lean_usize_of_nat(v___x_4563_);
v___x_4567_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__2(v_s_4553_, v_buckets_4562_, v___x_4565_, v___x_4566_, v_snd_4560_);
lean_dec_ref(v_buckets_4562_);
return v___x_4567_;
}
}
v___jp_4568_:
{
lean_object* v___x_4570_; uint8_t v___x_4571_; 
v___x_4570_ = lean_array_get_size(v___y_4569_);
v___x_4571_ = lean_nat_dec_lt(v___x_4556_, v___x_4570_);
if (v___x_4571_ == 0)
{
lean_dec_ref(v___y_4569_);
v_buckets_4562_ = v___x_4557_;
goto v___jp_4561_;
}
else
{
size_t v___x_4572_; size_t v___x_4573_; lean_object* v___x_4574_; lean_object* v_buckets_4575_; 
v___x_4572_ = ((size_t)0ULL);
v___x_4573_ = lean_usize_of_nat(v___x_4570_);
v___x_4574_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_buildRefTable_spec__3(v___y_4569_, v___x_4572_, v___x_4573_, v___x_4558_);
lean_dec_ref(v___y_4569_);
v_buckets_4575_ = lean_ctor_get(v___x_4574_, 1);
lean_inc_ref(v_buckets_4575_);
lean_dec_ref(v___x_4574_);
v_buckets_4562_ = v_buckets_4575_;
goto v___jp_4561_;
}
}
v___jp_4576_:
{
lean_object* v___x_4581_; 
v___x_4581_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v___y_4578_, v___y_4579_, v___y_4577_, v___y_4580_);
lean_dec(v___y_4580_);
lean_dec(v___y_4578_);
v___y_4569_ = v___x_4581_;
goto v___jp_4568_;
}
v___jp_4582_:
{
uint8_t v___x_4587_; 
v___x_4587_ = lean_nat_dec_le(v___y_4586_, v___y_4584_);
if (v___x_4587_ == 0)
{
lean_dec(v___y_4584_);
lean_inc(v___y_4586_);
v___y_4577_ = v___y_4586_;
v___y_4578_ = v___y_4583_;
v___y_4579_ = v___y_4585_;
v___y_4580_ = v___y_4586_;
goto v___jp_4576_;
}
else
{
v___y_4577_ = v___y_4586_;
v___y_4578_ = v___y_4583_;
v___y_4579_ = v___y_4585_;
v___y_4580_ = v___y_4584_;
goto v___jp_4576_;
}
}
v___jp_4588_:
{
lean_object* v___x_4590_; uint8_t v___x_4591_; 
v___x_4590_ = lean_array_get_size(v___y_4589_);
v___x_4591_ = lean_nat_dec_eq(v___x_4590_, v___x_4556_);
if (v___x_4591_ == 0)
{
lean_object* v___x_4592_; lean_object* v___x_4593_; uint8_t v___x_4594_; 
v___x_4592_ = lean_unsigned_to_nat(1u);
v___x_4593_ = lean_nat_sub(v___x_4590_, v___x_4592_);
v___x_4594_ = lean_nat_dec_le(v___x_4556_, v___x_4593_);
if (v___x_4594_ == 0)
{
lean_inc(v___x_4593_);
v___y_4583_ = v___x_4590_;
v___y_4584_ = v___x_4593_;
v___y_4585_ = v___y_4589_;
v___y_4586_ = v___x_4593_;
goto v___jp_4582_;
}
else
{
v___y_4583_ = v___x_4590_;
v___y_4584_ = v___x_4593_;
v___y_4585_ = v___y_4589_;
v___y_4586_ = v___x_4556_;
goto v___jp_4582_;
}
}
else
{
v___y_4569_ = v___y_4589_;
goto v___jp_4568_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_buildRefTable___boxed(lean_object* v_s_4603_, lean_object* v_blocks_4604_, lean_object* v_externalRefs_4605_){
_start:
{
lean_object* v_res_4606_; 
v_res_4606_ = l_Lean_Markdown_buildRefTable(v_s_4603_, v_blocks_4604_, v_externalRefs_4605_);
lean_dec_ref(v_externalRefs_4605_);
lean_dec_ref(v_blocks_4604_);
lean_dec_ref(v_s_4603_);
return v_res_4606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0(lean_object* v_00_u03b2_4607_, lean_object* v_m_4608_, lean_object* v_a_4609_, lean_object* v_b_4610_){
_start:
{
lean_object* v___x_4611_; 
v___x_4611_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0___redArg(v_m_4608_, v_a_4609_, v_b_4610_);
return v___x_4611_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1(lean_object* v_s_4612_, lean_object* v_x_4613_, lean_object* v_x_4614_){
_start:
{
lean_object* v___x_4615_; 
v___x_4615_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___redArg(v_x_4613_, v_x_4614_);
return v___x_4615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1___boxed(lean_object* v_s_4616_, lean_object* v_x_4617_, lean_object* v_x_4618_){
_start:
{
lean_object* v_res_4619_; 
v_res_4619_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Markdown_buildRefTable_spec__1(v_s_4616_, v_x_4617_, v_x_4618_);
lean_dec_ref(v_s_4616_);
return v_res_4619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4(lean_object* v_n_4620_, lean_object* v_as_4621_, lean_object* v_lo_4622_, lean_object* v_hi_4623_, lean_object* v_w_4624_, lean_object* v_hlo_4625_, lean_object* v_hhi_4626_){
_start:
{
lean_object* v___x_4627_; 
v___x_4627_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___redArg(v_n_4620_, v_as_4621_, v_lo_4622_, v_hi_4623_);
return v___x_4627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4___boxed(lean_object* v_n_4628_, lean_object* v_as_4629_, lean_object* v_lo_4630_, lean_object* v_hi_4631_, lean_object* v_w_4632_, lean_object* v_hlo_4633_, lean_object* v_hhi_4634_){
_start:
{
lean_object* v_res_4635_; 
v_res_4635_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4(v_n_4628_, v_as_4629_, v_lo_4630_, v_hi_4631_, v_w_4632_, v_hlo_4633_, v_hhi_4634_);
lean_dec(v_hi_4631_);
lean_dec(v_n_4628_);
return v_res_4635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0(lean_object* v_00_u03b2_4636_, lean_object* v_a_4637_, lean_object* v_b_4638_, lean_object* v_x_4639_){
_start:
{
lean_object* v___x_4640_; 
v___x_4640_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Markdown_buildRefTable_spec__0_spec__0___redArg(v_a_4637_, v_b_4638_, v_x_4639_);
return v___x_4640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5(lean_object* v_n_4641_, lean_object* v_lo_4642_, lean_object* v_hi_4643_, lean_object* v_hhi_4644_, lean_object* v_pivot_4645_, lean_object* v_as_4646_, lean_object* v_i_4647_, lean_object* v_k_4648_, lean_object* v_ilo_4649_, lean_object* v_ik_4650_, lean_object* v_w_4651_){
_start:
{
lean_object* v___x_4652_; 
v___x_4652_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___redArg(v_hi_4643_, v_pivot_4645_, v_as_4646_, v_i_4647_, v_k_4648_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5___boxed(lean_object* v_n_4653_, lean_object* v_lo_4654_, lean_object* v_hi_4655_, lean_object* v_hhi_4656_, lean_object* v_pivot_4657_, lean_object* v_as_4658_, lean_object* v_i_4659_, lean_object* v_k_4660_, lean_object* v_ilo_4661_, lean_object* v_ik_4662_, lean_object* v_w_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Markdown_buildRefTable_spec__4_spec__5(v_n_4653_, v_lo_4654_, v_hi_4655_, v_hhi_4656_, v_pivot_4657_, v_as_4658_, v_i_4659_, v_k_4660_, v_ilo_4661_, v_ik_4662_, v_w_4663_);
lean_dec_ref(v_pivot_4657_);
lean_dec(v_hi_4655_);
lean_dec(v_lo_4654_);
lean_dec(v_n_4653_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks(lean_object* v_s_4665_, lean_object* v_indent_4666_){
_start:
{
lean_object* v___x_4667_; lean_object* v___x_4668_; 
v___x_4667_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_parseBlocksRaw(v_s_4665_, v_indent_4666_);
v___x_4668_ = l___private_Lean_Data_Markdown_Parser_Block_0__Lean_Markdown_postProcessRefDefs(v_s_4665_, v___x_4667_);
lean_dec_ref(v___x_4667_);
return v___x_4668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseBlocks___boxed(lean_object* v_s_4669_, lean_object* v_indent_4670_){
_start:
{
lean_object* v_res_4671_; 
v_res_4671_ = l_Lean_Markdown_parseBlocks(v_s_4669_, v_indent_4670_);
lean_dec(v_indent_4670_);
lean_dec_ref(v_s_4669_);
return v_res_4671_;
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
