// Lean compiler output
// Module: Lean.Data.Markdown.Parser.BlockZipper
// Imports: import Init public import Lean.Data.Markdown.Block public import Lean.Data.Markdown.Parser.Html public import Lean.Data.Markdown.Parser.Children import Lean.Data.Markdown.InlineSource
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
lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Children_push(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Markdown_Children_flushLists(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Children_setPendingList(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Markdown_Children_empty___redArg();
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Children_takePendingList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__1 = (const lean_object*)&l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0;
static lean_once_cell_t l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf___boxed(lean_object*);
static const lean_array_object l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_BlockZipper_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_BlockZipper_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_leafToBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_leafToBlock___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeLeaf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeLeaf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_listLikeFloor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_listLikeFloor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordBlankLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordBlankLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeContainer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeContainer___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openBlockquote(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openBlockquote___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Markdown_BlockZipper_openItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_BlockZipper_openItem___closed__0 = (const lean_object*)&l_Lean_Markdown_BlockZipper_openItem___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openItem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openLeaf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openLeaf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_addBlock(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_addBlock___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeFencedCode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeFencedCode___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_finalize(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_finalize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Markdown_OpenContainer_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl(lean_object* v_s_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorIdx___impl___boxed(lean_object* v_s_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Markdown_OpenContainer_ctorIdx___impl(v_s_8_, v_x_9_);
lean_dec_ref(v_x_9_);
lean_dec_ref(v_s_8_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
if (lean_obj_tag(v_t_11_) == 0)
{
lean_object* v_markers_13_; lean_object* v___x_14_; 
v_markers_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_markers_13_);
lean_dec_ref_known(v_t_11_, 1);
v___x_14_ = lean_apply_1(v_k_12_, v_markers_13_);
return v___x_14_;
}
else
{
lean_object* v_list_15_; lean_object* v_marker_16_; lean_object* v_contentColumn_17_; lean_object* v___x_18_; 
v_list_15_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_list_15_);
v_marker_16_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_marker_16_);
v_contentColumn_17_ = lean_ctor_get(v_t_11_, 2);
lean_inc(v_contentColumn_17_);
lean_dec_ref_known(v_t_11_, 3);
v___x_18_ = lean_apply_3(v_k_12_, v_list_15_, v_marker_16_, v_contentColumn_17_);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim(lean_object* v_s_19_, lean_object* v_motive_20_, lean_object* v_ctorIdx_21_, lean_object* v_t_22_, lean_object* v_h_23_, lean_object* v_k_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_Markdown_OpenContainer_ctorElim___redArg(v_t_22_, v_k_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_ctorElim___boxed(lean_object* v_s_26_, lean_object* v_motive_27_, lean_object* v_ctorIdx_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_k_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Markdown_OpenContainer_ctorElim(v_s_26_, v_motive_27_, v_ctorIdx_28_, v_t_29_, v_h_30_, v_k_31_);
lean_dec(v_ctorIdx_28_);
lean_dec_ref(v_s_26_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim___redArg(lean_object* v_t_33_, lean_object* v_blockquote_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Markdown_OpenContainer_ctorElim___redArg(v_t_33_, v_blockquote_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim(lean_object* v_s_36_, lean_object* v_motive_37_, lean_object* v_t_38_, lean_object* v_h_39_, lean_object* v_blockquote_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Markdown_OpenContainer_ctorElim___redArg(v_t_38_, v_blockquote_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_blockquote_elim___boxed(lean_object* v_s_42_, lean_object* v_motive_43_, lean_object* v_t_44_, lean_object* v_h_45_, lean_object* v_blockquote_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_Lean_Markdown_OpenContainer_blockquote_elim(v_s_42_, v_motive_43_, v_t_44_, v_h_45_, v_blockquote_46_);
lean_dec_ref(v_s_42_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim___redArg(lean_object* v_t_48_, lean_object* v_listItem_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Markdown_OpenContainer_ctorElim___redArg(v_t_48_, v_listItem_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim(lean_object* v_s_51_, lean_object* v_motive_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_listItem_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_Markdown_OpenContainer_ctorElim___redArg(v_t_53_, v_listItem_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenContainer_listItem_elim___boxed(lean_object* v_s_57_, lean_object* v_motive_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_listItem_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Markdown_OpenContainer_listItem_elim(v_s_57_, v_motive_58_, v_t_59_, v_h_60_, v_listItem_61_);
lean_dec_ref(v_s_57_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg(){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = ((lean_object*)(l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___closed__1));
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___redArg___boxed(lean_object* v___dummy_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_Markdown_instInhabitedOpenContainer_default___redArg();
return v_res_70_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0(void){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Markdown_instInhabitedOpenContainer_default___redArg();
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default(lean_object* v_s_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0, &l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer_default___boxed(lean_object* v_s_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_Lean_Markdown_instInhabitedOpenContainer_default(v_s_74_);
lean_dec_ref(v_s_74_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___redArg(){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0, &l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___redArg___boxed(lean_object* v___dummy_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_Lean_Markdown_instInhabitedOpenContainer___redArg();
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer(lean_object* v_a_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0, &l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenContainer___boxed(lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Markdown_instInhabitedOpenContainer(v_a_82_);
lean_dec_ref(v_a_82_);
return v_res_83_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_Markdown_Children_empty___redArg();
return v___x_84_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0);
v___x_86_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0, &l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenContainer_default___closed__0);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_86_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg(){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__1);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___boxed(lean_object* v___dummy_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_Markdown_instInhabitedZipperFrame_default___redArg();
return v_res_91_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Markdown_instInhabitedZipperFrame_default___redArg();
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default(lean_object* v_s_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame_default___boxed(lean_object* v_s_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lean_Markdown_instInhabitedZipperFrame_default(v_s_95_);
lean_dec_ref(v_s_95_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___redArg(){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___redArg___boxed(lean_object* v___dummy_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_Markdown_instInhabitedZipperFrame___redArg();
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame(lean_object* v_a_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___closed__0);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedZipperFrame___boxed(lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Lean_Markdown_instInhabitedZipperFrame(v_a_103_);
lean_dec_ref(v_a_103_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___redArg(lean_object* v_x_105_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = lean_obj_tag_nat(v_x_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___redArg___boxed(lean_object* v_x_107_){
_start:
{
lean_object* v_res_108_; 
v_res_108_ = l_Lean_Markdown_OpenLeaf_ctorIdx___impl___redArg(v_x_107_);
lean_dec_ref(v_x_107_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl(lean_object* v_s_109_, lean_object* v_x_110_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = lean_obj_tag_nat(v_x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorIdx___impl___boxed(lean_object* v_s_112_, lean_object* v_x_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lean_Markdown_OpenLeaf_ctorIdx___impl(v_s_112_, v_x_113_);
lean_dec_ref(v_x_113_);
lean_dec_ref(v_s_112_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim___redArg(lean_object* v_t_115_, lean_object* v_k_116_){
_start:
{
switch(lean_obj_tag(v_t_115_))
{
case 0:
{
lean_object* v_lines_117_; lean_object* v___x_118_; 
v_lines_117_ = lean_ctor_get(v_t_115_, 0);
lean_inc_ref(v_lines_117_);
lean_dec_ref_known(v_t_115_, 1);
v___x_118_ = lean_apply_1(v_k_116_, v_lines_117_);
return v___x_118_;
}
case 1:
{
lean_object* v_info_119_; lean_object* v_openFence_120_; lean_object* v_lines_121_; lean_object* v___x_122_; 
v_info_119_ = lean_ctor_get(v_t_115_, 0);
lean_inc_ref(v_info_119_);
v_openFence_120_ = lean_ctor_get(v_t_115_, 1);
lean_inc_ref(v_openFence_120_);
v_lines_121_ = lean_ctor_get(v_t_115_, 2);
lean_inc_ref(v_lines_121_);
lean_dec_ref_known(v_t_115_, 3);
v___x_122_ = lean_apply_3(v_k_116_, v_info_119_, v_openFence_120_, v_lines_121_);
return v___x_122_;
}
case 2:
{
lean_object* v_lines_123_; lean_object* v_pendingBlanks_124_; lean_object* v___x_125_; 
v_lines_123_ = lean_ctor_get(v_t_115_, 0);
lean_inc_ref(v_lines_123_);
v_pendingBlanks_124_ = lean_ctor_get(v_t_115_, 1);
lean_inc_ref(v_pendingBlanks_124_);
lean_dec_ref_known(v_t_115_, 2);
v___x_125_ = lean_apply_2(v_k_116_, v_lines_123_, v_pendingBlanks_124_);
return v___x_125_;
}
default: 
{
uint8_t v_kind_126_; lean_object* v_lines_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v_kind_126_ = lean_ctor_get_uint8(v_t_115_, sizeof(void*)*1);
v_lines_127_ = lean_ctor_get(v_t_115_, 0);
lean_inc_ref(v_lines_127_);
lean_dec_ref_known(v_t_115_, 1);
v___x_128_ = lean_box(v_kind_126_);
v___x_129_ = lean_apply_2(v_k_116_, v___x_128_, v_lines_127_);
return v___x_129_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim(lean_object* v_s_130_, lean_object* v_motive_131_, lean_object* v_ctorIdx_132_, lean_object* v_t_133_, lean_object* v_h_134_, lean_object* v_k_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_133_, v_k_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_ctorElim___boxed(lean_object* v_s_137_, lean_object* v_motive_138_, lean_object* v_ctorIdx_139_, lean_object* v_t_140_, lean_object* v_h_141_, lean_object* v_k_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_Markdown_OpenLeaf_ctorElim(v_s_137_, v_motive_138_, v_ctorIdx_139_, v_t_140_, v_h_141_, v_k_142_);
lean_dec(v_ctorIdx_139_);
lean_dec_ref(v_s_137_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim___redArg(lean_object* v_t_144_, lean_object* v_paragraph_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_144_, v_paragraph_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim(lean_object* v_s_147_, lean_object* v_motive_148_, lean_object* v_t_149_, lean_object* v_h_150_, lean_object* v_paragraph_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_149_, v_paragraph_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_paragraph_elim___boxed(lean_object* v_s_153_, lean_object* v_motive_154_, lean_object* v_t_155_, lean_object* v_h_156_, lean_object* v_paragraph_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Lean_Markdown_OpenLeaf_paragraph_elim(v_s_153_, v_motive_154_, v_t_155_, v_h_156_, v_paragraph_157_);
lean_dec_ref(v_s_153_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim___redArg(lean_object* v_t_159_, lean_object* v_fencedCode_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_159_, v_fencedCode_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim(lean_object* v_s_162_, lean_object* v_motive_163_, lean_object* v_t_164_, lean_object* v_h_165_, lean_object* v_fencedCode_166_){
_start:
{
lean_object* v___x_167_; 
v___x_167_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_164_, v_fencedCode_166_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_fencedCode_elim___boxed(lean_object* v_s_168_, lean_object* v_motive_169_, lean_object* v_t_170_, lean_object* v_h_171_, lean_object* v_fencedCode_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Lean_Markdown_OpenLeaf_fencedCode_elim(v_s_168_, v_motive_169_, v_t_170_, v_h_171_, v_fencedCode_172_);
lean_dec_ref(v_s_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim___redArg(lean_object* v_t_174_, lean_object* v_indentedCode_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_174_, v_indentedCode_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim(lean_object* v_s_177_, lean_object* v_motive_178_, lean_object* v_t_179_, lean_object* v_h_180_, lean_object* v_indentedCode_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_179_, v_indentedCode_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_indentedCode_elim___boxed(lean_object* v_s_183_, lean_object* v_motive_184_, lean_object* v_t_185_, lean_object* v_h_186_, lean_object* v_indentedCode_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_Markdown_OpenLeaf_indentedCode_elim(v_s_183_, v_motive_184_, v_t_185_, v_h_186_, v_indentedCode_187_);
lean_dec_ref(v_s_183_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim___redArg(lean_object* v_t_189_, lean_object* v_html_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_189_, v_html_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim(lean_object* v_s_192_, lean_object* v_motive_193_, lean_object* v_t_194_, lean_object* v_h_195_, lean_object* v_html_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_Markdown_OpenLeaf_ctorElim___redArg(v_t_194_, v_html_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_OpenLeaf_html_elim___boxed(lean_object* v_s_198_, lean_object* v_motive_199_, lean_object* v_t_200_, lean_object* v_h_201_, lean_object* v_html_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l_Lean_Markdown_OpenLeaf_html_elim(v_s_198_, v_motive_199_, v_t_200_, v_h_201_, v_html_202_);
lean_dec_ref(v_s_198_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf_default(lean_object* v_s_204_){
_start:
{
lean_object* v_startInclusive_205_; lean_object* v_endExclusive_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v_startInclusive_205_ = lean_ctor_get(v_s_204_, 1);
v_endExclusive_206_ = lean_ctor_get(v_s_204_, 2);
v___x_207_ = lean_nat_sub(v_endExclusive_206_, v_startInclusive_205_);
lean_inc(v___x_207_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_207_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
v___x_209_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_208_);
v___x_210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf_default___boxed(lean_object* v_s_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Lean_Markdown_instInhabitedOpenLeaf_default(v_s_211_);
lean_dec_ref(v_s_211_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf(lean_object* v_a_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_Markdown_instInhabitedOpenLeaf_default(v_a_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenLeaf___boxed(lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_Markdown_instInhabitedOpenLeaf(v_a_215_);
lean_dec_ref(v_a_215_);
return v_res_216_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_219_ = lean_box(0);
v___x_220_ = ((lean_object*)(l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__0));
v___x_221_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0);
v___x_222_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v___x_220_);
lean_ctor_set(v___x_222_, 2, v___x_219_);
lean_ctor_set(v___x_222_, 3, v___x_219_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg(){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1, &l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1_once, _init_l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___boxed(lean_object* v___dummy_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_Markdown_instInhabitedBlockZipper_default___redArg();
return v_res_226_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0(void){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l_Lean_Markdown_instInhabitedBlockZipper_default___redArg();
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default(lean_object* v_s_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0, &l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper_default___boxed(lean_object* v_s_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Markdown_instInhabitedBlockZipper_default(v_s_230_);
lean_dec_ref(v_s_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___redArg(){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0, &l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___redArg___boxed(lean_object* v___dummy_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_Markdown_instInhabitedBlockZipper___redArg();
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper(lean_object* v_a_236_){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0, &l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedBlockZipper_default___closed__0);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedBlockZipper___boxed(lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_Lean_Markdown_instInhabitedBlockZipper(v_a_238_);
lean_dec_ref(v_a_238_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___redArg(){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_obj_once(&l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1, &l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1_once, _init_l_Lean_Markdown_instInhabitedBlockZipper_default___redArg___closed__1);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___redArg___boxed(lean_object* v___dummy_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Lean_Markdown_BlockZipper_empty___redArg();
return v_res_243_;
}
}
static lean_object* _init_l_Lean_Markdown_BlockZipper_empty___closed__0(void){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = l_Lean_Markdown_BlockZipper_empty___redArg();
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty(lean_object* v_s_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = lean_obj_once(&l_Lean_Markdown_BlockZipper_empty___closed__0, &l_Lean_Markdown_BlockZipper_empty___closed__0_once, _init_l_Lean_Markdown_BlockZipper_empty___closed__0);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_empty___boxed(lean_object* v_s_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_Markdown_BlockZipper_empty(v_s_247_);
lean_dec_ref(v_s_247_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___redArg(lean_object* v_z_249_){
_start:
{
lean_object* v_spine_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_spine_250_ = lean_ctor_get(v_z_249_, 1);
v___x_251_ = lean_array_get_size(v_spine_250_);
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_sub(v___x_251_, v___x_252_);
v___x_254_ = lean_nat_dec_lt(v___x_253_, v___x_251_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; 
lean_dec(v___x_253_);
v___x_255_ = lean_box(0);
return v___x_255_;
}
else
{
lean_object* v___x_256_; lean_object* v_container_257_; lean_object* v___x_258_; 
v___x_256_ = lean_array_fget_borrowed(v_spine_250_, v___x_253_);
lean_dec(v___x_253_);
v_container_257_ = lean_ctor_get(v___x_256_, 0);
lean_inc_ref(v_container_257_);
v___x_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_258_, 0, v_container_257_);
return v___x_258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___redArg___boxed(lean_object* v_z_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_Markdown_BlockZipper_top_x3f___redArg(v_z_259_);
lean_dec_ref(v_z_259_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f(lean_object* v_s_261_, lean_object* v_z_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_Markdown_BlockZipper_top_x3f___redArg(v_z_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_top_x3f___boxed(lean_object* v_s_264_, lean_object* v_z_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_Lean_Markdown_BlockZipper_top_x3f(v_s_264_, v_z_265_);
lean_dec_ref(v_z_265_);
lean_dec_ref(v_s_264_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_leafToBlock(lean_object* v_s_267_, lean_object* v_x_268_){
_start:
{
switch(lean_obj_tag(v_x_268_))
{
case 0:
{
lean_object* v_lines_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_277_; 
v_lines_269_ = lean_ctor_get(v_x_268_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v_x_268_);
if (v_isSharedCheck_277_ == 0)
{
v___x_271_ = v_x_268_;
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_lines_269_);
lean_dec(v_x_268_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_273_ = l_Lean_Markdown_InlineSource_ofLines(v_s_267_, v_lines_269_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 0, v___x_273_);
v___x_275_ = v___x_271_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
case 1:
{
lean_object* v_info_278_; lean_object* v_openFence_279_; lean_object* v_lines_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v_info_278_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_info_278_);
v_openFence_279_ = lean_ctor_get(v_x_268_, 1);
lean_inc_ref(v_openFence_279_);
v_lines_280_ = lean_ctor_get(v_x_268_, 2);
lean_inc_ref(v_lines_280_);
lean_dec_ref_known(v_x_268_, 3);
v___x_281_ = lean_box(0);
v___x_282_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_282_, 0, v_info_278_);
lean_ctor_set(v___x_282_, 1, v_openFence_279_);
lean_ctor_set(v___x_282_, 2, v___x_281_);
lean_ctor_set(v___x_282_, 3, v_lines_280_);
return v___x_282_;
}
case 2:
{
lean_object* v_lines_283_; lean_object* v___x_284_; 
v_lines_283_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_lines_283_);
lean_dec_ref_known(v_x_268_, 2);
v___x_284_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_284_, 0, v_lines_283_);
return v___x_284_;
}
default: 
{
lean_object* v_lines_285_; lean_object* v___x_286_; 
v_lines_285_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_lines_285_);
lean_dec_ref_known(v_x_268_, 1);
v___x_286_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_286_, 0, v_lines_285_);
return v___x_286_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_leafToBlock___boxed(lean_object* v_s_287_, lean_object* v_x_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_Lean_Markdown_BlockZipper_leafToBlock(v_s_287_, v_x_288_);
lean_dec_ref(v_s_287_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren___redArg(lean_object* v_z_290_, lean_object* v_f_291_){
_start:
{
lean_object* v_document_292_; lean_object* v_spine_293_; lean_object* v_openLeaf_x3f_294_; lean_object* v_blankLineFloor_x3f_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_329_; 
v_document_292_ = lean_ctor_get(v_z_290_, 0);
v_spine_293_ = lean_ctor_get(v_z_290_, 1);
v_openLeaf_x3f_294_ = lean_ctor_get(v_z_290_, 2);
v_blankLineFloor_x3f_295_ = lean_ctor_get(v_z_290_, 3);
v_isSharedCheck_329_ = !lean_is_exclusive(v_z_290_);
if (v_isSharedCheck_329_ == 0)
{
v___x_297_ = v_z_290_;
v_isShared_298_ = v_isSharedCheck_329_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_blankLineFloor_x3f_295_);
lean_inc(v_openLeaf_x3f_294_);
lean_inc(v_spine_293_);
lean_inc(v_document_292_);
lean_dec(v_z_290_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_329_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_299_ = lean_array_get_size(v_spine_293_);
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = lean_nat_dec_eq(v___x_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_303_ = lean_nat_sub(v___x_299_, v___x_302_);
v___x_304_ = lean_nat_dec_lt(v___x_303_, v___x_299_);
if (v___x_304_ == 0)
{
lean_object* v___x_306_; 
lean_dec(v___x_303_);
lean_dec_ref(v_f_291_);
if (v_isShared_298_ == 0)
{
v___x_306_ = v___x_297_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_document_292_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_spine_293_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_openLeaf_x3f_294_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_blankLineFloor_x3f_295_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
else
{
lean_object* v_v_308_; lean_object* v_container_309_; lean_object* v_children_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_324_; 
v_v_308_ = lean_array_fget(v_spine_293_, v___x_303_);
v_container_309_ = lean_ctor_get(v_v_308_, 0);
v_children_310_ = lean_ctor_get(v_v_308_, 1);
v_isSharedCheck_324_ = !lean_is_exclusive(v_v_308_);
if (v_isSharedCheck_324_ == 0)
{
v___x_312_ = v_v_308_;
v_isShared_313_ = v_isSharedCheck_324_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_children_310_);
lean_inc(v_container_309_);
lean_dec(v_v_308_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_324_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_314_; lean_object* v_xs_x27_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_314_ = lean_box(0);
v_xs_x27_315_ = lean_array_fset(v_spine_293_, v___x_303_, v___x_314_);
v___x_316_ = lean_apply_1(v_f_291_, v_children_310_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 1, v___x_316_);
v___x_318_ = v___x_312_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_container_309_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_323_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; lean_object* v___x_321_; 
v___x_319_ = lean_array_fset(v_xs_x27_315_, v___x_303_, v___x_318_);
lean_dec(v___x_303_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 1, v___x_319_);
v___x_321_ = v___x_297_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_document_292_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_openLeaf_x3f_294_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_blankLineFloor_x3f_295_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
}
else
{
lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_325_ = lean_apply_1(v_f_291_, v_document_292_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 0, v___x_325_);
v___x_327_ = v___x_297_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v_spine_293_);
lean_ctor_set(v_reuseFailAlloc_328_, 2, v_openLeaf_x3f_294_);
lean_ctor_set(v_reuseFailAlloc_328_, 3, v_blankLineFloor_x3f_295_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
return v___x_327_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren(lean_object* v_s_330_, lean_object* v_z_331_, lean_object* v_f_332_){
_start:
{
lean_object* v_document_333_; lean_object* v_spine_334_; lean_object* v_openLeaf_x3f_335_; lean_object* v_blankLineFloor_x3f_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_370_; 
v_document_333_ = lean_ctor_get(v_z_331_, 0);
v_spine_334_ = lean_ctor_get(v_z_331_, 1);
v_openLeaf_x3f_335_ = lean_ctor_get(v_z_331_, 2);
v_blankLineFloor_x3f_336_ = lean_ctor_get(v_z_331_, 3);
v_isSharedCheck_370_ = !lean_is_exclusive(v_z_331_);
if (v_isSharedCheck_370_ == 0)
{
v___x_338_ = v_z_331_;
v_isShared_339_ = v_isSharedCheck_370_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_blankLineFloor_x3f_336_);
lean_inc(v_openLeaf_x3f_335_);
lean_inc(v_spine_334_);
lean_inc(v_document_333_);
lean_dec(v_z_331_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_370_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_array_get_size(v_spine_334_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_nat_dec_eq(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_343_ = lean_unsigned_to_nat(1u);
v___x_344_ = lean_nat_sub(v___x_340_, v___x_343_);
v___x_345_ = lean_nat_dec_lt(v___x_344_, v___x_340_);
if (v___x_345_ == 0)
{
lean_object* v___x_347_; 
lean_dec(v___x_344_);
lean_dec_ref(v_f_332_);
if (v_isShared_339_ == 0)
{
v___x_347_ = v___x_338_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_document_333_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_spine_334_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_openLeaf_x3f_335_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v_blankLineFloor_x3f_336_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
else
{
lean_object* v_v_349_; lean_object* v_container_350_; lean_object* v_children_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_365_; 
v_v_349_ = lean_array_fget(v_spine_334_, v___x_344_);
v_container_350_ = lean_ctor_get(v_v_349_, 0);
v_children_351_ = lean_ctor_get(v_v_349_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_v_349_);
if (v_isSharedCheck_365_ == 0)
{
v___x_353_ = v_v_349_;
v_isShared_354_ = v_isSharedCheck_365_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_children_351_);
lean_inc(v_container_350_);
lean_dec(v_v_349_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_365_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v_xs_x27_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_355_ = lean_box(0);
v_xs_x27_356_ = lean_array_fset(v_spine_334_, v___x_344_, v___x_355_);
v___x_357_ = lean_apply_1(v_f_332_, v_children_351_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v___x_357_);
v___x_359_ = v___x_353_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_container_350_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___x_357_);
v___x_359_ = v_reuseFailAlloc_364_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_360_; lean_object* v___x_362_; 
v___x_360_ = lean_array_fset(v_xs_x27_356_, v___x_344_, v___x_359_);
lean_dec(v___x_344_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 1, v___x_360_);
v___x_362_ = v___x_338_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_document_333_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_openLeaf_x3f_335_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v_blankLineFloor_x3f_336_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = lean_apply_1(v_f_332_, v_document_333_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_366_);
v___x_368_ = v___x_338_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_spine_334_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v_openLeaf_x3f_335_);
lean_ctor_set(v_reuseFailAlloc_369_, 3, v_blankLineFloor_x3f_336_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren___boxed(lean_object* v_s_371_, lean_object* v_z_372_, lean_object* v_f_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyChildren(v_s_371_, v_z_372_, v_f_373_);
lean_dec_ref(v_s_371_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren___redArg(lean_object* v_z_375_, lean_object* v_f_376_){
_start:
{
lean_object* v_document_377_; lean_object* v_spine_378_; lean_object* v_openLeaf_x3f_379_; lean_object* v_blankLineFloor_x3f_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_427_; 
v_document_377_ = lean_ctor_get(v_z_375_, 0);
v_spine_378_ = lean_ctor_get(v_z_375_, 1);
v_openLeaf_x3f_379_ = lean_ctor_get(v_z_375_, 2);
v_blankLineFloor_x3f_380_ = lean_ctor_get(v_z_375_, 3);
v_isSharedCheck_427_ = !lean_is_exclusive(v_z_375_);
if (v_isSharedCheck_427_ == 0)
{
v___x_382_ = v_z_375_;
v_isShared_383_ = v_isSharedCheck_427_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_blankLineFloor_x3f_380_);
lean_inc(v_openLeaf_x3f_379_);
lean_inc(v_spine_378_);
lean_inc(v_document_377_);
lean_dec(v_z_375_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_427_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = lean_array_get_size(v_spine_378_);
v___x_386_ = lean_nat_dec_lt(v___x_384_, v___x_385_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_399_; 
v___x_387_ = lean_apply_1(v_f_376_, v_document_377_);
v_fst_388_ = lean_ctor_get(v___x_387_, 0);
v_snd_389_ = lean_ctor_get(v___x_387_, 1);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_399_ == 0)
{
v___x_391_ = v___x_387_;
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_snd_389_);
lean_inc(v_fst_388_);
lean_dec(v___x_387_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 0, v_fst_388_);
v___x_394_ = v___x_382_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_fst_388_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_spine_378_);
lean_ctor_set(v_reuseFailAlloc_398_, 2, v_openLeaf_x3f_379_);
lean_ctor_set(v_reuseFailAlloc_398_, 3, v_blankLineFloor_x3f_380_);
v___x_394_ = v_reuseFailAlloc_398_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_396_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 0, v___x_394_);
v___x_396_ = v___x_391_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_snd_389_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v_frame_402_; lean_object* v_container_403_; lean_object* v_children_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_426_; 
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = lean_nat_sub(v___x_385_, v___x_400_);
v_frame_402_ = lean_array_fget(v_spine_378_, v___x_401_);
lean_dec(v___x_401_);
v_container_403_ = lean_ctor_get(v_frame_402_, 0);
v_children_404_ = lean_ctor_get(v_frame_402_, 1);
v_isSharedCheck_426_ = !lean_is_exclusive(v_frame_402_);
if (v_isSharedCheck_426_ == 0)
{
v___x_406_ = v_frame_402_;
v_isShared_407_ = v_isSharedCheck_426_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_children_404_);
lean_inc(v_container_403_);
lean_dec(v_frame_402_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_426_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_408_; lean_object* v_fst_409_; lean_object* v_snd_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_425_; 
v___x_408_ = lean_apply_1(v_f_376_, v_children_404_);
v_fst_409_ = lean_ctor_get(v___x_408_, 0);
v_snd_410_ = lean_ctor_get(v___x_408_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_425_ == 0)
{
v___x_412_ = v___x_408_;
v_isShared_413_ = v_isSharedCheck_425_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_snd_410_);
lean_inc(v_fst_409_);
lean_dec(v___x_408_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_425_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v_spine_414_; lean_object* v___x_416_; 
v_spine_414_ = lean_array_pop(v_spine_378_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 1, v_fst_409_);
v___x_416_ = v___x_406_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_container_403_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_fst_409_);
v___x_416_ = v_reuseFailAlloc_424_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_417_ = lean_array_push(v_spine_414_, v___x_416_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 1, v___x_417_);
v___x_419_ = v___x_382_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_document_377_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v_openLeaf_x3f_379_);
lean_ctor_set(v_reuseFailAlloc_423_, 3, v_blankLineFloor_x3f_380_);
v___x_419_ = v_reuseFailAlloc_423_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_421_; 
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 0, v___x_419_);
v___x_421_ = v___x_412_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_419_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_snd_410_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren(lean_object* v_s_428_, lean_object* v_00_u03b1_429_, lean_object* v_z_430_, lean_object* v_f_431_){
_start:
{
lean_object* v_document_432_; lean_object* v_spine_433_; lean_object* v_openLeaf_x3f_434_; lean_object* v_blankLineFloor_x3f_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_482_; 
v_document_432_ = lean_ctor_get(v_z_430_, 0);
v_spine_433_ = lean_ctor_get(v_z_430_, 1);
v_openLeaf_x3f_434_ = lean_ctor_get(v_z_430_, 2);
v_blankLineFloor_x3f_435_ = lean_ctor_get(v_z_430_, 3);
v_isSharedCheck_482_ = !lean_is_exclusive(v_z_430_);
if (v_isSharedCheck_482_ == 0)
{
v___x_437_ = v_z_430_;
v_isShared_438_ = v_isSharedCheck_482_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_blankLineFloor_x3f_435_);
lean_inc(v_openLeaf_x3f_434_);
lean_inc(v_spine_433_);
lean_inc(v_document_432_);
lean_dec(v_z_430_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_482_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_439_ = lean_unsigned_to_nat(0u);
v___x_440_ = lean_array_get_size(v_spine_433_);
v___x_441_ = lean_nat_dec_lt(v___x_439_, v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; lean_object* v_fst_443_; lean_object* v_snd_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_454_; 
v___x_442_ = lean_apply_1(v_f_431_, v_document_432_);
v_fst_443_ = lean_ctor_get(v___x_442_, 0);
v_snd_444_ = lean_ctor_get(v___x_442_, 1);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_454_ == 0)
{
v___x_446_ = v___x_442_;
v_isShared_447_ = v_isSharedCheck_454_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_snd_444_);
lean_inc(v_fst_443_);
lean_dec(v___x_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_454_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 0, v_fst_443_);
v___x_449_ = v___x_437_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_fst_443_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_spine_433_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_openLeaf_x3f_434_);
lean_ctor_set(v_reuseFailAlloc_453_, 3, v_blankLineFloor_x3f_435_);
v___x_449_ = v_reuseFailAlloc_453_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 0, v___x_449_);
v___x_451_ = v___x_446_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_449_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_snd_444_);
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
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_frame_457_; lean_object* v_container_458_; lean_object* v_children_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_481_; 
v___x_455_ = lean_unsigned_to_nat(1u);
v___x_456_ = lean_nat_sub(v___x_440_, v___x_455_);
v_frame_457_ = lean_array_fget(v_spine_433_, v___x_456_);
lean_dec(v___x_456_);
v_container_458_ = lean_ctor_get(v_frame_457_, 0);
v_children_459_ = lean_ctor_get(v_frame_457_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v_frame_457_);
if (v_isSharedCheck_481_ == 0)
{
v___x_461_ = v_frame_457_;
v_isShared_462_ = v_isSharedCheck_481_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_children_459_);
lean_inc(v_container_458_);
lean_dec(v_frame_457_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_481_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v_fst_464_; lean_object* v_snd_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_480_; 
v___x_463_ = lean_apply_1(v_f_431_, v_children_459_);
v_fst_464_ = lean_ctor_get(v___x_463_, 0);
v_snd_465_ = lean_ctor_get(v___x_463_, 1);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_480_ == 0)
{
v___x_467_ = v___x_463_;
v_isShared_468_ = v_isSharedCheck_480_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_snd_465_);
lean_inc(v_fst_464_);
lean_dec(v___x_463_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_480_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v_spine_469_; lean_object* v___x_471_; 
v_spine_469_ = lean_array_pop(v_spine_433_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v_fst_464_);
v___x_471_ = v___x_461_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_container_458_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_fst_464_);
v___x_471_ = v_reuseFailAlloc_479_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
lean_object* v___x_472_; lean_object* v___x_474_; 
v___x_472_ = lean_array_push(v_spine_469_, v___x_471_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 1, v___x_472_);
v___x_474_ = v___x_437_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_document_432_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_478_, 2, v_openLeaf_x3f_434_);
lean_ctor_set(v_reuseFailAlloc_478_, 3, v_blankLineFloor_x3f_435_);
v___x_474_ = v_reuseFailAlloc_478_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
lean_object* v___x_476_; 
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 0, v___x_474_);
v___x_476_ = v___x_467_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_474_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_snd_465_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren___boxed(lean_object* v_s_483_, lean_object* v_00_u03b1_484_, lean_object* v_z_485_, lean_object* v_f_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyGetChildren(v_s_483_, v_00_u03b1_484_, v_z_485_, v_f_486_);
lean_dec_ref(v_s_483_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(lean_object* v_s_488_, lean_object* v_z_489_, lean_object* v_b_490_){
_start:
{
lean_object* v_document_491_; lean_object* v_spine_492_; lean_object* v_openLeaf_x3f_493_; lean_object* v_blankLineFloor_x3f_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_528_; 
v_document_491_ = lean_ctor_get(v_z_489_, 0);
v_spine_492_ = lean_ctor_get(v_z_489_, 1);
v_openLeaf_x3f_493_ = lean_ctor_get(v_z_489_, 2);
v_blankLineFloor_x3f_494_ = lean_ctor_get(v_z_489_, 3);
v_isSharedCheck_528_ = !lean_is_exclusive(v_z_489_);
if (v_isSharedCheck_528_ == 0)
{
v___x_496_ = v_z_489_;
v_isShared_497_ = v_isSharedCheck_528_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_blankLineFloor_x3f_494_);
lean_inc(v_openLeaf_x3f_493_);
lean_inc(v_spine_492_);
lean_inc(v_document_491_);
lean_dec(v_z_489_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_528_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_498_ = lean_array_get_size(v_spine_492_);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = lean_nat_dec_eq(v___x_498_, v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_nat_sub(v___x_498_, v___x_501_);
v___x_503_ = lean_nat_dec_lt(v___x_502_, v___x_498_);
if (v___x_503_ == 0)
{
lean_object* v___x_505_; 
lean_dec(v___x_502_);
lean_dec_ref(v_b_490_);
if (v_isShared_497_ == 0)
{
v___x_505_ = v___x_496_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_document_491_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_spine_492_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v_openLeaf_x3f_493_);
lean_ctor_set(v_reuseFailAlloc_506_, 3, v_blankLineFloor_x3f_494_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
else
{
lean_object* v_v_507_; lean_object* v_container_508_; lean_object* v_children_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_523_; 
v_v_507_ = lean_array_fget(v_spine_492_, v___x_502_);
v_container_508_ = lean_ctor_get(v_v_507_, 0);
v_children_509_ = lean_ctor_get(v_v_507_, 1);
v_isSharedCheck_523_ = !lean_is_exclusive(v_v_507_);
if (v_isSharedCheck_523_ == 0)
{
v___x_511_ = v_v_507_;
v_isShared_512_ = v_isSharedCheck_523_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_children_509_);
lean_inc(v_container_508_);
lean_dec(v_v_507_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_523_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; lean_object* v_xs_x27_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_513_ = lean_box(0);
v_xs_x27_514_ = lean_array_fset(v_spine_492_, v___x_502_, v___x_513_);
v___x_515_ = l_Lean_Markdown_Children_push(v_s_488_, v_children_509_, v_b_490_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v___x_515_);
v___x_517_ = v___x_511_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_container_508_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v___x_515_);
v___x_517_ = v_reuseFailAlloc_522_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_array_fset(v_xs_x27_514_, v___x_502_, v___x_517_);
lean_dec(v___x_502_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 1, v___x_518_);
v___x_520_ = v___x_496_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_document_491_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_openLeaf_x3f_493_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v_blankLineFloor_x3f_494_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
}
}
}
else
{
lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_524_ = l_Lean_Markdown_Children_push(v_s_488_, v_document_491_, v_b_490_);
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 0, v___x_524_);
v___x_526_ = v___x_496_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_524_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_spine_492_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_openLeaf_x3f_493_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_blankLineFloor_x3f_494_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild___boxed(lean_object* v_s_529_, lean_object* v_z_530_, lean_object* v_b_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(v_s_529_, v_z_530_, v_b_531_);
lean_dec_ref(v_s_529_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeLeaf(lean_object* v_s_533_, lean_object* v_z_534_){
_start:
{
lean_object* v_openLeaf_x3f_535_; 
v_openLeaf_x3f_535_ = lean_ctor_get(v_z_534_, 2);
if (lean_obj_tag(v_openLeaf_x3f_535_) == 0)
{
return v_z_534_;
}
else
{
lean_object* v_val_536_; lean_object* v___x_537_; lean_object* v_z_538_; lean_object* v_document_539_; lean_object* v_spine_540_; lean_object* v_blankLineFloor_x3f_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_549_; 
v_val_536_ = lean_ctor_get(v_openLeaf_x3f_535_, 0);
lean_inc(v_val_536_);
v___x_537_ = l_Lean_Markdown_BlockZipper_leafToBlock(v_s_533_, v_val_536_);
v_z_538_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(v_s_533_, v_z_534_, v___x_537_);
v_document_539_ = lean_ctor_get(v_z_538_, 0);
v_spine_540_ = lean_ctor_get(v_z_538_, 1);
v_blankLineFloor_x3f_541_ = lean_ctor_get(v_z_538_, 3);
v_isSharedCheck_549_ = !lean_is_exclusive(v_z_538_);
if (v_isSharedCheck_549_ == 0)
{
lean_object* v_unused_550_; 
v_unused_550_ = lean_ctor_get(v_z_538_, 2);
lean_dec(v_unused_550_);
v___x_543_ = v_z_538_;
v_isShared_544_ = v_isSharedCheck_549_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_blankLineFloor_x3f_541_);
lean_inc(v_spine_540_);
lean_inc(v_document_539_);
lean_dec(v_z_538_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_549_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_545_ = lean_box(0);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 2, v___x_545_);
v___x_547_ = v___x_543_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_document_539_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_spine_540_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_548_, 3, v_blankLineFloor_x3f_541_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeLeaf___boxed(lean_object* v_s_551_, lean_object* v_z_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_551_, v_z_552_);
lean_dec_ref(v_s_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0(lean_object* v___x_554_, lean_object* v___x_555_, lean_object* v_x_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_554_);
lean_ctor_set(v___x_557_, 1, v___x_555_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0___boxed(lean_object* v___x_559_, lean_object* v___x_560_, lean_object* v_x_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0(v___x_559_, v___x_560_, v_x_561_);
lean_dec(v_x_561_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg(lean_object* v___x_563_, lean_object* v_a_564_){
_start:
{
lean_object* v___y_566_; lean_object* v_snd_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_613_; 
v_snd_570_ = lean_ctor_get(v_a_564_, 1);
v_isSharedCheck_613_ = !lean_is_exclusive(v_a_564_);
if (v_isSharedCheck_613_ == 0)
{
lean_object* v_unused_614_; 
v_unused_614_ = lean_ctor_get(v_a_564_, 0);
lean_dec(v_unused_614_);
v___x_572_ = v_a_564_;
v_isShared_573_ = v_isSharedCheck_613_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_snd_570_);
lean_dec(v_a_564_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_613_;
goto v_resetjp_571_;
}
v___jp_565_:
{
if (lean_obj_tag(v___y_566_) == 0)
{
lean_object* v_a_567_; 
v_a_567_ = lean_ctor_get(v___y_566_, 0);
lean_inc(v_a_567_);
lean_dec_ref_known(v___y_566_, 1);
return v_a_567_;
}
else
{
lean_object* v_a_568_; 
v_a_568_ = lean_ctor_get(v___y_566_, 0);
lean_inc(v_a_568_);
lean_dec_ref_known(v___y_566_, 1);
v_a_564_ = v_a_568_;
goto _start;
}
}
v_resetjp_571_:
{
lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_574_ = lean_box(0);
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = lean_nat_dec_lt(v___x_575_, v_snd_570_);
if (v___x_576_ == 0)
{
lean_object* v___x_578_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 0, v___x_574_);
v___x_578_ = v___x_572_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v_snd_570_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_580_ = lean_unsigned_to_nat(1u);
v___x_581_ = lean_nat_sub(v_snd_570_, v___x_580_);
lean_dec(v_snd_570_);
v___x_582_ = lean_array_get_size(v___x_563_);
v___x_583_ = lean_nat_dec_lt(v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; 
lean_del_object(v___x_572_);
v___x_584_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0(v___x_574_, v___x_581_, v___x_574_);
v___y_566_ = v___x_584_;
goto v___jp_565_;
}
else
{
lean_object* v___x_585_; lean_object* v_container_586_; 
v___x_585_ = lean_array_fget(v___x_563_, v___x_581_);
v_container_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc_ref(v_container_586_);
if (lean_obj_tag(v_container_586_) == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
lean_dec_ref_known(v_container_586_, 1);
lean_dec(v___x_585_);
v___x_587_ = lean_nat_add(v___x_581_, v___x_580_);
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 1, v___x_581_);
lean_ctor_set(v___x_572_, 0, v___x_588_);
v___x_590_ = v___x_572_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v___x_581_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
else
{
lean_object* v_children_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_611_; 
lean_del_object(v___x_572_);
v_children_592_ = lean_ctor_get(v___x_585_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; 
v_unused_612_ = lean_ctor_get(v___x_585_, 0);
lean_dec(v_unused_612_);
v___x_594_ = v___x_585_;
v_isShared_595_ = v_isSharedCheck_611_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_children_592_);
lean_dec(v___x_585_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_611_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v_list_596_; lean_object* v_marker_597_; lean_object* v_contentColumn_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_610_; 
v_list_596_ = lean_ctor_get(v_container_586_, 0);
v_marker_597_ = lean_ctor_get(v_container_586_, 1);
v_contentColumn_598_ = lean_ctor_get(v_container_586_, 2);
v_isSharedCheck_610_ = !lean_is_exclusive(v_container_586_);
if (v_isSharedCheck_610_ == 0)
{
v___x_600_ = v_container_586_;
v_isShared_601_ = v_isSharedCheck_610_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_contentColumn_598_);
lean_inc(v_marker_597_);
lean_inc(v_list_596_);
lean_dec(v_container_586_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_610_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_603_; 
if (v_isShared_601_ == 0)
{
v___x_603_ = v___x_600_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_list_596_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_marker_597_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v_contentColumn_598_);
v___x_603_ = v_reuseFailAlloc_609_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_605_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 0, v___x_603_);
v___x_605_ = v___x_594_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_children_592_);
v___x_605_ = v_reuseFailAlloc_608_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
v___x_607_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___lam__0(v___x_574_, v___x_581_, v___x_606_);
lean_dec_ref_known(v___x_606_, 1);
v___y_566_ = v___x_607_;
goto v___jp_565_;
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg___boxed(lean_object* v___x_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg(v___x_615_, v_a_616_);
lean_dec_ref(v___x_615_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_listLikeFloor(lean_object* v_s_618_, lean_object* v_z_619_){
_start:
{
lean_object* v_spine_620_; lean_object* v_i_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v_fst_625_; 
v_spine_620_ = lean_ctor_get(v_z_619_, 1);
v_i_621_ = lean_array_get_size(v_spine_620_);
v___x_622_ = lean_box(0);
v___x_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
lean_ctor_set(v___x_623_, 1, v_i_621_);
v___x_624_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg(v_spine_620_, v___x_623_);
v_fst_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_fst_625_);
lean_dec_ref(v___x_624_);
if (lean_obj_tag(v_fst_625_) == 0)
{
lean_object* v___x_626_; 
v___x_626_ = lean_unsigned_to_nat(0u);
return v___x_626_;
}
else
{
lean_object* v_val_627_; 
v_val_627_ = lean_ctor_get(v_fst_625_, 0);
lean_inc(v_val_627_);
lean_dec_ref_known(v_fst_625_, 1);
return v_val_627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_listLikeFloor___boxed(lean_object* v_s_628_, lean_object* v_z_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_Lean_Markdown_BlockZipper_listLikeFloor(v_s_628_, v_z_629_);
lean_dec_ref(v_z_629_);
lean_dec_ref(v_s_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0(lean_object* v___x_631_, lean_object* v_s_632_, lean_object* v_inst_633_, lean_object* v_a_634_){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___redArg(v___x_631_, v_a_634_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0___boxed(lean_object* v___x_636_, lean_object* v_s_637_, lean_object* v_inst_638_, lean_object* v_a_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_listLikeFloor_spec__0(v___x_636_, v_s_637_, v_inst_638_, v_a_639_);
lean_dec_ref(v_s_637_);
lean_dec_ref(v___x_636_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordBlankLine(lean_object* v_s_641_, lean_object* v_z_642_){
_start:
{
lean_object* v_document_643_; lean_object* v_spine_644_; lean_object* v_openLeaf_x3f_645_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v_document_643_ = lean_ctor_get(v_z_642_, 0);
lean_inc_ref(v_document_643_);
v_spine_644_ = lean_ctor_get(v_z_642_, 1);
lean_inc_ref(v_spine_644_);
v_openLeaf_x3f_645_ = lean_ctor_get(v_z_642_, 2);
lean_inc(v_openLeaf_x3f_645_);
v___x_663_ = lean_array_get_size(v_spine_644_);
v___x_664_ = lean_unsigned_to_nat(1u);
v___x_665_ = lean_nat_sub(v___x_663_, v___x_664_);
v___x_666_ = lean_nat_dec_lt(v___x_665_, v___x_663_);
if (v___x_666_ == 0)
{
lean_object* v_pendingList_x3f_667_; 
lean_dec(v___x_665_);
v_pendingList_x3f_667_ = lean_ctor_get(v_document_643_, 1);
if (lean_obj_tag(v_pendingList_x3f_667_) == 0)
{
lean_dec_ref(v_z_642_);
goto v___jp_660_;
}
else
{
goto v___jp_646_;
}
}
else
{
lean_object* v___x_668_; lean_object* v_container_669_; 
v___x_668_ = lean_array_fget_borrowed(v_spine_644_, v___x_665_);
lean_dec(v___x_665_);
v_container_669_ = lean_ctor_get(v___x_668_, 0);
if (lean_obj_tag(v_container_669_) == 0)
{
lean_object* v_children_670_; lean_object* v_pendingList_x3f_671_; 
v_children_670_ = lean_ctor_get(v___x_668_, 1);
v_pendingList_x3f_671_ = lean_ctor_get(v_children_670_, 1);
if (lean_obj_tag(v_pendingList_x3f_671_) == 0)
{
lean_dec_ref(v_z_642_);
goto v___jp_660_;
}
else
{
goto v___jp_646_;
}
}
else
{
goto v___jp_646_;
}
}
v___jp_646_:
{
lean_object* v___x_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_655_; 
v___x_647_ = l_Lean_Markdown_BlockZipper_listLikeFloor(v_s_641_, v_z_642_);
v_isSharedCheck_655_ = !lean_is_exclusive(v_z_642_);
if (v_isSharedCheck_655_ == 0)
{
lean_object* v_unused_656_; lean_object* v_unused_657_; lean_object* v_unused_658_; lean_object* v_unused_659_; 
v_unused_656_ = lean_ctor_get(v_z_642_, 3);
lean_dec(v_unused_656_);
v_unused_657_ = lean_ctor_get(v_z_642_, 2);
lean_dec(v_unused_657_);
v_unused_658_ = lean_ctor_get(v_z_642_, 1);
lean_dec(v_unused_658_);
v_unused_659_ = lean_ctor_get(v_z_642_, 0);
lean_dec(v_unused_659_);
v___x_649_ = v_z_642_;
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
else
{
lean_dec(v_z_642_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; lean_object* v___x_653_; 
v___x_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_647_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 3, v___x_651_);
v___x_653_ = v___x_649_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_document_643_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_spine_644_);
lean_ctor_set(v_reuseFailAlloc_654_, 2, v_openLeaf_x3f_645_);
lean_ctor_set(v_reuseFailAlloc_654_, 3, v___x_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
v___jp_660_:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_box(0);
v___x_662_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_662_, 0, v_document_643_);
lean_ctor_set(v___x_662_, 1, v_spine_644_);
lean_ctor_set(v___x_662_, 2, v_openLeaf_x3f_645_);
lean_ctor_set(v___x_662_, 3, v___x_661_);
return v___x_662_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordBlankLine___boxed(lean_object* v_s_672_, lean_object* v_z_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Lean_Markdown_BlockZipper_recordBlankLine(v_s_672_, v_z_673_);
lean_dec_ref(v_s_672_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine___redArg(lean_object* v_z_675_){
_start:
{
lean_object* v_document_676_; lean_object* v_spine_677_; lean_object* v_openLeaf_x3f_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_686_; 
v_document_676_ = lean_ctor_get(v_z_675_, 0);
v_spine_677_ = lean_ctor_get(v_z_675_, 1);
v_openLeaf_x3f_678_ = lean_ctor_get(v_z_675_, 2);
v_isSharedCheck_686_ = !lean_is_exclusive(v_z_675_);
if (v_isSharedCheck_686_ == 0)
{
lean_object* v_unused_687_; 
v_unused_687_ = lean_ctor_get(v_z_675_, 3);
lean_dec(v_unused_687_);
v___x_680_ = v_z_675_;
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_openLeaf_x3f_678_);
lean_inc(v_spine_677_);
lean_inc(v_document_676_);
lean_dec(v_z_675_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v___x_684_; 
v___x_682_ = lean_box(0);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 3, v___x_682_);
v___x_684_ = v___x_680_;
goto v_reusejp_683_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v_document_676_);
lean_ctor_set(v_reuseFailAlloc_685_, 1, v_spine_677_);
lean_ctor_set(v_reuseFailAlloc_685_, 2, v_openLeaf_x3f_678_);
lean_ctor_set(v_reuseFailAlloc_685_, 3, v___x_682_);
v___x_684_ = v_reuseFailAlloc_685_;
goto v_reusejp_683_;
}
v_reusejp_683_:
{
return v___x_684_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine(lean_object* v_s_688_, lean_object* v_z_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_Markdown_BlockZipper_recordContentLine___redArg(v_z_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_recordContentLine___boxed(lean_object* v_s_691_, lean_object* v_z_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lean_Markdown_BlockZipper_recordContentLine(v_s_691_, v_z_692_);
lean_dec_ref(v_s_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg(lean_object* v_z_694_, lean_object* v_floor_695_){
_start:
{
lean_object* v_document_696_; lean_object* v_spine_697_; lean_object* v_openLeaf_x3f_698_; lean_object* v_blankLineFloor_x3f_699_; lean_object* v___x_700_; lean_object* v___x_701_; uint8_t v___x_702_; 
v_document_696_ = lean_ctor_get(v_z_694_, 0);
v_spine_697_ = lean_ctor_get(v_z_694_, 1);
v_openLeaf_x3f_698_ = lean_ctor_get(v_z_694_, 2);
v_blankLineFloor_x3f_699_ = lean_ctor_get(v_z_694_, 3);
v___x_700_ = lean_array_get_size(v_spine_697_);
v___x_701_ = lean_unsigned_to_nat(0u);
v___x_702_ = lean_nat_dec_eq(v___x_700_, v___x_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; lean_object* v_top_704_; uint8_t v___x_705_; 
v___x_703_ = lean_unsigned_to_nat(1u);
v_top_704_ = lean_nat_sub(v___x_700_, v___x_703_);
v___x_705_ = lean_nat_dec_lt(v_top_704_, v_floor_695_);
if (v___x_705_ == 0)
{
lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_761_; 
lean_inc(v_blankLineFloor_x3f_699_);
lean_inc(v_openLeaf_x3f_698_);
lean_inc_ref(v_spine_697_);
lean_inc_ref(v_document_696_);
v_isSharedCheck_761_ = !lean_is_exclusive(v_z_694_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; lean_object* v_unused_763_; lean_object* v_unused_764_; lean_object* v_unused_765_; 
v_unused_762_ = lean_ctor_get(v_z_694_, 3);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_z_694_, 2);
lean_dec(v_unused_763_);
v_unused_764_ = lean_ctor_get(v_z_694_, 1);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v_z_694_, 0);
lean_dec(v_unused_765_);
v___x_707_ = v_z_694_;
v_isShared_708_ = v_isSharedCheck_761_;
goto v_resetjp_706_;
}
else
{
lean_dec(v_z_694_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_761_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
uint8_t v___x_709_; 
v___x_709_ = lean_nat_dec_lt(v_top_704_, v___x_700_);
if (v___x_709_ == 0)
{
lean_object* v___x_711_; 
lean_dec(v_top_704_);
if (v_isShared_708_ == 0)
{
v___x_711_ = v___x_707_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_document_696_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_spine_697_);
lean_ctor_set(v_reuseFailAlloc_712_, 2, v_openLeaf_x3f_698_);
lean_ctor_set(v_reuseFailAlloc_712_, 3, v_blankLineFloor_x3f_699_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
else
{
lean_object* v_v_713_; lean_object* v_container_714_; lean_object* v_children_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_760_; 
v_v_713_ = lean_array_fget(v_spine_697_, v_top_704_);
v_container_714_ = lean_ctor_get(v_v_713_, 0);
v_children_715_ = lean_ctor_get(v_v_713_, 1);
v_isSharedCheck_760_ = !lean_is_exclusive(v_v_713_);
if (v_isSharedCheck_760_ == 0)
{
v___x_717_ = v_v_713_;
v_isShared_718_ = v_isSharedCheck_760_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_children_715_);
lean_inc(v_container_714_);
lean_dec(v_v_713_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_760_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v_xs_x27_720_; lean_object* v___y_722_; 
v___x_719_ = lean_box(0);
v_xs_x27_720_ = lean_array_fset(v_spine_697_, v_top_704_, v___x_719_);
if (lean_obj_tag(v_container_714_) == 0)
{
lean_object* v_markers_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_737_; 
v_markers_727_ = lean_ctor_get(v_container_714_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v_container_714_);
if (v_isSharedCheck_737_ == 0)
{
v___x_729_ = v_container_714_;
v_isShared_730_ = v_isSharedCheck_737_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_markers_727_);
lean_dec(v_container_714_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_737_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_markers_727_);
v___x_732_ = v_reuseFailAlloc_736_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_734_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 0, v___x_732_);
v___x_734_ = v___x_717_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_children_715_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
v___y_722_ = v___x_734_;
goto v___jp_721_;
}
}
}
}
else
{
lean_object* v_list_738_; lean_object* v_marker_739_; lean_object* v_contentColumn_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_759_; 
v_list_738_ = lean_ctor_get(v_container_714_, 0);
v_marker_739_ = lean_ctor_get(v_container_714_, 1);
v_contentColumn_740_ = lean_ctor_get(v_container_714_, 2);
v_isSharedCheck_759_ = !lean_is_exclusive(v_container_714_);
if (v_isSharedCheck_759_ == 0)
{
v___x_742_ = v_container_714_;
v_isShared_743_ = v_isSharedCheck_759_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_contentColumn_740_);
lean_inc(v_marker_739_);
lean_inc(v_list_738_);
lean_dec(v_container_714_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_759_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v_kind_744_; lean_object* v_items_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_758_; 
v_kind_744_ = lean_ctor_get(v_list_738_, 0);
v_items_745_ = lean_ctor_get(v_list_738_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v_list_738_);
if (v_isSharedCheck_758_ == 0)
{
v___x_747_ = v_list_738_;
v_isShared_748_ = v_isSharedCheck_758_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_items_745_);
lean_inc(v_kind_744_);
lean_dec(v_list_738_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_758_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_750_; 
if (v_isShared_748_ == 0)
{
v___x_750_ = v___x_747_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_kind_744_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_items_745_);
v___x_750_ = v_reuseFailAlloc_757_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_752_; 
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*2, v___x_709_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 0, v___x_750_);
v___x_752_ = v___x_742_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_marker_739_);
lean_ctor_set(v_reuseFailAlloc_756_, 2, v_contentColumn_740_);
v___x_752_ = v_reuseFailAlloc_756_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_754_; 
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 0, v___x_752_);
v___x_754_ = v___x_717_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v_children_715_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
v___y_722_ = v___x_754_;
goto v___jp_721_;
}
}
}
}
}
}
v___jp_721_:
{
lean_object* v___x_723_; lean_object* v___x_725_; 
v___x_723_ = lean_array_fset(v_xs_x27_720_, v_top_704_, v___y_722_);
lean_dec(v_top_704_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v___x_723_);
v___x_725_ = v___x_707_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_document_696_);
lean_ctor_set(v_reuseFailAlloc_726_, 1, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_726_, 2, v_openLeaf_x3f_698_);
lean_ctor_set(v_reuseFailAlloc_726_, 3, v_blankLineFloor_x3f_699_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
}
}
}
else
{
lean_dec(v_top_704_);
return v_z_694_;
}
}
else
{
return v_z_694_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg___boxed(lean_object* v_z_766_, lean_object* v_floor_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg(v_z_766_, v_floor_767_);
lean_dec(v_floor_767_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove(lean_object* v_s_769_, lean_object* v_z_770_, lean_object* v_floor_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg(v_z_770_, v_floor_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___boxed(lean_object* v_s_773_, lean_object* v_z_774_, lean_object* v_floor_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove(v_s_773_, v_z_774_, v_floor_775_);
lean_dec(v_floor_775_);
lean_dec_ref(v_s_773_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(lean_object* v_z_777_){
_start:
{
lean_object* v_blankLineFloor_x3f_778_; 
v_blankLineFloor_x3f_778_ = lean_ctor_get(v_z_777_, 3);
if (lean_obj_tag(v_blankLineFloor_x3f_778_) == 0)
{
return v_z_777_;
}
else
{
lean_object* v_val_779_; lean_object* v___x_780_; lean_object* v_document_781_; lean_object* v_spine_782_; lean_object* v_openLeaf_x3f_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_791_; 
v_val_779_ = lean_ctor_get(v_blankLineFloor_x3f_778_, 0);
lean_inc(v_val_779_);
v___x_780_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_markLooseAbove___redArg(v_z_777_, v_val_779_);
lean_dec(v_val_779_);
v_document_781_ = lean_ctor_get(v___x_780_, 0);
v_spine_782_ = lean_ctor_get(v___x_780_, 1);
v_openLeaf_x3f_783_ = lean_ctor_get(v___x_780_, 2);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_791_ == 0)
{
lean_object* v_unused_792_; 
v_unused_792_ = lean_ctor_get(v___x_780_, 3);
lean_dec(v_unused_792_);
v___x_785_ = v___x_780_;
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_openLeaf_x3f_783_);
lean_inc(v_spine_782_);
lean_inc(v_document_781_);
lean_dec(v___x_780_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_787_; lean_object* v___x_789_; 
v___x_787_ = lean_box(0);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 3, v___x_787_);
v___x_789_ = v___x_785_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_document_781_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_spine_782_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v_openLeaf_x3f_783_);
lean_ctor_set(v_reuseFailAlloc_790_, 3, v___x_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock(lean_object* v_s_793_, lean_object* v_z_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v_z_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___boxed(lean_object* v_s_796_, lean_object* v_z_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock(v_s_796_, v_z_797_);
lean_dec_ref(v_s_796_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeContainer(lean_object* v_s_799_, lean_object* v_z_800_){
_start:
{
lean_object* v_z_801_; lean_object* v_document_802_; lean_object* v_spine_803_; lean_object* v_openLeaf_x3f_804_; lean_object* v_blankLineFloor_x3f_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v_z_801_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_799_, v_z_800_);
v_document_802_ = lean_ctor_get(v_z_801_, 0);
v_spine_803_ = lean_ctor_get(v_z_801_, 1);
v_openLeaf_x3f_804_ = lean_ctor_get(v_z_801_, 2);
v_blankLineFloor_x3f_805_ = lean_ctor_get(v_z_801_, 3);
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = lean_array_get_size(v_spine_803_);
v___x_808_ = lean_nat_dec_lt(v___x_806_, v___x_807_);
if (v___x_808_ == 0)
{
return v_z_801_;
}
else
{
lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_883_; 
lean_inc(v_blankLineFloor_x3f_805_);
lean_inc(v_openLeaf_x3f_804_);
lean_inc_ref(v_spine_803_);
lean_inc_ref(v_document_802_);
v_isSharedCheck_883_ = !lean_is_exclusive(v_z_801_);
if (v_isSharedCheck_883_ == 0)
{
lean_object* v_unused_884_; lean_object* v_unused_885_; lean_object* v_unused_886_; lean_object* v_unused_887_; 
v_unused_884_ = lean_ctor_get(v_z_801_, 3);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_z_801_, 2);
lean_dec(v_unused_885_);
v_unused_886_ = lean_ctor_get(v_z_801_, 1);
lean_dec(v_unused_886_);
v_unused_887_ = lean_ctor_get(v_z_801_, 0);
lean_dec(v_unused_887_);
v___x_810_ = v_z_801_;
v_isShared_811_ = v_isSharedCheck_883_;
goto v_resetjp_809_;
}
else
{
lean_dec(v_z_801_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_883_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v_frame_814_; lean_object* v_container_815_; lean_object* v_children_816_; lean_object* v___x_817_; lean_object* v_children_818_; 
v___x_812_ = lean_unsigned_to_nat(1u);
v___x_813_ = lean_nat_sub(v___x_807_, v___x_812_);
v_frame_814_ = lean_array_fget_borrowed(v_spine_803_, v___x_813_);
lean_dec(v___x_813_);
v_container_815_ = lean_ctor_get(v_frame_814_, 0);
lean_inc_ref(v_container_815_);
v_children_816_ = lean_ctor_get(v_frame_814_, 1);
lean_inc_ref(v_children_816_);
v___x_817_ = lean_array_pop(v_spine_803_);
v_children_818_ = l_Lean_Markdown_Children_flushLists(v_s_799_, v_children_816_);
if (lean_obj_tag(v_container_815_) == 0)
{
lean_object* v_markers_819_; lean_object* v_blocks_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_831_; 
v_markers_819_ = lean_ctor_get(v_container_815_, 0);
lean_inc_ref(v_markers_819_);
lean_dec_ref_known(v_container_815_, 1);
v_blocks_820_ = lean_ctor_get(v_children_818_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v_children_818_);
if (v_isSharedCheck_831_ == 0)
{
lean_object* v_unused_832_; 
v_unused_832_ = lean_ctor_get(v_children_818_, 1);
lean_dec(v_unused_832_);
v___x_822_ = v_children_818_;
v_isShared_823_ = v_isSharedCheck_831_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_blocks_820_);
lean_dec(v_children_818_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_831_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v_z_825_; 
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_817_);
v_z_825_ = v___x_810_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_document_802_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_830_, 2, v_openLeaf_x3f_804_);
lean_ctor_set(v_reuseFailAlloc_830_, 3, v_blankLineFloor_x3f_805_);
v_z_825_ = v_reuseFailAlloc_830_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_827_; 
if (v_isShared_823_ == 0)
{
lean_ctor_set_tag(v___x_822_, 6);
lean_ctor_set(v___x_822_, 1, v_blocks_820_);
lean_ctor_set(v___x_822_, 0, v_markers_819_);
v___x_827_ = v___x_822_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v_markers_819_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v_blocks_820_);
v___x_827_ = v_reuseFailAlloc_829_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
lean_object* v___x_828_; 
v___x_828_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(v_s_799_, v_z_825_, v___x_827_);
return v___x_828_;
}
}
}
}
else
{
lean_object* v_list_833_; lean_object* v_marker_834_; lean_object* v_kind_835_; uint8_t v_loose_836_; lean_object* v_items_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_882_; 
v_list_833_ = lean_ctor_get(v_container_815_, 0);
lean_inc_ref(v_list_833_);
v_marker_834_ = lean_ctor_get(v_container_815_, 1);
lean_inc_ref(v_marker_834_);
lean_dec_ref_known(v_container_815_, 3);
v_kind_835_ = lean_ctor_get(v_list_833_, 0);
v_loose_836_ = lean_ctor_get_uint8(v_list_833_, sizeof(void*)*2);
v_items_837_ = lean_ctor_get(v_list_833_, 1);
v_isSharedCheck_882_ = !lean_is_exclusive(v_list_833_);
if (v_isSharedCheck_882_ == 0)
{
v___x_839_ = v_list_833_;
v_isShared_840_ = v_isSharedCheck_882_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_items_837_);
lean_inc(v_kind_835_);
lean_dec(v_list_833_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_882_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v_blocks_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_880_; 
v_blocks_841_ = lean_ctor_get(v_children_818_, 0);
v_isSharedCheck_880_ = !lean_is_exclusive(v_children_818_);
if (v_isSharedCheck_880_ == 0)
{
lean_object* v_unused_881_; 
v_unused_881_ = lean_ctor_get(v_children_818_, 1);
lean_dec(v_unused_881_);
v___x_843_ = v_children_818_;
v_isShared_844_ = v_isSharedCheck_880_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_blocks_841_);
lean_dec(v_children_818_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_880_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_846_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v_blocks_841_);
lean_ctor_set(v___x_843_, 0, v_marker_834_);
v___x_846_ = v___x_843_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_marker_834_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_blocks_841_);
v___x_846_ = v_reuseFailAlloc_879_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; lean_object* v_list_849_; 
v___x_847_ = lean_array_push(v_items_837_, v___x_846_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v___x_847_);
v_list_849_ = v___x_839_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_kind_835_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_847_);
lean_ctor_set_uint8(v_reuseFailAlloc_878_, sizeof(void*)*2, v_loose_836_);
v_list_849_ = v_reuseFailAlloc_878_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = lean_array_get_size(v___x_817_);
v___x_851_ = lean_nat_dec_eq(v___x_850_, v___x_806_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_852_ = lean_nat_sub(v___x_850_, v___x_812_);
v___x_853_ = lean_nat_dec_lt(v___x_852_, v___x_850_);
if (v___x_853_ == 0)
{
lean_object* v___x_855_; 
lean_dec(v___x_852_);
lean_dec_ref(v_list_849_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_817_);
v___x_855_ = v___x_810_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_document_802_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v_openLeaf_x3f_804_);
lean_ctor_set(v_reuseFailAlloc_856_, 3, v_blankLineFloor_x3f_805_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
else
{
lean_object* v_v_857_; lean_object* v_container_858_; lean_object* v_children_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_873_; 
v_v_857_ = lean_array_fget(v___x_817_, v___x_852_);
v_container_858_ = lean_ctor_get(v_v_857_, 0);
v_children_859_ = lean_ctor_get(v_v_857_, 1);
v_isSharedCheck_873_ = !lean_is_exclusive(v_v_857_);
if (v_isSharedCheck_873_ == 0)
{
v___x_861_ = v_v_857_;
v_isShared_862_ = v_isSharedCheck_873_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_children_859_);
lean_inc(v_container_858_);
lean_dec(v_v_857_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_873_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v_xs_x27_864_; lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_863_ = lean_box(0);
v_xs_x27_864_ = lean_array_fset(v___x_817_, v___x_852_, v___x_863_);
v___x_865_ = l_Lean_Markdown_Children_setPendingList(v_s_799_, v_children_859_, v_list_849_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 1, v___x_865_);
v___x_867_ = v___x_861_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_container_858_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_865_);
v___x_867_ = v_reuseFailAlloc_872_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = lean_array_fset(v_xs_x27_864_, v___x_852_, v___x_867_);
lean_dec(v___x_852_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_868_);
v___x_870_ = v___x_810_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_document_802_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_871_, 2, v_openLeaf_x3f_804_);
lean_ctor_set(v_reuseFailAlloc_871_, 3, v_blankLineFloor_x3f_805_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
}
}
else
{
lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_874_ = l_Lean_Markdown_Children_setPendingList(v_s_799_, v_document_802_, v_list_849_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 1, v___x_817_);
lean_ctor_set(v___x_810_, 0, v___x_874_);
v___x_876_ = v___x_810_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_874_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_877_, 2, v_openLeaf_x3f_804_);
lean_ctor_set(v_reuseFailAlloc_877_, 3, v_blankLineFloor_x3f_805_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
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
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeContainer___boxed(lean_object* v_s_888_, lean_object* v_z_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_888_, v_z_889_);
lean_dec_ref(v_s_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openBlockquote(lean_object* v_s_891_, lean_object* v_z_892_, lean_object* v_markers_893_){
_start:
{
lean_object* v___x_894_; lean_object* v_z_895_; lean_object* v_document_896_; lean_object* v_spine_897_; lean_object* v_openLeaf_x3f_898_; lean_object* v_blankLineFloor_x3f_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_910_; 
v___x_894_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_891_, v_z_892_);
v_z_895_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v___x_894_);
v_document_896_ = lean_ctor_get(v_z_895_, 0);
v_spine_897_ = lean_ctor_get(v_z_895_, 1);
v_openLeaf_x3f_898_ = lean_ctor_get(v_z_895_, 2);
v_blankLineFloor_x3f_899_ = lean_ctor_get(v_z_895_, 3);
v_isSharedCheck_910_ = !lean_is_exclusive(v_z_895_);
if (v_isSharedCheck_910_ == 0)
{
v___x_901_ = v_z_895_;
v_isShared_902_ = v_isSharedCheck_910_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_blankLineFloor_x3f_899_);
lean_inc(v_openLeaf_x3f_898_);
lean_inc(v_spine_897_);
lean_inc(v_document_896_);
lean_dec(v_z_895_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_910_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_903_, 0, v_markers_893_);
v___x_904_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_903_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_array_push(v_spine_897_, v___x_905_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_906_);
v___x_908_ = v___x_901_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_document_896_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_909_, 2, v_openLeaf_x3f_898_);
lean_ctor_set(v_reuseFailAlloc_909_, 3, v_blankLineFloor_x3f_899_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openBlockquote___boxed(lean_object* v_s_911_, lean_object* v_z_912_, lean_object* v_markers_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lean_Markdown_BlockZipper_openBlockquote(v_s_911_, v_z_912_, v_markers_913_);
lean_dec_ref(v_s_911_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openItem(lean_object* v_s_917_, lean_object* v_z_918_, lean_object* v_kind_919_, lean_object* v_marker_920_, lean_object* v_contentColumn_921_){
_start:
{
lean_object* v_fst_923_; lean_object* v_snd_924_; lean_object* v_z_961_; lean_object* v_document_962_; lean_object* v_spine_963_; lean_object* v_openLeaf_x3f_964_; lean_object* v_blankLineFloor_x3f_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_998_; 
v_z_961_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_917_, v_z_918_);
v_document_962_ = lean_ctor_get(v_z_961_, 0);
v_spine_963_ = lean_ctor_get(v_z_961_, 1);
v_openLeaf_x3f_964_ = lean_ctor_get(v_z_961_, 2);
v_blankLineFloor_x3f_965_ = lean_ctor_get(v_z_961_, 3);
v_isSharedCheck_998_ = !lean_is_exclusive(v_z_961_);
if (v_isSharedCheck_998_ == 0)
{
v___x_967_ = v_z_961_;
v_isShared_968_ = v_isSharedCheck_998_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_blankLineFloor_x3f_965_);
lean_inc(v_openLeaf_x3f_964_);
lean_inc(v_spine_963_);
lean_inc(v_document_962_);
lean_dec(v_z_961_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_998_;
goto v_resetjp_966_;
}
v___jp_922_:
{
if (lean_obj_tag(v_snd_924_) == 0)
{
lean_object* v_z_925_; lean_object* v_document_926_; lean_object* v_spine_927_; lean_object* v_openLeaf_x3f_928_; lean_object* v_blankLineFloor_x3f_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_943_; 
v_z_925_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v_fst_923_);
v_document_926_ = lean_ctor_get(v_z_925_, 0);
v_spine_927_ = lean_ctor_get(v_z_925_, 1);
v_openLeaf_x3f_928_ = lean_ctor_get(v_z_925_, 2);
v_blankLineFloor_x3f_929_ = lean_ctor_get(v_z_925_, 3);
v_isSharedCheck_943_ = !lean_is_exclusive(v_z_925_);
if (v_isSharedCheck_943_ == 0)
{
v___x_931_ = v_z_925_;
v_isShared_932_ = v_isSharedCheck_943_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_blankLineFloor_x3f_929_);
lean_inc(v_openLeaf_x3f_928_);
lean_inc(v_spine_927_);
lean_inc(v_document_926_);
lean_dec(v_z_925_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_943_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
uint8_t v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_941_; 
v___x_933_ = 0;
v___x_934_ = ((lean_object*)(l_Lean_Markdown_BlockZipper_openItem___closed__0));
v___x_935_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_935_, 0, v_kind_919_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
lean_ctor_set_uint8(v___x_935_, sizeof(void*)*2, v___x_933_);
v___x_936_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v_marker_920_);
lean_ctor_set(v___x_936_, 2, v_contentColumn_921_);
v___x_937_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_936_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = lean_array_push(v_spine_927_, v___x_938_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 1, v___x_939_);
v___x_941_ = v___x_931_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_document_926_);
lean_ctor_set(v_reuseFailAlloc_942_, 1, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_942_, 2, v_openLeaf_x3f_928_);
lean_ctor_set(v_reuseFailAlloc_942_, 3, v_blankLineFloor_x3f_929_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
else
{
lean_object* v_val_944_; lean_object* v_document_945_; lean_object* v_spine_946_; lean_object* v_openLeaf_x3f_947_; lean_object* v_blankLineFloor_x3f_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_960_; 
lean_dec_ref(v_kind_919_);
v_val_944_ = lean_ctor_get(v_snd_924_, 0);
lean_inc(v_val_944_);
lean_dec_ref_known(v_snd_924_, 1);
v_document_945_ = lean_ctor_get(v_fst_923_, 0);
v_spine_946_ = lean_ctor_get(v_fst_923_, 1);
v_openLeaf_x3f_947_ = lean_ctor_get(v_fst_923_, 2);
v_blankLineFloor_x3f_948_ = lean_ctor_get(v_fst_923_, 3);
v_isSharedCheck_960_ = !lean_is_exclusive(v_fst_923_);
if (v_isSharedCheck_960_ == 0)
{
v___x_950_ = v_fst_923_;
v_isShared_951_ = v_isSharedCheck_960_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_blankLineFloor_x3f_948_);
lean_inc(v_openLeaf_x3f_947_);
lean_inc(v_spine_946_);
lean_inc(v_document_945_);
lean_dec(v_fst_923_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_960_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v_z_957_; 
v___x_952_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_952_, 0, v_val_944_);
lean_ctor_set(v___x_952_, 1, v_marker_920_);
lean_ctor_set(v___x_952_, 2, v_contentColumn_921_);
v___x_953_ = lean_obj_once(&l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0, &l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0_once, _init_l_Lean_Markdown_instInhabitedZipperFrame_default___redArg___closed__0);
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_952_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v___x_955_ = lean_array_push(v_spine_946_, v___x_954_);
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 1, v___x_955_);
v_z_957_ = v___x_950_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_document_945_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_955_);
lean_ctor_set(v_reuseFailAlloc_959_, 2, v_openLeaf_x3f_947_);
lean_ctor_set(v_reuseFailAlloc_959_, 3, v_blankLineFloor_x3f_948_);
v_z_957_ = v_reuseFailAlloc_959_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
lean_object* v___x_958_; 
v___x_958_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v_z_957_);
return v___x_958_;
}
}
}
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_array_get_size(v_spine_963_);
v___x_971_ = lean_nat_dec_lt(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; lean_object* v_fst_973_; lean_object* v_snd_974_; lean_object* v___x_976_; 
v___x_972_ = l_Lean_Markdown_Children_takePendingList___redArg(v_document_962_, v_kind_919_);
v_fst_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_fst_973_);
v_snd_974_ = lean_ctor_get(v___x_972_, 1);
lean_inc(v_snd_974_);
lean_dec_ref(v___x_972_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 0, v_fst_973_);
v___x_976_ = v___x_967_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_fst_973_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_spine_963_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v_openLeaf_x3f_964_);
lean_ctor_set(v_reuseFailAlloc_977_, 3, v_blankLineFloor_x3f_965_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
v_fst_923_ = v___x_976_;
v_snd_924_ = v_snd_974_;
goto v___jp_922_;
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v_frame_980_; lean_object* v_container_981_; lean_object* v_children_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_997_; 
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_nat_sub(v___x_970_, v___x_978_);
v_frame_980_ = lean_array_fget(v_spine_963_, v___x_979_);
lean_dec(v___x_979_);
v_container_981_ = lean_ctor_get(v_frame_980_, 0);
v_children_982_ = lean_ctor_get(v_frame_980_, 1);
v_isSharedCheck_997_ = !lean_is_exclusive(v_frame_980_);
if (v_isSharedCheck_997_ == 0)
{
v___x_984_ = v_frame_980_;
v_isShared_985_ = v_isSharedCheck_997_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_children_982_);
lean_inc(v_container_981_);
lean_dec(v_frame_980_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_997_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v_fst_987_; lean_object* v_snd_988_; lean_object* v_spine_989_; lean_object* v___x_991_; 
v___x_986_ = l_Lean_Markdown_Children_takePendingList___redArg(v_children_982_, v_kind_919_);
v_fst_987_ = lean_ctor_get(v___x_986_, 0);
lean_inc(v_fst_987_);
v_snd_988_ = lean_ctor_get(v___x_986_, 1);
lean_inc(v_snd_988_);
lean_dec_ref(v___x_986_);
v_spine_989_ = lean_array_pop(v_spine_963_);
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v_fst_987_);
v___x_991_ = v___x_984_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_container_981_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v_fst_987_);
v___x_991_ = v_reuseFailAlloc_996_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_992_ = lean_array_push(v_spine_989_, v___x_991_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 1, v___x_992_);
v___x_994_ = v___x_967_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_document_962_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_995_, 2, v_openLeaf_x3f_964_);
lean_ctor_set(v_reuseFailAlloc_995_, 3, v_blankLineFloor_x3f_965_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
v_fst_923_ = v___x_994_;
v_snd_924_ = v_snd_988_;
goto v___jp_922_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openItem___boxed(lean_object* v_s_999_, lean_object* v_z_1000_, lean_object* v_kind_1001_, lean_object* v_marker_1002_, lean_object* v_contentColumn_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Lean_Markdown_BlockZipper_openItem(v_s_999_, v_z_1000_, v_kind_1001_, v_marker_1002_, v_contentColumn_1003_);
lean_dec_ref(v_s_999_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openLeaf(lean_object* v_s_1005_, lean_object* v_z_1006_, lean_object* v_l_1007_){
_start:
{
lean_object* v___x_1008_; lean_object* v_z_1009_; lean_object* v_document_1010_; lean_object* v_spine_1011_; lean_object* v_blankLineFloor_x3f_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1020_; 
v___x_1008_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_1005_, v_z_1006_);
v_z_1009_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v___x_1008_);
v_document_1010_ = lean_ctor_get(v_z_1009_, 0);
v_spine_1011_ = lean_ctor_get(v_z_1009_, 1);
v_blankLineFloor_x3f_1012_ = lean_ctor_get(v_z_1009_, 3);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_z_1009_);
if (v_isSharedCheck_1020_ == 0)
{
lean_object* v_unused_1021_; 
v_unused_1021_ = lean_ctor_get(v_z_1009_, 2);
lean_dec(v_unused_1021_);
v___x_1014_ = v_z_1009_;
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_blankLineFloor_x3f_1012_);
lean_inc(v_spine_1011_);
lean_inc(v_document_1010_);
lean_dec(v_z_1009_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1016_; lean_object* v___x_1018_; 
v___x_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1016_, 0, v_l_1007_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 2, v___x_1016_);
v___x_1018_ = v___x_1014_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_document_1010_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v_spine_1011_);
lean_ctor_set(v_reuseFailAlloc_1019_, 2, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1019_, 3, v_blankLineFloor_x3f_1012_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
return v___x_1018_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_openLeaf___boxed(lean_object* v_s_1022_, lean_object* v_z_1023_, lean_object* v_l_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Lean_Markdown_BlockZipper_openLeaf(v_s_1022_, v_z_1023_, v_l_1024_);
lean_dec_ref(v_s_1022_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_addBlock(lean_object* v_s_1026_, lean_object* v_z_1027_, lean_object* v_b_1028_){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1029_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_1026_, v_z_1027_);
v___x_1030_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_startBlock___redArg(v___x_1029_);
v___x_1031_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(v_s_1026_, v___x_1030_, v_b_1028_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_addBlock___boxed(lean_object* v_s_1032_, lean_object* v_z_1033_, lean_object* v_b_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l_Lean_Markdown_BlockZipper_addBlock(v_s_1032_, v_z_1033_, v_b_1034_);
lean_dec_ref(v_s_1032_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf___redArg(lean_object* v_z_1036_, lean_object* v_f_1037_){
_start:
{
lean_object* v_openLeaf_x3f_1038_; 
v_openLeaf_x3f_1038_ = lean_ctor_get(v_z_1036_, 2);
lean_inc(v_openLeaf_x3f_1038_);
if (lean_obj_tag(v_openLeaf_x3f_1038_) == 0)
{
lean_dec_ref(v_f_1037_);
return v_z_1036_;
}
else
{
lean_object* v_document_1039_; lean_object* v_spine_1040_; lean_object* v_blankLineFloor_x3f_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1057_; 
v_document_1039_ = lean_ctor_get(v_z_1036_, 0);
v_spine_1040_ = lean_ctor_get(v_z_1036_, 1);
v_blankLineFloor_x3f_1041_ = lean_ctor_get(v_z_1036_, 3);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_z_1036_);
if (v_isSharedCheck_1057_ == 0)
{
lean_object* v_unused_1058_; 
v_unused_1058_ = lean_ctor_get(v_z_1036_, 2);
lean_dec(v_unused_1058_);
v___x_1043_ = v_z_1036_;
v_isShared_1044_ = v_isSharedCheck_1057_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_blankLineFloor_x3f_1041_);
lean_inc(v_spine_1040_);
lean_inc(v_document_1039_);
lean_dec(v_z_1036_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1057_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v_val_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1056_; 
v_val_1045_ = lean_ctor_get(v_openLeaf_x3f_1038_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_openLeaf_x3f_1038_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1047_ = v_openLeaf_x3f_1038_;
v_isShared_1048_ = v_isSharedCheck_1056_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_val_1045_);
lean_dec(v_openLeaf_x3f_1038_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1056_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1049_; lean_object* v___x_1051_; 
v___x_1049_ = lean_apply_1(v_f_1037_, v_val_1045_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 0, v___x_1049_);
v___x_1051_ = v___x_1047_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1053_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 2, v___x_1051_);
v___x_1053_ = v___x_1043_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_document_1039_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_spine_1040_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v___x_1051_);
lean_ctor_set(v_reuseFailAlloc_1054_, 3, v_blankLineFloor_x3f_1041_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf(lean_object* v_s_1059_, lean_object* v_z_1060_, lean_object* v_f_1061_){
_start:
{
lean_object* v_openLeaf_x3f_1062_; 
v_openLeaf_x3f_1062_ = lean_ctor_get(v_z_1060_, 2);
lean_inc(v_openLeaf_x3f_1062_);
if (lean_obj_tag(v_openLeaf_x3f_1062_) == 0)
{
lean_dec_ref(v_f_1061_);
return v_z_1060_;
}
else
{
lean_object* v_document_1063_; lean_object* v_spine_1064_; lean_object* v_blankLineFloor_x3f_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1081_; 
v_document_1063_ = lean_ctor_get(v_z_1060_, 0);
v_spine_1064_ = lean_ctor_get(v_z_1060_, 1);
v_blankLineFloor_x3f_1065_ = lean_ctor_get(v_z_1060_, 3);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_z_1060_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; 
v_unused_1082_ = lean_ctor_get(v_z_1060_, 2);
lean_dec(v_unused_1082_);
v___x_1067_ = v_z_1060_;
v_isShared_1068_ = v_isSharedCheck_1081_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_blankLineFloor_x3f_1065_);
lean_inc(v_spine_1064_);
lean_inc(v_document_1063_);
lean_dec(v_z_1060_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1081_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v_val_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1080_; 
v_val_1069_ = lean_ctor_get(v_openLeaf_x3f_1062_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_openLeaf_x3f_1062_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1071_ = v_openLeaf_x3f_1062_;
v_isShared_1072_ = v_isSharedCheck_1080_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_val_1069_);
lean_dec(v_openLeaf_x3f_1062_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1080_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v___x_1075_; 
v___x_1073_ = lean_apply_1(v_f_1061_, v_val_1069_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 0, v___x_1073_);
v___x_1075_ = v___x_1071_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1073_);
v___x_1075_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 2, v___x_1075_);
v___x_1077_ = v___x_1067_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_document_1063_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_spine_1064_);
lean_ctor_set(v_reuseFailAlloc_1078_, 2, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1078_, 3, v_blankLineFloor_x3f_1065_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf___boxed(lean_object* v_s_1083_, lean_object* v_z_1084_, lean_object* v_f_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_modifyLeaf(v_s_1083_, v_z_1084_, v_f_1085_);
lean_dec_ref(v_s_1083_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph___redArg(lean_object* v_z_1087_, lean_object* v_line_1088_){
_start:
{
lean_object* v_document_1089_; lean_object* v_spine_1090_; lean_object* v_openLeaf_x3f_1091_; lean_object* v_blankLineFloor_x3f_1092_; lean_object* v___y_1094_; 
v_document_1089_ = lean_ctor_get(v_z_1087_, 0);
v_spine_1090_ = lean_ctor_get(v_z_1087_, 1);
v_openLeaf_x3f_1091_ = lean_ctor_get(v_z_1087_, 2);
v_blankLineFloor_x3f_1092_ = lean_ctor_get(v_z_1087_, 3);
if (lean_obj_tag(v_openLeaf_x3f_1091_) == 0)
{
lean_dec_ref(v_line_1088_);
return v_z_1087_;
}
else
{
lean_object* v_val_1097_; 
lean_inc_ref(v_openLeaf_x3f_1091_);
lean_inc(v_blankLineFloor_x3f_1092_);
lean_inc_ref(v_spine_1090_);
lean_inc_ref(v_document_1089_);
lean_dec_ref(v_z_1087_);
v_val_1097_ = lean_ctor_get(v_openLeaf_x3f_1091_, 0);
lean_inc(v_val_1097_);
lean_dec_ref_known(v_openLeaf_x3f_1091_, 1);
switch(lean_obj_tag(v_val_1097_))
{
case 0:
{
lean_object* v_lines_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1106_; 
v_lines_1098_ = lean_ctor_get(v_val_1097_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v_val_1097_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1100_ = v_val_1097_;
v_isShared_1101_ = v_isSharedCheck_1106_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_lines_1098_);
lean_dec(v_val_1097_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1106_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; lean_object* v___x_1104_; 
v___x_1102_ = lean_array_push(v_lines_1098_, v_line_1088_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 0, v___x_1102_);
v___x_1104_ = v___x_1100_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v___x_1102_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
v___y_1094_ = v___x_1104_;
goto v___jp_1093_;
}
}
}
case 1:
{
lean_object* v_info_1107_; lean_object* v_openFence_1108_; lean_object* v_lines_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1116_; 
lean_dec_ref(v_line_1088_);
v_info_1107_ = lean_ctor_get(v_val_1097_, 0);
v_openFence_1108_ = lean_ctor_get(v_val_1097_, 1);
v_lines_1109_ = lean_ctor_get(v_val_1097_, 2);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_val_1097_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1111_ = v_val_1097_;
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_lines_1109_);
lean_inc(v_openFence_1108_);
lean_inc(v_info_1107_);
lean_dec(v_val_1097_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1116_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1114_; 
if (v_isShared_1112_ == 0)
{
v___x_1114_ = v___x_1111_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_info_1107_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_openFence_1108_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v_lines_1109_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
v___y_1094_ = v___x_1114_;
goto v___jp_1093_;
}
}
}
case 2:
{
lean_object* v_lines_1117_; lean_object* v_pendingBlanks_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1125_; 
lean_dec_ref(v_line_1088_);
v_lines_1117_ = lean_ctor_get(v_val_1097_, 0);
v_pendingBlanks_1118_ = lean_ctor_get(v_val_1097_, 1);
v_isSharedCheck_1125_ = !lean_is_exclusive(v_val_1097_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1120_ = v_val_1097_;
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_pendingBlanks_1118_);
lean_inc(v_lines_1117_);
lean_dec(v_val_1097_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1125_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1121_ == 0)
{
v___x_1123_ = v___x_1120_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v_lines_1117_);
lean_ctor_set(v_reuseFailAlloc_1124_, 1, v_pendingBlanks_1118_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
v___y_1094_ = v___x_1123_;
goto v___jp_1093_;
}
}
}
default: 
{
uint8_t v_kind_1126_; lean_object* v_lines_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1134_; 
lean_dec_ref(v_line_1088_);
v_kind_1126_ = lean_ctor_get_uint8(v_val_1097_, sizeof(void*)*1);
v_lines_1127_ = lean_ctor_get(v_val_1097_, 0);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_val_1097_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1129_ = v_val_1097_;
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_lines_1127_);
lean_dec(v_val_1097_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1132_; 
if (v_isShared_1130_ == 0)
{
v___x_1132_ = v___x_1129_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_lines_1127_);
lean_ctor_set_uint8(v_reuseFailAlloc_1133_, sizeof(void*)*1, v_kind_1126_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
v___y_1094_ = v___x_1132_;
goto v___jp_1093_;
}
}
}
}
}
v___jp_1093_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___y_1094_);
v___x_1096_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1096_, 0, v_document_1089_);
lean_ctor_set(v___x_1096_, 1, v_spine_1090_);
lean_ctor_set(v___x_1096_, 2, v___x_1095_);
lean_ctor_set(v___x_1096_, 3, v_blankLineFloor_x3f_1092_);
return v___x_1096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph(lean_object* v_s_1135_, lean_object* v_z_1136_, lean_object* v_line_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l_Lean_Markdown_BlockZipper_extendParagraph___redArg(v_z_1136_, v_line_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendParagraph___boxed(lean_object* v_s_1139_, lean_object* v_z_1140_, lean_object* v_line_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Lean_Markdown_BlockZipper_extendParagraph(v_s_1139_, v_z_1140_, v_line_1141_);
lean_dec_ref(v_s_1139_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(lean_object* v_z_1143_, lean_object* v_line_1144_){
_start:
{
lean_object* v_document_1145_; lean_object* v_spine_1146_; lean_object* v_openLeaf_x3f_1147_; lean_object* v_blankLineFloor_x3f_1148_; lean_object* v___y_1150_; 
v_document_1145_ = lean_ctor_get(v_z_1143_, 0);
v_spine_1146_ = lean_ctor_get(v_z_1143_, 1);
v_openLeaf_x3f_1147_ = lean_ctor_get(v_z_1143_, 2);
v_blankLineFloor_x3f_1148_ = lean_ctor_get(v_z_1143_, 3);
if (lean_obj_tag(v_openLeaf_x3f_1147_) == 0)
{
lean_dec_ref(v_line_1144_);
return v_z_1143_;
}
else
{
lean_object* v_val_1153_; 
lean_inc_ref(v_openLeaf_x3f_1147_);
lean_inc(v_blankLineFloor_x3f_1148_);
lean_inc_ref(v_spine_1146_);
lean_inc_ref(v_document_1145_);
lean_dec_ref(v_z_1143_);
v_val_1153_ = lean_ctor_get(v_openLeaf_x3f_1147_, 0);
lean_inc(v_val_1153_);
lean_dec_ref_known(v_openLeaf_x3f_1147_, 1);
switch(lean_obj_tag(v_val_1153_))
{
case 0:
{
lean_object* v_lines_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
lean_dec_ref(v_line_1144_);
v_lines_1154_ = lean_ctor_get(v_val_1153_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_val_1153_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v_val_1153_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_lines_1154_);
lean_dec(v_val_1153_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_lines_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
v___y_1150_ = v___x_1159_;
goto v___jp_1149_;
}
}
}
case 1:
{
lean_object* v_info_1162_; lean_object* v_openFence_1163_; lean_object* v_lines_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1172_; 
v_info_1162_ = lean_ctor_get(v_val_1153_, 0);
v_openFence_1163_ = lean_ctor_get(v_val_1153_, 1);
v_lines_1164_ = lean_ctor_get(v_val_1153_, 2);
v_isSharedCheck_1172_ = !lean_is_exclusive(v_val_1153_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1166_ = v_val_1153_;
v_isShared_1167_ = v_isSharedCheck_1172_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_lines_1164_);
lean_inc(v_openFence_1163_);
lean_inc(v_info_1162_);
lean_dec(v_val_1153_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1172_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1170_; 
v___x_1168_ = lean_array_push(v_lines_1164_, v_line_1144_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 2, v___x_1168_);
v___x_1170_ = v___x_1166_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v_info_1162_);
lean_ctor_set(v_reuseFailAlloc_1171_, 1, v_openFence_1163_);
lean_ctor_set(v_reuseFailAlloc_1171_, 2, v___x_1168_);
v___x_1170_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
v___y_1150_ = v___x_1170_;
goto v___jp_1149_;
}
}
}
case 2:
{
lean_object* v_lines_1173_; lean_object* v_pendingBlanks_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1181_; 
lean_dec_ref(v_line_1144_);
v_lines_1173_ = lean_ctor_get(v_val_1153_, 0);
v_pendingBlanks_1174_ = lean_ctor_get(v_val_1153_, 1);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_val_1153_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1176_ = v_val_1153_;
v_isShared_1177_ = v_isSharedCheck_1181_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_pendingBlanks_1174_);
lean_inc(v_lines_1173_);
lean_dec(v_val_1153_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1181_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1179_; 
if (v_isShared_1177_ == 0)
{
v___x_1179_ = v___x_1176_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_lines_1173_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_pendingBlanks_1174_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
v___y_1150_ = v___x_1179_;
goto v___jp_1149_;
}
}
}
default: 
{
uint8_t v_kind_1182_; lean_object* v_lines_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1190_; 
lean_dec_ref(v_line_1144_);
v_kind_1182_ = lean_ctor_get_uint8(v_val_1153_, sizeof(void*)*1);
v_lines_1183_ = lean_ctor_get(v_val_1153_, 0);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_val_1153_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1185_ = v_val_1153_;
v_isShared_1186_ = v_isSharedCheck_1190_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_lines_1183_);
lean_dec(v_val_1153_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1190_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v___x_1188_; 
if (v_isShared_1186_ == 0)
{
v___x_1188_ = v___x_1185_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_lines_1183_);
lean_ctor_set_uint8(v_reuseFailAlloc_1189_, sizeof(void*)*1, v_kind_1182_);
v___x_1188_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
v___y_1150_ = v___x_1188_;
goto v___jp_1149_;
}
}
}
}
}
v___jp_1149_:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___y_1150_);
v___x_1152_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1152_, 0, v_document_1145_);
lean_ctor_set(v___x_1152_, 1, v_spine_1146_);
lean_ctor_set(v___x_1152_, 2, v___x_1151_);
lean_ctor_set(v___x_1152_, 3, v_blankLineFloor_x3f_1148_);
return v___x_1152_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode(lean_object* v_s_1191_, lean_object* v_z_1192_, lean_object* v_line_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Lean_Markdown_BlockZipper_extendFencedCode___redArg(v_z_1192_, v_line_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendFencedCode___boxed(lean_object* v_s_1195_, lean_object* v_z_1196_, lean_object* v_line_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l_Lean_Markdown_BlockZipper_extendFencedCode(v_s_1195_, v_z_1196_, v_line_1197_);
lean_dec_ref(v_s_1195_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml___redArg(lean_object* v_z_1199_, lean_object* v_line_1200_){
_start:
{
lean_object* v_document_1201_; lean_object* v_spine_1202_; lean_object* v_openLeaf_x3f_1203_; lean_object* v_blankLineFloor_x3f_1204_; lean_object* v___y_1206_; 
v_document_1201_ = lean_ctor_get(v_z_1199_, 0);
v_spine_1202_ = lean_ctor_get(v_z_1199_, 1);
v_openLeaf_x3f_1203_ = lean_ctor_get(v_z_1199_, 2);
v_blankLineFloor_x3f_1204_ = lean_ctor_get(v_z_1199_, 3);
if (lean_obj_tag(v_openLeaf_x3f_1203_) == 0)
{
lean_dec_ref(v_line_1200_);
return v_z_1199_;
}
else
{
lean_object* v_val_1209_; 
lean_inc_ref(v_openLeaf_x3f_1203_);
lean_inc(v_blankLineFloor_x3f_1204_);
lean_inc_ref(v_spine_1202_);
lean_inc_ref(v_document_1201_);
lean_dec_ref(v_z_1199_);
v_val_1209_ = lean_ctor_get(v_openLeaf_x3f_1203_, 0);
lean_inc(v_val_1209_);
lean_dec_ref_known(v_openLeaf_x3f_1203_, 1);
switch(lean_obj_tag(v_val_1209_))
{
case 0:
{
lean_object* v_lines_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1217_; 
lean_dec_ref(v_line_1200_);
v_lines_1210_ = lean_ctor_get(v_val_1209_, 0);
v_isSharedCheck_1217_ = !lean_is_exclusive(v_val_1209_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1212_ = v_val_1209_;
v_isShared_1213_ = v_isSharedCheck_1217_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_lines_1210_);
lean_dec(v_val_1209_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1217_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1215_; 
if (v_isShared_1213_ == 0)
{
v___x_1215_ = v___x_1212_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v_lines_1210_);
v___x_1215_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
v___y_1206_ = v___x_1215_;
goto v___jp_1205_;
}
}
}
case 1:
{
lean_object* v_info_1218_; lean_object* v_openFence_1219_; lean_object* v_lines_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1227_; 
lean_dec_ref(v_line_1200_);
v_info_1218_ = lean_ctor_get(v_val_1209_, 0);
v_openFence_1219_ = lean_ctor_get(v_val_1209_, 1);
v_lines_1220_ = lean_ctor_get(v_val_1209_, 2);
v_isSharedCheck_1227_ = !lean_is_exclusive(v_val_1209_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1222_ = v_val_1209_;
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_lines_1220_);
lean_inc(v_openFence_1219_);
lean_inc(v_info_1218_);
lean_dec(v_val_1209_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1225_; 
if (v_isShared_1223_ == 0)
{
v___x_1225_ = v___x_1222_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_info_1218_);
lean_ctor_set(v_reuseFailAlloc_1226_, 1, v_openFence_1219_);
lean_ctor_set(v_reuseFailAlloc_1226_, 2, v_lines_1220_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
v___y_1206_ = v___x_1225_;
goto v___jp_1205_;
}
}
}
case 2:
{
lean_object* v_lines_1228_; lean_object* v_pendingBlanks_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1236_; 
lean_dec_ref(v_line_1200_);
v_lines_1228_ = lean_ctor_get(v_val_1209_, 0);
v_pendingBlanks_1229_ = lean_ctor_get(v_val_1209_, 1);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_val_1209_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1231_ = v_val_1209_;
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_pendingBlanks_1229_);
lean_inc(v_lines_1228_);
lean_dec(v_val_1209_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_lines_1228_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_pendingBlanks_1229_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
v___y_1206_ = v___x_1234_;
goto v___jp_1205_;
}
}
}
default: 
{
uint8_t v_kind_1237_; lean_object* v_lines_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1246_; 
v_kind_1237_ = lean_ctor_get_uint8(v_val_1209_, sizeof(void*)*1);
v_lines_1238_ = lean_ctor_get(v_val_1209_, 0);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_val_1209_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1240_ = v_val_1209_;
v_isShared_1241_ = v_isSharedCheck_1246_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_lines_1238_);
lean_dec(v_val_1209_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1246_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v___x_1242_; lean_object* v___x_1244_; 
v___x_1242_ = lean_array_push(v_lines_1238_, v_line_1200_);
if (v_isShared_1241_ == 0)
{
lean_ctor_set(v___x_1240_, 0, v___x_1242_);
v___x_1244_ = v___x_1240_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1242_);
lean_ctor_set_uint8(v_reuseFailAlloc_1245_, sizeof(void*)*1, v_kind_1237_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
v___y_1206_ = v___x_1244_;
goto v___jp_1205_;
}
}
}
}
}
v___jp_1205_:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___y_1206_);
v___x_1208_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1208_, 0, v_document_1201_);
lean_ctor_set(v___x_1208_, 1, v_spine_1202_);
lean_ctor_set(v___x_1208_, 2, v___x_1207_);
lean_ctor_set(v___x_1208_, 3, v_blankLineFloor_x3f_1204_);
return v___x_1208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml(lean_object* v_s_1247_, lean_object* v_z_1248_, lean_object* v_line_1249_){
_start:
{
lean_object* v___x_1250_; 
v___x_1250_ = l_Lean_Markdown_BlockZipper_extendHtml___redArg(v_z_1248_, v_line_1249_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_extendHtml___boxed(lean_object* v_s_1251_, lean_object* v_z_1252_, lean_object* v_line_1253_){
_start:
{
lean_object* v_res_1254_; 
v_res_1254_ = l_Lean_Markdown_BlockZipper_extendHtml(v_s_1251_, v_z_1252_, v_line_1253_);
lean_dec_ref(v_s_1251_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeFencedCode(lean_object* v_s_1255_, lean_object* v_z_1256_, lean_object* v_closeFence_1257_){
_start:
{
lean_object* v_openLeaf_x3f_1258_; 
v_openLeaf_x3f_1258_ = lean_ctor_get(v_z_1256_, 2);
lean_inc(v_openLeaf_x3f_1258_);
if (lean_obj_tag(v_openLeaf_x3f_1258_) == 0)
{
lean_dec_ref(v_closeFence_1257_);
return v_z_1256_;
}
else
{
lean_object* v_val_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1283_; 
v_val_1259_ = lean_ctor_get(v_openLeaf_x3f_1258_, 0);
v_isSharedCheck_1283_ = !lean_is_exclusive(v_openLeaf_x3f_1258_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1261_ = v_openLeaf_x3f_1258_;
v_isShared_1262_ = v_isSharedCheck_1283_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_val_1259_);
lean_dec(v_openLeaf_x3f_1258_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1283_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
if (lean_obj_tag(v_val_1259_) == 1)
{
lean_object* v_info_1263_; lean_object* v_openFence_1264_; lean_object* v_lines_1265_; lean_object* v___x_1267_; 
v_info_1263_ = lean_ctor_get(v_val_1259_, 0);
lean_inc_ref(v_info_1263_);
v_openFence_1264_ = lean_ctor_get(v_val_1259_, 1);
lean_inc_ref(v_openFence_1264_);
v_lines_1265_ = lean_ctor_get(v_val_1259_, 2);
lean_inc_ref(v_lines_1265_);
lean_dec_ref_known(v_val_1259_, 3);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v_closeFence_1257_);
v___x_1267_ = v___x_1261_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_closeFence_1257_);
v___x_1267_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1268_; lean_object* v_z_1269_; lean_object* v_document_1270_; lean_object* v_spine_1271_; lean_object* v_blankLineFloor_x3f_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1280_; 
v___x_1268_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1268_, 0, v_info_1263_);
lean_ctor_set(v___x_1268_, 1, v_openFence_1264_);
lean_ctor_set(v___x_1268_, 2, v___x_1267_);
lean_ctor_set(v___x_1268_, 3, v_lines_1265_);
v_z_1269_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushChild(v_s_1255_, v_z_1256_, v___x_1268_);
v_document_1270_ = lean_ctor_get(v_z_1269_, 0);
v_spine_1271_ = lean_ctor_get(v_z_1269_, 1);
v_blankLineFloor_x3f_1272_ = lean_ctor_get(v_z_1269_, 3);
v_isSharedCheck_1280_ = !lean_is_exclusive(v_z_1269_);
if (v_isSharedCheck_1280_ == 0)
{
lean_object* v_unused_1281_; 
v_unused_1281_ = lean_ctor_get(v_z_1269_, 2);
lean_dec(v_unused_1281_);
v___x_1274_ = v_z_1269_;
v_isShared_1275_ = v_isSharedCheck_1280_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_blankLineFloor_x3f_1272_);
lean_inc(v_spine_1271_);
lean_inc(v_document_1270_);
lean_dec(v_z_1269_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1280_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1276_; lean_object* v___x_1278_; 
v___x_1276_ = lean_box(0);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 2, v___x_1276_);
v___x_1278_ = v___x_1274_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_document_1270_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v_spine_1271_);
lean_ctor_set(v_reuseFailAlloc_1279_, 2, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1279_, 3, v_blankLineFloor_x3f_1272_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
}
else
{
lean_del_object(v___x_1261_);
lean_dec(v_val_1259_);
lean_dec_ref(v_closeFence_1257_);
return v_z_1256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_closeFencedCode___boxed(lean_object* v_s_1284_, lean_object* v_z_1285_, lean_object* v_closeFence_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l_Lean_Markdown_BlockZipper_closeFencedCode(v_s_1284_, v_z_1285_, v_closeFence_1286_);
lean_dec_ref(v_s_1284_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(lean_object* v_z_1290_, lean_object* v_line_1291_){
_start:
{
lean_object* v_document_1292_; lean_object* v_spine_1293_; lean_object* v_openLeaf_x3f_1294_; lean_object* v_blankLineFloor_x3f_1295_; lean_object* v___y_1297_; 
v_document_1292_ = lean_ctor_get(v_z_1290_, 0);
v_spine_1293_ = lean_ctor_get(v_z_1290_, 1);
v_openLeaf_x3f_1294_ = lean_ctor_get(v_z_1290_, 2);
v_blankLineFloor_x3f_1295_ = lean_ctor_get(v_z_1290_, 3);
if (lean_obj_tag(v_openLeaf_x3f_1294_) == 0)
{
lean_dec_ref(v_line_1291_);
return v_z_1290_;
}
else
{
lean_object* v_val_1300_; 
lean_inc_ref(v_openLeaf_x3f_1294_);
lean_inc(v_blankLineFloor_x3f_1295_);
lean_inc_ref(v_spine_1293_);
lean_inc_ref(v_document_1292_);
lean_dec_ref(v_z_1290_);
v_val_1300_ = lean_ctor_get(v_openLeaf_x3f_1294_, 0);
lean_inc(v_val_1300_);
lean_dec_ref_known(v_openLeaf_x3f_1294_, 1);
switch(lean_obj_tag(v_val_1300_))
{
case 0:
{
lean_object* v_lines_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
lean_dec_ref(v_line_1291_);
v_lines_1301_ = lean_ctor_get(v_val_1300_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_val_1300_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1303_ = v_val_1300_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_lines_1301_);
lean_dec(v_val_1300_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_lines_1301_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
v___y_1297_ = v___x_1306_;
goto v___jp_1296_;
}
}
}
case 1:
{
lean_object* v_info_1309_; lean_object* v_openFence_1310_; lean_object* v_lines_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1318_; 
lean_dec_ref(v_line_1291_);
v_info_1309_ = lean_ctor_get(v_val_1300_, 0);
v_openFence_1310_ = lean_ctor_get(v_val_1300_, 1);
v_lines_1311_ = lean_ctor_get(v_val_1300_, 2);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_val_1300_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1313_ = v_val_1300_;
v_isShared_1314_ = v_isSharedCheck_1318_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_lines_1311_);
lean_inc(v_openFence_1310_);
lean_inc(v_info_1309_);
lean_dec(v_val_1300_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1318_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1316_; 
if (v_isShared_1314_ == 0)
{
v___x_1316_ = v___x_1313_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_info_1309_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_openFence_1310_);
lean_ctor_set(v_reuseFailAlloc_1317_, 2, v_lines_1311_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
v___y_1297_ = v___x_1316_;
goto v___jp_1296_;
}
}
}
case 2:
{
lean_object* v_lines_1319_; lean_object* v_pendingBlanks_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1330_; 
v_lines_1319_ = lean_ctor_get(v_val_1300_, 0);
v_pendingBlanks_1320_ = lean_ctor_get(v_val_1300_, 1);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_val_1300_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1322_ = v_val_1300_;
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_pendingBlanks_1320_);
lean_inc(v_lines_1319_);
lean_dec(v_val_1300_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1330_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1328_; 
v___x_1324_ = l_Array_append___redArg(v_lines_1319_, v_pendingBlanks_1320_);
lean_dec_ref(v_pendingBlanks_1320_);
v___x_1325_ = lean_array_push(v___x_1324_, v_line_1291_);
v___x_1326_ = ((lean_object*)(l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg___closed__0));
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 1, v___x_1326_);
lean_ctor_set(v___x_1322_, 0, v___x_1325_);
v___x_1328_ = v___x_1322_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v___x_1326_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
v___y_1297_ = v___x_1328_;
goto v___jp_1296_;
}
}
}
default: 
{
uint8_t v_kind_1331_; lean_object* v_lines_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1339_; 
lean_dec_ref(v_line_1291_);
v_kind_1331_ = lean_ctor_get_uint8(v_val_1300_, sizeof(void*)*1);
v_lines_1332_ = lean_ctor_get(v_val_1300_, 0);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_val_1300_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1334_ = v_val_1300_;
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_lines_1332_);
lean_dec(v_val_1300_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1337_; 
if (v_isShared_1335_ == 0)
{
v___x_1337_ = v___x_1334_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v_lines_1332_);
lean_ctor_set_uint8(v_reuseFailAlloc_1338_, sizeof(void*)*1, v_kind_1331_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
v___y_1297_ = v___x_1337_;
goto v___jp_1296_;
}
}
}
}
}
v___jp_1296_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1298_, 0, v___y_1297_);
v___x_1299_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1299_, 0, v_document_1292_);
lean_ctor_set(v___x_1299_, 1, v_spine_1293_);
lean_ctor_set(v___x_1299_, 2, v___x_1298_);
lean_ctor_set(v___x_1299_, 3, v_blankLineFloor_x3f_1295_);
return v___x_1299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine(lean_object* v_s_1340_, lean_object* v_z_1341_, lean_object* v_line_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine___redArg(v_z_1341_, v_line_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddLine___boxed(lean_object* v_s_1344_, lean_object* v_z_1345_, lean_object* v_line_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Lean_Markdown_BlockZipper_indentedCodeAddLine(v_s_1344_, v_z_1345_, v_line_1346_);
lean_dec_ref(v_s_1344_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(lean_object* v_z_1348_, lean_object* v_line_1349_){
_start:
{
lean_object* v_document_1350_; lean_object* v_spine_1351_; lean_object* v_openLeaf_x3f_1352_; lean_object* v_blankLineFloor_x3f_1353_; lean_object* v___y_1355_; 
v_document_1350_ = lean_ctor_get(v_z_1348_, 0);
v_spine_1351_ = lean_ctor_get(v_z_1348_, 1);
v_openLeaf_x3f_1352_ = lean_ctor_get(v_z_1348_, 2);
v_blankLineFloor_x3f_1353_ = lean_ctor_get(v_z_1348_, 3);
if (lean_obj_tag(v_openLeaf_x3f_1352_) == 0)
{
lean_dec_ref(v_line_1349_);
return v_z_1348_;
}
else
{
lean_object* v_val_1358_; 
lean_inc_ref(v_openLeaf_x3f_1352_);
lean_inc(v_blankLineFloor_x3f_1353_);
lean_inc_ref(v_spine_1351_);
lean_inc_ref(v_document_1350_);
lean_dec_ref(v_z_1348_);
v_val_1358_ = lean_ctor_get(v_openLeaf_x3f_1352_, 0);
lean_inc(v_val_1358_);
lean_dec_ref_known(v_openLeaf_x3f_1352_, 1);
switch(lean_obj_tag(v_val_1358_))
{
case 0:
{
lean_object* v_lines_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1366_; 
lean_dec_ref(v_line_1349_);
v_lines_1359_ = lean_ctor_get(v_val_1358_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v_val_1358_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1361_ = v_val_1358_;
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_lines_1359_);
lean_dec(v_val_1358_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1364_; 
if (v_isShared_1362_ == 0)
{
v___x_1364_ = v___x_1361_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_lines_1359_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
v___y_1355_ = v___x_1364_;
goto v___jp_1354_;
}
}
}
case 1:
{
lean_object* v_info_1367_; lean_object* v_openFence_1368_; lean_object* v_lines_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1376_; 
lean_dec_ref(v_line_1349_);
v_info_1367_ = lean_ctor_get(v_val_1358_, 0);
v_openFence_1368_ = lean_ctor_get(v_val_1358_, 1);
v_lines_1369_ = lean_ctor_get(v_val_1358_, 2);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_val_1358_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1371_ = v_val_1358_;
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_lines_1369_);
lean_inc(v_openFence_1368_);
lean_inc(v_info_1367_);
lean_dec(v_val_1358_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1374_; 
if (v_isShared_1372_ == 0)
{
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_info_1367_);
lean_ctor_set(v_reuseFailAlloc_1375_, 1, v_openFence_1368_);
lean_ctor_set(v_reuseFailAlloc_1375_, 2, v_lines_1369_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
v___y_1355_ = v___x_1374_;
goto v___jp_1354_;
}
}
}
case 2:
{
lean_object* v_lines_1377_; lean_object* v_pendingBlanks_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1386_; 
v_lines_1377_ = lean_ctor_get(v_val_1358_, 0);
v_pendingBlanks_1378_ = lean_ctor_get(v_val_1358_, 1);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_val_1358_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1380_ = v_val_1358_;
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_pendingBlanks_1378_);
lean_inc(v_lines_1377_);
lean_dec(v_val_1358_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1386_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; lean_object* v___x_1384_; 
v___x_1382_ = lean_array_push(v_pendingBlanks_1378_, v_line_1349_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1382_);
v___x_1384_ = v___x_1380_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_lines_1377_);
lean_ctor_set(v_reuseFailAlloc_1385_, 1, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
v___y_1355_ = v___x_1384_;
goto v___jp_1354_;
}
}
}
default: 
{
uint8_t v_kind_1387_; lean_object* v_lines_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1395_; 
lean_dec_ref(v_line_1349_);
v_kind_1387_ = lean_ctor_get_uint8(v_val_1358_, sizeof(void*)*1);
v_lines_1388_ = lean_ctor_get(v_val_1358_, 0);
v_isSharedCheck_1395_ = !lean_is_exclusive(v_val_1358_);
if (v_isSharedCheck_1395_ == 0)
{
v___x_1390_ = v_val_1358_;
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_lines_1388_);
lean_dec(v_val_1358_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v_lines_1388_);
lean_ctor_set_uint8(v_reuseFailAlloc_1394_, sizeof(void*)*1, v_kind_1387_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
v___y_1355_ = v___x_1393_;
goto v___jp_1354_;
}
}
}
}
}
v___jp_1354_:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1356_, 0, v___y_1355_);
v___x_1357_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1357_, 0, v_document_1350_);
lean_ctor_set(v___x_1357_, 1, v_spine_1351_);
lean_ctor_set(v___x_1357_, 2, v___x_1356_);
lean_ctor_set(v___x_1357_, 3, v_blankLineFloor_x3f_1353_);
return v___x_1357_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank(lean_object* v_s_1396_, lean_object* v_z_1397_, lean_object* v_line_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___redArg(v_z_1397_, v_line_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_indentedCodeAddBlank___boxed(lean_object* v_s_1400_, lean_object* v_z_1401_, lean_object* v_line_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_Lean_Markdown_BlockZipper_indentedCodeAddBlank(v_s_1400_, v_z_1401_, v_line_1402_);
lean_dec_ref(v_s_1400_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(lean_object* v_z_1404_, lean_object* v_i_1405_, lean_object* v_m_1406_){
_start:
{
lean_object* v_document_1407_; lean_object* v_spine_1408_; lean_object* v_openLeaf_x3f_1409_; lean_object* v_blankLineFloor_x3f_1410_; lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1459_; 
v_document_1407_ = lean_ctor_get(v_z_1404_, 0);
v_spine_1408_ = lean_ctor_get(v_z_1404_, 1);
v_openLeaf_x3f_1409_ = lean_ctor_get(v_z_1404_, 2);
v_blankLineFloor_x3f_1410_ = lean_ctor_get(v_z_1404_, 3);
v_isSharedCheck_1459_ = !lean_is_exclusive(v_z_1404_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1412_ = v_z_1404_;
v_isShared_1413_ = v_isSharedCheck_1459_;
goto v_resetjp_1411_;
}
else
{
lean_inc(v_blankLineFloor_x3f_1410_);
lean_inc(v_openLeaf_x3f_1409_);
lean_inc(v_spine_1408_);
lean_inc(v_document_1407_);
lean_dec(v_z_1404_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1459_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v___x_1414_; uint8_t v___x_1415_; 
v___x_1414_ = lean_array_get_size(v_spine_1408_);
v___x_1415_ = lean_nat_dec_lt(v_i_1405_, v___x_1414_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1417_; 
lean_dec_ref(v_m_1406_);
if (v_isShared_1413_ == 0)
{
v___x_1417_ = v___x_1412_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_document_1407_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_spine_1408_);
lean_ctor_set(v_reuseFailAlloc_1418_, 2, v_openLeaf_x3f_1409_);
lean_ctor_set(v_reuseFailAlloc_1418_, 3, v_blankLineFloor_x3f_1410_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
else
{
lean_object* v_v_1419_; lean_object* v_container_1420_; lean_object* v_children_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1458_; 
v_v_1419_ = lean_array_fget(v_spine_1408_, v_i_1405_);
v_container_1420_ = lean_ctor_get(v_v_1419_, 0);
v_children_1421_ = lean_ctor_get(v_v_1419_, 1);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_v_1419_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1423_ = v_v_1419_;
v_isShared_1424_ = v_isSharedCheck_1458_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_children_1421_);
lean_inc(v_container_1420_);
lean_dec(v_v_1419_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1458_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; lean_object* v_xs_x27_1426_; lean_object* v___y_1428_; 
v___x_1425_ = lean_box(0);
v_xs_x27_1426_ = lean_array_fset(v_spine_1408_, v_i_1405_, v___x_1425_);
if (lean_obj_tag(v_container_1420_) == 0)
{
lean_object* v_markers_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1444_; 
v_markers_1433_ = lean_ctor_get(v_container_1420_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_container_1420_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1435_ = v_container_1420_;
v_isShared_1436_ = v_isSharedCheck_1444_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_markers_1433_);
lean_dec(v_container_1420_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1444_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1437_ = lean_array_push(v_markers_1433_, v_m_1406_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 0, v___x_1437_);
v___x_1439_ = v___x_1435_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1437_);
v___x_1439_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1441_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1439_);
v___x_1441_ = v___x_1423_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_children_1421_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
v___y_1428_ = v___x_1441_;
goto v___jp_1427_;
}
}
}
}
else
{
lean_object* v_list_1445_; lean_object* v_marker_1446_; lean_object* v_contentColumn_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1457_; 
lean_dec_ref(v_m_1406_);
v_list_1445_ = lean_ctor_get(v_container_1420_, 0);
v_marker_1446_ = lean_ctor_get(v_container_1420_, 1);
v_contentColumn_1447_ = lean_ctor_get(v_container_1420_, 2);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_container_1420_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1449_ = v_container_1420_;
v_isShared_1450_ = v_isSharedCheck_1457_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_contentColumn_1447_);
lean_inc(v_marker_1446_);
lean_inc(v_list_1445_);
lean_dec(v_container_1420_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1457_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_list_1445_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_marker_1446_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v_contentColumn_1447_);
v___x_1452_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1452_);
v___x_1454_ = v___x_1423_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_children_1421_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
v___y_1428_ = v___x_1454_;
goto v___jp_1427_;
}
}
}
}
v___jp_1427_:
{
lean_object* v___x_1429_; lean_object* v___x_1431_; 
v___x_1429_ = lean_array_fset(v_xs_x27_1426_, v_i_1405_, v___y_1428_);
if (v_isShared_1413_ == 0)
{
lean_ctor_set(v___x_1412_, 1, v___x_1429_);
v___x_1431_ = v___x_1412_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_document_1407_);
lean_ctor_set(v_reuseFailAlloc_1432_, 1, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1432_, 2, v_openLeaf_x3f_1409_);
lean_ctor_set(v_reuseFailAlloc_1432_, 3, v_blankLineFloor_x3f_1410_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg___boxed(lean_object* v_z_1460_, lean_object* v_i_1461_, lean_object* v_m_1462_){
_start:
{
lean_object* v_res_1463_; 
v_res_1463_ = l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(v_z_1460_, v_i_1461_, v_m_1462_);
lean_dec(v_i_1461_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker(lean_object* v_s_1464_, lean_object* v_z_1465_, lean_object* v_i_1466_, lean_object* v_m_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___redArg(v_z_1465_, v_i_1466_, v_m_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_pushBlockquoteMarker___boxed(lean_object* v_s_1469_, lean_object* v_z_1470_, lean_object* v_i_1471_, lean_object* v_m_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Lean_Markdown_BlockZipper_pushBlockquoteMarker(v_s_1469_, v_z_1470_, v_i_1471_, v_m_1472_);
lean_dec(v_i_1471_);
lean_dec_ref(v_s_1469_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter___redArg(lean_object* v_x_1474_, lean_object* v_h__1_1475_, lean_object* v_h__2_1476_){
_start:
{
lean_object* v_container_1477_; 
v_container_1477_ = lean_ctor_get(v_x_1474_, 0);
lean_inc_ref(v_container_1477_);
if (lean_obj_tag(v_container_1477_) == 0)
{
lean_object* v_children_1478_; lean_object* v_markers_1479_; lean_object* v___x_1480_; 
lean_dec(v_h__2_1476_);
v_children_1478_ = lean_ctor_get(v_x_1474_, 1);
lean_inc_ref(v_children_1478_);
lean_dec_ref(v_x_1474_);
v_markers_1479_ = lean_ctor_get(v_container_1477_, 0);
lean_inc_ref(v_markers_1479_);
lean_dec_ref_known(v_container_1477_, 1);
v___x_1480_ = lean_apply_2(v_h__1_1475_, v_markers_1479_, v_children_1478_);
return v___x_1480_;
}
else
{
lean_object* v_children_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1499_; 
lean_dec(v_h__1_1475_);
v_children_1481_ = lean_ctor_get(v_x_1474_, 1);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_x_1474_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; 
v_unused_1500_ = lean_ctor_get(v_x_1474_, 0);
lean_dec(v_unused_1500_);
v___x_1483_ = v_x_1474_;
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_children_1481_);
lean_dec(v_x_1474_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v_list_1485_; lean_object* v_marker_1486_; lean_object* v_contentColumn_1487_; lean_object* v___x_1489_; uint8_t v_isShared_1490_; uint8_t v_isSharedCheck_1498_; 
v_list_1485_ = lean_ctor_get(v_container_1477_, 0);
v_marker_1486_ = lean_ctor_get(v_container_1477_, 1);
v_contentColumn_1487_ = lean_ctor_get(v_container_1477_, 2);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_container_1477_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1489_ = v_container_1477_;
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
else
{
lean_inc(v_contentColumn_1487_);
lean_inc(v_marker_1486_);
lean_inc(v_list_1485_);
lean_dec(v_container_1477_);
v___x_1489_ = lean_box(0);
v_isShared_1490_ = v_isSharedCheck_1498_;
goto v_resetjp_1488_;
}
v_resetjp_1488_:
{
lean_object* v___x_1492_; 
if (v_isShared_1490_ == 0)
{
v___x_1492_ = v___x_1489_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_list_1485_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_marker_1486_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v_contentColumn_1487_);
v___x_1492_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
lean_object* v___x_1494_; 
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 0, v___x_1492_);
v___x_1494_ = v___x_1483_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1492_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_children_1481_);
v___x_1494_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_apply_2(v_h__2_1476_, v___x_1494_, lean_box(0));
return v___x_1495_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter(lean_object* v_s_1501_, lean_object* v_motive_1502_, lean_object* v_x_1503_, lean_object* v_h__1_1504_, lean_object* v_h__2_1505_){
_start:
{
lean_object* v_container_1506_; 
v_container_1506_ = lean_ctor_get(v_x_1503_, 0);
lean_inc_ref(v_container_1506_);
if (lean_obj_tag(v_container_1506_) == 0)
{
lean_object* v_children_1507_; lean_object* v_markers_1508_; lean_object* v___x_1509_; 
lean_dec(v_h__2_1505_);
v_children_1507_ = lean_ctor_get(v_x_1503_, 1);
lean_inc_ref(v_children_1507_);
lean_dec_ref(v_x_1503_);
v_markers_1508_ = lean_ctor_get(v_container_1506_, 0);
lean_inc_ref(v_markers_1508_);
lean_dec_ref_known(v_container_1506_, 1);
v___x_1509_ = lean_apply_2(v_h__1_1504_, v_markers_1508_, v_children_1507_);
return v___x_1509_;
}
else
{
lean_object* v_children_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1528_; 
lean_dec(v_h__1_1504_);
v_children_1510_ = lean_ctor_get(v_x_1503_, 1);
v_isSharedCheck_1528_ = !lean_is_exclusive(v_x_1503_);
if (v_isSharedCheck_1528_ == 0)
{
lean_object* v_unused_1529_; 
v_unused_1529_ = lean_ctor_get(v_x_1503_, 0);
lean_dec(v_unused_1529_);
v___x_1512_ = v_x_1503_;
v_isShared_1513_ = v_isSharedCheck_1528_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_children_1510_);
lean_dec(v_x_1503_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1528_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v_list_1514_; lean_object* v_marker_1515_; lean_object* v_contentColumn_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1527_; 
v_list_1514_ = lean_ctor_get(v_container_1506_, 0);
v_marker_1515_ = lean_ctor_get(v_container_1506_, 1);
v_contentColumn_1516_ = lean_ctor_get(v_container_1506_, 2);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_container_1506_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1518_ = v_container_1506_;
v_isShared_1519_ = v_isSharedCheck_1527_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_contentColumn_1516_);
lean_inc(v_marker_1515_);
lean_inc(v_list_1514_);
lean_dec(v_container_1506_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1527_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1521_; 
if (v_isShared_1519_ == 0)
{
v___x_1521_ = v___x_1518_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_list_1514_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v_marker_1515_);
lean_ctor_set(v_reuseFailAlloc_1526_, 2, v_contentColumn_1516_);
v___x_1521_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
lean_object* v___x_1523_; 
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 0, v___x_1521_);
v___x_1523_ = v___x_1512_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_children_1510_);
v___x_1523_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_apply_2(v_h__2_1505_, v___x_1523_, lean_box(0));
return v___x_1524_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter___boxed(lean_object* v_s_1530_, lean_object* v_motive_1531_, lean_object* v_x_1532_, lean_object* v_h__1_1533_, lean_object* v_h__2_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l___private_Lean_Data_Markdown_Parser_BlockZipper_0__Lean_Markdown_BlockZipper_pushBlockquoteMarker_match__1_splitter(v_s_1530_, v_motive_1531_, v_x_1532_, v_h__1_1533_, v_h__2_1534_);
lean_dec_ref(v_s_1530_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg(lean_object* v_s_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v_spine_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v_spine_1538_ = lean_ctor_get(v_a_1537_, 1);
v___x_1539_ = lean_array_get_size(v_spine_1538_);
v___x_1540_ = lean_unsigned_to_nat(0u);
v___x_1541_ = lean_nat_dec_eq(v___x_1539_, v___x_1540_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_Markdown_BlockZipper_closeContainer(v_s_1536_, v_a_1537_);
v_a_1537_ = v___x_1542_;
goto _start;
}
else
{
return v_a_1537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg___boxed(lean_object* v_s_1544_, lean_object* v_a_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg(v_s_1544_, v_a_1545_);
lean_dec_ref(v_s_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_finalize(lean_object* v_s_1547_, lean_object* v_z_1548_){
_start:
{
lean_object* v_z_1549_; lean_object* v___x_1550_; lean_object* v_document_1551_; lean_object* v___x_1552_; lean_object* v_blocks_1553_; 
v_z_1549_ = l_Lean_Markdown_BlockZipper_closeLeaf(v_s_1547_, v_z_1548_);
v___x_1550_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg(v_s_1547_, v_z_1549_);
v_document_1551_ = lean_ctor_get(v___x_1550_, 0);
lean_inc_ref(v_document_1551_);
lean_dec_ref(v___x_1550_);
v___x_1552_ = l_Lean_Markdown_Children_flushLists(v_s_1547_, v_document_1551_);
v_blocks_1553_ = lean_ctor_get(v___x_1552_, 0);
lean_inc_ref(v_blocks_1553_);
lean_dec_ref(v___x_1552_);
return v_blocks_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_BlockZipper_finalize___boxed(lean_object* v_s_1554_, lean_object* v_z_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Lean_Markdown_BlockZipper_finalize(v_s_1554_, v_z_1555_);
lean_dec_ref(v_s_1554_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0(lean_object* v_s_1557_, lean_object* v_inst_1558_, lean_object* v_a_1559_){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___redArg(v_s_1557_, v_a_1559_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0___boxed(lean_object* v_s_1561_, lean_object* v_inst_1562_, lean_object* v_a_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_BlockZipper_finalize_spec__0(v_s_1561_, v_inst_1562_, v_a_1563_);
lean_dec_ref(v_s_1561_);
return v_res_1564_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Block(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Children(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_BlockZipper(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Children(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_BlockZipper(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Block(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_Html(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Parser_Children(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_BlockZipper(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_Html(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Parser_Children(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_BlockZipper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_BlockZipper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_BlockZipper(builtin);
}
#ifdef __cplusplus
}
#endif
