// Lean compiler output
// Module: Lean.Data.Markdown.Inline
// Imports: public import Init.Data.Hashable public import Std.Data.HashMap public import Init.Data.String.Subslice public import Init.Data.String.Lemmas.Order import Init.Data.String.OrderInstances import Init.Data.String.Iterate import Init.While import Init.Data.String.TakeDrop public import Init.Data.String.FindPos import Lean.Data.Markdown.Unicode.CaseFolding import Lean.Data.Markdown.Text public import Lean.Data.Markdown.Lines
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
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_decodeText(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_span___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Lines_extent___redArg(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Markdown_pushCaseFolded(lean_object*, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_String_quote(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Markdown_Lines_text(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Lean_Markdown_Lines_first___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
size_t lean_array_size(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedExtensions_default;
LEAN_EXPORT uint8_t l_Lean_Markdown_instInhabitedExtensions;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTitle_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTitle(lean_object*);
static const lean_string_object l_Lean_Markdown_LinkTitle_text___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Markdown_LinkTitle_text___closed__0 = (const lean_object*)&l_Lean_Markdown_LinkTitle_text___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTitle_text(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTitle_text___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_text(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_text___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef___boxed(lean_object*);
static const lean_string_object l_Lean_Markdown_instInhabitedExternalRef_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Markdown_instInhabitedExternalRef_default___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_instInhabitedExternalRef_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Markdown_instInhabitedExternalRef_default___closed__1 = (const lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instInhabitedExternalRef_default = (const lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instInhabitedExternalRef = (const lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_destination(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_destination___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_title_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_title_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_MathContent_text___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Markdown_MathContent_text___lam__0___closed__0 = (const lean_object*)&l_Lean_Markdown_MathContent_text___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCodeContent_text(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCodeContent_text___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destination(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destination___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_title_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_title_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Inline_0__Lean_Markdown_Inline_plainText_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_plainText(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_plainText___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqLinkLabel_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqLinkLabel_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instBEqLinkLabel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instBEqLinkLabel_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instBEqLinkLabel___closed__0 = (const lean_object*)&l_Lean_Markdown_instBEqLinkLabel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instBEqLinkLabel = (const lean_object*)&l_Lean_Markdown_instBEqLinkLabel___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableLinkLabel_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableLinkLabel_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Markdown_instHashableLinkLabel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instHashableLinkLabel_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instHashableLinkLabel___closed__0 = (const lean_object*)&l_Lean_Markdown_instHashableLinkLabel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instHashableLinkLabel = (const lean_object*)&l_Lean_Markdown_instHashableLinkLabel___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Markdown_instReprLinkLabel_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7;
static const lean_string_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_instReprLinkLabel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_instReprLinkLabel_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_instReprLinkLabel___closed__0 = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Markdown_instReprLinkLabel = (const lean_object*)&l_Lean_Markdown_instReprLinkLabel___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0(uint32_t, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Markdown_normalizeLabel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_normalizeLabel___closed__0 = (const lean_object*)&l_Lean_Markdown_normalizeLabel___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_normalizeLabel___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_instInhabitedExternalRef_default___closed__0_value),((lean_object*)&l_Lean_Markdown_normalizeLabel___closed__0_value)}};
static const lean_object* l_Lean_Markdown_normalizeLabel___closed__1 = (const lean_object*)&l_Lean_Markdown_normalizeLabel___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_normalizeLabel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_normalizeLabel___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkLabel_ofString(lean_object*);
static uint8_t _init_l_Lean_Markdown_instInhabitedExtensions_default(void){
_start:
{
uint8_t v___x_1_; 
v___x_1_ = 0;
return v___x_1_;
}
}
static uint8_t _init_l_Lean_Markdown_instInhabitedExtensions(void){
_start:
{
uint8_t v___x_2_; 
v___x_2_ = 0;
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTitle_default(lean_object* v_s_3_){
_start:
{
lean_object* v_startInclusive_4_; lean_object* v_endExclusive_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_15_; 
v_startInclusive_4_ = lean_ctor_get(v_s_3_, 1);
v_endExclusive_5_ = lean_ctor_get(v_s_3_, 2);
v_isSharedCheck_15_ = !lean_is_exclusive(v_s_3_);
if (v_isSharedCheck_15_ == 0)
{
lean_object* v_unused_16_; 
v_unused_16_ = lean_ctor_get(v_s_3_, 0);
lean_dec(v_unused_16_);
v___x_7_ = v_s_3_;
v_isShared_8_ = v_isSharedCheck_15_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_endExclusive_5_);
lean_inc(v_startInclusive_4_);
lean_dec(v_s_3_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_15_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_13_; 
v___x_9_ = lean_nat_sub(v_endExclusive_5_, v_startInclusive_4_);
lean_dec(v_startInclusive_4_);
lean_dec(v_endExclusive_5_);
lean_inc(v___x_9_);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
lean_inc_ref_n(v___x_10_, 2);
v___x_11_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_10_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 2, v___x_10_);
lean_ctor_set(v___x_7_, 1, v___x_11_);
lean_ctor_set(v___x_7_, 0, v___x_10_);
v___x_13_ = v___x_7_;
goto v_reusejp_12_;
}
else
{
lean_object* v_reuseFailAlloc_14_; 
v_reuseFailAlloc_14_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_14_, 0, v___x_10_);
lean_ctor_set(v_reuseFailAlloc_14_, 1, v___x_11_);
lean_ctor_set(v_reuseFailAlloc_14_, 2, v___x_10_);
v___x_13_ = v_reuseFailAlloc_14_;
goto v_reusejp_12_;
}
v_reusejp_12_:
{
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTitle(lean_object* v_a_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Markdown_instInhabitedLinkTitle_default(v_a_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTitle_text(lean_object* v_s_20_, lean_object* v_t_21_){
_start:
{
lean_object* v_content_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v_content_22_ = lean_ctor_get(v_t_21_, 1);
lean_inc_ref(v_content_22_);
lean_dec_ref(v_t_21_);
v___x_23_ = ((lean_object*)(l_Lean_Markdown_LinkTitle_text___closed__0));
v___x_24_ = l_Lean_Markdown_Lines_text(v_s_20_, v_content_22_, v___x_23_);
v___x_25_ = l_Lean_Markdown_decodeText(v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTitle_text___boxed(lean_object* v_s_26_, lean_object* v_t_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_Markdown_LinkTitle_text(v_s_26_, v_t_27_);
lean_dec_ref(v_s_26_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination_default(lean_object* v_s_29_){
_start:
{
lean_object* v_startInclusive_30_; lean_object* v_endExclusive_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v_startInclusive_30_ = lean_ctor_get(v_s_29_, 1);
v_endExclusive_31_ = lean_ctor_get(v_s_29_, 2);
v___x_32_ = lean_box(0);
v___x_33_ = lean_nat_sub(v_endExclusive_31_, v_startInclusive_30_);
lean_inc(v___x_33_);
v___x_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_32_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination_default___boxed(lean_object* v_s_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Markdown_instInhabitedLinkDestination_default(v_s_36_);
lean_dec_ref(v_s_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination(lean_object* v_a_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Markdown_instInhabitedLinkDestination_default(v_a_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkDestination___boxed(lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l_Lean_Markdown_instInhabitedLinkDestination(v_a_40_);
lean_dec_ref(v_a_40_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_text(lean_object* v_s_42_, lean_object* v_d_43_){
_start:
{
lean_object* v_url_44_; lean_object* v_startInclusive_45_; lean_object* v_endExclusive_46_; lean_object* v_str_47_; lean_object* v_startInclusive_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v_url_44_ = lean_ctor_get(v_d_43_, 1);
v_startInclusive_45_ = lean_ctor_get(v_url_44_, 0);
v_endExclusive_46_ = lean_ctor_get(v_url_44_, 1);
v_str_47_ = lean_ctor_get(v_s_42_, 0);
v_startInclusive_48_ = lean_ctor_get(v_s_42_, 1);
v___x_49_ = lean_nat_add(v_startInclusive_48_, v_startInclusive_45_);
v___x_50_ = lean_nat_add(v_startInclusive_48_, v_endExclusive_46_);
v___x_51_ = lean_string_utf8_extract_fast(v_str_47_, v___x_49_, v___x_50_);
lean_dec(v___x_50_);
lean_dec(v___x_49_);
v___x_52_ = l_Lean_Markdown_decodeText(v___x_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_text___boxed(lean_object* v_s_53_, lean_object* v_d_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Markdown_LinkDestination_text(v_s_53_, v_d_54_);
lean_dec_ref(v_d_54_);
lean_dec_ref(v_s_53_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef_default(lean_object* v_s_56_){
_start:
{
lean_object* v_startInclusive_57_; lean_object* v_endExclusive_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v_startInclusive_57_ = lean_ctor_get(v_s_56_, 1);
v_endExclusive_58_ = lean_ctor_get(v_s_56_, 2);
v___x_59_ = lean_nat_sub(v_endExclusive_58_, v_startInclusive_57_);
lean_inc(v___x_59_);
v___x_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
lean_ctor_set(v___x_60_, 1, v___x_59_);
lean_inc_ref_n(v___x_60_, 3);
v___x_61_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_60_);
v___x_62_ = l_Lean_Markdown_instInhabitedLinkDestination_default(v_s_56_);
v___x_63_ = lean_box(0);
v___x_64_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_64_, 0, v___x_60_);
lean_ctor_set(v___x_64_, 1, v___x_61_);
lean_ctor_set(v___x_64_, 2, v___x_60_);
lean_ctor_set(v___x_64_, 3, v___x_60_);
lean_ctor_set(v___x_64_, 4, v___x_62_);
lean_ctor_set(v___x_64_, 5, v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef_default___boxed(lean_object* v_s_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_Markdown_instInhabitedRefDef_default(v_s_65_);
lean_dec_ref(v_s_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef(lean_object* v_a_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Markdown_instInhabitedRefDef_default(v_a_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefDef___boxed(lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_Markdown_instInhabitedRefDef(v_a_69_);
lean_dec_ref(v_a_69_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___redArg(lean_object* v_x_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = lean_obj_tag_nat(v_x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___redArg___boxed(lean_object* v_x_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_Markdown_RefTarget_ctorIdx___impl___redArg(v_x_80_);
lean_dec_ref(v_x_80_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl(lean_object* v_s_82_, lean_object* v_x_83_){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = lean_obj_tag_nat(v_x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorIdx___impl___boxed(lean_object* v_s_85_, lean_object* v_x_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Lean_Markdown_RefTarget_ctorIdx___impl(v_s_85_, v_x_86_);
lean_dec_ref(v_x_86_);
lean_dec_ref(v_s_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim___redArg(lean_object* v_t_88_, lean_object* v_k_89_){
_start:
{
lean_object* v_definition_90_; lean_object* v___x_91_; 
v_definition_90_ = lean_ctor_get(v_t_88_, 0);
lean_inc_ref(v_definition_90_);
lean_dec_ref(v_t_88_);
v___x_91_ = lean_apply_1(v_k_89_, v_definition_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim(lean_object* v_s_92_, lean_object* v_motive_93_, lean_object* v_ctorIdx_94_, lean_object* v_t_95_, lean_object* v_h_96_, lean_object* v_k_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Markdown_RefTarget_ctorElim___redArg(v_t_95_, v_k_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_ctorElim___boxed(lean_object* v_s_99_, lean_object* v_motive_100_, lean_object* v_ctorIdx_101_, lean_object* v_t_102_, lean_object* v_h_103_, lean_object* v_k_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_Lean_Markdown_RefTarget_ctorElim(v_s_99_, v_motive_100_, v_ctorIdx_101_, v_t_102_, v_h_103_, v_k_104_);
lean_dec(v_ctorIdx_101_);
lean_dec_ref(v_s_99_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim___redArg(lean_object* v_t_106_, lean_object* v_inDocument_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_Markdown_RefTarget_ctorElim___redArg(v_t_106_, v_inDocument_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim(lean_object* v_s_109_, lean_object* v_motive_110_, lean_object* v_t_111_, lean_object* v_h_112_, lean_object* v_inDocument_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = l_Lean_Markdown_RefTarget_ctorElim___redArg(v_t_111_, v_inDocument_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_inDocument_elim___boxed(lean_object* v_s_115_, lean_object* v_motive_116_, lean_object* v_t_117_, lean_object* v_h_118_, lean_object* v_inDocument_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_Markdown_RefTarget_inDocument_elim(v_s_115_, v_motive_116_, v_t_117_, v_h_118_, v_inDocument_119_);
lean_dec_ref(v_s_115_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim___redArg(lean_object* v_t_121_, lean_object* v_external_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Lean_Markdown_RefTarget_ctorElim___redArg(v_t_121_, v_external_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim(lean_object* v_s_124_, lean_object* v_motive_125_, lean_object* v_t_126_, lean_object* v_h_127_, lean_object* v_external_128_){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = l_Lean_Markdown_RefTarget_ctorElim___redArg(v_t_126_, v_external_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_external_elim___boxed(lean_object* v_s_130_, lean_object* v_motive_131_, lean_object* v_t_132_, lean_object* v_h_133_, lean_object* v_external_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Markdown_RefTarget_external_elim(v_s_130_, v_motive_131_, v_t_132_, v_h_133_, v_external_134_);
lean_dec_ref(v_s_130_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget_default(lean_object* v_s_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = l_Lean_Markdown_instInhabitedRefDef_default(v_s_136_);
v___x_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget_default___boxed(lean_object* v_s_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_Lean_Markdown_instInhabitedRefTarget_default(v_s_139_);
lean_dec_ref(v_s_139_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget(lean_object* v_a_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Lean_Markdown_instInhabitedRefTarget_default(v_a_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedRefTarget___boxed(lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_Markdown_instInhabitedRefTarget(v_a_143_);
lean_dec_ref(v_a_143_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_destination(lean_object* v_s_145_, lean_object* v_x_146_){
_start:
{
if (lean_ptr_tag(v_x_146_) == 0)
{
lean_object* v_definition_147_; lean_object* v_destination_148_; lean_object* v___x_149_; 
v_definition_147_ = lean_ctor_get(v_x_146_, 0);
v_destination_148_ = lean_ctor_get(v_definition_147_, 4);
v___x_149_ = l_Lean_Markdown_LinkDestination_text(v_s_145_, v_destination_148_);
return v___x_149_;
}
else
{
lean_object* v_ref_150_; lean_object* v_destination_151_; 
v_ref_150_ = lean_ctor_get(v_x_146_, 0);
v_destination_151_ = lean_ctor_get(v_ref_150_, 0);
lean_inc_ref(v_destination_151_);
return v_destination_151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_destination___boxed(lean_object* v_s_152_, lean_object* v_x_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_Lean_Markdown_RefTarget_destination(v_s_152_, v_x_153_);
lean_dec_ref(v_x_153_);
lean_dec_ref(v_s_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_title_x3f(lean_object* v_s_155_, lean_object* v_x_156_){
_start:
{
if (lean_ptr_tag(v_x_156_) == 0)
{
lean_object* v_definition_157_; lean_object* v_title_x3f_158_; 
v_definition_157_ = lean_ctor_get(v_x_156_, 0);
lean_inc_ref(v_definition_157_);
lean_dec_ref_known(v_x_156_, 1);
v_title_x3f_158_ = lean_ctor_get(v_definition_157_, 5);
lean_inc(v_title_x3f_158_);
lean_dec_ref(v_definition_157_);
if (!lean_is_scalar(v_title_x3f_158_))
{
lean_object* v_val_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_168_; 
v_val_160_ = lean_ctor_get(v_title_x3f_158_, 0);
v_isSharedCheck_168_ = !lean_is_exclusive(v_title_x3f_158_);
if (v_isSharedCheck_168_ == 0)
{
v___x_162_ = v_title_x3f_158_;
v_isShared_163_ = v_isSharedCheck_168_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_val_160_);
lean_dec(v_title_x3f_158_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_168_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_164_ = l_Lean_Markdown_LinkTitle_text(v_s_155_, v_val_160_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 0, v___x_164_);
v___x_166_ = v___x_162_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
else
{
lean_object* v___x_159_; 
v___x_159_ = lean_box(0);
return v___x_159_;
}
}
else
{
lean_object* v_ref_169_; lean_object* v_title_x3f_170_; 
v_ref_169_ = lean_ctor_get(v_x_156_, 0);
lean_inc_ref(v_ref_169_);
lean_dec_ref_known(v_x_156_, 1);
v_title_x3f_170_ = lean_ctor_get(v_ref_169_, 1);
lean_inc(v_title_x3f_170_);
lean_dec_ref(v_ref_169_);
return v_title_x3f_170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_RefTarget_title_x3f___boxed(lean_object* v_s_171_, lean_object* v_x_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Lean_Markdown_RefTarget_title_x3f(v_s_171_, v_x_172_);
lean_dec_ref(v_s_171_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___redArg(lean_object* v_x_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = lean_obj_tag_nat(v_x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___redArg___boxed(lean_object* v_x_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___redArg(v_x_176_);
lean_dec(v_x_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl(lean_object* v_s_178_, lean_object* v_x_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_obj_tag_nat(v_x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl___boxed(lean_object* v_s_181_, lean_object* v_x_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_Markdown_ReferenceLinkForm_ctorIdx___impl(v_s_181_, v_x_182_);
lean_dec(v_x_182_);
lean_dec_ref(v_s_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(lean_object* v_t_184_, lean_object* v_k_185_){
_start:
{
if (lean_obj_tag(v_t_184_) == 2)
{
return v_k_185_;
}
else
{
lean_object* v_openBracket_186_; lean_object* v_closeBracket_187_; lean_object* v___x_188_; 
v_openBracket_186_ = lean_ctor_get(v_t_184_, 0);
lean_inc_ref(v_openBracket_186_);
v_closeBracket_187_ = lean_ctor_get(v_t_184_, 1);
lean_inc_ref(v_closeBracket_187_);
lean_dec(v_t_184_);
v___x_188_ = lean_apply_2(v_k_185_, v_openBracket_186_, v_closeBracket_187_);
return v___x_188_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim(lean_object* v_s_189_, lean_object* v_motive_190_, lean_object* v_ctorIdx_191_, lean_object* v_t_192_, lean_object* v_h_193_, lean_object* v_k_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_192_, v_k_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_ctorElim___boxed(lean_object* v_s_196_, lean_object* v_motive_197_, lean_object* v_ctorIdx_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_k_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim(v_s_196_, v_motive_197_, v_ctorIdx_198_, v_t_199_, v_h_200_, v_k_201_);
lean_dec(v_ctorIdx_198_);
lean_dec_ref(v_s_196_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim___redArg(lean_object* v_t_203_, lean_object* v_full_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_203_, v_full_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim(lean_object* v_s_206_, lean_object* v_motive_207_, lean_object* v_t_208_, lean_object* v_h_209_, lean_object* v_full_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_208_, v_full_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_full_elim___boxed(lean_object* v_s_212_, lean_object* v_motive_213_, lean_object* v_t_214_, lean_object* v_h_215_, lean_object* v_full_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Lean_Markdown_ReferenceLinkForm_full_elim(v_s_212_, v_motive_213_, v_t_214_, v_h_215_, v_full_216_);
lean_dec_ref(v_s_212_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim___redArg(lean_object* v_t_218_, lean_object* v_collapsed_219_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_218_, v_collapsed_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim(lean_object* v_s_221_, lean_object* v_motive_222_, lean_object* v_t_223_, lean_object* v_h_224_, lean_object* v_collapsed_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_223_, v_collapsed_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_collapsed_elim___boxed(lean_object* v_s_227_, lean_object* v_motive_228_, lean_object* v_t_229_, lean_object* v_h_230_, lean_object* v_collapsed_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lean_Markdown_ReferenceLinkForm_collapsed_elim(v_s_227_, v_motive_228_, v_t_229_, v_h_230_, v_collapsed_231_);
lean_dec_ref(v_s_227_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim___redArg(lean_object* v_t_233_, lean_object* v_shortcut_234_){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_233_, v_shortcut_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim(lean_object* v_s_236_, lean_object* v_motive_237_, lean_object* v_t_238_, lean_object* v_h_239_, lean_object* v_shortcut_240_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = l_Lean_Markdown_ReferenceLinkForm_ctorElim___redArg(v_t_238_, v_shortcut_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_ReferenceLinkForm_shortcut_elim___boxed(lean_object* v_s_242_, lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_shortcut_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lean_Markdown_ReferenceLinkForm_shortcut_elim(v_s_242_, v_motive_243_, v_t_244_, v_h_245_, v_shortcut_246_);
lean_dec_ref(v_s_242_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm_default(lean_object* v_s_248_){
_start:
{
lean_object* v_startInclusive_249_; lean_object* v_endExclusive_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v_startInclusive_249_ = lean_ctor_get(v_s_248_, 1);
v_endExclusive_250_ = lean_ctor_get(v_s_248_, 2);
v___x_251_ = lean_nat_sub(v_endExclusive_250_, v_startInclusive_249_);
lean_inc(v___x_251_);
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
lean_inc_ref(v___x_252_);
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm_default___boxed(lean_object* v_s_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_Markdown_instInhabitedReferenceLinkForm_default(v_s_254_);
lean_dec_ref(v_s_254_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm(lean_object* v_a_256_){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = l_Lean_Markdown_instInhabitedReferenceLinkForm_default(v_a_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedReferenceLinkForm___boxed(lean_object* v_a_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Markdown_instInhabitedReferenceLinkForm(v_a_258_);
lean_dec_ref(v_a_258_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___redArg(lean_object* v_x_260_){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_tag_nat(v_x_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___redArg___boxed(lean_object* v_x_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_Lean_Markdown_LinkTarget_ctorIdx___impl___redArg(v_x_262_);
lean_dec_ref(v_x_262_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl(lean_object* v_s_264_, lean_object* v_x_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = lean_obj_tag_nat(v_x_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorIdx___impl___boxed(lean_object* v_s_267_, lean_object* v_x_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Markdown_LinkTarget_ctorIdx___impl(v_s_267_, v_x_268_);
lean_dec_ref(v_x_268_);
lean_dec_ref(v_s_267_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim___redArg(lean_object* v_t_270_, lean_object* v_k_271_){
_start:
{
if (lean_ptr_tag(v_t_270_) == 0)
{
lean_object* v_openParen_272_; lean_object* v_destination_273_; lean_object* v_closeParen_274_; lean_object* v_title_x3f_275_; lean_object* v___x_276_; 
v_openParen_272_ = lean_ctor_get(v_t_270_, 0);
lean_inc_ref(v_openParen_272_);
v_destination_273_ = lean_ctor_get(v_t_270_, 1);
lean_inc_ref(v_destination_273_);
v_closeParen_274_ = lean_ctor_get(v_t_270_, 2);
lean_inc_ref(v_closeParen_274_);
v_title_x3f_275_ = lean_ctor_get(v_t_270_, 3);
lean_inc(v_title_x3f_275_);
lean_dec_ref_known(v_t_270_, 4);
v___x_276_ = lean_apply_4(v_k_271_, v_openParen_272_, v_destination_273_, v_closeParen_274_, v_title_x3f_275_);
return v___x_276_;
}
else
{
lean_object* v_refTarget_277_; lean_object* v_label_278_; lean_object* v_form_279_; lean_object* v___x_280_; 
v_refTarget_277_ = lean_ctor_get(v_t_270_, 0);
lean_inc_ref(v_refTarget_277_);
v_label_278_ = lean_ctor_get(v_t_270_, 1);
lean_inc_ref(v_label_278_);
v_form_279_ = lean_ctor_get(v_t_270_, 2);
lean_inc(v_form_279_);
lean_dec_ref_known(v_t_270_, 3);
v___x_280_ = lean_apply_3(v_k_271_, v_refTarget_277_, v_label_278_, v_form_279_);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim(lean_object* v_s_281_, lean_object* v_motive_282_, lean_object* v_ctorIdx_283_, lean_object* v_t_284_, lean_object* v_h_285_, lean_object* v_k_286_){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_Markdown_LinkTarget_ctorElim___redArg(v_t_284_, v_k_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_ctorElim___boxed(lean_object* v_s_288_, lean_object* v_motive_289_, lean_object* v_ctorIdx_290_, lean_object* v_t_291_, lean_object* v_h_292_, lean_object* v_k_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Markdown_LinkTarget_ctorElim(v_s_288_, v_motive_289_, v_ctorIdx_290_, v_t_291_, v_h_292_, v_k_293_);
lean_dec(v_ctorIdx_290_);
lean_dec_ref(v_s_288_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim___redArg(lean_object* v_t_295_, lean_object* v_inline_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = l_Lean_Markdown_LinkTarget_ctorElim___redArg(v_t_295_, v_inline_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim(lean_object* v_s_298_, lean_object* v_motive_299_, lean_object* v_t_300_, lean_object* v_h_301_, lean_object* v_inline_302_){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Lean_Markdown_LinkTarget_ctorElim___redArg(v_t_300_, v_inline_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_inline_elim___boxed(lean_object* v_s_304_, lean_object* v_motive_305_, lean_object* v_t_306_, lean_object* v_h_307_, lean_object* v_inline_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_Markdown_LinkTarget_inline_elim(v_s_304_, v_motive_305_, v_t_306_, v_h_307_, v_inline_308_);
lean_dec_ref(v_s_304_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim___redArg(lean_object* v_t_310_, lean_object* v_reference_311_){
_start:
{
lean_object* v___x_312_; 
v___x_312_ = l_Lean_Markdown_LinkTarget_ctorElim___redArg(v_t_310_, v_reference_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim(lean_object* v_s_313_, lean_object* v_motive_314_, lean_object* v_t_315_, lean_object* v_h_316_, lean_object* v_reference_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l_Lean_Markdown_LinkTarget_ctorElim___redArg(v_t_315_, v_reference_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_reference_elim___boxed(lean_object* v_s_319_, lean_object* v_motive_320_, lean_object* v_t_321_, lean_object* v_h_322_, lean_object* v_reference_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Lean_Markdown_LinkTarget_reference_elim(v_s_319_, v_motive_320_, v_t_321_, v_h_322_, v_reference_323_);
lean_dec_ref(v_s_319_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget_default(lean_object* v_s_325_){
_start:
{
lean_object* v_startInclusive_326_; lean_object* v_endExclusive_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_startInclusive_326_ = lean_ctor_get(v_s_325_, 1);
v_endExclusive_327_ = lean_ctor_get(v_s_325_, 2);
v___x_328_ = lean_nat_sub(v_endExclusive_327_, v_startInclusive_326_);
lean_inc(v___x_328_);
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
v___x_330_ = l_Lean_Markdown_instInhabitedLinkDestination_default(v_s_325_);
v___x_331_ = lean_box(0);
lean_inc_ref(v___x_329_);
v___x_332_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_332_, 0, v___x_329_);
lean_ctor_set(v___x_332_, 1, v___x_330_);
lean_ctor_set(v___x_332_, 2, v___x_329_);
lean_ctor_set(v___x_332_, 3, v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget_default___boxed(lean_object* v_s_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_Markdown_instInhabitedLinkTarget_default(v_s_333_);
lean_dec_ref(v_s_333_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget(lean_object* v_a_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_Markdown_instInhabitedLinkTarget_default(v_a_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedLinkTarget___boxed(lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_Markdown_instInhabitedLinkTarget(v_a_337_);
lean_dec_ref(v_a_337_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent_default(lean_object* v_s_339_){
_start:
{
lean_object* v_startInclusive_340_; lean_object* v_endExclusive_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v_startInclusive_340_ = lean_ctor_get(v_s_339_, 1);
v_endExclusive_341_ = lean_ctor_get(v_s_339_, 2);
v___x_342_ = lean_nat_sub(v_endExclusive_341_, v_startInclusive_340_);
lean_inc(v___x_342_);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
v___x_344_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent_default___boxed(lean_object* v_s_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Lean_Markdown_instInhabitedInlineCodeContent_default(v_s_345_);
lean_dec_ref(v_s_345_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent(lean_object* v_a_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Lean_Markdown_instInhabitedInlineCodeContent_default(v_a_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCodeContent___boxed(lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lean_Markdown_instInhabitedInlineCodeContent(v_a_349_);
lean_dec_ref(v_a_349_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent_default(lean_object* v_s_351_){
_start:
{
lean_object* v_startInclusive_352_; lean_object* v_endExclusive_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_startInclusive_352_ = lean_ctor_get(v_s_351_, 1);
v_endExclusive_353_ = lean_ctor_get(v_s_351_, 2);
v___x_354_ = lean_nat_sub(v_endExclusive_353_, v_startInclusive_352_);
lean_inc(v___x_354_);
v___x_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent_default___boxed(lean_object* v_s_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Markdown_instInhabitedMathContent_default(v_s_357_);
lean_dec_ref(v_s_357_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent(lean_object* v_a_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_Markdown_instInhabitedMathContent_default(v_a_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedMathContent___boxed(lean_object* v_a_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l_Lean_Markdown_instInhabitedMathContent(v_a_361_);
lean_dec_ref(v_a_361_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0(lean_object* v_s_363_, lean_object* v_pos_364_){
_start:
{
lean_object* v_str_365_; lean_object* v_startInclusive_366_; lean_object* v_endExclusive_367_; lean_object* v___x_368_; lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v_decide_377_; 
v_str_365_ = lean_ctor_get(v_s_363_, 0);
v_startInclusive_366_ = lean_ctor_get(v_s_363_, 1);
v_endExclusive_367_ = lean_ctor_get(v_s_363_, 2);
v___x_368_ = lean_nat_add(v_startInclusive_366_, v_pos_364_);
v___x_375_ = lean_unsigned_to_nat(0u);
v___x_376_ = lean_nat_sub(v_endExclusive_367_, v___x_368_);
v_decide_377_ = lean_nat_dec_eq(v___x_375_, v___x_376_);
lean_dec(v___x_376_);
if (v_decide_377_ == 0)
{
uint32_t v___x_378_; uint32_t v___x_379_; uint8_t v___x_380_; 
v___x_378_ = lean_string_utf8_get_fast(v_str_365_, v___x_368_);
v___x_379_ = 32;
v___x_380_ = lean_uint32_dec_eq(v___x_378_, v___x_379_);
if (v___x_380_ == 0)
{
uint32_t v___x_381_; uint8_t v___x_382_; 
v___x_381_ = 9;
v___x_382_ = lean_uint32_dec_eq(v___x_378_, v___x_381_);
if (v___x_382_ == 0)
{
lean_dec(v___x_368_);
return v_pos_364_;
}
else
{
goto v___jp_369_;
}
}
else
{
goto v___jp_369_;
}
}
else
{
lean_dec(v___x_368_);
return v_pos_364_;
}
v___jp_369_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_370_ = lean_string_utf8_next_fast(v_str_365_, v___x_368_);
v___x_371_ = lean_nat_sub(v___x_370_, v___x_368_);
lean_dec(v___x_368_);
v___x_372_ = lean_nat_add(v_pos_364_, v___x_371_);
lean_dec(v___x_371_);
v___x_373_ = lean_nat_dec_lt(v_pos_364_, v___x_372_);
if (v___x_373_ == 0)
{
lean_dec(v___x_372_);
return v_pos_364_;
}
else
{
lean_dec(v_pos_364_);
v_pos_364_ = v___x_372_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0___boxed(lean_object* v_s_383_, lean_object* v_pos_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0(v_s_383_, v_pos_384_);
lean_dec_ref(v_s_383_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text___lam__0(lean_object* v_startInclusive_387_, lean_object* v_str_388_, lean_object* v___x_389_, lean_object* v_line_390_, lean_object* v_____s_391_){
_start:
{
lean_object* v_out_393_; lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = lean_string_utf8_byte_size(v_____s_391_);
v___x_411_ = lean_nat_dec_le(v___x_389_, v___x_410_);
if (v___x_411_ == 0)
{
goto v___jp_407_;
}
else
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_412_ = ((lean_object*)(l_Lean_Markdown_MathContent_text___lam__0___closed__0));
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = lean_nat_sub(v___x_410_, v___x_389_);
v___x_415_ = lean_string_memcmp(v_____s_391_, v___x_412_, v___x_414_, v___x_413_, v___x_389_);
lean_dec(v___x_414_);
if (v___x_415_ == 0)
{
goto v___jp_407_;
}
else
{
v_out_393_ = v_____s_391_;
goto v___jp_392_;
}
}
v___jp_392_:
{
lean_object* v_startInclusive_394_; lean_object* v_endExclusive_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v_out_405_; lean_object* v___x_406_; 
v_startInclusive_394_ = lean_ctor_get(v_line_390_, 0);
v_endExclusive_395_ = lean_ctor_get(v_line_390_, 1);
v___x_396_ = lean_nat_add(v_startInclusive_387_, v_startInclusive_394_);
v___x_397_ = lean_nat_add(v_startInclusive_387_, v_endExclusive_395_);
v___x_398_ = lean_string_utf8_extract_fast(v_str_388_, v___x_396_, v___x_397_);
lean_dec(v___x_397_);
lean_dec(v___x_396_);
v___x_399_ = lean_unsigned_to_nat(0u);
v___x_400_ = lean_string_utf8_byte_size(v___x_398_);
lean_inc_ref(v___x_398_);
v___x_401_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_401_, 0, v___x_398_);
lean_ctor_set(v___x_401_, 1, v___x_399_);
lean_ctor_set(v___x_401_, 2, v___x_400_);
v___x_402_ = l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_MathContent_text_spec__0(v___x_401_, v___x_399_);
lean_dec_ref_known(v___x_401_, 3);
v___x_403_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_403_, 0, v___x_398_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
lean_ctor_set(v___x_403_, 2, v___x_400_);
v___x_404_ = l_String_Slice_toString(v___x_403_);
lean_dec_ref_known(v___x_403_, 3);
v_out_405_ = lean_string_append(v_out_393_, v___x_404_);
lean_dec_ref(v___x_404_);
v___x_406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_406_, 0, v_out_405_);
return v___x_406_;
}
v___jp_407_:
{
uint32_t v___x_408_; lean_object* v_out_409_; 
v___x_408_ = 32;
v_out_409_ = lean_string_push(v_____s_391_, v___x_408_);
v_out_393_ = v_out_409_;
goto v___jp_392_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text___lam__0___boxed(lean_object* v_startInclusive_416_, lean_object* v_str_417_, lean_object* v___x_418_, lean_object* v_line_419_, lean_object* v_____s_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Markdown_MathContent_text___lam__0(v_startInclusive_416_, v_str_417_, v___x_418_, v_line_419_, v_____s_420_);
lean_dec_ref(v_line_419_);
lean_dec(v___x_418_);
lean_dec_ref(v_str_417_);
lean_dec(v_startInclusive_416_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1___redArg(lean_object* v_f_422_, lean_object* v_s_423_, lean_object* v_b_424_){
_start:
{
lean_object* v_array_425_; lean_object* v_start_426_; lean_object* v_stop_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_442_; 
v_array_425_ = lean_ctor_get(v_s_423_, 0);
v_start_426_ = lean_ctor_get(v_s_423_, 1);
v_stop_427_ = lean_ctor_get(v_s_423_, 2);
v_isSharedCheck_442_ = !lean_is_exclusive(v_s_423_);
if (v_isSharedCheck_442_ == 0)
{
v___x_429_ = v_s_423_;
v_isShared_430_ = v_isSharedCheck_442_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_stop_427_);
lean_inc(v_start_426_);
lean_inc(v_array_425_);
lean_dec(v_s_423_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_442_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
uint8_t v___x_431_; 
v___x_431_ = lean_nat_dec_lt(v_start_426_, v_stop_427_);
if (v___x_431_ == 0)
{
lean_del_object(v___x_429_);
lean_dec(v_stop_427_);
lean_dec(v_start_426_);
lean_dec_ref(v_array_425_);
lean_dec_ref(v_f_422_);
return v_b_424_;
}
else
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_array_fget_borrowed(v_array_425_, v_start_426_);
lean_inc_ref(v_f_422_);
lean_inc(v___x_432_);
v___x_433_ = lean_apply_2(v_f_422_, v___x_432_, v_b_424_);
if (lean_ptr_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; 
lean_del_object(v___x_429_);
lean_dec(v_stop_427_);
lean_dec(v_start_426_);
lean_dec_ref(v_array_425_);
lean_dec_ref(v_f_422_);
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_433_, 1);
return v_a_434_;
}
else
{
lean_object* v_a_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_439_; 
v_a_435_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_435_);
lean_dec_ref_known(v___x_433_, 1);
v___x_436_ = lean_unsigned_to_nat(1u);
v___x_437_ = lean_nat_add(v_start_426_, v___x_436_);
lean_dec(v_start_426_);
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 1, v___x_437_);
v___x_439_ = v___x_429_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_array_425_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_stop_427_);
v___x_439_ = v_reuseFailAlloc_441_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
v_s_423_ = v___x_439_;
v_b_424_ = v_a_435_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_MathContent_text(lean_object* v_s_443_, lean_object* v_content_444_){
_start:
{
lean_object* v___x_445_; lean_object* v_startInclusive_446_; lean_object* v_endExclusive_447_; lean_object* v_str_448_; lean_object* v_startInclusive_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v_out_452_; lean_object* v___x_453_; lean_object* v___f_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_445_ = l_Lean_Markdown_Lines_first___redArg(v_content_444_);
v_startInclusive_446_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_startInclusive_446_);
v_endExclusive_447_ = lean_ctor_get(v___x_445_, 1);
lean_inc(v_endExclusive_447_);
lean_dec_ref(v___x_445_);
v_str_448_ = lean_ctor_get(v_s_443_, 0);
lean_inc_ref(v_str_448_);
v_startInclusive_449_ = lean_ctor_get(v_s_443_, 1);
lean_inc(v_startInclusive_449_);
lean_dec_ref(v_s_443_);
v___x_450_ = lean_nat_add(v_startInclusive_449_, v_startInclusive_446_);
lean_dec(v_startInclusive_446_);
v___x_451_ = lean_nat_add(v_startInclusive_449_, v_endExclusive_447_);
lean_dec(v_endExclusive_447_);
v_out_452_ = lean_string_utf8_extract_fast(v_str_448_, v___x_450_, v___x_451_);
lean_dec(v___x_451_);
lean_dec(v___x_450_);
v___x_453_ = lean_unsigned_to_nat(1u);
v___f_454_ = lean_alloc_closure((void*)(l_Lean_Markdown_MathContent_text___lam__0___boxed), 5, 3);
lean_closure_set(v___f_454_, 0, v_startInclusive_449_);
lean_closure_set(v___f_454_, 1, v_str_448_);
lean_closure_set(v___f_454_, 2, v___x_453_);
v___x_455_ = lean_array_get_size(v_content_444_);
v___x_456_ = l_Array_toSubarray___redArg(v_content_444_, v___x_453_, v___x_455_);
v___x_457_ = l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1___redArg(v___f_454_, v___x_456_, v_out_452_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1(lean_object* v_00_u03b2_458_, lean_object* v_f_459_, lean_object* v_s_460_, lean_object* v_b_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = l___private_Init_Data_Stream_0__Std_Stream_forIn_visit___at___00Lean_Markdown_MathContent_text_spec__1___redArg(v_f_459_, v_s_460_, v_b_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0(lean_object* v_s_463_, lean_object* v_pos_464_){
_start:
{
lean_object* v_str_465_; lean_object* v_startInclusive_466_; lean_object* v_endExclusive_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v_decide_471_; 
v_str_465_ = lean_ctor_get(v_s_463_, 0);
v_startInclusive_466_ = lean_ctor_get(v_s_463_, 1);
v_endExclusive_467_ = lean_ctor_get(v_s_463_, 2);
v___x_468_ = lean_nat_add(v_startInclusive_466_, v_pos_464_);
v___x_469_ = lean_unsigned_to_nat(0u);
v___x_470_ = lean_nat_sub(v_endExclusive_467_, v___x_468_);
v_decide_471_ = lean_nat_dec_eq(v___x_469_, v___x_470_);
lean_dec(v___x_470_);
if (v_decide_471_ == 0)
{
uint32_t v___x_472_; uint32_t v___x_473_; uint8_t v___x_474_; 
v___x_472_ = lean_string_utf8_get_fast(v_str_465_, v___x_468_);
v___x_473_ = 32;
v___x_474_ = lean_uint32_dec_eq(v___x_472_, v___x_473_);
if (v___x_474_ == 0)
{
lean_dec(v___x_468_);
return v_pos_464_;
}
else
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_475_ = lean_string_utf8_next_fast(v_str_465_, v___x_468_);
v___x_476_ = lean_nat_sub(v___x_475_, v___x_468_);
lean_dec(v___x_468_);
v___x_477_ = lean_nat_add(v_pos_464_, v___x_476_);
lean_dec(v___x_476_);
v___x_478_ = lean_nat_dec_lt(v_pos_464_, v___x_477_);
if (v___x_478_ == 0)
{
lean_dec(v___x_477_);
return v_pos_464_;
}
else
{
lean_dec(v_pos_464_);
v_pos_464_ = v___x_477_;
goto _start;
}
}
}
else
{
lean_dec(v___x_468_);
return v_pos_464_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0___boxed(lean_object* v_s_480_, lean_object* v_pos_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0(v_s_480_, v_pos_481_);
lean_dec_ref(v_s_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCodeContent_text(lean_object* v_s_483_, lean_object* v_content_484_){
_start:
{
lean_object* v___x_485_; lean_object* v_joined_486_; lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v_decide_489_; 
v___x_485_ = ((lean_object*)(l_Lean_Markdown_MathContent_text___lam__0___closed__0));
v_joined_486_ = l_Lean_Markdown_Lines_text(v_s_483_, v_content_484_, v___x_485_);
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = lean_string_utf8_byte_size(v_joined_486_);
v_decide_489_ = lean_nat_dec_eq(v___x_487_, v___x_488_);
if (v_decide_489_ == 0)
{
uint32_t v___x_490_; uint32_t v___x_491_; uint8_t v___x_492_; 
v___x_490_ = 32;
v___x_491_ = lean_string_utf8_get_fast(v_joined_486_, v___x_487_);
v___x_492_ = lean_uint32_dec_eq(v___x_491_, v___x_490_);
if (v___x_492_ == 0)
{
return v_joined_486_;
}
else
{
uint8_t v_decide_493_; 
v_decide_493_ = lean_nat_dec_eq(v___x_488_, v___x_487_);
if (v_decide_493_ == 0)
{
lean_object* v_sl_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; uint32_t v___x_498_; uint8_t v___x_499_; 
lean_inc_ref(v_joined_486_);
v_sl_494_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_sl_494_, 0, v_joined_486_);
lean_ctor_set(v_sl_494_, 1, v___x_487_);
lean_ctor_set(v_sl_494_, 2, v___x_488_);
v___x_495_ = lean_unsigned_to_nat(1u);
v___x_496_ = lean_nat_sub(v___x_488_, v___x_495_);
v___x_497_ = l_String_Slice_posLE(v_sl_494_, v___x_496_);
v___x_498_ = lean_string_utf8_get_fast(v_joined_486_, v___x_497_);
lean_dec(v___x_497_);
v___x_499_ = lean_uint32_dec_eq(v___x_498_, v___x_490_);
if (v___x_499_ == 0)
{
lean_dec_ref_known(v_sl_494_, 3);
return v_joined_486_;
}
else
{
lean_object* v___x_500_; uint8_t v_decide_501_; 
v___x_500_ = l_String_Slice_Pos_skipWhile___at___00Lean_Markdown_InlineCodeContent_text_spec__0(v_sl_494_, v___x_487_);
v_decide_501_ = lean_nat_dec_eq(v___x_500_, v___x_488_);
lean_dec(v___x_500_);
if (v_decide_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_502_ = l_String_Slice_Pos_nextn(v_sl_494_, v___x_487_, v___x_495_);
lean_dec_ref_known(v_sl_494_, 3);
lean_inc(v___x_502_);
lean_inc_ref(v_joined_486_);
v___x_503_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_503_, 0, v_joined_486_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
lean_ctor_set(v___x_503_, 2, v___x_488_);
v___x_504_ = lean_nat_sub(v___x_488_, v___x_502_);
v___x_505_ = l_String_Slice_Pos_prevn(v___x_503_, v___x_504_, v___x_495_);
lean_dec_ref_known(v___x_503_, 3);
v___x_506_ = lean_nat_add(v___x_502_, v___x_505_);
lean_dec(v___x_505_);
v___x_507_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_507_, 0, v_joined_486_);
lean_ctor_set(v___x_507_, 1, v___x_502_);
lean_ctor_set(v___x_507_, 2, v___x_506_);
v___x_508_ = l_String_Slice_toString(v___x_507_);
lean_dec_ref_known(v___x_507_, 3);
return v___x_508_;
}
else
{
lean_dec_ref_known(v_sl_494_, 3);
return v_joined_486_;
}
}
}
else
{
return v_joined_486_;
}
}
}
else
{
return v_joined_486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCodeContent_text___boxed(lean_object* v_s_509_, lean_object* v_content_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Lean_Markdown_InlineCodeContent_text(v_s_509_, v_content_510_);
lean_dec_ref(v_s_509_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___redArg(lean_object* v_x_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = lean_obj_tag_nat(v_x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___redArg___boxed(lean_object* v_x_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lean_Markdown_Inline_ctorIdx___impl___redArg(v_x_514_);
lean_dec_ref(v_x_514_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl(lean_object* v_s_516_, lean_object* v_x_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = lean_obj_tag_nat(v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorIdx___impl___boxed(lean_object* v_s_519_, lean_object* v_x_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Lean_Markdown_Inline_ctorIdx___impl(v_s_519_, v_x_520_);
lean_dec_ref(v_x_520_);
lean_dec_ref(v_s_519_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim___redArg(lean_object* v_t_522_, lean_object* v_k_523_){
_start:
{
switch(lean_ptr_tag(v_t_522_))
{
case 1:
{
lean_object* v_openTicks_524_; lean_object* v_content_525_; lean_object* v_closeTicks_526_; lean_object* v___x_527_; 
v_openTicks_524_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openTicks_524_);
v_content_525_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_content_525_);
v_closeTicks_526_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeTicks_526_);
lean_dec_ref_known(v_t_522_, 3);
v___x_527_ = lean_apply_3(v_k_523_, v_openTicks_524_, v_content_525_, v_closeTicks_526_);
return v___x_527_;
}
case 2:
{
lean_object* v_openDelim_528_; lean_object* v_content_529_; lean_object* v_closeDelim_530_; lean_object* v___x_531_; 
v_openDelim_528_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openDelim_528_);
v_content_529_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_content_529_);
v_closeDelim_530_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeDelim_530_);
lean_dec_ref_known(v_t_522_, 3);
v___x_531_ = lean_apply_3(v_k_523_, v_openDelim_528_, v_content_529_, v_closeDelim_530_);
return v___x_531_;
}
case 3:
{
lean_object* v_openDelim_532_; lean_object* v_content_533_; lean_object* v_closeDelim_534_; lean_object* v___x_535_; 
v_openDelim_532_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openDelim_532_);
v_content_533_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_content_533_);
v_closeDelim_534_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeDelim_534_);
lean_dec_ref_known(v_t_522_, 3);
v___x_535_ = lean_apply_3(v_k_523_, v_openDelim_532_, v_content_533_, v_closeDelim_534_);
return v___x_535_;
}
case 4:
{
lean_object* v_openBracket_536_; lean_object* v_text_537_; lean_object* v_closeBracket_538_; lean_object* v_target_539_; lean_object* v___x_540_; 
v_openBracket_536_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openBracket_536_);
v_text_537_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_text_537_);
v_closeBracket_538_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeBracket_538_);
v_target_539_ = lean_ctor_get(v_t_522_, 3);
lean_inc_ref(v_target_539_);
lean_dec_ref_known(v_t_522_, 4);
v___x_540_ = lean_apply_4(v_k_523_, v_openBracket_536_, v_text_537_, v_closeBracket_538_, v_target_539_);
return v___x_540_;
}
case 5:
{
lean_object* v_bang_541_; lean_object* v_openBracket_542_; lean_object* v_alt_543_; lean_object* v_closeBracket_544_; lean_object* v_target_545_; lean_object* v___x_546_; 
v_bang_541_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_bang_541_);
v_openBracket_542_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_openBracket_542_);
v_alt_543_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_alt_543_);
v_closeBracket_544_ = lean_ctor_get(v_t_522_, 3);
lean_inc_ref(v_closeBracket_544_);
v_target_545_ = lean_ctor_get(v_t_522_, 4);
lean_inc_ref(v_target_545_);
lean_dec_ref_known(v_t_522_, 5);
v___x_546_ = lean_apply_5(v_k_523_, v_bang_541_, v_openBracket_542_, v_alt_543_, v_closeBracket_544_, v_target_545_);
return v___x_546_;
}
case 6:
{
lean_object* v_marker_547_; lean_object* v_newline_548_; lean_object* v___x_549_; 
v_marker_547_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_marker_547_);
v_newline_548_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_newline_548_);
lean_dec_ref_known(v_t_522_, 2);
v___x_549_ = lean_apply_2(v_k_523_, v_marker_547_, v_newline_548_);
return v___x_549_;
}
case 7:
{
lean_object* v_openAngle_550_; lean_object* v_url_551_; lean_object* v_closeAngle_552_; uint8_t v_isEmail_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v_openAngle_550_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openAngle_550_);
v_url_551_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_url_551_);
v_closeAngle_552_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeAngle_552_);
v_isEmail_553_ = lean_ctor_get_uint8(v_t_522_, sizeof(void*)*3);
lean_dec_ref_known(v_t_522_, 3);
v___x_554_ = lean_box(v_isEmail_553_);
v___x_555_ = lean_apply_4(v_k_523_, v_openAngle_550_, v_url_551_, v_closeAngle_552_, v___x_554_);
return v___x_555_;
}
case 8:
{
lean_object* v_openDollars_556_; lean_object* v_content_557_; lean_object* v_closeDollars_558_; uint8_t v_display_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_openDollars_556_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_openDollars_556_);
v_content_557_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_content_557_);
v_closeDollars_558_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_closeDollars_558_);
v_display_559_ = lean_ctor_get_uint8(v_t_522_, sizeof(void*)*3);
lean_dec_ref_known(v_t_522_, 3);
v___x_560_ = lean_box(v_display_559_);
v___x_561_ = lean_apply_4(v_k_523_, v_openDollars_556_, v_content_557_, v_closeDollars_558_, v___x_560_);
return v___x_561_;
}
case 11:
{
lean_object* v_backslash_562_; lean_object* v_char_563_; lean_object* v___x_564_; 
v_backslash_562_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_backslash_562_);
v_char_563_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_char_563_);
lean_dec_ref_known(v_t_522_, 2);
v___x_564_ = lean_apply_2(v_k_523_, v_backslash_562_, v_char_563_);
return v___x_564_;
}
case 12:
{
lean_object* v_range_565_; lean_object* v_value_566_; lean_object* v___x_567_; 
v_range_565_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_range_565_);
v_value_566_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_value_566_);
lean_dec_ref_known(v_t_522_, 2);
v___x_567_ = lean_apply_2(v_k_523_, v_range_565_, v_value_566_);
return v___x_567_;
}
default: 
{
lean_object* v_range_568_; lean_object* v___x_569_; 
v_range_568_ = lean_ctor_get(v_t_522_, 0);
lean_inc_ref(v_range_568_);
lean_dec_ref(v_t_522_);
v___x_569_ = lean_apply_1(v_k_523_, v_range_568_);
return v___x_569_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim(lean_object* v_s_570_, lean_object* v_motive__1_571_, lean_object* v_ctorIdx_572_, lean_object* v_t_573_, lean_object* v_h_574_, lean_object* v_k_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_573_, v_k_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_ctorElim___boxed(lean_object* v_s_577_, lean_object* v_motive__1_578_, lean_object* v_ctorIdx_579_, lean_object* v_t_580_, lean_object* v_h_581_, lean_object* v_k_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Lean_Markdown_Inline_ctorElim(v_s_577_, v_motive__1_578_, v_ctorIdx_579_, v_t_580_, v_h_581_, v_k_582_);
lean_dec(v_ctorIdx_579_);
lean_dec_ref(v_s_577_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim___redArg(lean_object* v_t_584_, lean_object* v_text_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_584_, v_text_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim(lean_object* v_s_587_, lean_object* v_motive__1_588_, lean_object* v_t_589_, lean_object* v_h_590_, lean_object* v_text_591_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_589_, v_text_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_text_elim___boxed(lean_object* v_s_593_, lean_object* v_motive__1_594_, lean_object* v_t_595_, lean_object* v_h_596_, lean_object* v_text_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_Lean_Markdown_Inline_text_elim(v_s_593_, v_motive__1_594_, v_t_595_, v_h_596_, v_text_597_);
lean_dec_ref(v_s_593_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim___redArg(lean_object* v_t_599_, lean_object* v_code_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_599_, v_code_600_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim(lean_object* v_s_602_, lean_object* v_motive__1_603_, lean_object* v_t_604_, lean_object* v_h_605_, lean_object* v_code_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_604_, v_code_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_code_elim___boxed(lean_object* v_s_608_, lean_object* v_motive__1_609_, lean_object* v_t_610_, lean_object* v_h_611_, lean_object* v_code_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Lean_Markdown_Inline_code_elim(v_s_608_, v_motive__1_609_, v_t_610_, v_h_611_, v_code_612_);
lean_dec_ref(v_s_608_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim___redArg(lean_object* v_t_614_, lean_object* v_italic_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_614_, v_italic_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim(lean_object* v_s_617_, lean_object* v_motive__1_618_, lean_object* v_t_619_, lean_object* v_h_620_, lean_object* v_italic_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_619_, v_italic_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_italic_elim___boxed(lean_object* v_s_623_, lean_object* v_motive__1_624_, lean_object* v_t_625_, lean_object* v_h_626_, lean_object* v_italic_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Lean_Markdown_Inline_italic_elim(v_s_623_, v_motive__1_624_, v_t_625_, v_h_626_, v_italic_627_);
lean_dec_ref(v_s_623_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim___redArg(lean_object* v_t_629_, lean_object* v_bold_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_629_, v_bold_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim(lean_object* v_s_632_, lean_object* v_motive__1_633_, lean_object* v_t_634_, lean_object* v_h_635_, lean_object* v_bold_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_634_, v_bold_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_bold_elim___boxed(lean_object* v_s_638_, lean_object* v_motive__1_639_, lean_object* v_t_640_, lean_object* v_h_641_, lean_object* v_bold_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_Lean_Markdown_Inline_bold_elim(v_s_638_, v_motive__1_639_, v_t_640_, v_h_641_, v_bold_642_);
lean_dec_ref(v_s_638_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim___redArg(lean_object* v_t_644_, lean_object* v_link_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_644_, v_link_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim(lean_object* v_s_647_, lean_object* v_motive__1_648_, lean_object* v_t_649_, lean_object* v_h_650_, lean_object* v_link_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_649_, v_link_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_link_elim___boxed(lean_object* v_s_653_, lean_object* v_motive__1_654_, lean_object* v_t_655_, lean_object* v_h_656_, lean_object* v_link_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Lean_Markdown_Inline_link_elim(v_s_653_, v_motive__1_654_, v_t_655_, v_h_656_, v_link_657_);
lean_dec_ref(v_s_653_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim___redArg(lean_object* v_t_659_, lean_object* v_image_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_659_, v_image_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim(lean_object* v_s_662_, lean_object* v_motive__1_663_, lean_object* v_t_664_, lean_object* v_h_665_, lean_object* v_image_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_664_, v_image_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_image_elim___boxed(lean_object* v_s_668_, lean_object* v_motive__1_669_, lean_object* v_t_670_, lean_object* v_h_671_, lean_object* v_image_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_Markdown_Inline_image_elim(v_s_668_, v_motive__1_669_, v_t_670_, v_h_671_, v_image_672_);
lean_dec_ref(v_s_668_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim___redArg(lean_object* v_t_674_, lean_object* v_hardBreak_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_674_, v_hardBreak_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim(lean_object* v_s_677_, lean_object* v_motive__1_678_, lean_object* v_t_679_, lean_object* v_h_680_, lean_object* v_hardBreak_681_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_679_, v_hardBreak_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_hardBreak_elim___boxed(lean_object* v_s_683_, lean_object* v_motive__1_684_, lean_object* v_t_685_, lean_object* v_h_686_, lean_object* v_hardBreak_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Lean_Markdown_Inline_hardBreak_elim(v_s_683_, v_motive__1_684_, v_t_685_, v_h_686_, v_hardBreak_687_);
lean_dec_ref(v_s_683_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim___redArg(lean_object* v_t_689_, lean_object* v_autolink_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_689_, v_autolink_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim(lean_object* v_s_692_, lean_object* v_motive__1_693_, lean_object* v_t_694_, lean_object* v_h_695_, lean_object* v_autolink_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_694_, v_autolink_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_autolink_elim___boxed(lean_object* v_s_698_, lean_object* v_motive__1_699_, lean_object* v_t_700_, lean_object* v_h_701_, lean_object* v_autolink_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Lean_Markdown_Inline_autolink_elim(v_s_698_, v_motive__1_699_, v_t_700_, v_h_701_, v_autolink_702_);
lean_dec_ref(v_s_698_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim___redArg(lean_object* v_t_704_, lean_object* v_math_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_704_, v_math_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim(lean_object* v_s_707_, lean_object* v_motive__1_708_, lean_object* v_t_709_, lean_object* v_h_710_, lean_object* v_math_711_){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_709_, v_math_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_math_elim___boxed(lean_object* v_s_713_, lean_object* v_motive__1_714_, lean_object* v_t_715_, lean_object* v_h_716_, lean_object* v_math_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Lean_Markdown_Inline_math_elim(v_s_713_, v_motive__1_714_, v_t_715_, v_h_716_, v_math_717_);
lean_dec_ref(v_s_713_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim___redArg(lean_object* v_t_719_, lean_object* v_html_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_719_, v_html_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim(lean_object* v_s_722_, lean_object* v_motive__1_723_, lean_object* v_t_724_, lean_object* v_h_725_, lean_object* v_html_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_724_, v_html_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_html_elim___boxed(lean_object* v_s_728_, lean_object* v_motive__1_729_, lean_object* v_t_730_, lean_object* v_h_731_, lean_object* v_html_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Lean_Markdown_Inline_html_elim(v_s_728_, v_motive__1_729_, v_t_730_, v_h_731_, v_html_732_);
lean_dec_ref(v_s_728_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim___redArg(lean_object* v_t_734_, lean_object* v_softBreak_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_734_, v_softBreak_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim(lean_object* v_s_737_, lean_object* v_motive__1_738_, lean_object* v_t_739_, lean_object* v_h_740_, lean_object* v_softBreak_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_739_, v_softBreak_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_softBreak_elim___boxed(lean_object* v_s_743_, lean_object* v_motive__1_744_, lean_object* v_t_745_, lean_object* v_h_746_, lean_object* v_softBreak_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Lean_Markdown_Inline_softBreak_elim(v_s_743_, v_motive__1_744_, v_t_745_, v_h_746_, v_softBreak_747_);
lean_dec_ref(v_s_743_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim___redArg(lean_object* v_t_749_, lean_object* v_escape_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_749_, v_escape_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim(lean_object* v_s_752_, lean_object* v_motive__1_753_, lean_object* v_t_754_, lean_object* v_h_755_, lean_object* v_escape_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_754_, v_escape_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_escape_elim___boxed(lean_object* v_s_758_, lean_object* v_motive__1_759_, lean_object* v_t_760_, lean_object* v_h_761_, lean_object* v_escape_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l_Lean_Markdown_Inline_escape_elim(v_s_758_, v_motive__1_759_, v_t_760_, v_h_761_, v_escape_762_);
lean_dec_ref(v_s_758_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim___redArg(lean_object* v_t_764_, lean_object* v_entity_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_764_, v_entity_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim(lean_object* v_s_767_, lean_object* v_motive__1_768_, lean_object* v_t_769_, lean_object* v_h_770_, lean_object* v_entity_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l_Lean_Markdown_Inline_ctorElim___redArg(v_t_769_, v_entity_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_entity_elim___boxed(lean_object* v_s_773_, lean_object* v_motive__1_774_, lean_object* v_t_775_, lean_object* v_h_776_, lean_object* v_entity_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Lean_Markdown_Inline_entity_elim(v_s_773_, v_motive__1_774_, v_t_775_, v_h_776_, v_entity_777_);
lean_dec_ref(v_s_773_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline_default(lean_object* v_s_779_){
_start:
{
lean_object* v_startInclusive_780_; lean_object* v_endExclusive_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_startInclusive_780_ = lean_ctor_get(v_s_779_, 1);
v_endExclusive_781_ = lean_ctor_get(v_s_779_, 2);
v___x_782_ = lean_nat_sub(v_endExclusive_781_, v_startInclusive_780_);
lean_inc(v___x_782_);
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
v___x_784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline_default___boxed(lean_object* v_s_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Lean_Markdown_instInhabitedInline_default(v_s_785_);
lean_dec_ref(v_s_785_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline(lean_object* v_a_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_Markdown_instInhabitedInline_default(v_a_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInline___boxed(lean_object* v_a_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Lean_Markdown_instInhabitedInline(v_a_789_);
lean_dec_ref(v_a_789_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent___redArg(lean_object* v_d_791_){
_start:
{
lean_object* v_angles_x3f_792_; 
v_angles_x3f_792_ = lean_ctor_get(v_d_791_, 0);
if (!lean_is_scalar(v_angles_x3f_792_))
{
lean_object* v_val_794_; lean_object* v_fst_795_; lean_object* v_snd_796_; lean_object* v___x_797_; 
lean_inc_ref(v_angles_x3f_792_);
lean_dec_ref(v_d_791_);
v_val_794_ = lean_ctor_get(v_angles_x3f_792_, 0);
lean_inc(v_val_794_);
lean_dec_ref_known(v_angles_x3f_792_, 1);
v_fst_795_ = lean_ctor_get(v_val_794_, 0);
lean_inc(v_fst_795_);
v_snd_796_ = lean_ctor_get(v_val_794_, 1);
lean_inc(v_snd_796_);
lean_dec(v_val_794_);
v___x_797_ = l_Lean_Markdown_span___redArg(v_fst_795_, v_snd_796_);
return v___x_797_;
}
else
{
lean_object* v_url_793_; 
v_url_793_ = lean_ctor_get(v_d_791_, 1);
lean_inc_ref(v_url_793_);
lean_dec_ref(v_d_791_);
return v_url_793_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent(lean_object* v_s_798_, lean_object* v_d_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l_Lean_Markdown_LinkDestination_extent___redArg(v_d_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkDestination_extent___boxed(lean_object* v_s_801_, lean_object* v_d_802_){
_start:
{
lean_object* v_res_803_; 
v_res_803_ = l_Lean_Markdown_LinkDestination_extent(v_s_801_, v_d_802_);
lean_dec_ref(v_s_801_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___redArg(lean_object* v_x_804_){
_start:
{
lean_object* v_closeBracket_806_; 
if (lean_ptr_tag(v_x_804_) == 0)
{
lean_object* v_closeParen_809_; lean_object* v_endExclusive_810_; lean_object* v___x_811_; 
v_closeParen_809_ = lean_ctor_get(v_x_804_, 2);
v_endExclusive_810_ = lean_ctor_get(v_closeParen_809_, 1);
lean_inc(v_endExclusive_810_);
v___x_811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_811_, 0, v_endExclusive_810_);
return v___x_811_;
}
else
{
lean_object* v_form_812_; 
v_form_812_ = lean_ctor_get(v_x_804_, 2);
if (lean_obj_tag(v_form_812_) == 2)
{
lean_object* v___x_813_; 
v___x_813_ = lean_box(0);
return v___x_813_;
}
else
{
lean_object* v_closeBracket_814_; 
v_closeBracket_814_ = lean_ctor_get(v_form_812_, 1);
v_closeBracket_806_ = v_closeBracket_814_;
goto v___jp_805_;
}
}
v___jp_805_:
{
lean_object* v_endExclusive_807_; lean_object* v___x_808_; 
v_endExclusive_807_ = lean_ctor_get(v_closeBracket_806_, 1);
lean_inc(v_endExclusive_807_);
v___x_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_808_, 0, v_endExclusive_807_);
return v___x_808_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___redArg___boxed(lean_object* v_x_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_Lean_Markdown_LinkTarget_stop_x3f___redArg(v_x_815_);
lean_dec_ref(v_x_815_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f(lean_object* v_s_817_, lean_object* v_x_818_){
_start:
{
lean_object* v___x_819_; 
v___x_819_ = l_Lean_Markdown_LinkTarget_stop_x3f___redArg(v_x_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_stop_x3f___boxed(lean_object* v_s_820_, lean_object* v_x_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_Lean_Markdown_LinkTarget_stop_x3f(v_s_820_, v_x_821_);
lean_dec_ref(v_x_821_);
lean_dec_ref(v_s_820_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f___redArg(lean_object* v_x_823_){
_start:
{
if (lean_ptr_tag(v_x_823_) == 0)
{
lean_object* v_destination_824_; lean_object* v___x_825_; 
v_destination_824_ = lean_ctor_get(v_x_823_, 1);
lean_inc_ref(v_destination_824_);
lean_dec_ref_known(v_x_823_, 4);
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v_destination_824_);
return v___x_825_;
}
else
{
lean_object* v_refTarget_826_; 
v_refTarget_826_ = lean_ctor_get(v_x_823_, 0);
lean_inc_ref(v_refTarget_826_);
lean_dec_ref_known(v_x_823_, 3);
if (lean_ptr_tag(v_refTarget_826_) == 0)
{
lean_object* v_definition_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_835_; 
v_definition_827_ = lean_ctor_get(v_refTarget_826_, 0);
v_isSharedCheck_835_ = !lean_is_exclusive(v_refTarget_826_);
if (v_isSharedCheck_835_ == 0)
{
v___x_829_ = v_refTarget_826_;
v_isShared_830_ = v_isSharedCheck_835_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_definition_827_);
lean_dec(v_refTarget_826_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_835_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v_destination_831_; lean_object* v___x_833_; 
v_destination_831_ = lean_ctor_get(v_definition_827_, 4);
lean_inc_ref(v_destination_831_);
lean_dec_ref(v_definition_827_);
if (v_isShared_830_ == 0)
{
lean_ctor_set_tag(v___x_829_, 1);
lean_ctor_set(v___x_829_, 0, v_destination_831_);
v___x_833_ = v___x_829_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_destination_831_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
else
{
lean_object* v___x_836_; 
lean_dec_ref_known(v_refTarget_826_, 1);
v___x_836_ = lean_box(0);
return v___x_836_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f(lean_object* v_s_837_, lean_object* v_x_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l_Lean_Markdown_LinkTarget_destinationSource_x3f___redArg(v_x_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destinationSource_x3f___boxed(lean_object* v_s_840_, lean_object* v_x_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Lean_Markdown_LinkTarget_destinationSource_x3f(v_s_840_, v_x_841_);
lean_dec_ref(v_s_840_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg(lean_object* v_x_843_){
_start:
{
if (lean_ptr_tag(v_x_843_) == 0)
{
lean_object* v_title_x3f_844_; 
v_title_x3f_844_ = lean_ctor_get(v_x_843_, 3);
lean_inc(v_title_x3f_844_);
return v_title_x3f_844_;
}
else
{
lean_object* v_refTarget_845_; 
v_refTarget_845_ = lean_ctor_get(v_x_843_, 0);
if (lean_ptr_tag(v_refTarget_845_) == 0)
{
lean_object* v_definition_846_; lean_object* v_title_x3f_847_; 
v_definition_846_ = lean_ctor_get(v_refTarget_845_, 0);
v_title_x3f_847_ = lean_ctor_get(v_definition_846_, 5);
lean_inc(v_title_x3f_847_);
return v_title_x3f_847_;
}
else
{
lean_object* v___x_848_; 
v___x_848_ = lean_box(0);
return v___x_848_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg___boxed(lean_object* v_x_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg(v_x_849_);
lean_dec_ref(v_x_849_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f(lean_object* v_s_851_, lean_object* v_x_852_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lean_Markdown_LinkTarget_titleSource_x3f___redArg(v_x_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_titleSource_x3f___boxed(lean_object* v_s_854_, lean_object* v_x_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Lean_Markdown_LinkTarget_titleSource_x3f(v_s_854_, v_x_855_);
lean_dec_ref(v_x_855_);
lean_dec_ref(v_s_854_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destination(lean_object* v_s_857_, lean_object* v_x_858_){
_start:
{
if (lean_ptr_tag(v_x_858_) == 0)
{
lean_object* v_destination_859_; lean_object* v___x_860_; 
v_destination_859_ = lean_ctor_get(v_x_858_, 1);
v___x_860_ = l_Lean_Markdown_LinkDestination_text(v_s_857_, v_destination_859_);
return v___x_860_;
}
else
{
lean_object* v_refTarget_861_; lean_object* v___x_862_; 
v_refTarget_861_ = lean_ctor_get(v_x_858_, 0);
v___x_862_ = l_Lean_Markdown_RefTarget_destination(v_s_857_, v_refTarget_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_destination___boxed(lean_object* v_s_863_, lean_object* v_x_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Markdown_LinkTarget_destination(v_s_863_, v_x_864_);
lean_dec_ref(v_x_864_);
lean_dec_ref(v_s_863_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_title_x3f(lean_object* v_s_866_, lean_object* v_x_867_){
_start:
{
if (lean_ptr_tag(v_x_867_) == 0)
{
lean_object* v_title_x3f_868_; 
v_title_x3f_868_ = lean_ctor_get(v_x_867_, 3);
lean_inc(v_title_x3f_868_);
lean_dec_ref_known(v_x_867_, 4);
if (!lean_is_scalar(v_title_x3f_868_))
{
lean_object* v_val_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_878_; 
v_val_870_ = lean_ctor_get(v_title_x3f_868_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v_title_x3f_868_);
if (v_isSharedCheck_878_ == 0)
{
v___x_872_ = v_title_x3f_868_;
v_isShared_873_ = v_isSharedCheck_878_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_val_870_);
lean_dec(v_title_x3f_868_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_878_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_874_ = l_Lean_Markdown_LinkTitle_text(v_s_866_, v_val_870_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 0, v___x_874_);
v___x_876_ = v___x_872_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_874_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
}
else
{
lean_object* v___x_869_; 
v___x_869_ = lean_box(0);
return v___x_869_;
}
}
else
{
lean_object* v_refTarget_879_; lean_object* v___x_880_; 
v_refTarget_879_ = lean_ctor_get(v_x_867_, 0);
lean_inc_ref(v_refTarget_879_);
lean_dec_ref_known(v_x_867_, 3);
v___x_880_ = l_Lean_Markdown_RefTarget_title_x3f(v_s_866_, v_refTarget_879_);
return v___x_880_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkTarget_title_x3f___boxed(lean_object* v_s_881_, lean_object* v_x_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l_Lean_Markdown_LinkTarget_title_x3f(v_s_881_, v_x_882_);
lean_dec_ref(v_s_881_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent___redArg(lean_object* v_x_884_){
_start:
{
switch(lean_ptr_tag(v_x_884_))
{
case 0:
{
lean_object* v_range_885_; 
v_range_885_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_range_885_);
lean_dec_ref_known(v_x_884_, 1);
return v_range_885_;
}
case 4:
{
lean_object* v_openBracket_886_; lean_object* v_closeBracket_887_; lean_object* v_target_888_; lean_object* v_startInclusive_889_; lean_object* v___x_890_; 
v_openBracket_886_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_openBracket_886_);
v_closeBracket_887_ = lean_ctor_get(v_x_884_, 2);
lean_inc_ref(v_closeBracket_887_);
v_target_888_ = lean_ctor_get(v_x_884_, 3);
lean_inc_ref(v_target_888_);
lean_dec_ref_known(v_x_884_, 4);
v_startInclusive_889_ = lean_ctor_get(v_openBracket_886_, 0);
lean_inc(v_startInclusive_889_);
lean_dec_ref(v_openBracket_886_);
v___x_890_ = l_Lean_Markdown_LinkTarget_stop_x3f___redArg(v_target_888_);
lean_dec_ref(v_target_888_);
if (!lean_is_scalar(v___x_890_))
{
lean_object* v_val_893_; lean_object* v___x_894_; 
lean_dec_ref(v_closeBracket_887_);
v_val_893_ = lean_ctor_get(v___x_890_, 0);
lean_inc(v_val_893_);
lean_dec_ref_known(v___x_890_, 1);
v___x_894_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_889_, v_val_893_);
return v___x_894_;
}
else
{
lean_object* v_endExclusive_891_; lean_object* v___x_892_; 
v_endExclusive_891_ = lean_ctor_get(v_closeBracket_887_, 1);
lean_inc(v_endExclusive_891_);
lean_dec_ref(v_closeBracket_887_);
v___x_892_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_889_, v_endExclusive_891_);
return v___x_892_;
}
}
case 5:
{
lean_object* v_bang_895_; lean_object* v_closeBracket_896_; lean_object* v_target_897_; lean_object* v_startInclusive_898_; lean_object* v___x_899_; 
v_bang_895_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_bang_895_);
v_closeBracket_896_ = lean_ctor_get(v_x_884_, 3);
lean_inc_ref(v_closeBracket_896_);
v_target_897_ = lean_ctor_get(v_x_884_, 4);
lean_inc_ref(v_target_897_);
lean_dec_ref_known(v_x_884_, 5);
v_startInclusive_898_ = lean_ctor_get(v_bang_895_, 0);
lean_inc(v_startInclusive_898_);
lean_dec_ref(v_bang_895_);
v___x_899_ = l_Lean_Markdown_LinkTarget_stop_x3f___redArg(v_target_897_);
lean_dec_ref(v_target_897_);
if (!lean_is_scalar(v___x_899_))
{
lean_object* v_val_902_; lean_object* v___x_903_; 
lean_dec_ref(v_closeBracket_896_);
v_val_902_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___x_899_, 1);
v___x_903_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_898_, v_val_902_);
return v___x_903_;
}
else
{
lean_object* v_endExclusive_900_; lean_object* v___x_901_; 
v_endExclusive_900_ = lean_ctor_get(v_closeBracket_896_, 1);
lean_inc(v_endExclusive_900_);
lean_dec_ref(v_closeBracket_896_);
v___x_901_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_898_, v_endExclusive_900_);
return v___x_901_;
}
}
case 6:
{
lean_object* v_marker_904_; lean_object* v_newline_905_; lean_object* v___x_906_; 
v_marker_904_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_marker_904_);
v_newline_905_ = lean_ctor_get(v_x_884_, 1);
lean_inc_ref(v_newline_905_);
lean_dec_ref_known(v_x_884_, 2);
v___x_906_ = l_Lean_Markdown_span___redArg(v_marker_904_, v_newline_905_);
return v___x_906_;
}
case 9:
{
lean_object* v_lines_907_; lean_object* v___x_908_; 
v_lines_907_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_lines_907_);
lean_dec_ref_known(v_x_884_, 1);
v___x_908_ = l_Lean_Markdown_Lines_extent___redArg(v_lines_907_);
lean_dec_ref(v_lines_907_);
return v___x_908_;
}
case 10:
{
lean_object* v_range_909_; 
v_range_909_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_range_909_);
lean_dec_ref_known(v_x_884_, 1);
return v_range_909_;
}
case 11:
{
lean_object* v_backslash_910_; lean_object* v_char_911_; lean_object* v___x_912_; 
v_backslash_910_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_backslash_910_);
v_char_911_ = lean_ctor_get(v_x_884_, 1);
lean_inc_ref(v_char_911_);
lean_dec_ref_known(v_x_884_, 2);
v___x_912_ = l_Lean_Markdown_span___redArg(v_backslash_910_, v_char_911_);
return v___x_912_;
}
case 12:
{
lean_object* v_range_913_; 
v_range_913_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_range_913_);
lean_dec_ref_known(v_x_884_, 2);
return v_range_913_;
}
default: 
{
lean_object* v_openTicks_914_; lean_object* v_closeTicks_915_; lean_object* v___x_916_; 
v_openTicks_914_ = lean_ctor_get(v_x_884_, 0);
lean_inc_ref(v_openTicks_914_);
v_closeTicks_915_ = lean_ctor_get(v_x_884_, 2);
lean_inc_ref(v_closeTicks_915_);
lean_dec_ref(v_x_884_);
v___x_916_ = l_Lean_Markdown_span___redArg(v_openTicks_914_, v_closeTicks_915_);
return v___x_916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent(lean_object* v_s_917_, lean_object* v_x_918_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Lean_Markdown_Inline_extent___redArg(v_x_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extent___boxed(lean_object* v_s_920_, lean_object* v_x_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Lean_Markdown_Inline_extent(v_s_920_, v_x_921_);
lean_dec_ref(v_s_920_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___redArg(lean_object* v_inlines_923_){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; uint8_t v___x_926_; 
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = lean_array_get_size(v_inlines_923_);
v___x_926_ = lean_nat_dec_lt(v___x_924_, v___x_925_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; 
v___x_927_ = lean_box(0);
return v___x_927_;
}
else
{
lean_object* v___x_928_; lean_object* v___x_929_; uint8_t v___x_930_; 
v___x_928_ = lean_unsigned_to_nat(1u);
v___x_929_ = lean_nat_sub(v___x_925_, v___x_928_);
v___x_930_ = lean_nat_dec_lt(v___x_929_, v___x_925_);
if (v___x_930_ == 0)
{
lean_object* v___x_931_; 
lean_dec(v___x_929_);
v___x_931_ = lean_box(0);
return v___x_931_;
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_932_ = lean_array_fget_borrowed(v_inlines_923_, v___x_924_);
v___x_933_ = lean_array_fget_borrowed(v_inlines_923_, v___x_929_);
lean_dec(v___x_929_);
lean_inc(v___x_932_);
v___x_934_ = l_Lean_Markdown_Inline_extent___redArg(v___x_932_);
lean_inc(v___x_933_);
v___x_935_ = l_Lean_Markdown_Inline_extent___redArg(v___x_933_);
v___x_936_ = l_Lean_Markdown_span___redArg(v___x_934_, v___x_935_);
v___x_937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
return v___x_937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___redArg___boxed(lean_object* v_inlines_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_Lean_Markdown_Inline_extentOf_x3f___redArg(v_inlines_938_);
lean_dec_ref(v_inlines_938_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f(lean_object* v_s_940_, lean_object* v_inlines_941_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_Markdown_Inline_extentOf_x3f___redArg(v_inlines_941_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_extentOf_x3f___boxed(lean_object* v_s_943_, lean_object* v_inlines_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_Lean_Markdown_Inline_extentOf_x3f(v_s_943_, v_inlines_944_);
lean_dec_ref(v_inlines_944_);
lean_dec_ref(v_s_943_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Inline_0__Lean_Markdown_Inline_plainText_go(lean_object* v_s_946_, lean_object* v_a_947_){
_start:
{
switch(lean_ptr_tag(v_a_947_))
{
case 0:
{
lean_object* v_range_948_; lean_object* v_startInclusive_949_; lean_object* v_endExclusive_950_; lean_object* v_str_951_; lean_object* v_startInclusive_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v_range_948_ = lean_ctor_get(v_a_947_, 0);
lean_inc_ref(v_range_948_);
lean_dec_ref_known(v_a_947_, 1);
v_startInclusive_949_ = lean_ctor_get(v_range_948_, 0);
lean_inc(v_startInclusive_949_);
v_endExclusive_950_ = lean_ctor_get(v_range_948_, 1);
lean_inc(v_endExclusive_950_);
lean_dec_ref(v_range_948_);
v_str_951_ = lean_ctor_get(v_s_946_, 0);
lean_inc_ref(v_str_951_);
v_startInclusive_952_ = lean_ctor_get(v_s_946_, 1);
lean_inc(v_startInclusive_952_);
lean_dec_ref(v_s_946_);
v___x_953_ = lean_nat_add(v_startInclusive_952_, v_startInclusive_949_);
lean_dec(v_startInclusive_949_);
v___x_954_ = lean_nat_add(v_startInclusive_952_, v_endExclusive_950_);
lean_dec(v_endExclusive_950_);
lean_dec(v_startInclusive_952_);
v___x_955_ = lean_string_utf8_extract_fast(v_str_951_, v___x_953_, v___x_954_);
lean_dec(v___x_954_);
lean_dec(v___x_953_);
lean_dec_ref(v_str_951_);
return v___x_955_;
}
case 1:
{
lean_object* v_content_956_; lean_object* v___x_957_; 
v_content_956_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_content_956_);
lean_dec_ref_known(v_a_947_, 3);
v___x_957_ = l_Lean_Markdown_InlineCodeContent_text(v_s_946_, v_content_956_);
lean_dec_ref(v_s_946_);
return v___x_957_;
}
case 2:
{
lean_object* v_content_958_; lean_object* v___x_959_; 
v_content_958_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_content_958_);
lean_dec_ref_known(v_a_947_, 3);
v___x_959_ = l_Lean_Markdown_Inline_plainText(v_s_946_, v_content_958_);
lean_dec_ref(v_content_958_);
return v___x_959_;
}
case 3:
{
lean_object* v_content_960_; lean_object* v___x_961_; 
v_content_960_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_content_960_);
lean_dec_ref_known(v_a_947_, 3);
v___x_961_ = l_Lean_Markdown_Inline_plainText(v_s_946_, v_content_960_);
lean_dec_ref(v_content_960_);
return v___x_961_;
}
case 4:
{
lean_object* v_text_962_; lean_object* v___x_963_; 
v_text_962_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_text_962_);
lean_dec_ref_known(v_a_947_, 4);
v___x_963_ = l_Lean_Markdown_Inline_plainText(v_s_946_, v_text_962_);
lean_dec_ref(v_text_962_);
return v___x_963_;
}
case 5:
{
lean_object* v_alt_964_; lean_object* v___x_965_; 
v_alt_964_ = lean_ctor_get(v_a_947_, 2);
lean_inc_ref(v_alt_964_);
lean_dec_ref_known(v_a_947_, 5);
v___x_965_ = l_Lean_Markdown_Inline_plainText(v_s_946_, v_alt_964_);
lean_dec_ref(v_alt_964_);
return v___x_965_;
}
case 7:
{
lean_object* v_url_966_; lean_object* v_startInclusive_967_; lean_object* v_endExclusive_968_; lean_object* v_str_969_; lean_object* v_startInclusive_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_url_966_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_url_966_);
lean_dec_ref_known(v_a_947_, 3);
v_startInclusive_967_ = lean_ctor_get(v_url_966_, 0);
lean_inc(v_startInclusive_967_);
v_endExclusive_968_ = lean_ctor_get(v_url_966_, 1);
lean_inc(v_endExclusive_968_);
lean_dec_ref(v_url_966_);
v_str_969_ = lean_ctor_get(v_s_946_, 0);
lean_inc_ref(v_str_969_);
v_startInclusive_970_ = lean_ctor_get(v_s_946_, 1);
lean_inc(v_startInclusive_970_);
lean_dec_ref(v_s_946_);
v___x_971_ = lean_nat_add(v_startInclusive_970_, v_startInclusive_967_);
lean_dec(v_startInclusive_967_);
v___x_972_ = lean_nat_add(v_startInclusive_970_, v_endExclusive_968_);
lean_dec(v_endExclusive_968_);
lean_dec(v_startInclusive_970_);
v___x_973_ = lean_string_utf8_extract_fast(v_str_969_, v___x_971_, v___x_972_);
lean_dec(v___x_972_);
lean_dec(v___x_971_);
lean_dec_ref(v_str_969_);
return v___x_973_;
}
case 8:
{
lean_object* v_content_974_; lean_object* v___x_975_; 
v_content_974_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_content_974_);
lean_dec_ref_known(v_a_947_, 3);
v___x_975_ = l_Lean_Markdown_MathContent_text(v_s_946_, v_content_974_);
return v___x_975_;
}
case 9:
{
lean_object* v___x_976_; 
lean_dec_ref_known(v_a_947_, 1);
lean_dec_ref(v_s_946_);
v___x_976_ = ((lean_object*)(l_Lean_Markdown_instInhabitedExternalRef_default___closed__0));
return v___x_976_;
}
case 11:
{
lean_object* v_char_977_; lean_object* v_startInclusive_978_; lean_object* v_endExclusive_979_; lean_object* v_str_980_; lean_object* v_startInclusive_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v_char_977_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_char_977_);
lean_dec_ref_known(v_a_947_, 2);
v_startInclusive_978_ = lean_ctor_get(v_char_977_, 0);
lean_inc(v_startInclusive_978_);
v_endExclusive_979_ = lean_ctor_get(v_char_977_, 1);
lean_inc(v_endExclusive_979_);
lean_dec_ref(v_char_977_);
v_str_980_ = lean_ctor_get(v_s_946_, 0);
lean_inc_ref(v_str_980_);
v_startInclusive_981_ = lean_ctor_get(v_s_946_, 1);
lean_inc(v_startInclusive_981_);
lean_dec_ref(v_s_946_);
v___x_982_ = lean_nat_add(v_startInclusive_981_, v_startInclusive_978_);
lean_dec(v_startInclusive_978_);
v___x_983_ = lean_nat_add(v_startInclusive_981_, v_endExclusive_979_);
lean_dec(v_endExclusive_979_);
lean_dec(v_startInclusive_981_);
v___x_984_ = lean_string_utf8_extract_fast(v_str_980_, v___x_982_, v___x_983_);
lean_dec(v___x_983_);
lean_dec(v___x_982_);
lean_dec_ref(v_str_980_);
return v___x_984_;
}
case 12:
{
lean_object* v_value_985_; 
lean_dec_ref(v_s_946_);
v_value_985_ = lean_ctor_get(v_a_947_, 1);
lean_inc_ref(v_value_985_);
lean_dec_ref_known(v_a_947_, 2);
return v_value_985_;
}
default: 
{
lean_object* v___x_986_; 
lean_dec_ref(v_a_947_);
lean_dec_ref(v_s_946_);
v___x_986_ = ((lean_object*)(l_Lean_Markdown_LinkTitle_text___closed__0));
return v___x_986_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1(lean_object* v_s_987_, lean_object* v_as_988_, size_t v_i_989_, size_t v_stop_990_, lean_object* v_b_991_){
_start:
{
uint8_t v___x_992_; 
v___x_992_ = lean_usize_dec_eq(v_i_989_, v_stop_990_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; size_t v___x_996_; size_t v___x_997_; 
v___x_993_ = lean_array_uget_borrowed(v_as_988_, v_i_989_);
lean_inc(v___x_993_);
lean_inc_ref(v_s_987_);
v___x_994_ = l___private_Lean_Data_Markdown_Inline_0__Lean_Markdown_Inline_plainText_go(v_s_987_, v___x_993_);
v___x_995_ = lean_string_append(v_b_991_, v___x_994_);
lean_dec_ref(v___x_994_);
v___x_996_ = ((size_t)1ULL);
v___x_997_ = lean_usize_add(v_i_989_, v___x_996_);
v_i_989_ = v___x_997_;
v_b_991_ = v___x_995_;
goto _start;
}
else
{
lean_dec_ref(v_s_987_);
return v_b_991_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_plainText(lean_object* v_s_999_, lean_object* v_inlines_1000_){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1001_ = ((lean_object*)(l_Lean_Markdown_instInhabitedExternalRef_default___closed__0));
v___x_1002_ = lean_unsigned_to_nat(0u);
v___x_1003_ = lean_array_get_size(v_inlines_1000_);
v___x_1004_ = lean_nat_dec_lt(v___x_1002_, v___x_1003_);
if (v___x_1004_ == 0)
{
lean_dec_ref(v_s_999_);
return v___x_1001_;
}
else
{
size_t v___x_1005_; size_t v___x_1006_; lean_object* v___x_1007_; 
v___x_1005_ = ((size_t)0ULL);
v___x_1006_ = lean_usize_of_nat(v___x_1003_);
v___x_1007_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1(v_s_999_, v_inlines_1000_, v___x_1005_, v___x_1006_, v___x_1001_);
return v___x_1007_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Inline_plainText___boxed(lean_object* v_s_1008_, lean_object* v_inlines_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Lean_Markdown_Inline_plainText(v_s_1008_, v_inlines_1009_);
lean_dec_ref(v_inlines_1009_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1___boxed(lean_object* v_s_1011_, lean_object* v_as_1012_, lean_object* v_i_1013_, lean_object* v_stop_1014_, lean_object* v_b_1015_){
_start:
{
size_t v_i_boxed_1016_; size_t v_stop_boxed_1017_; lean_object* v_res_1018_; 
v_i_boxed_1016_ = lean_unbox_usize(v_i_1013_);
lean_dec(v_i_1013_);
v_stop_boxed_1017_ = lean_unbox_usize(v_stop_1014_);
lean_dec(v_stop_1014_);
v_res_1018_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Markdown_Inline_plainText_spec__1(v_s_1011_, v_as_1012_, v_i_boxed_1016_, v_stop_boxed_1017_, v_b_1015_);
lean_dec_ref(v_as_1012_);
return v_res_1018_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_instBEqLinkLabel_beq(lean_object* v_x_1019_, lean_object* v_x_1020_){
_start:
{
uint8_t v___x_1021_; 
v___x_1021_ = lean_string_dec_eq(v_x_1019_, v_x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instBEqLinkLabel_beq___boxed(lean_object* v_x_1022_, lean_object* v_x_1023_){
_start:
{
uint8_t v_res_1024_; lean_object* v_r_1025_; 
v_res_1024_ = l_Lean_Markdown_instBEqLinkLabel_beq(v_x_1022_, v_x_1023_);
lean_dec_ref(v_x_1023_);
lean_dec_ref(v_x_1022_);
v_r_1025_ = lean_box(v_res_1024_);
return v_r_1025_;
}
}
LEAN_EXPORT uint64_t l_Lean_Markdown_instHashableLinkLabel_hash(lean_object* v_t_1028_){
_start:
{
uint64_t v___x_1029_; 
v___x_1029_ = lean_string_hash(v_t_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instHashableLinkLabel_hash___boxed(lean_object* v_t_1030_){
_start:
{
uint64_t v_res_1031_; lean_object* v_r_1032_; 
v_res_1031_ = l_Lean_Markdown_instHashableLinkLabel_hash(v_t_1030_);
lean_dec_ref(v_t_1030_);
v_r_1032_ = lean_box_uint64(v_res_1031_);
return v_r_1032_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Markdown_instReprLinkLabel_repr_spec__0(lean_object* v_a_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = lean_nat_to_int(v_a_1035_);
return v___x_1036_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = lean_unsigned_to_nat(8u);
v___x_1051_ = lean_nat_to_int(v___x_1050_);
return v___x_1051_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = ((lean_object*)(l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__0));
v___x_1054_ = lean_string_length(v___x_1053_);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = lean_obj_once(&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9, &l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9_once, _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__9);
v___x_1056_ = lean_nat_to_int(v___x_1055_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr___redArg(lean_object* v_x_1061_){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1062_ = ((lean_object*)(l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__6));
v___x_1063_ = lean_obj_once(&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7, &l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7_once, _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__7);
v___x_1064_ = l_String_quote(v_x_1061_);
v___x_1065_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
v___x_1066_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1063_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v___x_1067_ = 0;
v___x_1068_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set_uint8(v___x_1068_, sizeof(void*)*1, v___x_1067_);
v___x_1069_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1062_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v___x_1070_ = lean_obj_once(&l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10, &l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10_once, _init_l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__10);
v___x_1071_ = ((lean_object*)(l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__11));
v___x_1072_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
lean_ctor_set(v___x_1072_, 1, v___x_1069_);
v___x_1073_ = ((lean_object*)(l_Lean_Markdown_instReprLinkLabel_repr___redArg___closed__12));
v___x_1074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1070_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1, v___x_1067_);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr(lean_object* v_x_1077_, lean_object* v_prec_1078_){
_start:
{
lean_object* v___x_1079_; 
v___x_1079_ = l_Lean_Markdown_instReprLinkLabel_repr___redArg(v_x_1077_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instReprLinkLabel_repr___boxed(lean_object* v_x_1080_, lean_object* v_prec_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Lean_Markdown_instReprLinkLabel_repr(v_x_1080_, v_prec_1081_);
lean_dec(v_prec_1081_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0(uint32_t v___x_1085_, uint8_t v_sawWs_1086_, uint8_t v___x_1087_, lean_object* v_____r_1088_, lean_object* v_out_1089_){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1090_ = l_Lean_Markdown_pushCaseFolded(v_out_1089_, v___x_1085_);
v___x_1091_ = lean_box(v_sawWs_1086_);
v___x_1092_ = lean_box(v___x_1087_);
v___x_1093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1093_, 0, v___x_1091_);
lean_ctor_set(v___x_1093_, 1, v___x_1092_);
v___x_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1090_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0___boxed(lean_object* v___x_1096_, lean_object* v_sawWs_1097_, lean_object* v___x_1098_, lean_object* v_____r_1099_, lean_object* v_out_1100_){
_start:
{
uint32_t v___x_1396__boxed_1101_; uint8_t v_sawWs_boxed_1102_; uint8_t v___x_1397__boxed_1103_; lean_object* v_res_1104_; 
v___x_1396__boxed_1101_ = lean_unbox_uint32(v___x_1096_);
lean_dec(v___x_1096_);
v_sawWs_boxed_1102_ = lean_unbox(v_sawWs_1097_);
v___x_1397__boxed_1103_ = lean_unbox(v___x_1098_);
v_res_1104_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0(v___x_1396__boxed_1101_, v_sawWs_boxed_1102_, v___x_1397__boxed_1103_, v_____r_1099_, v_out_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg(lean_object* v___x_1105_, lean_object* v___x_1106_, lean_object* v___x_1107_, lean_object* v_a_1108_, lean_object* v_b_1109_){
_start:
{
lean_object* v___x_1110_; uint8_t v_decide_1111_; 
v___x_1110_ = lean_nat_sub(v___x_1105_, v___x_1106_);
v_decide_1111_ = lean_nat_dec_eq(v_a_1108_, v___x_1110_);
lean_dec(v___x_1110_);
if (v_decide_1111_ == 0)
{
lean_object* v_snd_1112_; lean_object* v_fst_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1159_; 
v_snd_1112_ = lean_ctor_get(v_b_1109_, 1);
v_fst_1113_ = lean_ctor_get(v_b_1109_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_b_1109_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1115_ = v_b_1109_;
v_isShared_1116_ = v_isSharedCheck_1159_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_snd_1112_);
lean_inc(v_fst_1113_);
lean_dec(v_b_1109_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1159_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v_fst_1117_; lean_object* v_snd_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1158_; 
v_fst_1117_ = lean_ctor_get(v_snd_1112_, 0);
v_snd_1118_ = lean_ctor_get(v_snd_1112_, 1);
v_isSharedCheck_1158_ = !lean_is_exclusive(v_snd_1112_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1120_ = v_snd_1112_;
v_isShared_1121_ = v_isSharedCheck_1158_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_snd_1118_);
lean_inc(v_fst_1117_);
lean_dec(v_snd_1112_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1158_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___y_1136_; uint32_t v___x_1140_; uint32_t v___x_1141_; uint8_t v___x_1142_; 
v___x_1122_ = lean_nat_add(v___x_1106_, v_a_1108_);
lean_dec(v_a_1108_);
v___x_1123_ = lean_string_utf8_next_fast(v___x_1107_, v___x_1122_);
v___x_1124_ = lean_nat_sub(v___x_1123_, v___x_1106_);
v___x_1140_ = lean_string_utf8_get_fast(v___x_1107_, v___x_1122_);
lean_dec(v___x_1122_);
v___x_1141_ = 32;
v___x_1142_ = lean_uint32_dec_eq(v___x_1140_, v___x_1141_);
if (v___x_1142_ == 0)
{
uint32_t v___x_1143_; uint8_t v___x_1144_; 
v___x_1143_ = 9;
v___x_1144_ = lean_uint32_dec_eq(v___x_1140_, v___x_1143_);
if (v___x_1144_ == 0)
{
uint32_t v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = 13;
v___x_1146_ = lean_uint32_dec_eq(v___x_1140_, v___x_1145_);
if (v___x_1146_ == 0)
{
uint32_t v___x_1147_; uint8_t v_sawWs_1148_; 
v___x_1147_ = 10;
v_sawWs_1148_ = lean_uint32_dec_eq(v___x_1140_, v___x_1147_);
if (v_sawWs_1148_ == 0)
{
uint8_t v___x_1149_; uint8_t v___x_1153_; 
lean_del_object(v___x_1120_);
lean_del_object(v___x_1115_);
v___x_1149_ = 1;
v___x_1153_ = lean_unbox(v_snd_1118_);
lean_dec(v_snd_1118_);
if (v___x_1153_ == 0)
{
lean_dec(v_fst_1117_);
goto v___jp_1150_;
}
else
{
uint8_t v___x_1154_; 
v___x_1154_ = lean_unbox(v_fst_1117_);
lean_dec(v_fst_1117_);
if (v___x_1154_ == 0)
{
goto v___jp_1150_;
}
else
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1155_ = lean_string_push(v_fst_1113_, v___x_1141_);
v___x_1156_ = lean_box(0);
v___x_1157_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0(v___x_1140_, v_sawWs_1148_, v___x_1149_, v___x_1156_, v___x_1155_);
v___y_1136_ = v___x_1157_;
goto v___jp_1135_;
}
}
v___jp_1150_:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = lean_box(0);
v___x_1152_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___lam__0(v___x_1140_, v_sawWs_1148_, v___x_1149_, v___x_1151_, v_fst_1113_);
v___y_1136_ = v___x_1152_;
goto v___jp_1135_;
}
}
else
{
lean_dec(v_fst_1117_);
goto v___jp_1125_;
}
}
else
{
lean_dec(v_fst_1117_);
goto v___jp_1125_;
}
}
else
{
lean_dec(v_fst_1117_);
goto v___jp_1125_;
}
}
else
{
lean_dec(v_fst_1117_);
goto v___jp_1125_;
}
v___jp_1125_:
{
uint8_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1126_ = 1;
v___x_1127_ = lean_box(v___x_1126_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 0, v___x_1127_);
v___x_1129_ = v___x_1120_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_snd_1118_);
v___x_1129_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1131_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v___x_1129_);
v___x_1131_ = v___x_1115_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_fst_1113_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
v_a_1108_ = v___x_1124_;
v_b_1109_ = v___x_1131_;
goto _start;
}
}
}
v___jp_1135_:
{
if (lean_ptr_tag(v___y_1136_) == 0)
{
lean_object* v_a_1137_; 
lean_dec(v___x_1124_);
v_a_1137_ = lean_ctor_get(v___y_1136_, 0);
lean_inc(v_a_1137_);
lean_dec_ref_known(v___y_1136_, 1);
return v_a_1137_;
}
else
{
lean_object* v_a_1138_; 
v_a_1138_ = lean_ctor_get(v___y_1136_, 0);
lean_inc(v_a_1138_);
lean_dec_ref_known(v___y_1136_, 1);
v_a_1108_ = v___x_1124_;
v_b_1109_ = v_a_1138_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_1108_);
return v_b_1109_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg___boxed(lean_object* v___x_1160_, lean_object* v___x_1161_, lean_object* v___x_1162_, lean_object* v_a_1163_, lean_object* v_b_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg(v___x_1160_, v___x_1161_, v___x_1162_, v_a_1163_, v_b_1164_);
lean_dec_ref(v___x_1162_);
lean_dec(v___x_1161_);
lean_dec(v___x_1160_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1(lean_object* v_s_1166_, lean_object* v_as_1167_, size_t v_sz_1168_, size_t v_i_1169_, lean_object* v_b_1170_){
_start:
{
uint8_t v___x_1171_; 
v___x_1171_ = lean_usize_dec_lt(v_i_1169_, v_sz_1168_);
if (v___x_1171_ == 0)
{
return v_b_1170_;
}
else
{
lean_object* v_snd_1172_; lean_object* v_fst_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1220_; 
v_snd_1172_ = lean_ctor_get(v_b_1170_, 1);
v_fst_1173_ = lean_ctor_get(v_b_1170_, 0);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_b_1170_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1175_ = v_b_1170_;
v_isShared_1176_ = v_isSharedCheck_1220_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_snd_1172_);
lean_inc(v_fst_1173_);
lean_dec(v_b_1170_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1220_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v_fst_1177_; lean_object* v_snd_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1219_; 
v_fst_1177_ = lean_ctor_get(v_snd_1172_, 0);
v_snd_1178_ = lean_ctor_get(v_snd_1172_, 1);
v_isSharedCheck_1219_ = !lean_is_exclusive(v_snd_1172_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1180_ = v_snd_1172_;
v_isShared_1181_ = v_isSharedCheck_1219_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_snd_1178_);
lean_inc(v_fst_1177_);
lean_dec(v_snd_1172_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1219_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_a_1182_; lean_object* v_startInclusive_1183_; lean_object* v_endExclusive_1184_; lean_object* v_str_1185_; lean_object* v_startInclusive_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1190_; 
v_a_1182_ = lean_array_uget_borrowed(v_as_1167_, v_i_1169_);
v_startInclusive_1183_ = lean_ctor_get(v_a_1182_, 0);
v_endExclusive_1184_ = lean_ctor_get(v_a_1182_, 1);
v_str_1185_ = lean_ctor_get(v_s_1166_, 0);
v_startInclusive_1186_ = lean_ctor_get(v_s_1166_, 1);
v___x_1187_ = lean_nat_add(v_startInclusive_1186_, v_startInclusive_1183_);
v___x_1188_ = lean_nat_add(v_startInclusive_1186_, v_endExclusive_1184_);
if (v_isShared_1181_ == 0)
{
v___x_1190_ = v___x_1180_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_fst_1177_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_snd_1178_);
v___x_1190_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1192_; 
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 1, v___x_1190_);
v___x_1192_ = v___x_1175_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_fst_1173_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v___x_1190_);
v___x_1192_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v_snd_1195_; lean_object* v_fst_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1216_; 
v___x_1193_ = lean_unsigned_to_nat(0u);
v___x_1194_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg(v___x_1188_, v___x_1187_, v_str_1185_, v___x_1193_, v___x_1192_);
lean_dec(v___x_1187_);
lean_dec(v___x_1188_);
v_snd_1195_ = lean_ctor_get(v___x_1194_, 1);
v_fst_1196_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1198_ = v___x_1194_;
v_isShared_1199_ = v_isSharedCheck_1216_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_snd_1195_);
lean_inc(v_fst_1196_);
lean_dec(v___x_1194_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1216_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v_snd_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1214_; 
v_snd_1200_ = lean_ctor_get(v_snd_1195_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_snd_1195_);
if (v_isSharedCheck_1214_ == 0)
{
lean_object* v_unused_1215_; 
v_unused_1215_ = lean_ctor_get(v_snd_1195_, 0);
lean_dec(v_unused_1215_);
v___x_1202_ = v_snd_1195_;
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_snd_1200_);
lean_dec(v_snd_1195_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1206_; 
v___x_1204_ = lean_box(v___x_1171_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 0, v___x_1204_);
v___x_1206_ = v___x_1202_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v_snd_1200_);
v___x_1206_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 1, v___x_1206_);
v___x_1208_ = v___x_1198_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_fst_1196_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v___x_1206_);
v___x_1208_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
size_t v___x_1209_; size_t v___x_1210_; 
v___x_1209_ = ((size_t)1ULL);
v___x_1210_ = lean_usize_add(v_i_1169_, v___x_1209_);
v_i_1169_ = v___x_1210_;
v_b_1170_ = v___x_1208_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1___boxed(lean_object* v_s_1221_, lean_object* v_as_1222_, lean_object* v_sz_1223_, lean_object* v_i_1224_, lean_object* v_b_1225_){
_start:
{
size_t v_sz_boxed_1226_; size_t v_i_boxed_1227_; lean_object* v_res_1228_; 
v_sz_boxed_1226_ = lean_unbox_usize(v_sz_1223_);
lean_dec(v_sz_1223_);
v_i_boxed_1227_ = lean_unbox_usize(v_i_1224_);
lean_dec(v_i_1224_);
v_res_1228_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1(v_s_1221_, v_as_1222_, v_sz_boxed_1226_, v_i_boxed_1227_, v_b_1225_);
lean_dec_ref(v_as_1222_);
lean_dec_ref(v_s_1221_);
return v_res_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_normalizeLabel(lean_object* v_s_1236_, lean_object* v_lines_1237_){
_start:
{
lean_object* v___x_1238_; size_t v_sz_1239_; size_t v___x_1240_; lean_object* v___x_1241_; lean_object* v_fst_1242_; 
v___x_1238_ = ((lean_object*)(l_Lean_Markdown_normalizeLabel___closed__1));
v_sz_1239_ = lean_array_size(v_lines_1237_);
v___x_1240_ = ((size_t)0ULL);
v___x_1241_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_normalizeLabel_spec__1(v_s_1236_, v_lines_1237_, v_sz_1239_, v___x_1240_, v___x_1238_);
v_fst_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_fst_1242_);
lean_dec_ref(v___x_1241_);
return v_fst_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_normalizeLabel___boxed(lean_object* v_s_1243_, lean_object* v_lines_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Lean_Markdown_normalizeLabel(v_s_1243_, v_lines_1244_);
lean_dec_ref(v_lines_1244_);
lean_dec_ref(v_s_1243_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0(lean_object* v___x_1246_, lean_object* v___x_1247_, lean_object* v___x_1248_, lean_object* v___x_1249_, lean_object* v_inst_1250_, lean_object* v_R_1251_, lean_object* v_a_1252_, lean_object* v_b_1253_, lean_object* v_c_1254_){
_start:
{
lean_object* v___x_1255_; 
v___x_1255_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___redArg(v___x_1246_, v___x_1247_, v___x_1249_, v_a_1252_, v_b_1253_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0___boxed(lean_object* v___x_1256_, lean_object* v___x_1257_, lean_object* v___x_1258_, lean_object* v___x_1259_, lean_object* v_inst_1260_, lean_object* v_R_1261_, lean_object* v_a_1262_, lean_object* v_b_1263_, lean_object* v_c_1264_){
_start:
{
lean_object* v_res_1265_; 
v_res_1265_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_normalizeLabel_spec__0(v___x_1256_, v___x_1257_, v___x_1258_, v___x_1259_, v_inst_1260_, v_R_1261_, v_a_1262_, v_b_1263_, v_c_1264_);
lean_dec_ref(v___x_1259_);
lean_dec_ref(v___x_1258_);
lean_dec(v___x_1257_);
lean_dec(v___x_1256_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_LinkLabel_ofString(lean_object* v_label_1266_){
_start:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
v___x_1267_ = lean_unsigned_to_nat(0u);
v___x_1268_ = lean_string_utf8_byte_size(v_label_1266_);
v___x_1269_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1269_, 0, v_label_1266_);
lean_ctor_set(v___x_1269_, 1, v___x_1267_);
lean_ctor_set(v___x_1269_, 2, v___x_1268_);
v___x_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1267_);
lean_ctor_set(v___x_1270_, 1, v___x_1268_);
v___x_1271_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_1270_);
v___x_1272_ = l_Lean_Markdown_normalizeLabel(v___x_1269_, v___x_1271_);
lean_dec_ref(v___x_1271_);
lean_dec_ref_known(v___x_1269_, 3);
return v___x_1272_;
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Unicode_CaseFolding(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Text(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Lines(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Inline(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Unicode_CaseFolding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Text(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Markdown_instInhabitedExtensions_default = _init_l_Lean_Markdown_instInhabitedExtensions_default();
l_Lean_Markdown_instInhabitedExtensions = _init_l_Lean_Markdown_instInhabitedExtensions();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Inline(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap(uint8_t builtin);
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Unicode_CaseFolding(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Text(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Lines(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Inline(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Unicode_CaseFolding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Text(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Inline(builtin);
}
#ifdef __cplusplus
}
#endif
