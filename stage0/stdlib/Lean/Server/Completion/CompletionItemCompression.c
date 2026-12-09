// Lean compiler output
// Module: Lean.Server.Completion.CompletionItemCompression
// Imports: public import Lean.Data.Lsp.LanguageFeatures import Init.Omega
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\"c"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\"f"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "{\"kind\":\""};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\",\"value\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "plaintext"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "markdown"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "{\"character\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"line\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "{\"end\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"start\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ",\"replace\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "{\"insert\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ",\"newText\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ",\"tags\":["};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"data\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ",\"sortText\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__2_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ",\"textEdit\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__3 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__3_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ",\"kind\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__4 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__4_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ",\"documentation\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__5 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__5_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"detail\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__6 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__6_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "{\"label\":"};
static const lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__7 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "{\"isIncomplete\":"};
static const lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__0 = (const lean_object*)&l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__0_value;
static const lean_string_object l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ",\"items\":["};
static const lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__1 = (const lean_object*)&l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__1_value;
static const lean_string_object l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]}"};
static const lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__2 = (const lean_object*)&l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__2_value;
static const lean_string_object l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__3 = (const lean_object*)&l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__3_value;
static const lean_string_object l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__4 = (const lean_object*)&l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0(lean_object* v___x_1_, lean_object* v___x_2_, lean_object* v_it_3_, lean_object* v_acc_4_, lean_object* v_hP_5_, lean_object* v_recur_6_){
_start:
{
uint8_t v_decide_7_; 
v_decide_7_ = lean_nat_dec_eq(v_it_3_, v___x_1_);
if (v_decide_7_ == 0)
{
uint32_t v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_8_ = lean_string_utf8_get_fast(v___x_2_, v_it_3_);
v___x_9_ = lean_string_utf8_next_fast(v___x_2_, v_it_3_);
v___x_10_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_4_, v___x_8_);
v___x_11_ = lean_apply_4(v_recur_6_, v___x_9_, v___x_10_, lean_box(0), lean_box(0));
return v___x_11_;
}
else
{
lean_dec_ref(v_recur_6_);
return v_acc_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed(lean_object* v___x_12_, lean_object* v___x_13_, lean_object* v_it_14_, lean_object* v_acc_15_, lean_object* v_hP_16_, lean_object* v_recur_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0(v___x_12_, v___x_13_, v_it_14_, v_acc_15_, v_hP_16_, v_recur_17_);
lean_dec(v_it_14_);
lean_dec_ref(v___x_13_);
lean_dec(v___x_12_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2(lean_object* v___x_19_, lean_object* v_uri_20_, lean_object* v_it_21_, lean_object* v_acc_22_, lean_object* v_hP_23_, lean_object* v_recur_24_){
_start:
{
uint8_t v_decide_25_; 
v_decide_25_ = lean_nat_dec_eq(v_it_21_, v___x_19_);
if (v_decide_25_ == 0)
{
uint32_t v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_26_ = lean_string_utf8_get_fast(v_uri_20_, v_it_21_);
v___x_27_ = lean_string_utf8_next_fast(v_uri_20_, v_it_21_);
v___x_28_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_22_, v___x_26_);
v___x_29_ = lean_apply_4(v_recur_24_, v___x_27_, v___x_28_, lean_box(0), lean_box(0));
return v___x_29_;
}
else
{
lean_dec_ref(v_recur_24_);
return v_acc_22_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2___boxed(lean_object* v___x_30_, lean_object* v_uri_31_, lean_object* v_it_32_, lean_object* v_acc_33_, lean_object* v_hP_34_, lean_object* v_recur_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2(v___x_30_, v_uri_31_, v_it_32_, v_acc_33_, v_hP_34_, v_recur_35_);
lean_dec(v_it_32_);
lean_dec_ref(v_uri_31_);
lean_dec(v___x_30_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast(lean_object* v_acc_43_, lean_object* v_data_44_){
_start:
{
lean_object* v_acc_46_; lean_object* v___y_50_; lean_object* v___y_54_; lean_object* v_uri_57_; lean_object* v_pos_58_; lean_object* v_cPos_x3f_59_; lean_object* v_id_x3f_60_; lean_object* v___y_62_; lean_object* v_acc_63_; lean_object* v___y_89_; lean_object* v___x_103_; lean_object* v_acc_104_; lean_object* v___x_105_; lean_object* v_acc_106_; uint8_t v___x_107_; 
v_uri_57_ = lean_ctor_get(v_data_44_, 0);
lean_inc_ref(v_uri_57_);
v_pos_58_ = lean_ctor_get(v_data_44_, 1);
lean_inc_ref(v_pos_58_);
v_cPos_x3f_59_ = lean_ctor_get(v_data_44_, 2);
lean_inc(v_cPos_x3f_59_);
v_id_x3f_60_ = lean_ctor_get(v_data_44_, 3);
lean_inc(v_id_x3f_60_);
lean_dec_ref(v_data_44_);
v___x_103_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5));
v_acc_104_ = lean_string_append(v_acc_43_, v___x_103_);
v___x_105_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_106_ = lean_string_append(v_acc_104_, v___x_105_);
v___x_107_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_uri_57_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_string_append(v_acc_106_, v_uri_57_);
lean_dec_ref(v_uri_57_);
v___x_109_ = lean_string_append(v___x_108_, v___x_105_);
v___y_89_ = v___x_109_;
goto v___jp_88_;
}
else
{
lean_object* v___x_110_; lean_object* v___f_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_110_ = lean_string_utf8_byte_size(v_uri_57_);
v___f_111_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2___boxed), 6, 2);
lean_closure_set(v___f_111_, 0, v___x_110_);
lean_closure_set(v___f_111_, 1, v_uri_57_);
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_111_, v___x_112_, v_acc_106_, lean_box(0));
v___x_114_ = lean_string_append(v___x_113_, v___x_105_);
v___y_89_ = v___x_114_;
goto v___jp_88_;
}
v___jp_45_:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0));
v___x_48_ = lean_string_append(v_acc_46_, v___x_47_);
return v___x_48_;
}
v___jp_49_:
{
lean_object* v___x_51_; lean_object* v_acc_52_; 
v___x_51_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_52_ = lean_string_append(v___y_50_, v___x_51_);
v_acc_46_ = v_acc_52_;
goto v___jp_45_;
}
v___jp_53_:
{
lean_object* v___x_55_; lean_object* v_acc_56_; 
v___x_55_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_56_ = lean_string_append(v___y_54_, v___x_55_);
v_acc_46_ = v_acc_56_;
goto v___jp_45_;
}
v___jp_61_:
{
if (lean_obj_tag(v_id_x3f_60_) == 1)
{
lean_object* v_val_64_; lean_object* v_acc_65_; 
v_val_64_ = lean_ctor_get(v_id_x3f_60_, 0);
lean_inc(v_val_64_);
lean_dec_ref_known(v_id_x3f_60_, 1);
v_acc_65_ = lean_string_append(v_acc_63_, v___y_62_);
if (lean_obj_tag(v_val_64_) == 0)
{
lean_object* v_declName_66_; lean_object* v___x_67_; lean_object* v_acc_68_; uint8_t v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; 
v_declName_66_ = lean_ctor_get(v_val_64_, 0);
lean_inc(v_declName_66_);
lean_dec_ref_known(v_val_64_, 1);
v___x_67_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2));
v_acc_68_ = lean_string_append(v_acc_65_, v___x_67_);
v___x_69_ = 1;
v___x_70_ = l_Lean_Name_toString(v_declName_66_, v___x_69_);
v___x_71_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; 
v___x_72_ = lean_string_append(v_acc_68_, v___x_70_);
lean_dec_ref(v___x_70_);
v___y_50_ = v___x_72_;
goto v___jp_49_;
}
else
{
lean_object* v___x_73_; lean_object* v___f_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_73_ = lean_string_utf8_byte_size(v___x_70_);
v___f_74_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_74_, 0, v___x_73_);
lean_closure_set(v___f_74_, 1, v___x_70_);
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_74_, v___x_75_, v_acc_68_, lean_box(0));
v___y_50_ = v___x_76_;
goto v___jp_49_;
}
}
else
{
lean_object* v_id_77_; lean_object* v___x_78_; lean_object* v_acc_79_; uint8_t v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v_id_77_ = lean_ctor_get(v_val_64_, 0);
lean_inc(v_id_77_);
lean_dec_ref_known(v_val_64_, 1);
v___x_78_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3));
v_acc_79_ = lean_string_append(v_acc_65_, v___x_78_);
v___x_80_ = 1;
v___x_81_ = l_Lean_Name_toString(v_id_77_, v___x_80_);
v___x_82_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; 
v___x_83_ = lean_string_append(v_acc_79_, v___x_81_);
lean_dec_ref(v___x_81_);
v___y_54_ = v___x_83_;
goto v___jp_53_;
}
else
{
lean_object* v___x_84_; lean_object* v___f_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_84_ = lean_string_utf8_byte_size(v___x_81_);
v___f_85_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_85_, 0, v___x_84_);
lean_closure_set(v___f_85_, 1, v___x_81_);
v___x_86_ = lean_unsigned_to_nat(0u);
v___x_87_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_85_, v___x_86_, v_acc_79_, lean_box(0));
v___y_54_ = v___x_87_;
goto v___jp_53_;
}
}
}
else
{
lean_dec(v_id_x3f_60_);
v_acc_46_ = v_acc_63_;
goto v___jp_45_;
}
}
v___jp_88_:
{
lean_object* v_line_90_; lean_object* v_character_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v_acc_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v_acc_98_; 
v_line_90_ = lean_ctor_get(v_pos_58_, 0);
lean_inc(v_line_90_);
v_character_91_ = lean_ctor_get(v_pos_58_, 1);
lean_inc(v_character_91_);
lean_dec_ref(v_pos_58_);
v___x_92_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4));
v___x_93_ = lean_string_append(v___y_89_, v___x_92_);
v___x_94_ = l_Nat_reprFast(v_line_90_);
lean_dec(v_line_90_);
v_acc_95_ = lean_string_append(v___x_93_, v___x_94_);
lean_dec_ref(v___x_94_);
v___x_96_ = lean_string_append(v_acc_95_, v___x_92_);
v___x_97_ = l_Nat_reprFast(v_character_91_);
lean_dec(v_character_91_);
v_acc_98_ = lean_string_append(v___x_96_, v___x_97_);
lean_dec_ref(v___x_97_);
if (lean_obj_tag(v_cPos_x3f_59_) == 1)
{
lean_object* v_val_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v_acc_102_; 
v_val_99_ = lean_ctor_get(v_cPos_x3f_59_, 0);
lean_inc(v_val_99_);
lean_dec_ref_known(v_cPos_x3f_59_, 1);
v___x_100_ = lean_string_append(v_acc_98_, v___x_92_);
v___x_101_ = l_Nat_reprFast(v_val_99_);
lean_dec(v_val_99_);
v_acc_102_ = lean_string_append(v___x_100_, v___x_101_);
lean_dec_ref(v___x_101_);
v___y_62_ = v___x_92_;
v_acc_63_ = v_acc_102_;
goto v___jp_61_;
}
else
{
lean_dec(v_cPos_x3f_59_);
v___y_62_ = v___x_92_;
v_acc_63_ = v_acc_98_;
goto v___jp_61_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0(lean_object* v___x_115_, lean_object* v_value_116_, lean_object* v_it_117_, lean_object* v_acc_118_, lean_object* v_hP_119_, lean_object* v_recur_120_){
_start:
{
uint8_t v_decide_121_; 
v_decide_121_ = lean_nat_dec_eq(v_it_117_, v___x_115_);
if (v_decide_121_ == 0)
{
uint32_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_122_ = lean_string_utf8_get_fast(v_value_116_, v_it_117_);
v___x_123_ = lean_string_utf8_next_fast(v_value_116_, v_it_117_);
v___x_124_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_118_, v___x_122_);
v___x_125_ = lean_apply_4(v_recur_120_, v___x_123_, v___x_124_, lean_box(0), lean_box(0));
return v___x_125_;
}
else
{
lean_dec_ref(v_recur_120_);
return v_acc_118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0___boxed(lean_object* v___x_126_, lean_object* v_value_127_, lean_object* v_it_128_, lean_object* v_acc_129_, lean_object* v_hP_130_, lean_object* v_recur_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0(v___x_126_, v_value_127_, v_it_128_, v_acc_129_, v_hP_130_, v_recur_131_);
lean_dec(v_it_128_);
lean_dec_ref(v_value_127_);
lean_dec(v___x_126_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast(lean_object* v_acc_138_, lean_object* v_c_139_){
_start:
{
lean_object* v___y_141_; uint8_t v_kind_144_; lean_object* v_value_145_; lean_object* v___y_147_; 
v_kind_144_ = lean_ctor_get_uint8(v_c_139_, sizeof(void*)*1);
v_value_145_ = lean_ctor_get(v_c_139_, 0);
lean_inc_ref(v_value_145_);
lean_dec_ref(v_c_139_);
if (v_kind_144_ == 0)
{
lean_object* v___x_163_; 
v___x_163_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3));
v___y_147_ = v___x_163_;
goto v___jp_146_;
}
else
{
lean_object* v___x_164_; 
v___x_164_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4));
v___y_147_ = v___x_164_;
goto v___jp_146_;
}
v___jp_140_:
{
lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_142_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_143_ = lean_string_append(v___y_141_, v___x_142_);
return v___x_143_;
}
v___jp_146_:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v_acc_152_; lean_object* v___x_153_; lean_object* v_acc_154_; uint8_t v___x_155_; 
v___x_148_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1));
v___x_149_ = lean_string_append(v_acc_138_, v___x_148_);
v___x_150_ = lean_string_append(v___x_149_, v___y_147_);
v___x_151_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2));
v_acc_152_ = lean_string_append(v___x_150_, v___x_151_);
v___x_153_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_154_ = lean_string_append(v_acc_152_, v___x_153_);
v___x_155_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_value_145_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = lean_string_append(v_acc_154_, v_value_145_);
lean_dec_ref(v_value_145_);
v___x_157_ = lean_string_append(v___x_156_, v___x_153_);
v___y_141_ = v___x_157_;
goto v___jp_140_;
}
else
{
lean_object* v___x_158_; lean_object* v___f_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_158_ = lean_string_utf8_byte_size(v_value_145_);
v___f_159_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_159_, 0, v___x_158_);
lean_closure_set(v___f_159_, 1, v_value_145_);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_159_, v___x_160_, v_acc_154_, lean_box(0));
v___x_162_ = lean_string_append(v___x_161_, v___x_153_);
v___y_141_ = v___x_162_;
goto v___jp_140_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast(lean_object* v_acc_167_, lean_object* v_p_168_){
_start:
{
lean_object* v_line_169_; lean_object* v_character_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_line_169_ = lean_ctor_get(v_p_168_, 0);
v_character_170_ = lean_ctor_get(v_p_168_, 1);
v___x_171_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_172_ = lean_string_append(v_acc_167_, v___x_171_);
v___x_173_ = l_Nat_reprFast(v_character_170_);
v___x_174_ = lean_string_append(v___x_172_, v___x_173_);
lean_dec_ref(v___x_173_);
v___x_175_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_176_ = lean_string_append(v___x_174_, v___x_175_);
v___x_177_ = l_Nat_reprFast(v_line_169_);
v___x_178_ = lean_string_append(v___x_176_, v___x_177_);
lean_dec_ref(v___x_177_);
v___x_179_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_180_ = lean_string_append(v___x_178_, v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___boxed(lean_object* v_acc_181_, lean_object* v_p_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast(v_acc_181_, v_p_182_);
lean_dec_ref(v_p_182_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast(lean_object* v_acc_186_, lean_object* v_range_187_){
_start:
{
lean_object* v_end_188_; lean_object* v_start_189_; lean_object* v_line_190_; lean_object* v_character_191_; lean_object* v_line_192_; lean_object* v_character_193_; lean_object* v___x_194_; lean_object* v_acc_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_acc_205_; lean_object* v___x_206_; lean_object* v_acc_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v_acc_214_; lean_object* v___x_215_; 
v_end_188_ = lean_ctor_get(v_range_187_, 1);
v_start_189_ = lean_ctor_get(v_range_187_, 0);
v_line_190_ = lean_ctor_get(v_end_188_, 0);
v_character_191_ = lean_ctor_get(v_end_188_, 1);
v_line_192_ = lean_ctor_get(v_start_189_, 0);
v_character_193_ = lean_ctor_get(v_start_189_, 1);
v___x_194_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_195_ = lean_string_append(v_acc_186_, v___x_194_);
v___x_196_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_197_ = lean_string_append(v_acc_195_, v___x_196_);
v___x_198_ = l_Nat_reprFast(v_character_191_);
v___x_199_ = lean_string_append(v___x_197_, v___x_198_);
lean_dec_ref(v___x_198_);
v___x_200_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_201_ = lean_string_append(v___x_199_, v___x_200_);
v___x_202_ = l_Nat_reprFast(v_line_190_);
v___x_203_ = lean_string_append(v___x_201_, v___x_202_);
lean_dec_ref(v___x_202_);
v___x_204_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_205_ = lean_string_append(v___x_203_, v___x_204_);
v___x_206_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_207_ = lean_string_append(v_acc_205_, v___x_206_);
v___x_208_ = lean_string_append(v_acc_207_, v___x_196_);
v___x_209_ = l_Nat_reprFast(v_character_193_);
v___x_210_ = lean_string_append(v___x_208_, v___x_209_);
lean_dec_ref(v___x_209_);
v___x_211_ = lean_string_append(v___x_210_, v___x_200_);
v___x_212_ = l_Nat_reprFast(v_line_192_);
v___x_213_ = lean_string_append(v___x_211_, v___x_212_);
lean_dec_ref(v___x_212_);
v_acc_214_ = lean_string_append(v___x_213_, v___x_204_);
v___x_215_ = lean_string_append(v_acc_214_, v___x_204_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___boxed(lean_object* v_acc_216_, lean_object* v_range_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast(v_acc_216_, v_range_217_);
lean_dec_ref(v_range_217_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0(lean_object* v___x_219_, lean_object* v_newText_220_, lean_object* v_it_221_, lean_object* v_acc_222_, lean_object* v_hP_223_, lean_object* v_recur_224_){
_start:
{
uint8_t v_decide_225_; 
v_decide_225_ = lean_nat_dec_eq(v_it_221_, v___x_219_);
if (v_decide_225_ == 0)
{
uint32_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_226_ = lean_string_utf8_get_fast(v_newText_220_, v_it_221_);
v___x_227_ = lean_string_utf8_next_fast(v_newText_220_, v_it_221_);
v___x_228_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_222_, v___x_226_);
v___x_229_ = lean_apply_4(v_recur_224_, v___x_227_, v___x_228_, lean_box(0), lean_box(0));
return v___x_229_;
}
else
{
lean_dec_ref(v_recur_224_);
return v_acc_222_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0___boxed(lean_object* v___x_230_, lean_object* v_newText_231_, lean_object* v_it_232_, lean_object* v_acc_233_, lean_object* v_hP_234_, lean_object* v_recur_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0(v___x_230_, v_newText_231_, v_it_232_, v_acc_233_, v_hP_234_, v_recur_235_);
lean_dec(v_it_232_);
lean_dec_ref(v_newText_231_);
lean_dec(v___x_230_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast(lean_object* v_acc_240_, lean_object* v_edit_241_){
_start:
{
lean_object* v_newText_242_; lean_object* v_insert_243_; lean_object* v_replace_244_; lean_object* v___y_246_; lean_object* v_end_278_; lean_object* v_start_279_; lean_object* v_line_280_; lean_object* v_character_281_; lean_object* v_line_282_; lean_object* v_character_283_; lean_object* v___x_284_; lean_object* v_acc_285_; lean_object* v___x_286_; lean_object* v_acc_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v_acc_297_; lean_object* v___x_298_; lean_object* v_acc_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v_acc_306_; lean_object* v_acc_307_; lean_object* v___x_308_; lean_object* v_acc_309_; lean_object* v___x_310_; lean_object* v_acc_311_; uint8_t v___x_312_; 
v_newText_242_ = lean_ctor_get(v_edit_241_, 0);
lean_inc_ref(v_newText_242_);
v_insert_243_ = lean_ctor_get(v_edit_241_, 1);
lean_inc_ref(v_insert_243_);
v_replace_244_ = lean_ctor_get(v_edit_241_, 2);
lean_inc_ref(v_replace_244_);
lean_dec_ref(v_edit_241_);
v_end_278_ = lean_ctor_get(v_insert_243_, 1);
lean_inc_ref(v_end_278_);
v_start_279_ = lean_ctor_get(v_insert_243_, 0);
lean_inc_ref(v_start_279_);
lean_dec_ref(v_insert_243_);
v_line_280_ = lean_ctor_get(v_end_278_, 0);
lean_inc(v_line_280_);
v_character_281_ = lean_ctor_get(v_end_278_, 1);
lean_inc(v_character_281_);
lean_dec_ref(v_end_278_);
v_line_282_ = lean_ctor_get(v_start_279_, 0);
lean_inc(v_line_282_);
v_character_283_ = lean_ctor_get(v_start_279_, 1);
lean_inc(v_character_283_);
lean_dec_ref(v_start_279_);
v___x_284_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1));
v_acc_285_ = lean_string_append(v_acc_240_, v___x_284_);
v___x_286_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_287_ = lean_string_append(v_acc_285_, v___x_286_);
v___x_288_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_289_ = lean_string_append(v_acc_287_, v___x_288_);
v___x_290_ = l_Nat_reprFast(v_character_281_);
lean_dec(v_character_281_);
v___x_291_ = lean_string_append(v___x_289_, v___x_290_);
lean_dec_ref(v___x_290_);
v___x_292_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_293_ = lean_string_append(v___x_291_, v___x_292_);
v___x_294_ = l_Nat_reprFast(v_line_280_);
lean_dec(v_line_280_);
v___x_295_ = lean_string_append(v___x_293_, v___x_294_);
lean_dec_ref(v___x_294_);
v___x_296_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_297_ = lean_string_append(v___x_295_, v___x_296_);
v___x_298_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_299_ = lean_string_append(v_acc_297_, v___x_298_);
v___x_300_ = lean_string_append(v_acc_299_, v___x_288_);
v___x_301_ = l_Nat_reprFast(v_character_283_);
lean_dec(v_character_283_);
v___x_302_ = lean_string_append(v___x_300_, v___x_301_);
lean_dec_ref(v___x_301_);
v___x_303_ = lean_string_append(v___x_302_, v___x_292_);
v___x_304_ = l_Nat_reprFast(v_line_282_);
lean_dec(v_line_282_);
v___x_305_ = lean_string_append(v___x_303_, v___x_304_);
lean_dec_ref(v___x_304_);
v_acc_306_ = lean_string_append(v___x_305_, v___x_296_);
v_acc_307_ = lean_string_append(v_acc_306_, v___x_296_);
v___x_308_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2));
v_acc_309_ = lean_string_append(v_acc_307_, v___x_308_);
v___x_310_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_311_ = lean_string_append(v_acc_309_, v___x_310_);
v___x_312_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_newText_242_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_string_append(v_acc_311_, v_newText_242_);
lean_dec_ref(v_newText_242_);
v___x_314_ = lean_string_append(v___x_313_, v___x_310_);
v___y_246_ = v___x_314_;
goto v___jp_245_;
}
else
{
lean_object* v___x_315_; lean_object* v___f_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_315_ = lean_string_utf8_byte_size(v_newText_242_);
v___f_316_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_316_, 0, v___x_315_);
lean_closure_set(v___f_316_, 1, v_newText_242_);
v___x_317_ = lean_unsigned_to_nat(0u);
v___x_318_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_316_, v___x_317_, v_acc_311_, lean_box(0));
v___x_319_ = lean_string_append(v___x_318_, v___x_310_);
v___y_246_ = v___x_319_;
goto v___jp_245_;
}
v___jp_245_:
{
lean_object* v_end_247_; lean_object* v_start_248_; lean_object* v_line_249_; lean_object* v_character_250_; lean_object* v_line_251_; lean_object* v_character_252_; lean_object* v___x_253_; lean_object* v_acc_254_; lean_object* v___x_255_; lean_object* v_acc_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v_acc_266_; lean_object* v___x_267_; lean_object* v_acc_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v_acc_275_; lean_object* v_acc_276_; lean_object* v___x_277_; 
v_end_247_ = lean_ctor_get(v_replace_244_, 1);
lean_inc_ref(v_end_247_);
v_start_248_ = lean_ctor_get(v_replace_244_, 0);
lean_inc_ref(v_start_248_);
lean_dec_ref(v_replace_244_);
v_line_249_ = lean_ctor_get(v_end_247_, 0);
lean_inc(v_line_249_);
v_character_250_ = lean_ctor_get(v_end_247_, 1);
lean_inc(v_character_250_);
lean_dec_ref(v_end_247_);
v_line_251_ = lean_ctor_get(v_start_248_, 0);
lean_inc(v_line_251_);
v_character_252_ = lean_ctor_get(v_start_248_, 1);
lean_inc(v_character_252_);
lean_dec_ref(v_start_248_);
v___x_253_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0));
v_acc_254_ = lean_string_append(v___y_246_, v___x_253_);
v___x_255_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_256_ = lean_string_append(v_acc_254_, v___x_255_);
v___x_257_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_258_ = lean_string_append(v_acc_256_, v___x_257_);
v___x_259_ = l_Nat_reprFast(v_character_250_);
lean_dec(v_character_250_);
v___x_260_ = lean_string_append(v___x_258_, v___x_259_);
lean_dec_ref(v___x_259_);
v___x_261_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_262_ = lean_string_append(v___x_260_, v___x_261_);
v___x_263_ = l_Nat_reprFast(v_line_249_);
lean_dec(v_line_249_);
v___x_264_ = lean_string_append(v___x_262_, v___x_263_);
lean_dec_ref(v___x_263_);
v___x_265_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_266_ = lean_string_append(v___x_264_, v___x_265_);
v___x_267_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_268_ = lean_string_append(v_acc_266_, v___x_267_);
v___x_269_ = lean_string_append(v_acc_268_, v___x_257_);
v___x_270_ = l_Nat_reprFast(v_character_252_);
lean_dec(v_character_252_);
v___x_271_ = lean_string_append(v___x_269_, v___x_270_);
lean_dec_ref(v___x_270_);
v___x_272_ = lean_string_append(v___x_271_, v___x_261_);
v___x_273_ = l_Nat_reprFast(v_line_251_);
lean_dec(v_line_251_);
v___x_274_ = lean_string_append(v___x_272_, v___x_273_);
lean_dec_ref(v___x_273_);
v_acc_275_ = lean_string_append(v___x_274_, v___x_265_);
v_acc_276_ = lean_string_append(v_acc_275_, v___x_265_);
v___x_277_ = lean_string_append(v_acc_276_, v___x_265_);
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast(lean_object* v_acc_321_, lean_object* v_tags_322_, lean_object* v_i_323_){
_start:
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_array_get_size(v_tags_322_);
v___x_325_ = lean_nat_dec_lt(v_i_323_, v___x_324_);
if (v___x_325_ == 0)
{
lean_dec(v_i_323_);
return v_acc_321_;
}
else
{
lean_object* v___x_326_; lean_object* v___y_328_; lean_object* v___x_331_; lean_object* v_acc_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_326_ = lean_unsigned_to_nat(1u);
v___x_331_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0));
v_acc_332_ = lean_string_append(v_acc_321_, v___x_331_);
v___x_333_ = lean_nat_sub(v___x_324_, v___x_326_);
v___x_334_ = lean_nat_dec_lt(v_i_323_, v___x_333_);
lean_dec(v___x_333_);
if (v___x_334_ == 0)
{
v___y_328_ = v_acc_332_;
goto v___jp_327_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4));
v___x_336_ = lean_string_append(v_acc_332_, v___x_335_);
v___y_328_ = v___x_336_;
goto v___jp_327_;
}
v___jp_327_:
{
lean_object* v___x_329_; 
v___x_329_ = lean_nat_add(v_i_323_, v___x_326_);
lean_dec(v_i_323_);
v_acc_321_ = v___y_328_;
v_i_323_ = v___x_329_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___boxed(lean_object* v_acc_337_, lean_object* v_tags_338_, lean_object* v_i_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast(v_acc_337_, v_tags_338_, v_i_339_);
lean_dec_ref(v_tags_338_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3(lean_object* v___x_341_, lean_object* v_val_342_, lean_object* v_it_343_, lean_object* v_acc_344_, lean_object* v_hP_345_, lean_object* v_recur_346_){
_start:
{
uint8_t v_decide_347_; 
v_decide_347_ = lean_nat_dec_eq(v_it_343_, v___x_341_);
if (v_decide_347_ == 0)
{
uint32_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_348_ = lean_string_utf8_get_fast(v_val_342_, v_it_343_);
v___x_349_ = lean_string_utf8_next_fast(v_val_342_, v_it_343_);
v___x_350_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_344_, v___x_348_);
v___x_351_ = lean_apply_4(v_recur_346_, v___x_349_, v___x_350_, lean_box(0), lean_box(0));
return v___x_351_;
}
else
{
lean_dec_ref(v_recur_346_);
return v_acc_344_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3___boxed(lean_object* v___x_352_, lean_object* v_val_353_, lean_object* v_it_354_, lean_object* v_acc_355_, lean_object* v_hP_356_, lean_object* v_recur_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3(v___x_352_, v_val_353_, v_it_354_, v_acc_355_, v_hP_356_, v_recur_357_);
lean_dec(v_it_354_);
lean_dec_ref(v_val_353_);
lean_dec(v___x_352_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4(lean_object* v___x_359_, lean_object* v_label_360_, lean_object* v_it_361_, lean_object* v_acc_362_, lean_object* v_hP_363_, lean_object* v_recur_364_){
_start:
{
uint8_t v_decide_365_; 
v_decide_365_ = lean_nat_dec_eq(v_it_361_, v___x_359_);
if (v_decide_365_ == 0)
{
uint32_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_366_ = lean_string_utf8_get_fast(v_label_360_, v_it_361_);
v___x_367_ = lean_string_utf8_next_fast(v_label_360_, v_it_361_);
v___x_368_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_acc_362_, v___x_366_);
v___x_369_ = lean_apply_4(v_recur_364_, v___x_367_, v___x_368_, lean_box(0), lean_box(0));
return v___x_369_;
}
else
{
lean_dec_ref(v_recur_364_);
return v_acc_362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4___boxed(lean_object* v___x_370_, lean_object* v_label_371_, lean_object* v_it_372_, lean_object* v_acc_373_, lean_object* v_hP_374_, lean_object* v_recur_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4(v___x_370_, v_label_371_, v_it_372_, v_acc_373_, v_hP_374_, v_recur_375_);
lean_dec(v_it_372_);
lean_dec_ref(v_label_371_);
lean_dec(v___x_370_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast(lean_object* v_acc_385_, lean_object* v_item_386_){
_start:
{
lean_object* v_acc_388_; lean_object* v_acc_392_; lean_object* v_label_395_; lean_object* v_detail_x3f_396_; lean_object* v_documentation_x3f_397_; lean_object* v_kind_x3f_398_; lean_object* v_textEdit_x3f_399_; lean_object* v_sortText_x3f_400_; lean_object* v_data_x3f_401_; lean_object* v_tags_x3f_402_; lean_object* v_acc_404_; lean_object* v_acc_417_; lean_object* v___y_421_; lean_object* v___y_425_; lean_object* v___y_429_; lean_object* v_id_x3f_430_; lean_object* v_acc_431_; lean_object* v_pos_457_; lean_object* v_cPos_x3f_458_; lean_object* v_id_x3f_459_; lean_object* v___y_460_; lean_object* v_acc_475_; lean_object* v_acc_496_; lean_object* v_replace_511_; lean_object* v___y_512_; lean_object* v_acc_545_; lean_object* v_acc_595_; lean_object* v___y_605_; lean_object* v___y_609_; lean_object* v_value_610_; lean_object* v___y_611_; lean_object* v_acc_628_; lean_object* v___y_637_; lean_object* v___x_651_; lean_object* v_acc_652_; lean_object* v___x_653_; lean_object* v_acc_654_; uint8_t v___x_655_; 
v_label_395_ = lean_ctor_get(v_item_386_, 0);
lean_inc_ref(v_label_395_);
v_detail_x3f_396_ = lean_ctor_get(v_item_386_, 1);
lean_inc(v_detail_x3f_396_);
v_documentation_x3f_397_ = lean_ctor_get(v_item_386_, 2);
lean_inc(v_documentation_x3f_397_);
v_kind_x3f_398_ = lean_ctor_get(v_item_386_, 3);
lean_inc(v_kind_x3f_398_);
v_textEdit_x3f_399_ = lean_ctor_get(v_item_386_, 4);
lean_inc(v_textEdit_x3f_399_);
v_sortText_x3f_400_ = lean_ctor_get(v_item_386_, 5);
lean_inc(v_sortText_x3f_400_);
v_data_x3f_401_ = lean_ctor_get(v_item_386_, 6);
lean_inc(v_data_x3f_401_);
v_tags_x3f_402_ = lean_ctor_get(v_item_386_, 7);
lean_inc(v_tags_x3f_402_);
lean_dec_ref(v_item_386_);
v___x_651_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__7));
v_acc_652_ = lean_string_append(v_acc_385_, v___x_651_);
v___x_653_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_654_ = lean_string_append(v_acc_652_, v___x_653_);
v___x_655_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_label_395_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_string_append(v_acc_654_, v_label_395_);
lean_dec_ref(v_label_395_);
v___x_657_ = lean_string_append(v___x_656_, v___x_653_);
v___y_637_ = v___x_657_;
goto v___jp_636_;
}
else
{
lean_object* v___x_658_; lean_object* v___f_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_658_ = lean_string_utf8_byte_size(v_label_395_);
v___f_659_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__4___boxed), 6, 2);
lean_closure_set(v___f_659_, 0, v___x_658_);
lean_closure_set(v___f_659_, 1, v_label_395_);
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_659_, v___x_660_, v_acc_654_, lean_box(0));
v___x_662_ = lean_string_append(v___x_661_, v___x_653_);
v___y_637_ = v___x_662_;
goto v___jp_636_;
}
v___jp_387_:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_390_ = lean_string_append(v_acc_388_, v___x_389_);
return v___x_390_;
}
v___jp_391_:
{
lean_object* v___x_393_; lean_object* v_acc_394_; 
v___x_393_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0));
v_acc_394_ = lean_string_append(v_acc_392_, v___x_393_);
v_acc_388_ = v_acc_394_;
goto v___jp_387_;
}
v___jp_403_:
{
if (lean_obj_tag(v_tags_x3f_402_) == 1)
{
lean_object* v_val_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v_val_405_ = lean_ctor_get(v_tags_x3f_402_, 0);
lean_inc(v_val_405_);
lean_dec_ref_known(v_tags_x3f_402_, 1);
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_407_ = lean_array_get_size(v_val_405_);
v___x_408_ = lean_nat_dec_lt(v___x_406_, v___x_407_);
if (v___x_408_ == 0)
{
lean_dec(v_val_405_);
v_acc_388_ = v_acc_404_;
goto v___jp_387_;
}
else
{
lean_object* v___x_409_; lean_object* v_acc_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_409_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__0));
v_acc_410_ = lean_string_append(v_acc_404_, v___x_409_);
v___x_411_ = lean_unsigned_to_nat(1u);
v___x_412_ = lean_nat_dec_eq(v___x_407_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v_acc_413_; 
v_acc_413_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast(v_acc_410_, v_val_405_, v___x_406_);
lean_dec(v_val_405_);
v_acc_392_ = v_acc_413_;
goto v___jp_391_;
}
else
{
lean_object* v___x_414_; lean_object* v_acc_415_; 
lean_dec(v_val_405_);
v___x_414_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0));
v_acc_415_ = lean_string_append(v_acc_410_, v___x_414_);
v_acc_392_ = v_acc_415_;
goto v___jp_391_;
}
}
}
else
{
lean_dec(v_tags_x3f_402_);
v_acc_388_ = v_acc_404_;
goto v___jp_387_;
}
}
v___jp_416_:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0));
v___x_419_ = lean_string_append(v_acc_417_, v___x_418_);
v_acc_404_ = v___x_419_;
goto v___jp_403_;
}
v___jp_420_:
{
lean_object* v___x_422_; lean_object* v_acc_423_; 
v___x_422_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_423_ = lean_string_append(v___y_421_, v___x_422_);
v_acc_417_ = v_acc_423_;
goto v___jp_416_;
}
v___jp_424_:
{
lean_object* v___x_426_; lean_object* v_acc_427_; 
v___x_426_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_427_ = lean_string_append(v___y_425_, v___x_426_);
v_acc_417_ = v_acc_427_;
goto v___jp_416_;
}
v___jp_428_:
{
if (lean_obj_tag(v_id_x3f_430_) == 1)
{
lean_object* v_val_432_; lean_object* v_acc_433_; 
v_val_432_ = lean_ctor_get(v_id_x3f_430_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v_id_x3f_430_, 1);
v_acc_433_ = lean_string_append(v_acc_431_, v___y_429_);
if (lean_obj_tag(v_val_432_) == 0)
{
lean_object* v_declName_434_; lean_object* v___x_435_; lean_object* v_acc_436_; uint8_t v___x_437_; lean_object* v___x_438_; uint8_t v___x_439_; 
v_declName_434_ = lean_ctor_get(v_val_432_, 0);
lean_inc(v_declName_434_);
lean_dec_ref_known(v_val_432_, 1);
v___x_435_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2));
v_acc_436_ = lean_string_append(v_acc_433_, v___x_435_);
v___x_437_ = 1;
v___x_438_ = l_Lean_Name_toString(v_declName_434_, v___x_437_);
v___x_439_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_438_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; 
v___x_440_ = lean_string_append(v_acc_436_, v___x_438_);
lean_dec_ref(v___x_438_);
v___y_425_ = v___x_440_;
goto v___jp_424_;
}
else
{
lean_object* v___x_441_; lean_object* v___f_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_441_ = lean_string_utf8_byte_size(v___x_438_);
v___f_442_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_442_, 0, v___x_441_);
lean_closure_set(v___f_442_, 1, v___x_438_);
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_442_, v___x_443_, v_acc_436_, lean_box(0));
v___y_425_ = v___x_444_;
goto v___jp_424_;
}
}
else
{
lean_object* v_id_445_; lean_object* v___x_446_; lean_object* v_acc_447_; uint8_t v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; 
v_id_445_ = lean_ctor_get(v_val_432_, 0);
lean_inc(v_id_445_);
lean_dec_ref_known(v_val_432_, 1);
v___x_446_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3));
v_acc_447_ = lean_string_append(v_acc_433_, v___x_446_);
v___x_448_ = 1;
v___x_449_ = l_Lean_Name_toString(v_id_445_, v___x_448_);
v___x_450_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
v___x_451_ = lean_string_append(v_acc_447_, v___x_449_);
lean_dec_ref(v___x_449_);
v___y_421_ = v___x_451_;
goto v___jp_420_;
}
else
{
lean_object* v___x_452_; lean_object* v___f_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_452_ = lean_string_utf8_byte_size(v___x_449_);
v___f_453_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_453_, 0, v___x_452_);
lean_closure_set(v___f_453_, 1, v___x_449_);
v___x_454_ = lean_unsigned_to_nat(0u);
v___x_455_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_453_, v___x_454_, v_acc_447_, lean_box(0));
v___y_421_ = v___x_455_;
goto v___jp_420_;
}
}
}
else
{
lean_dec(v_id_x3f_430_);
v_acc_417_ = v_acc_431_;
goto v___jp_416_;
}
}
v___jp_456_:
{
lean_object* v_line_461_; lean_object* v_character_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v_acc_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v_acc_469_; 
v_line_461_ = lean_ctor_get(v_pos_457_, 0);
lean_inc(v_line_461_);
v_character_462_ = lean_ctor_get(v_pos_457_, 1);
lean_inc(v_character_462_);
lean_dec_ref(v_pos_457_);
v___x_463_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4));
v___x_464_ = lean_string_append(v___y_460_, v___x_463_);
v___x_465_ = l_Nat_reprFast(v_line_461_);
lean_dec(v_line_461_);
v_acc_466_ = lean_string_append(v___x_464_, v___x_465_);
lean_dec_ref(v___x_465_);
v___x_467_ = lean_string_append(v_acc_466_, v___x_463_);
v___x_468_ = l_Nat_reprFast(v_character_462_);
lean_dec(v_character_462_);
v_acc_469_ = lean_string_append(v___x_467_, v___x_468_);
lean_dec_ref(v___x_468_);
if (lean_obj_tag(v_cPos_x3f_458_) == 1)
{
lean_object* v_val_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v_acc_473_; 
v_val_470_ = lean_ctor_get(v_cPos_x3f_458_, 0);
lean_inc(v_val_470_);
lean_dec_ref_known(v_cPos_x3f_458_, 1);
v___x_471_ = lean_string_append(v_acc_469_, v___x_463_);
v___x_472_ = l_Nat_reprFast(v_val_470_);
lean_dec(v_val_470_);
v_acc_473_ = lean_string_append(v___x_471_, v___x_472_);
lean_dec_ref(v___x_472_);
v___y_429_ = v___x_463_;
v_id_x3f_430_ = v_id_x3f_459_;
v_acc_431_ = v_acc_473_;
goto v___jp_428_;
}
else
{
lean_dec(v_cPos_x3f_458_);
v___y_429_ = v___x_463_;
v_id_x3f_430_ = v_id_x3f_459_;
v_acc_431_ = v_acc_469_;
goto v___jp_428_;
}
}
v___jp_474_:
{
if (lean_obj_tag(v_data_x3f_401_) == 1)
{
lean_object* v_val_476_; lean_object* v_uri_477_; lean_object* v_pos_478_; lean_object* v_cPos_x3f_479_; lean_object* v_id_x3f_480_; lean_object* v___x_481_; lean_object* v_acc_482_; lean_object* v___x_483_; lean_object* v_acc_484_; lean_object* v___x_485_; lean_object* v_acc_486_; uint8_t v___x_487_; 
v_val_476_ = lean_ctor_get(v_data_x3f_401_, 0);
lean_inc(v_val_476_);
lean_dec_ref_known(v_data_x3f_401_, 1);
v_uri_477_ = lean_ctor_get(v_val_476_, 0);
lean_inc_ref(v_uri_477_);
v_pos_478_ = lean_ctor_get(v_val_476_, 1);
lean_inc_ref(v_pos_478_);
v_cPos_x3f_479_ = lean_ctor_get(v_val_476_, 2);
lean_inc(v_cPos_x3f_479_);
v_id_x3f_480_ = lean_ctor_get(v_val_476_, 3);
lean_inc(v_id_x3f_480_);
lean_dec(v_val_476_);
v___x_481_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__1));
v_acc_482_ = lean_string_append(v_acc_475_, v___x_481_);
v___x_483_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5));
v_acc_484_ = lean_string_append(v_acc_482_, v___x_483_);
v___x_485_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_486_ = lean_string_append(v_acc_484_, v___x_485_);
v___x_487_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_uri_477_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = lean_string_append(v_acc_486_, v_uri_477_);
lean_dec_ref(v_uri_477_);
v___x_489_ = lean_string_append(v___x_488_, v___x_485_);
v_pos_457_ = v_pos_478_;
v_cPos_x3f_458_ = v_cPos_x3f_479_;
v_id_x3f_459_ = v_id_x3f_480_;
v___y_460_ = v___x_489_;
goto v___jp_456_;
}
else
{
lean_object* v___x_490_; lean_object* v___f_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_490_ = lean_string_utf8_byte_size(v_uri_477_);
v___f_491_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___lam__2___boxed), 6, 2);
lean_closure_set(v___f_491_, 0, v___x_490_);
lean_closure_set(v___f_491_, 1, v_uri_477_);
v___x_492_ = lean_unsigned_to_nat(0u);
v___x_493_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_491_, v___x_492_, v_acc_486_, lean_box(0));
v___x_494_ = lean_string_append(v___x_493_, v___x_485_);
v_pos_457_ = v_pos_478_;
v_cPos_x3f_458_ = v_cPos_x3f_479_;
v_id_x3f_459_ = v_id_x3f_480_;
v___y_460_ = v___x_494_;
goto v___jp_456_;
}
}
else
{
lean_dec(v_data_x3f_401_);
v_acc_404_ = v_acc_475_;
goto v___jp_403_;
}
}
v___jp_495_:
{
if (lean_obj_tag(v_sortText_x3f_400_) == 1)
{
lean_object* v_val_497_; lean_object* v___x_498_; lean_object* v_acc_499_; lean_object* v___x_500_; lean_object* v_acc_501_; uint8_t v___x_502_; 
v_val_497_ = lean_ctor_get(v_sortText_x3f_400_, 0);
lean_inc(v_val_497_);
lean_dec_ref_known(v_sortText_x3f_400_, 1);
v___x_498_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__2));
v_acc_499_ = lean_string_append(v_acc_496_, v___x_498_);
v___x_500_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_501_ = lean_string_append(v_acc_499_, v___x_500_);
v___x_502_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_val_497_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = lean_string_append(v_acc_501_, v_val_497_);
lean_dec(v_val_497_);
v___x_504_ = lean_string_append(v___x_503_, v___x_500_);
v_acc_475_ = v___x_504_;
goto v___jp_474_;
}
else
{
lean_object* v___x_505_; lean_object* v___f_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_505_ = lean_string_utf8_byte_size(v_val_497_);
v___f_506_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3___boxed), 6, 2);
lean_closure_set(v___f_506_, 0, v___x_505_);
lean_closure_set(v___f_506_, 1, v_val_497_);
v___x_507_ = lean_unsigned_to_nat(0u);
v___x_508_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_506_, v___x_507_, v_acc_501_, lean_box(0));
v___x_509_ = lean_string_append(v___x_508_, v___x_500_);
v_acc_475_ = v___x_509_;
goto v___jp_474_;
}
}
else
{
lean_dec(v_sortText_x3f_400_);
v_acc_475_ = v_acc_496_;
goto v___jp_474_;
}
}
v___jp_510_:
{
lean_object* v_end_513_; lean_object* v_start_514_; lean_object* v_line_515_; lean_object* v_character_516_; lean_object* v_line_517_; lean_object* v_character_518_; lean_object* v___x_519_; lean_object* v_acc_520_; lean_object* v___x_521_; lean_object* v_acc_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v_acc_532_; lean_object* v___x_533_; lean_object* v_acc_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v_acc_541_; lean_object* v_acc_542_; lean_object* v___x_543_; 
v_end_513_ = lean_ctor_get(v_replace_511_, 1);
lean_inc_ref(v_end_513_);
v_start_514_ = lean_ctor_get(v_replace_511_, 0);
lean_inc_ref(v_start_514_);
lean_dec_ref(v_replace_511_);
v_line_515_ = lean_ctor_get(v_end_513_, 0);
lean_inc(v_line_515_);
v_character_516_ = lean_ctor_get(v_end_513_, 1);
lean_inc(v_character_516_);
lean_dec_ref(v_end_513_);
v_line_517_ = lean_ctor_get(v_start_514_, 0);
lean_inc(v_line_517_);
v_character_518_ = lean_ctor_get(v_start_514_, 1);
lean_inc(v_character_518_);
lean_dec_ref(v_start_514_);
v___x_519_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0));
v_acc_520_ = lean_string_append(v___y_512_, v___x_519_);
v___x_521_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_522_ = lean_string_append(v_acc_520_, v___x_521_);
v___x_523_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_524_ = lean_string_append(v_acc_522_, v___x_523_);
v___x_525_ = l_Nat_reprFast(v_character_516_);
lean_dec(v_character_516_);
v___x_526_ = lean_string_append(v___x_524_, v___x_525_);
lean_dec_ref(v___x_525_);
v___x_527_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_528_ = lean_string_append(v___x_526_, v___x_527_);
v___x_529_ = l_Nat_reprFast(v_line_515_);
lean_dec(v_line_515_);
v___x_530_ = lean_string_append(v___x_528_, v___x_529_);
lean_dec_ref(v___x_529_);
v___x_531_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_532_ = lean_string_append(v___x_530_, v___x_531_);
v___x_533_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_534_ = lean_string_append(v_acc_532_, v___x_533_);
v___x_535_ = lean_string_append(v_acc_534_, v___x_523_);
v___x_536_ = l_Nat_reprFast(v_character_518_);
lean_dec(v_character_518_);
v___x_537_ = lean_string_append(v___x_535_, v___x_536_);
lean_dec_ref(v___x_536_);
v___x_538_ = lean_string_append(v___x_537_, v___x_527_);
v___x_539_ = l_Nat_reprFast(v_line_517_);
lean_dec(v_line_517_);
v___x_540_ = lean_string_append(v___x_538_, v___x_539_);
lean_dec_ref(v___x_539_);
v_acc_541_ = lean_string_append(v___x_540_, v___x_531_);
v_acc_542_ = lean_string_append(v_acc_541_, v___x_531_);
v___x_543_ = lean_string_append(v_acc_542_, v___x_531_);
v_acc_496_ = v___x_543_;
goto v___jp_495_;
}
v___jp_544_:
{
if (lean_obj_tag(v_textEdit_x3f_399_) == 1)
{
lean_object* v_val_546_; lean_object* v_insert_547_; lean_object* v_end_548_; lean_object* v_start_549_; lean_object* v_newText_550_; lean_object* v_replace_551_; lean_object* v_line_552_; lean_object* v_character_553_; lean_object* v_line_554_; lean_object* v_character_555_; lean_object* v___x_556_; lean_object* v_acc_557_; lean_object* v___x_558_; lean_object* v_acc_559_; lean_object* v___x_560_; lean_object* v_acc_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v_acc_571_; lean_object* v___x_572_; lean_object* v_acc_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v_acc_580_; lean_object* v_acc_581_; lean_object* v___x_582_; lean_object* v_acc_583_; lean_object* v___x_584_; lean_object* v_acc_585_; uint8_t v___x_586_; 
v_val_546_ = lean_ctor_get(v_textEdit_x3f_399_, 0);
lean_inc(v_val_546_);
lean_dec_ref_known(v_textEdit_x3f_399_, 1);
v_insert_547_ = lean_ctor_get(v_val_546_, 1);
v_end_548_ = lean_ctor_get(v_insert_547_, 1);
lean_inc_ref(v_end_548_);
v_start_549_ = lean_ctor_get(v_insert_547_, 0);
lean_inc_ref(v_start_549_);
v_newText_550_ = lean_ctor_get(v_val_546_, 0);
lean_inc_ref(v_newText_550_);
v_replace_551_ = lean_ctor_get(v_val_546_, 2);
lean_inc_ref(v_replace_551_);
lean_dec(v_val_546_);
v_line_552_ = lean_ctor_get(v_end_548_, 0);
lean_inc(v_line_552_);
v_character_553_ = lean_ctor_get(v_end_548_, 1);
lean_inc(v_character_553_);
lean_dec_ref(v_end_548_);
v_line_554_ = lean_ctor_get(v_start_549_, 0);
lean_inc(v_line_554_);
v_character_555_ = lean_ctor_get(v_start_549_, 1);
lean_inc(v_character_555_);
lean_dec_ref(v_start_549_);
v___x_556_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__3));
v_acc_557_ = lean_string_append(v_acc_545_, v___x_556_);
v___x_558_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1));
v_acc_559_ = lean_string_append(v_acc_557_, v___x_558_);
v___x_560_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_561_ = lean_string_append(v_acc_559_, v___x_560_);
v___x_562_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_563_ = lean_string_append(v_acc_561_, v___x_562_);
v___x_564_ = l_Nat_reprFast(v_character_553_);
lean_dec(v_character_553_);
v___x_565_ = lean_string_append(v___x_563_, v___x_564_);
lean_dec_ref(v___x_564_);
v___x_566_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_567_ = lean_string_append(v___x_565_, v___x_566_);
v___x_568_ = l_Nat_reprFast(v_line_552_);
lean_dec(v_line_552_);
v___x_569_ = lean_string_append(v___x_567_, v___x_568_);
lean_dec_ref(v___x_568_);
v___x_570_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_571_ = lean_string_append(v___x_569_, v___x_570_);
v___x_572_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_573_ = lean_string_append(v_acc_571_, v___x_572_);
v___x_574_ = lean_string_append(v_acc_573_, v___x_562_);
v___x_575_ = l_Nat_reprFast(v_character_555_);
lean_dec(v_character_555_);
v___x_576_ = lean_string_append(v___x_574_, v___x_575_);
lean_dec_ref(v___x_575_);
v___x_577_ = lean_string_append(v___x_576_, v___x_566_);
v___x_578_ = l_Nat_reprFast(v_line_554_);
lean_dec(v_line_554_);
v___x_579_ = lean_string_append(v___x_577_, v___x_578_);
lean_dec_ref(v___x_578_);
v_acc_580_ = lean_string_append(v___x_579_, v___x_570_);
v_acc_581_ = lean_string_append(v_acc_580_, v___x_570_);
v___x_582_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2));
v_acc_583_ = lean_string_append(v_acc_581_, v___x_582_);
v___x_584_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_585_ = lean_string_append(v_acc_583_, v___x_584_);
v___x_586_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_newText_550_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = lean_string_append(v_acc_585_, v_newText_550_);
lean_dec_ref(v_newText_550_);
v___x_588_ = lean_string_append(v___x_587_, v___x_584_);
v_replace_511_ = v_replace_551_;
v___y_512_ = v___x_588_;
goto v___jp_510_;
}
else
{
lean_object* v___x_589_; lean_object* v___f_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_589_ = lean_string_utf8_byte_size(v_newText_550_);
v___f_590_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_590_, 0, v___x_589_);
lean_closure_set(v___f_590_, 1, v_newText_550_);
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_590_, v___x_591_, v_acc_585_, lean_box(0));
v___x_593_ = lean_string_append(v___x_592_, v___x_584_);
v_replace_511_ = v_replace_551_;
v___y_512_ = v___x_593_;
goto v___jp_510_;
}
}
else
{
lean_dec(v_textEdit_x3f_399_);
v_acc_496_ = v_acc_545_;
goto v___jp_495_;
}
}
v___jp_594_:
{
if (lean_obj_tag(v_kind_x3f_398_) == 1)
{
lean_object* v_val_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v_acc_603_; 
v_val_596_ = lean_ctor_get(v_kind_x3f_398_, 0);
lean_inc(v_val_596_);
lean_dec_ref_known(v_kind_x3f_398_, 1);
v___x_597_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__4));
v___x_598_ = lean_string_append(v_acc_595_, v___x_597_);
v___x_599_ = lean_obj_tag_nat(v_val_596_);
lean_dec(v_val_596_);
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_add(v___x_599_, v___x_600_);
v___x_602_ = l_Nat_reprFast(v___x_601_);
lean_dec(v___x_601_);
v_acc_603_ = lean_string_append(v___x_598_, v___x_602_);
lean_dec_ref(v___x_602_);
v_acc_545_ = v_acc_603_;
goto v___jp_544_;
}
else
{
lean_dec(v_kind_x3f_398_);
v_acc_545_ = v_acc_595_;
goto v___jp_544_;
}
}
v___jp_604_:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_607_ = lean_string_append(v___y_605_, v___x_606_);
v_acc_595_ = v___x_607_;
goto v___jp_594_;
}
v___jp_608_:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v_acc_616_; lean_object* v___x_617_; lean_object* v_acc_618_; uint8_t v___x_619_; 
v___x_612_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1));
v___x_613_ = lean_string_append(v___y_609_, v___x_612_);
v___x_614_ = lean_string_append(v___x_613_, v___y_611_);
v___x_615_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2));
v_acc_616_ = lean_string_append(v___x_614_, v___x_615_);
v___x_617_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_618_ = lean_string_append(v_acc_616_, v___x_617_);
v___x_619_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_value_610_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_620_ = lean_string_append(v_acc_618_, v_value_610_);
lean_dec_ref(v_value_610_);
v___x_621_ = lean_string_append(v___x_620_, v___x_617_);
v___y_605_ = v___x_621_;
goto v___jp_604_;
}
else
{
lean_object* v___x_622_; lean_object* v___f_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_622_ = lean_string_utf8_byte_size(v_value_610_);
v___f_623_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___lam__0___boxed), 6, 2);
lean_closure_set(v___f_623_, 0, v___x_622_);
lean_closure_set(v___f_623_, 1, v_value_610_);
v___x_624_ = lean_unsigned_to_nat(0u);
v___x_625_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_623_, v___x_624_, v_acc_618_, lean_box(0));
v___x_626_ = lean_string_append(v___x_625_, v___x_617_);
v___y_605_ = v___x_626_;
goto v___jp_604_;
}
}
v___jp_627_:
{
if (lean_obj_tag(v_documentation_x3f_397_) == 1)
{
lean_object* v_val_629_; uint8_t v_kind_630_; lean_object* v_value_631_; lean_object* v___x_632_; lean_object* v_acc_633_; 
v_val_629_ = lean_ctor_get(v_documentation_x3f_397_, 0);
lean_inc(v_val_629_);
lean_dec_ref_known(v_documentation_x3f_397_, 1);
v_kind_630_ = lean_ctor_get_uint8(v_val_629_, sizeof(void*)*1);
v_value_631_ = lean_ctor_get(v_val_629_, 0);
lean_inc_ref(v_value_631_);
lean_dec(v_val_629_);
v___x_632_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__5));
v_acc_633_ = lean_string_append(v_acc_628_, v___x_632_);
if (v_kind_630_ == 0)
{
lean_object* v___x_634_; 
v___x_634_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3));
v___y_609_ = v_acc_633_;
v_value_610_ = v_value_631_;
v___y_611_ = v___x_634_;
goto v___jp_608_;
}
else
{
lean_object* v___x_635_; 
v___x_635_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4));
v___y_609_ = v_acc_633_;
v_value_610_ = v_value_631_;
v___y_611_ = v___x_635_;
goto v___jp_608_;
}
}
else
{
lean_dec(v_documentation_x3f_397_);
v_acc_595_ = v_acc_628_;
goto v___jp_594_;
}
}
v___jp_636_:
{
if (lean_obj_tag(v_detail_x3f_396_) == 1)
{
lean_object* v_val_638_; lean_object* v___x_639_; lean_object* v_acc_640_; lean_object* v___x_641_; lean_object* v_acc_642_; uint8_t v___x_643_; 
v_val_638_ = lean_ctor_get(v_detail_x3f_396_, 0);
lean_inc(v_val_638_);
lean_dec_ref_known(v_detail_x3f_396_, 1);
v___x_639_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__6));
v_acc_640_ = lean_string_append(v___y_637_, v___x_639_);
v___x_641_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_642_ = lean_string_append(v_acc_640_, v___x_641_);
v___x_643_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_val_638_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = lean_string_append(v_acc_642_, v_val_638_);
lean_dec(v_val_638_);
v___x_645_ = lean_string_append(v___x_644_, v___x_641_);
v_acc_628_ = v___x_645_;
goto v___jp_627_;
}
else
{
lean_object* v___x_646_; lean_object* v___f_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_646_ = lean_string_utf8_byte_size(v_val_638_);
v___f_647_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___lam__3___boxed), 6, 2);
lean_closure_set(v___f_647_, 0, v___x_646_);
lean_closure_set(v___f_647_, 1, v_val_638_);
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_647_, v___x_648_, v_acc_642_, lean_box(0));
v___x_650_ = lean_string_append(v___x_649_, v___x_641_);
v_acc_628_ = v___x_650_;
goto v___jp_627_;
}
}
else
{
lean_dec(v_detail_x3f_396_);
v_acc_628_ = v___y_637_;
goto v___jp_627_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(lean_object* v___x_663_, lean_object* v___x_664_, lean_object* v_a_665_, lean_object* v_b_666_){
_start:
{
uint8_t v_decide_667_; 
v_decide_667_ = lean_nat_dec_eq(v_a_665_, v___x_663_);
if (v_decide_667_ == 0)
{
uint32_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_668_ = lean_string_utf8_get_fast(v___x_664_, v_a_665_);
v___x_669_ = lean_string_utf8_next_fast(v___x_664_, v_a_665_);
lean_dec(v_a_665_);
v___x_670_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_escapeAux(v_b_666_, v___x_668_);
v_a_665_ = v___x_669_;
v_b_666_ = v___x_670_;
goto _start;
}
else
{
lean_dec(v_a_665_);
return v_b_666_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg___boxed(lean_object* v___x_672_, lean_object* v___x_673_, lean_object* v_a_674_, lean_object* v_b_675_){
_start:
{
lean_object* v_res_676_; 
v_res_676_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_672_, v___x_673_, v_a_674_, v_b_675_);
lean_dec_ref(v___x_673_);
lean_dec(v___x_672_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast(lean_object* v_acc_677_, lean_object* v_items_678_, lean_object* v_i_679_){
_start:
{
lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___x_685_; lean_object* v_acc_687_; lean_object* v_acc_696_; uint8_t v___x_699_; 
v___x_685_ = lean_array_get_size(v_items_678_);
v___x_699_ = lean_nat_dec_lt(v_i_679_, v___x_685_);
if (v___x_699_ == 0)
{
lean_dec(v_i_679_);
return v_acc_677_;
}
else
{
lean_object* v___x_700_; lean_object* v_label_701_; lean_object* v_detail_x3f_702_; lean_object* v_documentation_x3f_703_; lean_object* v_kind_x3f_704_; lean_object* v_textEdit_x3f_705_; lean_object* v_sortText_x3f_706_; lean_object* v_data_x3f_707_; lean_object* v_tags_x3f_708_; lean_object* v_acc_710_; lean_object* v_acc_723_; lean_object* v___y_727_; lean_object* v___y_731_; lean_object* v___y_735_; lean_object* v_id_x3f_736_; lean_object* v_acc_737_; lean_object* v_pos_759_; lean_object* v_cPos_x3f_760_; lean_object* v_id_x3f_761_; lean_object* v___y_762_; lean_object* v_acc_777_; lean_object* v_acc_797_; lean_object* v_replace_811_; lean_object* v___y_812_; lean_object* v_acc_845_; lean_object* v_acc_894_; lean_object* v___y_904_; lean_object* v_value_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v_acc_926_; lean_object* v___y_935_; lean_object* v___x_948_; lean_object* v_acc_949_; lean_object* v___x_950_; lean_object* v_acc_951_; uint8_t v___x_952_; 
v___x_700_ = lean_array_fget_borrowed(v_items_678_, v_i_679_);
v_label_701_ = lean_ctor_get(v___x_700_, 0);
v_detail_x3f_702_ = lean_ctor_get(v___x_700_, 1);
v_documentation_x3f_703_ = lean_ctor_get(v___x_700_, 2);
v_kind_x3f_704_ = lean_ctor_get(v___x_700_, 3);
v_textEdit_x3f_705_ = lean_ctor_get(v___x_700_, 4);
v_sortText_x3f_706_ = lean_ctor_get(v___x_700_, 5);
v_data_x3f_707_ = lean_ctor_get(v___x_700_, 6);
v_tags_x3f_708_ = lean_ctor_get(v___x_700_, 7);
v___x_948_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__7));
v_acc_949_ = lean_string_append(v_acc_677_, v___x_948_);
v___x_950_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_951_ = lean_string_append(v_acc_949_, v___x_950_);
v___x_952_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_label_701_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = lean_string_append(v_acc_951_, v_label_701_);
v___x_954_ = lean_string_append(v___x_953_, v___x_950_);
v___y_935_ = v___x_954_;
goto v___jp_934_;
}
else
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_955_ = lean_string_utf8_byte_size(v_label_701_);
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_957_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_955_, v_label_701_, v___x_956_, v_acc_951_);
v___x_958_ = lean_string_append(v___x_957_, v___x_950_);
v___y_935_ = v___x_958_;
goto v___jp_934_;
}
v___jp_709_:
{
if (lean_obj_tag(v_tags_x3f_708_) == 1)
{
lean_object* v_val_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; 
v_val_711_ = lean_ctor_get(v_tags_x3f_708_, 0);
v___x_712_ = lean_unsigned_to_nat(0u);
v___x_713_ = lean_array_get_size(v_val_711_);
v___x_714_ = lean_nat_dec_lt(v___x_712_, v___x_713_);
if (v___x_714_ == 0)
{
v_acc_687_ = v_acc_710_;
goto v___jp_686_;
}
else
{
lean_object* v___x_715_; lean_object* v_acc_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_715_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__0));
v_acc_716_ = lean_string_append(v_acc_710_, v___x_715_);
v___x_717_ = lean_unsigned_to_nat(1u);
v___x_718_ = lean_nat_dec_eq(v___x_713_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v_acc_719_; 
v_acc_719_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast(v_acc_716_, v_val_711_, v___x_712_);
v_acc_696_ = v_acc_719_;
goto v___jp_695_;
}
else
{
lean_object* v___x_720_; lean_object* v_acc_721_; 
v___x_720_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressCompletionTagsFast___closed__0));
v_acc_721_ = lean_string_append(v_acc_716_, v___x_720_);
v_acc_696_ = v_acc_721_;
goto v___jp_695_;
}
}
}
else
{
v_acc_687_ = v_acc_710_;
goto v___jp_686_;
}
}
v___jp_722_:
{
lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_724_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0));
v___x_725_ = lean_string_append(v_acc_723_, v___x_724_);
v_acc_710_ = v___x_725_;
goto v___jp_709_;
}
v___jp_726_:
{
lean_object* v___x_728_; lean_object* v_acc_729_; 
v___x_728_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_729_ = lean_string_append(v___y_727_, v___x_728_);
v_acc_723_ = v_acc_729_;
goto v___jp_722_;
}
v___jp_730_:
{
lean_object* v___x_732_; lean_object* v_acc_733_; 
v___x_732_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_733_ = lean_string_append(v___y_731_, v___x_732_);
v_acc_723_ = v_acc_733_;
goto v___jp_722_;
}
v___jp_734_:
{
if (lean_obj_tag(v_id_x3f_736_) == 1)
{
lean_object* v_val_738_; lean_object* v_acc_739_; 
v_val_738_ = lean_ctor_get(v_id_x3f_736_, 0);
lean_inc(v_val_738_);
lean_dec_ref_known(v_id_x3f_736_, 1);
v_acc_739_ = lean_string_append(v_acc_737_, v___y_735_);
if (lean_obj_tag(v_val_738_) == 0)
{
lean_object* v_declName_740_; lean_object* v___x_741_; lean_object* v_acc_742_; lean_object* v___x_743_; uint8_t v___x_744_; 
v_declName_740_ = lean_ctor_get(v_val_738_, 0);
lean_inc(v_declName_740_);
lean_dec_ref_known(v_val_738_, 1);
v___x_741_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__2));
v_acc_742_ = lean_string_append(v_acc_739_, v___x_741_);
v___x_743_ = l_Lean_Name_toString(v_declName_740_, v___x_699_);
v___x_744_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_743_);
if (v___x_744_ == 0)
{
lean_object* v___x_745_; 
v___x_745_ = lean_string_append(v_acc_742_, v___x_743_);
lean_dec_ref(v___x_743_);
v___y_727_ = v___x_745_;
goto v___jp_726_;
}
else
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_746_ = lean_string_utf8_byte_size(v___x_743_);
v___x_747_ = lean_unsigned_to_nat(0u);
v___x_748_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_746_, v___x_743_, v___x_747_, v_acc_742_);
lean_dec_ref(v___x_743_);
v___y_727_ = v___x_748_;
goto v___jp_726_;
}
}
else
{
lean_object* v_id_749_; lean_object* v___x_750_; lean_object* v_acc_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v_id_749_ = lean_ctor_get(v_val_738_, 0);
lean_inc(v_id_749_);
lean_dec_ref_known(v_val_738_, 1);
v___x_750_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__3));
v_acc_751_ = lean_string_append(v_acc_739_, v___x_750_);
v___x_752_ = l_Lean_Name_toString(v_id_749_, v___x_699_);
v___x_753_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; 
v___x_754_ = lean_string_append(v_acc_751_, v___x_752_);
lean_dec_ref(v___x_752_);
v___y_731_ = v___x_754_;
goto v___jp_730_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_755_ = lean_string_utf8_byte_size(v___x_752_);
v___x_756_ = lean_unsigned_to_nat(0u);
v___x_757_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_755_, v___x_752_, v___x_756_, v_acc_751_);
lean_dec_ref(v___x_752_);
v___y_731_ = v___x_757_;
goto v___jp_730_;
}
}
}
else
{
lean_dec(v_id_x3f_736_);
v_acc_723_ = v_acc_737_;
goto v___jp_722_;
}
}
v___jp_758_:
{
lean_object* v_line_763_; lean_object* v_character_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v_acc_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v_acc_771_; 
v_line_763_ = lean_ctor_get(v_pos_759_, 0);
lean_inc(v_line_763_);
v_character_764_ = lean_ctor_get(v_pos_759_, 1);
lean_inc(v_character_764_);
lean_dec_ref(v_pos_759_);
v___x_765_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4));
v___x_766_ = lean_string_append(v___y_762_, v___x_765_);
v___x_767_ = l_Nat_reprFast(v_line_763_);
lean_dec(v_line_763_);
v_acc_768_ = lean_string_append(v___x_766_, v___x_767_);
lean_dec_ref(v___x_767_);
v___x_769_ = lean_string_append(v_acc_768_, v___x_765_);
v___x_770_ = l_Nat_reprFast(v_character_764_);
lean_dec(v_character_764_);
v_acc_771_ = lean_string_append(v___x_769_, v___x_770_);
lean_dec_ref(v___x_770_);
if (lean_obj_tag(v_cPos_x3f_760_) == 1)
{
lean_object* v_val_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v_acc_775_; 
v_val_772_ = lean_ctor_get(v_cPos_x3f_760_, 0);
lean_inc(v_val_772_);
lean_dec_ref_known(v_cPos_x3f_760_, 1);
v___x_773_ = lean_string_append(v_acc_771_, v___x_765_);
v___x_774_ = l_Nat_reprFast(v_val_772_);
lean_dec(v_val_772_);
v_acc_775_ = lean_string_append(v___x_773_, v___x_774_);
lean_dec_ref(v___x_774_);
v___y_735_ = v___x_765_;
v_id_x3f_736_ = v_id_x3f_761_;
v_acc_737_ = v_acc_775_;
goto v___jp_734_;
}
else
{
lean_dec(v_cPos_x3f_760_);
v___y_735_ = v___x_765_;
v_id_x3f_736_ = v_id_x3f_761_;
v_acc_737_ = v_acc_771_;
goto v___jp_734_;
}
}
v___jp_776_:
{
if (lean_obj_tag(v_data_x3f_707_) == 1)
{
lean_object* v_val_778_; lean_object* v_uri_779_; lean_object* v_pos_780_; lean_object* v_cPos_x3f_781_; lean_object* v_id_x3f_782_; lean_object* v___x_783_; lean_object* v_acc_784_; lean_object* v___x_785_; lean_object* v_acc_786_; lean_object* v___x_787_; lean_object* v_acc_788_; uint8_t v___x_789_; 
v_val_778_ = lean_ctor_get(v_data_x3f_707_, 0);
v_uri_779_ = lean_ctor_get(v_val_778_, 0);
v_pos_780_ = lean_ctor_get(v_val_778_, 1);
v_cPos_x3f_781_ = lean_ctor_get(v_val_778_, 2);
v_id_x3f_782_ = lean_ctor_get(v_val_778_, 3);
v___x_783_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__1));
v_acc_784_ = lean_string_append(v_acc_777_, v___x_783_);
v___x_785_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__5));
v_acc_786_ = lean_string_append(v_acc_784_, v___x_785_);
v___x_787_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_788_ = lean_string_append(v_acc_786_, v___x_787_);
v___x_789_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_uri_779_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = lean_string_append(v_acc_788_, v_uri_779_);
v___x_791_ = lean_string_append(v___x_790_, v___x_787_);
lean_inc(v_id_x3f_782_);
lean_inc(v_cPos_x3f_781_);
lean_inc_ref(v_pos_780_);
v_pos_759_ = v_pos_780_;
v_cPos_x3f_760_ = v_cPos_x3f_781_;
v_id_x3f_761_ = v_id_x3f_782_;
v___y_762_ = v___x_791_;
goto v___jp_758_;
}
else
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_792_ = lean_string_utf8_byte_size(v_uri_779_);
v___x_793_ = lean_unsigned_to_nat(0u);
v___x_794_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_792_, v_uri_779_, v___x_793_, v_acc_788_);
v___x_795_ = lean_string_append(v___x_794_, v___x_787_);
lean_inc(v_id_x3f_782_);
lean_inc(v_cPos_x3f_781_);
lean_inc_ref(v_pos_780_);
v_pos_759_ = v_pos_780_;
v_cPos_x3f_760_ = v_cPos_x3f_781_;
v_id_x3f_761_ = v_id_x3f_782_;
v___y_762_ = v___x_795_;
goto v___jp_758_;
}
}
else
{
v_acc_710_ = v_acc_777_;
goto v___jp_709_;
}
}
v___jp_796_:
{
if (lean_obj_tag(v_sortText_x3f_706_) == 1)
{
lean_object* v_val_798_; lean_object* v___x_799_; lean_object* v_acc_800_; lean_object* v___x_801_; lean_object* v_acc_802_; uint8_t v___x_803_; 
v_val_798_ = lean_ctor_get(v_sortText_x3f_706_, 0);
v___x_799_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__2));
v_acc_800_ = lean_string_append(v_acc_797_, v___x_799_);
v___x_801_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_802_ = lean_string_append(v_acc_800_, v___x_801_);
v___x_803_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_val_798_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = lean_string_append(v_acc_802_, v_val_798_);
v___x_805_ = lean_string_append(v___x_804_, v___x_801_);
v_acc_777_ = v___x_805_;
goto v___jp_776_;
}
else
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_806_ = lean_string_utf8_byte_size(v_val_798_);
v___x_807_ = lean_unsigned_to_nat(0u);
v___x_808_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_806_, v_val_798_, v___x_807_, v_acc_802_);
v___x_809_ = lean_string_append(v___x_808_, v___x_801_);
v_acc_777_ = v___x_809_;
goto v___jp_776_;
}
}
else
{
v_acc_777_ = v_acc_797_;
goto v___jp_776_;
}
}
v___jp_810_:
{
lean_object* v_end_813_; lean_object* v_start_814_; lean_object* v_line_815_; lean_object* v_character_816_; lean_object* v_line_817_; lean_object* v_character_818_; lean_object* v___x_819_; lean_object* v_acc_820_; lean_object* v___x_821_; lean_object* v_acc_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v_acc_832_; lean_object* v___x_833_; lean_object* v_acc_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_acc_841_; lean_object* v_acc_842_; lean_object* v___x_843_; 
v_end_813_ = lean_ctor_get(v_replace_811_, 1);
lean_inc_ref(v_end_813_);
v_start_814_ = lean_ctor_get(v_replace_811_, 0);
lean_inc_ref(v_start_814_);
lean_dec_ref(v_replace_811_);
v_line_815_ = lean_ctor_get(v_end_813_, 0);
lean_inc(v_line_815_);
v_character_816_ = lean_ctor_get(v_end_813_, 1);
lean_inc(v_character_816_);
lean_dec_ref(v_end_813_);
v_line_817_ = lean_ctor_get(v_start_814_, 0);
lean_inc(v_line_817_);
v_character_818_ = lean_ctor_get(v_start_814_, 1);
lean_inc(v_character_818_);
lean_dec_ref(v_start_814_);
v___x_819_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__0));
v_acc_820_ = lean_string_append(v___y_812_, v___x_819_);
v___x_821_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_822_ = lean_string_append(v_acc_820_, v___x_821_);
v___x_823_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_824_ = lean_string_append(v_acc_822_, v___x_823_);
v___x_825_ = l_Nat_reprFast(v_character_816_);
lean_dec(v_character_816_);
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
lean_dec_ref(v___x_825_);
v___x_827_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_828_ = lean_string_append(v___x_826_, v___x_827_);
v___x_829_ = l_Nat_reprFast(v_line_815_);
lean_dec(v_line_815_);
v___x_830_ = lean_string_append(v___x_828_, v___x_829_);
lean_dec_ref(v___x_829_);
v___x_831_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_832_ = lean_string_append(v___x_830_, v___x_831_);
v___x_833_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_834_ = lean_string_append(v_acc_832_, v___x_833_);
v___x_835_ = lean_string_append(v_acc_834_, v___x_823_);
v___x_836_ = l_Nat_reprFast(v_character_818_);
lean_dec(v_character_818_);
v___x_837_ = lean_string_append(v___x_835_, v___x_836_);
lean_dec_ref(v___x_836_);
v___x_838_ = lean_string_append(v___x_837_, v___x_827_);
v___x_839_ = l_Nat_reprFast(v_line_817_);
lean_dec(v_line_817_);
v___x_840_ = lean_string_append(v___x_838_, v___x_839_);
lean_dec_ref(v___x_839_);
v_acc_841_ = lean_string_append(v___x_840_, v___x_831_);
v_acc_842_ = lean_string_append(v_acc_841_, v___x_831_);
v___x_843_ = lean_string_append(v_acc_842_, v___x_831_);
v_acc_797_ = v___x_843_;
goto v___jp_796_;
}
v___jp_844_:
{
if (lean_obj_tag(v_textEdit_x3f_705_) == 1)
{
lean_object* v_val_846_; lean_object* v_insert_847_; lean_object* v_end_848_; lean_object* v_start_849_; lean_object* v_newText_850_; lean_object* v_replace_851_; lean_object* v_line_852_; lean_object* v_character_853_; lean_object* v_line_854_; lean_object* v_character_855_; lean_object* v___x_856_; lean_object* v_acc_857_; lean_object* v___x_858_; lean_object* v_acc_859_; lean_object* v___x_860_; lean_object* v_acc_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v_acc_871_; lean_object* v___x_872_; lean_object* v_acc_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v_acc_880_; lean_object* v_acc_881_; lean_object* v___x_882_; lean_object* v_acc_883_; lean_object* v___x_884_; lean_object* v_acc_885_; uint8_t v___x_886_; 
v_val_846_ = lean_ctor_get(v_textEdit_x3f_705_, 0);
v_insert_847_ = lean_ctor_get(v_val_846_, 1);
v_end_848_ = lean_ctor_get(v_insert_847_, 1);
v_start_849_ = lean_ctor_get(v_insert_847_, 0);
v_newText_850_ = lean_ctor_get(v_val_846_, 0);
v_replace_851_ = lean_ctor_get(v_val_846_, 2);
v_line_852_ = lean_ctor_get(v_end_848_, 0);
v_character_853_ = lean_ctor_get(v_end_848_, 1);
v_line_854_ = lean_ctor_get(v_start_849_, 0);
v_character_855_ = lean_ctor_get(v_start_849_, 1);
v___x_856_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__3));
v_acc_857_ = lean_string_append(v_acc_845_, v___x_856_);
v___x_858_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__1));
v_acc_859_ = lean_string_append(v_acc_857_, v___x_858_);
v___x_860_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__0));
v_acc_861_ = lean_string_append(v_acc_859_, v___x_860_);
v___x_862_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__0));
v___x_863_ = lean_string_append(v_acc_861_, v___x_862_);
v___x_864_ = l_Nat_reprFast(v_character_853_);
v___x_865_ = lean_string_append(v___x_863_, v___x_864_);
lean_dec_ref(v___x_864_);
v___x_866_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressPositionFast___closed__1));
v___x_867_ = lean_string_append(v___x_865_, v___x_866_);
v___x_868_ = l_Nat_reprFast(v_line_852_);
v___x_869_ = lean_string_append(v___x_867_, v___x_868_);
lean_dec_ref(v___x_868_);
v___x_870_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v_acc_871_ = lean_string_append(v___x_869_, v___x_870_);
v___x_872_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressRangeFast___closed__1));
v_acc_873_ = lean_string_append(v_acc_871_, v___x_872_);
v___x_874_ = lean_string_append(v_acc_873_, v___x_862_);
v___x_875_ = l_Nat_reprFast(v_character_855_);
v___x_876_ = lean_string_append(v___x_874_, v___x_875_);
lean_dec_ref(v___x_875_);
v___x_877_ = lean_string_append(v___x_876_, v___x_866_);
v___x_878_ = l_Nat_reprFast(v_line_854_);
v___x_879_ = lean_string_append(v___x_877_, v___x_878_);
lean_dec_ref(v___x_878_);
v_acc_880_ = lean_string_append(v___x_879_, v___x_870_);
v_acc_881_ = lean_string_append(v_acc_880_, v___x_870_);
v___x_882_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressEditFast___closed__2));
v_acc_883_ = lean_string_append(v_acc_881_, v___x_882_);
v___x_884_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_885_ = lean_string_append(v_acc_883_, v___x_884_);
v___x_886_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_newText_850_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_887_ = lean_string_append(v_acc_885_, v_newText_850_);
v___x_888_ = lean_string_append(v___x_887_, v___x_884_);
lean_inc_ref(v_replace_851_);
v_replace_811_ = v_replace_851_;
v___y_812_ = v___x_888_;
goto v___jp_810_;
}
else
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_889_ = lean_string_utf8_byte_size(v_newText_850_);
v___x_890_ = lean_unsigned_to_nat(0u);
v___x_891_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_889_, v_newText_850_, v___x_890_, v_acc_885_);
v___x_892_ = lean_string_append(v___x_891_, v___x_884_);
lean_inc_ref(v_replace_851_);
v_replace_811_ = v_replace_851_;
v___y_812_ = v___x_892_;
goto v___jp_810_;
}
}
else
{
v_acc_797_ = v_acc_845_;
goto v___jp_796_;
}
}
v___jp_893_:
{
if (lean_obj_tag(v_kind_x3f_704_) == 1)
{
lean_object* v_val_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v_acc_902_; 
v_val_895_ = lean_ctor_get(v_kind_x3f_704_, 0);
v___x_896_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__4));
v___x_897_ = lean_string_append(v_acc_894_, v___x_896_);
v___x_898_ = lean_obj_tag_nat(v_val_895_);
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = lean_nat_add(v___x_898_, v___x_899_);
v___x_901_ = l_Nat_reprFast(v___x_900_);
lean_dec(v___x_900_);
v_acc_902_ = lean_string_append(v___x_897_, v___x_901_);
lean_dec_ref(v___x_901_);
v_acc_845_ = v_acc_902_;
goto v___jp_844_;
}
else
{
v_acc_845_ = v_acc_894_;
goto v___jp_844_;
}
}
v___jp_903_:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_906_ = lean_string_append(v___y_904_, v___x_905_);
v_acc_894_ = v___x_906_;
goto v___jp_893_;
}
v___jp_907_:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v_acc_915_; lean_object* v___x_916_; lean_object* v_acc_917_; uint8_t v___x_918_; 
v___x_911_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__1));
v___x_912_ = lean_string_append(v___y_909_, v___x_911_);
v___x_913_ = lean_string_append(v___x_912_, v___y_910_);
v___x_914_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__2));
v_acc_915_ = lean_string_append(v___x_913_, v___x_914_);
v___x_916_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_917_ = lean_string_append(v_acc_915_, v___x_916_);
v___x_918_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_value_908_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_919_ = lean_string_append(v_acc_917_, v_value_908_);
lean_dec_ref(v_value_908_);
v___x_920_ = lean_string_append(v___x_919_, v___x_916_);
v___y_904_ = v___x_920_;
goto v___jp_903_;
}
else
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_921_ = lean_string_utf8_byte_size(v_value_908_);
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_921_, v_value_908_, v___x_922_, v_acc_917_);
lean_dec_ref(v_value_908_);
v___x_924_ = lean_string_append(v___x_923_, v___x_916_);
v___y_904_ = v___x_924_;
goto v___jp_903_;
}
}
v___jp_925_:
{
if (lean_obj_tag(v_documentation_x3f_703_) == 1)
{
lean_object* v_val_927_; uint8_t v_kind_928_; lean_object* v_value_929_; lean_object* v___x_930_; lean_object* v_acc_931_; 
v_val_927_ = lean_ctor_get(v_documentation_x3f_703_, 0);
v_kind_928_ = lean_ctor_get_uint8(v_val_927_, sizeof(void*)*1);
v_value_929_ = lean_ctor_get(v_val_927_, 0);
v___x_930_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__5));
v_acc_931_ = lean_string_append(v_acc_926_, v___x_930_);
if (v_kind_928_ == 0)
{
lean_object* v___x_932_; 
v___x_932_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__3));
lean_inc_ref(v_value_929_);
v_value_908_ = v_value_929_;
v___y_909_ = v_acc_931_;
v___y_910_ = v___x_932_;
goto v___jp_907_;
}
else
{
lean_object* v___x_933_; 
v___x_933_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__4));
lean_inc_ref(v_value_929_);
v_value_908_ = v_value_929_;
v___y_909_ = v_acc_931_;
v___y_910_ = v___x_933_;
goto v___jp_907_;
}
}
else
{
v_acc_894_ = v_acc_926_;
goto v___jp_893_;
}
}
v___jp_934_:
{
if (lean_obj_tag(v_detail_x3f_702_) == 1)
{
lean_object* v_val_936_; lean_object* v___x_937_; lean_object* v_acc_938_; lean_object* v___x_939_; lean_object* v_acc_940_; uint8_t v___x_941_; 
v_val_936_ = lean_ctor_get(v_detail_x3f_702_, 0);
v___x_937_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemFast___closed__6));
v_acc_938_ = lean_string_append(v___y_935_, v___x_937_);
v___x_939_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__1));
v_acc_940_ = lean_string_append(v_acc_938_, v___x_939_);
v___x_941_ = l___private_Lean_Data_Json_Printer_0__Lean_Json_needEscape(v_val_936_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = lean_string_append(v_acc_940_, v_val_936_);
v___x_943_ = lean_string_append(v___x_942_, v___x_939_);
v_acc_926_ = v___x_943_;
goto v___jp_925_;
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_944_ = lean_string_utf8_byte_size(v_val_936_);
v___x_945_ = lean_unsigned_to_nat(0u);
v___x_946_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_944_, v_val_936_, v___x_945_, v_acc_940_);
v___x_947_ = lean_string_append(v___x_946_, v___x_939_);
v_acc_926_ = v___x_947_;
goto v___jp_925_;
}
}
else
{
v_acc_926_ = v___y_935_;
goto v___jp_925_;
}
}
}
v___jp_680_:
{
lean_object* v___x_683_; 
v___x_683_ = lean_nat_add(v_i_679_, v___y_681_);
lean_dec(v_i_679_);
v_acc_677_ = v___y_682_;
v_i_679_ = v___x_683_;
goto _start;
}
v___jp_686_:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_688_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressMarkupContentFast___closed__0));
v___x_689_ = lean_string_append(v_acc_687_, v___x_688_);
v___x_690_ = lean_unsigned_to_nat(1u);
v___x_691_ = lean_nat_sub(v___x_685_, v___x_690_);
v___x_692_ = lean_nat_dec_lt(v_i_679_, v___x_691_);
lean_dec(v___x_691_);
if (v___x_692_ == 0)
{
v___y_681_ = v___x_690_;
v___y_682_ = v___x_689_;
goto v___jp_680_;
}
else
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__4));
v___x_694_ = lean_string_append(v___x_689_, v___x_693_);
v___y_681_ = v___x_690_;
v___y_682_ = v___x_694_;
goto v___jp_680_;
}
}
v___jp_695_:
{
lean_object* v___x_697_; lean_object* v_acc_698_; 
v___x_697_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemDataFast___closed__0));
v_acc_698_ = lean_string_append(v_acc_696_, v___x_697_);
v_acc_687_ = v_acc_698_;
goto v___jp_686_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast___boxed(lean_object* v_acc_959_, lean_object* v_items_960_, lean_object* v_i_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast(v_acc_959_, v_items_960_, v_i_961_);
lean_dec_ref(v_items_960_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0(lean_object* v___x_963_, lean_object* v___x_964_, lean_object* v___x_965_, lean_object* v_inst_966_, lean_object* v_R_967_, lean_object* v_a_968_, lean_object* v_b_969_, lean_object* v_c_970_){
_start:
{
lean_object* v___x_971_; 
v___x_971_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___redArg(v___x_964_, v___x_965_, v_a_968_, v_b_969_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0___boxed(lean_object* v___x_972_, lean_object* v___x_973_, lean_object* v___x_974_, lean_object* v_inst_975_, lean_object* v_R_976_, lean_object* v_a_977_, lean_object* v_b_978_, lean_object* v_c_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast_spec__0(v___x_972_, v___x_973_, v___x_974_, v_inst_975_, v_R_976_, v_a_977_, v_b_978_, v_c_979_);
lean_dec_ref(v___x_974_);
lean_dec(v___x_973_);
lean_dec_ref(v___x_972_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast(lean_object* v_l_986_){
_start:
{
uint8_t v_isIncomplete_987_; lean_object* v_items_988_; lean_object* v___x_989_; lean_object* v___y_991_; 
v_isIncomplete_987_ = lean_ctor_get_uint8(v_l_986_, sizeof(void*)*1);
v_items_988_ = lean_ctor_get(v_l_986_, 0);
v___x_989_ = ((lean_object*)(l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__0));
if (v_isIncomplete_987_ == 0)
{
lean_object* v___x_999_; 
v___x_999_ = ((lean_object*)(l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__3));
v___y_991_ = v___x_999_;
goto v___jp_990_;
}
else
{
lean_object* v___x_1000_; 
v___x_1000_ = ((lean_object*)(l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__4));
v___y_991_ = v___x_1000_;
goto v___jp_990_;
}
v___jp_990_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v_acc_994_; lean_object* v___x_995_; lean_object* v_acc_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_992_ = lean_string_append(v___x_989_, v___y_991_);
v___x_993_ = ((lean_object*)(l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__1));
v_acc_994_ = lean_string_append(v___x_992_, v___x_993_);
v___x_995_ = lean_unsigned_to_nat(0u);
v_acc_996_ = l___private_Lean_Server_Completion_CompletionItemCompression_0__Lean_Lsp_ResolvableCompletionList_compressItemsFast(v_acc_994_, v_items_988_, v___x_995_);
v___x_997_ = ((lean_object*)(l_Lean_Lsp_ResolvableCompletionList_compressFast___closed__2));
v___x_998_ = lean_string_append(v_acc_996_, v___x_997_);
return v___x_998_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ResolvableCompletionList_compressFast___boxed(lean_object* v_l_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Lean_Lsp_ResolvableCompletionList_compressFast(v_l_1001_);
lean_dec_ref(v_l_1001_);
return v_res_1002_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_LanguageFeatures(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion_CompletionItemCompression(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_LanguageFeatures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion_CompletionItemCompression(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_LanguageFeatures(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion_CompletionItemCompression(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_LanguageFeatures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionItemCompression(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion_CompletionItemCompression(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion_CompletionItemCompression(builtin);
}
#ifdef __cplusplus
}
#endif
