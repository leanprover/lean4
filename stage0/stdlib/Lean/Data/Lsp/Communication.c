// Lean compiler output
// Module: Lean.Data.Lsp.Communication
// Imports: public import Lean.Data.JsonRpc import Init.Data.String.TakeDrop import Init.Data.String.Search import Init.Data.Iterators.Consumers.Collect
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
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Json_Structured_toJson(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
uint8_t l_String_Slice_beq(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_Slice_intercalate(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_slice_to_nat(lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readResponseAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_toStructured_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readNotificationAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readMessage(lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readUTF8(lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readRequestAs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__0_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\r\n"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__1_value;
static const lean_ctor_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__2 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__2_value;
static const lean_array_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__3 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__0_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "seq_num"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___boxed(lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Invalid header field: "};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__0_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 176, .m_capacity = 176, .m_length = 175, .m_data = "A Lean 3 request was received. Please ensure that your editor has a Lean 4 compatible extension installed. For VSCode, this is\n\n    https://github.com/leanprover/vscode-lean4 "};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__1_value;
static lean_once_cell_t l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Stream was closed"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__3 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__3_value;
static lean_once_cell_t l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0_value;
static const lean_string_object l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1_value;
static const lean_string_object l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__0 = (const lean_object*)&l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__0_value;
static const lean_string_object l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__1 = (const lean_object*)&l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__1_value;
static const lean_string_object l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__2 = (const lean_object*)&l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Content-Length"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__0_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "No Content-Length field in header: "};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__1_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Content-Length header field value '"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__2 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__2_value;
static const lean_string_object l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "' is not a Nat"};
static const lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__3 = (const lean_object*)&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readLspMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Cannot read LSP message: "};
static const lean_object* l_Lean_IO_FS_Stream_readLspMessage___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readLspMessage___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspMessage(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspMessage___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspMessageAsString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspMessageAsString___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readLspRequestAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Cannot read LSP request: "};
static const lean_object* l_Lean_IO_FS_Stream_readLspRequestAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readLspRequestAs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspRequestAs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspRequestAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspRequestAs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspRequestAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Cannot read LSP notification: "};
static const lean_object* l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspNotificationAs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspNotificationAs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspNotificationAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readLspResponseAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Cannot read LSP response: "};
static const lean_object* l_Lean_IO_FS_Stream_readLspResponseAs___redArg___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readLspResponseAs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspResponseAs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspResponseAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspResponseAs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspResponseAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Content-Length: "};
static const lean_object* l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__0_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\r\n\r\n"};
static const lean_object* l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__1 = (const lean_object*)&l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeSerializedLspMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeSerializedLspMessage___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "jsonrpc"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__0_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "2.0"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__1 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__1_value;
static const lean_ctor_object l_Lean_IO_FS_Stream_writeLspMessage___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__1_value)}};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__2 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__2_value;
static const lean_ctor_object l_Lean_IO_FS_Stream_writeLspMessage___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__0_value),((lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__2_value)}};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__3 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__3_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__4 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__4_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "method"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__5 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__5_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "params"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__6 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__6_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "result"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__7 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__7_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__8 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__8_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__9 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__9_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__10 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__10_value;
static const lean_string_object l_Lean_IO_FS_Stream_writeLspMessage___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "code"};
static const lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__11 = (const lean_object*)&l_Lean_IO_FS_Stream_writeLspMessage___closed__11_value;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__12;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__13;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__14;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__15;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__16;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__17;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__18;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__19;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__20;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__21;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__22;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__23;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__24;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__25;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__26;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__27;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__28;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__29;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__30;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__31;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__32;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__33;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__34;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__35;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__36;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__37;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__38;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__39;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__40;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__41;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__42;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__43;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__44;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__45;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__46;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__47;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__48;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__49;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__50;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__51;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__52;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__53;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__54;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__55;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__56;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__57;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__58;
static lean_once_cell_t l_Lean_IO_FS_Stream_writeLspMessage___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_writeLspMessage___closed__59;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspMessage___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponse___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponse(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseError___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseErrorWithData(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_6_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1));
v___x_7_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_6_);
return v___x_7_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_8_ = lean_unsigned_to_nat(0u);
v___x_9_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__2);
v___x_10_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1));
v___x_11_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_9_);
lean_ctor_set(v___x_11_, 2, v___x_8_);
lean_ctor_set(v___x_11_, 3, v___x_8_);
return v___x_11_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3, &l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__3);
v___x_13_ = lean_unsigned_to_nat(0u);
v___x_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
lean_ctor_set(v___x_14_, 1, v___x_12_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg(){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4, &l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__4);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___boxed(lean_object* v___dummy_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg();
return v_res_18_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0(void){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg();
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0(lean_object* v_s_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___boxed(lean_object* v_s_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0(v_s_22_);
lean_dec_ref(v_s_22_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg(lean_object* v_s_24_, lean_object* v___x_25_, lean_object* v___x_26_, lean_object* v_a_27_, lean_object* v_b_28_){
_start:
{
lean_object* v_it_30_; lean_object* v_startInclusive_31_; lean_object* v_endExclusive_32_; 
if (!lean_is_scalar(v_a_27_))
{
lean_object* v_currPos_36_; lean_object* v_searcher_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_141_; 
v_currPos_36_ = lean_ctor_get(v_a_27_, 0);
v_searcher_37_ = lean_ctor_get(v_a_27_, 1);
v_isSharedCheck_141_ = !lean_is_exclusive(v_a_27_);
if (v_isSharedCheck_141_ == 0)
{
v___x_39_ = v_a_27_;
v_isShared_40_ = v_isSharedCheck_141_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_searcher_37_);
lean_inc(v_currPos_36_);
lean_dec(v_a_27_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_141_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v_it_42_; lean_object* v_it_48_; lean_object* v_startPos_49_; lean_object* v_endPos_50_; 
switch(lean_obj_tag(v_searcher_37_))
{
case 0:
{
lean_object* v_pos_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_75_; 
lean_del_object(v___x_39_);
v_pos_63_ = lean_ctor_get(v_searcher_37_, 0);
v_isSharedCheck_75_ = !lean_is_exclusive(v_searcher_37_);
if (v_isSharedCheck_75_ == 0)
{
v___x_65_ = v_searcher_37_;
v_isShared_66_ = v_isSharedCheck_75_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_pos_63_);
lean_dec(v_searcher_37_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_75_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v_startInclusive_67_; lean_object* v_endExclusive_68_; lean_object* v___x_69_; uint8_t v_decide_70_; 
v_startInclusive_67_ = lean_ctor_get(v___x_25_, 1);
v_endExclusive_68_ = lean_ctor_get(v___x_25_, 2);
v___x_69_ = lean_nat_sub(v_endExclusive_68_, v_startInclusive_67_);
v_decide_70_ = lean_nat_dec_eq(v_pos_63_, v___x_69_);
lean_dec(v___x_69_);
if (v_decide_70_ == 0)
{
lean_object* v___x_72_; 
lean_inc(v_pos_63_);
if (v_isShared_66_ == 0)
{
lean_ctor_set_tag(v___x_65_, 1);
v___x_72_ = v___x_65_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_pos_63_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_inc(v_pos_63_);
v_it_48_ = v___x_72_;
v_startPos_49_ = v_pos_63_;
v_endPos_50_ = v_pos_63_;
goto v___jp_47_;
}
}
else
{
lean_object* v___x_74_; 
lean_del_object(v___x_65_);
v___x_74_ = lean_box(3);
lean_inc(v_pos_63_);
v_it_48_ = v___x_74_;
v_startPos_49_ = v_pos_63_;
v_endPos_50_ = v_pos_63_;
goto v___jp_47_;
}
}
}
case 1:
{
lean_object* v_pos_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_84_; 
v_pos_76_ = lean_ctor_get(v_searcher_37_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v_searcher_37_);
if (v_isSharedCheck_84_ == 0)
{
v___x_78_ = v_searcher_37_;
v_isShared_79_ = v_isSharedCheck_84_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_pos_76_);
lean_dec(v_searcher_37_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_84_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_80_ = lean_string_utf8_next_fast(v_s_24_, v_pos_76_);
lean_dec(v_pos_76_);
if (v_isShared_79_ == 0)
{
lean_ctor_set_tag(v___x_78_, 0);
lean_ctor_set(v___x_78_, 0, v___x_80_);
v___x_82_ = v___x_78_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_80_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
v_it_42_ = v___x_82_;
goto v___jp_41_;
}
}
}
case 2:
{
lean_object* v_needle_85_; lean_object* v_table_86_; lean_object* v_stackPos_87_; lean_object* v_needlePos_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_140_; 
v_needle_85_ = lean_ctor_get(v_searcher_37_, 0);
v_table_86_ = lean_ctor_get(v_searcher_37_, 1);
v_stackPos_87_ = lean_ctor_get(v_searcher_37_, 2);
v_needlePos_88_ = lean_ctor_get(v_searcher_37_, 3);
v_isSharedCheck_140_ = !lean_is_exclusive(v_searcher_37_);
if (v_isSharedCheck_140_ == 0)
{
v___x_90_ = v_searcher_37_;
v_isShared_91_ = v_isSharedCheck_140_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_needlePos_88_);
lean_inc(v_stackPos_87_);
lean_inc(v_table_86_);
lean_inc(v_needle_85_);
lean_dec(v_searcher_37_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_140_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v_str_92_; lean_object* v_startInclusive_93_; lean_object* v_endExclusive_94_; lean_object* v_basePos_95_; lean_object* v___x_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_str_92_ = lean_ctor_get(v_needle_85_, 0);
v_startInclusive_93_ = lean_ctor_get(v_needle_85_, 1);
v_endExclusive_94_ = lean_ctor_get(v_needle_85_, 2);
v_basePos_95_ = lean_nat_sub(v_stackPos_87_, v_needlePos_88_);
v___x_96_ = lean_nat_sub(v_endExclusive_94_, v_startInclusive_93_);
v___x_97_ = lean_nat_add(v_basePos_95_, v___x_96_);
v___x_98_ = lean_nat_dec_le(v___x_97_, v___x_26_);
lean_dec(v___x_97_);
if (v___x_98_ == 0)
{
uint8_t v___x_99_; 
lean_dec(v___x_96_);
lean_del_object(v___x_90_);
lean_dec(v_needlePos_88_);
lean_dec(v_stackPos_87_);
lean_dec_ref(v_table_86_);
lean_dec_ref(v_needle_85_);
v___x_99_ = lean_nat_dec_lt(v_basePos_95_, v___x_26_);
lean_dec(v_basePos_95_);
if (v___x_99_ == 0)
{
lean_del_object(v___x_39_);
goto v___jp_61_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_box(3);
v_it_42_ = v___x_100_;
goto v___jp_41_;
}
}
else
{
uint8_t v_stackByte_101_; lean_object* v___x_102_; uint8_t v_patByte_103_; uint8_t v___x_104_; 
lean_dec(v_basePos_95_);
lean_inc(v_stackPos_87_);
v_stackByte_101_ = lean_string_get_byte_fast(v_s_24_, v_stackPos_87_);
v___x_102_ = lean_nat_add(v_startInclusive_93_, v_needlePos_88_);
v_patByte_103_ = lean_string_get_byte_fast(v_str_92_, v___x_102_);
v___x_104_ = lean_uint8_dec_eq(v_stackByte_101_, v_patByte_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; uint8_t v_decide_106_; 
lean_dec(v___x_96_);
v___x_105_ = lean_unsigned_to_nat(0u);
v_decide_106_ = lean_nat_dec_eq(v_needlePos_88_, v___x_105_);
if (v_decide_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v_newNeedlePos_109_; uint8_t v___x_110_; 
v___x_107_ = lean_unsigned_to_nat(1u);
v___x_108_ = lean_nat_sub(v_needlePos_88_, v___x_107_);
lean_dec(v_needlePos_88_);
v_newNeedlePos_109_ = lean_array_fget_borrowed(v_table_86_, v___x_108_);
lean_dec(v___x_108_);
v___x_110_ = lean_nat_dec_eq(v_newNeedlePos_109_, v___x_105_);
if (v___x_110_ == 0)
{
lean_object* v___x_112_; 
lean_inc(v_newNeedlePos_109_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 3, v_newNeedlePos_109_);
v___x_112_ = v___x_90_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_needle_85_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_table_86_);
lean_ctor_set(v_reuseFailAlloc_113_, 2, v_stackPos_87_);
lean_ctor_set(v_reuseFailAlloc_113_, 3, v_newNeedlePos_109_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
v_it_42_ = v___x_112_;
goto v___jp_41_;
}
}
else
{
lean_object* v_nextStackPos_114_; lean_object* v___x_116_; 
v_nextStackPos_114_ = l_String_Slice_posGE___redArg(v___x_25_, v_stackPos_87_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 3, v___x_105_);
lean_ctor_set(v___x_90_, 2, v_nextStackPos_114_);
v___x_116_ = v___x_90_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_needle_85_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_table_86_);
lean_ctor_set(v_reuseFailAlloc_117_, 2, v_nextStackPos_114_);
lean_ctor_set(v_reuseFailAlloc_117_, 3, v___x_105_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
v_it_42_ = v___x_116_;
goto v___jp_41_;
}
}
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v_nextStackPos_120_; lean_object* v___x_122_; 
lean_dec(v_needlePos_88_);
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_add(v_stackPos_87_, v___x_118_);
lean_dec(v_stackPos_87_);
v_nextStackPos_120_ = l_String_Slice_posGE___redArg(v___x_25_, v___x_119_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 3, v___x_105_);
lean_ctor_set(v___x_90_, 2, v_nextStackPos_120_);
v___x_122_ = v___x_90_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_needle_85_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_table_86_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_nextStackPos_120_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v___x_105_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
v_it_42_ = v___x_122_;
goto v___jp_41_;
}
}
}
else
{
lean_object* v___x_124_; lean_object* v_nextStackPos_125_; lean_object* v_nextNeedlePos_126_; uint8_t v_decide_127_; 
lean_del_object(v___x_39_);
v___x_124_ = lean_unsigned_to_nat(1u);
v_nextStackPos_125_ = lean_nat_add(v_stackPos_87_, v___x_124_);
lean_dec(v_stackPos_87_);
v_nextNeedlePos_126_ = lean_nat_add(v_needlePos_88_, v___x_124_);
lean_dec(v_needlePos_88_);
v_decide_127_ = lean_nat_dec_eq(v_nextNeedlePos_126_, v___x_96_);
lean_dec(v___x_96_);
if (v_decide_127_ == 0)
{
lean_object* v___x_129_; 
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 3, v_nextNeedlePos_126_);
lean_ctor_set(v___x_90_, 2, v_nextStackPos_125_);
v___x_129_ = v___x_90_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_needle_85_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_table_86_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_nextStackPos_125_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v_nextNeedlePos_126_);
v___x_129_ = v_reuseFailAlloc_132_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v_currPos_36_);
lean_ctor_set(v___x_130_, 1, v___x_129_);
v_a_27_ = v___x_130_;
goto _start;
}
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_138_; 
v___x_133_ = lean_nat_sub(v_nextStackPos_125_, v_nextNeedlePos_126_);
lean_dec(v_nextNeedlePos_126_);
v___x_134_ = l_String_Slice_pos_x21(v___x_25_, v___x_133_);
lean_dec(v___x_133_);
v___x_135_ = l_String_Slice_pos_x21(v___x_25_, v_nextStackPos_125_);
v___x_136_ = lean_unsigned_to_nat(0u);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 3, v___x_136_);
lean_ctor_set(v___x_90_, 2, v_nextStackPos_125_);
v___x_138_ = v___x_90_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_needle_85_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_table_86_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_nextStackPos_125_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v___x_136_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
v_it_48_ = v___x_138_;
v_startPos_49_ = v___x_134_;
v_endPos_50_ = v___x_135_;
goto v___jp_47_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_39_);
goto v___jp_61_;
}
default: LEAN_UNREACHABLE();
}
v___jp_41_:
{
lean_object* v___x_44_; 
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 1, v_it_42_);
v___x_44_ = v___x_39_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_currPos_36_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v_it_42_);
v___x_44_ = v_reuseFailAlloc_46_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
v_a_27_ = v___x_44_;
goto _start;
}
}
v___jp_47_:
{
lean_object* v_slice_51_; lean_object* v_startInclusive_52_; lean_object* v_endExclusive_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_60_; 
v_slice_51_ = l_String_Slice_subslice_x21(v___x_25_, v_currPos_36_, v_startPos_49_);
v_startInclusive_52_ = lean_ctor_get(v_slice_51_, 0);
v_endExclusive_53_ = lean_ctor_get(v_slice_51_, 1);
v_isSharedCheck_60_ = !lean_is_exclusive(v_slice_51_);
if (v_isSharedCheck_60_ == 0)
{
v___x_55_ = v_slice_51_;
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_endExclusive_53_);
lean_inc(v_startInclusive_52_);
lean_dec(v_slice_51_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_60_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v_nextIt_58_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v_it_48_);
lean_ctor_set(v___x_55_, 0, v_endPos_50_);
v_nextIt_58_ = v___x_55_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_endPos_50_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_it_48_);
v_nextIt_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
v_it_30_ = v_nextIt_58_;
v_startInclusive_31_ = v_startInclusive_52_;
v_endExclusive_32_ = v_endExclusive_53_;
goto v___jp_29_;
}
}
}
v___jp_61_:
{
lean_object* v___x_62_; 
v___x_62_ = lean_box(1);
lean_inc(v___x_26_);
v_it_30_ = v___x_62_;
v_startInclusive_31_ = v_currPos_36_;
v_endExclusive_32_ = v___x_26_;
goto v___jp_29_;
}
}
}
else
{
lean_dec(v___x_26_);
lean_dec_ref(v_s_24_);
return v_b_28_;
}
v___jp_29_:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
lean_inc_ref(v_s_24_);
v___x_33_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_33_, 0, v_s_24_);
lean_ctor_set(v___x_33_, 1, v_startInclusive_31_);
lean_ctor_set(v___x_33_, 2, v_endExclusive_32_);
v___x_34_ = lean_array_push(v_b_28_, v___x_33_);
v_a_27_ = v_it_30_;
v_b_28_ = v___x_34_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg___boxed(lean_object* v_s_142_, lean_object* v___x_143_, lean_object* v___x_144_, lean_object* v_a_145_, lean_object* v_b_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg(v_s_142_, v___x_143_, v___x_144_, v_a_145_, v_b_146_);
lean_dec_ref(v___x_143_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField(lean_object* v_s_156_){
_start:
{
lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__0));
v___x_158_ = lean_string_dec_eq(v_s_156_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_159_ = lean_unsigned_to_nat(2u);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = lean_string_utf8_byte_size(v_s_156_);
lean_inc_ref_n(v_s_156_, 2);
v___x_162_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_162_, 0, v_s_156_);
lean_ctor_set(v___x_162_, 1, v___x_160_);
lean_ctor_set(v___x_162_, 2, v___x_161_);
v___x_163_ = l_String_Slice_Pos_prevn(v___x_162_, v___x_161_, v___x_159_);
lean_dec_ref_known(v___x_162_, 3);
lean_inc(v___x_163_);
v___x_164_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_164_, 0, v_s_156_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
lean_ctor_set(v___x_164_, 2, v___x_161_);
v___x_165_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__2));
v___x_166_ = l_String_Slice_beq(v___x_164_, v___x_165_);
lean_dec_ref_known(v___x_164_, 3);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
lean_dec(v___x_163_);
lean_dec_ref(v_s_156_);
v___x_167_ = lean_box(0);
return v___x_167_;
}
else
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
lean_inc(v___x_163_);
lean_inc_ref(v_s_156_);
v___x_168_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_168_, 0, v_s_156_);
lean_ctor_set(v___x_168_, 1, v___x_160_);
lean_ctor_set(v___x_168_, 2, v___x_163_);
v___x_169_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___closed__0);
v___x_170_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__3));
v___x_171_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg(v_s_156_, v___x_168_, v___x_163_, v___x_169_, v___x_170_);
lean_dec_ref_known(v___x_168_, 3);
v___x_172_ = lean_array_to_list(v___x_171_);
if (!lean_is_scalar(v___x_172_))
{
lean_object* v_tail_174_; 
v_tail_174_ = lean_ctor_get(v___x_172_, 1);
lean_inc(v_tail_174_);
if (!lean_is_scalar(v_tail_174_))
{
lean_object* v_head_176_; lean_object* v_str_177_; lean_object* v_startInclusive_178_; lean_object* v_endExclusive_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_190_; 
v_head_176_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_head_176_);
lean_dec_ref_known(v___x_172_, 2);
v_str_177_ = lean_ctor_get(v_head_176_, 0);
lean_inc_ref(v_str_177_);
v_startInclusive_178_ = lean_ctor_get(v_head_176_, 1);
lean_inc(v_startInclusive_178_);
v_endExclusive_179_ = lean_ctor_get(v_head_176_, 2);
lean_inc(v_endExclusive_179_);
lean_dec(v_head_176_);
v___x_180_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__0___redArg___closed__1));
v___x_181_ = l_String_Slice_intercalate(v___x_180_, v_tail_174_);
v_isSharedCheck_190_ = !lean_is_exclusive(v_tail_174_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; lean_object* v_unused_192_; 
v_unused_191_ = lean_ctor_get(v_tail_174_, 1);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_tail_174_, 0);
lean_dec(v_unused_192_);
v___x_183_ = v_tail_174_;
v_isShared_184_ = v_isSharedCheck_190_;
goto v_resetjp_182_;
}
else
{
lean_dec(v_tail_174_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_190_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_185_; lean_object* v___x_187_; 
v___x_185_ = lean_string_utf8_extract_fast(v_str_177_, v_startInclusive_178_, v_endExclusive_179_);
lean_dec(v_endExclusive_179_);
lean_dec(v_startInclusive_178_);
lean_dec_ref(v_str_177_);
if (v_isShared_184_ == 0)
{
lean_ctor_set_tag(v___x_183_, 0);
lean_ctor_set(v___x_183_, 1, v___x_181_);
lean_ctor_set(v___x_183_, 0, v___x_185_);
v___x_187_ = v___x_183_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v___x_181_);
v___x_187_ = v_reuseFailAlloc_189_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_188_; 
v___x_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
return v___x_188_;
}
}
}
else
{
lean_object* v___x_175_; 
lean_dec_ref_known(v___x_172_, 2);
v___x_175_ = lean_box(0);
return v___x_175_;
}
}
else
{
lean_object* v___x_173_; 
v___x_173_ = lean_box(0);
return v___x_173_;
}
}
}
else
{
lean_object* v___x_193_; 
lean_dec_ref(v_s_156_);
v___x_193_ = lean_box(0);
return v___x_193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1(lean_object* v_s_194_, lean_object* v___x_195_, lean_object* v___x_196_, lean_object* v_inst_197_, lean_object* v_R_198_, lean_object* v_a_199_, lean_object* v_b_200_){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___redArg(v_s_194_, v___x_195_, v___x_196_, v_a_199_, v_b_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1___boxed(lean_object* v_s_202_, lean_object* v___x_203_, lean_object* v___x_204_, lean_object* v_inst_205_, lean_object* v_R_206_, lean_object* v_a_207_, lean_object* v_b_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField_spec__1(v_s_202_, v___x_203_, v___x_204_, v_inst_205_, v_R_206_, v_a_207_, v_b_208_);
lean_dec_ref(v___x_203_);
return v_res_209_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request(lean_object* v_s_212_){
_start:
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_s_212_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
uint8_t v___x_215_; 
lean_dec(v___y_213_);
v___x_215_ = 0;
return v___x_215_;
}
else
{
lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
v___x_216_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_213_, v___x_216_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
lean_dec(v___y_217_);
if (v___y_218_ == 0)
{
uint8_t v___x_219_; 
lean_dec(v___y_213_);
v___x_219_ = 0;
return v___x_219_;
}
else
{
lean_object* v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v___x_220_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v___y_213_, v___x_220_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
lean_dec(v___y_213_);
lean_dec(v___y_221_);
if (v___y_222_ == 0)
{
uint8_t v___x_223_; 
v___x_223_ = 0;
return v___x_223_;
}
else
{
uint8_t v___x_224_; 
v___x_224_ = 1;
return v___x_224_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request___boxed(lean_object* v_s_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request(v_s_225_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
static lean_object* _init_l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2(void){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__1));
v___x_231_ = lean_mk_io_user_error(v___x_230_);
return v___x_231_;
}
}
static lean_object* _init_l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__3));
v___x_234_ = lean_mk_io_user_error(v___x_233_);
return v___x_234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields(lean_object* v_h_235_){
_start:
{
lean_object* v_getLine_237_; lean_object* v___x_238_; 
v_getLine_237_ = lean_ctor_get(v_h_235_, 3);
lean_inc_ref(v_getLine_237_);
v___x_238_ = lean_apply_1(v_getLine_237_, lean_box(0));
if (lean_ptr_tag(v___x_238_) == 0)
{
lean_object* v_a_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_271_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_238_);
if (v_isSharedCheck_271_ == 0)
{
v___x_241_ = v___x_238_;
v_isShared_242_ = v_isSharedCheck_271_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_a_239_);
lean_dec(v___x_238_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_271_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_243_ = lean_string_utf8_byte_size(v_a_239_);
v___x_244_ = lean_unsigned_to_nat(0u);
v___x_245_ = lean_nat_dec_eq(v___x_243_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField___closed__1));
v___x_247_ = lean_string_dec_eq(v_a_239_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; 
lean_inc(v_a_239_);
v___x_248_ = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_parseHeaderField(v_a_239_);
if (!lean_is_scalar(v___x_248_))
{
lean_object* v_val_262_; lean_object* v___y_263_; uint8_t v___y_264_; 
lean_del_object(v___x_241_);
lean_dec(v_a_239_);
v_val_262_ = lean_ctor_get(v___x_248_, 0);
lean_inc(v_val_262_);
lean_dec_ref_known(v___x_248_, 1);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields(v_h_235_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
lean_object* v___x_265_; uint8_t v_tag_266_; 
v___x_265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_265_, 0, v_val_262_);
lean_ctor_set(v___x_265_, 1, v___y_263_);
v_tag_266_ = 0;
struct lean_results_1 _res = {v___x_265_, v_tag_266_};
return _res;
}
else
{
lean_dec(v_val_262_);
struct lean_results_1 _res = {v___y_263_, v___y_264_};
return _res;
}
}
else
{
uint8_t v___x_249_; 
lean_dec_ref(v_h_235_);
lean_inc(v_a_239_);
v___x_249_ = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_isLean3Request(v_a_239_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_250_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__0));
v___x_251_ = l_String_quote(v_a_239_);
if (v_isShared_242_ == 0)
{
lean_ctor_set_tag(v___x_241_, 3);
lean_ctor_set(v___x_241_, 0, v___x_251_);
v___x_253_ = v___x_241_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_251_);
v___x_253_ = v_reuseFailAlloc_259_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_254_ = l_Std_Format_defWidth;
v___x_255_ = l_Std_Format_pretty(v___x_253_, v___x_254_, v___x_244_, v___x_244_);
v___x_256_ = lean_string_append(v___x_250_, v___x_255_);
lean_dec_ref(v___x_255_);
v___x_257_ = lean_mk_io_user_error(v___x_256_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
else
{
lean_object* v___x_260_; uint8_t v_tag_261_; 
lean_del_object(v___x_241_);
lean_dec(v_a_239_);
v___x_260_ = lean_obj_once(&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2, &l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2_once, _init_l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__2);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
}
}
else
{
lean_object* v___x_267_; uint8_t v_tag_268_; 
lean_del_object(v___x_241_);
lean_dec(v_a_239_);
lean_dec_ref(v_h_235_);
v___x_267_ = lean_box(0);
v_tag_268_ = 0;
struct lean_results_1 _res = {v___x_267_, v_tag_268_};
return _res;
}
}
else
{
lean_object* v___x_269_; uint8_t v_tag_270_; 
lean_del_object(v___x_241_);
lean_dec(v_a_239_);
lean_dec_ref(v_h_235_);
v___x_269_ = lean_obj_once(&l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4, &l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4_once, _init_l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___closed__4);
v_tag_270_ = 1;
struct lean_results_1 _res = {v___x_269_, v_tag_270_};
return _res;
}
}
}
else
{
lean_object* v_a_272_; uint8_t v_tag_273_; 
lean_dec_ref(v_h_235_);
v_a_272_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_238_, 1);
v_tag_273_ = 1;
struct lean_results_1 _res = {v_a_272_, v_tag_273_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields___boxed(lean_object* v_h_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields(v_h_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg(lean_object* v_x_277_, lean_object* v_x_278_){
_start:
{
if (!lean_is_scalar(v_x_278_))
{
lean_object* v_head_280_; lean_object* v_tail_281_; lean_object* v_fst_282_; lean_object* v_snd_283_; uint8_t v___x_284_; 
v_head_280_ = lean_ctor_get(v_x_278_, 0);
v_tail_281_ = lean_ctor_get(v_x_278_, 1);
v_fst_282_ = lean_ctor_get(v_head_280_, 0);
v_snd_283_ = lean_ctor_get(v_head_280_, 1);
v___x_284_ = lean_string_dec_eq(v_x_277_, v_fst_282_);
if (v___x_284_ == 0)
{
v_x_278_ = v_tail_281_;
goto _start;
}
else
{
lean_object* v___x_286_; 
lean_inc(v_snd_283_);
v___x_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_286_, 0, v_snd_283_);
return v___x_286_;
}
}
else
{
lean_object* v___x_279_; 
v___x_279_ = lean_box(0);
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg___boxed(lean_object* v_x_287_, lean_object* v_x_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg(v_x_287_, v_x_288_);
lean_dec(v_x_288_);
lean_dec_ref(v_x_287_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1(lean_object* v_x_293_, lean_object* v_x_294_){
_start:
{
if (!lean_is_scalar(v_x_294_))
{
lean_object* v_head_295_; lean_object* v_tail_296_; lean_object* v_fst_297_; lean_object* v_snd_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v_head_295_ = lean_ctor_get(v_x_294_, 0);
v_tail_296_ = lean_ctor_get(v_x_294_, 1);
v_fst_297_ = lean_ctor_get(v_head_295_, 0);
v_snd_298_ = lean_ctor_get(v_head_295_, 1);
v___x_299_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0));
v___x_300_ = lean_string_append(v_x_293_, v___x_299_);
v___x_301_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1));
v___x_302_ = lean_string_append(v___x_301_, v_fst_297_);
v___x_303_ = lean_string_append(v___x_302_, v___x_299_);
v___x_304_ = lean_string_append(v___x_303_, v_snd_298_);
v___x_305_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2));
v___x_306_ = lean_string_append(v___x_304_, v___x_305_);
v___x_307_ = lean_string_append(v___x_300_, v___x_306_);
lean_dec_ref(v___x_306_);
v_x_293_ = v___x_307_;
v_x_294_ = v_tail_296_;
goto _start;
}
else
{
return v_x_293_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___boxed(lean_object* v_x_309_, lean_object* v_x_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1(v_x_309_, v_x_310_);
lean_dec(v_x_310_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1(lean_object* v_x_315_){
_start:
{
if (!lean_is_scalar(v_x_315_))
{
lean_object* v_tail_317_; 
v_tail_317_ = lean_ctor_get(v_x_315_, 1);
if (!lean_is_scalar(v_tail_317_))
{
lean_object* v_head_332_; lean_object* v_fst_333_; lean_object* v_snd_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; uint32_t v___x_345_; lean_object* v___x_346_; 
v_head_332_ = lean_ctor_get(v_x_315_, 0);
v_fst_333_ = lean_ctor_get(v_head_332_, 0);
v_snd_334_ = lean_ctor_get(v_head_332_, 1);
v___x_335_ = ((lean_object*)(l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__1));
v___x_336_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1));
v___x_337_ = lean_string_append(v___x_336_, v_fst_333_);
v___x_338_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0));
v___x_339_ = lean_string_append(v___x_337_, v___x_338_);
v___x_340_ = lean_string_append(v___x_339_, v_snd_334_);
v___x_341_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2));
v___x_342_ = lean_string_append(v___x_340_, v___x_341_);
v___x_343_ = lean_string_append(v___x_335_, v___x_342_);
lean_dec_ref(v___x_342_);
v___x_344_ = l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1(v___x_343_, v_tail_317_);
v___x_345_ = 93;
v___x_346_ = lean_string_push(v___x_344_, v___x_345_);
return v___x_346_;
}
else
{
lean_object* v_head_318_; lean_object* v_fst_319_; lean_object* v_snd_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v_head_318_ = lean_ctor_get(v_x_315_, 0);
v_fst_319_ = lean_ctor_get(v_head_318_, 0);
v_snd_320_ = lean_ctor_get(v_head_318_, 1);
v___x_321_ = ((lean_object*)(l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__1));
v___x_322_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__1));
v___x_323_ = lean_string_append(v___x_322_, v_fst_319_);
v___x_324_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__0));
v___x_325_ = lean_string_append(v___x_323_, v___x_324_);
v___x_326_ = lean_string_append(v___x_325_, v_snd_320_);
v___x_327_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1_spec__1___closed__2));
v___x_328_ = lean_string_append(v___x_326_, v___x_327_);
v___x_329_ = lean_string_append(v___x_321_, v___x_328_);
lean_dec_ref(v___x_328_);
v___x_330_ = ((lean_object*)(l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__2));
v___x_331_ = lean_string_append(v___x_329_, v___x_330_);
return v___x_331_;
}
}
else
{
lean_object* v___x_316_; 
v___x_316_ = ((lean_object*)(l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___closed__0));
return v___x_316_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1___boxed(lean_object* v_x_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1(v_x_347_);
lean_dec(v_x_347_);
return v_res_348_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(lean_object* v_h_353_){
_start:
{
lean_object* v___y_355_; uint8_t v___y_356_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readHeaderFields(v_h_353_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__0));
v___x_358_ = l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg(v___x_357_, v___y_355_);
if (!lean_is_scalar(v___x_358_))
{
lean_object* v_val_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
lean_dec(v___y_355_);
v_val_364_ = lean_ctor_get(v___x_358_, 0);
lean_inc_n(v_val_364_, 2);
lean_dec_ref_known(v___x_358_, 1);
v___x_365_ = lean_unsigned_to_nat(0u);
v___x_366_ = lean_string_utf8_byte_size(v_val_364_);
v___x_367_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_367_, 0, v_val_364_);
lean_ctor_set(v___x_367_, 1, v___x_365_);
lean_ctor_set(v___x_367_, 2, v___x_366_);
v___x_368_ = lean_string_slice_to_nat(v___x_367_);
if (!lean_is_scalar(v___x_368_))
{
lean_object* v_val_375_; uint8_t v_tag_376_; 
lean_dec(v_val_364_);
v_val_375_ = lean_ctor_get(v___x_368_, 0);
lean_inc(v_val_375_);
lean_dec_ref_known(v___x_368_, 1);
v_tag_376_ = 0;
struct lean_results_1 _res = {v_val_375_, v_tag_376_};
return _res;
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v_tag_374_; 
v___x_369_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__2));
v___x_370_ = lean_string_append(v___x_369_, v_val_364_);
lean_dec(v_val_364_);
v___x_371_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__3));
v___x_372_ = lean_string_append(v___x_370_, v___x_371_);
v___x_373_ = lean_mk_io_user_error(v___x_372_);
v_tag_374_ = 1;
struct lean_results_1 _res = {v___x_373_, v_tag_374_};
return _res;
}
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v_tag_363_; 
v___x_359_ = ((lean_object*)(l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___closed__1));
v___x_360_ = l_List_toString___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__1(v___y_355_);
lean_dec(v___y_355_);
v___x_361_ = lean_string_append(v___x_359_, v___x_360_);
lean_dec_ref(v___x_360_);
v___x_362_ = lean_mk_io_user_error(v___x_361_);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
else
{
uint8_t v_tag_377_; 
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_355_, v_tag_377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader___boxed(lean_object* v_h_378_, lean_object* v_a_379_){
_start:
{
lean_object* v_res_380_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_378_);
v_res_380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_380_, 0, _res.v0);
}
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0(lean_object* v_00_u03b2_381_, lean_object* v_x_382_, lean_object* v_x_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___redArg(v_x_382_, v_x_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0___boxed(lean_object* v_00_u03b2_385_, lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = l_List_lookup___at___00__private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader_spec__0(v_00_u03b2_385_, v_x_386_, v_x_387_);
lean_dec(v_x_387_);
lean_dec_ref(v_x_386_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspMessage(lean_object* v_h_390_){
_start:
{
lean_object* v_a_393_; lean_object* v___y_399_; uint8_t v___y_400_; 
lean_inc_ref(v_h_390_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_390_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
lean_object* v___y_401_; uint8_t v___y_402_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readMessage(v_h_390_, v___y_399_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
lean_dec(v___y_399_);
if (v___y_402_ == 0)
{
struct lean_results_1 _res = {v___y_401_, v___y_402_};
return _res;
}
else
{
v_a_393_ = v___y_401_;
goto v___jp_392_;
}
}
else
{
lean_dec_ref(v_h_390_);
v_a_393_ = v___y_399_;
goto v___jp_392_;
}
v___jp_392_:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v_tag_398_; 
v___x_394_ = ((lean_object*)(l_Lean_IO_FS_Stream_readLspMessage___closed__0));
v___x_395_ = lean_io_error_to_string(v_a_393_);
v___x_396_ = lean_string_append(v___x_394_, v___x_395_);
lean_dec_ref(v___x_395_);
v___x_397_ = lean_mk_io_user_error(v___x_396_);
v_tag_398_ = 1;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspMessage___boxed(lean_object* v_h_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v_h_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspMessageAsString(lean_object* v_h_406_){
_start:
{
lean_object* v_a_409_; lean_object* v___y_415_; uint8_t v___y_416_; 
lean_inc_ref(v_h_406_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_406_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_object* v___y_417_; uint8_t v___y_418_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readUTF8(v_h_406_, v___y_415_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
lean_dec(v___y_415_);
if (v___y_418_ == 0)
{
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
else
{
v_a_409_ = v___y_417_;
goto v___jp_408_;
}
}
else
{
lean_dec_ref(v_h_406_);
v_a_409_ = v___y_415_;
goto v___jp_408_;
}
v___jp_408_:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; uint8_t v_tag_414_; 
v___x_410_ = ((lean_object*)(l_Lean_IO_FS_Stream_readLspMessage___closed__0));
v___x_411_ = lean_io_error_to_string(v_a_409_);
v___x_412_ = lean_string_append(v___x_410_, v___x_411_);
lean_dec_ref(v___x_411_);
v___x_413_ = lean_mk_io_user_error(v___x_412_);
v_tag_414_ = 1;
struct lean_results_1 _res = {v___x_413_, v_tag_414_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspMessageAsString___boxed(lean_object* v_h_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessageAsString(v_h_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspRequestAs___redArg(lean_object* v_h_423_, lean_object* v_expectedMethod_424_, lean_object* v_inst_425_){
_start:
{
lean_object* v_a_428_; lean_object* v___y_434_; uint8_t v___y_435_; 
lean_inc_ref(v_h_423_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_423_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
if (v___y_435_ == 0)
{
lean_object* v___y_436_; uint8_t v___y_437_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readRequestAs___redArg(v_h_423_, v___y_434_, v_expectedMethod_424_, v_inst_425_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
lean_dec(v___y_434_);
if (v___y_437_ == 0)
{
struct lean_results_1 _res = {v___y_436_, v___y_437_};
return _res;
}
else
{
v_a_428_ = v___y_436_;
goto v___jp_427_;
}
}
else
{
lean_dec_ref(v_inst_425_);
lean_dec_ref(v_expectedMethod_424_);
lean_dec_ref(v_h_423_);
v_a_428_ = v___y_434_;
goto v___jp_427_;
}
v___jp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_429_ = ((lean_object*)(l_Lean_IO_FS_Stream_readLspRequestAs___redArg___closed__0));
v___x_430_ = lean_io_error_to_string(v_a_428_);
v___x_431_ = lean_string_append(v___x_429_, v___x_430_);
lean_dec_ref(v___x_430_);
v___x_432_ = lean_mk_io_user_error(v___x_431_);
v_tag_433_ = 1;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspRequestAs___redArg___boxed(lean_object* v_h_438_, lean_object* v_expectedMethod_439_, lean_object* v_inst_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspRequestAs___redArg(v_h_438_, v_expectedMethod_439_, v_inst_440_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspRequestAs(lean_object* v_h_443_, lean_object* v_expectedMethod_444_, lean_object* v_00_u03b1_445_, lean_object* v_inst_446_){
_start:
{
return l_Lean_IO_FS_Stream_readLspRequestAs___redArg(v_h_443_, v_expectedMethod_444_, v_inst_446_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspRequestAs___boxed(lean_object* v_h_450_, lean_object* v_expectedMethod_451_, lean_object* v_00_u03b1_452_, lean_object* v_inst_453_, lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspRequestAs(v_h_450_, v_expectedMethod_451_, v_00_u03b1_452_, v_inst_453_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspNotificationAs___redArg(lean_object* v_h_457_, lean_object* v_expectedMethod_458_, lean_object* v_inst_459_){
_start:
{
lean_object* v_a_462_; lean_object* v___y_468_; uint8_t v___y_469_; 
lean_inc_ref(v_h_457_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_457_);
v___y_468_ = _res.v0;
v___y_469_ = _res.v1;
}
if (v___y_469_ == 0)
{
lean_object* v___y_470_; uint8_t v___y_471_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readNotificationAs___redArg(v_h_457_, v___y_468_, v_expectedMethod_458_, v_inst_459_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
lean_dec(v___y_468_);
if (v___y_471_ == 0)
{
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
else
{
v_a_462_ = v___y_470_;
goto v___jp_461_;
}
}
else
{
lean_dec_ref(v_inst_459_);
lean_dec_ref(v_expectedMethod_458_);
lean_dec_ref(v_h_457_);
v_a_462_ = v___y_468_;
goto v___jp_461_;
}
v___jp_461_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v_tag_467_; 
v___x_463_ = ((lean_object*)(l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___closed__0));
v___x_464_ = lean_io_error_to_string(v_a_462_);
v___x_465_ = lean_string_append(v___x_463_, v___x_464_);
lean_dec_ref(v___x_464_);
v___x_466_ = lean_mk_io_user_error(v___x_465_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspNotificationAs___redArg___boxed(lean_object* v_h_472_, lean_object* v_expectedMethod_473_, lean_object* v_inst_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspNotificationAs___redArg(v_h_472_, v_expectedMethod_473_, v_inst_474_);
v_res_476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_476_, 0, _res.v0);
}
return v_res_476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspNotificationAs(lean_object* v_h_477_, lean_object* v_expectedMethod_478_, lean_object* v_00_u03b1_479_, lean_object* v_inst_480_){
_start:
{
return l_Lean_IO_FS_Stream_readLspNotificationAs___redArg(v_h_477_, v_expectedMethod_478_, v_inst_480_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspNotificationAs___boxed(lean_object* v_h_484_, lean_object* v_expectedMethod_485_, lean_object* v_00_u03b1_486_, lean_object* v_inst_487_, lean_object* v_a_488_){
_start:
{
lean_object* v_res_489_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspNotificationAs(v_h_484_, v_expectedMethod_485_, v_00_u03b1_486_, v_inst_487_);
v_res_489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_489_, 0, _res.v0);
}
return v_res_489_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspResponseAs___redArg(lean_object* v_h_491_, lean_object* v_expectedID_492_, lean_object* v_inst_493_){
_start:
{
lean_object* v_a_496_; lean_object* v___y_502_; uint8_t v___y_503_; 
lean_inc_ref(v_h_491_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Communication_0__Lean_IO_FS_Stream_readLspHeader(v_h_491_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v___y_504_; uint8_t v___y_505_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readResponseAs___redArg(v_h_491_, v___y_502_, v_expectedID_492_, v_inst_493_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
lean_dec(v___y_502_);
if (v___y_505_ == 0)
{
struct lean_results_1 _res = {v___y_504_, v___y_505_};
return _res;
}
else
{
v_a_496_ = v___y_504_;
goto v___jp_495_;
}
}
else
{
lean_dec_ref(v_inst_493_);
lean_dec(v_expectedID_492_);
lean_dec_ref(v_h_491_);
v_a_496_ = v___y_502_;
goto v___jp_495_;
}
v___jp_495_:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v_tag_501_; 
v___x_497_ = ((lean_object*)(l_Lean_IO_FS_Stream_readLspResponseAs___redArg___closed__0));
v___x_498_ = lean_io_error_to_string(v_a_496_);
v___x_499_ = lean_string_append(v___x_497_, v___x_498_);
lean_dec_ref(v___x_498_);
v___x_500_ = lean_mk_io_user_error(v___x_499_);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspResponseAs___redArg___boxed(lean_object* v_h_506_, lean_object* v_expectedID_507_, lean_object* v_inst_508_, lean_object* v_a_509_){
_start:
{
lean_object* v_res_510_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspResponseAs___redArg(v_h_506_, v_expectedID_507_, v_inst_508_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
return v_res_510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readLspResponseAs(lean_object* v_h_511_, lean_object* v_expectedID_512_, lean_object* v_00_u03b1_513_, lean_object* v_inst_514_){
_start:
{
return l_Lean_IO_FS_Stream_readLspResponseAs___redArg(v_h_511_, v_expectedID_512_, v_inst_514_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readLspResponseAs___boxed(lean_object* v_h_518_, lean_object* v_expectedID_519_, lean_object* v_00_u03b1_520_, lean_object* v_inst_521_, lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspResponseAs(v_h_518_, v_expectedID_519_, v_00_u03b1_520_, v_inst_521_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeSerializedLspMessage(lean_object* v_h_526_, lean_object* v_msg_527_){
_start:
{
lean_object* v_flush_529_; lean_object* v_putStr_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v_header_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_flush_529_ = lean_ctor_get(v_h_526_, 0);
lean_inc_ref(v_flush_529_);
v_putStr_530_ = lean_ctor_get(v_h_526_, 4);
lean_inc_ref(v_putStr_530_);
lean_dec_ref(v_h_526_);
v___x_531_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__0));
v___x_532_ = lean_string_utf8_byte_size(v_msg_527_);
v___x_533_ = l_Nat_reprFast(v___x_532_);
v___x_534_ = lean_string_append(v___x_531_, v___x_533_);
lean_dec_ref(v___x_533_);
v___x_535_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeSerializedLspMessage___closed__1));
v_header_536_ = lean_string_append(v___x_534_, v___x_535_);
v___x_537_ = lean_string_append(v_header_536_, v_msg_527_);
v___x_538_ = lean_apply_2(v_putStr_530_, v___x_537_, lean_box(0));
if (lean_ptr_tag(v___x_538_) == 0)
{
lean_object* v___x_539_; 
lean_dec_ref_known(v___x_538_, 1);
v___x_539_ = lean_apply_1(v_flush_529_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_539_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_539_);
lean_dec_ref(v___x_539_);
return _res;
}
else
{
lean_dec_ref(v_flush_529_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_538_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_538_);
lean_dec_ref(v___x_538_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeSerializedLspMessage___boxed(lean_object* v_h_540_, lean_object* v_msg_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeSerializedLspMessage(v_h_540_, v_msg_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec_ref(v_msg_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__0(lean_object* v_k_544_, lean_object* v_x_545_){
_start:
{
if (!lean_is_scalar(v_x_545_))
{
lean_object* v_val_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_val_547_ = lean_ctor_get(v_x_545_, 0);
lean_inc(v_val_547_);
lean_dec_ref_known(v_x_545_, 1);
v___x_548_ = l_Lean_Json_Structured_toJson(v_val_547_);
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v_k_544_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
v___x_550_ = lean_box(0);
v___x_551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_549_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
return v___x_551_;
}
else
{
lean_object* v___x_546_; 
lean_dec_ref(v_k_544_);
v___x_546_ = lean_box(0);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1(lean_object* v_k_552_, lean_object* v_x_553_){
_start:
{
if (!lean_is_scalar(v_x_553_))
{
lean_object* v_val_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v_val_555_ = lean_ctor_get(v_x_553_, 0);
lean_inc(v_val_555_);
v___x_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_556_, 0, v_k_552_);
lean_ctor_set(v___x_556_, 1, v_val_555_);
v___x_557_ = lean_box(0);
v___x_558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
return v___x_558_;
}
else
{
lean_object* v___x_554_; 
lean_dec_ref(v_k_552_);
v___x_554_ = lean_box(0);
return v___x_554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1___boxed(lean_object* v_k_559_, lean_object* v_x_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1(v_k_559_, v_x_560_);
lean_dec(v_x_560_);
return v_res_561_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__12(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_unsigned_to_nat(32700u);
v___x_578_ = lean_nat_to_int(v___x_577_);
return v___x_578_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__13(void){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_579_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__12, &l_Lean_IO_FS_Stream_writeLspMessage___closed__12_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__12);
v___x_580_ = lean_int_neg(v___x_579_);
return v___x_580_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__14(void){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_581_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__13, &l_Lean_IO_FS_Stream_writeLspMessage___closed__13_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__13);
v___x_582_ = l_Lean_JsonNumber_fromInt(v___x_581_);
return v___x_582_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__15(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__14, &l_Lean_IO_FS_Stream_writeLspMessage___closed__14_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__14);
v___x_584_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
return v___x_584_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__16(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = lean_unsigned_to_nat(32600u);
v___x_586_ = lean_nat_to_int(v___x_585_);
return v___x_586_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__17(void){
_start:
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__16, &l_Lean_IO_FS_Stream_writeLspMessage___closed__16_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__16);
v___x_588_ = lean_int_neg(v___x_587_);
return v___x_588_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__18(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__17, &l_Lean_IO_FS_Stream_writeLspMessage___closed__17_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__17);
v___x_590_ = l_Lean_JsonNumber_fromInt(v___x_589_);
return v___x_590_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__19(void){
_start:
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__18, &l_Lean_IO_FS_Stream_writeLspMessage___closed__18_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__18);
v___x_592_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
return v___x_592_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__20(void){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = lean_unsigned_to_nat(32601u);
v___x_594_ = lean_nat_to_int(v___x_593_);
return v___x_594_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__21(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__20, &l_Lean_IO_FS_Stream_writeLspMessage___closed__20_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__20);
v___x_596_ = lean_int_neg(v___x_595_);
return v___x_596_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__22(void){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__21, &l_Lean_IO_FS_Stream_writeLspMessage___closed__21_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__21);
v___x_598_ = l_Lean_JsonNumber_fromInt(v___x_597_);
return v___x_598_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__23(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__22, &l_Lean_IO_FS_Stream_writeLspMessage___closed__22_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__22);
v___x_600_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
return v___x_600_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__24(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_unsigned_to_nat(32602u);
v___x_602_ = lean_nat_to_int(v___x_601_);
return v___x_602_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__25(void){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_603_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__24, &l_Lean_IO_FS_Stream_writeLspMessage___closed__24_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__24);
v___x_604_ = lean_int_neg(v___x_603_);
return v___x_604_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__26(void){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__25, &l_Lean_IO_FS_Stream_writeLspMessage___closed__25_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__25);
v___x_606_ = l_Lean_JsonNumber_fromInt(v___x_605_);
return v___x_606_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__27(void){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__26, &l_Lean_IO_FS_Stream_writeLspMessage___closed__26_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__26);
v___x_608_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
return v___x_608_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__28(void){
_start:
{
lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_609_ = lean_unsigned_to_nat(32603u);
v___x_610_ = lean_nat_to_int(v___x_609_);
return v___x_610_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__29(void){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__28, &l_Lean_IO_FS_Stream_writeLspMessage___closed__28_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__28);
v___x_612_ = lean_int_neg(v___x_611_);
return v___x_612_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__30(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__29, &l_Lean_IO_FS_Stream_writeLspMessage___closed__29_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__29);
v___x_614_ = l_Lean_JsonNumber_fromInt(v___x_613_);
return v___x_614_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__31(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__30, &l_Lean_IO_FS_Stream_writeLspMessage___closed__30_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__30);
v___x_616_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
return v___x_616_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__32(void){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_unsigned_to_nat(32002u);
v___x_618_ = lean_nat_to_int(v___x_617_);
return v___x_618_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__33(void){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_619_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__32, &l_Lean_IO_FS_Stream_writeLspMessage___closed__32_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__32);
v___x_620_ = lean_int_neg(v___x_619_);
return v___x_620_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__34(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__33, &l_Lean_IO_FS_Stream_writeLspMessage___closed__33_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__33);
v___x_622_ = l_Lean_JsonNumber_fromInt(v___x_621_);
return v___x_622_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__35(void){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_623_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__34, &l_Lean_IO_FS_Stream_writeLspMessage___closed__34_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__34);
v___x_624_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
return v___x_624_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__36(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = lean_unsigned_to_nat(32001u);
v___x_626_ = lean_nat_to_int(v___x_625_);
return v___x_626_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__37(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__36, &l_Lean_IO_FS_Stream_writeLspMessage___closed__36_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__36);
v___x_628_ = lean_int_neg(v___x_627_);
return v___x_628_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__38(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_629_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__37, &l_Lean_IO_FS_Stream_writeLspMessage___closed__37_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__37);
v___x_630_ = l_Lean_JsonNumber_fromInt(v___x_629_);
return v___x_630_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__39(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__38, &l_Lean_IO_FS_Stream_writeLspMessage___closed__38_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__38);
v___x_632_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
return v___x_632_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__40(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_unsigned_to_nat(32801u);
v___x_634_ = lean_nat_to_int(v___x_633_);
return v___x_634_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__41(void){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_635_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__40, &l_Lean_IO_FS_Stream_writeLspMessage___closed__40_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__40);
v___x_636_ = lean_int_neg(v___x_635_);
return v___x_636_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__42(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_637_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__41, &l_Lean_IO_FS_Stream_writeLspMessage___closed__41_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__41);
v___x_638_ = l_Lean_JsonNumber_fromInt(v___x_637_);
return v___x_638_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__43(void){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__42, &l_Lean_IO_FS_Stream_writeLspMessage___closed__42_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__42);
v___x_640_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
return v___x_640_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__44(void){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = lean_unsigned_to_nat(32800u);
v___x_642_ = lean_nat_to_int(v___x_641_);
return v___x_642_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__45(void){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__44, &l_Lean_IO_FS_Stream_writeLspMessage___closed__44_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__44);
v___x_644_ = lean_int_neg(v___x_643_);
return v___x_644_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__46(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__45, &l_Lean_IO_FS_Stream_writeLspMessage___closed__45_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__45);
v___x_646_ = l_Lean_JsonNumber_fromInt(v___x_645_);
return v___x_646_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__47(void){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__46, &l_Lean_IO_FS_Stream_writeLspMessage___closed__46_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__46);
v___x_648_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
return v___x_648_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__48(void){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_unsigned_to_nat(32900u);
v___x_650_ = lean_nat_to_int(v___x_649_);
return v___x_650_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__49(void){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__48, &l_Lean_IO_FS_Stream_writeLspMessage___closed__48_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__48);
v___x_652_ = lean_int_neg(v___x_651_);
return v___x_652_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__50(void){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__49, &l_Lean_IO_FS_Stream_writeLspMessage___closed__49_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__49);
v___x_654_ = l_Lean_JsonNumber_fromInt(v___x_653_);
return v___x_654_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__51(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__50, &l_Lean_IO_FS_Stream_writeLspMessage___closed__50_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__50);
v___x_656_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
return v___x_656_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__52(void){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = lean_unsigned_to_nat(32901u);
v___x_658_ = lean_nat_to_int(v___x_657_);
return v___x_658_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__53(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__52, &l_Lean_IO_FS_Stream_writeLspMessage___closed__52_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__52);
v___x_660_ = lean_int_neg(v___x_659_);
return v___x_660_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__54(void){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__53, &l_Lean_IO_FS_Stream_writeLspMessage___closed__53_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__53);
v___x_662_ = l_Lean_JsonNumber_fromInt(v___x_661_);
return v___x_662_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__55(void){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__54, &l_Lean_IO_FS_Stream_writeLspMessage___closed__54_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__54);
v___x_664_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
return v___x_664_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__56(void){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = lean_unsigned_to_nat(32902u);
v___x_666_ = lean_nat_to_int(v___x_665_);
return v___x_666_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__57(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__56, &l_Lean_IO_FS_Stream_writeLspMessage___closed__56_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__56);
v___x_668_ = lean_int_neg(v___x_667_);
return v___x_668_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__58(void){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__57, &l_Lean_IO_FS_Stream_writeLspMessage___closed__57_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__57);
v___x_670_ = l_Lean_JsonNumber_fromInt(v___x_669_);
return v___x_670_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__59(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_671_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__58, &l_Lean_IO_FS_Stream_writeLspMessage___closed__58_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__58);
v___x_672_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
return v___x_672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspMessage(lean_object* v_h_673_, lean_object* v_msg_674_){
_start:
{
lean_object* v___x_676_; lean_object* v___y_678_; 
v___x_676_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__3));
switch(lean_ptr_tag(v_msg_674_))
{
case 0:
{
lean_object* v_id_684_; lean_object* v_method_685_; lean_object* v_params_x3f_686_; lean_object* v___x_687_; lean_object* v___y_689_; 
v_id_684_ = lean_ctor_get(v_msg_674_, 0);
lean_inc(v_id_684_);
v_method_685_ = lean_ctor_get(v_msg_674_, 1);
lean_inc_ref(v_method_685_);
v_params_x3f_686_ = lean_ctor_get(v_msg_674_, 2);
lean_inc(v_params_x3f_686_);
lean_dec_ref_known(v_msg_674_, 3);
v___x_687_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__4));
switch(lean_obj_tag(v_id_684_))
{
case 0:
{
lean_object* v_s_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
v_s_700_ = lean_ctor_get(v_id_684_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v_id_684_);
if (v_isSharedCheck_707_ == 0)
{
v___x_702_ = v_id_684_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_s_700_);
lean_dec(v_id_684_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
lean_ctor_set_tag(v___x_702_, 3);
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_s_700_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
v___y_689_ = v___x_705_;
goto v___jp_688_;
}
}
}
case 1:
{
lean_object* v_n_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
v_n_708_ = lean_ctor_get(v_id_684_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v_id_684_);
if (v_isSharedCheck_715_ == 0)
{
v___x_710_ = v_id_684_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_n_708_);
lean_dec(v_id_684_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_713_; 
if (v_isShared_711_ == 0)
{
lean_ctor_set_tag(v___x_710_, 2);
v___x_713_ = v___x_710_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_n_708_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
v___y_689_ = v___x_713_;
goto v___jp_688_;
}
}
}
case 2:
{
lean_object* v___x_716_; 
v___x_716_ = lean_box(0);
v___y_689_ = v___x_716_;
goto v___jp_688_;
}
default: LEAN_UNREACHABLE();
}
v___jp_688_:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v___x_687_);
lean_ctor_set(v___x_690_, 1, v___y_689_);
v___x_691_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__5));
v___x_692_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_692_, 0, v_method_685_);
v___x_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_691_);
lean_ctor_set(v___x_693_, 1, v___x_692_);
v___x_694_ = lean_box(0);
v___x_695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_695_, 0, v___x_693_);
lean_ctor_set(v___x_695_, 1, v___x_694_);
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_690_);
lean_ctor_set(v___x_696_, 1, v___x_695_);
v___x_697_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__6));
v___x_698_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__0(v___x_697_, v_params_x3f_686_);
v___x_699_ = l_List_appendTR___redArg(v___x_696_, v___x_698_);
v___y_678_ = v___x_699_;
goto v___jp_677_;
}
}
case 1:
{
lean_object* v_method_717_; lean_object* v_params_x3f_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_730_; 
v_method_717_ = lean_ctor_get(v_msg_674_, 0);
v_params_x3f_718_ = lean_ctor_get(v_msg_674_, 1);
v_isSharedCheck_730_ = !lean_is_exclusive(v_msg_674_);
if (v_isSharedCheck_730_ == 0)
{
v___x_720_ = v_msg_674_;
v_isShared_721_ = v_isSharedCheck_730_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_params_x3f_718_);
lean_inc(v_method_717_);
lean_dec(v_msg_674_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_730_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_725_; 
v___x_722_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__5));
v___x_723_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_723_, 0, v_method_717_);
if (v_isShared_721_ == 0)
{
lean_ctor_set_tag(v___x_720_, 0);
lean_ctor_set(v___x_720_, 1, v___x_723_);
lean_ctor_set(v___x_720_, 0, v___x_722_);
v___x_725_ = v___x_720_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_722_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v___x_723_);
v___x_725_ = v_reuseFailAlloc_729_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_726_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__6));
v___x_727_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__0(v___x_726_, v_params_x3f_718_);
v___x_728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_725_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v___y_678_ = v___x_728_;
goto v___jp_677_;
}
}
}
case 2:
{
lean_object* v_id_731_; lean_object* v_result_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_764_; 
v_id_731_ = lean_ctor_get(v_msg_674_, 0);
v_result_732_ = lean_ctor_get(v_msg_674_, 1);
v_isSharedCheck_764_ = !lean_is_exclusive(v_msg_674_);
if (v_isSharedCheck_764_ == 0)
{
v___x_734_ = v_msg_674_;
v_isShared_735_ = v_isSharedCheck_764_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_result_732_);
lean_inc(v_id_731_);
lean_dec(v_msg_674_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_764_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___x_736_; lean_object* v___y_738_; 
v___x_736_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__4));
switch(lean_obj_tag(v_id_731_))
{
case 0:
{
lean_object* v_s_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_754_; 
v_s_747_ = lean_ctor_get(v_id_731_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v_id_731_);
if (v_isSharedCheck_754_ == 0)
{
v___x_749_ = v_id_731_;
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_s_747_);
lean_dec(v_id_731_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set_tag(v___x_749_, 3);
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_s_747_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
v___y_738_ = v___x_752_;
goto v___jp_737_;
}
}
}
case 1:
{
lean_object* v_n_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
v_n_755_ = lean_ctor_get(v_id_731_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v_id_731_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v_id_731_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_n_755_);
lean_dec(v_id_731_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
lean_ctor_set_tag(v___x_757_, 2);
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_n_755_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
v___y_738_ = v___x_760_;
goto v___jp_737_;
}
}
}
case 2:
{
lean_object* v___x_763_; 
v___x_763_ = lean_box(0);
v___y_738_ = v___x_763_;
goto v___jp_737_;
}
default: LEAN_UNREACHABLE();
}
v___jp_737_:
{
lean_object* v___x_740_; 
if (v_isShared_735_ == 0)
{
lean_ctor_set_tag(v___x_734_, 0);
lean_ctor_set(v___x_734_, 1, v___y_738_);
lean_ctor_set(v___x_734_, 0, v___x_736_);
v___x_740_ = v___x_734_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v___y_738_);
v___x_740_ = v_reuseFailAlloc_746_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_741_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__7));
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
lean_ctor_set(v___x_742_, 1, v_result_732_);
v___x_743_ = lean_box(0);
v___x_744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_744_, 0, v___x_742_);
lean_ctor_set(v___x_744_, 1, v___x_743_);
v___x_745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_740_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
v___y_678_ = v___x_745_;
goto v___jp_677_;
}
}
}
}
case 3:
{
lean_object* v_id_765_; uint8_t v_code_766_; lean_object* v_message_767_; lean_object* v_data_x3f_768_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___x_788_; lean_object* v___y_790_; 
v_id_765_ = lean_ctor_get(v_msg_674_, 0);
lean_inc(v_id_765_);
v_code_766_ = lean_ctor_get_uint8(v_msg_674_, sizeof(void*)*3);
v_message_767_ = lean_ctor_get(v_msg_674_, 1);
lean_inc_ref(v_message_767_);
v_data_x3f_768_ = lean_ctor_get(v_msg_674_, 2);
lean_inc(v_data_x3f_768_);
lean_dec_ref_known(v_msg_674_, 3);
v___x_788_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__4));
switch(lean_obj_tag(v_id_765_))
{
case 0:
{
lean_object* v_s_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_813_; 
v_s_806_ = lean_ctor_get(v_id_765_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v_id_765_);
if (v_isSharedCheck_813_ == 0)
{
v___x_808_ = v_id_765_;
v_isShared_809_ = v_isSharedCheck_813_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_s_806_);
lean_dec(v_id_765_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_813_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_811_; 
if (v_isShared_809_ == 0)
{
lean_ctor_set_tag(v___x_808_, 3);
v___x_811_ = v___x_808_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_s_806_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
v___y_790_ = v___x_811_;
goto v___jp_789_;
}
}
}
case 1:
{
lean_object* v_n_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_821_; 
v_n_814_ = lean_ctor_get(v_id_765_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v_id_765_);
if (v_isSharedCheck_821_ == 0)
{
v___x_816_ = v_id_765_;
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_n_814_);
lean_dec(v_id_765_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_819_; 
if (v_isShared_817_ == 0)
{
lean_ctor_set_tag(v___x_816_, 2);
v___x_819_ = v___x_816_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_n_814_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
v___y_790_ = v___x_819_;
goto v___jp_789_;
}
}
}
case 2:
{
lean_object* v___x_822_; 
v___x_822_ = lean_box(0);
v___y_790_ = v___x_822_;
goto v___jp_789_;
}
default: LEAN_UNREACHABLE();
}
v___jp_769_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
lean_inc(v___y_773_);
lean_inc_ref(v___y_770_);
v___x_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_774_, 0, v___y_770_);
lean_ctor_set(v___x_774_, 1, v___y_773_);
v___x_775_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__8));
v___x_776_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_776_, 0, v_message_767_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_775_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = lean_box(0);
v___x_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_774_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
v___x_781_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__9));
v___x_782_ = l_Lean_Json_opt___at___00Lean_IO_FS_Stream_writeLspMessage_spec__1(v___x_781_, v_data_x3f_768_);
lean_dec(v_data_x3f_768_);
v___x_783_ = l_List_appendTR___redArg(v___x_780_, v___x_782_);
v___x_784_ = l_Lean_Json_mkObj(v___x_783_);
lean_dec(v___x_783_);
lean_inc_ref(v___y_772_);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v___y_772_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v___x_786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_785_);
lean_ctor_set(v___x_786_, 1, v___x_778_);
v___x_787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_787_, 0, v___y_771_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v___y_678_ = v___x_787_;
goto v___jp_677_;
}
v___jp_789_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_788_);
lean_ctor_set(v___x_791_, 1, v___y_790_);
v___x_792_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__10));
v___x_793_ = ((lean_object*)(l_Lean_IO_FS_Stream_writeLspMessage___closed__11));
switch(v_code_766_)
{
case 0:
{
lean_object* v___x_794_; 
v___x_794_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__15, &l_Lean_IO_FS_Stream_writeLspMessage___closed__15_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__15);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_794_;
goto v___jp_769_;
}
case 1:
{
lean_object* v___x_795_; 
v___x_795_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__19, &l_Lean_IO_FS_Stream_writeLspMessage___closed__19_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__19);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_795_;
goto v___jp_769_;
}
case 2:
{
lean_object* v___x_796_; 
v___x_796_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__23, &l_Lean_IO_FS_Stream_writeLspMessage___closed__23_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__23);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_796_;
goto v___jp_769_;
}
case 3:
{
lean_object* v___x_797_; 
v___x_797_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__27, &l_Lean_IO_FS_Stream_writeLspMessage___closed__27_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__27);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_797_;
goto v___jp_769_;
}
case 4:
{
lean_object* v___x_798_; 
v___x_798_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__31, &l_Lean_IO_FS_Stream_writeLspMessage___closed__31_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__31);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_798_;
goto v___jp_769_;
}
case 5:
{
lean_object* v___x_799_; 
v___x_799_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__35, &l_Lean_IO_FS_Stream_writeLspMessage___closed__35_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__35);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_799_;
goto v___jp_769_;
}
case 6:
{
lean_object* v___x_800_; 
v___x_800_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__39, &l_Lean_IO_FS_Stream_writeLspMessage___closed__39_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__39);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_800_;
goto v___jp_769_;
}
case 7:
{
lean_object* v___x_801_; 
v___x_801_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__43, &l_Lean_IO_FS_Stream_writeLspMessage___closed__43_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__43);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_801_;
goto v___jp_769_;
}
case 8:
{
lean_object* v___x_802_; 
v___x_802_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__47, &l_Lean_IO_FS_Stream_writeLspMessage___closed__47_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__47);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_802_;
goto v___jp_769_;
}
case 9:
{
lean_object* v___x_803_; 
v___x_803_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__51, &l_Lean_IO_FS_Stream_writeLspMessage___closed__51_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__51);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_803_;
goto v___jp_769_;
}
case 10:
{
lean_object* v___x_804_; 
v___x_804_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__55, &l_Lean_IO_FS_Stream_writeLspMessage___closed__55_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__55);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_804_;
goto v___jp_769_;
}
case 11:
{
lean_object* v___x_805_; 
v___x_805_ = lean_obj_once(&l_Lean_IO_FS_Stream_writeLspMessage___closed__59, &l_Lean_IO_FS_Stream_writeLspMessage___closed__59_once, _init_l_Lean_IO_FS_Stream_writeLspMessage___closed__59);
v___y_770_ = v___x_793_;
v___y_771_ = v___x_791_;
v___y_772_ = v___x_792_;
v___y_773_ = v___x_805_;
goto v___jp_769_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_677_:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___y_682_; uint8_t v___y_683_; 
v___x_679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_679_, 0, v___x_676_);
lean_ctor_set(v___x_679_, 1, v___y_678_);
v___x_680_ = l_Lean_Json_mkObj(v___x_679_);
lean_dec_ref_known(v___x_679_, 2);
v___x_681_ = l_Lean_Json_compress(v___x_680_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeSerializedLspMessage(v_h_673_, v___x_681_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
lean_dec_ref(v___x_681_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspMessage___boxed(lean_object* v_h_823_, lean_object* v_msg_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspMessage(v_h_823_, v_msg_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___redArg(lean_object* v_inst_827_, lean_object* v_h_828_, lean_object* v_r_829_){
_start:
{
lean_object* v_id_831_; lean_object* v_method_832_; lean_object* v_param_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_848_; 
v_id_831_ = lean_ctor_get(v_r_829_, 0);
v_method_832_ = lean_ctor_get(v_r_829_, 1);
v_param_833_ = lean_ctor_get(v_r_829_, 2);
v_isSharedCheck_848_ = !lean_is_exclusive(v_r_829_);
if (v_isSharedCheck_848_ == 0)
{
v___x_835_ = v_r_829_;
v_isShared_836_ = v_isSharedCheck_848_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_param_833_);
lean_inc(v_method_832_);
lean_inc(v_id_831_);
lean_dec(v_r_829_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_848_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___y_838_; lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_827_, v_param_833_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
lean_object* v___x_846_; 
lean_dec(v___y_844_);
v___x_846_ = lean_box(0);
v___y_838_ = v___x_846_;
goto v___jp_837_;
}
else
{
lean_object* v___x_847_; 
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___y_844_);
v___y_838_ = v___x_847_;
goto v___jp_837_;
}
v___jp_837_:
{
lean_object* v___x_840_; 
if (v_isShared_836_ == 0)
{
lean_ctor_set(v___x_835_, 2, v___y_838_);
v___x_840_ = v___x_835_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v_id_831_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v_method_832_);
lean_ctor_set(v_reuseFailAlloc_843_, 2, v___y_838_);
v___x_840_ = v_reuseFailAlloc_843_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_828_, v___x_840_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___redArg___boxed(lean_object* v_inst_849_, lean_object* v_h_850_, lean_object* v_r_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___redArg(v_inst_849_, v_h_850_, v_r_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest(lean_object* v_00_u03b1_854_, lean_object* v_inst_855_, lean_object* v_h_856_, lean_object* v_r_857_){
_start:
{
return l_Lean_IO_FS_Stream_writeLspRequest___redArg(v_inst_855_, v_h_856_, v_r_857_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___boxed(lean_object* v_00_u03b1_861_, lean_object* v_inst_862_, lean_object* v_h_863_, lean_object* v_r_864_, lean_object* v_a_865_){
_start:
{
lean_object* v_res_866_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest(v_00_u03b1_861_, v_inst_862_, v_h_863_, v_r_864_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification___redArg(lean_object* v_inst_867_, lean_object* v_h_868_, lean_object* v_n_869_){
_start:
{
lean_object* v_method_871_; lean_object* v_param_872_; lean_object* v___x_874_; uint8_t v_isShared_875_; uint8_t v_isSharedCheck_887_; 
v_method_871_ = lean_ctor_get(v_n_869_, 0);
v_param_872_ = lean_ctor_get(v_n_869_, 1);
v_isSharedCheck_887_ = !lean_is_exclusive(v_n_869_);
if (v_isSharedCheck_887_ == 0)
{
v___x_874_ = v_n_869_;
v_isShared_875_ = v_isSharedCheck_887_;
goto v_resetjp_873_;
}
else
{
lean_inc(v_param_872_);
lean_inc(v_method_871_);
lean_dec(v_n_869_);
v___x_874_ = lean_box(0);
v_isShared_875_ = v_isSharedCheck_887_;
goto v_resetjp_873_;
}
v_resetjp_873_:
{
lean_object* v___y_877_; lean_object* v___y_883_; uint8_t v___y_884_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___redArg(v_inst_867_, v_param_872_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
lean_object* v___x_885_; 
lean_dec(v___y_883_);
v___x_885_ = lean_box(0);
v___y_877_ = v___x_885_;
goto v___jp_876_;
}
else
{
lean_object* v___x_886_; 
v___x_886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_886_, 0, v___y_883_);
v___y_877_ = v___x_886_;
goto v___jp_876_;
}
v___jp_876_:
{
lean_object* v___x_879_; 
if (v_isShared_875_ == 0)
{
lean_ctor_set_tag(v___x_874_, 1);
lean_ctor_set(v___x_874_, 1, v___y_877_);
v___x_879_ = v___x_874_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_method_871_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v___y_877_);
v___x_879_ = v_reuseFailAlloc_882_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_868_, v___x_879_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___redArg___boxed(lean_object* v_inst_888_, lean_object* v_h_889_, lean_object* v_n_890_, lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspNotification___redArg(v_inst_888_, v_h_889_, v_n_890_);
v_res_892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_892_, 0, _res.v0);
}
return v_res_892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification(lean_object* v_00_u03b1_893_, lean_object* v_inst_894_, lean_object* v_h_895_, lean_object* v_n_896_){
_start:
{
return l_Lean_IO_FS_Stream_writeLspNotification___redArg(v_inst_894_, v_h_895_, v_n_896_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___boxed(lean_object* v_00_u03b1_900_, lean_object* v_inst_901_, lean_object* v_h_902_, lean_object* v_n_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspNotification(v_00_u03b1_900_, v_inst_901_, v_h_902_, v_n_903_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponse___redArg(lean_object* v_inst_906_, lean_object* v_h_907_, lean_object* v_r_908_){
_start:
{
lean_object* v_id_910_; lean_object* v_result_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_921_; 
v_id_910_ = lean_ctor_get(v_r_908_, 0);
v_result_911_ = lean_ctor_get(v_r_908_, 1);
v_isSharedCheck_921_ = !lean_is_exclusive(v_r_908_);
if (v_isSharedCheck_921_ == 0)
{
v___x_913_ = v_r_908_;
v_isShared_914_ = v_isSharedCheck_921_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_result_911_);
lean_inc(v_id_910_);
lean_dec(v_r_908_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_921_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = lean_apply_1(v_inst_906_, v_result_911_);
if (v_isShared_914_ == 0)
{
lean_ctor_set_tag(v___x_913_, 2);
lean_ctor_set(v___x_913_, 1, v___x_915_);
v___x_917_ = v___x_913_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_id_910_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v___x_915_);
v___x_917_ = v_reuseFailAlloc_920_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_907_, v___x_917_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponse___redArg___boxed(lean_object* v_inst_922_, lean_object* v_h_923_, lean_object* v_r_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspResponse___redArg(v_inst_922_, v_h_923_, v_r_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponse(lean_object* v_00_u03b1_927_, lean_object* v_inst_928_, lean_object* v_h_929_, lean_object* v_r_930_){
_start:
{
return l_Lean_IO_FS_Stream_writeLspResponse___redArg(v_inst_928_, v_h_929_, v_r_930_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponse___boxed(lean_object* v_00_u03b1_934_, lean_object* v_inst_935_, lean_object* v_h_936_, lean_object* v_r_937_, lean_object* v_a_938_){
_start:
{
lean_object* v_res_939_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspResponse(v_00_u03b1_934_, v_inst_935_, v_h_936_, v_r_937_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseError(lean_object* v_h_940_, lean_object* v_e_941_){
_start:
{
lean_object* v_id_943_; uint8_t v_code_944_; lean_object* v_message_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_955_; 
v_id_943_ = lean_ctor_get(v_e_941_, 0);
v_code_944_ = lean_ctor_get_uint8(v_e_941_, sizeof(void*)*3);
v_message_945_ = lean_ctor_get(v_e_941_, 1);
v_isSharedCheck_955_ = !lean_is_exclusive(v_e_941_);
if (v_isSharedCheck_955_ == 0)
{
lean_object* v_unused_956_; 
v_unused_956_ = lean_ctor_get(v_e_941_, 2);
lean_dec(v_unused_956_);
v___x_947_ = v_e_941_;
v_isShared_948_ = v_isSharedCheck_955_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_message_945_);
lean_inc(v_id_943_);
lean_dec(v_e_941_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_955_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; lean_object* v___x_951_; 
v___x_949_ = lean_box(0);
if (v_isShared_948_ == 0)
{
lean_ctor_set_tag(v___x_947_, 3);
lean_ctor_set(v___x_947_, 2, v___x_949_);
v___x_951_ = v___x_947_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_id_943_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v_message_945_);
lean_ctor_set(v_reuseFailAlloc_954_, 2, v___x_949_);
lean_ctor_set_uint8(v_reuseFailAlloc_954_, sizeof(void*)*3, v_code_944_);
v___x_951_ = v_reuseFailAlloc_954_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_940_, v___x_951_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseError___boxed(lean_object* v_h_957_, lean_object* v_e_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspResponseError(v_h_957_, v_e_958_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg(lean_object* v_inst_961_, lean_object* v_h_962_, lean_object* v_e_963_){
_start:
{
lean_object* v_id_965_; uint8_t v_code_966_; lean_object* v_message_967_; lean_object* v_data_x3f_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_989_; 
v_id_965_ = lean_ctor_get(v_e_963_, 0);
v_code_966_ = lean_ctor_get_uint8(v_e_963_, sizeof(void*)*3);
v_message_967_ = lean_ctor_get(v_e_963_, 1);
v_data_x3f_968_ = lean_ctor_get(v_e_963_, 2);
v_isSharedCheck_989_ = !lean_is_exclusive(v_e_963_);
if (v_isSharedCheck_989_ == 0)
{
v___x_970_ = v_e_963_;
v_isShared_971_ = v_isSharedCheck_989_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_data_x3f_968_);
lean_inc(v_message_967_);
lean_inc(v_id_965_);
lean_dec(v_e_963_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_989_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___y_973_; 
if (!lean_is_scalar(v_data_x3f_968_))
{
lean_object* v_val_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_988_; 
v_val_980_ = lean_ctor_get(v_data_x3f_968_, 0);
v_isSharedCheck_988_ = !lean_is_exclusive(v_data_x3f_968_);
if (v_isSharedCheck_988_ == 0)
{
v___x_982_ = v_data_x3f_968_;
v_isShared_983_ = v_isSharedCheck_988_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_val_980_);
lean_dec(v_data_x3f_968_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_988_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_984_; lean_object* v___x_986_; 
v___x_984_ = lean_apply_1(v_inst_961_, v_val_980_);
if (v_isShared_983_ == 0)
{
lean_ctor_set(v___x_982_, 0, v___x_984_);
v___x_986_ = v___x_982_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v___x_984_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
v___y_973_ = v___x_986_;
goto v___jp_972_;
}
}
}
else
{
lean_object* v___x_979_; 
lean_dec_ref(v_inst_961_);
v___x_979_ = lean_box(0);
v___y_973_ = v___x_979_;
goto v___jp_972_;
}
v___jp_972_:
{
lean_object* v___x_975_; 
if (v_isShared_971_ == 0)
{
lean_ctor_set_tag(v___x_970_, 3);
lean_ctor_set(v___x_970_, 2, v___y_973_);
v___x_975_ = v___x_970_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_id_965_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_message_967_);
lean_ctor_set(v_reuseFailAlloc_978_, 2, v___y_973_);
lean_ctor_set_uint8(v_reuseFailAlloc_978_, sizeof(void*)*3, v_code_966_);
v___x_975_ = v_reuseFailAlloc_978_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_962_, v___x_975_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg___boxed(lean_object* v_inst_990_, lean_object* v_h_991_, lean_object* v_e_992_, lean_object* v_a_993_){
_start:
{
lean_object* v_res_994_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg(v_inst_990_, v_h_991_, v_e_992_);
v_res_994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_994_, 0, _res.v0);
}
return v_res_994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspResponseErrorWithData(lean_object* v_00_u03b1_995_, lean_object* v_inst_996_, lean_object* v_h_997_, lean_object* v_e_998_){
_start:
{
return l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___redArg(v_inst_996_, v_h_997_, v_e_998_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspResponseErrorWithData___boxed(lean_object* v_00_u03b1_1002_, lean_object* v_inst_1003_, lean_object* v_h_1004_, lean_object* v_e_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspResponseErrorWithData(v_00_u03b1_1002_, v_inst_1003_, v_h_1004_, v_e_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
return v_res_1007_;
}
}
lean_object* runtime_initialize_Lean_Data_JsonRpc(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Lsp_Communication(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Lsp_Communication(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_JsonRpc(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Lsp_Communication(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_JsonRpc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Lsp_Communication(builtin);
}
#ifdef __cplusplus
}
#endif
