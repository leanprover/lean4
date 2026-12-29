// Lean compiler output
// Module: Std.Http.Protocol.H1.Message
// Imports: import Init.Data.Array public import Std.Http.Data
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Std_Http_Header_Connection_parse(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Std_Http_Header_Name_contentLength;
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_Std_Http_Response_instReprHead_repr___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Http_Request_instReprHead_repr___redArg(lean_object*);
extern lean_object* l_Std_Http_Headers_empty;
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t l_Std_Http_instBEqVersion_beq(uint8_t, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Std_Http_Header_Name_expect;
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Http_Internal_appendFieldLine___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Headers_fold___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint16_t l_Std_Http_Status_toCode(lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* l_Std_Http_Internal_appendNat(lean_object*, lean_object*);
lean_object* l_Std_Http_Status_reasonPhrase(lean_object*);
lean_object* l_Std_Http_URI_Query_formatOption(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Path_render(lean_object*, uint8_t, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_uv_ntop_v4(lean_object*);
lean_object* lean_uv_ntop_v6(lean_object*);
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
extern lean_object* l_Std_Http_Header_Name_connection;
size_t lean_array_size(lean_object*);
lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Std_Http_Header_ContentLength_parse(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_instBEqDirection_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instBEqDirection_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_instBEqDirection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_instBEqDirection_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instBEqDirection___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_instBEqDirection___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_instBEqDirection = (const lean_object*)&l_Std_Http_Protocol_H1_instBEqDirection___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Direction_swap(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_swap___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_headers(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_headers___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_setHeaders(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_setHeaders___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_version(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_version___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_Message_Head_getSize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Message_Head_getSize___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Message_Head_getSize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Message_Head_getSize___closed__1_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Message_Head_getSize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Message_Head_getSize___closed__1_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Message_Head_getSize___closed__2_value;
static const lean_array_object l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "keep-alive"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "close"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_shouldKeepAlive(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_shouldKeepAlive___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_instReprHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_instReprHead___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instReprHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_instReprHead___closed__0_value;
static const lean_closure_object l_Std_Http_Protocol_H1_instReprHead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_instReprHead___aux__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instReprHead___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_instReprHead___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\r\n"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2;
static const lean_closure_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_appendFieldLine___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__3_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/1.0"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__4_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/1.1"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__7 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__7_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/2.0"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__10 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__10_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/3.0"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__13 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__13_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__18 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__18_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "//"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__19 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__19_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__20 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__20_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__21 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__21_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__22 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__22_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ACL"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__23 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__23_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "BASELINE-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__24 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__24_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "BIND"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__25 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__25_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CHECKIN"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__26 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__26_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__27 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__27_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CONNECT"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__28 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__28_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COPY"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__29 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__29_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DELETE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__30 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__30_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "GET"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__31 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__31_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__32 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__32_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "LABEL"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__33 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__33_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LINK"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__34 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__34_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LOCK"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__35 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__35_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MERGE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__36 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__36_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKACTIVITY"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__37 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__37_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKCALENDAR"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__38 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__38_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MKCOL"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__39 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__39_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "MKREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__40 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__40_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MKWORKSPACE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__41 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__41_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "MOVE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__42 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__42_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "OPTIONS"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__43 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__43_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ORDERPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__44 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__44_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PATCH"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__45 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__45_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "POST"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__46 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__46_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PRI"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__47 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__47_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "PROPFIND"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__48 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__48_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "PROPPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__49 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__49_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PUT"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__50 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__50_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "QUERY"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__51 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__51_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REBIND"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__52 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__52_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REPORT"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__53 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__53_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "SEARCH"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__54 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__54_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TRACE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__55 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__55_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNBIND"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__56 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__56_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "UNCHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__57 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__57_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLINK"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__58 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__58_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLOCK"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__59 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__59_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UPDATE"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__60 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__60_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "UPDATEREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__61 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__61_value;
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "VERSION-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__62 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__62_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "200 OK"};
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_instEncodeV11Head___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___closed__0_value;
static const lean_closure_object l_Std_Http_Protocol_H1_instEncodeV11Head___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__0(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "100-continue"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__1_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__2_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_hasExpectContinue(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_hasExpectContinue___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0;
static lean_once_cell_t l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Http_Protocol_H1_Direction_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_Http_Protocol_H1_Direction_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_Http_Protocol_H1_Direction_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___redArg(lean_object* v_receiving_22_){
_start:
{
lean_inc(v_receiving_22_);
return v_receiving_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___redArg___boxed(lean_object* v_receiving_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Http_Protocol_H1_Direction_receiving_elim___redArg(v_receiving_23_);
lean_dec(v_receiving_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_receiving_28_){
_start:
{
lean_inc(v_receiving_28_);
return v_receiving_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_receiving_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_receiving_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_Http_Protocol_H1_Direction_receiving_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_receiving_32_);
lean_dec(v_receiving_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___redArg(lean_object* v_sending_35_){
_start:
{
lean_inc(v_sending_35_);
return v_sending_35_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___redArg___boxed(lean_object* v_sending_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Http_Protocol_H1_Direction_sending_elim___redArg(v_sending_36_);
lean_dec(v_sending_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_sending_41_){
_start:
{
lean_inc(v_sending_41_);
return v_sending_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_sending_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_sending_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_Http_Protocol_H1_Direction_sending_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_sending_45_);
lean_dec(v_sending_45_);
return v_res_47_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_instBEqDirection_beq(uint8_t v_x_48_, uint8_t v_y_49_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_50_ = lean_box(v_x_48_);
v___x_51_ = lean_obj_tag_nat(v___x_50_);
lean_dec(v___x_50_);
v___x_52_ = lean_box(v_y_49_);
v___x_53_ = lean_obj_tag_nat(v___x_52_);
lean_dec(v___x_52_);
v___x_54_ = lean_nat_dec_eq(v___x_51_, v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instBEqDirection_beq___boxed(lean_object* v_x_55_, lean_object* v_y_56_){
_start:
{
uint8_t v_x_24__boxed_57_; uint8_t v_y_25__boxed_58_; uint8_t v_res_59_; lean_object* v_r_60_; 
v_x_24__boxed_57_ = lean_unbox(v_x_55_);
v_y_25__boxed_58_ = lean_unbox(v_y_56_);
v_res_59_ = l_Std_Http_Protocol_H1_instBEqDirection_beq(v_x_24__boxed_57_, v_y_25__boxed_58_);
v_r_60_ = lean_box(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Direction_swap(uint8_t v_x_63_){
_start:
{
if (v_x_63_ == 0)
{
uint8_t v___x_64_; 
v___x_64_ = 1;
return v___x_64_;
}
else
{
uint8_t v___x_65_; 
v___x_65_ = 0;
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Direction_swap___boxed(lean_object* v_x_66_){
_start:
{
uint8_t v_x_18__boxed_67_; uint8_t v_res_68_; lean_object* v_r_69_; 
v_x_18__boxed_67_ = lean_unbox(v_x_66_);
v_res_68_ = l_Std_Http_Protocol_H1_Direction_swap(v_x_18__boxed_67_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_headers(uint8_t v_dir_70_, lean_object* v_m_71_){
_start:
{
lean_object* v_headers_72_; 
v_headers_72_ = lean_ctor_get(v_m_71_, 1);
lean_inc_ref(v_headers_72_);
return v_headers_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_headers___boxed(lean_object* v_dir_73_, lean_object* v_m_74_){
_start:
{
uint8_t v_dir_boxed_75_; lean_object* v_res_76_; 
v_dir_boxed_75_ = lean_unbox(v_dir_73_);
v_res_76_ = l_Std_Http_Protocol_H1_Message_Head_headers(v_dir_boxed_75_, v_m_74_);
lean_dec(v_m_74_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_setHeaders(uint8_t v_dir_77_, lean_object* v_m_78_, lean_object* v_headers_79_){
_start:
{
if (v_dir_77_ == 0)
{
uint8_t v_method_80_; uint8_t v_version_81_; lean_object* v_uri_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_89_; 
v_method_80_ = lean_ctor_get_uint8(v_m_78_, sizeof(void*)*2);
v_version_81_ = lean_ctor_get_uint8(v_m_78_, sizeof(void*)*2 + 1);
v_uri_82_ = lean_ctor_get(v_m_78_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v_m_78_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_m_78_, 1);
lean_dec(v_unused_90_);
v___x_84_ = v_m_78_;
v_isShared_85_ = v_isSharedCheck_89_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_uri_82_);
lean_dec(v_m_78_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_89_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v___x_87_; 
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 1, v_headers_79_);
v___x_87_ = v___x_84_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_uri_82_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_headers_79_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*2, v_method_80_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*2 + 1, v_version_81_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
return v___x_87_;
}
}
}
else
{
lean_object* v_status_91_; uint8_t v_version_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_99_; 
v_status_91_ = lean_ctor_get(v_m_78_, 0);
v_version_92_ = lean_ctor_get_uint8(v_m_78_, sizeof(void*)*2);
v_isSharedCheck_99_ = !lean_is_exclusive(v_m_78_);
if (v_isSharedCheck_99_ == 0)
{
lean_object* v_unused_100_; 
v_unused_100_ = lean_ctor_get(v_m_78_, 1);
lean_dec(v_unused_100_);
v___x_94_ = v_m_78_;
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_status_91_);
lean_dec(v_m_78_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_97_; 
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 1, v_headers_79_);
v___x_97_ = v___x_94_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_status_91_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v_headers_79_);
lean_ctor_set_uint8(v_reuseFailAlloc_98_, sizeof(void*)*2, v_version_92_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_setHeaders___boxed(lean_object* v_dir_101_, lean_object* v_m_102_, lean_object* v_headers_103_){
_start:
{
uint8_t v_dir_boxed_104_; lean_object* v_res_105_; 
v_dir_boxed_104_ = lean_unbox(v_dir_101_);
v_res_105_ = l_Std_Http_Protocol_H1_Message_Head_setHeaders(v_dir_boxed_104_, v_m_102_, v_headers_103_);
return v_res_105_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_version(uint8_t v_dir_106_, lean_object* v_m_107_){
_start:
{
if (v_dir_106_ == 0)
{
uint8_t v_version_108_; 
v_version_108_ = lean_ctor_get_uint8(v_m_107_, sizeof(void*)*2 + 1);
return v_version_108_;
}
else
{
uint8_t v_version_109_; 
v_version_109_ = lean_ctor_get_uint8(v_m_107_, sizeof(void*)*2);
return v_version_109_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_version___boxed(lean_object* v_dir_110_, lean_object* v_m_111_){
_start:
{
uint8_t v_dir_boxed_112_; uint8_t v_res_113_; lean_object* v_r_114_; 
v_dir_boxed_112_ = lean_unbox(v_dir_110_);
v_res_113_ = l_Std_Http_Protocol_H1_Message_Head_version(v_dir_boxed_112_, v_m_111_);
lean_dec(v_m_111_);
v_r_114_ = lean_box(v_res_113_);
return v_r_114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0(lean_object* v_as_115_, size_t v_i_116_, size_t v_stop_117_, lean_object* v_b_118_){
_start:
{
lean_object* v___y_120_; uint8_t v___x_124_; 
v___x_124_ = lean_usize_dec_eq(v_i_116_, v_stop_117_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; lean_object* v_fst_126_; lean_object* v_snd_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_125_ = lean_array_uget_borrowed(v_as_115_, v_i_116_);
v_fst_126_ = lean_ctor_get(v___x_125_, 0);
v_snd_127_ = lean_ctor_get(v___x_125_, 1);
v___x_128_ = l_Std_Http_Header_Name_transferEncoding;
v___x_129_ = lean_string_dec_eq(v_fst_126_, v___x_128_);
if (v___x_129_ == 0)
{
v___y_120_ = v_b_118_;
goto v___jp_119_;
}
else
{
lean_object* v___x_130_; 
lean_inc(v_snd_127_);
v___x_130_ = lean_array_push(v_b_118_, v_snd_127_);
v___y_120_ = v___x_130_;
goto v___jp_119_;
}
}
else
{
return v_b_118_;
}
v___jp_119_:
{
size_t v___x_121_; size_t v___x_122_; 
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_add(v_i_116_, v___x_121_);
v_i_116_ = v___x_122_;
v_b_118_ = v___y_120_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0___boxed(lean_object* v_as_131_, lean_object* v_i_132_, lean_object* v_stop_133_, lean_object* v_b_134_){
_start:
{
size_t v_i_boxed_135_; size_t v_stop_boxed_136_; lean_object* v_res_137_; 
v_i_boxed_135_ = lean_unbox_usize(v_i_132_);
lean_dec(v_i_132_);
v_stop_boxed_136_ = lean_unbox_usize(v_stop_133_);
lean_dec(v_stop_133_);
v_res_137_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0(v_as_131_, v_i_boxed_135_, v_stop_boxed_136_, v_b_134_);
lean_dec_ref(v_as_131_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1(lean_object* v_as_138_, size_t v_i_139_, size_t v_stop_140_, lean_object* v_b_141_){
_start:
{
lean_object* v___y_143_; uint8_t v___x_147_; 
v___x_147_ = lean_usize_dec_eq(v_i_139_, v_stop_140_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v_fst_149_; lean_object* v_snd_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_148_ = lean_array_uget_borrowed(v_as_138_, v_i_139_);
v_fst_149_ = lean_ctor_get(v___x_148_, 0);
v_snd_150_ = lean_ctor_get(v___x_148_, 1);
v___x_151_ = l_Std_Http_Header_Name_contentLength;
v___x_152_ = lean_string_dec_eq(v_fst_149_, v___x_151_);
if (v___x_152_ == 0)
{
v___y_143_ = v_b_141_;
goto v___jp_142_;
}
else
{
lean_object* v___x_153_; 
lean_inc(v_snd_150_);
v___x_153_ = lean_array_push(v_b_141_, v_snd_150_);
v___y_143_ = v___x_153_;
goto v___jp_142_;
}
}
else
{
return v_b_141_;
}
v___jp_142_:
{
size_t v___x_144_; size_t v___x_145_; 
v___x_144_ = ((size_t)1ULL);
v___x_145_ = lean_usize_add(v_i_139_, v___x_144_);
v_i_139_ = v___x_145_;
v_b_141_ = v___y_143_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1___boxed(lean_object* v_as_154_, lean_object* v_i_155_, lean_object* v_stop_156_, lean_object* v_b_157_){
_start:
{
size_t v_i_boxed_158_; size_t v_stop_boxed_159_; lean_object* v_res_160_; 
v_i_boxed_158_ = lean_unbox_usize(v_i_155_);
lean_dec(v_i_155_);
v_stop_boxed_159_ = lean_unbox_usize(v_stop_156_);
lean_dec(v_stop_156_);
v_res_160_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1(v_as_154_, v_i_boxed_158_, v_stop_boxed_159_, v_b_157_);
lean_dec_ref(v_as_154_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize(uint8_t v_dir_169_, lean_object* v_message_170_, uint8_t v_allowEOFBody_171_){
_start:
{
lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___x_214_; lean_object* v___y_216_; lean_object* v___y_225_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_214_ = l_Std_Http_Protocol_H1_Message_Head_headers(v_dir_169_, v_message_170_);
v___x_231_ = lean_unsigned_to_nat(0u);
v___x_232_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3));
v___x_233_ = lean_array_get_size(v___x_214_);
v___x_234_ = lean_nat_dec_lt(v___x_231_, v___x_233_);
if (v___x_234_ == 0)
{
v___y_225_ = v___x_232_;
goto v___jp_224_;
}
else
{
size_t v___x_235_; size_t v___x_236_; lean_object* v___x_237_; 
v___x_235_ = ((size_t)0ULL);
v___x_236_ = lean_usize_of_nat(v___x_233_);
v___x_237_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__1(v___x_214_, v___x_235_, v___x_236_, v___x_232_);
v___y_225_ = v___x_237_;
goto v___jp_224_;
}
v___jp_172_:
{
lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_175_ = lean_array_get_size(v___y_174_);
v___x_176_ = lean_unsigned_to_nat(0u);
v___x_177_ = lean_nat_dec_eq(v___x_175_, v___x_176_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; 
v___x_178_ = l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(v___y_174_);
lean_dec_ref(v___y_174_);
if (lean_obj_tag(v___x_178_) == 1)
{
lean_object* v_val_179_; uint8_t v___x_180_; 
v_val_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_val_179_);
lean_dec_ref_known(v___x_178_, 1);
v___x_180_ = lean_unbox(v_val_179_);
lean_dec(v_val_179_);
if (v___x_180_ == 1)
{
if (lean_obj_tag(v___y_173_) == 0)
{
uint8_t v___x_181_; uint8_t v___x_182_; uint8_t v___x_183_; 
v___x_181_ = l_Std_Http_Protocol_H1_Message_Head_version(v_dir_169_, v_message_170_);
v___x_182_ = 0;
v___x_183_ = l_Std_Http_instBEqVersion_beq(v___x_181_, v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; 
v___x_184_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__0));
return v___x_184_;
}
else
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(0);
return v___x_185_;
}
}
else
{
lean_object* v___x_186_; 
lean_dec(v___y_173_);
v___x_186_ = lean_box(0);
return v___x_186_;
}
}
else
{
lean_object* v___x_187_; 
lean_dec(v___y_173_);
v___x_187_ = lean_box(0);
return v___x_187_;
}
}
else
{
lean_object* v___x_188_; 
lean_dec(v___x_178_);
lean_dec(v___y_173_);
v___x_188_ = lean_box(0);
return v___x_188_;
}
}
else
{
lean_dec_ref(v___y_174_);
if (!lean_is_scalar(v___y_173_))
{
lean_object* v_val_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_213_; 
v_val_191_ = lean_ctor_get(v___y_173_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v___y_173_);
if (v_isSharedCheck_213_ == 0)
{
v___x_193_ = v___y_173_;
v_isShared_194_ = v_isSharedCheck_213_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_val_191_);
lean_dec(v___y_173_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_213_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_195_ = lean_array_get_size(v_val_191_);
v___x_196_ = lean_unsigned_to_nat(1u);
v___x_197_ = lean_nat_dec_eq(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_del_object(v___x_193_);
lean_dec(v_val_191_);
v___x_198_ = lean_box(0);
return v___x_198_;
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_array_fget(v_val_191_, v___x_176_);
lean_dec(v_val_191_);
v___x_200_ = l_Std_Http_Header_ContentLength_parse(v___x_199_);
lean_dec(v___x_199_);
if (!lean_is_scalar(v___x_200_))
{
lean_object* v_val_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_212_; 
v_val_202_ = lean_ctor_get(v___x_200_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_212_ == 0)
{
v___x_204_ = v___x_200_;
v_isShared_205_ = v_isSharedCheck_212_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_val_202_);
lean_dec(v___x_200_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_212_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_207_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 0, v_val_202_);
v___x_207_ = v___x_193_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_val_202_);
v___x_207_ = v_reuseFailAlloc_211_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_object* v___x_209_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 0, v___x_207_);
v___x_209_ = v___x_204_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v___x_207_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
}
}
else
{
lean_object* v___x_201_; 
lean_del_object(v___x_193_);
v___x_201_ = lean_box(0);
return v___x_201_;
}
}
}
}
else
{
if (v_allowEOFBody_171_ == 0)
{
lean_object* v___x_189_; 
v___x_189_ = lean_box(0);
return v___x_189_;
}
else
{
lean_object* v___x_190_; 
v___x_190_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__2));
return v___x_190_;
}
}
}
}
v___jp_215_:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3));
v___x_219_ = lean_array_get_size(v___x_214_);
v___x_220_ = lean_nat_dec_lt(v___x_217_, v___x_219_);
if (v___x_220_ == 0)
{
lean_dec_ref(v___x_214_);
v___y_173_ = v___y_216_;
v___y_174_ = v___x_218_;
goto v___jp_172_;
}
else
{
size_t v___x_221_; size_t v___x_222_; lean_object* v___x_223_; 
v___x_221_ = ((size_t)0ULL);
v___x_222_ = lean_usize_of_nat(v___x_219_);
v___x_223_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_getSize_spec__0(v___x_214_, v___x_221_, v___x_222_, v___x_218_);
lean_dec_ref(v___x_214_);
v___y_173_ = v___y_216_;
v___y_174_ = v___x_223_;
goto v___jp_172_;
}
}
v___jp_224_:
{
lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_226_ = lean_array_get_size(v___y_225_);
v___x_227_ = lean_unsigned_to_nat(0u);
v___x_228_ = lean_nat_dec_eq(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v___y_225_);
v___y_216_ = v___x_229_;
goto v___jp_215_;
}
else
{
lean_object* v___x_230_; 
lean_dec_ref(v___y_225_);
v___x_230_ = lean_box(0);
v___y_216_ = v___x_230_;
goto v___jp_215_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize___boxed(lean_object* v_dir_238_, lean_object* v_message_239_, lean_object* v_allowEOFBody_240_){
_start:
{
uint8_t v_dir_boxed_241_; uint8_t v_allowEOFBody_boxed_242_; lean_object* v_res_243_; 
v_dir_boxed_241_ = lean_unbox(v_dir_238_);
v_allowEOFBody_boxed_242_ = lean_unbox(v_allowEOFBody_240_);
v_res_243_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v_dir_boxed_241_, v_message_239_, v_allowEOFBody_boxed_242_);
lean_dec(v_message_239_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4(lean_object* v_as_244_, size_t v_i_245_, size_t v_stop_246_, lean_object* v_b_247_){
_start:
{
lean_object* v___y_249_; uint8_t v___x_253_; 
v___x_253_ = lean_usize_dec_eq(v_i_245_, v_stop_246_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v_fst_255_; lean_object* v_snd_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_254_ = lean_array_uget_borrowed(v_as_244_, v_i_245_);
v_fst_255_ = lean_ctor_get(v___x_254_, 0);
v_snd_256_ = lean_ctor_get(v___x_254_, 1);
v___x_257_ = l_Std_Http_Header_Name_connection;
v___x_258_ = lean_string_dec_eq(v_fst_255_, v___x_257_);
if (v___x_258_ == 0)
{
v___y_249_ = v_b_247_;
goto v___jp_248_;
}
else
{
lean_object* v___x_259_; 
lean_inc(v_snd_256_);
v___x_259_ = lean_array_push(v_b_247_, v_snd_256_);
v___y_249_ = v___x_259_;
goto v___jp_248_;
}
}
else
{
return v_b_247_;
}
v___jp_248_:
{
size_t v___x_250_; size_t v___x_251_; 
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_add(v_i_245_, v___x_250_);
v_i_245_ = v___x_251_;
v_b_247_ = v___y_249_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4___boxed(lean_object* v_as_260_, lean_object* v_i_261_, lean_object* v_stop_262_, lean_object* v_b_263_){
_start:
{
size_t v_i_boxed_264_; size_t v_stop_boxed_265_; lean_object* v_res_266_; 
v_i_boxed_264_ = lean_unbox_usize(v_i_261_);
lean_dec(v_i_261_);
v_stop_boxed_265_ = lean_unbox_usize(v_stop_262_);
lean_dec(v_stop_262_);
v_res_266_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4(v_as_260_, v_i_boxed_264_, v_stop_boxed_265_, v_b_263_);
lean_dec_ref(v_as_260_);
return v_res_266_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0(lean_object* v_a_267_, lean_object* v_as_268_, size_t v_i_269_, size_t v_stop_270_){
_start:
{
uint8_t v___x_271_; 
v___x_271_ = lean_usize_dec_eq(v_i_269_, v_stop_270_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_272_ = lean_array_uget_borrowed(v_as_268_, v_i_269_);
v___x_273_ = lean_string_dec_eq(v_a_267_, v___x_272_);
if (v___x_273_ == 0)
{
size_t v___x_274_; size_t v___x_275_; 
v___x_274_ = ((size_t)1ULL);
v___x_275_ = lean_usize_add(v_i_269_, v___x_274_);
v_i_269_ = v___x_275_;
goto _start;
}
else
{
return v___x_273_;
}
}
else
{
uint8_t v___x_277_; 
v___x_277_ = 0;
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0___boxed(lean_object* v_a_278_, lean_object* v_as_279_, lean_object* v_i_280_, lean_object* v_stop_281_){
_start:
{
size_t v_i_boxed_282_; size_t v_stop_boxed_283_; uint8_t v_res_284_; lean_object* v_r_285_; 
v_i_boxed_282_ = lean_unbox_usize(v_i_280_);
lean_dec(v_i_280_);
v_stop_boxed_283_ = lean_unbox_usize(v_stop_281_);
lean_dec(v_stop_281_);
v_res_284_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0(v_a_278_, v_as_279_, v_i_boxed_282_, v_stop_boxed_283_);
lean_dec_ref(v_as_279_);
lean_dec_ref(v_a_278_);
v_r_285_ = lean_box(v_res_284_);
return v_r_285_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0(lean_object* v_as_286_, lean_object* v_a_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(0u);
v___x_289_ = lean_array_get_size(v_as_286_);
v___x_290_ = lean_nat_dec_lt(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
return v___x_290_;
}
else
{
size_t v___x_291_; size_t v___x_292_; uint8_t v___x_293_; 
v___x_291_ = ((size_t)0ULL);
v___x_292_ = lean_usize_of_nat(v___x_289_);
v___x_293_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0_spec__0(v_a_287_, v_as_286_, v___x_291_, v___x_292_);
return v___x_293_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0___boxed(lean_object* v_as_294_, lean_object* v_a_295_){
_start:
{
uint8_t v_res_296_; lean_object* v_r_297_; 
v_res_296_ = l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0(v_as_294_, v_a_295_);
lean_dec_ref(v_a_295_);
lean_dec_ref(v_as_294_);
v_r_297_ = lean_box(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2(lean_object* v_as_299_, size_t v_i_300_, size_t v_stop_301_){
_start:
{
uint8_t v___x_302_; 
v___x_302_ = lean_usize_dec_eq(v_i_300_, v_stop_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_303_ = lean_array_uget_borrowed(v_as_299_, v_i_300_);
v___x_304_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___closed__0));
v___x_305_ = l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0(v___x_303_, v___x_304_);
if (v___x_305_ == 0)
{
size_t v___x_306_; size_t v___x_307_; 
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_i_300_, v___x_306_);
v_i_300_ = v___x_307_;
goto _start;
}
else
{
return v___x_305_;
}
}
else
{
uint8_t v___x_309_; 
v___x_309_ = 0;
return v___x_309_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2___boxed(lean_object* v_as_310_, lean_object* v_i_311_, lean_object* v_stop_312_){
_start:
{
size_t v_i_boxed_313_; size_t v_stop_boxed_314_; uint8_t v_res_315_; lean_object* v_r_316_; 
v_i_boxed_313_ = lean_unbox_usize(v_i_311_);
lean_dec(v_i_311_);
v_stop_boxed_314_ = lean_unbox_usize(v_stop_312_);
lean_dec(v_stop_312_);
v_res_315_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2(v_as_310_, v_i_boxed_313_, v_stop_boxed_314_);
lean_dec_ref(v_as_310_);
v_r_316_ = lean_box(v_res_315_);
return v_r_316_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1(size_t v_sz_317_, size_t v_i_318_, lean_object* v_bs_319_){
_start:
{
uint8_t v___x_320_; 
v___x_320_ = lean_usize_dec_lt(v_i_318_, v_sz_317_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; 
v___x_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_321_, 0, v_bs_319_);
return v___x_321_;
}
else
{
lean_object* v_v_322_; lean_object* v___x_323_; 
v_v_322_ = lean_array_uget_borrowed(v_bs_319_, v_i_318_);
v___x_323_ = l_Std_Http_Header_Connection_parse(v_v_322_);
if (!lean_is_scalar(v___x_323_))
{
lean_object* v_val_325_; lean_object* v___x_326_; lean_object* v_bs_x27_327_; size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v_val_325_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_val_325_);
lean_dec_ref_known(v___x_323_, 1);
v___x_326_ = lean_unsigned_to_nat(0u);
v_bs_x27_327_ = lean_array_uset(v_bs_319_, v_i_318_, v___x_326_);
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_add(v_i_318_, v___x_328_);
v___x_330_ = lean_array_uset(v_bs_x27_327_, v_i_318_, v_val_325_);
v_i_318_ = v___x_329_;
v_bs_319_ = v___x_330_;
goto _start;
}
else
{
lean_object* v___x_324_; 
lean_dec_ref(v_bs_319_);
v___x_324_ = lean_box(0);
return v___x_324_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1___boxed(lean_object* v_sz_332_, lean_object* v_i_333_, lean_object* v_bs_334_){
_start:
{
size_t v_sz_boxed_335_; size_t v_i_boxed_336_; lean_object* v_res_337_; 
v_sz_boxed_335_ = lean_unbox_usize(v_sz_332_);
lean_dec(v_sz_332_);
v_i_boxed_336_ = lean_unbox_usize(v_i_333_);
lean_dec(v_i_333_);
v_res_337_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1(v_sz_boxed_335_, v_i_boxed_336_, v_bs_334_);
return v_res_337_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3(lean_object* v_as_339_, size_t v_i_340_, size_t v_stop_341_){
_start:
{
uint8_t v___x_342_; 
v___x_342_ = lean_usize_dec_eq(v_i_340_, v_stop_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_343_ = lean_array_uget_borrowed(v_as_339_, v_i_340_);
v___x_344_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___closed__0));
v___x_345_ = l_Array_contains___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__0(v___x_343_, v___x_344_);
if (v___x_345_ == 0)
{
size_t v___x_346_; size_t v___x_347_; 
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_add(v_i_340_, v___x_346_);
v_i_340_ = v___x_347_;
goto _start;
}
else
{
return v___x_345_;
}
}
else
{
uint8_t v___x_349_; 
v___x_349_ = 0;
return v___x_349_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3___boxed(lean_object* v_as_350_, lean_object* v_i_351_, lean_object* v_stop_352_){
_start:
{
size_t v_i_boxed_353_; size_t v_stop_boxed_354_; uint8_t v_res_355_; lean_object* v_r_356_; 
v_i_boxed_353_ = lean_unbox_usize(v_i_351_);
lean_dec(v_i_351_);
v_stop_boxed_354_ = lean_unbox_usize(v_stop_352_);
lean_dec(v_stop_352_);
v_res_355_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3(v_as_350_, v_i_boxed_353_, v_stop_boxed_354_);
lean_dec_ref(v_as_350_);
v_r_356_ = lean_box(v_res_355_);
return v_r_356_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_shouldKeepAlive(uint8_t v_dir_357_, lean_object* v_message_358_){
_start:
{
size_t v___y_360_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_371_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_386_ = l_Std_Http_Protocol_H1_Message_Head_headers(v_dir_357_, v_message_358_);
v___x_387_ = lean_unsigned_to_nat(0u);
v___x_388_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3));
v___x_389_ = lean_array_get_size(v___x_386_);
v___x_390_ = lean_nat_dec_lt(v___x_387_, v___x_389_);
if (v___x_390_ == 0)
{
lean_dec_ref(v___x_386_);
v___y_371_ = v___x_388_;
goto v___jp_370_;
}
else
{
size_t v___x_391_; size_t v___x_392_; lean_object* v___x_393_; 
v___x_391_ = ((size_t)0ULL);
v___x_392_ = lean_usize_of_nat(v___x_389_);
v___x_393_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__4(v___x_386_, v___x_391_, v___x_392_, v___x_388_);
lean_dec_ref(v___x_386_);
v___y_371_ = v___x_393_;
goto v___jp_370_;
}
v___jp_359_:
{
uint8_t v___x_364_; uint8_t v___x_365_; uint8_t v___x_366_; 
v___x_364_ = l_Std_Http_Protocol_H1_Message_Head_version(v_dir_357_, v_message_358_);
v___x_365_ = 1;
v___x_366_ = l_Std_Http_instBEqVersion_beq(v___x_364_, v___x_365_);
if (v___x_366_ == 0)
{
uint8_t v___x_367_; 
v___x_367_ = lean_nat_dec_lt(v___y_362_, v___y_363_);
if (v___x_367_ == 0)
{
lean_dec(v___y_363_);
lean_dec_ref(v___y_361_);
return v___x_367_;
}
else
{
if (v___x_367_ == 0)
{
lean_dec(v___y_363_);
lean_dec_ref(v___y_361_);
return v___x_367_;
}
else
{
size_t v___x_368_; uint8_t v___x_369_; 
v___x_368_ = lean_usize_of_nat(v___y_363_);
lean_dec(v___y_363_);
v___x_369_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__2(v___y_361_, v___y_360_, v___x_368_);
lean_dec_ref(v___y_361_);
return v___x_369_;
}
}
}
else
{
lean_dec(v___y_363_);
lean_dec_ref(v___y_361_);
return v___x_366_;
}
}
v___jp_370_:
{
lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_372_ = lean_array_get_size(v___y_371_);
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_nat_dec_eq(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
size_t v_sz_375_; size_t v___x_376_; lean_object* v___x_377_; 
v_sz_375_ = lean_array_size(v___y_371_);
v___x_376_ = ((size_t)0ULL);
v___x_377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__1(v_sz_375_, v___x_376_, v___y_371_);
if (!lean_is_scalar(v___x_377_))
{
lean_object* v_val_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v_val_378_ = lean_ctor_get(v___x_377_, 0);
lean_inc(v_val_378_);
lean_dec_ref_known(v___x_377_, 1);
v___x_379_ = lean_array_get_size(v_val_378_);
v___x_380_ = lean_nat_dec_lt(v___x_373_, v___x_379_);
if (v___x_380_ == 0)
{
v___y_360_ = v___x_376_;
v___y_361_ = v_val_378_;
v___y_362_ = v___x_373_;
v___y_363_ = v___x_379_;
goto v___jp_359_;
}
else
{
if (v___x_380_ == 0)
{
v___y_360_ = v___x_376_;
v___y_361_ = v_val_378_;
v___y_362_ = v___x_373_;
v___y_363_ = v___x_379_;
goto v___jp_359_;
}
else
{
size_t v___x_381_; uint8_t v___x_382_; 
v___x_381_ = lean_usize_of_nat(v___x_379_);
v___x_382_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_shouldKeepAlive_spec__3(v_val_378_, v___x_376_, v___x_381_);
if (v___x_382_ == 0)
{
v___y_360_ = v___x_376_;
v___y_361_ = v_val_378_;
v___y_362_ = v___x_373_;
v___y_363_ = v___x_379_;
goto v___jp_359_;
}
else
{
lean_dec(v_val_378_);
return v___x_374_;
}
}
}
}
else
{
return v___x_374_;
}
}
else
{
uint8_t v___x_383_; uint8_t v___x_384_; uint8_t v___x_385_; 
lean_dec_ref(v___y_371_);
v___x_383_ = l_Std_Http_Protocol_H1_Message_Head_version(v_dir_357_, v_message_358_);
v___x_384_ = 1;
v___x_385_ = l_Std_Http_instBEqVersion_beq(v___x_383_, v___x_384_);
return v___x_385_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_shouldKeepAlive___boxed(lean_object* v_dir_394_, lean_object* v_message_395_){
_start:
{
uint8_t v_dir_boxed_396_; uint8_t v_res_397_; lean_object* v_r_398_; 
v_dir_boxed_396_ = lean_unbox(v_dir_394_);
v_res_397_ = l_Std_Http_Protocol_H1_Message_Head_shouldKeepAlive(v_dir_boxed_396_, v_message_395_);
lean_dec(v_message_395_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1___redArg(lean_object* v_x_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Std_Http_Request_instReprHead_repr___redArg(v_x_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1(lean_object* v_x_401_, lean_object* v_prec_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Std_Http_Request_instReprHead_repr___redArg(v_x_401_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__1___boxed(lean_object* v_x_404_, lean_object* v_prec_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Std_Http_Protocol_H1_instReprHead___aux__1(v_x_404_, v_prec_405_);
lean_dec(v_prec_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3___redArg(lean_object* v_x_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Std_Http_Response_instReprHead_repr___redArg(v_x_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3(lean_object* v_x_409_, lean_object* v_prec_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l_Std_Http_Response_instReprHead_repr___redArg(v_x_409_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___aux__3___boxed(lean_object* v_x_412_, lean_object* v_prec_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Std_Http_Protocol_H1_instReprHead___aux__3(v_x_412_, v_prec_413_);
lean_dec(v_prec_413_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead(uint8_t v_dir_417_){
_start:
{
if (v_dir_417_ == 0)
{
lean_object* v___x_418_; 
v___x_418_ = ((lean_object*)(l_Std_Http_Protocol_H1_instReprHead___closed__0));
return v___x_418_;
}
else
{
lean_object* v___x_419_; 
v___x_419_ = ((lean_object*)(l_Std_Http_Protocol_H1_instReprHead___closed__1));
return v___x_419_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instReprHead___boxed(lean_object* v_dir_420_){
_start:
{
uint8_t v_dir_boxed_421_; lean_object* v_res_422_; 
v_dir_boxed_421_ = lean_unbox(v_dir_420_);
v_res_422_ = l_Std_Http_Protocol_H1_instReprHead(v_dir_boxed_421_);
return v_res_422_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__0));
v___x_425_ = lean_string_to_utf8(v___x_424_);
return v___x_425_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1);
v___x_427_ = lean_byte_array_size(v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__4));
v___x_431_ = lean_string_to_utf8(v___x_430_);
return v___x_431_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6(void){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5);
v___x_433_ = lean_byte_array_size(v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__7));
v___x_436_ = lean_string_to_utf8(v___x_435_);
return v___x_436_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8);
v___x_438_ = lean_byte_array_size(v___x_437_);
return v___x_438_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__10));
v___x_441_ = lean_string_to_utf8(v___x_440_);
return v___x_441_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11);
v___x_443_ = lean_byte_array_size(v___x_442_);
return v___x_443_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__13));
v___x_446_ = lean_string_to_utf8(v___x_445_);
return v___x_446_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15(void){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14);
v___x_448_ = lean_byte_array_size(v___x_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1(lean_object* v_out_496_, lean_object* v_req_497_){
_start:
{
uint8_t v_method_498_; uint8_t v_version_499_; lean_object* v_uri_500_; lean_object* v_headers_501_; lean_object* v___y_503_; lean_object* v___y_515_; uint8_t v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_550_; uint8_t v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_558_; lean_object* v___y_559_; uint8_t v___y_560_; lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; uint8_t v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v_port_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; uint8_t v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_610_; uint8_t v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_624_; 
v_method_498_ = lean_ctor_get_uint8(v_req_497_, sizeof(void*)*2);
v_version_499_ = lean_ctor_get_uint8(v_req_497_, sizeof(void*)*2 + 1);
v_uri_500_ = lean_ctor_get(v_req_497_, 0);
lean_inc(v_uri_500_);
v_headers_501_ = lean_ctor_get(v_req_497_, 1);
lean_inc_ref(v_headers_501_);
lean_dec_ref(v_req_497_);
switch(v_method_498_)
{
case 0:
{
lean_object* v___x_696_; 
v___x_696_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__23));
v___y_624_ = v___x_696_;
goto v___jp_623_;
}
case 1:
{
lean_object* v___x_697_; 
v___x_697_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__24));
v___y_624_ = v___x_697_;
goto v___jp_623_;
}
case 2:
{
lean_object* v___x_698_; 
v___x_698_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__25));
v___y_624_ = v___x_698_;
goto v___jp_623_;
}
case 3:
{
lean_object* v___x_699_; 
v___x_699_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__26));
v___y_624_ = v___x_699_;
goto v___jp_623_;
}
case 4:
{
lean_object* v___x_700_; 
v___x_700_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__27));
v___y_624_ = v___x_700_;
goto v___jp_623_;
}
case 5:
{
lean_object* v___x_701_; 
v___x_701_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__28));
v___y_624_ = v___x_701_;
goto v___jp_623_;
}
case 6:
{
lean_object* v___x_702_; 
v___x_702_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__29));
v___y_624_ = v___x_702_;
goto v___jp_623_;
}
case 7:
{
lean_object* v___x_703_; 
v___x_703_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__30));
v___y_624_ = v___x_703_;
goto v___jp_623_;
}
case 8:
{
lean_object* v___x_704_; 
v___x_704_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__31));
v___y_624_ = v___x_704_;
goto v___jp_623_;
}
case 9:
{
lean_object* v___x_705_; 
v___x_705_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__32));
v___y_624_ = v___x_705_;
goto v___jp_623_;
}
case 10:
{
lean_object* v___x_706_; 
v___x_706_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__33));
v___y_624_ = v___x_706_;
goto v___jp_623_;
}
case 11:
{
lean_object* v___x_707_; 
v___x_707_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__34));
v___y_624_ = v___x_707_;
goto v___jp_623_;
}
case 12:
{
lean_object* v___x_708_; 
v___x_708_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__35));
v___y_624_ = v___x_708_;
goto v___jp_623_;
}
case 13:
{
lean_object* v___x_709_; 
v___x_709_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__36));
v___y_624_ = v___x_709_;
goto v___jp_623_;
}
case 14:
{
lean_object* v___x_710_; 
v___x_710_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__37));
v___y_624_ = v___x_710_;
goto v___jp_623_;
}
case 15:
{
lean_object* v___x_711_; 
v___x_711_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__38));
v___y_624_ = v___x_711_;
goto v___jp_623_;
}
case 16:
{
lean_object* v___x_712_; 
v___x_712_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__39));
v___y_624_ = v___x_712_;
goto v___jp_623_;
}
case 17:
{
lean_object* v___x_713_; 
v___x_713_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__40));
v___y_624_ = v___x_713_;
goto v___jp_623_;
}
case 18:
{
lean_object* v___x_714_; 
v___x_714_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__41));
v___y_624_ = v___x_714_;
goto v___jp_623_;
}
case 19:
{
lean_object* v___x_715_; 
v___x_715_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__42));
v___y_624_ = v___x_715_;
goto v___jp_623_;
}
case 20:
{
lean_object* v___x_716_; 
v___x_716_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__43));
v___y_624_ = v___x_716_;
goto v___jp_623_;
}
case 21:
{
lean_object* v___x_717_; 
v___x_717_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__44));
v___y_624_ = v___x_717_;
goto v___jp_623_;
}
case 22:
{
lean_object* v___x_718_; 
v___x_718_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__45));
v___y_624_ = v___x_718_;
goto v___jp_623_;
}
case 23:
{
lean_object* v___x_719_; 
v___x_719_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__46));
v___y_624_ = v___x_719_;
goto v___jp_623_;
}
case 24:
{
lean_object* v___x_720_; 
v___x_720_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__47));
v___y_624_ = v___x_720_;
goto v___jp_623_;
}
case 25:
{
lean_object* v___x_721_; 
v___x_721_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__48));
v___y_624_ = v___x_721_;
goto v___jp_623_;
}
case 26:
{
lean_object* v___x_722_; 
v___x_722_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__49));
v___y_624_ = v___x_722_;
goto v___jp_623_;
}
case 27:
{
lean_object* v___x_723_; 
v___x_723_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__50));
v___y_624_ = v___x_723_;
goto v___jp_623_;
}
case 28:
{
lean_object* v___x_724_; 
v___x_724_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__51));
v___y_624_ = v___x_724_;
goto v___jp_623_;
}
case 29:
{
lean_object* v___x_725_; 
v___x_725_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__52));
v___y_624_ = v___x_725_;
goto v___jp_623_;
}
case 30:
{
lean_object* v___x_726_; 
v___x_726_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__53));
v___y_624_ = v___x_726_;
goto v___jp_623_;
}
case 31:
{
lean_object* v___x_727_; 
v___x_727_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__54));
v___y_624_ = v___x_727_;
goto v___jp_623_;
}
case 32:
{
lean_object* v___x_728_; 
v___x_728_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__55));
v___y_624_ = v___x_728_;
goto v___jp_623_;
}
case 33:
{
lean_object* v___x_729_; 
v___x_729_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__56));
v___y_624_ = v___x_729_;
goto v___jp_623_;
}
case 34:
{
lean_object* v___x_730_; 
v___x_730_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__57));
v___y_624_ = v___x_730_;
goto v___jp_623_;
}
case 35:
{
lean_object* v___x_731_; 
v___x_731_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__58));
v___y_624_ = v___x_731_;
goto v___jp_623_;
}
case 36:
{
lean_object* v___x_732_; 
v___x_732_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__59));
v___y_624_ = v___x_732_;
goto v___jp_623_;
}
case 37:
{
lean_object* v___x_733_; 
v___x_733_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__60));
v___y_624_ = v___x_733_;
goto v___jp_623_;
}
case 38:
{
lean_object* v___x_734_; 
v___x_734_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__61));
v___y_624_ = v___x_734_;
goto v___jp_623_;
}
case 39:
{
lean_object* v___x_735_; 
v___x_735_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__62));
v___y_624_ = v___x_735_;
goto v___jp_623_;
}
default: LEAN_UNREACHABLE();
}
v___jp_502_:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_504_ = lean_byte_array_size(v___y_503_);
v___x_505_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1);
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2);
v___x_508_ = 0;
v___x_509_ = lean_byte_array_copy_slice(v___x_505_, v___x_506_, v___y_503_, v___x_504_, v___x_507_, v___x_508_);
v___x_510_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__3));
v___x_511_ = l_Std_Http_Headers_fold___redArg(v_headers_501_, v___x_509_, v___x_510_);
lean_dec_ref(v_headers_501_);
v___x_512_ = lean_byte_array_size(v___x_511_);
v___x_513_ = lean_byte_array_copy_slice(v___x_505_, v___x_506_, v___x_511_, v___x_512_, v___x_507_, v___x_508_);
return v___x_513_;
}
v___jp_514_:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v___x_523_; lean_object* v___x_524_; 
v___x_519_ = lean_byte_array_size(v___y_515_);
v___x_520_ = lean_string_to_utf8(v___y_518_);
v___x_521_ = lean_byte_array_size(v___x_520_);
v___x_522_ = lean_byte_array_copy_slice(v___x_520_, v___y_517_, v___y_515_, v___x_519_, v___x_521_, v___y_516_);
lean_dec_ref(v___x_520_);
v___x_523_ = 32;
v___x_524_ = lean_byte_array_push(v___x_522_, v___x_523_);
switch(v_version_499_)
{
case 0:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; lean_object* v___x_530_; 
v___x_525_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5);
v___x_526_ = lean_unsigned_to_nat(0u);
v___x_527_ = lean_byte_array_size(v___x_524_);
v___x_528_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6);
v___x_529_ = 0;
v___x_530_ = lean_byte_array_copy_slice(v___x_525_, v___x_526_, v___x_524_, v___x_527_, v___x_528_, v___x_529_);
v___y_503_ = v___x_530_;
goto v___jp_502_;
}
case 1:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v___x_535_; lean_object* v___x_536_; 
v___x_531_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8);
v___x_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = lean_byte_array_size(v___x_524_);
v___x_534_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9);
v___x_535_ = 0;
v___x_536_ = lean_byte_array_copy_slice(v___x_531_, v___x_532_, v___x_524_, v___x_533_, v___x_534_, v___x_535_);
v___y_503_ = v___x_536_;
goto v___jp_502_;
}
case 2:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v___x_541_; lean_object* v___x_542_; 
v___x_537_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11);
v___x_538_ = lean_unsigned_to_nat(0u);
v___x_539_ = lean_byte_array_size(v___x_524_);
v___x_540_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12);
v___x_541_ = 0;
v___x_542_ = lean_byte_array_copy_slice(v___x_537_, v___x_538_, v___x_524_, v___x_539_, v___x_540_, v___x_541_);
v___y_503_ = v___x_542_;
goto v___jp_502_;
}
case 3:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; lean_object* v___x_548_; 
v___x_543_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14);
v___x_544_ = lean_unsigned_to_nat(0u);
v___x_545_ = lean_byte_array_size(v___x_524_);
v___x_546_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15);
v___x_547_ = 0;
v___x_548_ = lean_byte_array_copy_slice(v___x_543_, v___x_544_, v___x_524_, v___x_545_, v___x_546_, v___x_547_);
v___y_503_ = v___x_548_;
goto v___jp_502_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_549_:
{
lean_object* v_queryStr_555_; lean_object* v___x_556_; 
v_queryStr_555_ = l_Std_Http_URI_Query_formatOption(v___y_552_);
v___x_556_ = lean_string_append(v___y_554_, v_queryStr_555_);
lean_dec_ref(v_queryStr_555_);
v___y_515_ = v___y_550_;
v___y_516_ = v___y_551_;
v___y_517_ = v___y_553_;
v___y_518_ = v___x_556_;
goto v___jp_514_;
}
v___jp_557_:
{
uint8_t v___x_566_; lean_object* v_pathPart_567_; lean_object* v_queryPart_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_566_ = 1;
v_pathPart_567_ = l_Std_Http_URI_Path_render(v___y_561_, v___y_565_, v___x_566_);
v_queryPart_568_ = l_Std_Http_URI_Query_formatOption(v___y_564_);
v___x_569_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16));
v___x_570_ = lean_string_append(v___y_563_, v___x_569_);
v___x_571_ = lean_string_append(v___x_570_, v___y_559_);
lean_dec_ref(v___y_559_);
v___x_572_ = lean_string_append(v___x_571_, v_pathPart_567_);
lean_dec_ref(v_pathPart_567_);
v___x_573_ = lean_string_append(v___x_572_, v_queryPart_568_);
lean_dec_ref(v_queryPart_568_);
v___y_515_ = v___y_558_;
v___y_516_ = v___y_560_;
v___y_517_ = v___y_562_;
v___y_518_ = v___x_573_;
goto v___jp_514_;
}
v___jp_574_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
lean_dec(v___y_580_);
v___x_586_ = lean_string_append(v___y_576_, v___y_581_);
lean_dec_ref(v___y_581_);
v___x_587_ = lean_string_append(v___x_586_, v___y_585_);
lean_dec_ref(v___y_585_);
lean_inc_ref(v___y_577_);
v___x_588_ = lean_string_append(v___y_577_, v___x_587_);
lean_dec_ref(v___x_587_);
v___x_589_ = 1;
v___y_558_ = v___y_575_;
v___y_559_ = v___x_588_;
v___y_560_ = v___y_578_;
v___y_561_ = v___y_579_;
v___y_562_ = v___y_582_;
v___y_563_ = v___y_583_;
v___y_564_ = v___y_584_;
v___y_565_ = v___x_589_;
goto v___jp_557_;
}
v___jp_590_:
{
if (!lean_is_scalar(v_port_591_))
{
uint16_t v_port_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v_port_604_ = lean_ctor_get_uint16(v_port_591_, 0);
lean_dec_ref_known(v_port_591_, 0);
v___x_605_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16));
v___x_606_ = lean_uint16_to_nat(v_port_604_);
v___x_607_ = l_Nat_reprFast(v___x_606_);
v___x_608_ = lean_string_append(v___x_605_, v___x_607_);
lean_dec_ref(v___x_607_);
v___y_575_ = v___y_592_;
v___y_576_ = v___y_593_;
v___y_577_ = v___y_594_;
v___y_578_ = v___y_595_;
v___y_579_ = v___y_596_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_601_;
v___y_582_ = v___y_598_;
v___y_583_ = v___y_600_;
v___y_584_ = v___y_599_;
v___y_585_ = v___x_608_;
goto v___jp_574_;
}
else
switch(lean_unbox(v_port_591_))
{
case 0:
{
lean_object* v___x_602_; 
v___x_602_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
v___y_575_ = v___y_592_;
v___y_576_ = v___y_593_;
v___y_577_ = v___y_594_;
v___y_578_ = v___y_595_;
v___y_579_ = v___y_596_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_601_;
v___y_582_ = v___y_598_;
v___y_583_ = v___y_600_;
v___y_584_ = v___y_599_;
v___y_585_ = v___x_602_;
goto v___jp_574_;
}
case 1:
{
lean_object* v___x_603_; 
v___x_603_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16));
v___y_575_ = v___y_592_;
v___y_576_ = v___y_593_;
v___y_577_ = v___y_594_;
v___y_578_ = v___y_595_;
v___y_579_ = v___y_596_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_601_;
v___y_582_ = v___y_598_;
v___y_583_ = v___y_600_;
v___y_584_ = v___y_599_;
v___y_585_ = v___x_603_;
goto v___jp_574_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_609_:
{
if (!lean_is_scalar(v___y_612_))
{
uint16_t v_port_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v_port_617_ = lean_ctor_get_uint16(v___y_612_, 0);
lean_dec_ref_known(v___y_612_, 0);
v___x_618_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16));
v___x_619_ = lean_uint16_to_nat(v_port_617_);
v___x_620_ = l_Nat_reprFast(v___x_619_);
v___x_621_ = lean_string_append(v___x_618_, v___x_620_);
lean_dec_ref(v___x_620_);
v___x_622_ = lean_string_append(v___y_614_, v___x_621_);
lean_dec_ref(v___x_621_);
v___y_515_ = v___y_610_;
v___y_516_ = v___y_611_;
v___y_517_ = v___y_613_;
v___y_518_ = v___x_622_;
goto v___jp_514_;
}
else
switch(lean_unbox(v___y_612_))
{
case 0:
{
v___y_515_ = v___y_610_;
v___y_516_ = v___y_611_;
v___y_517_ = v___y_613_;
v___y_518_ = v___y_614_;
goto v___jp_514_;
}
case 1:
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__16));
v___x_616_ = lean_string_append(v___y_614_, v___x_615_);
v___y_515_ = v___y_610_;
v___y_516_ = v___y_611_;
v___y_517_ = v___y_613_;
v___y_518_ = v___x_616_;
goto v___jp_514_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_623_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; uint8_t v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; lean_object* v___x_632_; 
v___x_625_ = lean_byte_array_size(v_out_496_);
lean_inc_ref(v___y_624_);
v___x_626_ = lean_string_to_utf8(v___y_624_);
v___x_627_ = lean_unsigned_to_nat(0u);
v___x_628_ = lean_byte_array_size(v___x_626_);
v___x_629_ = 0;
v___x_630_ = lean_byte_array_copy_slice(v___x_626_, v___x_627_, v_out_496_, v___x_625_, v___x_628_, v___x_629_);
lean_dec_ref(v___x_626_);
v___x_631_ = 32;
v___x_632_ = lean_byte_array_push(v___x_630_, v___x_631_);
switch(lean_obj_tag(v_uri_500_))
{
case 0:
{
lean_object* v_path_633_; lean_object* v_query_634_; uint8_t v___x_635_; lean_object* v_pathStr_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v_path_633_ = lean_ctor_get(v_uri_500_, 0);
lean_inc_ref(v_path_633_);
v_query_634_ = lean_ctor_get(v_uri_500_, 1);
lean_inc(v_query_634_);
lean_dec_ref_known(v_uri_500_, 2);
v___x_635_ = 1;
v_pathStr_636_ = l_Std_Http_URI_Path_render(v_path_633_, v___x_635_, v___x_635_);
v___x_637_ = lean_string_utf8_byte_size(v_pathStr_636_);
v___x_638_ = lean_nat_dec_eq(v___x_637_, v___x_627_);
if (v___x_638_ == 0)
{
v___y_550_ = v___x_632_;
v___y_551_ = v___x_629_;
v___y_552_ = v_query_634_;
v___y_553_ = v___x_627_;
v___y_554_ = v_pathStr_636_;
goto v___jp_549_;
}
else
{
lean_object* v___x_639_; 
lean_dec_ref(v_pathStr_636_);
v___x_639_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__18));
v___y_550_ = v___x_632_;
v___y_551_ = v___x_629_;
v___y_552_ = v_query_634_;
v___y_553_ = v___x_627_;
v___y_554_ = v___x_639_;
goto v___jp_549_;
}
}
case 1:
{
lean_object* v_uri_640_; lean_object* v_authority_641_; 
v_uri_640_ = lean_ctor_get(v_uri_500_, 0);
lean_inc_ref(v_uri_640_);
lean_dec_ref_known(v_uri_500_, 1);
v_authority_641_ = lean_ctor_get(v_uri_640_, 1);
lean_inc(v_authority_641_);
if (!lean_is_scalar(v_authority_641_))
{
lean_object* v_val_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_678_; 
v_val_646_ = lean_ctor_get(v_authority_641_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v_authority_641_);
if (v_isSharedCheck_678_ == 0)
{
v___x_648_ = v_authority_641_;
v_isShared_649_ = v_isSharedCheck_678_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_val_646_);
lean_dec(v_authority_641_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_678_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v_scheme_650_; lean_object* v_path_651_; lean_object* v_query_652_; lean_object* v_host_653_; lean_object* v_port_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_676_; 
v_scheme_650_ = lean_ctor_get(v_uri_640_, 0);
lean_inc_ref(v_scheme_650_);
v_path_651_ = lean_ctor_get(v_uri_640_, 2);
lean_inc_ref(v_path_651_);
v_query_652_ = lean_ctor_get(v_uri_640_, 3);
lean_inc(v_query_652_);
lean_dec_ref(v_uri_640_);
v_host_653_ = lean_ctor_get(v_val_646_, 1);
v_port_654_ = lean_ctor_get(v_val_646_, 2);
v_isSharedCheck_676_ = !lean_is_exclusive(v_val_646_);
if (v_isSharedCheck_676_ == 0)
{
lean_object* v_unused_677_; 
v_unused_677_ = lean_ctor_get(v_val_646_, 0);
lean_dec(v_unused_677_);
v___x_656_ = v_val_646_;
v_isShared_657_ = v_isSharedCheck_676_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_port_654_);
lean_inc(v_host_653_);
lean_dec(v_val_646_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_676_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_658_ = lean_box(0);
lean_inc(v_port_654_);
lean_inc(v_host_653_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 0, v___x_658_);
v___x_660_ = v___x_656_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_host_653_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_port_654_);
v___x_660_ = v_reuseFailAlloc_675_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_662_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v___x_660_);
v___x_662_ = v___x_648_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_660_);
v___x_662_ = v_reuseFailAlloc_674_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__19));
v___x_664_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
switch(lean_obj_tag(v_host_653_))
{
case 0:
{
lean_object* v_name_665_; 
v_name_665_ = lean_ctor_get(v_host_653_, 0);
lean_inc_ref(v_name_665_);
lean_dec_ref_known(v_host_653_, 1);
v_port_591_ = v_port_654_;
v___y_592_ = v___x_632_;
v___y_593_ = v___x_664_;
v___y_594_ = v___x_663_;
v___y_595_ = v___x_629_;
v___y_596_ = v_path_651_;
v___y_597_ = v___x_662_;
v___y_598_ = v___x_627_;
v___y_599_ = v_query_652_;
v___y_600_ = v_scheme_650_;
v___y_601_ = v_name_665_;
goto v___jp_590_;
}
case 1:
{
lean_object* v_ipv4_666_; lean_object* v___x_667_; 
v_ipv4_666_ = lean_ctor_get(v_host_653_, 0);
lean_inc_ref(v_ipv4_666_);
lean_dec_ref_known(v_host_653_, 1);
v___x_667_ = lean_uv_ntop_v4(v_ipv4_666_);
lean_dec_ref(v_ipv4_666_);
v_port_591_ = v_port_654_;
v___y_592_ = v___x_632_;
v___y_593_ = v___x_664_;
v___y_594_ = v___x_663_;
v___y_595_ = v___x_629_;
v___y_596_ = v_path_651_;
v___y_597_ = v___x_662_;
v___y_598_ = v___x_627_;
v___y_599_ = v_query_652_;
v___y_600_ = v_scheme_650_;
v___y_601_ = v___x_667_;
goto v___jp_590_;
}
case 2:
{
lean_object* v_ipv6_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v_ipv6_668_ = lean_ctor_get(v_host_653_, 0);
lean_inc_ref(v_ipv6_668_);
lean_dec_ref_known(v_host_653_, 1);
v___x_669_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__20));
v___x_670_ = lean_uv_ntop_v6(v_ipv6_668_);
lean_dec_ref(v_ipv6_668_);
v___x_671_ = lean_string_append(v___x_669_, v___x_670_);
lean_dec_ref(v___x_670_);
v___x_672_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__21));
v___x_673_ = lean_string_append(v___x_671_, v___x_672_);
v_port_591_ = v_port_654_;
v___y_592_ = v___x_632_;
v___y_593_ = v___x_664_;
v___y_594_ = v___x_663_;
v___y_595_ = v___x_629_;
v___y_596_ = v_path_651_;
v___y_597_ = v___x_662_;
v___y_598_ = v___x_627_;
v___y_599_ = v_query_652_;
v___y_600_ = v_scheme_650_;
v___y_601_ = v___x_673_;
goto v___jp_590_;
}
case 3:
{
v_port_591_ = v_port_654_;
v___y_592_ = v___x_632_;
v___y_593_ = v___x_664_;
v___y_594_ = v___x_663_;
v___y_595_ = v___x_629_;
v___y_596_ = v_path_651_;
v___y_597_ = v___x_662_;
v___y_598_ = v___x_627_;
v___y_599_ = v_query_652_;
v___y_600_ = v_scheme_650_;
v___y_601_ = v___x_664_;
goto v___jp_590_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
else
{
lean_object* v_scheme_642_; lean_object* v_path_643_; lean_object* v_query_644_; lean_object* v___x_645_; 
v_scheme_642_ = lean_ctor_get(v_uri_640_, 0);
lean_inc_ref(v_scheme_642_);
v_path_643_ = lean_ctor_get(v_uri_640_, 2);
lean_inc_ref(v_path_643_);
v_query_644_ = lean_ctor_get(v_uri_640_, 3);
lean_inc(v_query_644_);
lean_dec_ref(v_uri_640_);
v___x_645_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
v___y_558_ = v___x_632_;
v___y_559_ = v___x_645_;
v___y_560_ = v___x_629_;
v___y_561_ = v_path_643_;
v___y_562_ = v___x_627_;
v___y_563_ = v_scheme_642_;
v___y_564_ = v_query_644_;
v___y_565_ = v___x_629_;
goto v___jp_557_;
}
}
case 2:
{
lean_object* v_authority_679_; lean_object* v_host_680_; 
v_authority_679_ = lean_ctor_get(v_uri_500_, 0);
lean_inc_ref(v_authority_679_);
lean_dec_ref_known(v_uri_500_, 1);
v_host_680_ = lean_ctor_get(v_authority_679_, 1);
switch(lean_obj_tag(v_host_680_))
{
case 0:
{
lean_object* v_port_681_; lean_object* v_name_682_; 
lean_inc_ref(v_host_680_);
v_port_681_ = lean_ctor_get(v_authority_679_, 2);
lean_inc(v_port_681_);
lean_dec_ref(v_authority_679_);
v_name_682_ = lean_ctor_get(v_host_680_, 0);
lean_inc_ref(v_name_682_);
lean_dec_ref_known(v_host_680_, 1);
v___y_610_ = v___x_632_;
v___y_611_ = v___x_629_;
v___y_612_ = v_port_681_;
v___y_613_ = v___x_627_;
v___y_614_ = v_name_682_;
goto v___jp_609_;
}
case 1:
{
lean_object* v_port_683_; lean_object* v_ipv4_684_; lean_object* v___x_685_; 
lean_inc_ref(v_host_680_);
v_port_683_ = lean_ctor_get(v_authority_679_, 2);
lean_inc(v_port_683_);
lean_dec_ref(v_authority_679_);
v_ipv4_684_ = lean_ctor_get(v_host_680_, 0);
lean_inc_ref(v_ipv4_684_);
lean_dec_ref_known(v_host_680_, 1);
v___x_685_ = lean_uv_ntop_v4(v_ipv4_684_);
lean_dec_ref(v_ipv4_684_);
v___y_610_ = v___x_632_;
v___y_611_ = v___x_629_;
v___y_612_ = v_port_683_;
v___y_613_ = v___x_627_;
v___y_614_ = v___x_685_;
goto v___jp_609_;
}
case 2:
{
lean_object* v_port_686_; lean_object* v_ipv6_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
lean_inc_ref(v_host_680_);
v_port_686_ = lean_ctor_get(v_authority_679_, 2);
lean_inc(v_port_686_);
lean_dec_ref(v_authority_679_);
v_ipv6_687_ = lean_ctor_get(v_host_680_, 0);
lean_inc_ref(v_ipv6_687_);
lean_dec_ref_known(v_host_680_, 1);
v___x_688_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__20));
v___x_689_ = lean_uv_ntop_v6(v_ipv6_687_);
lean_dec_ref(v_ipv6_687_);
v___x_690_ = lean_string_append(v___x_688_, v___x_689_);
lean_dec_ref(v___x_689_);
v___x_691_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__21));
v___x_692_ = lean_string_append(v___x_690_, v___x_691_);
v___y_610_ = v___x_632_;
v___y_611_ = v___x_629_;
v___y_612_ = v_port_686_;
v___y_613_ = v___x_627_;
v___y_614_ = v___x_692_;
goto v___jp_609_;
}
case 3:
{
lean_object* v_port_693_; lean_object* v___x_694_; 
v_port_693_ = lean_ctor_get(v_authority_679_, 2);
lean_inc(v_port_693_);
lean_dec_ref(v_authority_679_);
v___x_694_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
v___y_610_ = v___x_632_;
v___y_611_ = v___x_629_;
v___y_612_ = v_port_693_;
v___y_613_ = v___x_627_;
v___y_614_ = v___x_694_;
goto v___jp_609_;
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
lean_object* v___x_695_; 
v___x_695_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__22));
v___y_515_ = v___x_632_;
v___y_516_ = v___x_629_;
v___y_517_ = v___x_627_;
v___y_518_ = v___x_695_;
goto v___jp_514_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1(void){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; 
v___x_737_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__0));
v___x_738_ = lean_string_to_utf8(v___x_737_);
return v___x_738_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2(void){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1);
v___x_740_ = lean_byte_array_size(v___x_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3(lean_object* v_out_741_, lean_object* v_r_742_){
_start:
{
lean_object* v_status_743_; uint8_t v_version_744_; lean_object* v_headers_745_; lean_object* v___y_747_; lean_object* v___y_759_; 
v_status_743_ = lean_ctor_get(v_r_742_, 0);
v_version_744_ = lean_ctor_get_uint8(v_r_742_, sizeof(void*)*2);
v_headers_745_ = lean_ctor_get(v_r_742_, 1);
switch(v_version_744_)
{
case 0:
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; lean_object* v___x_784_; 
v___x_779_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__5);
v___x_780_ = lean_unsigned_to_nat(0u);
v___x_781_ = lean_byte_array_size(v_out_741_);
v___x_782_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__6);
v___x_783_ = 0;
v___x_784_ = lean_byte_array_copy_slice(v___x_779_, v___x_780_, v_out_741_, v___x_781_, v___x_782_, v___x_783_);
v___y_759_ = v___x_784_;
goto v___jp_758_;
}
case 1:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; lean_object* v___x_790_; 
v___x_785_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__8);
v___x_786_ = lean_unsigned_to_nat(0u);
v___x_787_ = lean_byte_array_size(v_out_741_);
v___x_788_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__9);
v___x_789_ = 0;
v___x_790_ = lean_byte_array_copy_slice(v___x_785_, v___x_786_, v_out_741_, v___x_787_, v___x_788_, v___x_789_);
v___y_759_ = v___x_790_;
goto v___jp_758_;
}
case 2:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v___x_795_; lean_object* v___x_796_; 
v___x_791_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__11);
v___x_792_ = lean_unsigned_to_nat(0u);
v___x_793_ = lean_byte_array_size(v_out_741_);
v___x_794_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__12);
v___x_795_ = 0;
v___x_796_ = lean_byte_array_copy_slice(v___x_791_, v___x_792_, v_out_741_, v___x_793_, v___x_794_, v___x_795_);
v___y_759_ = v___x_796_;
goto v___jp_758_;
}
case 3:
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; lean_object* v___x_802_; 
v___x_797_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__14);
v___x_798_ = lean_unsigned_to_nat(0u);
v___x_799_ = lean_byte_array_size(v_out_741_);
v___x_800_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__15);
v___x_801_ = 0;
v___x_802_ = lean_byte_array_copy_slice(v___x_797_, v___x_798_, v_out_741_, v___x_799_, v___x_800_, v___x_801_);
v___y_759_ = v___x_802_;
goto v___jp_758_;
}
default: LEAN_UNREACHABLE();
}
v___jp_746_:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; uint8_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_748_ = lean_byte_array_size(v___y_747_);
v___x_749_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__1);
v___x_750_ = lean_unsigned_to_nat(0u);
v___x_751_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__2);
v___x_752_ = 0;
v___x_753_ = lean_byte_array_copy_slice(v___x_749_, v___x_750_, v___y_747_, v___x_748_, v___x_751_, v___x_752_);
v___x_754_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__3));
v___x_755_ = l_Std_Http_Headers_fold___redArg(v_headers_745_, v___x_753_, v___x_754_);
v___x_756_ = lean_byte_array_size(v___x_755_);
v___x_757_ = lean_byte_array_copy_slice(v___x_749_, v___x_750_, v___x_755_, v___x_756_, v___x_751_, v___x_752_);
return v___x_757_;
}
v___jp_758_:
{
uint8_t v___x_760_; lean_object* v___x_761_; 
v___x_760_ = 32;
v___x_761_ = lean_byte_array_push(v___y_759_, v___x_760_);
if (lean_obj_tag(v_status_743_) == 4)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; uint8_t v___x_766_; lean_object* v___x_767_; 
v___x_762_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__1);
v___x_763_ = lean_unsigned_to_nat(0u);
v___x_764_ = lean_byte_array_size(v___x_761_);
v___x_765_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2, &l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2_once, _init_l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___closed__2);
v___x_766_ = 0;
v___x_767_ = lean_byte_array_copy_slice(v___x_762_, v___x_763_, v___x_761_, v___x_764_, v___x_765_, v___x_766_);
v___y_747_ = v___x_767_;
goto v___jp_746_;
}
else
{
uint16_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; lean_object* v___x_778_; 
v___x_768_ = l_Std_Http_Status_toCode(v_status_743_);
v___x_769_ = lean_uint16_to_nat(v___x_768_);
v___x_770_ = l_Std_Http_Internal_appendNat(v___x_761_, v___x_769_);
v___x_771_ = lean_byte_array_push(v___x_770_, v___x_760_);
v___x_772_ = l_Std_Http_Status_reasonPhrase(v_status_743_);
v___x_773_ = lean_string_to_utf8(v___x_772_);
v___x_774_ = lean_unsigned_to_nat(0u);
v___x_775_ = lean_byte_array_size(v___x_771_);
v___x_776_ = lean_byte_array_size(v___x_773_);
v___x_777_ = 0;
v___x_778_ = lean_byte_array_copy_slice(v___x_773_, v___x_774_, v___x_771_, v___x_775_, v___x_776_, v___x_777_);
lean_dec_ref(v___x_773_);
v___y_747_ = v___x_778_;
goto v___jp_746_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3___boxed(lean_object* v_out_803_, lean_object* v_r_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_Std_Http_Protocol_H1_instEncodeV11Head___aux__3(v_out_803_, v_r_804_);
lean_dec_ref(v_r_804_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head(uint8_t v_dir_808_){
_start:
{
if (v_dir_808_ == 0)
{
lean_object* v___x_809_; 
v___x_809_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___closed__0));
return v___x_809_;
}
else
{
lean_object* v___x_810_; 
v___x_810_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___closed__1));
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEncodeV11Head___boxed(lean_object* v_dir_811_){
_start:
{
uint8_t v_dir_boxed_812_; lean_object* v_res_813_; 
v_dir_boxed_812_ = lean_unbox(v_dir_811_);
v_res_813_ = l_Std_Http_Protocol_H1_instEncodeV11Head(v_dir_boxed_812_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__0(lean_object* v_s_814_, lean_object* v_p_815_){
_start:
{
lean_object* v___y_817_; lean_object* v___y_818_; uint32_t v___y_822_; lean_object* v___x_834_; uint8_t v_decide_835_; 
v___x_834_ = lean_string_utf8_byte_size(v_s_814_);
v_decide_835_ = lean_nat_dec_eq(v_p_815_, v___x_834_);
if (v_decide_835_ == 0)
{
uint32_t v___x_836_; uint32_t v___x_837_; uint8_t v___x_838_; 
v___x_836_ = lean_string_utf8_get_fast(v_s_814_, v_p_815_);
v___x_837_ = 65;
v___x_838_ = lean_uint32_dec_le(v___x_837_, v___x_836_);
if (v___x_838_ == 0)
{
v___y_822_ = v___x_836_;
goto v___jp_821_;
}
else
{
uint32_t v___x_839_; uint8_t v___x_840_; 
v___x_839_ = 90;
v___x_840_ = lean_uint32_dec_le(v___x_836_, v___x_839_);
if (v___x_840_ == 0)
{
v___y_822_ = v___x_836_;
goto v___jp_821_;
}
else
{
uint32_t v___x_841_; uint32_t v___x_842_; 
v___x_841_ = 32;
v___x_842_ = lean_uint32_add(v___x_836_, v___x_841_);
v___y_822_ = v___x_842_;
goto v___jp_821_;
}
}
}
else
{
lean_dec(v_p_815_);
return v_s_814_;
}
v___jp_816_:
{
lean_object* v___x_819_; 
v___x_819_ = lean_nat_add(v_p_815_, v___y_818_);
lean_dec(v_p_815_);
v_s_814_ = v___y_817_;
v_p_815_ = v___x_819_;
goto _start;
}
v___jp_821_:
{
lean_object* v___x_823_; uint32_t v___x_824_; uint8_t v___x_825_; 
lean_inc(v_p_815_);
v___x_823_ = lean_string_utf8_set(v_s_814_, v_p_815_, v___y_822_);
v___x_824_ = 127;
v___x_825_ = lean_uint32_dec_le(v___y_822_, v___x_824_);
if (v___x_825_ == 0)
{
uint32_t v___x_826_; uint8_t v___x_827_; 
v___x_826_ = 2047;
v___x_827_ = lean_uint32_dec_le(v___y_822_, v___x_826_);
if (v___x_827_ == 0)
{
uint32_t v___x_828_; uint8_t v___x_829_; 
v___x_828_ = 65535;
v___x_829_ = lean_uint32_dec_le(v___y_822_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
v___x_830_ = lean_unsigned_to_nat(4u);
v___y_817_ = v___x_823_;
v___y_818_ = v___x_830_;
goto v___jp_816_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_unsigned_to_nat(3u);
v___y_817_ = v___x_823_;
v___y_818_ = v___x_831_;
goto v___jp_816_;
}
}
else
{
lean_object* v___x_832_; 
v___x_832_ = lean_unsigned_to_nat(2u);
v___y_817_ = v___x_823_;
v___y_818_ = v___x_832_;
goto v___jp_816_;
}
}
else
{
lean_object* v___x_833_; 
v___x_833_ = lean_unsigned_to_nat(1u);
v___y_817_ = v___x_823_;
v___y_818_ = v___x_833_;
goto v___jp_816_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(lean_object* v___x_844_, lean_object* v_value_845_, lean_object* v_a_846_, lean_object* v_b_847_){
_start:
{
uint8_t v_decide_848_; 
v_decide_848_ = lean_nat_dec_eq(v_a_846_, v___x_844_);
if (v_decide_848_ == 0)
{
lean_object* v_snd_849_; lean_object* v_snd_850_; lean_object* v_fst_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_941_; 
v_snd_849_ = lean_ctor_get(v_b_847_, 1);
lean_inc(v_snd_849_);
v_snd_850_ = lean_ctor_get(v_snd_849_, 1);
lean_inc(v_snd_850_);
v_fst_851_ = lean_ctor_get(v_b_847_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v_b_847_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; 
v_unused_942_ = lean_ctor_get(v_b_847_, 1);
lean_dec(v_unused_942_);
v___x_853_ = v_b_847_;
v_isShared_854_ = v_isSharedCheck_941_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_fst_851_);
lean_dec(v_b_847_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_941_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v_fst_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_939_; 
v_fst_855_ = lean_ctor_get(v_snd_849_, 0);
v_isSharedCheck_939_ = !lean_is_exclusive(v_snd_849_);
if (v_isSharedCheck_939_ == 0)
{
lean_object* v_unused_940_; 
v_unused_940_ = lean_ctor_get(v_snd_849_, 1);
lean_dec(v_unused_940_);
v___x_857_ = v_snd_849_;
v_isShared_858_ = v_isSharedCheck_939_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_fst_855_);
lean_dec(v_snd_849_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_939_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v_fst_859_; lean_object* v_snd_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_938_; 
v_fst_859_ = lean_ctor_get(v_snd_850_, 0);
v_snd_860_ = lean_ctor_get(v_snd_850_, 1);
v_isSharedCheck_938_ = !lean_is_exclusive(v_snd_850_);
if (v_isSharedCheck_938_ == 0)
{
v___x_862_ = v_snd_850_;
v_isShared_863_ = v_isSharedCheck_938_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_snd_860_);
lean_inc(v_fst_859_);
lean_dec(v_snd_850_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_938_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
uint32_t v___x_864_; lean_object* v___x_865_; uint8_t v___y_867_; uint8_t v___y_868_; lean_object* v___y_884_; uint8_t v___y_885_; uint8_t v___y_886_; uint8_t v___y_894_; uint8_t v___x_901_; 
v___x_864_ = lean_string_utf8_get_fast(v_value_845_, v_a_846_);
v___x_865_ = lean_string_utf8_next_fast(v_value_845_, v_a_846_);
lean_dec(v_a_846_);
v___x_901_ = lean_unbox(v_snd_860_);
if (v___x_901_ == 0)
{
uint8_t v___x_902_; uint8_t v___y_904_; uint8_t v___x_922_; 
v___x_902_ = 1;
v___x_922_ = lean_unbox(v_fst_859_);
if (v___x_922_ == 0)
{
uint8_t v___x_923_; 
v___x_923_ = lean_unbox(v_snd_860_);
v___y_904_ = v___x_923_;
goto v___jp_903_;
}
else
{
uint32_t v___x_924_; uint8_t v___x_925_; 
v___x_924_ = 92;
v___x_925_ = lean_uint32_dec_eq(v___x_864_, v___x_924_);
if (v___x_925_ == 0)
{
v___y_904_ = v___x_925_;
goto v___jp_903_;
}
else
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
lean_del_object(v___x_862_);
lean_dec(v_snd_860_);
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
v___x_926_ = lean_string_push(v_fst_855_, v___x_864_);
v___x_927_ = lean_box(v___x_902_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v_fst_859_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v___x_929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_926_);
lean_ctor_set(v___x_929_, 1, v___x_928_);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v_fst_851_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v_a_846_ = v___x_865_;
v_b_847_ = v___x_930_;
goto _start;
}
}
v___jp_903_:
{
uint32_t v___x_905_; uint8_t v___x_906_; 
v___x_905_ = 34;
v___x_906_ = lean_uint32_dec_eq(v___x_864_, v___x_905_);
if (v___x_906_ == 0)
{
uint32_t v___x_907_; uint8_t v___x_908_; 
v___x_907_ = 44;
v___x_908_ = lean_uint32_dec_eq(v___x_864_, v___x_907_);
if (v___x_908_ == 0)
{
uint8_t v___x_909_; 
lean_del_object(v___x_862_);
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
v___x_909_ = lean_unbox(v_snd_860_);
lean_dec(v_snd_860_);
v___y_894_ = v___x_909_;
goto v___jp_893_;
}
else
{
uint8_t v___x_910_; 
lean_dec(v_snd_860_);
v___x_910_ = lean_unbox(v_fst_859_);
if (v___x_910_ == 0)
{
uint8_t v___x_911_; 
lean_dec(v_fst_859_);
v___x_911_ = lean_unbox(v_fst_851_);
lean_dec(v_fst_851_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_912_ = lean_unsigned_to_nat(0u);
v___x_913_ = lean_string_utf8_byte_size(v_fst_855_);
v___x_914_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_914_, 0, v_fst_855_);
lean_ctor_set(v___x_914_, 1, v___x_912_);
lean_ctor_set(v___x_914_, 2, v___x_913_);
v___x_915_ = l_String_Slice_trimAscii(v___x_914_);
v___x_916_ = l_String_Slice_toString(v___x_915_);
lean_dec_ref(v___x_915_);
v___x_917_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__0(v___x_916_, v___x_912_);
v___x_918_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0));
v___x_919_ = lean_string_dec_eq(v___x_917_, v___x_918_);
lean_dec_ref(v___x_917_);
v___y_867_ = v___x_906_;
v___y_868_ = v___x_919_;
goto v___jp_866_;
}
else
{
lean_dec(v_fst_855_);
v___y_867_ = v___x_906_;
v___y_868_ = v___x_902_;
goto v___jp_866_;
}
}
else
{
lean_del_object(v___x_862_);
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
v___y_894_ = v___x_906_;
goto v___jp_893_;
}
}
}
else
{
lean_object* v___x_920_; uint8_t v___x_921_; 
lean_del_object(v___x_862_);
lean_dec(v_snd_860_);
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
v___x_920_ = lean_string_push(v_fst_855_, v___x_864_);
v___x_921_ = lean_unbox(v_fst_859_);
lean_dec(v_fst_859_);
if (v___x_921_ == 0)
{
v___y_884_ = v___x_920_;
v___y_885_ = v___y_904_;
v___y_886_ = v___x_906_;
goto v___jp_883_;
}
else
{
v___y_884_ = v___x_920_;
v___y_885_ = v___y_904_;
v___y_886_ = v___y_904_;
goto v___jp_883_;
}
}
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
lean_del_object(v___x_862_);
lean_dec(v_snd_860_);
lean_del_object(v___x_857_);
lean_del_object(v___x_853_);
v___x_932_ = lean_string_push(v_fst_855_, v___x_864_);
v___x_933_ = lean_box(v_decide_848_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v_fst_859_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_932_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v_fst_851_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v_a_846_ = v___x_865_;
v_b_847_ = v___x_936_;
goto _start;
}
v___jp_866_:
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_869_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
v___x_870_ = lean_box(v___y_867_);
v___x_871_ = lean_box(v___y_867_);
if (v_isShared_863_ == 0)
{
lean_ctor_set(v___x_862_, 1, v___x_871_);
lean_ctor_set(v___x_862_, 0, v___x_870_);
v___x_873_ = v___x_862_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v___x_871_);
v___x_873_ = v_reuseFailAlloc_882_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 1, v___x_873_);
lean_ctor_set(v___x_857_, 0, v___x_869_);
v___x_875_ = v___x_857_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v___x_873_);
v___x_875_ = v_reuseFailAlloc_881_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_876_ = lean_box(v___y_868_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v___x_875_);
lean_ctor_set(v___x_853_, 0, v___x_876_);
v___x_878_ = v___x_853_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_876_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_875_);
v___x_878_ = v_reuseFailAlloc_880_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
v_a_846_ = v___x_865_;
v_b_847_ = v___x_878_;
goto _start;
}
}
}
}
v___jp_883_:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_887_ = lean_box(v___y_886_);
v___x_888_ = lean_box(v___y_885_);
v___x_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_887_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v___y_884_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v_fst_851_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v_a_846_ = v___x_865_;
v_b_847_ = v___x_891_;
goto _start;
}
v___jp_893_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_895_ = lean_string_push(v_fst_855_, v___x_864_);
v___x_896_ = lean_box(v___y_894_);
v___x_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_897_, 0, v_fst_859_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_895_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_899_, 0, v_fst_851_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v_a_846_ = v___x_865_;
v_b_847_ = v___x_899_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_846_);
return v_b_847_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___boxed(lean_object* v___x_943_, lean_object* v_value_944_, lean_object* v_a_945_, lean_object* v_b_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_943_, v_value_944_, v_a_945_, v_b_946_);
lean_dec_ref(v_value_944_);
lean_dec(v___x_943_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg(lean_object* v___x_948_, lean_object* v___x_949_, lean_object* v_value_950_, lean_object* v_a_951_, lean_object* v_b_952_){
_start:
{
uint8_t v_decide_953_; 
v_decide_953_ = lean_nat_dec_eq(v_a_951_, v___x_949_);
if (v_decide_953_ == 0)
{
lean_object* v_snd_954_; lean_object* v_snd_955_; lean_object* v_fst_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_1046_; 
v_snd_954_ = lean_ctor_get(v_b_952_, 1);
lean_inc(v_snd_954_);
v_snd_955_ = lean_ctor_get(v_snd_954_, 1);
lean_inc(v_snd_955_);
v_fst_956_ = lean_ctor_get(v_b_952_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_b_952_);
if (v_isSharedCheck_1046_ == 0)
{
lean_object* v_unused_1047_; 
v_unused_1047_ = lean_ctor_get(v_b_952_, 1);
lean_dec(v_unused_1047_);
v___x_958_ = v_b_952_;
v_isShared_959_ = v_isSharedCheck_1046_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_fst_956_);
lean_dec(v_b_952_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_1046_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v_fst_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_1044_; 
v_fst_960_ = lean_ctor_get(v_snd_954_, 0);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_snd_954_);
if (v_isSharedCheck_1044_ == 0)
{
lean_object* v_unused_1045_; 
v_unused_1045_ = lean_ctor_get(v_snd_954_, 1);
lean_dec(v_unused_1045_);
v___x_962_ = v_snd_954_;
v_isShared_963_ = v_isSharedCheck_1044_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_fst_960_);
lean_dec(v_snd_954_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_1044_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v_fst_964_; lean_object* v_snd_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_1043_; 
v_fst_964_ = lean_ctor_get(v_snd_955_, 0);
v_snd_965_ = lean_ctor_get(v_snd_955_, 1);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_snd_955_);
if (v_isSharedCheck_1043_ == 0)
{
v___x_967_ = v_snd_955_;
v_isShared_968_ = v_isSharedCheck_1043_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_snd_965_);
lean_inc(v_fst_964_);
lean_dec(v_snd_955_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_1043_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
uint32_t v___x_969_; lean_object* v___x_970_; uint8_t v___y_972_; uint8_t v___y_973_; uint8_t v___y_989_; lean_object* v___y_990_; uint8_t v___y_991_; uint8_t v___y_999_; uint8_t v___x_1006_; 
v___x_969_ = lean_string_utf8_get_fast(v_value_950_, v_a_951_);
v___x_970_ = lean_string_utf8_next_fast(v_value_950_, v_a_951_);
v___x_1006_ = lean_unbox(v_snd_965_);
if (v___x_1006_ == 0)
{
uint8_t v___x_1007_; uint8_t v___y_1009_; uint8_t v___x_1027_; 
v___x_1007_ = 1;
v___x_1027_ = lean_unbox(v_fst_964_);
if (v___x_1027_ == 0)
{
uint8_t v___x_1028_; 
v___x_1028_ = lean_unbox(v_snd_965_);
v___y_1009_ = v___x_1028_;
goto v___jp_1008_;
}
else
{
uint32_t v___x_1029_; uint8_t v___x_1030_; 
v___x_1029_ = 92;
v___x_1030_ = lean_uint32_dec_eq(v___x_969_, v___x_1029_);
if (v___x_1030_ == 0)
{
v___y_1009_ = v___x_1030_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; 
lean_del_object(v___x_967_);
lean_dec(v_snd_965_);
lean_del_object(v___x_962_);
lean_del_object(v___x_958_);
v___x_1031_ = lean_string_push(v_fst_960_, v___x_969_);
v___x_1032_ = lean_box(v___x_1007_);
v___x_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1033_, 0, v_fst_964_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
v___x_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1031_);
lean_ctor_set(v___x_1034_, 1, v___x_1033_);
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_fst_956_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_949_, v_value_950_, v___x_970_, v___x_1035_);
return v___x_1036_;
}
}
v___jp_1008_:
{
uint32_t v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = 34;
v___x_1011_ = lean_uint32_dec_eq(v___x_969_, v___x_1010_);
if (v___x_1011_ == 0)
{
uint32_t v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = 44;
v___x_1013_ = lean_uint32_dec_eq(v___x_969_, v___x_1012_);
if (v___x_1013_ == 0)
{
uint8_t v___x_1014_; 
lean_del_object(v___x_967_);
lean_del_object(v___x_962_);
lean_del_object(v___x_958_);
v___x_1014_ = lean_unbox(v_snd_965_);
lean_dec(v_snd_965_);
v___y_999_ = v___x_1014_;
goto v___jp_998_;
}
else
{
uint8_t v___x_1015_; 
lean_dec(v_snd_965_);
v___x_1015_ = lean_unbox(v_fst_964_);
if (v___x_1015_ == 0)
{
uint8_t v___x_1016_; 
lean_dec(v_fst_964_);
v___x_1016_ = lean_unbox(v_fst_956_);
lean_dec(v_fst_956_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = lean_string_utf8_byte_size(v_fst_960_);
v___x_1019_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1019_, 0, v_fst_960_);
lean_ctor_set(v___x_1019_, 1, v___x_1017_);
lean_ctor_set(v___x_1019_, 2, v___x_1018_);
v___x_1020_ = l_String_Slice_trimAscii(v___x_1019_);
v___x_1021_ = l_String_Slice_toString(v___x_1020_);
lean_dec_ref(v___x_1020_);
v___x_1022_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__0(v___x_1021_, v___x_1017_);
v___x_1023_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0));
v___x_1024_ = lean_string_dec_eq(v___x_1022_, v___x_1023_);
lean_dec_ref(v___x_1022_);
v___y_972_ = v___x_1011_;
v___y_973_ = v___x_1024_;
goto v___jp_971_;
}
else
{
lean_dec(v_fst_960_);
v___y_972_ = v___x_1011_;
v___y_973_ = v___x_1007_;
goto v___jp_971_;
}
}
else
{
lean_del_object(v___x_967_);
lean_del_object(v___x_962_);
lean_del_object(v___x_958_);
v___y_999_ = v___x_1011_;
goto v___jp_998_;
}
}
}
else
{
lean_object* v___x_1025_; uint8_t v___x_1026_; 
lean_del_object(v___x_967_);
lean_dec(v_snd_965_);
lean_del_object(v___x_962_);
lean_del_object(v___x_958_);
v___x_1025_ = lean_string_push(v_fst_960_, v___x_969_);
v___x_1026_ = lean_unbox(v_fst_964_);
lean_dec(v_fst_964_);
if (v___x_1026_ == 0)
{
v___y_989_ = v___y_1009_;
v___y_990_ = v___x_1025_;
v___y_991_ = v___x_1011_;
goto v___jp_988_;
}
else
{
v___y_989_ = v___y_1009_;
v___y_990_ = v___x_1025_;
v___y_991_ = v___y_1009_;
goto v___jp_988_;
}
}
}
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
lean_del_object(v___x_967_);
lean_dec(v_snd_965_);
lean_del_object(v___x_962_);
lean_del_object(v___x_958_);
v___x_1037_ = lean_string_push(v_fst_960_, v___x_969_);
v___x_1038_ = lean_box(v_decide_953_);
v___x_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1039_, 0, v_fst_964_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1037_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
v___x_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1041_, 0, v_fst_956_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_949_, v_value_950_, v___x_970_, v___x_1041_);
return v___x_1042_;
}
v___jp_971_:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_978_; 
v___x_974_ = ((lean_object*)(l_Std_Http_Protocol_H1_instEncodeV11Head___aux__1___closed__17));
v___x_975_ = lean_box(v___y_972_);
v___x_976_ = lean_box(v___y_972_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 1, v___x_976_);
lean_ctor_set(v___x_967_, 0, v___x_975_);
v___x_978_ = v___x_967_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v___x_975_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v___x_976_);
v___x_978_ = v_reuseFailAlloc_987_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_980_; 
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 1, v___x_978_);
lean_ctor_set(v___x_962_, 0, v___x_974_);
v___x_980_ = v___x_962_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_978_);
v___x_980_ = v_reuseFailAlloc_986_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_981_ = lean_box(v___y_973_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 1, v___x_980_);
lean_ctor_set(v___x_958_, 0, v___x_981_);
v___x_983_ = v___x_958_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_980_);
v___x_983_ = v_reuseFailAlloc_985_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_984_; 
v___x_984_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_949_, v_value_950_, v___x_970_, v___x_983_);
return v___x_984_;
}
}
}
}
v___jp_988_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_992_ = lean_box(v___y_991_);
v___x_993_ = lean_box(v___y_989_);
v___x_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_992_);
lean_ctor_set(v___x_994_, 1, v___x_993_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v___y_990_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_996_, 0, v_fst_956_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
v___x_997_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_949_, v_value_950_, v___x_970_, v___x_996_);
return v___x_997_;
}
v___jp_998_:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1000_ = lean_string_push(v_fst_960_, v___x_969_);
v___x_1001_ = lean_box(v___y_999_);
v___x_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1002_, 0, v_fst_964_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1000_);
lean_ctor_set(v___x_1003_, 1, v___x_1002_);
v___x_1004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1004_, 0, v_fst_956_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_949_, v_value_950_, v___x_970_, v___x_1004_);
return v___x_1005_;
}
}
}
}
}
else
{
return v_b_952_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg___boxed(lean_object* v___x_1048_, lean_object* v___x_1049_, lean_object* v_value_1050_, lean_object* v_a_1051_, lean_object* v_b_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg(v___x_1048_, v___x_1049_, v_value_1050_, v_a_1051_, v_b_1052_);
lean_dec(v_a_1051_);
lean_dec_ref(v_value_1050_);
lean_dec(v___x_1049_);
lean_dec_ref(v___x_1048_);
return v_res_1053_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue(lean_object* v_value_1065_){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v_snd_1071_; lean_object* v_fst_1072_; uint8_t v___x_1073_; 
v___x_1066_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___closed__2));
v___x_1067_ = lean_unsigned_to_nat(0u);
v___x_1068_ = lean_string_utf8_byte_size(v_value_1065_);
lean_inc_ref(v_value_1065_);
v___x_1069_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1069_, 0, v_value_1065_);
lean_ctor_set(v___x_1069_, 1, v___x_1067_);
lean_ctor_set(v___x_1069_, 2, v___x_1068_);
v___x_1070_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg(v___x_1069_, v___x_1068_, v_value_1065_, v___x_1067_, v___x_1066_);
lean_dec_ref(v_value_1065_);
lean_dec_ref_known(v___x_1069_, 3);
v_snd_1071_ = lean_ctor_get(v___x_1070_, 1);
lean_inc(v_snd_1071_);
v_fst_1072_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_fst_1072_);
lean_dec_ref(v___x_1070_);
v___x_1073_ = lean_unbox(v_fst_1072_);
if (v___x_1073_ == 0)
{
lean_object* v_fst_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
lean_dec(v_fst_1072_);
v_fst_1074_ = lean_ctor_get(v_snd_1071_, 0);
lean_inc(v_fst_1074_);
lean_dec(v_snd_1071_);
v___x_1075_ = lean_string_utf8_byte_size(v_fst_1074_);
v___x_1076_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1076_, 0, v_fst_1074_);
lean_ctor_set(v___x_1076_, 1, v___x_1067_);
lean_ctor_set(v___x_1076_, 2, v___x_1075_);
v___x_1077_ = l_String_Slice_trimAscii(v___x_1076_);
v___x_1078_ = l_String_Slice_toString(v___x_1077_);
lean_dec_ref(v___x_1077_);
v___x_1079_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__0(v___x_1078_, v___x_1067_);
v___x_1080_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg___closed__0));
v___x_1081_ = lean_string_dec_eq(v___x_1079_, v___x_1080_);
lean_dec_ref(v___x_1079_);
return v___x_1081_;
}
else
{
uint8_t v___x_1082_; 
lean_dec(v_snd_1071_);
v___x_1082_ = lean_unbox(v_fst_1072_);
lean_dec(v_fst_1072_);
return v___x_1082_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue___boxed(lean_object* v_value_1083_){
_start:
{
uint8_t v_res_1084_; lean_object* v_r_1085_; 
v_res_1084_ = l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue(v_value_1083_);
v_r_1085_ = lean_box(v_res_1084_);
return v_r_1085_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1(lean_object* v___x_1086_, lean_object* v___x_1087_, lean_object* v_value_1088_, lean_object* v_inst_1089_, lean_object* v_R_1090_, lean_object* v_a_1091_, lean_object* v_b_1092_, lean_object* v_c_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___redArg(v___x_1086_, v___x_1087_, v_value_1088_, v_a_1091_, v_b_1092_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1___boxed(lean_object* v___x_1095_, lean_object* v___x_1096_, lean_object* v_value_1097_, lean_object* v_inst_1098_, lean_object* v_R_1099_, lean_object* v_a_1100_, lean_object* v_b_1101_, lean_object* v_c_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1(v___x_1095_, v___x_1096_, v_value_1097_, v_inst_1098_, v_R_1099_, v_a_1100_, v_b_1101_, v_c_1102_);
lean_dec(v_a_1100_);
lean_dec_ref(v_value_1097_);
lean_dec(v___x_1096_);
lean_dec_ref(v___x_1095_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1(lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_value_1106_, lean_object* v_inst_1107_, lean_object* v_R_1108_, lean_object* v_a_1109_, lean_object* v_b_1110_, lean_object* v_c_1111_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___redArg(v___x_1105_, v_value_1106_, v_a_1109_, v_b_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1___boxed(lean_object* v___x_1113_, lean_object* v___x_1114_, lean_object* v_value_1115_, lean_object* v_inst_1116_, lean_object* v_R_1117_, lean_object* v_a_1118_, lean_object* v_b_1119_, lean_object* v_c_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue_spec__1_spec__1(v___x_1113_, v___x_1114_, v_value_1115_, v_inst_1116_, v_R_1117_, v_a_1118_, v_b_1119_, v_c_1120_);
lean_dec_ref(v_value_1115_);
lean_dec(v___x_1114_);
lean_dec_ref(v___x_1113_);
return v_res_1121_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0(lean_object* v_as_1122_, size_t v_i_1123_, size_t v_stop_1124_){
_start:
{
uint8_t v___x_1125_; 
v___x_1125_ = lean_usize_dec_eq(v_i_1123_, v_stop_1124_);
if (v___x_1125_ == 0)
{
lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1126_ = lean_array_uget_borrowed(v_as_1122_, v_i_1123_);
lean_inc(v___x_1126_);
v___x_1127_ = l___private_Std_Http_Protocol_H1_Message_0__Std_Http_Protocol_H1_listsContinue(v___x_1126_);
if (v___x_1127_ == 0)
{
size_t v___x_1128_; size_t v___x_1129_; 
v___x_1128_ = ((size_t)1ULL);
v___x_1129_ = lean_usize_add(v_i_1123_, v___x_1128_);
v_i_1123_ = v___x_1129_;
goto _start;
}
else
{
return v___x_1127_;
}
}
else
{
uint8_t v___x_1131_; 
v___x_1131_ = 0;
return v___x_1131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0___boxed(lean_object* v_as_1132_, lean_object* v_i_1133_, lean_object* v_stop_1134_){
_start:
{
size_t v_i_boxed_1135_; size_t v_stop_boxed_1136_; uint8_t v_res_1137_; lean_object* v_r_1138_; 
v_i_boxed_1135_ = lean_unbox_usize(v_i_1133_);
lean_dec(v_i_1133_);
v_stop_boxed_1136_ = lean_unbox_usize(v_stop_1134_);
lean_dec(v_stop_1134_);
v_res_1137_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0(v_as_1132_, v_i_boxed_1135_, v_stop_boxed_1136_);
lean_dec_ref(v_as_1132_);
v_r_1138_ = lean_box(v_res_1137_);
return v_r_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1(lean_object* v_as_1139_, size_t v_i_1140_, size_t v_stop_1141_, lean_object* v_b_1142_){
_start:
{
lean_object* v___y_1144_; uint8_t v___x_1148_; 
v___x_1148_ = lean_usize_dec_eq(v_i_1140_, v_stop_1141_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v_fst_1150_; lean_object* v_snd_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1149_ = lean_array_uget_borrowed(v_as_1139_, v_i_1140_);
v_fst_1150_ = lean_ctor_get(v___x_1149_, 0);
v_snd_1151_ = lean_ctor_get(v___x_1149_, 1);
v___x_1152_ = l_Std_Http_Header_Name_expect;
v___x_1153_ = lean_string_dec_eq(v_fst_1150_, v___x_1152_);
if (v___x_1153_ == 0)
{
v___y_1144_ = v_b_1142_;
goto v___jp_1143_;
}
else
{
lean_object* v___x_1154_; 
lean_inc(v_snd_1151_);
v___x_1154_ = lean_array_push(v_b_1142_, v_snd_1151_);
v___y_1144_ = v___x_1154_;
goto v___jp_1143_;
}
}
else
{
return v_b_1142_;
}
v___jp_1143_:
{
size_t v___x_1145_; size_t v___x_1146_; 
v___x_1145_ = ((size_t)1ULL);
v___x_1146_ = lean_usize_add(v_i_1140_, v___x_1145_);
v_i_1140_ = v___x_1146_;
v_b_1142_ = v___y_1144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1___boxed(lean_object* v_as_1155_, lean_object* v_i_1156_, lean_object* v_stop_1157_, lean_object* v_b_1158_){
_start:
{
size_t v_i_boxed_1159_; size_t v_stop_boxed_1160_; lean_object* v_res_1161_; 
v_i_boxed_1159_ = lean_unbox_usize(v_i_1156_);
lean_dec(v_i_1156_);
v_stop_boxed_1160_ = lean_unbox_usize(v_stop_1157_);
lean_dec(v_stop_1157_);
v_res_1161_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1(v_as_1155_, v_i_boxed_1159_, v_stop_boxed_1160_, v_b_1158_);
lean_dec_ref(v_as_1155_);
return v_res_1161_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Message_Head_hasExpectContinue(uint8_t v_dir_1162_, lean_object* v_message_1163_){
_start:
{
uint8_t v___x_1164_; uint8_t v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = l_Std_Http_Protocol_H1_Message_Head_version(v_dir_1162_, v_message_1163_);
v___x_1165_ = 1;
v___x_1166_ = l_Std_Http_instBEqVersion_beq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
return v___x_1166_;
}
else
{
uint8_t v___x_1167_; lean_object* v___y_1169_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; 
v___x_1167_ = 0;
v___x_1177_ = l_Std_Http_Protocol_H1_Message_Head_headers(v_dir_1162_, v_message_1163_);
v___x_1178_ = lean_unsigned_to_nat(0u);
v___x_1179_ = ((lean_object*)(l_Std_Http_Protocol_H1_Message_Head_getSize___closed__3));
v___x_1180_ = lean_array_get_size(v___x_1177_);
v___x_1181_ = lean_nat_dec_lt(v___x_1178_, v___x_1180_);
if (v___x_1181_ == 0)
{
lean_dec_ref(v___x_1177_);
v___y_1169_ = v___x_1179_;
goto v___jp_1168_;
}
else
{
size_t v___x_1182_; size_t v___x_1183_; lean_object* v___x_1184_; 
v___x_1182_ = ((size_t)0ULL);
v___x_1183_ = lean_usize_of_nat(v___x_1180_);
v___x_1184_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__1(v___x_1177_, v___x_1182_, v___x_1183_, v___x_1179_);
lean_dec_ref(v___x_1177_);
v___y_1169_ = v___x_1184_;
goto v___jp_1168_;
}
v___jp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = lean_array_get_size(v___y_1169_);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1172_ = lean_nat_dec_eq(v___x_1170_, v___x_1171_);
if (v___x_1172_ == 0)
{
uint8_t v___x_1173_; 
v___x_1173_ = lean_nat_dec_lt(v___x_1171_, v___x_1170_);
if (v___x_1173_ == 0)
{
lean_dec_ref(v___y_1169_);
return v___x_1173_;
}
else
{
if (v___x_1173_ == 0)
{
lean_dec_ref(v___y_1169_);
return v___x_1173_;
}
else
{
size_t v___x_1174_; size_t v___x_1175_; uint8_t v___x_1176_; 
v___x_1174_ = ((size_t)0ULL);
v___x_1175_ = lean_usize_of_nat(v___x_1170_);
v___x_1176_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Message_Head_hasExpectContinue_spec__0(v___y_1169_, v___x_1174_, v___x_1175_);
lean_dec_ref(v___y_1169_);
return v___x_1176_;
}
}
}
else
{
lean_dec_ref(v___y_1169_);
return v___x_1167_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Message_Head_hasExpectContinue___boxed(lean_object* v_dir_1185_, lean_object* v_message_1186_){
_start:
{
uint8_t v_dir_boxed_1187_; uint8_t v_res_1188_; lean_object* v_r_1189_; 
v_dir_boxed_1187_ = lean_unbox(v_dir_1185_);
v_res_1188_ = l_Std_Http_Protocol_H1_Message_Head_hasExpectContinue(v_dir_boxed_1187_, v_message_1186_);
lean_dec(v_message_1186_);
v_r_1189_ = lean_box(v_res_1188_);
return v_r_1189_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0(void){
_start:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; uint8_t v___x_1192_; uint8_t v___x_1193_; lean_object* v___x_1194_; 
v___x_1190_ = l_Std_Http_Headers_empty;
v___x_1191_ = lean_box(3);
v___x_1192_ = 1;
v___x_1193_ = 8;
v___x_1194_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_1194_, 0, v___x_1191_);
lean_ctor_set(v___x_1194_, 1, v___x_1190_);
lean_ctor_set_uint8(v___x_1194_, sizeof(void*)*2, v___x_1193_);
lean_ctor_set_uint8(v___x_1194_, sizeof(void*)*2 + 1, v___x_1192_);
return v___x_1194_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1(void){
_start:
{
lean_object* v___x_1195_; uint8_t v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1195_ = l_Std_Http_Headers_empty;
v___x_1196_ = 1;
v___x_1197_ = lean_box(4);
v___x_1198_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
lean_ctor_set(v___x_1198_, 1, v___x_1195_);
lean_ctor_set_uint8(v___x_1198_, sizeof(void*)*2, v___x_1196_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead(uint8_t v_dir_1199_){
_start:
{
if (v_dir_1199_ == 0)
{
lean_object* v___x_1200_; 
v___x_1200_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0, &l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0_once, _init_l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__0);
return v___x_1200_;
}
else
{
lean_object* v___x_1201_; 
v___x_1201_ = lean_obj_once(&l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1, &l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1_once, _init_l_Std_Http_Protocol_H1_instEmptyCollectionHead___closed__1);
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_instEmptyCollectionHead___boxed(lean_object* v_dir_1202_){
_start:
{
uint8_t v_dir_boxed_1203_; lean_object* v_res_1204_; 
v_dir_boxed_1203_ = lean_unbox(v_dir_1202_);
v_res_1204_ = l_Std_Http_Protocol_H1_instEmptyCollectionHead(v_dir_boxed_1203_);
return v_res_1204_;
}
}
lean_object* runtime_initialize_Init_Data_Array(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Message(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Message(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array(uint8_t builtin);
lean_object* initialize_Std_Http_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Message(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Message(builtin);
}
#ifdef __cplusplus
}
#endif
