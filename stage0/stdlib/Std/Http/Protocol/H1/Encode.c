// Lean compiler output
// Module: Std.Http.Protocol.H1.Encode
// Imports: import Init.Data.Array public import Std.Http.Data public import Std.Http.Internal public import Std.Http.Protocol.H1.Message public import Std.Http.Protocol.H1.Rules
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
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Std_Http_instBEqVersion_beq(uint8_t, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Std_Http_Header_Connection_parse(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_connection;
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint8_t l_Std_Http_instBEqStatus_beq(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object*);
lean_object* l_Std_Http_Header_TransferEncoding_joinElements(lean_object*);
lean_object* l_Std_Http_Header_Value_ofString_x3f(lean_object*);
lean_object* l_Std_Http_Internal_appendFieldLine(lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Http_Internal_appendNat(lean_object*, lean_object*);
uint16_t l_Std_Http_Status_toCode(lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_server;
extern lean_object* l_Std_Http_Header_Name_contentLength;
lean_object* l_Std_Http_Headers_fold___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_date;
lean_object* l_Std_Http_Status_reasonPhrase(lean_object*);
extern lean_object* l_Std_Http_Header_Name_userAgent;
lean_object* l_Std_Http_URI_Query_formatOption(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Path_render(lean_object*, uint8_t, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_uv_ntop_v4(lean_object*);
lean_object* lean_uv_ntop_v6(lean_object*);
uint8_t l_Std_Http_Body_instBEqLength_beq(lean_object*, lean_object*);
uint8_t l_Std_Http_Method_anticipatesContent(uint8_t);
lean_object* l_Std_Http_Protocol_H1_Message_Head_headers(uint8_t, lean_object*);
extern lean_object* l_Std_Http_Header_Name_contentType;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "chunked"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1_value;
static const lean_array_object l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "close"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "keep-alive"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_connectionTokens(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_connectionTokens___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "HTTP/1.1 200 OK\r\n"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_okStatusLine;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Content-Length: "};
static const lean_object* l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_contentLengthPrefix;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Connection: "};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__1_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__4_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\r\n"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__5_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7;
static const lean_closure_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__8 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__8_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/1.1"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__13 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__13_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "200 OK"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__18 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__18_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Encode_errorContent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "HTTP Version Not Supported: this server supports HTTP/1.0 and HTTP/1.1\n"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_errorContent___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_errorContent___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_errorContent___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_errorContent___closed__1;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_errorContent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_errorContent___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_errorContent___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorContent(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorContent___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Encode_errorHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "text/plain; charset=utf-8"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_errorHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_errorHead___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_errorHead___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_errorHead___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorHead(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/1.0"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__0_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/2.0"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__3_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "HTTP/3.0"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__6_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7;
static lean_once_cell_t l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__11 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__11_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "//"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__12 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__12_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__13 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__13_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__14 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__14_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__15 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__15_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ACL"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__16 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__16_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "BASELINE-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__17 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__17_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "BIND"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__18 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__18_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CHECKIN"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__19 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__19_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__20 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__20_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CONNECT"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__21 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__21_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COPY"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__22 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__22_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DELETE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__23 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__23_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "GET"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__24 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__24_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__25 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__25_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "LABEL"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__26 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__26_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LINK"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__27 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__27_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LOCK"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__28 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__28_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MERGE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__29 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__29_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKACTIVITY"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__30 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__30_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKCALENDAR"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__31 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__31_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MKCOL"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__32 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__32_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "MKREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__33 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__33_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MKWORKSPACE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__34 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__34_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "MOVE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__35 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__35_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "OPTIONS"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__36 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__36_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ORDERPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__37 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__37_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__38 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__38_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "POST"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__39 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__39_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PRI"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__40 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__40_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "PROPFIND"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__41 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__41_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "PROPPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__42 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__42_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PUT"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__43 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__43_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "QUERY"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__44 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__44_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REBIND"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__45 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__45_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REPORT"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__46 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__46_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "SEARCH"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__47 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__47_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TRACE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__48 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__48_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNBIND"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__49 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__49_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "UNCHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__50 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__50_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLINK"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__51 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__51_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLOCK"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__52 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__52_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UPDATE"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__53 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__53_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "UPDATEREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__54 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__54_value;
static const lean_string_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "VERSION-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__55 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__55_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__56 = (const lean_object*)&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__56_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; uint8_t v___x_7_; 
v_val_6_ = lean_ctor_get(v_x_2_, 0);
v___x_7_ = lean_unbox(v_val_6_);
if (v___x_7_ == 0)
{
lean_object* v_val_8_; uint8_t v___x_9_; 
v_val_8_ = lean_ctor_get(v_x_1_, 0);
v___x_9_ = lean_unbox(v_val_8_);
if (v___x_9_ == 0)
{
uint8_t v___x_10_; 
v___x_10_ = 1;
return v___x_10_;
}
else
{
uint8_t v___x_11_; 
v___x_11_ = lean_unbox(v_val_6_);
return v___x_11_;
}
}
else
{
lean_object* v_val_12_; uint8_t v___x_13_; 
v_val_12_ = lean_ctor_get(v_x_1_, 0);
v___x_13_ = lean_unbox(v_val_12_);
return v___x_13_;
}
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0___boxed(lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0(v_x_14_, v_x_15_);
lean_dec(v_x_15_);
lean_dec(v_x_14_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1(lean_object* v_as_18_, size_t v_i_19_, size_t v_stop_20_, lean_object* v_b_21_){
_start:
{
lean_object* v___y_23_; uint8_t v___x_27_; 
v___x_27_ = lean_usize_dec_eq(v_i_19_, v_stop_20_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v_fst_29_; lean_object* v_snd_30_; lean_object* v___x_31_; uint8_t v___x_32_; 
v___x_28_ = lean_array_uget_borrowed(v_as_18_, v_i_19_);
v_fst_29_ = lean_ctor_get(v___x_28_, 0);
v_snd_30_ = lean_ctor_get(v___x_28_, 1);
v___x_31_ = l_Std_Http_Header_Name_transferEncoding;
v___x_32_ = lean_string_dec_eq(v_fst_29_, v___x_31_);
if (v___x_32_ == 0)
{
v___y_23_ = v_b_21_;
goto v___jp_22_;
}
else
{
lean_object* v___x_33_; 
lean_inc(v_snd_30_);
v___x_33_ = lean_array_push(v_b_21_, v_snd_30_);
v___y_23_ = v___x_33_;
goto v___jp_22_;
}
}
else
{
return v_b_21_;
}
v___jp_22_:
{
size_t v___x_24_; size_t v___x_25_; 
v___x_24_ = ((size_t)1ULL);
v___x_25_ = lean_usize_add(v_i_19_, v___x_24_);
v_i_19_ = v___x_25_;
v_b_21_ = v___y_23_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1___boxed(lean_object* v_as_34_, lean_object* v_i_35_, lean_object* v_stop_36_, lean_object* v_b_37_){
_start:
{
size_t v_i_boxed_38_; size_t v_stop_boxed_39_; lean_object* v_res_40_; 
v_i_boxed_38_ = lean_unbox_usize(v_i_35_);
lean_dec(v_i_35_);
v_stop_boxed_39_ = lean_unbox_usize(v_stop_36_);
lean_dec(v_stop_36_);
v_res_40_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1(v_as_34_, v_i_boxed_38_, v_stop_boxed_39_, v_b_37_);
lean_dec_ref(v_as_34_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings(lean_object* v_headers_47_){
_start:
{
lean_object* v___y_49_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2));
v___x_64_ = lean_array_get_size(v_headers_47_);
v___x_65_ = lean_nat_dec_lt(v___x_62_, v___x_64_);
if (v___x_65_ == 0)
{
v___y_49_ = v___x_63_;
goto v___jp_48_;
}
else
{
size_t v___x_66_; size_t v___x_67_; lean_object* v___x_68_; 
v___x_66_ = ((size_t)0ULL);
v___x_67_ = lean_usize_of_nat(v___x_64_);
v___x_68_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__1(v_headers_47_, v___x_66_, v___x_67_, v___x_63_);
v___y_49_ = v___x_68_;
goto v___jp_48_;
}
v___jp_48_:
{
lean_object* v___x_50_; lean_object* v___x_51_; uint8_t v___x_52_; 
v___x_50_ = lean_array_get_size(v___y_49_);
v___x_51_ = lean_unsigned_to_nat(0u);
v___x_52_ = lean_nat_dec_eq(v___x_50_, v___x_51_);
if (v___x_52_ == 0)
{
lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_53_ = l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(v___y_49_);
v___x_54_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__0));
v___x_55_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Encode_chunkedCodings_spec__0(v___x_53_, v___x_54_);
lean_dec(v___x_53_);
if (v___x_55_ == 0)
{
lean_object* v___x_56_; 
lean_dec_ref(v___y_49_);
v___x_56_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1));
return v___x_56_;
}
else
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = l_Std_Http_Header_TransferEncoding_joinElements(v___y_49_);
lean_dec_ref(v___y_49_);
v___x_58_ = l_Std_Http_Header_Value_ofString_x3f(v___x_57_);
if (!lean_is_scalar(v___x_58_))
{
lean_object* v_val_60_; 
v_val_60_ = lean_ctor_get(v___x_58_, 0);
lean_inc(v_val_60_);
lean_dec_ref_known(v___x_58_, 1);
return v_val_60_;
}
else
{
lean_object* v___x_59_; 
v___x_59_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1));
return v___x_59_;
}
}
}
else
{
lean_object* v___x_61_; 
lean_dec_ref(v___y_49_);
v___x_61_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__1));
return v___x_61_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_chunkedCodings___boxed(lean_object* v_headers_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Std_Http_Protocol_H1_Encode_chunkedCodings(v_headers_69_);
lean_dec_ref(v_headers_69_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0(lean_object* v_as_73_, size_t v_i_74_, size_t v_stop_75_, lean_object* v_b_76_){
_start:
{
lean_object* v___y_78_; uint8_t v___x_82_; 
v___x_82_ = lean_usize_dec_eq(v_i_74_, v_stop_75_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_83_ = lean_array_uget_borrowed(v_as_73_, v_i_74_);
v___x_84_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__0));
v___x_85_ = lean_string_dec_eq(v___x_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__1));
v___x_87_ = lean_string_dec_eq(v___x_83_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; 
lean_inc(v___x_83_);
v___x_88_ = lean_array_push(v_b_76_, v___x_83_);
v___y_78_ = v___x_88_;
goto v___jp_77_;
}
else
{
v___y_78_ = v_b_76_;
goto v___jp_77_;
}
}
else
{
v___y_78_ = v_b_76_;
goto v___jp_77_;
}
}
else
{
return v_b_76_;
}
v___jp_77_:
{
size_t v___x_79_; size_t v___x_80_; 
v___x_79_ = ((size_t)1ULL);
v___x_80_ = lean_usize_add(v_i_74_, v___x_79_);
v_i_74_ = v___x_80_;
v_b_76_ = v___y_78_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___boxed(lean_object* v_as_89_, lean_object* v_i_90_, lean_object* v_stop_91_, lean_object* v_b_92_){
_start:
{
size_t v_i_boxed_93_; size_t v_stop_boxed_94_; lean_object* v_res_95_; 
v_i_boxed_93_ = lean_unbox_usize(v_i_90_);
lean_dec(v_i_90_);
v_stop_boxed_94_ = lean_unbox_usize(v_stop_91_);
lean_dec(v_stop_91_);
v_res_95_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0(v_as_89_, v_i_boxed_93_, v_stop_boxed_94_, v_b_92_);
lean_dec_ref(v_as_89_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1(lean_object* v_as_96_, size_t v_i_97_, size_t v_stop_98_, lean_object* v_b_99_){
_start:
{
lean_object* v___y_101_; uint8_t v___x_105_; 
v___x_105_ = lean_usize_dec_eq(v_i_97_, v_stop_98_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_106_ = lean_array_uget_borrowed(v_as_96_, v_i_97_);
v___x_107_ = l_Std_Http_Header_Connection_parse(v___x_106_);
if (!lean_is_scalar(v___x_107_))
{
lean_object* v_val_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; 
v_val_108_ = lean_ctor_get(v___x_107_, 0);
lean_inc(v_val_108_);
lean_dec_ref_known(v___x_107_, 1);
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_array_get_size(v_val_108_);
v___x_111_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2));
v___x_112_ = lean_nat_dec_lt(v___x_109_, v___x_110_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
lean_dec(v_val_108_);
v___x_113_ = l_Array_append___redArg(v_b_99_, v___x_111_);
v___y_101_ = v___x_113_;
goto v___jp_100_;
}
else
{
size_t v___x_114_; size_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_114_ = ((size_t)0ULL);
v___x_115_ = lean_usize_of_nat(v___x_110_);
v___x_116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0(v_val_108_, v___x_114_, v___x_115_, v___x_111_);
lean_dec(v_val_108_);
v___x_117_ = l_Array_append___redArg(v_b_99_, v___x_116_);
lean_dec_ref(v___x_116_);
v___y_101_ = v___x_117_;
goto v___jp_100_;
}
}
else
{
v___y_101_ = v_b_99_;
goto v___jp_100_;
}
}
else
{
return v_b_99_;
}
v___jp_100_:
{
size_t v___x_102_; size_t v___x_103_; 
v___x_102_ = ((size_t)1ULL);
v___x_103_ = lean_usize_add(v_i_97_, v___x_102_);
v_i_97_ = v___x_103_;
v_b_99_ = v___y_101_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1___boxed(lean_object* v_as_118_, lean_object* v_i_119_, lean_object* v_stop_120_, lean_object* v_b_121_){
_start:
{
size_t v_i_boxed_122_; size_t v_stop_boxed_123_; lean_object* v_res_124_; 
v_i_boxed_122_ = lean_unbox_usize(v_i_119_);
lean_dec(v_i_119_);
v_stop_boxed_123_ = lean_unbox_usize(v_stop_120_);
lean_dec(v_stop_120_);
v_res_124_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1(v_as_118_, v_i_boxed_122_, v_stop_boxed_123_, v_b_121_);
lean_dec_ref(v_as_118_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2(lean_object* v_as_125_, size_t v_i_126_, size_t v_stop_127_, lean_object* v_b_128_){
_start:
{
lean_object* v___y_130_; uint8_t v___x_134_; 
v___x_134_ = lean_usize_dec_eq(v_i_126_, v_stop_127_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; lean_object* v_fst_136_; lean_object* v_snd_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_135_ = lean_array_uget_borrowed(v_as_125_, v_i_126_);
v_fst_136_ = lean_ctor_get(v___x_135_, 0);
v_snd_137_ = lean_ctor_get(v___x_135_, 1);
v___x_138_ = l_Std_Http_Header_Name_connection;
v___x_139_ = lean_string_dec_eq(v_fst_136_, v___x_138_);
if (v___x_139_ == 0)
{
v___y_130_ = v_b_128_;
goto v___jp_129_;
}
else
{
lean_object* v___x_140_; 
lean_inc(v_snd_137_);
v___x_140_ = lean_array_push(v_b_128_, v_snd_137_);
v___y_130_ = v___x_140_;
goto v___jp_129_;
}
}
else
{
return v_b_128_;
}
v___jp_129_:
{
size_t v___x_131_; size_t v___x_132_; 
v___x_131_ = ((size_t)1ULL);
v___x_132_ = lean_usize_add(v_i_126_, v___x_131_);
v_i_126_ = v___x_132_;
v_b_128_ = v___y_130_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2___boxed(lean_object* v_as_141_, lean_object* v_i_142_, lean_object* v_stop_143_, lean_object* v_b_144_){
_start:
{
size_t v_i_boxed_145_; size_t v_stop_boxed_146_; lean_object* v_res_147_; 
v_i_boxed_145_ = lean_unbox_usize(v_i_142_);
lean_dec(v_i_142_);
v_stop_boxed_146_ = lean_unbox_usize(v_stop_143_);
lean_dec(v_stop_143_);
v_res_147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2(v_as_141_, v_i_boxed_145_, v_stop_boxed_146_, v_b_144_);
lean_dec_ref(v_as_141_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_connectionTokens(lean_object* v_headers_148_, uint8_t v_keepAlive_149_, uint8_t v_version_150_){
_start:
{
lean_object* v___y_152_; lean_object* v___y_160_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2));
v___x_172_ = lean_array_get_size(v_headers_148_);
v___x_173_ = lean_nat_dec_lt(v___x_170_, v___x_172_);
if (v___x_173_ == 0)
{
v___y_160_ = v___x_171_;
goto v___jp_159_;
}
else
{
size_t v___x_174_; size_t v___x_175_; lean_object* v___x_176_; 
v___x_174_ = ((size_t)0ULL);
v___x_175_ = lean_usize_of_nat(v___x_172_);
v___x_176_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__2(v_headers_148_, v___x_174_, v___x_175_, v___x_171_);
v___y_160_ = v___x_176_;
goto v___jp_159_;
}
v___jp_151_:
{
if (v_keepAlive_149_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__0));
v___x_154_ = lean_array_push(v___y_152_, v___x_153_);
return v___x_154_;
}
else
{
uint8_t v___x_155_; uint8_t v___x_156_; 
v___x_155_ = 0;
v___x_156_ = l_Std_Http_instBEqVersion_beq(v_version_150_, v___x_155_);
if (v___x_156_ == 0)
{
return v___y_152_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__0___closed__1));
v___x_158_ = lean_array_push(v___y_152_, v___x_157_);
return v___x_158_;
}
}
}
v___jp_159_:
{
lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_161_ = lean_array_get_size(v___y_160_);
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = lean_nat_dec_eq(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2));
v___x_165_ = lean_nat_dec_lt(v___x_162_, v___x_161_);
if (v___x_165_ == 0)
{
lean_dec_ref(v___y_160_);
v___y_152_ = v___x_164_;
goto v___jp_151_;
}
else
{
size_t v___x_166_; size_t v___x_167_; lean_object* v___x_168_; 
v___x_166_ = ((size_t)0ULL);
v___x_167_ = lean_usize_of_nat(v___x_161_);
v___x_168_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Encode_connectionTokens_spec__1(v___y_160_, v___x_166_, v___x_167_, v___x_164_);
lean_dec_ref(v___y_160_);
v___y_152_ = v___x_168_;
goto v___jp_151_;
}
}
else
{
lean_object* v___x_169_; 
lean_dec_ref(v___y_160_);
v___x_169_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_chunkedCodings___closed__2));
v___y_152_ = v___x_169_;
goto v___jp_151_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_connectionTokens___boxed(lean_object* v_headers_177_, lean_object* v_keepAlive_178_, lean_object* v_version_179_){
_start:
{
uint8_t v_keepAlive_boxed_180_; uint8_t v_version_boxed_181_; lean_object* v_res_182_; 
v_keepAlive_boxed_180_ = lean_unbox(v_keepAlive_178_);
v_version_boxed_181_ = lean_unbox(v_version_179_);
v_res_182_ = l_Std_Http_Protocol_H1_Encode_connectionTokens(v_headers_177_, v_keepAlive_boxed_180_, v_version_boxed_181_);
lean_dec_ref(v_headers_177_);
return v_res_182_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__0));
v___x_185_ = lean_string_to_utf8(v___x_184_);
return v___x_185_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_okStatusLine(void){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1, &l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_okStatusLine___closed__1);
return v___x_186_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__0));
v___x_189_ = lean_string_to_utf8(v___x_188_);
return v___x_189_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_contentLengthPrefix(void){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1, &l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_contentLengthPrefix___closed__1);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0(lean_object* v_out_191_, lean_object* v_name_192_, lean_object* v_value_193_){
_start:
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = l_Std_Http_Header_Name_connection;
v___x_195_ = lean_string_dec_eq(v_name_192_, v___x_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_196_ = l_Std_Http_Header_Name_contentLength;
v___x_197_ = lean_string_dec_eq(v_name_192_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_198_ = l_Std_Http_Header_Name_transferEncoding;
v___x_199_ = lean_string_dec_eq(v_name_192_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; 
v___x_200_ = l_Std_Http_Internal_appendFieldLine(v_out_191_, v_name_192_, v_value_193_);
return v___x_200_;
}
else
{
lean_dec_ref(v_value_193_);
return v_out_191_;
}
}
else
{
lean_dec_ref(v_value_193_);
return v_out_191_;
}
}
else
{
lean_dec_ref(v_value_193_);
return v_out_191_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0___boxed(lean_object* v_out_201_, lean_object* v_name_202_, lean_object* v_value_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Std_Http_Protocol_H1_Encode_encodeServerHead___lam__0(v_out_201_, v_name_202_, v_value_203_);
lean_dec_ref(v_name_202_);
return v_res_204_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0(lean_object* v_as_205_, size_t v_i_206_, size_t v_stop_207_){
_start:
{
uint8_t v___x_208_; 
v___x_208_ = lean_usize_dec_eq(v_i_206_, v_stop_207_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; lean_object* v_fst_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_209_ = lean_array_uget_borrowed(v_as_205_, v_i_206_);
v_fst_210_ = lean_ctor_get(v___x_209_, 0);
v___x_211_ = l_Std_Http_Header_Name_server;
v___x_212_ = lean_string_dec_eq(v_fst_210_, v___x_211_);
if (v___x_212_ == 0)
{
size_t v___x_213_; size_t v___x_214_; 
v___x_213_ = ((size_t)1ULL);
v___x_214_ = lean_usize_add(v_i_206_, v___x_213_);
v_i_206_ = v___x_214_;
goto _start;
}
else
{
return v___x_212_;
}
}
else
{
uint8_t v___x_216_; 
v___x_216_ = 0;
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0___boxed(lean_object* v_as_217_, lean_object* v_i_218_, lean_object* v_stop_219_){
_start:
{
size_t v_i_boxed_220_; size_t v_stop_boxed_221_; uint8_t v_res_222_; lean_object* v_r_223_; 
v_i_boxed_220_ = lean_unbox_usize(v_i_218_);
lean_dec(v_i_218_);
v_stop_boxed_221_ = lean_unbox_usize(v_stop_219_);
lean_dec(v_stop_219_);
v_res_222_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0(v_as_217_, v_i_boxed_220_, v_stop_boxed_221_);
lean_dec_ref(v_as_217_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1(lean_object* v_as_224_, size_t v_i_225_, size_t v_stop_226_){
_start:
{
uint8_t v___x_227_; 
v___x_227_ = lean_usize_dec_eq(v_i_225_, v_stop_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v_fst_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_228_ = lean_array_uget_borrowed(v_as_224_, v_i_225_);
v_fst_229_ = lean_ctor_get(v___x_228_, 0);
v___x_230_ = l_Std_Http_Header_Name_date;
v___x_231_ = lean_string_dec_eq(v_fst_229_, v___x_230_);
if (v___x_231_ == 0)
{
size_t v___x_232_; size_t v___x_233_; 
v___x_232_ = ((size_t)1ULL);
v___x_233_ = lean_usize_add(v_i_225_, v___x_232_);
v_i_225_ = v___x_233_;
goto _start;
}
else
{
return v___x_231_;
}
}
else
{
uint8_t v___x_235_; 
v___x_235_ = 0;
return v___x_235_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1___boxed(lean_object* v_as_236_, lean_object* v_i_237_, lean_object* v_stop_238_){
_start:
{
size_t v_i_boxed_239_; size_t v_stop_boxed_240_; uint8_t v_res_241_; lean_object* v_r_242_; 
v_i_boxed_239_ = lean_unbox_usize(v_i_237_);
lean_dec(v_i_237_);
v_stop_boxed_240_ = lean_unbox_usize(v_stop_238_);
lean_dec(v_stop_238_);
v_res_241_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1(v_as_236_, v_i_boxed_239_, v_stop_boxed_240_);
lean_dec_ref(v_as_236_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = l_Std_Http_Protocol_H1_Encode_contentLengthPrefix;
v___x_244_ = lean_byte_array_size(v___x_243_);
return v___x_244_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__1));
v___x_247_ = lean_string_to_utf8(v___x_246_);
return v___x_247_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2);
v___x_249_ = lean_byte_array_size(v___x_248_);
return v___x_249_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_252_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__5));
v___x_253_ = lean_string_to_utf8(v___x_252_);
return v___x_253_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6);
v___x_255_ = lean_byte_array_size(v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9(void){
_start:
{
lean_object* v___x_257_; lean_object* v_out_258_; 
v___x_257_ = lean_unsigned_to_nat(256u);
v_out_258_ = lean_mk_empty_byte_array(v___x_257_);
return v_out_258_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10(void){
_start:
{
lean_object* v_out_259_; lean_object* v___x_260_; 
v_out_259_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9);
v___x_260_ = lean_byte_array_size(v_out_259_);
return v___x_260_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11(void){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = l_Std_Http_Protocol_H1_Encode_okStatusLine;
v___x_262_ = lean_byte_array_size(v___x_261_);
return v___x_262_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12(void){
_start:
{
uint8_t v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v_out_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_263_ = 0;
v___x_264_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__11);
v___x_265_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10);
v_out_266_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9);
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = l_Std_Http_Protocol_H1_Encode_okStatusLine;
v___x_269_ = lean_byte_array_copy_slice(v___x_268_, v___x_267_, v_out_266_, v___x_265_, v___x_264_, v___x_263_);
return v___x_269_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__13));
v___x_272_ = lean_string_to_utf8(v___x_271_);
return v___x_272_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15(void){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_273_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14);
v___x_274_ = lean_byte_array_size(v___x_273_);
return v___x_274_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16(void){
_start:
{
uint8_t v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v_out_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_275_ = 0;
v___x_276_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15);
v___x_277_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__10);
v_out_278_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9);
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14);
v___x_281_ = lean_byte_array_copy_slice(v___x_280_, v___x_279_, v_out_278_, v___x_277_, v___x_276_, v___x_275_);
return v___x_281_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17(void){
_start:
{
uint8_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_282_ = 32;
v___x_283_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__16);
v___x_284_ = lean_byte_array_push(v___x_283_, v___x_282_);
return v___x_284_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__18));
v___x_287_ = lean_string_to_utf8(v___x_286_);
return v___x_287_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17);
v___x_289_ = lean_byte_array_size(v___x_288_);
return v___x_289_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19);
v___x_291_ = lean_byte_array_size(v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22(void){
_start:
{
uint8_t v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_292_ = 0;
v___x_293_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__21);
v___x_294_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__20);
v___x_295_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__19);
v___x_298_ = lean_byte_array_copy_slice(v___x_297_, v___x_296_, v___x_295_, v___x_294_, v___x_293_, v___x_292_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead(lean_object* v_head_299_, uint8_t v_version_300_, uint8_t v_keepAlive_301_, lean_object* v_date_302_, lean_object* v_agentName_303_, lean_object* v_size_304_, uint8_t v_tunnel_305_){
_start:
{
lean_object* v___y_307_; lean_object* v_status_312_; lean_object* v_headers_313_; lean_object* v___y_315_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___y_347_; lean_object* v___y_368_; lean_object* v___f_379_; lean_object* v___y_381_; lean_object* v___y_394_; 
v_status_312_ = lean_ctor_get(v_head_299_, 0);
v_headers_313_ = lean_ctor_get(v_head_299_, 1);
v___f_379_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__8));
if (lean_obj_tag(v_status_312_) == 4)
{
lean_object* v___x_399_; 
v___x_399_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__12);
v___y_381_ = v___x_399_;
goto v___jp_380_;
}
else
{
lean_object* v___x_400_; uint8_t v___x_401_; uint8_t v___x_402_; lean_object* v___x_403_; 
v___x_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = 0;
v___x_402_ = 32;
v___x_403_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__17);
if (lean_obj_tag(v_status_312_) == 4)
{
lean_object* v___x_404_; 
v___x_404_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__22);
v___y_394_ = v___x_404_;
goto v___jp_393_;
}
else
{
uint16_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_405_ = l_Std_Http_Status_toCode(v_status_312_);
v___x_406_ = lean_uint16_to_nat(v___x_405_);
v___x_407_ = l_Std_Http_Internal_appendNat(v___x_403_, v___x_406_);
v___x_408_ = lean_byte_array_push(v___x_407_, v___x_402_);
v___x_409_ = l_Std_Http_Status_reasonPhrase(v_status_312_);
v___x_410_ = lean_string_to_utf8(v___x_409_);
v___x_411_ = lean_byte_array_size(v___x_408_);
v___x_412_ = lean_byte_array_size(v___x_410_);
v___x_413_ = lean_byte_array_copy_slice(v___x_410_, v___x_400_, v___x_408_, v___x_411_, v___x_412_, v___x_401_);
lean_dec_ref(v___x_410_);
v___y_394_ = v___x_413_;
goto v___jp_393_;
}
}
v___jp_306_:
{
uint8_t v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; lean_object* v___x_311_; 
v___x_308_ = 13;
v___x_309_ = lean_byte_array_push(v___y_307_, v___x_308_);
v___x_310_ = 10;
v___x_311_ = lean_byte_array_push(v___x_309_, v___x_310_);
return v___x_311_;
}
v___jp_314_:
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = lean_unsigned_to_nat(204u);
v___x_319_ = lean_nat_dec_eq(v___y_317_, v___x_318_);
lean_dec(v___y_317_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = lean_box(18);
v___x_321_ = l_Std_Http_instBEqStatus_beq(v_status_312_, v___x_320_);
if (v___x_321_ == 0)
{
if (v_tunnel_305_ == 0)
{
if (!lean_is_scalar(v_size_304_))
{
lean_object* v_n_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; lean_object* v___x_336_; 
v_n_327_ = lean_ctor_get(v_size_304_, 0);
v___x_328_ = l_Std_Http_Protocol_H1_Encode_contentLengthPrefix;
v___x_329_ = lean_byte_array_size(v___y_316_);
v___x_330_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0);
v___x_331_ = lean_byte_array_copy_slice(v___x_328_, v___y_315_, v___y_316_, v___x_329_, v___x_330_, v_tunnel_305_);
v___x_332_ = l_Std_Http_Internal_appendNat(v___x_331_, v_n_327_);
v___x_333_ = 13;
v___x_334_ = lean_byte_array_push(v___x_332_, v___x_333_);
v___x_335_ = 10;
v___x_336_ = lean_byte_array_push(v___x_334_, v___x_335_);
v___y_307_ = v___x_336_;
goto v___jp_306_;
}
else
{
uint8_t v___x_322_; uint8_t v___x_323_; 
v___x_322_ = 0;
v___x_323_ = l_Std_Http_instBEqVersion_beq(v_version_300_, v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_324_ = l_Std_Http_Header_Name_transferEncoding;
v___x_325_ = l_Std_Http_Protocol_H1_Encode_chunkedCodings(v_headers_313_);
v___x_326_ = l_Std_Http_Internal_appendFieldLine(v___y_316_, v___x_324_, v___x_325_);
v___y_307_ = v___x_326_;
goto v___jp_306_;
}
else
{
v___y_307_ = v___y_316_;
goto v___jp_306_;
}
}
}
else
{
v___y_307_ = v___y_316_;
goto v___jp_306_;
}
}
else
{
v___y_307_ = v___y_316_;
goto v___jp_306_;
}
}
else
{
v___y_307_ = v___y_316_;
goto v___jp_306_;
}
}
v___jp_337_:
{
uint16_t v___x_340_; lean_object* v_code_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_340_ = l_Std_Http_Status_toCode(v_status_312_);
v_code_341_ = lean_uint16_to_nat(v___x_340_);
v___x_342_ = lean_unsigned_to_nat(100u);
v___x_343_ = lean_nat_dec_le(v___x_342_, v_code_341_);
if (v___x_343_ == 0)
{
v___y_315_ = v___y_338_;
v___y_316_ = v___y_339_;
v___y_317_ = v_code_341_;
goto v___jp_314_;
}
else
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_unsigned_to_nat(200u);
v___x_345_ = lean_nat_dec_lt(v_code_341_, v___x_344_);
if (v___x_345_ == 0)
{
v___y_315_ = v___y_338_;
v___y_316_ = v___y_339_;
v___y_317_ = v_code_341_;
goto v___jp_314_;
}
else
{
v___y_307_ = v___y_339_;
goto v___jp_306_;
}
}
}
v___jp_346_:
{
lean_object* v_tokens_348_; lean_object* v___x_349_; lean_object* v___x_350_; uint8_t v___x_351_; 
v_tokens_348_ = l_Std_Http_Protocol_H1_Encode_connectionTokens(v_headers_313_, v_keepAlive_301_, v_version_300_);
v___x_349_ = lean_array_get_size(v_tokens_348_);
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = lean_nat_dec_eq(v___x_349_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_352_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2);
v___x_353_ = lean_byte_array_size(v___y_347_);
v___x_354_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3);
v___x_355_ = lean_byte_array_copy_slice(v___x_352_, v___x_350_, v___y_347_, v___x_353_, v___x_354_, v___x_351_);
v___x_356_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__4));
v___x_357_ = lean_array_to_list(v_tokens_348_);
v___x_358_ = l_String_intercalate(v___x_356_, v___x_357_);
v___x_359_ = lean_string_to_utf8(v___x_358_);
v___x_360_ = lean_byte_array_size(v___x_355_);
v___x_361_ = lean_byte_array_size(v___x_359_);
v___x_362_ = lean_byte_array_copy_slice(v___x_359_, v___x_350_, v___x_355_, v___x_360_, v___x_361_, v___x_351_);
lean_dec_ref(v___x_359_);
v___x_363_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6);
v___x_364_ = lean_byte_array_size(v___x_362_);
v___x_365_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7);
v___x_366_ = lean_byte_array_copy_slice(v___x_363_, v___x_350_, v___x_362_, v___x_364_, v___x_365_, v___x_351_);
v___y_338_ = v___x_350_;
v___y_339_ = v___x_366_;
goto v___jp_337_;
}
else
{
lean_dec_ref(v_tokens_348_);
v___y_338_ = v___x_350_;
v___y_339_ = v___y_347_;
goto v___jp_337_;
}
}
v___jp_367_:
{
if (!lean_is_scalar(v_agentName_303_))
{
lean_object* v_val_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v___x_373_; 
v_val_369_ = lean_ctor_get(v_agentName_303_, 0);
lean_inc(v_val_369_);
lean_dec_ref_known(v_agentName_303_, 1);
v___x_370_ = l_Std_Http_Header_Name_server;
v___x_371_ = lean_unsigned_to_nat(0u);
v___x_372_ = lean_array_get_size(v_headers_313_);
v___x_373_ = lean_nat_dec_lt(v___x_371_, v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; 
v___x_374_ = l_Std_Http_Internal_appendFieldLine(v___y_368_, v___x_370_, v_val_369_);
v___y_347_ = v___x_374_;
goto v___jp_346_;
}
else
{
size_t v___x_375_; size_t v___x_376_; uint8_t v___x_377_; 
v___x_375_ = ((size_t)0ULL);
v___x_376_ = lean_usize_of_nat(v___x_372_);
v___x_377_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__0(v_headers_313_, v___x_375_, v___x_376_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; 
v___x_378_ = l_Std_Http_Internal_appendFieldLine(v___y_368_, v___x_370_, v_val_369_);
v___y_347_ = v___x_378_;
goto v___jp_346_;
}
else
{
lean_dec(v_val_369_);
v___y_347_ = v___y_368_;
goto v___jp_346_;
}
}
}
else
{
v___y_347_ = v___y_368_;
goto v___jp_346_;
}
}
v___jp_380_:
{
lean_object* v_out_382_; 
v_out_382_ = l_Std_Http_Headers_fold___redArg(v_headers_313_, v___y_381_, v___f_379_);
if (!lean_is_scalar(v_date_302_))
{
lean_object* v_val_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v_val_383_ = lean_ctor_get(v_date_302_, 0);
lean_inc(v_val_383_);
lean_dec_ref_known(v_date_302_, 1);
v___x_384_ = l_Std_Http_Header_Name_date;
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_array_get_size(v_headers_313_);
v___x_387_ = lean_nat_dec_lt(v___x_385_, v___x_386_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; 
v___x_388_ = l_Std_Http_Internal_appendFieldLine(v_out_382_, v___x_384_, v_val_383_);
v___y_368_ = v___x_388_;
goto v___jp_367_;
}
else
{
size_t v___x_389_; size_t v___x_390_; uint8_t v___x_391_; 
v___x_389_ = ((size_t)0ULL);
v___x_390_ = lean_usize_of_nat(v___x_386_);
v___x_391_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeServerHead_spec__1(v_headers_313_, v___x_389_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; 
v___x_392_ = l_Std_Http_Internal_appendFieldLine(v_out_382_, v___x_384_, v_val_383_);
v___y_368_ = v___x_392_;
goto v___jp_367_;
}
else
{
lean_dec(v_val_383_);
v___y_368_ = v_out_382_;
goto v___jp_367_;
}
}
}
else
{
v___y_368_ = v_out_382_;
goto v___jp_367_;
}
}
v___jp_393_:
{
uint8_t v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; lean_object* v___x_398_; 
v___x_395_ = 13;
v___x_396_ = lean_byte_array_push(v___y_394_, v___x_395_);
v___x_397_ = 10;
v___x_398_ = lean_byte_array_push(v___x_396_, v___x_397_);
v___y_381_ = v___x_398_;
goto v___jp_380_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeServerHead___boxed(lean_object* v_head_414_, lean_object* v_version_415_, lean_object* v_keepAlive_416_, lean_object* v_date_417_, lean_object* v_agentName_418_, lean_object* v_size_419_, lean_object* v_tunnel_420_){
_start:
{
uint8_t v_version_boxed_421_; uint8_t v_keepAlive_boxed_422_; uint8_t v_tunnel_boxed_423_; lean_object* v_res_424_; 
v_version_boxed_421_ = lean_unbox(v_version_415_);
v_keepAlive_boxed_422_ = lean_unbox(v_keepAlive_416_);
v_tunnel_boxed_423_ = lean_unbox(v_tunnel_420_);
v_res_424_ = l_Std_Http_Protocol_H1_Encode_encodeServerHead(v_head_414_, v_version_boxed_421_, v_keepAlive_boxed_422_, v_date_417_, v_agentName_418_, v_size_419_, v_tunnel_boxed_423_);
lean_dec(v_size_419_);
lean_dec_ref(v_head_414_);
return v_res_424_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_errorContent___closed__1(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_errorContent___closed__0));
v___x_427_ = lean_string_to_utf8(v___x_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorContent(lean_object* v_status_429_){
_start:
{
if (lean_obj_tag(v_status_429_) == 57)
{
lean_object* v___x_430_; 
v___x_430_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_errorContent___closed__1, &l_Std_Http_Protocol_H1_Encode_errorContent___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_errorContent___closed__1);
return v___x_430_;
}
else
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_431_ = l_Std_Http_Status_reasonPhrase(v_status_429_);
v___x_432_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_errorContent___closed__2));
v___x_433_ = lean_string_append(v___x_431_, v___x_432_);
v___x_434_ = lean_string_to_utf8(v___x_433_);
return v___x_434_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorContent___boxed(lean_object* v_status_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Std_Http_Protocol_H1_Encode_errorContent(v_status_435_);
lean_dec(v_status_435_);
return v_res_436_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_errorHead___closed__1(void){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_438_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_errorHead___closed__0));
v___x_439_ = l_Std_Http_Header_Name_contentType;
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v___x_438_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_errorHead(lean_object* v_status_441_, lean_object* v_headers_442_){
_start:
{
uint8_t v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_443_ = 1;
v___x_444_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_errorHead___closed__1, &l_Std_Http_Protocol_H1_Encode_errorHead___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_errorHead___closed__1);
v___x_445_ = lean_array_push(v_headers_442_, v___x_444_);
v___x_446_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_446_, 0, v_status_441_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*2, v___x_443_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0(uint8_t v___y_447_, lean_object* v_out_448_, lean_object* v_name_449_, lean_object* v_value_450_){
_start:
{
lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_451_ = l_Std_Http_Header_Name_connection;
v___x_452_ = lean_string_dec_eq(v_name_449_, v___x_451_);
if (v___x_452_ == 0)
{
if (v___y_447_ == 0)
{
lean_object* v___x_453_; 
v___x_453_ = l_Std_Http_Internal_appendFieldLine(v_out_448_, v_name_449_, v_value_450_);
return v___x_453_;
}
else
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = l_Std_Http_Header_Name_contentLength;
v___x_455_ = lean_string_dec_eq(v_name_449_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_456_ = l_Std_Http_Header_Name_transferEncoding;
v___x_457_ = lean_string_dec_eq(v_name_449_, v___x_456_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; 
v___x_458_ = l_Std_Http_Internal_appendFieldLine(v_out_448_, v_name_449_, v_value_450_);
return v___x_458_;
}
else
{
lean_dec_ref(v_value_450_);
return v_out_448_;
}
}
else
{
lean_dec_ref(v_value_450_);
return v_out_448_;
}
}
}
else
{
lean_dec_ref(v_value_450_);
return v_out_448_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0___boxed(lean_object* v___y_459_, lean_object* v_out_460_, lean_object* v_name_461_, lean_object* v_value_462_){
_start:
{
uint8_t v___y_2317__boxed_463_; lean_object* v_res_464_; 
v___y_2317__boxed_463_ = lean_unbox(v___y_459_);
v_res_464_ = l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0(v___y_2317__boxed_463_, v_out_460_, v_name_461_, v_value_462_);
lean_dec_ref(v_name_461_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1(lean_object* v_as_465_, size_t v_i_466_, size_t v_stop_467_){
_start:
{
uint8_t v___x_468_; 
v___x_468_ = lean_usize_dec_eq(v_i_466_, v_stop_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v_fst_470_; uint8_t v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_469_ = lean_array_uget_borrowed(v_as_465_, v_i_466_);
v_fst_470_ = lean_ctor_get(v___x_469_, 0);
v___x_471_ = 1;
v___x_472_ = l_Std_Http_Header_Name_contentLength;
v___x_473_ = lean_string_dec_eq(v_fst_470_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = l_Std_Http_Header_Name_transferEncoding;
v___x_475_ = lean_string_dec_eq(v_fst_470_, v___x_474_);
if (v___x_475_ == 0)
{
size_t v___x_476_; size_t v___x_477_; 
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_add(v_i_466_, v___x_476_);
v_i_466_ = v___x_477_;
goto _start;
}
else
{
return v___x_471_;
}
}
else
{
return v___x_471_;
}
}
else
{
uint8_t v___x_479_; 
v___x_479_ = 0;
return v___x_479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1___boxed(lean_object* v_as_480_, lean_object* v_i_481_, lean_object* v_stop_482_){
_start:
{
size_t v_i_boxed_483_; size_t v_stop_boxed_484_; uint8_t v_res_485_; lean_object* v_r_486_; 
v_i_boxed_483_ = lean_unbox_usize(v_i_481_);
lean_dec(v_i_481_);
v_stop_boxed_484_ = lean_unbox_usize(v_stop_482_);
lean_dec(v_stop_482_);
v_res_485_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1(v_as_480_, v_i_boxed_483_, v_stop_boxed_484_);
lean_dec_ref(v_as_480_);
v_r_486_ = lean_box(v_res_485_);
return v_r_486_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0(lean_object* v_as_487_, size_t v_i_488_, size_t v_stop_489_){
_start:
{
uint8_t v___x_490_; 
v___x_490_ = lean_usize_dec_eq(v_i_488_, v_stop_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; lean_object* v_fst_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_491_ = lean_array_uget_borrowed(v_as_487_, v_i_488_);
v_fst_492_ = lean_ctor_get(v___x_491_, 0);
v___x_493_ = l_Std_Http_Header_Name_userAgent;
v___x_494_ = lean_string_dec_eq(v_fst_492_, v___x_493_);
if (v___x_494_ == 0)
{
size_t v___x_495_; size_t v___x_496_; 
v___x_495_ = ((size_t)1ULL);
v___x_496_ = lean_usize_add(v_i_488_, v___x_495_);
v_i_488_ = v___x_496_;
goto _start;
}
else
{
return v___x_494_;
}
}
else
{
uint8_t v___x_498_; 
v___x_498_ = 0;
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0___boxed(lean_object* v_as_499_, lean_object* v_i_500_, lean_object* v_stop_501_){
_start:
{
size_t v_i_boxed_502_; size_t v_stop_boxed_503_; uint8_t v_res_504_; lean_object* v_r_505_; 
v_i_boxed_502_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_stop_boxed_503_ = lean_unbox_usize(v_stop_501_);
lean_dec(v_stop_501_);
v_res_504_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0(v_as_499_, v_i_boxed_502_, v_stop_boxed_503_);
lean_dec_ref(v_as_499_);
v_r_505_ = lean_box(v_res_504_);
return v_r_505_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__0));
v___x_508_ = lean_string_to_utf8(v___x_507_);
return v___x_508_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2(void){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1);
v___x_510_ = lean_byte_array_size(v___x_509_);
return v___x_510_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4(void){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__3));
v___x_513_ = lean_string_to_utf8(v___x_512_);
return v___x_513_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5(void){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4);
v___x_515_ = lean_byte_array_size(v___x_514_);
return v___x_515_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7(void){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_517_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__6));
v___x_518_ = lean_string_to_utf8(v___x_517_);
return v___x_518_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8(void){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7);
v___x_520_ = lean_byte_array_size(v___x_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead(lean_object* v_head_570_, uint8_t v_keepAlive_571_, lean_object* v_agentName_572_, lean_object* v_size_573_){
_start:
{
uint8_t v___y_575_; uint8_t v___y_576_; lean_object* v___y_577_; uint8_t v_method_580_; uint8_t v_version_581_; lean_object* v_uri_582_; lean_object* v_headers_583_; uint8_t v___y_585_; uint8_t v___y_586_; uint8_t v___y_587_; lean_object* v___y_588_; uint8_t v___y_603_; uint8_t v___y_604_; uint8_t v___y_605_; lean_object* v___y_606_; uint8_t v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; uint8_t v___y_646_; lean_object* v___y_647_; uint8_t v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v___y_683_; uint8_t v___y_684_; uint8_t v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_693_; lean_object* v___y_694_; uint8_t v___y_695_; lean_object* v___y_696_; uint8_t v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; uint8_t v___y_702_; lean_object* v___y_712_; lean_object* v___y_713_; uint8_t v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; uint8_t v___y_717_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; uint8_t v___y_733_; lean_object* v___y_734_; uint8_t v___y_735_; lean_object* v_port_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_751_; uint8_t v___y_752_; uint8_t v___y_753_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; uint8_t v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; uint8_t v___y_843_; lean_object* v___x_889_; lean_object* v___x_890_; uint8_t v___x_891_; 
v_method_580_ = lean_ctor_get_uint8(v_head_570_, sizeof(void*)*2);
v_version_581_ = lean_ctor_get_uint8(v_head_570_, sizeof(void*)*2 + 1);
v_uri_582_ = lean_ctor_get(v_head_570_, 0);
lean_inc(v_uri_582_);
v_headers_583_ = lean_ctor_get(v_head_570_, 1);
lean_inc_ref(v_headers_583_);
v___x_889_ = lean_unsigned_to_nat(0u);
v___x_890_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__56));
v___x_891_ = l_Std_Http_Body_instBEqLength_beq(v_size_573_, v___x_890_);
if (v___x_891_ == 0)
{
lean_dec_ref(v_head_570_);
goto v___jp_887_;
}
else
{
uint8_t v___x_892_; 
v___x_892_ = l_Std_Http_Method_anticipatesContent(v_method_580_);
if (v___x_892_ == 0)
{
uint8_t v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; uint8_t v___x_896_; 
v___x_893_ = 0;
v___x_894_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_893_, v_head_570_);
lean_dec_ref(v_head_570_);
v___x_895_ = lean_array_get_size(v___x_894_);
v___x_896_ = lean_nat_dec_lt(v___x_889_, v___x_895_);
if (v___x_896_ == 0)
{
lean_dec_ref(v___x_894_);
v___y_843_ = v___x_892_;
goto v___jp_842_;
}
else
{
size_t v___x_897_; size_t v___x_898_; uint8_t v___x_899_; 
v___x_897_ = ((size_t)0ULL);
v___x_898_ = lean_usize_of_nat(v___x_895_);
v___x_899_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__1(v___x_894_, v___x_897_, v___x_898_);
lean_dec_ref(v___x_894_);
if (v___x_899_ == 0)
{
v___y_843_ = v___x_892_;
goto v___jp_842_;
}
else
{
goto v___jp_887_;
}
}
}
else
{
lean_dec_ref(v_head_570_);
goto v___jp_887_;
}
}
v___jp_574_:
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_byte_array_push(v___y_577_, v___y_576_);
v___x_579_ = lean_byte_array_push(v___x_578_, v___y_575_);
return v___x_579_;
}
v___jp_584_:
{
if (v___y_586_ == 0)
{
lean_dec_ref(v_headers_583_);
v___y_575_ = v___y_585_;
v___y_576_ = v___y_587_;
v___y_577_ = v___y_588_;
goto v___jp_574_;
}
else
{
if (!lean_is_scalar(v_size_573_))
{
lean_object* v_n_592_; uint8_t v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
lean_dec_ref(v_headers_583_);
v_n_592_ = lean_ctor_get(v_size_573_, 0);
v___x_593_ = 0;
v___x_594_ = l_Std_Http_Protocol_H1_Encode_contentLengthPrefix;
v___x_595_ = lean_unsigned_to_nat(0u);
v___x_596_ = lean_byte_array_size(v___y_588_);
v___x_597_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__0);
v___x_598_ = lean_byte_array_copy_slice(v___x_594_, v___x_595_, v___y_588_, v___x_596_, v___x_597_, v___x_593_);
v___x_599_ = l_Std_Http_Internal_appendNat(v___x_598_, v_n_592_);
v___x_600_ = lean_byte_array_push(v___x_599_, v___y_587_);
v___x_601_ = lean_byte_array_push(v___x_600_, v___y_585_);
v___y_575_ = v___y_585_;
v___y_576_ = v___y_587_;
v___y_577_ = v___x_601_;
goto v___jp_574_;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = l_Std_Http_Header_Name_transferEncoding;
v___x_590_ = l_Std_Http_Protocol_H1_Encode_chunkedCodings(v_headers_583_);
lean_dec_ref(v_headers_583_);
v___x_591_ = l_Std_Http_Internal_appendFieldLine(v___y_588_, v___x_589_, v___x_590_);
v___y_575_ = v___y_585_;
v___y_576_ = v___y_587_;
v___y_577_ = v___x_591_;
goto v___jp_574_;
}
}
}
v___jp_602_:
{
lean_object* v_tokens_607_; lean_object* v___x_608_; lean_object* v___x_609_; uint8_t v___x_610_; 
v_tokens_607_ = l_Std_Http_Protocol_H1_Encode_connectionTokens(v_headers_583_, v_keepAlive_571_, v_version_581_);
v___x_608_ = lean_array_get_size(v_tokens_607_);
v___x_609_ = lean_unsigned_to_nat(0u);
v___x_610_ = lean_nat_dec_eq(v___x_608_, v___x_609_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_611_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__2);
v___x_612_ = lean_byte_array_size(v___y_606_);
v___x_613_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__3);
v___x_614_ = lean_byte_array_copy_slice(v___x_611_, v___x_609_, v___y_606_, v___x_612_, v___x_613_, v___x_610_);
v___x_615_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__4));
v___x_616_ = lean_array_to_list(v_tokens_607_);
v___x_617_ = l_String_intercalate(v___x_615_, v___x_616_);
v___x_618_ = lean_string_to_utf8(v___x_617_);
v___x_619_ = lean_byte_array_size(v___x_614_);
v___x_620_ = lean_byte_array_size(v___x_618_);
v___x_621_ = lean_byte_array_copy_slice(v___x_618_, v___x_609_, v___x_614_, v___x_619_, v___x_620_, v___x_610_);
lean_dec_ref(v___x_618_);
v___x_622_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__6);
v___x_623_ = lean_byte_array_size(v___x_621_);
v___x_624_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__7);
v___x_625_ = lean_byte_array_copy_slice(v___x_622_, v___x_609_, v___x_621_, v___x_623_, v___x_624_, v___x_610_);
v___y_585_ = v___y_603_;
v___y_586_ = v___y_604_;
v___y_587_ = v___y_605_;
v___y_588_ = v___x_625_;
goto v___jp_584_;
}
else
{
lean_dec_ref(v_tokens_607_);
v___y_585_ = v___y_603_;
v___y_586_ = v___y_604_;
v___y_587_ = v___y_605_;
v___y_588_ = v___y_606_;
goto v___jp_584_;
}
}
v___jp_626_:
{
uint8_t v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; lean_object* v_out_633_; lean_object* v_out_634_; 
v___x_630_ = 13;
v___x_631_ = lean_byte_array_push(v___y_629_, v___x_630_);
v___x_632_ = 10;
v_out_633_ = lean_byte_array_push(v___x_631_, v___x_632_);
v_out_634_ = l_Std_Http_Headers_fold___redArg(v_headers_583_, v_out_633_, v___y_628_);
if (!lean_is_scalar(v_agentName_572_))
{
lean_object* v_val_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
v_val_635_ = lean_ctor_get(v_agentName_572_, 0);
lean_inc(v_val_635_);
lean_dec_ref_known(v_agentName_572_, 1);
v___x_636_ = l_Std_Http_Header_Name_userAgent;
v___x_637_ = lean_unsigned_to_nat(0u);
v___x_638_ = lean_array_get_size(v_headers_583_);
v___x_639_ = lean_nat_dec_lt(v___x_637_, v___x_638_);
if (v___x_639_ == 0)
{
lean_object* v___x_640_; 
v___x_640_ = l_Std_Http_Internal_appendFieldLine(v_out_634_, v___x_636_, v_val_635_);
v___y_603_ = v___x_632_;
v___y_604_ = v___y_627_;
v___y_605_ = v___x_630_;
v___y_606_ = v___x_640_;
goto v___jp_602_;
}
else
{
size_t v___x_641_; size_t v___x_642_; uint8_t v___x_643_; 
v___x_641_ = ((size_t)0ULL);
v___x_642_ = lean_usize_of_nat(v___x_638_);
v___x_643_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Encode_encodeClientHead_spec__0(v_headers_583_, v___x_641_, v___x_642_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_Http_Internal_appendFieldLine(v_out_634_, v___x_636_, v_val_635_);
v___y_603_ = v___x_632_;
v___y_604_ = v___y_627_;
v___y_605_ = v___x_630_;
v___y_606_ = v___x_644_;
goto v___jp_602_;
}
else
{
lean_dec(v_val_635_);
v___y_603_ = v___x_632_;
v___y_604_ = v___y_627_;
v___y_605_ = v___x_630_;
v___y_606_ = v_out_634_;
goto v___jp_602_;
}
}
}
else
{
v___y_603_ = v___x_632_;
v___y_604_ = v___y_627_;
v___y_605_ = v___x_630_;
v___y_606_ = v_out_634_;
goto v___jp_602_;
}
}
v___jp_645_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; lean_object* v___x_657_; 
v___x_652_ = lean_string_to_utf8(v___y_651_);
v___x_653_ = lean_byte_array_size(v___y_649_);
v___x_654_ = lean_byte_array_size(v___x_652_);
v___x_655_ = lean_byte_array_copy_slice(v___x_652_, v___y_647_, v___y_649_, v___x_653_, v___x_654_, v___y_646_);
lean_dec_ref(v___x_652_);
v___x_656_ = 32;
v___x_657_ = lean_byte_array_push(v___x_655_, v___x_656_);
switch(v_version_581_)
{
case 0:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; lean_object* v___x_663_; 
v___x_658_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__1);
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_byte_array_size(v___x_657_);
v___x_661_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__2);
v___x_662_ = 0;
v___x_663_ = lean_byte_array_copy_slice(v___x_658_, v___x_659_, v___x_657_, v___x_660_, v___x_661_, v___x_662_);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___x_663_;
goto v___jp_626_;
}
case 1:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; lean_object* v___x_669_; 
v___x_664_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__14);
v___x_665_ = lean_unsigned_to_nat(0u);
v___x_666_ = lean_byte_array_size(v___x_657_);
v___x_667_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__15);
v___x_668_ = 0;
v___x_669_ = lean_byte_array_copy_slice(v___x_664_, v___x_665_, v___x_657_, v___x_666_, v___x_667_, v___x_668_);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___x_669_;
goto v___jp_626_;
}
case 2:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___x_674_; lean_object* v___x_675_; 
v___x_670_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__4);
v___x_671_ = lean_unsigned_to_nat(0u);
v___x_672_ = lean_byte_array_size(v___x_657_);
v___x_673_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__5);
v___x_674_ = 0;
v___x_675_ = lean_byte_array_copy_slice(v___x_670_, v___x_671_, v___x_657_, v___x_672_, v___x_673_, v___x_674_);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___x_675_;
goto v___jp_626_;
}
case 3:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; lean_object* v___x_681_; 
v___x_676_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__7);
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_byte_array_size(v___x_657_);
v___x_679_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8, &l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8_once, _init_l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__8);
v___x_680_ = 0;
v___x_681_ = lean_byte_array_copy_slice(v___x_676_, v___x_677_, v___x_657_, v___x_678_, v___x_679_, v___x_680_);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___x_681_;
goto v___jp_626_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_682_:
{
lean_object* v_queryStr_690_; lean_object* v___x_691_; 
v_queryStr_690_ = l_Std_Http_URI_Query_formatOption(v___y_686_);
v___x_691_ = lean_string_append(v___y_689_, v_queryStr_690_);
lean_dec_ref(v_queryStr_690_);
v___y_646_ = v___y_684_;
v___y_647_ = v___y_683_;
v___y_648_ = v___y_685_;
v___y_649_ = v___y_687_;
v___y_650_ = v___y_688_;
v___y_651_ = v___x_691_;
goto v___jp_645_;
}
v___jp_692_:
{
uint8_t v___x_703_; lean_object* v_pathPart_704_; lean_object* v_queryPart_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_703_ = 1;
v_pathPart_704_ = l_Std_Http_URI_Path_render(v___y_701_, v___y_702_, v___x_703_);
v_queryPart_705_ = l_Std_Http_URI_Query_formatOption(v___y_693_);
v___x_706_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9));
v___x_707_ = lean_string_append(v___y_696_, v___x_706_);
v___x_708_ = lean_string_append(v___x_707_, v___y_700_);
lean_dec_ref(v___y_700_);
v___x_709_ = lean_string_append(v___x_708_, v_pathPart_704_);
lean_dec_ref(v_pathPart_704_);
v___x_710_ = lean_string_append(v___x_709_, v_queryPart_705_);
lean_dec_ref(v_queryPart_705_);
v___y_646_ = v___y_695_;
v___y_647_ = v___y_694_;
v___y_648_ = v___y_697_;
v___y_649_ = v___y_698_;
v___y_650_ = v___y_699_;
v___y_651_ = v___x_710_;
goto v___jp_645_;
}
v___jp_711_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
lean_dec(v___y_719_);
v___x_725_ = lean_string_append(v___y_720_, v___y_722_);
lean_dec_ref(v___y_722_);
v___x_726_ = lean_string_append(v___x_725_, v___y_724_);
lean_dec_ref(v___y_724_);
lean_inc_ref(v___y_716_);
v___x_727_ = lean_string_append(v___y_716_, v___x_726_);
lean_dec_ref(v___x_726_);
v___x_728_ = 1;
v___y_693_ = v___y_712_;
v___y_694_ = v___y_713_;
v___y_695_ = v___y_714_;
v___y_696_ = v___y_715_;
v___y_697_ = v___y_717_;
v___y_698_ = v___y_718_;
v___y_699_ = v___y_721_;
v___y_700_ = v___x_727_;
v___y_701_ = v___y_723_;
v___y_702_ = v___x_728_;
goto v___jp_692_;
}
v___jp_729_:
{
if (!lean_is_scalar(v_port_736_))
{
uint16_t v_port_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_port_745_ = lean_ctor_get_uint16(v_port_736_, 0);
lean_dec_ref_known(v_port_736_, 0);
v___x_746_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9));
v___x_747_ = lean_uint16_to_nat(v_port_745_);
v___x_748_ = l_Nat_reprFast(v___x_747_);
v___x_749_ = lean_string_append(v___x_746_, v___x_748_);
lean_dec_ref(v___x_748_);
v___y_712_ = v___y_730_;
v___y_713_ = v___y_734_;
v___y_714_ = v___y_733_;
v___y_715_ = v___y_732_;
v___y_716_ = v___y_731_;
v___y_717_ = v___y_735_;
v___y_718_ = v___y_739_;
v___y_719_ = v___y_738_;
v___y_720_ = v___y_737_;
v___y_721_ = v___y_740_;
v___y_722_ = v___y_742_;
v___y_723_ = v___y_741_;
v___y_724_ = v___x_749_;
goto v___jp_711_;
}
else
switch(lean_unbox(v_port_736_))
{
case 0:
{
lean_object* v___x_743_; 
v___x_743_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10));
v___y_712_ = v___y_730_;
v___y_713_ = v___y_734_;
v___y_714_ = v___y_733_;
v___y_715_ = v___y_732_;
v___y_716_ = v___y_731_;
v___y_717_ = v___y_735_;
v___y_718_ = v___y_739_;
v___y_719_ = v___y_738_;
v___y_720_ = v___y_737_;
v___y_721_ = v___y_740_;
v___y_722_ = v___y_742_;
v___y_723_ = v___y_741_;
v___y_724_ = v___x_743_;
goto v___jp_711_;
}
case 1:
{
lean_object* v___x_744_; 
v___x_744_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9));
v___y_712_ = v___y_730_;
v___y_713_ = v___y_734_;
v___y_714_ = v___y_733_;
v___y_715_ = v___y_732_;
v___y_716_ = v___y_731_;
v___y_717_ = v___y_735_;
v___y_718_ = v___y_739_;
v___y_719_ = v___y_738_;
v___y_720_ = v___y_737_;
v___y_721_ = v___y_740_;
v___y_722_ = v___y_742_;
v___y_723_ = v___y_741_;
v___y_724_ = v___x_744_;
goto v___jp_711_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_750_:
{
if (!lean_is_scalar(v___y_754_))
{
uint16_t v_port_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v_port_760_ = lean_ctor_get_uint16(v___y_754_, 0);
lean_dec_ref_known(v___y_754_, 0);
v___x_761_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9));
v___x_762_ = lean_uint16_to_nat(v_port_760_);
v___x_763_ = l_Nat_reprFast(v___x_762_);
v___x_764_ = lean_string_append(v___x_761_, v___x_763_);
lean_dec_ref(v___x_763_);
v___x_765_ = lean_string_append(v___y_757_, v___x_764_);
lean_dec_ref(v___x_764_);
v___y_646_ = v___y_752_;
v___y_647_ = v___y_751_;
v___y_648_ = v___y_753_;
v___y_649_ = v___y_755_;
v___y_650_ = v___y_756_;
v___y_651_ = v___x_765_;
goto v___jp_645_;
}
else
switch(lean_unbox(v___y_754_))
{
case 0:
{
v___y_646_ = v___y_752_;
v___y_647_ = v___y_751_;
v___y_648_ = v___y_753_;
v___y_649_ = v___y_755_;
v___y_650_ = v___y_756_;
v___y_651_ = v___y_757_;
goto v___jp_645_;
}
case 1:
{
lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_758_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__9));
v___x_759_ = lean_string_append(v___y_757_, v___x_758_);
v___y_646_ = v___y_752_;
v___y_647_ = v___y_751_;
v___y_648_ = v___y_753_;
v___y_649_ = v___y_755_;
v___y_650_ = v___y_756_;
v___y_651_ = v___x_759_;
goto v___jp_645_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_766_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; lean_object* v___x_776_; uint8_t v___x_777_; lean_object* v___x_778_; 
lean_inc_ref(v___y_770_);
v___x_771_ = lean_string_to_utf8(v___y_770_);
v___x_772_ = lean_unsigned_to_nat(0u);
v___x_773_ = lean_byte_array_size(v___y_769_);
v___x_774_ = lean_byte_array_size(v___x_771_);
v___x_775_ = 0;
lean_inc_ref(v___y_769_);
v___x_776_ = lean_byte_array_copy_slice(v___x_771_, v___x_772_, v___y_769_, v___x_773_, v___x_774_, v___x_775_);
lean_dec_ref(v___x_771_);
v___x_777_ = 32;
v___x_778_ = lean_byte_array_push(v___x_776_, v___x_777_);
switch(lean_obj_tag(v_uri_582_))
{
case 0:
{
lean_object* v_path_779_; lean_object* v_query_780_; uint8_t v___x_781_; lean_object* v_pathStr_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v_path_779_ = lean_ctor_get(v_uri_582_, 0);
lean_inc_ref(v_path_779_);
v_query_780_ = lean_ctor_get(v_uri_582_, 1);
lean_inc(v_query_780_);
lean_dec_ref_known(v_uri_582_, 2);
v___x_781_ = 1;
v_pathStr_782_ = l_Std_Http_URI_Path_render(v_path_779_, v___x_781_, v___x_781_);
v___x_783_ = lean_string_utf8_byte_size(v_pathStr_782_);
v___x_784_ = lean_nat_dec_eq(v___x_783_, v___x_772_);
if (v___x_784_ == 0)
{
v___y_683_ = v___x_772_;
v___y_684_ = v___x_775_;
v___y_685_ = v___y_767_;
v___y_686_ = v_query_780_;
v___y_687_ = v___x_778_;
v___y_688_ = v___y_768_;
v___y_689_ = v_pathStr_782_;
goto v___jp_682_;
}
else
{
lean_object* v___x_785_; 
lean_dec_ref(v_pathStr_782_);
v___x_785_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__11));
v___y_683_ = v___x_772_;
v___y_684_ = v___x_775_;
v___y_685_ = v___y_767_;
v___y_686_ = v_query_780_;
v___y_687_ = v___x_778_;
v___y_688_ = v___y_768_;
v___y_689_ = v___x_785_;
goto v___jp_682_;
}
}
case 1:
{
lean_object* v_uri_786_; lean_object* v_authority_787_; 
v_uri_786_ = lean_ctor_get(v_uri_582_, 0);
lean_inc_ref(v_uri_786_);
lean_dec_ref_known(v_uri_582_, 1);
v_authority_787_ = lean_ctor_get(v_uri_786_, 1);
lean_inc(v_authority_787_);
if (!lean_is_scalar(v_authority_787_))
{
lean_object* v_val_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_824_; 
v_val_792_ = lean_ctor_get(v_authority_787_, 0);
v_isSharedCheck_824_ = !lean_is_exclusive(v_authority_787_);
if (v_isSharedCheck_824_ == 0)
{
v___x_794_ = v_authority_787_;
v_isShared_795_ = v_isSharedCheck_824_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_val_792_);
lean_dec(v_authority_787_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_824_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v_scheme_796_; lean_object* v_path_797_; lean_object* v_query_798_; lean_object* v_host_799_; lean_object* v_port_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_822_; 
v_scheme_796_ = lean_ctor_get(v_uri_786_, 0);
lean_inc_ref(v_scheme_796_);
v_path_797_ = lean_ctor_get(v_uri_786_, 2);
lean_inc_ref(v_path_797_);
v_query_798_ = lean_ctor_get(v_uri_786_, 3);
lean_inc(v_query_798_);
lean_dec_ref(v_uri_786_);
v_host_799_ = lean_ctor_get(v_val_792_, 1);
v_port_800_ = lean_ctor_get(v_val_792_, 2);
v_isSharedCheck_822_ = !lean_is_exclusive(v_val_792_);
if (v_isSharedCheck_822_ == 0)
{
lean_object* v_unused_823_; 
v_unused_823_ = lean_ctor_get(v_val_792_, 0);
lean_dec(v_unused_823_);
v___x_802_ = v_val_792_;
v_isShared_803_ = v_isSharedCheck_822_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_port_800_);
lean_inc(v_host_799_);
lean_dec(v_val_792_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_822_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_804_; lean_object* v___x_806_; 
v___x_804_ = lean_box(0);
lean_inc(v_port_800_);
lean_inc(v_host_799_);
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 0, v___x_804_);
v___x_806_ = v___x_802_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_804_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v_host_799_);
lean_ctor_set(v_reuseFailAlloc_821_, 2, v_port_800_);
v___x_806_ = v_reuseFailAlloc_821_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
lean_object* v___x_808_; 
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 0, v___x_806_);
v___x_808_ = v___x_794_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_806_);
v___x_808_ = v_reuseFailAlloc_820_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__12));
v___x_810_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10));
switch(lean_obj_tag(v_host_799_))
{
case 0:
{
lean_object* v_name_811_; 
v_name_811_ = lean_ctor_get(v_host_799_, 0);
lean_inc_ref(v_name_811_);
lean_dec_ref_known(v_host_799_, 1);
v___y_730_ = v_query_798_;
v___y_731_ = v___x_809_;
v___y_732_ = v_scheme_796_;
v___y_733_ = v___x_775_;
v___y_734_ = v___x_772_;
v___y_735_ = v___y_767_;
v_port_736_ = v_port_800_;
v___y_737_ = v___x_810_;
v___y_738_ = v___x_808_;
v___y_739_ = v___x_778_;
v___y_740_ = v___y_768_;
v___y_741_ = v_path_797_;
v___y_742_ = v_name_811_;
goto v___jp_729_;
}
case 1:
{
lean_object* v_ipv4_812_; lean_object* v___x_813_; 
v_ipv4_812_ = lean_ctor_get(v_host_799_, 0);
lean_inc_ref(v_ipv4_812_);
lean_dec_ref_known(v_host_799_, 1);
v___x_813_ = lean_uv_ntop_v4(v_ipv4_812_);
lean_dec_ref(v_ipv4_812_);
v___y_730_ = v_query_798_;
v___y_731_ = v___x_809_;
v___y_732_ = v_scheme_796_;
v___y_733_ = v___x_775_;
v___y_734_ = v___x_772_;
v___y_735_ = v___y_767_;
v_port_736_ = v_port_800_;
v___y_737_ = v___x_810_;
v___y_738_ = v___x_808_;
v___y_739_ = v___x_778_;
v___y_740_ = v___y_768_;
v___y_741_ = v_path_797_;
v___y_742_ = v___x_813_;
goto v___jp_729_;
}
case 2:
{
lean_object* v_ipv6_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v_ipv6_814_ = lean_ctor_get(v_host_799_, 0);
lean_inc_ref(v_ipv6_814_);
lean_dec_ref_known(v_host_799_, 1);
v___x_815_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__13));
v___x_816_ = lean_uv_ntop_v6(v_ipv6_814_);
lean_dec_ref(v_ipv6_814_);
v___x_817_ = lean_string_append(v___x_815_, v___x_816_);
lean_dec_ref(v___x_816_);
v___x_818_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__14));
v___x_819_ = lean_string_append(v___x_817_, v___x_818_);
v___y_730_ = v_query_798_;
v___y_731_ = v___x_809_;
v___y_732_ = v_scheme_796_;
v___y_733_ = v___x_775_;
v___y_734_ = v___x_772_;
v___y_735_ = v___y_767_;
v_port_736_ = v_port_800_;
v___y_737_ = v___x_810_;
v___y_738_ = v___x_808_;
v___y_739_ = v___x_778_;
v___y_740_ = v___y_768_;
v___y_741_ = v_path_797_;
v___y_742_ = v___x_819_;
goto v___jp_729_;
}
case 3:
{
v___y_730_ = v_query_798_;
v___y_731_ = v___x_809_;
v___y_732_ = v_scheme_796_;
v___y_733_ = v___x_775_;
v___y_734_ = v___x_772_;
v___y_735_ = v___y_767_;
v_port_736_ = v_port_800_;
v___y_737_ = v___x_810_;
v___y_738_ = v___x_808_;
v___y_739_ = v___x_778_;
v___y_740_ = v___y_768_;
v___y_741_ = v_path_797_;
v___y_742_ = v___x_810_;
goto v___jp_729_;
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
lean_object* v_scheme_788_; lean_object* v_path_789_; lean_object* v_query_790_; lean_object* v___x_791_; 
v_scheme_788_ = lean_ctor_get(v_uri_786_, 0);
lean_inc_ref(v_scheme_788_);
v_path_789_ = lean_ctor_get(v_uri_786_, 2);
lean_inc_ref(v_path_789_);
v_query_790_ = lean_ctor_get(v_uri_786_, 3);
lean_inc(v_query_790_);
lean_dec_ref(v_uri_786_);
v___x_791_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10));
v___y_693_ = v_query_790_;
v___y_694_ = v___x_772_;
v___y_695_ = v___x_775_;
v___y_696_ = v_scheme_788_;
v___y_697_ = v___y_767_;
v___y_698_ = v___x_778_;
v___y_699_ = v___y_768_;
v___y_700_ = v___x_791_;
v___y_701_ = v_path_789_;
v___y_702_ = v___x_775_;
goto v___jp_692_;
}
}
case 2:
{
lean_object* v_authority_825_; lean_object* v_host_826_; 
v_authority_825_ = lean_ctor_get(v_uri_582_, 0);
lean_inc_ref(v_authority_825_);
lean_dec_ref_known(v_uri_582_, 1);
v_host_826_ = lean_ctor_get(v_authority_825_, 1);
switch(lean_obj_tag(v_host_826_))
{
case 0:
{
lean_object* v_port_827_; lean_object* v_name_828_; 
lean_inc_ref(v_host_826_);
v_port_827_ = lean_ctor_get(v_authority_825_, 2);
lean_inc(v_port_827_);
lean_dec_ref(v_authority_825_);
v_name_828_ = lean_ctor_get(v_host_826_, 0);
lean_inc_ref(v_name_828_);
lean_dec_ref_known(v_host_826_, 1);
v___y_751_ = v___x_772_;
v___y_752_ = v___x_775_;
v___y_753_ = v___y_767_;
v___y_754_ = v_port_827_;
v___y_755_ = v___x_778_;
v___y_756_ = v___y_768_;
v___y_757_ = v_name_828_;
goto v___jp_750_;
}
case 1:
{
lean_object* v_port_829_; lean_object* v_ipv4_830_; lean_object* v___x_831_; 
lean_inc_ref(v_host_826_);
v_port_829_ = lean_ctor_get(v_authority_825_, 2);
lean_inc(v_port_829_);
lean_dec_ref(v_authority_825_);
v_ipv4_830_ = lean_ctor_get(v_host_826_, 0);
lean_inc_ref(v_ipv4_830_);
lean_dec_ref_known(v_host_826_, 1);
v___x_831_ = lean_uv_ntop_v4(v_ipv4_830_);
lean_dec_ref(v_ipv4_830_);
v___y_751_ = v___x_772_;
v___y_752_ = v___x_775_;
v___y_753_ = v___y_767_;
v___y_754_ = v_port_829_;
v___y_755_ = v___x_778_;
v___y_756_ = v___y_768_;
v___y_757_ = v___x_831_;
goto v___jp_750_;
}
case 2:
{
lean_object* v_port_832_; lean_object* v_ipv6_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
lean_inc_ref(v_host_826_);
v_port_832_ = lean_ctor_get(v_authority_825_, 2);
lean_inc(v_port_832_);
lean_dec_ref(v_authority_825_);
v_ipv6_833_ = lean_ctor_get(v_host_826_, 0);
lean_inc_ref(v_ipv6_833_);
lean_dec_ref_known(v_host_826_, 1);
v___x_834_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__13));
v___x_835_ = lean_uv_ntop_v6(v_ipv6_833_);
lean_dec_ref(v_ipv6_833_);
v___x_836_ = lean_string_append(v___x_834_, v___x_835_);
lean_dec_ref(v___x_835_);
v___x_837_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__14));
v___x_838_ = lean_string_append(v___x_836_, v___x_837_);
v___y_751_ = v___x_772_;
v___y_752_ = v___x_775_;
v___y_753_ = v___y_767_;
v___y_754_ = v_port_832_;
v___y_755_ = v___x_778_;
v___y_756_ = v___y_768_;
v___y_757_ = v___x_838_;
goto v___jp_750_;
}
case 3:
{
lean_object* v_port_839_; lean_object* v___x_840_; 
v_port_839_ = lean_ctor_get(v_authority_825_, 2);
lean_inc(v_port_839_);
lean_dec_ref(v_authority_825_);
v___x_840_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__10));
v___y_751_ = v___x_772_;
v___y_752_ = v___x_775_;
v___y_753_ = v___y_767_;
v___y_754_ = v_port_839_;
v___y_755_ = v___x_778_;
v___y_756_ = v___y_768_;
v___y_757_ = v___x_840_;
goto v___jp_750_;
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
lean_object* v___x_841_; 
v___x_841_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__15));
v___y_646_ = v___x_775_;
v___y_647_ = v___x_772_;
v___y_648_ = v___y_767_;
v___y_649_ = v___x_778_;
v___y_650_ = v___y_768_;
v___y_651_ = v___x_841_;
goto v___jp_645_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_842_:
{
lean_object* v___x_844_; lean_object* v___f_845_; lean_object* v___x_846_; 
v___x_844_ = lean_box(v___y_843_);
v___f_845_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___lam__0___boxed), 4, 1);
lean_closure_set(v___f_845_, 0, v___x_844_);
v___x_846_ = lean_obj_once(&l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9, &l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9_once, _init_l_Std_Http_Protocol_H1_Encode_encodeServerHead___closed__9);
switch(v_method_580_)
{
case 0:
{
lean_object* v___x_847_; 
v___x_847_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__16));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_847_;
goto v___jp_766_;
}
case 1:
{
lean_object* v___x_848_; 
v___x_848_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__17));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_848_;
goto v___jp_766_;
}
case 2:
{
lean_object* v___x_849_; 
v___x_849_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__18));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_849_;
goto v___jp_766_;
}
case 3:
{
lean_object* v___x_850_; 
v___x_850_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__19));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_850_;
goto v___jp_766_;
}
case 4:
{
lean_object* v___x_851_; 
v___x_851_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__20));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_851_;
goto v___jp_766_;
}
case 5:
{
lean_object* v___x_852_; 
v___x_852_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__21));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_852_;
goto v___jp_766_;
}
case 6:
{
lean_object* v___x_853_; 
v___x_853_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__22));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_853_;
goto v___jp_766_;
}
case 7:
{
lean_object* v___x_854_; 
v___x_854_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__23));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_854_;
goto v___jp_766_;
}
case 8:
{
lean_object* v___x_855_; 
v___x_855_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__24));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_855_;
goto v___jp_766_;
}
case 9:
{
lean_object* v___x_856_; 
v___x_856_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__25));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_856_;
goto v___jp_766_;
}
case 10:
{
lean_object* v___x_857_; 
v___x_857_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__26));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_857_;
goto v___jp_766_;
}
case 11:
{
lean_object* v___x_858_; 
v___x_858_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__27));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_858_;
goto v___jp_766_;
}
case 12:
{
lean_object* v___x_859_; 
v___x_859_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__28));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_859_;
goto v___jp_766_;
}
case 13:
{
lean_object* v___x_860_; 
v___x_860_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__29));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_860_;
goto v___jp_766_;
}
case 14:
{
lean_object* v___x_861_; 
v___x_861_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__30));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_861_;
goto v___jp_766_;
}
case 15:
{
lean_object* v___x_862_; 
v___x_862_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__31));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_862_;
goto v___jp_766_;
}
case 16:
{
lean_object* v___x_863_; 
v___x_863_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__32));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_863_;
goto v___jp_766_;
}
case 17:
{
lean_object* v___x_864_; 
v___x_864_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__33));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_864_;
goto v___jp_766_;
}
case 18:
{
lean_object* v___x_865_; 
v___x_865_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__34));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_865_;
goto v___jp_766_;
}
case 19:
{
lean_object* v___x_866_; 
v___x_866_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__35));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_866_;
goto v___jp_766_;
}
case 20:
{
lean_object* v___x_867_; 
v___x_867_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__36));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_867_;
goto v___jp_766_;
}
case 21:
{
lean_object* v___x_868_; 
v___x_868_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__37));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_868_;
goto v___jp_766_;
}
case 22:
{
lean_object* v___x_869_; 
v___x_869_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__38));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_869_;
goto v___jp_766_;
}
case 23:
{
lean_object* v___x_870_; 
v___x_870_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__39));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_870_;
goto v___jp_766_;
}
case 24:
{
lean_object* v___x_871_; 
v___x_871_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__40));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_871_;
goto v___jp_766_;
}
case 25:
{
lean_object* v___x_872_; 
v___x_872_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__41));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_872_;
goto v___jp_766_;
}
case 26:
{
lean_object* v___x_873_; 
v___x_873_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__42));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_873_;
goto v___jp_766_;
}
case 27:
{
lean_object* v___x_874_; 
v___x_874_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__43));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_874_;
goto v___jp_766_;
}
case 28:
{
lean_object* v___x_875_; 
v___x_875_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__44));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_875_;
goto v___jp_766_;
}
case 29:
{
lean_object* v___x_876_; 
v___x_876_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__45));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_876_;
goto v___jp_766_;
}
case 30:
{
lean_object* v___x_877_; 
v___x_877_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__46));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_877_;
goto v___jp_766_;
}
case 31:
{
lean_object* v___x_878_; 
v___x_878_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__47));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_878_;
goto v___jp_766_;
}
case 32:
{
lean_object* v___x_879_; 
v___x_879_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__48));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_879_;
goto v___jp_766_;
}
case 33:
{
lean_object* v___x_880_; 
v___x_880_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__49));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_880_;
goto v___jp_766_;
}
case 34:
{
lean_object* v___x_881_; 
v___x_881_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__50));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_881_;
goto v___jp_766_;
}
case 35:
{
lean_object* v___x_882_; 
v___x_882_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__51));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_882_;
goto v___jp_766_;
}
case 36:
{
lean_object* v___x_883_; 
v___x_883_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__52));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_883_;
goto v___jp_766_;
}
case 37:
{
lean_object* v___x_884_; 
v___x_884_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__53));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_884_;
goto v___jp_766_;
}
case 38:
{
lean_object* v___x_885_; 
v___x_885_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__54));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_885_;
goto v___jp_766_;
}
case 39:
{
lean_object* v___x_886_; 
v___x_886_ = ((lean_object*)(l_Std_Http_Protocol_H1_Encode_encodeClientHead___closed__55));
v___y_767_ = v___y_843_;
v___y_768_ = v___f_845_;
v___y_769_ = v___x_846_;
v___y_770_ = v___x_886_;
goto v___jp_766_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_887_:
{
uint8_t v___x_888_; 
v___x_888_ = 1;
v___y_843_ = v___x_888_;
goto v___jp_842_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Encode_encodeClientHead___boxed(lean_object* v_head_900_, lean_object* v_keepAlive_901_, lean_object* v_agentName_902_, lean_object* v_size_903_){
_start:
{
uint8_t v_keepAlive_boxed_904_; lean_object* v_res_905_; 
v_keepAlive_boxed_904_ = lean_unbox(v_keepAlive_901_);
v_res_905_ = l_Std_Http_Protocol_H1_Encode_encodeClientHead(v_head_900_, v_keepAlive_boxed_904_, v_agentName_902_, v_size_903_);
lean_dec(v_size_903_);
return v_res_905_;
}
}
lean_object* runtime_initialize_Init_Data_Array(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Message(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Rules(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Encode(uint8_t builtin) {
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
res = runtime_initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Rules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Http_Protocol_H1_Encode_okStatusLine = _init_l_Std_Http_Protocol_H1_Encode_okStatusLine();
lean_mark_persistent(l_Std_Http_Protocol_H1_Encode_okStatusLine);
l_Std_Http_Protocol_H1_Encode_contentLengthPrefix = _init_l_Std_Http_Protocol_H1_Encode_contentLengthPrefix();
lean_mark_persistent(l_Std_Http_Protocol_H1_Encode_contentLengthPrefix);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Encode(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array(uint8_t builtin);
lean_object* initialize_Std_Http_Data(uint8_t builtin);
lean_object* initialize_Std_Http_Internal(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Message(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Rules(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Encode(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Rules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Encode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Encode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Encode(builtin);
}
#ifdef __cplusplus
}
#endif
