// Lean compiler output
// Module: Std.Http.Data.Headers.Basic
// Imports: public import Std.Http.Data.URI public import Std.Http.Data.Headers.Name public import Std.Http.Data.Headers.Value public import Std.Internal.Parsec.Basic import Init.Data.String.Search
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
lean_object* l_String_quote(lean_object*);
lean_object* l_Std_Http_URI_Parser_parseHostHeader(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_Http_Internal_isTokenImpl(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_Std_Http_Internal_unquoteHttpString_x3f(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_Header_Value_ofString_x21(lean_object*);
lean_object* lean_uv_ntop_v4(lean_object*);
lean_object* lean_uv_ntop_v6(lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_Http_Internal_Bytes_findByte(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Http_Internal_Bytes_skipWhitespace(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Internal_Bytes_skipWhitespaceBack(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_expect;
lean_object* l_Std_Http_URI_instReprPort_repr(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_Http_Header_Name_instEncodeV11_go(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
size_t lean_array_size(lean_object*);
size_t lean_usize_sub(size_t, size_t);
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
extern lean_object* l_Std_Http_Header_Name_contentLength;
extern lean_object* l_Std_Http_Header_Name_connection;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object*, lean_object*);
uint8_t l_Std_Http_URI_instDecidableEqPort_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_appendFieldLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_appendFieldLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqContentLength_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqContentLength_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instBEqContentLength___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instBEqContentLength_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instBEqContentLength___closed__0 = (const lean_object*)&l_Std_Http_Header_instBEqContentLength___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instBEqContentLength = (const lean_object*)&l_Std_Http_Header_instBEqContentLength___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_Header_instReprContentLength_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "length"};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__3_value),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7;
static const lean_string_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__8_value;
static lean_once_cell_t l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9;
static lean_once_cell_t l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11_value;
static const lean_ctor_object l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12 = (const lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprContentLength___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprContentLength_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprContentLength___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprContentLength___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprContentLength = (const lean_object*)&l_Std_Http_Header_instReprContentLength___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_parse(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_serialize(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_serialize___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Header_ContentLength_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_ContentLength_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_ContentLength_inst___closed__0 = (const lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__0_value;
static const lean_closure_object l_Std_Http_Header_ContentLength_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_ContentLength_serialize___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_ContentLength_inst___closed__1 = (const lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_ContentLength_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__0_value),((lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__1_value)}};
static const lean_object* l_Std_Http_Header_ContentLength_inst___closed__2 = (const lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_ContentLength_inst = (const lean_object*)&l_Std_Http_Header_ContentLength_inst___closed__2_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "chunked"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Header_TransferEncoding_Validate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0_value)}};
static const lean_object* l_Std_Http_Header_TransferEncoding_Validate___closed__0 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_Validate___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_TransferEncoding_Validate(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_Validate___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__0_value;
static const lean_string_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__3 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__3_value;
static const lean_string_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4_value;
static lean_once_cell_t l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5;
static lean_once_cell_t l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6;
static const lean_ctor_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__8_value;
static const lean_string_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__9 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__9_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__9_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__10 = (const lean_object*)&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__10_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "codings"};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__3_value;
static lean_once_cell_t l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4;
static const lean_string_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isValid"};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__6_value;
static const lean_string_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__7 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__7_value;
static const lean_ctor_object l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__7_value)}};
static const lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprTransferEncoding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprTransferEncoding_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprTransferEncoding___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprTransferEncoding = (const lean_object*)&l_Std_Http_Header_instReprTransferEncoding___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_TransferEncoding_isChunked(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_isChunked___boxed(lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg(uint32_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0_value),((lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__1 = (const lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0_value),((lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__2 = (const lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0(uint32_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Header_TransferEncoding_joinElements___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Std_Http_Header_TransferEncoding_joinElements___closed__0 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_joinElements___closed__0_value;
static const lean_array_object l_Std_Http_Header_TransferEncoding_joinElements___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Header_TransferEncoding_joinElements___closed__1 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_joinElements___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_joinElements(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_joinElements___boxed(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___closed__0 = (const lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0_value)}};
static const lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_serialize(lean_object*);
static const lean_closure_object l_Std_Http_Header_TransferEncoding_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_TransferEncoding_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_TransferEncoding_inst___closed__0 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__0_value;
static const lean_closure_object l_Std_Http_Header_TransferEncoding_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_TransferEncoding_serialize, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_TransferEncoding_inst___closed__1 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_TransferEncoding_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__0_value),((lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__1_value)}};
static const lean_object* l_Std_Http_Header_TransferEncoding_inst___closed__2 = (const lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_TransferEncoding_inst = (const lean_object*)&l_Std_Http_Header_TransferEncoding_inst___closed__2_value;
static const lean_string_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tokens"};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "valid"};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_Header_instReprConnection_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_Header_instReprConnection_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_Header_instReprConnection_repr___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprConnection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprConnection_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprConnection___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprConnection___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprConnection = (const lean_object*)&l_Std_Http_Header_instReprConnection___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_containsToken(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_containsToken___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Header_Connection_shouldClose___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "close"};
static const lean_object* l_Std_Http_Header_Connection_shouldClose___closed__0 = (const lean_object*)&l_Std_Http_Header_Connection_shouldClose___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_shouldClose(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_shouldClose___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_serialize(lean_object*);
static const lean_closure_object l_Std_Http_Header_Connection_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Connection_parse___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Connection_inst___closed__0 = (const lean_object*)&l_Std_Http_Header_Connection_inst___closed__0_value;
static const lean_closure_object l_Std_Http_Header_Connection_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Connection_serialize, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Connection_inst___closed__1 = (const lean_object*)&l_Std_Http_Header_Connection_inst___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_Connection_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Header_Connection_inst___closed__0_value),((lean_object*)&l_Std_Http_Header_Connection_inst___closed__1_value)}};
static const lean_object* l_Std_Http_Header_Connection_inst___closed__2 = (const lean_object*)&l_Std_Http_Header_Connection_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Connection_inst = (const lean_object*)&l_Std_Http_Header_Connection_inst___closed__2_value;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_instReprHost_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_instReprHost_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprHost_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__3_value;
static lean_once_cell_t l_Std_Http_Header_instReprHost_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__4;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "port"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_Header_instReprHost_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Http_Header_instReprHost_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__7;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Std.Http.URI.Host."};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__8_value;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__9 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__9_value;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ipv4"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__10 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__10_value;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ipv6"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__11 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__11_value;
static const lean_string_object l_Std_Http_Header_instReprHost_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Http.URI.Host.empty"};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__12 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__12_value;
static const lean_ctor_object l_Std_Http_Header_instReprHost_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__12_value)}};
static const lean_object* l_Std_Http_Header_instReprHost_repr___redArg___closed__13 = (const lean_object*)&l_Std_Http_Header_instReprHost_repr___redArg___closed__13_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprHost_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprHost___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprHost___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprHost = (const lean_object*)&l_Std_Http_Header_instReprHost___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqHost_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqHost_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instBEqHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instBEqHost_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instBEqHost___closed__0 = (const lean_object*)&l_Std_Http_Header_instBEqHost___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instBEqHost = (const lean_object*)&l_Std_Http_Header_instBEqHost___closed__0_value;
static const lean_string_object l_Std_Http_Header_Host_parse___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l_Std_Http_Header_Host_parse___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Header_Host_parse___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_Host_parse___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Header_Host_parse___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Header_Host_parse___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Header_Host_parse___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Header_Host_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*9 + 0, .m_other = 9, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(64) << 1) | 1)),((lean_object*)(((size_t)(253) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1)),((lean_object*)(((size_t)(8192) << 1) | 1))}};
static const lean_object* l_Std_Http_Header_Host_parse___closed__0 = (const lean_object*)&l_Std_Http_Header_Host_parse___closed__0_value;
static const lean_closure_object l_Std_Http_Header_Host_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Host_parse___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_Header_Host_parse___closed__0_value)} };
static const lean_object* l_Std_Http_Header_Host_parse___closed__1 = (const lean_object*)&l_Std_Http_Header_Host_parse___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse(lean_object*);
static const lean_string_object l_Std_Http_Header_Host_serialize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Http_Header_Host_serialize___closed__0 = (const lean_object*)&l_Std_Http_Header_Host_serialize___closed__0_value;
static const lean_string_object l_Std_Http_Header_Host_serialize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Http_Header_Host_serialize___closed__1 = (const lean_object*)&l_Std_Http_Header_Host_serialize___closed__1_value;
static lean_once_cell_t l_Std_Http_Header_Host_serialize___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Host_serialize___closed__2;
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_serialize(lean_object*);
static const lean_closure_object l_Std_Http_Header_Host_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Host_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Host_inst___closed__0 = (const lean_object*)&l_Std_Http_Header_Host_inst___closed__0_value;
static const lean_closure_object l_Std_Http_Header_Host_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Host_serialize, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Host_inst___closed__1 = (const lean_object*)&l_Std_Http_Header_Host_inst___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_Host_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Header_Host_inst___closed__0_value),((lean_object*)&l_Std_Http_Header_Host_inst___closed__1_value)}};
static const lean_object* l_Std_Http_Header_Host_inst___closed__2 = (const lean_object*)&l_Std_Http_Header_Host_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Host_inst = (const lean_object*)&l_Std_Http_Header_Host_inst___closed__2_value;
static const lean_ctor_object l_Std_Http_Header_instReprExpect_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprExpect_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_instReprExpect_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Header_instReprExpect_repr___redArg___closed__0_value),((lean_object*)&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12_value)}};
static const lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_Header_instReprExpect_repr___redArg___closed__1_value;
static lean_once_cell_t l_Std_Http_Header_instReprExpect_repr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___closed__2;
static lean_once_cell_t l_Std_Http_Header_instReprExpect_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg();
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Http_Header_instReprExpect_repr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_instReprExpect_repr___closed__0;
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instReprExpect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instReprExpect_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instReprExpect___closed__0 = (const lean_object*)&l_Std_Http_Header_instReprExpect___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instReprExpect = (const lean_object*)&l_Std_Http_Header_instReprExpect___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq___redArg();
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Header_instBEqExpect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_instBEqExpect_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_instBEqExpect___closed__0 = (const lean_object*)&l_Std_Http_Header_instBEqExpect___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_instBEqExpect = (const lean_object*)&l_Std_Http_Header_instBEqExpect___closed__0_value;
static const lean_string_object l_Std_Http_Header_Expect_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "100-continue"};
static const lean_object* l_Std_Http_Header_Expect_parse___closed__0 = (const lean_object*)&l_Std_Http_Header_Expect_parse___closed__0_value;
static const lean_ctor_object l_Std_Http_Header_Expect_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Header_Expect_parse___closed__1 = (const lean_object*)&l_Std_Http_Header_Expect_parse___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_parse(lean_object*);
static lean_once_cell_t l_Std_Http_Header_Expect_serialize___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Expect_serialize___redArg___closed__0;
static lean_once_cell_t l_Std_Http_Header_Expect_serialize___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Expect_serialize___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg();
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Http_Header_Expect_serialize___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Header_Expect_serialize___closed__0;
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize(lean_object*);
static const lean_closure_object l_Std_Http_Header_Expect_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Expect_parse, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Expect_inst___closed__0 = (const lean_object*)&l_Std_Http_Header_Expect_inst___closed__0_value;
static const lean_closure_object l_Std_Http_Header_Expect_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Header_Expect_serialize, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Header_Expect_inst___closed__1 = (const lean_object*)&l_Std_Http_Header_Expect_inst___closed__1_value;
static const lean_ctor_object l_Std_Http_Header_Expect_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Header_Expect_inst___closed__0_value),((lean_object*)&l_Std_Http_Header_Expect_inst___closed__1_value)}};
static const lean_object* l_Std_Http_Header_Expect_inst___closed__2 = (const lean_object*)&l_Std_Http_Header_Expect_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Http_Header_Expect_inst = (const lean_object*)&l_Std_Http_Header_Expect_inst___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_appendFieldLine(lean_object* v_out_1_, lean_object* v_name_2_, lean_object* v_value_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v_out_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; lean_object* v___x_17_; uint8_t v___x_18_; lean_object* v___x_19_; 
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = 1;
v___x_6_ = l_Std_Http_Header_Name_instEncodeV11_go(v_name_2_, v___x_4_, v___x_5_, v_out_1_);
v___x_7_ = 58;
v___x_8_ = lean_byte_array_push(v___x_6_, v___x_7_);
v___x_9_ = 32;
v_out_10_ = lean_byte_array_push(v___x_8_, v___x_9_);
v___x_11_ = lean_string_to_utf8(v_value_3_);
v___x_12_ = lean_byte_array_size(v_out_10_);
v___x_13_ = lean_byte_array_size(v___x_11_);
v___x_14_ = 0;
v___x_15_ = lean_byte_array_copy_slice(v___x_11_, v___x_4_, v_out_10_, v___x_12_, v___x_13_, v___x_14_);
lean_dec_ref(v___x_11_);
v___x_16_ = 13;
v___x_17_ = lean_byte_array_push(v___x_15_, v___x_16_);
v___x_18_ = 10;
v___x_19_ = lean_byte_array_push(v___x_17_, v___x_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_appendFieldLine___boxed(lean_object* v_out_20_, lean_object* v_name_21_, lean_object* v_value_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Std_Http_Internal_appendFieldLine(v_out_20_, v_name_21_, v_value_22_);
lean_dec_ref(v_name_21_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader___redArg___lam__0(lean_object* v_h_24_, lean_object* v_out_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_serialize_27_; lean_object* v___x_28_; lean_object* v_fst_29_; lean_object* v_snd_30_; lean_object* v___x_31_; 
v_serialize_27_ = lean_ctor_get(v_h_24_, 1);
lean_inc_ref(v_serialize_27_);
lean_dec_ref(v_h_24_);
v___x_28_ = lean_apply_1(v_serialize_27_, v_a_26_);
v_fst_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_fst_29_);
v_snd_30_ = lean_ctor_get(v___x_28_, 1);
lean_inc(v_snd_30_);
lean_dec_ref(v___x_28_);
v___x_31_ = l_Std_Http_Internal_appendFieldLine(v_out_25_, v_fst_29_, v_snd_30_);
lean_dec(v_fst_29_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader___redArg(lean_object* v_h_32_){
_start:
{
lean_object* v___f_33_; 
v___f_33_ = lean_alloc_closure((void*)(l_Std_Http_instEncodeV11OfHeader___redArg___lam__0), 3, 1);
lean_closure_set(v___f_33_, 0, v_h_32_);
return v___f_33_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instEncodeV11OfHeader(lean_object* v_00_u03b1_34_, lean_object* v_h_35_){
_start:
{
lean_object* v___f_36_; 
v___f_36_ = lean_alloc_closure((void*)(l_Std_Http_instEncodeV11OfHeader___redArg___lam__0), 3, 1);
lean_closure_set(v___f_36_, 0, v_h_35_);
return v___f_36_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(lean_object* v_s_37_, lean_object* v_p_38_){
_start:
{
lean_object* v___y_40_; lean_object* v___y_41_; uint32_t v___y_45_; lean_object* v___x_57_; uint8_t v_decide_58_; 
v___x_57_ = lean_string_utf8_byte_size(v_s_37_);
v_decide_58_ = lean_nat_dec_eq(v_p_38_, v___x_57_);
if (v_decide_58_ == 0)
{
uint32_t v___x_59_; uint32_t v___x_60_; uint8_t v___x_61_; 
v___x_59_ = lean_string_utf8_get_fast(v_s_37_, v_p_38_);
v___x_60_ = 65;
v___x_61_ = lean_uint32_dec_le(v___x_60_, v___x_59_);
if (v___x_61_ == 0)
{
v___y_45_ = v___x_59_;
goto v___jp_44_;
}
else
{
uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_62_ = 90;
v___x_63_ = lean_uint32_dec_le(v___x_59_, v___x_62_);
if (v___x_63_ == 0)
{
v___y_45_ = v___x_59_;
goto v___jp_44_;
}
else
{
uint32_t v___x_64_; uint32_t v___x_65_; 
v___x_64_ = 32;
v___x_65_ = lean_uint32_add(v___x_59_, v___x_64_);
v___y_45_ = v___x_65_;
goto v___jp_44_;
}
}
}
else
{
lean_dec(v_p_38_);
return v_s_37_;
}
v___jp_39_:
{
lean_object* v___x_42_; 
v___x_42_ = lean_nat_add(v_p_38_, v___y_41_);
lean_dec(v_p_38_);
v_s_37_ = v___y_40_;
v_p_38_ = v___x_42_;
goto _start;
}
v___jp_44_:
{
lean_object* v___x_46_; uint32_t v___x_47_; uint8_t v___x_48_; 
lean_inc(v_p_38_);
v___x_46_ = lean_string_utf8_set(v_s_37_, v_p_38_, v___y_45_);
v___x_47_ = 127;
v___x_48_ = lean_uint32_dec_le(v___y_45_, v___x_47_);
if (v___x_48_ == 0)
{
uint32_t v___x_49_; uint8_t v___x_50_; 
v___x_49_ = 2047;
v___x_50_ = lean_uint32_dec_le(v___y_45_, v___x_49_);
if (v___x_50_ == 0)
{
uint32_t v___x_51_; uint8_t v___x_52_; 
v___x_51_ = 65535;
v___x_52_ = lean_uint32_dec_le(v___y_45_, v___x_51_);
if (v___x_52_ == 0)
{
lean_object* v___x_53_; 
v___x_53_ = lean_unsigned_to_nat(4u);
v___y_40_ = v___x_46_;
v___y_41_ = v___x_53_;
goto v___jp_39_;
}
else
{
lean_object* v___x_54_; 
v___x_54_ = lean_unsigned_to_nat(3u);
v___y_40_ = v___x_46_;
v___y_41_ = v___x_54_;
goto v___jp_39_;
}
}
else
{
lean_object* v___x_55_; 
v___x_55_ = lean_unsigned_to_nat(2u);
v___y_40_ = v___x_46_;
v___y_41_ = v___x_55_;
goto v___jp_39_;
}
}
else
{
lean_object* v___x_56_; 
v___x_56_ = lean_unsigned_to_nat(1u);
v___y_40_ = v___x_46_;
v___y_41_ = v___x_56_;
goto v___jp_39_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go(lean_object* v_s_66_, lean_object* v_start_67_, lean_object* v_acc_68_){
_start:
{
uint8_t v___x_69_; lean_object* v_stop_70_; lean_object* v___y_72_; lean_object* v_a_78_; lean_object* v_b_79_; uint8_t v___x_80_; 
v___x_69_ = 44;
lean_inc(v_start_67_);
v_stop_70_ = l_Std_Http_Internal_Bytes_findByte(v_s_66_, v___x_69_, v_start_67_);
v_a_78_ = l_Std_Http_Internal_Bytes_skipWhitespace(v_s_66_, v_start_67_, v_stop_70_);
lean_inc(v_stop_70_);
v_b_79_ = l_Std_Http_Internal_Bytes_skipWhitespaceBack(v_s_66_, v_a_78_, v_stop_70_);
v___x_80_ = lean_nat_dec_lt(v_a_78_, v_b_79_);
if (v___x_80_ == 0)
{
lean_dec(v_b_79_);
lean_dec(v_a_78_);
v___y_72_ = v_acc_68_;
goto v___jp_71_;
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = lean_string_utf8_extract(v_s_66_, v_a_78_, v_b_79_);
lean_dec(v_b_79_);
lean_dec(v_a_78_);
v___x_82_ = lean_unsigned_to_nat(0u);
v___x_83_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_81_, v___x_82_);
v___x_84_ = lean_array_push(v_acc_68_, v___x_83_);
v___y_72_ = v___x_84_;
goto v___jp_71_;
}
v___jp_71_:
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = lean_string_utf8_byte_size(v_s_66_);
v___x_74_ = lean_nat_dec_lt(v_stop_70_, v___x_73_);
if (v___x_74_ == 0)
{
lean_dec(v_stop_70_);
return v___y_72_;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_add(v_stop_70_, v___x_75_);
lean_dec(v_stop_70_);
v_start_67_ = v___x_76_;
v_acc_68_ = v___y_72_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go___boxed(lean_object* v_s_85_, lean_object* v_start_86_, lean_object* v_acc_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go(v_s_85_, v_start_86_, v_acc_87_);
lean_dec_ref(v_s_85_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList(lean_object* v_v_91_){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_94_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go(v_v_91_, v___x_92_, v___x_93_);
v___x_95_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___boxed(lean_object* v_v_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList(v_v_96_);
lean_dec_ref(v_v_96_);
return v_res_97_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqContentLength_beq(lean_object* v_x_98_, lean_object* v_x_99_){
_start:
{
uint8_t v___x_100_; 
v___x_100_ = lean_nat_dec_eq(v_x_98_, v_x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqContentLength_beq___boxed(lean_object* v_x_101_, lean_object* v_x_102_){
_start:
{
uint8_t v_res_103_; lean_object* v_r_104_; 
v_res_103_ = l_Std_Http_Header_instBEqContentLength_beq(v_x_101_, v_x_102_);
lean_dec(v_x_102_);
lean_dec(v_x_101_);
v_r_104_ = lean_box(v_res_103_);
return v_r_104_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_Header_instReprContentLength_repr_spec__0(lean_object* v_a_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = lean_nat_to_int(v_a_107_);
return v___x_108_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_unsigned_to_nat(10u);
v___x_123_ = lean_nat_to_int(v___x_122_);
return v___x_123_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__0));
v___x_126_ = lean_string_length(v___x_125_);
return v___x_126_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__9);
v___x_128_ = lean_nat_to_int(v___x_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg(lean_object* v_x_133_){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_134_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__6));
v___x_135_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7);
v___x_136_ = l_Nat_reprFast(v_x_133_);
v___x_137_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
v___x_138_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_135_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
v___x_139_ = 0;
v___x_140_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_140_, 0, v___x_138_);
lean_ctor_set_uint8(v___x_140_, sizeof(void*)*1, v___x_139_);
v___x_141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_134_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v___x_142_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_143_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v___x_141_);
v___x_145_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_144_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v___x_147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_142_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_148_, 0, v___x_147_);
lean_ctor_set_uint8(v___x_148_, sizeof(void*)*1, v___x_139_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___redArg___boxed(lean_object* v_x_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Std_Http_Header_instReprContentLength_repr___redArg(v_x_149_);
lean_dec(v_x_149_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr(lean_object* v_x_151_, lean_object* v_prec_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = l_Std_Http_Header_instReprContentLength_repr___redArg(v_x_151_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprContentLength_repr___boxed(lean_object* v_x_154_, lean_object* v_prec_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Std_Http_Header_instReprContentLength_repr(v_x_154_, v_prec_155_);
lean_dec(v_prec_155_);
lean_dec(v_x_154_);
return v_res_156_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits(lean_object* v_s_159_, lean_object* v_i_160_, lean_object* v_acc_161_){
_start:
{
lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_162_ = lean_string_utf8_byte_size(v_s_159_);
v___x_163_ = lean_nat_dec_lt(v_i_160_, v___x_162_);
if (v___x_163_ == 0)
{
lean_dec(v_i_160_);
return v_acc_161_;
}
else
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; uint8_t v___x_169_; uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_nat_add(v_i_160_, v___x_164_);
v___x_166_ = lean_unsigned_to_nat(10u);
v___x_167_ = lean_nat_mul(v_acc_161_, v___x_166_);
lean_dec(v_acc_161_);
v___x_168_ = lean_string_get_byte_fast(v_s_159_, v_i_160_);
v___x_169_ = 48;
v___x_170_ = lean_uint8_sub(v___x_168_, v___x_169_);
v___x_171_ = lean_uint8_to_nat(v___x_170_);
v___x_172_ = lean_nat_add(v___x_167_, v___x_171_);
lean_dec(v___x_167_);
v_i_160_ = v___x_165_;
v_acc_161_ = v___x_172_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits___boxed(lean_object* v_s_174_, lean_object* v_i_175_, lean_object* v_acc_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits(v_s_174_, v_i_175_, v_acc_176_);
lean_dec_ref(v_s_174_);
return v_res_177_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0(lean_object* v_s_178_, lean_object* v_i_179_){
_start:
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = lean_string_utf8_byte_size(v_s_178_);
v___x_181_ = lean_nat_dec_lt(v_i_179_, v___x_180_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; 
lean_dec(v_i_179_);
v___x_182_ = 1;
return v___x_182_;
}
else
{
uint8_t v___x_183_; uint8_t v___x_184_; uint8_t v___x_185_; 
lean_inc(v_i_179_);
v___x_183_ = lean_string_get_byte_fast(v_s_178_, v_i_179_);
v___x_184_ = 48;
v___x_185_ = lean_uint8_dec_le(v___x_184_, v___x_183_);
if (v___x_185_ == 0)
{
lean_dec(v_i_179_);
return v___x_185_;
}
else
{
uint8_t v___x_186_; uint8_t v___x_187_; 
v___x_186_ = 57;
v___x_187_ = lean_uint8_dec_le(v___x_183_, v___x_186_);
if (v___x_187_ == 0)
{
lean_dec(v_i_179_);
return v___x_187_;
}
else
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_i_179_, v___x_188_);
lean_dec(v_i_179_);
v_i_179_ = v___x_189_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0___boxed(lean_object* v_s_191_, lean_object* v_i_192_){
_start:
{
uint8_t v_res_193_; lean_object* v_r_194_; 
v_res_193_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0(v_s_191_, v_i_192_);
lean_dec_ref(v_s_191_);
v_r_194_ = lean_box(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_parse(lean_object* v_v_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; 
v___x_196_ = lean_string_utf8_byte_size(v_v_195_);
v___x_197_ = lean_unsigned_to_nat(0u);
v___x_198_ = lean_nat_dec_eq(v___x_196_, v___x_197_);
if (v___x_198_ == 0)
{
uint8_t v___x_199_; 
v___x_199_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_ContentLength_parse_spec__0(v_v_195_, v___x_197_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; 
v___x_200_ = lean_box(0);
return v___x_200_;
}
else
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_ContentLength_parse_digits(v_v_195_, v___x_197_, v___x_197_);
v___x_202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
return v___x_202_;
}
}
else
{
lean_object* v___x_203_; 
v___x_203_ = lean_box(0);
return v___x_203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_parse___boxed(lean_object* v_v_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Std_Http_Header_ContentLength_parse(v_v_204_);
lean_dec_ref(v_v_204_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_serialize(lean_object* v_h_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_207_ = l_Std_Http_Header_Name_contentLength;
v___x_208_ = l_Nat_reprFast(v_h_206_);
v___x_209_ = l_Std_Http_Header_Value_ofString_x21(v___x_208_);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_207_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_ContentLength_serialize___boxed(lean_object* v_h_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Std_Http_Header_ContentLength_serialize(v_h_211_);
lean_dec(v_h_211_);
return v_res_212_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
if (!lean_is_scalar(v_x_219_))
{
if (!lean_is_scalar(v_x_220_))
{
lean_object* v_val_224_; lean_object* v_val_225_; uint8_t v___x_226_; 
v_val_224_ = lean_ctor_get(v_x_219_, 0);
v_val_225_ = lean_ctor_get(v_x_220_, 0);
v___x_226_ = lean_string_dec_eq(v_val_224_, v_val_225_);
return v___x_226_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = 0;
return v___x_223_;
}
}
else
{
if (!lean_is_scalar(v_x_220_))
{
uint8_t v___x_222_; 
v___x_222_ = 0;
return v___x_222_;
}
else
{
uint8_t v___x_221_; 
v___x_221_ = 1;
return v___x_221_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0___boxed(lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
uint8_t v_res_229_; lean_object* v_r_230_; 
v_res_229_ = l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(v_x_227_, v_x_228_);
lean_dec(v_x_228_);
lean_dec(v_x_227_);
v_r_230_ = lean_box(v_res_229_);
return v_r_230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1(lean_object* v_as_232_, size_t v_i_233_, size_t v_stop_234_, lean_object* v_b_235_){
_start:
{
lean_object* v___y_237_; uint8_t v___x_241_; 
v___x_241_ = lean_usize_dec_eq(v_i_233_, v_stop_234_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_242_ = lean_array_uget_borrowed(v_as_232_, v_i_233_);
v___x_243_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0));
v___x_244_ = lean_string_dec_eq(v___x_242_, v___x_243_);
if (v___x_244_ == 0)
{
v___y_237_ = v_b_235_;
goto v___jp_236_;
}
else
{
lean_object* v___x_245_; 
lean_inc(v___x_242_);
v___x_245_ = lean_array_push(v_b_235_, v___x_242_);
v___y_237_ = v___x_245_;
goto v___jp_236_;
}
}
else
{
return v_b_235_;
}
v___jp_236_:
{
size_t v___x_238_; size_t v___x_239_; 
v___x_238_ = ((size_t)1ULL);
v___x_239_ = lean_usize_add(v_i_233_, v___x_238_);
v_i_233_ = v___x_239_;
v_b_235_ = v___y_237_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___boxed(lean_object* v_as_246_, lean_object* v_i_247_, lean_object* v_stop_248_, lean_object* v_b_249_){
_start:
{
size_t v_i_boxed_250_; size_t v_stop_boxed_251_; lean_object* v_res_252_; 
v_i_boxed_250_ = lean_unbox_usize(v_i_247_);
lean_dec(v_i_247_);
v_stop_boxed_251_ = lean_unbox_usize(v_stop_248_);
lean_dec(v_stop_248_);
v_res_252_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1(v_as_246_, v_i_boxed_250_, v_stop_boxed_251_, v_b_249_);
lean_dec_ref(v_as_246_);
return v_res_252_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2(lean_object* v___x_253_, lean_object* v_as_254_, size_t v_i_255_, size_t v_stop_256_){
_start:
{
uint8_t v___x_257_; 
v___x_257_ = lean_usize_dec_eq(v_i_255_, v_stop_256_);
if (v___x_257_ == 0)
{
uint8_t v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_258_ = 1;
v___x_259_ = lean_array_uget_borrowed(v_as_254_, v_i_255_);
lean_inc(v___x_259_);
v___x_260_ = l_Std_Http_Internal_isTokenImpl(v___x_259_);
if (v___x_260_ == 0)
{
return v___x_258_;
}
else
{
lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = lean_nat_dec_eq(v___x_253_, v___x_261_);
if (v___x_262_ == 0)
{
size_t v___x_263_; size_t v___x_264_; 
v___x_263_ = ((size_t)1ULL);
v___x_264_ = lean_usize_add(v_i_255_, v___x_263_);
v_i_255_ = v___x_264_;
goto _start;
}
else
{
return v___x_258_;
}
}
}
else
{
uint8_t v___x_266_; 
v___x_266_ = 0;
return v___x_266_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2___boxed(lean_object* v___x_267_, lean_object* v_as_268_, lean_object* v_i_269_, lean_object* v_stop_270_){
_start:
{
size_t v_i_boxed_271_; size_t v_stop_boxed_272_; uint8_t v_res_273_; lean_object* v_r_274_; 
v_i_boxed_271_ = lean_unbox_usize(v_i_269_);
lean_dec(v_i_269_);
v_stop_boxed_272_ = lean_unbox_usize(v_stop_270_);
lean_dec(v_stop_270_);
v_res_273_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2(v___x_267_, v_as_268_, v_i_boxed_271_, v_stop_boxed_272_);
lean_dec_ref(v_as_268_);
lean_dec(v___x_267_);
v_r_274_ = lean_box(v_res_273_);
return v_r_274_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_TransferEncoding_Validate(lean_object* v_codings_277_){
_start:
{
lean_object* v___y_279_; uint8_t v___y_280_; uint8_t v___y_281_; lean_object* v___y_282_; uint8_t v___y_289_; uint8_t v___y_290_; lean_object* v___y_291_; uint8_t v___y_301_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_310_ = lean_array_get_size(v_codings_277_);
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = lean_nat_dec_eq(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
uint8_t v___x_313_; 
v___x_313_ = lean_nat_dec_lt(v___x_311_, v___x_310_);
if (v___x_313_ == 0)
{
v___y_301_ = v___x_313_;
goto v___jp_300_;
}
else
{
if (v___x_313_ == 0)
{
v___y_301_ = v___x_313_;
goto v___jp_300_;
}
else
{
size_t v___x_314_; size_t v___x_315_; uint8_t v___x_316_; 
v___x_314_ = ((size_t)0ULL);
v___x_315_ = lean_usize_of_nat(v___x_310_);
v___x_316_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_TransferEncoding_Validate_spec__2(v___x_310_, v_codings_277_, v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
v___y_301_ = v___x_316_;
goto v___jp_300_;
}
else
{
return v___x_312_;
}
}
}
}
else
{
uint8_t v___x_317_; 
v___x_317_ = 0;
return v___x_317_;
}
v___jp_278_:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(1u);
v___x_284_ = lean_nat_dec_lt(v___x_283_, v___y_279_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = lean_nat_dec_eq(v___y_279_, v___x_283_);
lean_dec(v___y_279_);
if (v___x_285_ == 0)
{
lean_dec(v___y_282_);
return v___y_280_;
}
else
{
lean_object* v___x_286_; uint8_t v_lastIsChunked_287_; 
v___x_286_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_Validate___closed__0));
v_lastIsChunked_287_ = l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(v___y_282_, v___x_286_);
lean_dec(v___y_282_);
if (v_lastIsChunked_287_ == 0)
{
return v___x_284_;
}
else
{
return v___y_280_;
}
}
}
else
{
lean_dec(v___y_282_);
lean_dec(v___y_279_);
return v___y_281_;
}
}
v___jp_288_:
{
lean_object* v_chunkedCount_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v_chunkedCount_292_ = lean_array_get_size(v___y_291_);
lean_dec_ref(v___y_291_);
v___x_293_ = lean_array_get_size(v_codings_277_);
v___x_294_ = lean_unsigned_to_nat(1u);
v___x_295_ = lean_nat_sub(v___x_293_, v___x_294_);
v___x_296_ = lean_nat_dec_lt(v___x_295_, v___x_293_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; 
lean_dec(v___x_295_);
v___x_297_ = lean_box(0);
v___y_279_ = v_chunkedCount_292_;
v___y_280_ = v___y_289_;
v___y_281_ = v___y_290_;
v___y_282_ = v___x_297_;
goto v___jp_278_;
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_array_fget_borrowed(v_codings_277_, v___x_295_);
lean_dec(v___x_295_);
lean_inc(v___x_298_);
v___x_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
v___y_279_ = v_chunkedCount_292_;
v___y_280_ = v___y_289_;
v___y_281_ = v___y_290_;
v___y_282_ = v___x_299_;
goto v___jp_278_;
}
}
v___jp_300_:
{
uint8_t v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_302_ = 1;
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = lean_array_get_size(v_codings_277_);
v___x_305_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_306_ = lean_nat_dec_lt(v___x_303_, v___x_304_);
if (v___x_306_ == 0)
{
v___y_289_ = v___x_302_;
v___y_290_ = v___y_301_;
v___y_291_ = v___x_305_;
goto v___jp_288_;
}
else
{
size_t v___x_307_; size_t v___x_308_; lean_object* v___x_309_; 
v___x_307_ = ((size_t)0ULL);
v___x_308_ = lean_usize_of_nat(v___x_304_);
v___x_309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1(v_codings_277_, v___x_307_, v___x_308_, v___x_305_);
v___y_289_ = v___x_302_;
v___y_290_ = v___y_301_;
v___y_291_ = v___x_309_;
goto v___jp_288_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_Validate___boxed(lean_object* v_codings_318_){
_start:
{
uint8_t v_res_319_; lean_object* v_r_320_; 
v_res_319_ = l_Std_Http_Header_TransferEncoding_Validate(v_codings_318_);
lean_dec_ref(v_codings_318_);
v_r_320_ = lean_box(v_res_319_);
return v_r_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0___lam__0(lean_object* v___y_321_){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = l_String_quote(v___y_321_);
v___x_323_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_324_, lean_object* v_x_325_, lean_object* v_x_326_){
_start:
{
if (!lean_is_scalar(v_x_326_))
{
lean_object* v_head_327_; lean_object* v_tail_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_339_; 
v_head_327_ = lean_ctor_get(v_x_326_, 0);
v_tail_328_ = lean_ctor_get(v_x_326_, 1);
v_isSharedCheck_339_ = !lean_is_exclusive(v_x_326_);
if (v_isSharedCheck_339_ == 0)
{
v___x_330_ = v_x_326_;
v_isShared_331_ = v_isSharedCheck_339_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_tail_328_);
lean_inc(v_head_327_);
lean_dec(v_x_326_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_339_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
lean_inc(v_x_324_);
if (v_isShared_331_ == 0)
{
lean_ctor_set_tag(v___x_330_, 5);
lean_ctor_set(v___x_330_, 1, v_x_324_);
lean_ctor_set(v___x_330_, 0, v_x_325_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_x_325_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_x_324_);
v___x_333_ = v_reuseFailAlloc_338_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_334_ = l_String_quote(v_head_327_);
v___x_335_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
v___x_336_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_333_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v_x_325_ = v___x_336_;
v_x_326_ = v_tail_328_;
goto _start;
}
}
}
else
{
lean_dec(v_x_324_);
return v_x_325_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1(lean_object* v_x_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
if (!lean_is_scalar(v_x_342_))
{
lean_object* v_head_343_; lean_object* v_tail_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_355_; 
v_head_343_ = lean_ctor_get(v_x_342_, 0);
v_tail_344_ = lean_ctor_get(v_x_342_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v_x_342_);
if (v_isSharedCheck_355_ == 0)
{
v___x_346_ = v_x_342_;
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_tail_344_);
lean_inc(v_head_343_);
lean_dec(v_x_342_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_349_; 
lean_inc(v_x_340_);
if (v_isShared_347_ == 0)
{
lean_ctor_set_tag(v___x_346_, 5);
lean_ctor_set(v___x_346_, 1, v_x_340_);
lean_ctor_set(v___x_346_, 0, v_x_341_);
v___x_349_ = v___x_346_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_x_341_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_x_340_);
v___x_349_ = v_reuseFailAlloc_354_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_350_ = l_String_quote(v_head_343_);
v___x_351_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
v___x_352_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_349_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
v___x_353_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1_spec__2(v_x_340_, v___x_352_, v_tail_344_);
return v___x_353_;
}
}
}
else
{
lean_dec(v_x_340_);
return v_x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0(lean_object* v_x_356_, lean_object* v_x_357_){
_start:
{
if (!lean_is_scalar(v_x_356_))
{
lean_object* v_tail_359_; 
v_tail_359_ = lean_ctor_get(v_x_356_, 1);
if (!lean_is_scalar(v_tail_359_))
{
lean_object* v_head_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
lean_inc_ref(v_tail_359_);
v_head_362_ = lean_ctor_get(v_x_356_, 0);
lean_inc(v_head_362_);
lean_dec_ref_known(v_x_356_, 2);
v___x_363_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0___lam__0(v_head_362_);
v___x_364_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0_spec__1(v_x_357_, v___x_363_, v_tail_359_);
return v___x_364_;
}
else
{
lean_object* v_head_360_; lean_object* v___x_361_; 
lean_dec(v_x_357_);
v_head_360_ = lean_ctor_get(v_x_356_, 0);
lean_inc(v_head_360_);
lean_dec_ref_known(v_x_356_, 2);
v___x_361_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0___lam__0(v_head_360_);
return v___x_361_;
}
}
else
{
lean_object* v___x_358_; 
lean_dec(v_x_357_);
v___x_358_ = lean_box(0);
return v___x_358_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__0));
v___x_374_ = lean_string_length(v___x_373_);
return v___x_374_;
}
}
static lean_object* _init_l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_obj_once(&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5, &l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5_once, _init_l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__5);
v___x_376_ = lean_nat_to_int(v___x_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0(lean_object* v_xs_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_385_ = lean_array_get_size(v_xs_384_);
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = lean_nat_dec_eq(v___x_385_, v___x_386_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_388_ = lean_array_to_list(v_xs_384_);
v___x_389_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__3));
v___x_390_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0_spec__0(v___x_388_, v___x_389_);
v___x_391_ = lean_obj_once(&l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6, &l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6_once, _init_l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__6);
v___x_392_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__7));
v___x_393_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v___x_390_);
v___x_394_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__8));
v___x_395_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_393_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_396_, 0, v___x_391_);
lean_ctor_set(v___x_396_, 1, v___x_395_);
v___x_397_ = l_Std_Format_fill(v___x_396_);
return v___x_397_;
}
else
{
lean_object* v___x_398_; 
lean_dec_ref(v_xs_384_);
v___x_398_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__10));
return v___x_398_;
}
}
}
static lean_object* _init_l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_unsigned_to_nat(11u);
v___x_409_ = lean_nat_to_int(v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___redArg(lean_object* v_x_416_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_417_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5));
v___x_418_ = ((lean_object*)(l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__3));
v___x_419_ = lean_obj_once(&l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4, &l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4_once, _init_l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__4);
v___x_420_ = l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0(v_x_416_);
v___x_421_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_419_);
lean_ctor_set(v___x_421_, 1, v___x_420_);
v___x_422_ = 0;
v___x_423_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_423_, 0, v___x_421_);
lean_ctor_set_uint8(v___x_423_, sizeof(void*)*1, v___x_422_);
v___x_424_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_418_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2));
v___x_426_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_424_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
v___x_427_ = lean_box(1);
v___x_428_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_428_, 0, v___x_426_);
lean_ctor_set(v___x_428_, 1, v___x_427_);
v___x_429_ = ((lean_object*)(l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__6));
v___x_430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_428_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
v___x_431_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
lean_ctor_set(v___x_431_, 1, v___x_417_);
v___x_432_ = ((lean_object*)(l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8));
v___x_433_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_431_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
v___x_434_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_435_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_436_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___x_433_);
v___x_437_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_438_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_436_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
v___x_439_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_434_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set_uint8(v___x_440_, sizeof(void*)*1, v___x_422_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr(lean_object* v_x_441_, lean_object* v_prec_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Std_Http_Header_instReprTransferEncoding_repr___redArg(v_x_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprTransferEncoding_repr___boxed(lean_object* v_x_444_, lean_object* v_prec_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Std_Http_Header_instReprTransferEncoding_repr(v_x_444_, v_prec_445_);
lean_dec(v_prec_445_);
return v_res_446_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_TransferEncoding_isChunked(lean_object* v_te_449_){
_start:
{
lean_object* v___y_451_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_454_ = lean_array_get_size(v_te_449_);
v___x_455_ = lean_unsigned_to_nat(1u);
v___x_456_ = lean_nat_sub(v___x_454_, v___x_455_);
v___x_457_ = lean_nat_dec_lt(v___x_456_, v___x_454_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; 
lean_dec(v___x_456_);
v___x_458_ = lean_box(0);
v___y_451_ = v___x_458_;
goto v___jp_450_;
}
else
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_array_fget_borrowed(v_te_449_, v___x_456_);
lean_dec(v___x_456_);
lean_inc(v___x_459_);
v___x_460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
v___y_451_ = v___x_460_;
goto v___jp_450_;
}
v___jp_450_:
{
lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_452_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_Validate___closed__0));
v___x_453_ = l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(v___y_451_, v___x_452_);
lean_dec(v___y_451_);
return v___x_453_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_isChunked___boxed(lean_object* v_te_461_){
_start:
{
uint8_t v_res_462_; lean_object* v_r_463_; 
v_res_462_ = l_Std_Http_Header_TransferEncoding_isChunked(v_te_461_);
lean_dec_ref(v_te_461_);
v_r_463_ = lean_box(v_res_462_);
return v_r_463_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg(uint32_t v_sep_465_, lean_object* v___x_466_, lean_object* v_s_467_, lean_object* v_a_468_, lean_object* v_b_469_){
_start:
{
uint8_t v_decide_470_; 
v_decide_470_ = lean_nat_dec_eq(v_a_468_, v___x_466_);
if (v_decide_470_ == 0)
{
lean_object* v_snd_471_; lean_object* v_snd_472_; lean_object* v_fst_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_548_; 
v_snd_471_ = lean_ctor_get(v_b_469_, 1);
lean_inc(v_snd_471_);
v_snd_472_ = lean_ctor_get(v_snd_471_, 1);
lean_inc(v_snd_472_);
v_fst_473_ = lean_ctor_get(v_b_469_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v_b_469_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; 
v_unused_549_ = lean_ctor_get(v_b_469_, 1);
lean_dec(v_unused_549_);
v___x_475_ = v_b_469_;
v_isShared_476_ = v_isSharedCheck_548_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_fst_473_);
lean_dec(v_b_469_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_548_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v_fst_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_546_; 
v_fst_477_ = lean_ctor_get(v_snd_471_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v_snd_471_);
if (v_isSharedCheck_546_ == 0)
{
lean_object* v_unused_547_; 
v_unused_547_ = lean_ctor_get(v_snd_471_, 1);
lean_dec(v_unused_547_);
v___x_479_ = v_snd_471_;
v_isShared_480_ = v_isSharedCheck_546_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_fst_477_);
lean_dec(v_snd_471_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_546_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v_fst_481_; lean_object* v_snd_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_545_; 
v_fst_481_ = lean_ctor_get(v_snd_472_, 0);
v_snd_482_ = lean_ctor_get(v_snd_472_, 1);
v_isSharedCheck_545_ = !lean_is_exclusive(v_snd_472_);
if (v_isSharedCheck_545_ == 0)
{
v___x_484_ = v_snd_472_;
v_isShared_485_ = v_isSharedCheck_545_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_snd_482_);
lean_inc(v_fst_481_);
lean_dec(v_snd_472_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_545_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
uint32_t v___x_486_; lean_object* v___x_487_; uint8_t v___y_489_; lean_object* v___y_503_; uint8_t v___y_504_; uint8_t v___y_505_; uint8_t v___y_513_; uint8_t v___x_528_; 
v___x_486_ = lean_string_utf8_get_fast(v_s_467_, v_a_468_);
v___x_487_ = lean_string_utf8_next_fast(v_s_467_, v_a_468_);
lean_dec(v_a_468_);
v___x_528_ = lean_unbox(v_snd_482_);
if (v___x_528_ == 0)
{
uint8_t v___x_529_; 
v___x_529_ = lean_unbox(v_fst_481_);
if (v___x_529_ == 0)
{
uint8_t v___x_530_; 
v___x_530_ = lean_unbox(v_snd_482_);
v___y_513_ = v___x_530_;
goto v___jp_512_;
}
else
{
uint32_t v___x_531_; uint8_t v___x_532_; 
v___x_531_ = 92;
v___x_532_ = lean_uint32_dec_eq(v___x_486_, v___x_531_);
if (v___x_532_ == 0)
{
v___y_513_ = v___x_532_;
goto v___jp_512_;
}
else
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
lean_del_object(v___x_484_);
lean_dec(v_snd_482_);
lean_del_object(v___x_479_);
lean_del_object(v___x_475_);
v___x_533_ = lean_string_push(v_fst_477_, v___x_486_);
v___x_534_ = lean_box(v___x_532_);
v___x_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_535_, 0, v_fst_481_);
lean_ctor_set(v___x_535_, 1, v___x_534_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_533_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
v___x_537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_537_, 0, v_fst_473_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
v_a_468_ = v___x_487_;
v_b_469_ = v___x_537_;
goto _start;
}
}
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
lean_del_object(v___x_484_);
lean_dec(v_snd_482_);
lean_del_object(v___x_479_);
lean_del_object(v___x_475_);
v___x_539_ = lean_string_push(v_fst_477_, v___x_486_);
v___x_540_ = lean_box(v_decide_470_);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v_fst_481_);
lean_ctor_set(v___x_541_, 1, v___x_540_);
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v___x_539_);
lean_ctor_set(v___x_542_, 1, v___x_541_);
v___x_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_543_, 0, v_fst_473_);
lean_ctor_set(v___x_543_, 1, v___x_542_);
v_a_468_ = v___x_487_;
v_b_469_ = v___x_543_;
goto _start;
}
v___jp_488_:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_493_; 
v___x_490_ = lean_string_push(v_fst_477_, v___x_486_);
v___x_491_ = lean_box(v___y_489_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v___x_491_);
v___x_493_ = v___x_484_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_fst_481_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v___x_491_);
v___x_493_ = v_reuseFailAlloc_501_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___x_495_; 
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 1, v___x_493_);
lean_ctor_set(v___x_479_, 0, v___x_490_);
v___x_495_ = v___x_479_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v___x_493_);
v___x_495_ = v_reuseFailAlloc_500_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
lean_object* v___x_497_; 
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v___x_495_);
v___x_497_ = v___x_475_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_fst_473_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v___x_495_);
v___x_497_ = v_reuseFailAlloc_499_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
v_a_468_ = v___x_487_;
v_b_469_ = v___x_497_;
goto _start;
}
}
}
}
v___jp_502_:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_506_ = lean_box(v___y_505_);
v___x_507_ = lean_box(v___y_504_);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_506_);
lean_ctor_set(v___x_508_, 1, v___x_507_);
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___y_503_);
lean_ctor_set(v___x_509_, 1, v___x_508_);
v___x_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_510_, 0, v_fst_473_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
v_a_468_ = v___x_487_;
v_b_469_ = v___x_510_;
goto _start;
}
v___jp_512_:
{
uint32_t v___x_514_; uint8_t v___x_515_; 
v___x_514_ = 34;
v___x_515_ = lean_uint32_dec_eq(v___x_486_, v___x_514_);
if (v___x_515_ == 0)
{
uint8_t v___x_516_; 
v___x_516_ = lean_uint32_dec_eq(v___x_486_, v_sep_465_);
if (v___x_516_ == 0)
{
uint8_t v___x_517_; 
v___x_517_ = lean_unbox(v_snd_482_);
lean_dec(v_snd_482_);
v___y_489_ = v___x_517_;
goto v___jp_488_;
}
else
{
uint8_t v___x_518_; 
lean_dec(v_snd_482_);
v___x_518_ = lean_unbox(v_fst_481_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
lean_del_object(v___x_484_);
lean_del_object(v___x_479_);
lean_del_object(v___x_475_);
v___x_519_ = lean_array_push(v_fst_473_, v_fst_477_);
v___x_520_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___x_521_ = lean_box(v___x_515_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v_fst_481_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_520_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_519_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v_a_468_ = v___x_487_;
v_b_469_ = v___x_524_;
goto _start;
}
else
{
v___y_489_ = v___x_515_;
goto v___jp_488_;
}
}
}
else
{
lean_object* v___x_526_; uint8_t v___x_527_; 
lean_del_object(v___x_484_);
lean_dec(v_snd_482_);
lean_del_object(v___x_479_);
lean_del_object(v___x_475_);
v___x_526_ = lean_string_push(v_fst_477_, v___x_486_);
v___x_527_ = lean_unbox(v_fst_481_);
lean_dec(v_fst_481_);
if (v___x_527_ == 0)
{
v___y_503_ = v___x_526_;
v___y_504_ = v___y_513_;
v___y_505_ = v___x_515_;
goto v___jp_502_;
}
else
{
v___y_503_ = v___x_526_;
v___y_504_ = v___y_513_;
v___y_505_ = v___y_513_;
goto v___jp_502_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_468_);
return v_b_469_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___boxed(lean_object* v_sep_550_, lean_object* v___x_551_, lean_object* v_s_552_, lean_object* v_a_553_, lean_object* v_b_554_){
_start:
{
uint32_t v_sep_boxed_555_; lean_object* v_res_556_; 
v_sep_boxed_555_ = lean_unbox_uint32(v_sep_550_);
lean_dec(v_sep_550_);
v_res_556_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg(v_sep_boxed_555_, v___x_551_, v_s_552_, v_a_553_, v_b_554_);
lean_dec_ref(v_s_552_);
lean_dec(v___x_551_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(lean_object* v_s_567_, uint32_t v_sep_568_){
_start:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v_snd_573_; lean_object* v_fst_574_; lean_object* v_fst_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_569_ = lean_unsigned_to_nat(0u);
v___x_570_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___closed__2));
v___x_571_ = lean_string_utf8_byte_size(v_s_567_);
v___x_572_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg(v_sep_568_, v___x_571_, v_s_567_, v___x_569_, v___x_570_);
v_snd_573_ = lean_ctor_get(v___x_572_, 1);
lean_inc(v_snd_573_);
v_fst_574_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_fst_574_);
lean_dec_ref(v___x_572_);
v_fst_575_ = lean_ctor_get(v_snd_573_, 0);
lean_inc(v_fst_575_);
lean_dec(v_snd_573_);
v___x_576_ = lean_array_push(v_fst_574_, v_fst_575_);
v___x_577_ = lean_array_to_list(v___x_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes___boxed(lean_object* v_s_578_, lean_object* v_sep_579_){
_start:
{
uint32_t v_sep_boxed_580_; lean_object* v_res_581_; 
v_sep_boxed_580_ = lean_unbox_uint32(v_sep_579_);
lean_dec(v_sep_579_);
v_res_581_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v_s_578_, v_sep_boxed_580_);
lean_dec_ref(v_s_578_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0(uint32_t v_sep_582_, lean_object* v___x_583_, lean_object* v___x_584_, lean_object* v_s_585_, lean_object* v_inst_586_, lean_object* v_R_587_, lean_object* v_a_588_, lean_object* v_b_589_, lean_object* v_c_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg(v_sep_582_, v___x_584_, v_s_585_, v_a_588_, v_b_589_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___boxed(lean_object* v_sep_592_, lean_object* v___x_593_, lean_object* v___x_594_, lean_object* v_s_595_, lean_object* v_inst_596_, lean_object* v_R_597_, lean_object* v_a_598_, lean_object* v_b_599_, lean_object* v_c_600_){
_start:
{
uint32_t v_sep_boxed_601_; lean_object* v_res_602_; 
v_sep_boxed_601_ = lean_unbox_uint32(v_sep_592_);
lean_dec(v_sep_592_);
v_res_602_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0(v_sep_boxed_601_, v___x_593_, v___x_594_, v_s_595_, v_inst_596_, v_R_597_, v_a_598_, v_b_599_, v_c_600_);
lean_dec_ref(v_s_595_);
lean_dec(v___x_594_);
lean_dec_ref(v___x_593_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1(lean_object* v_as_603_, size_t v_i_604_, size_t v_stop_605_, lean_object* v_b_606_){
_start:
{
lean_object* v___y_608_; uint8_t v___x_612_; 
v___x_612_ = lean_usize_dec_eq(v_i_604_, v_stop_605_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_613_ = lean_array_uget_borrowed(v_as_603_, v_i_604_);
v___x_614_ = lean_string_utf8_byte_size(v___x_613_);
v___x_615_ = lean_unsigned_to_nat(0u);
v___x_616_ = lean_nat_dec_eq(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
lean_inc(v___x_613_);
v___x_617_ = lean_array_push(v_b_606_, v___x_613_);
v___y_608_ = v___x_617_;
goto v___jp_607_;
}
else
{
v___y_608_ = v_b_606_;
goto v___jp_607_;
}
}
else
{
return v_b_606_;
}
v___jp_607_:
{
size_t v___x_609_; size_t v___x_610_; 
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_add(v_i_604_, v___x_609_);
v_i_604_ = v___x_610_;
v_b_606_ = v___y_608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1___boxed(lean_object* v_as_618_, lean_object* v_i_619_, lean_object* v_stop_620_, lean_object* v_b_621_){
_start:
{
size_t v_i_boxed_622_; size_t v_stop_boxed_623_; lean_object* v_res_624_; 
v_i_boxed_622_ = lean_unbox_usize(v_i_619_);
lean_dec(v_i_619_);
v_stop_boxed_623_ = lean_unbox_usize(v_stop_620_);
lean_dec(v_stop_620_);
v_res_624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1(v_as_618_, v_i_boxed_622_, v_stop_boxed_623_, v_b_621_);
lean_dec_ref(v_as_618_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0(size_t v_sz_625_, size_t v_i_626_, lean_object* v_bs_627_){
_start:
{
uint8_t v___x_628_; 
v___x_628_ = lean_usize_dec_lt(v_i_626_, v_sz_625_);
if (v___x_628_ == 0)
{
return v_bs_627_;
}
else
{
lean_object* v_v_629_; lean_object* v___x_630_; lean_object* v_bs_x27_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; size_t v___x_636_; size_t v___x_637_; lean_object* v___x_638_; 
v_v_629_ = lean_array_uget(v_bs_627_, v_i_626_);
v___x_630_ = lean_unsigned_to_nat(0u);
v_bs_x27_631_ = lean_array_uset(v_bs_627_, v_i_626_, v___x_630_);
v___x_632_ = lean_string_utf8_byte_size(v_v_629_);
v___x_633_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_633_, 0, v_v_629_);
lean_ctor_set(v___x_633_, 1, v___x_630_);
lean_ctor_set(v___x_633_, 2, v___x_632_);
v___x_634_ = l_String_Slice_trimAscii(v___x_633_);
v___x_635_ = l_String_Slice_toString(v___x_634_);
lean_dec_ref(v___x_634_);
v___x_636_ = ((size_t)1ULL);
v___x_637_ = lean_usize_add(v_i_626_, v___x_636_);
v___x_638_ = lean_array_uset(v_bs_x27_631_, v_i_626_, v___x_635_);
v_i_626_ = v___x_637_;
v_bs_627_ = v___x_638_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0___boxed(lean_object* v_sz_640_, lean_object* v_i_641_, lean_object* v_bs_642_){
_start:
{
size_t v_sz_boxed_643_; size_t v_i_boxed_644_; lean_object* v_res_645_; 
v_sz_boxed_643_ = lean_unbox_usize(v_sz_640_);
lean_dec(v_sz_640_);
v_i_boxed_644_ = lean_unbox_usize(v_i_641_);
lean_dec(v_i_641_);
v_res_645_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0(v_sz_boxed_643_, v_i_boxed_644_, v_bs_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2(lean_object* v_as_646_, size_t v_i_647_, size_t v_stop_648_, lean_object* v_b_649_){
_start:
{
lean_object* v___y_651_; uint8_t v___x_655_; 
v___x_655_ = lean_usize_dec_eq(v_i_647_, v_stop_648_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; uint32_t v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; size_t v_sz_660_; size_t v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_656_ = lean_array_uget_borrowed(v_as_646_, v_i_647_);
v___x_657_ = 44;
v___x_658_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v___x_656_, v___x_657_);
v___x_659_ = lean_array_mk(v___x_658_);
v_sz_660_ = lean_array_size(v___x_659_);
v___x_661_ = ((size_t)0ULL);
v___x_662_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_Header_TransferEncoding_joinElements_spec__0(v_sz_660_, v___x_661_, v___x_659_);
v___x_663_ = lean_unsigned_to_nat(0u);
v___x_664_ = lean_array_get_size(v___x_662_);
v___x_665_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_666_ = lean_nat_dec_lt(v___x_663_, v___x_664_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; 
lean_dec_ref(v___x_662_);
v___x_667_ = l_Array_append___redArg(v_b_649_, v___x_665_);
v___y_651_ = v___x_667_;
goto v___jp_650_;
}
else
{
size_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_668_ = lean_usize_of_nat(v___x_664_);
v___x_669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__1(v___x_662_, v___x_661_, v___x_668_, v___x_665_);
lean_dec_ref(v___x_662_);
v___x_670_ = l_Array_append___redArg(v_b_649_, v___x_669_);
lean_dec_ref(v___x_669_);
v___y_651_ = v___x_670_;
goto v___jp_650_;
}
}
else
{
return v_b_649_;
}
v___jp_650_:
{
size_t v___x_652_; size_t v___x_653_; 
v___x_652_ = ((size_t)1ULL);
v___x_653_ = lean_usize_add(v_i_647_, v___x_652_);
v_i_647_ = v___x_653_;
v_b_649_ = v___y_651_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2___boxed(lean_object* v_as_671_, lean_object* v_i_672_, lean_object* v_stop_673_, lean_object* v_b_674_){
_start:
{
size_t v_i_boxed_675_; size_t v_stop_boxed_676_; lean_object* v_res_677_; 
v_i_boxed_675_ = lean_unbox_usize(v_i_672_);
lean_dec(v_i_672_);
v_stop_boxed_676_ = lean_unbox_usize(v_stop_673_);
lean_dec(v_stop_673_);
v_res_677_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2(v_as_671_, v_i_boxed_675_, v_stop_boxed_676_, v_b_674_);
lean_dec_ref(v_as_671_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_joinElements(lean_object* v_values_681_){
_start:
{
lean_object* v___y_683_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_687_ = lean_unsigned_to_nat(0u);
v___x_688_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_joinElements___closed__1));
v___x_689_ = lean_array_get_size(v_values_681_);
v___x_690_ = lean_nat_dec_lt(v___x_687_, v___x_689_);
if (v___x_690_ == 0)
{
v___y_683_ = v___x_688_;
goto v___jp_682_;
}
else
{
size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((size_t)0ULL);
v___x_692_ = lean_usize_of_nat(v___x_689_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_joinElements_spec__2(v_values_681_, v___x_691_, v___x_692_, v___x_688_);
v___y_683_ = v___x_693_;
goto v___jp_682_;
}
v___jp_682_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_684_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_joinElements___closed__0));
v___x_685_ = lean_array_to_list(v___y_683_);
v___x_686_ = l_String_intercalate(v___x_684_, v___x_685_);
return v___x_686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_joinElements___boxed(lean_object* v_values_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Std_Http_Header_TransferEncoding_joinElements(v_values_694_);
lean_dec_ref(v_values_694_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg(){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___closed__0));
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___boxed(lean_object* v___dummy_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg();
return v_res_701_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0(void){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg();
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0(lean_object* v_s_703_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___boxed(lean_object* v_s_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0(v_s_705_);
lean_dec_ref(v_s_705_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(lean_object* v_param_707_, lean_object* v___x_708_, lean_object* v___x_709_, lean_object* v_a_710_, lean_object* v_b_711_){
_start:
{
lean_object* v_it_713_; lean_object* v_startInclusive_714_; lean_object* v_endExclusive_715_; 
if (!lean_is_scalar(v_a_710_))
{
lean_object* v_currPos_720_; lean_object* v_searcher_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_744_; 
v_currPos_720_ = lean_ctor_get(v_a_710_, 0);
v_searcher_721_ = lean_ctor_get(v_a_710_, 1);
v_isSharedCheck_744_ = !lean_is_exclusive(v_a_710_);
if (v_isSharedCheck_744_ == 0)
{
v___x_723_ = v_a_710_;
v_isShared_724_ = v_isSharedCheck_744_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_searcher_721_);
lean_inc(v_currPos_720_);
lean_dec(v_a_710_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_744_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
uint8_t v_decide_725_; 
v_decide_725_ = lean_nat_dec_eq(v_searcher_721_, v___x_709_);
if (v_decide_725_ == 0)
{
uint32_t v___x_726_; uint32_t v___x_727_; uint8_t v___x_728_; 
v___x_726_ = 61;
v___x_727_ = lean_string_utf8_get_fast(v_param_707_, v_searcher_721_);
v___x_728_ = lean_uint32_dec_eq(v___x_727_, v___x_726_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_729_ = lean_string_utf8_next_fast(v_param_707_, v_searcher_721_);
lean_dec(v_searcher_721_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v___x_729_);
v___x_731_ = v___x_723_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_currPos_720_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v___x_729_);
v___x_731_ = v_reuseFailAlloc_733_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
v_a_710_ = v___x_731_;
goto _start;
}
}
else
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v_slice_737_; lean_object* v_nextIt_739_; 
v___x_734_ = lean_string_utf8_next_fast(v_param_707_, v_searcher_721_);
v___x_735_ = lean_nat_sub(v___x_734_, v_searcher_721_);
v___x_736_ = lean_nat_add(v_searcher_721_, v___x_735_);
lean_dec(v___x_735_);
v_slice_737_ = l_String_Slice_subslice_x21(v___x_708_, v_currPos_720_, v_searcher_721_);
lean_inc(v___x_736_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v___x_736_);
lean_ctor_set(v___x_723_, 0, v___x_736_);
v_nextIt_739_ = v___x_723_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v___x_736_);
v_nextIt_739_ = v_reuseFailAlloc_742_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v_startInclusive_740_; lean_object* v_endExclusive_741_; 
v_startInclusive_740_ = lean_ctor_get(v_slice_737_, 0);
lean_inc(v_startInclusive_740_);
v_endExclusive_741_ = lean_ctor_get(v_slice_737_, 1);
lean_inc(v_endExclusive_741_);
lean_dec_ref(v_slice_737_);
v_it_713_ = v_nextIt_739_;
v_startInclusive_714_ = v_startInclusive_740_;
v_endExclusive_715_ = v_endExclusive_741_;
goto v___jp_712_;
}
}
}
else
{
lean_object* v___x_743_; 
lean_del_object(v___x_723_);
lean_dec(v_searcher_721_);
v___x_743_ = lean_box(1);
lean_inc(v___x_709_);
v_it_713_ = v___x_743_;
v_startInclusive_714_ = v_currPos_720_;
v_endExclusive_715_ = v___x_709_;
goto v___jp_712_;
}
}
}
else
{
lean_dec(v___x_709_);
lean_dec_ref(v_param_707_);
return v_b_711_;
}
v___jp_712_:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
lean_inc_ref(v_param_707_);
v___x_716_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_716_, 0, v_param_707_);
lean_ctor_set(v___x_716_, 1, v_startInclusive_714_);
lean_ctor_set(v___x_716_, 2, v_endExclusive_715_);
v___x_717_ = l_String_Slice_toString(v___x_716_);
lean_dec_ref_known(v___x_716_, 3);
v___x_718_ = lean_array_push(v_b_711_, v___x_717_);
v_a_710_ = v_it_713_;
v_b_711_ = v___x_718_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg___boxed(lean_object* v_param_745_, lean_object* v___x_746_, lean_object* v___x_747_, lean_object* v_a_748_, lean_object* v_b_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_745_, v___x_746_, v___x_747_, v_a_748_, v_b_749_);
lean_dec_ref(v___x_746_);
return v_res_750_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(lean_object* v_param_752_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_string_utf8_byte_size(v_param_752_);
lean_inc_ref(v_param_752_);
v___x_755_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_755_, 0, v_param_752_);
lean_ctor_set(v___x_755_, 1, v___x_753_);
lean_ctor_set(v___x_755_, 2, v___x_754_);
v___x_756_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0);
v___x_757_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_758_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_752_, v___x_755_, v___x_754_, v___x_756_, v___x_757_);
lean_dec_ref_known(v___x_755_, 3);
v___x_759_ = lean_array_to_list(v___x_758_);
if (lean_obj_tag(v___x_759_) == 1)
{
lean_object* v_tail_760_; 
v_tail_760_ = lean_ctor_get(v___x_759_, 1);
lean_inc(v_tail_760_);
if (lean_obj_tag(v_tail_760_) == 1)
{
lean_object* v_head_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; uint8_t v___x_766_; 
v_head_761_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_head_761_);
lean_dec_ref_known(v___x_759_, 2);
v___x_762_ = lean_string_utf8_byte_size(v_head_761_);
v___x_763_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_763_, 0, v_head_761_);
lean_ctor_set(v___x_763_, 1, v___x_753_);
lean_ctor_set(v___x_763_, 2, v___x_762_);
v___x_764_ = l_String_Slice_trimAscii(v___x_763_);
v___x_765_ = l_String_Slice_toString(v___x_764_);
lean_dec_ref(v___x_764_);
v___x_766_ = l_Std_Http_Internal_isTokenImpl(v___x_765_);
if (v___x_766_ == 0)
{
lean_dec_ref_known(v_tail_760_, 2);
return v___x_766_;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v_value_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_767_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___closed__0));
v___x_768_ = l_String_intercalate(v___x_767_, v_tail_760_);
v___x_769_ = lean_string_utf8_byte_size(v___x_768_);
v___x_770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_770_, 0, v___x_768_);
lean_ctor_set(v___x_770_, 1, v___x_753_);
lean_ctor_set(v___x_770_, 2, v___x_769_);
v___x_771_ = l_String_Slice_trimAscii(v___x_770_);
v_value_772_ = l_String_Slice_toString(v___x_771_);
lean_dec_ref(v___x_771_);
v___x_773_ = lean_string_utf8_byte_size(v_value_772_);
v___x_774_ = lean_nat_dec_eq(v___x_773_, v___x_753_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; 
v___x_775_ = l_Std_Http_Internal_unquoteHttpString_x3f(v_value_772_);
if (!lean_is_scalar(v___x_775_))
{
lean_dec_ref_known(v___x_775_, 1);
return v___x_766_;
}
else
{
return v___x_774_;
}
}
else
{
uint8_t v___x_776_; 
lean_dec_ref(v_value_772_);
v___x_776_ = 0;
return v___x_776_;
}
}
}
else
{
uint8_t v___x_777_; 
lean_dec_ref_known(v___x_759_, 2);
lean_dec(v_tail_760_);
v___x_777_ = 0;
return v___x_777_;
}
}
else
{
uint8_t v___x_778_; 
lean_dec(v___x_759_);
v___x_778_ = 0;
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___boxed(lean_object* v_param_779_){
_start:
{
uint8_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(v_param_779_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1(lean_object* v_param_782_, lean_object* v___x_783_, lean_object* v___x_784_, lean_object* v_inst_785_, lean_object* v_R_786_, lean_object* v_a_787_, lean_object* v_b_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_782_, v___x_783_, v___x_784_, v_a_787_, v_b_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___boxed(lean_object* v_param_790_, lean_object* v___x_791_, lean_object* v___x_792_, lean_object* v_inst_793_, lean_object* v_R_794_, lean_object* v_a_795_, lean_object* v_b_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1(v_param_790_, v___x_791_, v___x_792_, v_inst_793_, v_R_794_, v_a_795_, v_b_796_);
lean_dec_ref(v___x_791_);
return v_res_797_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(lean_object* v_s_798_, lean_object* v_i_799_, lean_object* v_j_800_){
_start:
{
uint32_t v___y_806_; uint32_t v___y_812_; uint8_t v___y_818_; uint8_t v___x_854_; 
v___x_854_ = lean_nat_dec_lt(v_i_799_, v_j_800_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
lean_dec(v_i_799_);
v___x_855_ = 1;
return v___x_855_;
}
else
{
lean_object* v___x_856_; uint8_t v___x_857_; 
v___x_856_ = lean_string_utf8_byte_size(v_s_798_);
v___x_857_ = lean_nat_dec_lt(v_i_799_, v___x_856_);
if (v___x_857_ == 0)
{
uint8_t v___x_858_; 
v___x_858_ = 0;
v___y_818_ = v___x_858_;
goto v___jp_817_;
}
else
{
uint8_t v___x_859_; 
lean_inc(v_i_799_);
v___x_859_ = lean_string_get_byte_fast(v_s_798_, v_i_799_);
v___y_818_ = v___x_859_;
goto v___jp_817_;
}
}
v___jp_801_:
{
lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_802_ = lean_unsigned_to_nat(1u);
v___x_803_ = lean_nat_add(v_i_799_, v___x_802_);
lean_dec(v_i_799_);
v_i_799_ = v___x_803_;
goto _start;
}
v___jp_805_:
{
uint32_t v___x_807_; uint8_t v___x_808_; 
v___x_807_ = 97;
v___x_808_ = lean_uint32_dec_le(v___x_807_, v___y_806_);
if (v___x_808_ == 0)
{
lean_dec(v_i_799_);
return v___x_808_;
}
else
{
uint32_t v___x_809_; uint8_t v___x_810_; 
v___x_809_ = 122;
v___x_810_ = lean_uint32_dec_le(v___y_806_, v___x_809_);
if (v___x_810_ == 0)
{
lean_dec(v_i_799_);
return v___x_810_;
}
else
{
goto v___jp_801_;
}
}
}
v___jp_811_:
{
uint32_t v___x_813_; uint8_t v___x_814_; 
v___x_813_ = 65;
v___x_814_ = lean_uint32_dec_le(v___x_813_, v___y_812_);
if (v___x_814_ == 0)
{
v___y_806_ = v___y_812_;
goto v___jp_805_;
}
else
{
uint32_t v___x_815_; uint8_t v___x_816_; 
v___x_815_ = 90;
v___x_816_ = lean_uint32_dec_le(v___y_812_, v___x_815_);
if (v___x_816_ == 0)
{
v___y_806_ = v___y_812_;
goto v___jp_805_;
}
else
{
goto v___jp_801_;
}
}
}
v___jp_817_:
{
uint32_t v___x_819_; uint32_t v___x_820_; uint8_t v___x_821_; 
v___x_819_ = lean_uint8_to_uint32(v___y_818_);
v___x_820_ = 33;
v___x_821_ = lean_uint32_dec_eq(v___x_819_, v___x_820_);
if (v___x_821_ == 0)
{
uint32_t v___x_822_; uint8_t v___x_823_; 
v___x_822_ = 35;
v___x_823_ = lean_uint32_dec_eq(v___x_819_, v___x_822_);
if (v___x_823_ == 0)
{
uint32_t v___x_824_; uint8_t v___x_825_; 
v___x_824_ = 36;
v___x_825_ = lean_uint32_dec_eq(v___x_819_, v___x_824_);
if (v___x_825_ == 0)
{
uint32_t v___x_826_; uint8_t v___x_827_; 
v___x_826_ = 37;
v___x_827_ = lean_uint32_dec_eq(v___x_819_, v___x_826_);
if (v___x_827_ == 0)
{
uint32_t v___x_828_; uint8_t v___x_829_; 
v___x_828_ = 38;
v___x_829_ = lean_uint32_dec_eq(v___x_819_, v___x_828_);
if (v___x_829_ == 0)
{
uint32_t v___x_830_; uint8_t v___x_831_; 
v___x_830_ = 39;
v___x_831_ = lean_uint32_dec_eq(v___x_819_, v___x_830_);
if (v___x_831_ == 0)
{
uint32_t v___x_832_; uint8_t v___x_833_; 
v___x_832_ = 42;
v___x_833_ = lean_uint32_dec_eq(v___x_819_, v___x_832_);
if (v___x_833_ == 0)
{
uint32_t v___x_834_; uint8_t v___x_835_; 
v___x_834_ = 43;
v___x_835_ = lean_uint32_dec_eq(v___x_819_, v___x_834_);
if (v___x_835_ == 0)
{
uint32_t v___x_836_; uint8_t v___x_837_; 
v___x_836_ = 45;
v___x_837_ = lean_uint32_dec_eq(v___x_819_, v___x_836_);
if (v___x_837_ == 0)
{
uint32_t v___x_838_; uint8_t v___x_839_; 
v___x_838_ = 46;
v___x_839_ = lean_uint32_dec_eq(v___x_819_, v___x_838_);
if (v___x_839_ == 0)
{
uint32_t v___x_840_; uint8_t v___x_841_; 
v___x_840_ = 94;
v___x_841_ = lean_uint32_dec_eq(v___x_819_, v___x_840_);
if (v___x_841_ == 0)
{
uint32_t v___x_842_; uint8_t v___x_843_; 
v___x_842_ = 95;
v___x_843_ = lean_uint32_dec_eq(v___x_819_, v___x_842_);
if (v___x_843_ == 0)
{
uint32_t v___x_844_; uint8_t v___x_845_; 
v___x_844_ = 96;
v___x_845_ = lean_uint32_dec_eq(v___x_819_, v___x_844_);
if (v___x_845_ == 0)
{
uint32_t v___x_846_; uint8_t v___x_847_; 
v___x_846_ = 124;
v___x_847_ = lean_uint32_dec_eq(v___x_819_, v___x_846_);
if (v___x_847_ == 0)
{
uint32_t v___x_848_; uint8_t v___x_849_; 
v___x_848_ = 126;
v___x_849_ = lean_uint32_dec_eq(v___x_819_, v___x_848_);
if (v___x_849_ == 0)
{
uint32_t v___x_850_; uint8_t v___x_851_; 
v___x_850_ = 48;
v___x_851_ = lean_uint32_dec_le(v___x_850_, v___x_819_);
if (v___x_851_ == 0)
{
v___y_812_ = v___x_819_;
goto v___jp_811_;
}
else
{
uint32_t v___x_852_; uint8_t v___x_853_; 
v___x_852_ = 57;
v___x_853_ = lean_uint32_dec_le(v___x_819_, v___x_852_);
if (v___x_853_ == 0)
{
v___y_812_ = v___x_819_;
goto v___jp_811_;
}
else
{
goto v___jp_801_;
}
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
else
{
goto v___jp_801_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0___boxed(lean_object* v_s_860_, lean_object* v_i_861_, lean_object* v_j_862_){
_start:
{
uint8_t v_res_863_; lean_object* v_r_864_; 
v_res_863_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(v_s_860_, v_i_861_, v_j_862_);
lean_dec(v_j_862_);
lean_dec_ref(v_s_860_);
v_r_864_ = lean_box(v_res_863_);
return v_r_864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(lean_object* v_s_865_, lean_object* v_start_866_, lean_object* v_acc_867_){
_start:
{
uint8_t v___x_868_; lean_object* v_stop_869_; lean_object* v___y_871_; lean_object* v_a_878_; lean_object* v_b_879_; uint8_t v___x_880_; 
v___x_868_ = 44;
lean_inc(v_start_866_);
v_stop_869_ = l_Std_Http_Internal_Bytes_findByte(v_s_865_, v___x_868_, v_start_866_);
v_a_878_ = l_Std_Http_Internal_Bytes_skipWhitespace(v_s_865_, v_start_866_, v_stop_869_);
lean_inc(v_stop_869_);
v_b_879_ = l_Std_Http_Internal_Bytes_skipWhitespaceBack(v_s_865_, v_a_878_, v_stop_869_);
v___x_880_ = lean_nat_dec_lt(v_a_878_, v_b_879_);
if (v___x_880_ == 0)
{
goto v___jp_881_;
}
else
{
uint8_t v___x_886_; 
lean_inc(v_a_878_);
v___x_886_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(v_s_865_, v_a_878_, v_b_879_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; 
lean_dec(v_b_879_);
lean_dec(v_a_878_);
lean_dec(v_stop_869_);
lean_dec_ref(v_acc_867_);
v___x_887_ = lean_box(0);
return v___x_887_;
}
else
{
goto v___jp_881_;
}
}
v___jp_870_:
{
lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_872_ = lean_string_utf8_byte_size(v_s_865_);
v___x_873_ = lean_nat_dec_lt(v_stop_869_, v___x_872_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; 
lean_dec(v_stop_869_);
v___x_874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_874_, 0, v___y_871_);
return v___x_874_;
}
else
{
lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_875_ = lean_unsigned_to_nat(1u);
v___x_876_ = lean_nat_add(v_stop_869_, v___x_875_);
lean_dec(v_stop_869_);
v_start_866_ = v___x_876_;
v_acc_867_ = v___y_871_;
goto _start;
}
}
v___jp_881_:
{
if (v___x_880_ == 0)
{
lean_dec(v_b_879_);
lean_dec(v_a_878_);
v___y_871_ = v_acc_867_;
goto v___jp_870_;
}
else
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_882_ = lean_string_utf8_extract(v_s_865_, v_a_878_, v_b_879_);
lean_dec(v_b_879_);
lean_dec(v_a_878_);
v___x_883_ = lean_unsigned_to_nat(0u);
v___x_884_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_882_, v___x_883_);
v___x_885_ = lean_array_push(v_acc_867_, v___x_884_);
v___y_871_ = v___x_885_;
goto v___jp_870_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names___boxed(lean_object* v_s_888_, lean_object* v_start_889_, lean_object* v_acc_890_){
_start:
{
lean_object* v_res_891_; 
v_res_891_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(v_s_888_, v_start_889_, v_acc_890_);
lean_dec_ref(v_s_888_);
return v_res_891_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(lean_object* v_x_892_){
_start:
{
if (!lean_is_scalar(v_x_892_))
{
lean_object* v_head_894_; lean_object* v_tail_895_; uint8_t v___x_896_; 
v_head_894_ = lean_ctor_get(v_x_892_, 0);
lean_inc(v_head_894_);
v_tail_895_ = lean_ctor_get(v_x_892_, 1);
lean_inc(v_tail_895_);
lean_dec_ref_known(v_x_892_, 2);
v___x_896_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(v_head_894_);
if (v___x_896_ == 0)
{
lean_dec(v_tail_895_);
return v___x_896_;
}
else
{
v_x_892_ = v_tail_895_;
goto _start;
}
}
else
{
uint8_t v___x_893_; 
v___x_893_ = 1;
return v___x_893_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0___boxed(lean_object* v_x_898_){
_start:
{
uint8_t v_res_899_; lean_object* v_r_900_; 
v_res_899_ = l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(v_x_898_);
v_r_900_ = lean_box(v_res_899_);
return v_r_900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(lean_object* v_as_901_, size_t v_i_902_, size_t v_stop_903_, lean_object* v_b_904_){
_start:
{
lean_object* v_val_906_; lean_object* v_val_911_; uint8_t v___x_913_; 
v___x_913_ = lean_usize_dec_eq(v_i_902_, v_stop_903_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v_startInclusive_919_; lean_object* v_endExclusive_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_946_; 
v___x_914_ = lean_array_uget_borrowed(v_as_901_, v_i_902_);
v___x_915_ = lean_unsigned_to_nat(0u);
v___x_916_ = lean_string_utf8_byte_size(v___x_914_);
lean_inc(v___x_914_);
v___x_917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_917_, 0, v___x_914_);
lean_ctor_set(v___x_917_, 1, v___x_915_);
lean_ctor_set(v___x_917_, 2, v___x_916_);
v___x_918_ = l_String_Slice_trimAscii(v___x_917_);
v_startInclusive_919_ = lean_ctor_get(v___x_918_, 1);
v_endExclusive_920_ = lean_ctor_get(v___x_918_, 2);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_946_ == 0)
{
lean_object* v_unused_947_; 
v_unused_947_ = lean_ctor_get(v___x_918_, 0);
lean_dec(v_unused_947_);
v___x_922_ = v___x_918_;
v_isShared_923_ = v_isSharedCheck_946_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_endExclusive_920_);
lean_inc(v_startInclusive_919_);
lean_dec(v___x_918_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_946_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_924_ = lean_nat_sub(v_endExclusive_920_, v_startInclusive_919_);
lean_dec(v_startInclusive_919_);
lean_dec(v_endExclusive_920_);
v___x_925_ = lean_nat_dec_eq(v___x_924_, v___x_915_);
lean_dec(v___x_924_);
if (v___x_925_ == 0)
{
uint32_t v___x_926_; lean_object* v___x_927_; 
v___x_926_ = 59;
v___x_927_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v___x_914_, v___x_926_);
if (lean_obj_tag(v___x_927_) == 1)
{
lean_object* v_head_928_; lean_object* v_tail_929_; lean_object* v___x_930_; lean_object* v___x_932_; 
v_head_928_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_head_928_);
v_tail_929_ = lean_ctor_get(v___x_927_, 1);
lean_inc(v_tail_929_);
lean_dec_ref_known(v___x_927_, 2);
v___x_930_ = lean_string_utf8_byte_size(v_head_928_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 2, v___x_930_);
lean_ctor_set(v___x_922_, 1, v___x_915_);
lean_ctor_set(v___x_922_, 0, v_head_928_);
v___x_932_ = v___x_922_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_head_928_);
lean_ctor_set(v_reuseFailAlloc_944_, 1, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_944_, 2, v___x_930_);
v___x_932_ = v_reuseFailAlloc_944_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v_name_935_; uint8_t v___x_936_; 
v___x_933_ = l_String_Slice_trimAscii(v___x_932_);
v___x_934_ = l_String_Slice_toString(v___x_933_);
lean_dec_ref(v___x_933_);
v_name_935_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_934_, v___x_915_);
lean_inc_ref(v_name_935_);
v___x_936_ = l_Std_Http_Internal_isTokenImpl(v_name_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; 
lean_dec_ref(v_name_935_);
lean_dec(v_tail_929_);
lean_dec_ref(v_b_904_);
v___x_937_ = lean_box(0);
return v___x_937_;
}
else
{
uint8_t v___x_938_; 
lean_inc(v_tail_929_);
v___x_938_ = l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(v_tail_929_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; 
lean_dec_ref(v_name_935_);
lean_dec(v_tail_929_);
lean_dec_ref(v_b_904_);
v___x_939_ = lean_box(0);
return v___x_939_;
}
else
{
uint8_t v___x_940_; 
v___x_940_ = l_List_isEmpty___redArg(v_tail_929_);
lean_dec(v_tail_929_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_941_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0));
v___x_942_ = lean_string_dec_eq(v_name_935_, v___x_941_);
if (v___x_942_ == 0)
{
v_val_911_ = v_name_935_;
goto v___jp_910_;
}
else
{
lean_object* v___x_943_; 
lean_dec_ref(v_name_935_);
lean_dec_ref(v_b_904_);
v___x_943_ = lean_box(0);
return v___x_943_;
}
}
else
{
v_val_911_ = v_name_935_;
goto v___jp_910_;
}
}
}
}
}
else
{
lean_object* v___x_945_; 
lean_dec(v___x_927_);
lean_del_object(v___x_922_);
lean_dec_ref(v_b_904_);
v___x_945_ = lean_box(0);
return v___x_945_;
}
}
else
{
lean_del_object(v___x_922_);
v_val_906_ = v_b_904_;
goto v___jp_905_;
}
}
}
else
{
lean_object* v___x_948_; 
v___x_948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_948_, 0, v_b_904_);
return v___x_948_;
}
v___jp_905_:
{
size_t v___x_907_; size_t v___x_908_; 
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_add(v_i_902_, v___x_907_);
v_i_902_ = v___x_908_;
v_b_904_ = v_val_906_;
goto _start;
}
v___jp_910_:
{
lean_object* v___x_912_; 
v___x_912_ = lean_array_push(v_b_904_, v_val_911_);
v_val_906_ = v___x_912_;
goto v___jp_905_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2___boxed(lean_object* v_as_949_, lean_object* v_i_950_, lean_object* v_stop_951_, lean_object* v_b_952_){
_start:
{
size_t v_i_boxed_953_; size_t v_stop_boxed_954_; lean_object* v_res_955_; 
v_i_boxed_953_ = lean_unbox_usize(v_i_950_);
lean_dec(v_i_950_);
v_stop_boxed_954_ = lean_unbox_usize(v_stop_951_);
lean_dec(v_stop_951_);
v_res_955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_949_, v_i_boxed_953_, v_stop_boxed_954_, v_b_952_);
lean_dec_ref(v_as_949_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(lean_object* v_as_958_, lean_object* v_start_959_, lean_object* v_stop_960_){
_start:
{
lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_961_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_962_ = lean_nat_dec_lt(v_start_959_, v_stop_960_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; 
v___x_963_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_963_;
}
else
{
lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_964_ = lean_array_get_size(v_as_958_);
v___x_965_ = lean_nat_dec_le(v_stop_960_, v___x_964_);
if (v___x_965_ == 0)
{
uint8_t v___x_966_; 
v___x_966_ = lean_nat_dec_lt(v_start_959_, v___x_964_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; 
v___x_967_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_967_;
}
else
{
size_t v___x_968_; size_t v___x_969_; lean_object* v___x_970_; 
v___x_968_ = lean_usize_of_nat(v_start_959_);
v___x_969_ = lean_usize_of_nat(v___x_964_);
v___x_970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_958_, v___x_968_, v___x_969_, v___x_961_);
return v___x_970_;
}
}
else
{
size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_usize_of_nat(v_start_959_);
v___x_972_ = lean_usize_of_nat(v_stop_960_);
v___x_973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_958_, v___x_971_, v___x_972_, v___x_961_);
return v___x_973_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___boxed(lean_object* v_as_974_, lean_object* v_start_975_, lean_object* v_stop_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(v_as_974_, v_start_975_, v_stop_976_);
lean_dec(v_stop_976_);
lean_dec(v_start_975_);
lean_dec_ref(v_as_974_);
return v_res_977_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(lean_object* v_s_978_, lean_object* v_i_979_){
_start:
{
lean_object* v___x_984_; uint8_t v___x_985_; 
v___x_984_ = lean_string_utf8_byte_size(v_s_978_);
v___x_985_ = lean_nat_dec_lt(v_i_979_, v___x_984_);
if (v___x_985_ == 0)
{
uint8_t v___x_986_; 
lean_dec(v_i_979_);
v___x_986_ = 1;
return v___x_986_;
}
else
{
uint8_t v___x_987_; uint32_t v___x_995_; uint32_t v___x_1006_; uint8_t v___x_1007_; 
lean_inc(v_i_979_);
v___x_987_ = lean_string_get_byte_fast(v_s_978_, v_i_979_);
v___x_995_ = lean_uint8_to_uint32(v___x_987_);
v___x_1006_ = 33;
v___x_1007_ = lean_uint32_dec_eq(v___x_995_, v___x_1006_);
if (v___x_1007_ == 0)
{
uint32_t v___x_1008_; uint8_t v___x_1009_; 
v___x_1008_ = 35;
v___x_1009_ = lean_uint32_dec_eq(v___x_995_, v___x_1008_);
if (v___x_1009_ == 0)
{
uint32_t v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = 36;
v___x_1011_ = lean_uint32_dec_eq(v___x_995_, v___x_1010_);
if (v___x_1011_ == 0)
{
uint32_t v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = 37;
v___x_1013_ = lean_uint32_dec_eq(v___x_995_, v___x_1012_);
if (v___x_1013_ == 0)
{
uint32_t v___x_1014_; uint8_t v___x_1015_; 
v___x_1014_ = 38;
v___x_1015_ = lean_uint32_dec_eq(v___x_995_, v___x_1014_);
if (v___x_1015_ == 0)
{
uint32_t v___x_1016_; uint8_t v___x_1017_; 
v___x_1016_ = 39;
v___x_1017_ = lean_uint32_dec_eq(v___x_995_, v___x_1016_);
if (v___x_1017_ == 0)
{
uint32_t v___x_1018_; uint8_t v___x_1019_; 
v___x_1018_ = 42;
v___x_1019_ = lean_uint32_dec_eq(v___x_995_, v___x_1018_);
if (v___x_1019_ == 0)
{
uint32_t v___x_1020_; uint8_t v___x_1021_; 
v___x_1020_ = 43;
v___x_1021_ = lean_uint32_dec_eq(v___x_995_, v___x_1020_);
if (v___x_1021_ == 0)
{
uint32_t v___x_1022_; uint8_t v___x_1023_; 
v___x_1022_ = 45;
v___x_1023_ = lean_uint32_dec_eq(v___x_995_, v___x_1022_);
if (v___x_1023_ == 0)
{
uint32_t v___x_1024_; uint8_t v___x_1025_; 
v___x_1024_ = 46;
v___x_1025_ = lean_uint32_dec_eq(v___x_995_, v___x_1024_);
if (v___x_1025_ == 0)
{
uint32_t v___x_1026_; uint8_t v___x_1027_; 
v___x_1026_ = 94;
v___x_1027_ = lean_uint32_dec_eq(v___x_995_, v___x_1026_);
if (v___x_1027_ == 0)
{
uint32_t v___x_1028_; uint8_t v___x_1029_; 
v___x_1028_ = 95;
v___x_1029_ = lean_uint32_dec_eq(v___x_995_, v___x_1028_);
if (v___x_1029_ == 0)
{
uint32_t v___x_1030_; uint8_t v___x_1031_; 
v___x_1030_ = 96;
v___x_1031_ = lean_uint32_dec_eq(v___x_995_, v___x_1030_);
if (v___x_1031_ == 0)
{
uint32_t v___x_1032_; uint8_t v___x_1033_; 
v___x_1032_ = 124;
v___x_1033_ = lean_uint32_dec_eq(v___x_995_, v___x_1032_);
if (v___x_1033_ == 0)
{
uint32_t v___x_1034_; uint8_t v___x_1035_; 
v___x_1034_ = 126;
v___x_1035_ = lean_uint32_dec_eq(v___x_995_, v___x_1034_);
if (v___x_1035_ == 0)
{
uint32_t v___x_1036_; uint8_t v___x_1037_; 
v___x_1036_ = 48;
v___x_1037_ = lean_uint32_dec_le(v___x_1036_, v___x_995_);
if (v___x_1037_ == 0)
{
goto v___jp_1001_;
}
else
{
uint32_t v___x_1038_; uint8_t v___x_1039_; 
v___x_1038_ = 57;
v___x_1039_ = lean_uint32_dec_le(v___x_995_, v___x_1038_);
if (v___x_1039_ == 0)
{
goto v___jp_1001_;
}
else
{
goto v___jp_980_;
}
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
v___jp_988_:
{
uint8_t v___x_989_; uint8_t v___x_990_; 
v___x_989_ = 32;
v___x_990_ = lean_uint8_dec_eq(v___x_987_, v___x_989_);
if (v___x_990_ == 0)
{
uint8_t v___x_991_; uint8_t v___x_992_; 
v___x_991_ = 9;
v___x_992_ = lean_uint8_dec_eq(v___x_987_, v___x_991_);
if (v___x_992_ == 0)
{
uint8_t v___x_993_; uint8_t v___x_994_; 
v___x_993_ = 44;
v___x_994_ = lean_uint8_dec_eq(v___x_987_, v___x_993_);
if (v___x_994_ == 0)
{
lean_dec(v_i_979_);
return v___x_994_;
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
else
{
goto v___jp_980_;
}
}
v___jp_996_:
{
uint32_t v___x_997_; uint8_t v___x_998_; 
v___x_997_ = 97;
v___x_998_ = lean_uint32_dec_le(v___x_997_, v___x_995_);
if (v___x_998_ == 0)
{
goto v___jp_988_;
}
else
{
uint32_t v___x_999_; uint8_t v___x_1000_; 
v___x_999_ = 122;
v___x_1000_ = lean_uint32_dec_le(v___x_995_, v___x_999_);
if (v___x_1000_ == 0)
{
goto v___jp_988_;
}
else
{
goto v___jp_980_;
}
}
}
v___jp_1001_:
{
uint32_t v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = 65;
v___x_1003_ = lean_uint32_dec_le(v___x_1002_, v___x_995_);
if (v___x_1003_ == 0)
{
goto v___jp_996_;
}
else
{
uint32_t v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = 90;
v___x_1005_ = lean_uint32_dec_le(v___x_995_, v___x_1004_);
if (v___x_1005_ == 0)
{
goto v___jp_996_;
}
else
{
goto v___jp_980_;
}
}
}
}
v___jp_980_:
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = lean_unsigned_to_nat(1u);
v___x_982_ = lean_nat_add(v_i_979_, v___x_981_);
lean_dec(v_i_979_);
v_i_979_ = v___x_982_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1___boxed(lean_object* v_s_1040_, lean_object* v_i_1041_){
_start:
{
uint8_t v_res_1042_; lean_object* v_r_1043_; 
v_res_1042_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(v_s_1040_, v_i_1041_);
lean_dec_ref(v_s_1040_);
v_r_1043_ = lean_box(v_res_1042_);
return v_r_1043_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f(lean_object* v_v_1044_){
_start:
{
lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1045_ = lean_unsigned_to_nat(0u);
v___x_1046_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(v_v_1044_, v___x_1045_);
if (v___x_1046_ == 0)
{
uint32_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1047_ = 44;
v___x_1048_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v_v_1044_, v___x_1047_);
v___x_1049_ = lean_array_mk(v___x_1048_);
v___x_1050_ = lean_array_get_size(v___x_1049_);
v___x_1051_ = l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(v___x_1049_, v___x_1045_, v___x_1050_);
lean_dec_ref(v___x_1049_);
return v___x_1051_;
}
else
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_1053_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(v_v_1044_, v___x_1045_, v___x_1052_);
return v___x_1053_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f___boxed(lean_object* v_v_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v_v_1054_);
lean_dec_ref(v_v_1054_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(lean_object* v_as_1056_, size_t v_i_1057_, size_t v_stop_1058_, lean_object* v_b_1059_){
_start:
{
uint8_t v___x_1060_; 
v___x_1060_ = lean_usize_dec_eq(v_i_1057_, v_stop_1058_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = lean_array_uget_borrowed(v_as_1056_, v_i_1057_);
v___x_1062_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v___x_1061_);
if (!lean_is_scalar(v___x_1062_))
{
lean_object* v_val_1063_; lean_object* v___x_1064_; size_t v___x_1065_; size_t v___x_1066_; 
v_val_1063_ = lean_ctor_get(v___x_1062_, 0);
lean_inc(v_val_1063_);
lean_dec_ref_known(v___x_1062_, 1);
v___x_1064_ = l_Array_append___redArg(v_b_1059_, v_val_1063_);
lean_dec(v_val_1063_);
v___x_1065_ = ((size_t)1ULL);
v___x_1066_ = lean_usize_add(v_i_1057_, v___x_1065_);
v_i_1057_ = v___x_1066_;
v_b_1059_ = v___x_1064_;
goto _start;
}
else
{
lean_dec_ref(v_b_1059_);
return v___x_1062_;
}
}
else
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1068_, 0, v_b_1059_);
return v___x_1068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0___boxed(lean_object* v_as_1069_, lean_object* v_i_1070_, lean_object* v_stop_1071_, lean_object* v_b_1072_){
_start:
{
size_t v_i_boxed_1073_; size_t v_stop_boxed_1074_; lean_object* v_res_1075_; 
v_i_boxed_1073_ = lean_unbox_usize(v_i_1070_);
lean_dec(v_i_1070_);
v_stop_boxed_1074_ = lean_unbox_usize(v_stop_1071_);
lean_dec(v_stop_1071_);
v_res_1075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(v_as_1069_, v_i_boxed_1073_, v_stop_boxed_1074_, v_b_1072_);
lean_dec_ref(v_as_1069_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(lean_object* v_values_1076_){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1077_ = lean_unsigned_to_nat(0u);
v___x_1078_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_1079_ = lean_array_get_size(v_values_1076_);
v___x_1080_ = lean_nat_dec_lt(v___x_1077_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; 
v___x_1081_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_1081_;
}
else
{
size_t v___x_1082_; size_t v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = ((size_t)0ULL);
v___x_1083_ = lean_usize_of_nat(v___x_1079_);
v___x_1084_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(v_values_1076_, v___x_1082_, v___x_1083_, v___x_1078_);
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f___boxed(lean_object* v_values_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(v_values_1085_);
lean_dec_ref(v_values_1085_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse(lean_object* v_v_1087_){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v_v_1087_);
if (!lean_is_scalar(v___x_1088_))
{
lean_object* v_val_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1099_; 
v_val_1090_ = lean_ctor_get(v___x_1088_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v___x_1088_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1092_ = v___x_1088_;
v_isShared_1093_ = v_isSharedCheck_1099_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_val_1090_);
lean_dec(v___x_1088_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1099_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
uint8_t v___x_1094_; 
v___x_1094_ = l_Std_Http_Header_TransferEncoding_Validate(v_val_1090_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; 
lean_del_object(v___x_1092_);
lean_dec(v_val_1090_);
v___x_1095_ = lean_box(0);
return v___x_1095_;
}
else
{
lean_object* v___x_1097_; 
if (v_isShared_1093_ == 0)
{
v___x_1097_ = v___x_1092_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v_val_1090_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
else
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_box(0);
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse___boxed(lean_object* v_v_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l_Std_Http_Header_TransferEncoding_parse(v_v_1100_);
lean_dec_ref(v_v_1100_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(lean_object* v_as_1102_, size_t v_i_1103_, size_t v_stop_1104_, lean_object* v_b_1105_){
_start:
{
uint8_t v___x_1106_; 
v___x_1106_ = lean_usize_dec_eq(v_i_1103_, v_stop_1104_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0));
v___x_1108_ = ((size_t)1ULL);
v___x_1109_ = lean_usize_sub(v_i_1103_, v___x_1108_);
v___x_1110_ = lean_array_uget_borrowed(v_as_1102_, v___x_1109_);
v___x_1111_ = lean_string_dec_eq(v___x_1110_, v___x_1107_);
if (v___x_1111_ == 0)
{
v_i_1103_ = v___x_1109_;
goto _start;
}
else
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = lean_nat_add(v_b_1105_, v___x_1113_);
lean_dec(v_b_1105_);
v_i_1103_ = v___x_1109_;
v_b_1105_ = v___x_1114_;
goto _start;
}
}
else
{
return v_b_1105_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0___boxed(lean_object* v_as_1116_, lean_object* v_i_1117_, lean_object* v_stop_1118_, lean_object* v_b_1119_){
_start:
{
size_t v_i_boxed_1120_; size_t v_stop_boxed_1121_; lean_object* v_res_1122_; 
v_i_boxed_1120_ = lean_unbox_usize(v_i_1117_);
lean_dec(v_i_1117_);
v_stop_boxed_1121_ = lean_unbox_usize(v_stop_1118_);
lean_dec(v_stop_1118_);
v_res_1122_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(v_as_1116_, v_i_boxed_1120_, v_stop_boxed_1121_, v_b_1119_);
lean_dec_ref(v_as_1116_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object* v_values_1123_){
_start:
{
uint8_t v___y_1125_; lean_object* v___y_1126_; lean_object* v___x_1132_; 
v___x_1132_ = l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(v_values_1123_);
if (!lean_is_scalar(v___x_1132_))
{
lean_object* v_val_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1159_; 
v_val_1134_ = lean_ctor_get(v___x_1132_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v___x_1132_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1136_ = v___x_1132_;
v_isShared_1137_ = v_isSharedCheck_1159_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_val_1134_);
lean_dec(v___x_1132_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1159_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v___y_1139_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v___x_1152_ = lean_array_get_size(v_val_1134_);
v___x_1153_ = lean_unsigned_to_nat(1u);
v___x_1154_ = lean_nat_sub(v___x_1152_, v___x_1153_);
v___x_1155_ = lean_nat_dec_lt(v___x_1154_, v___x_1152_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1156_; 
lean_dec(v___x_1154_);
v___x_1156_ = lean_box(0);
v___y_1139_ = v___x_1156_;
goto v___jp_1138_;
}
else
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1157_ = lean_array_fget_borrowed(v_val_1134_, v___x_1154_);
lean_dec(v___x_1154_);
lean_inc(v___x_1157_);
v___x_1158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
v___y_1139_ = v___x_1158_;
goto v___jp_1138_;
}
v___jp_1138_:
{
lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1140_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_Validate___closed__0));
v___x_1141_ = l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(v___y_1139_, v___x_1140_);
lean_dec(v___y_1139_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1144_; 
lean_dec(v_val_1134_);
v___x_1142_ = lean_box(v___x_1141_);
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 0, v___x_1142_);
v___x_1144_ = v___x_1136_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1142_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
return v___x_1144_;
}
}
else
{
lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
lean_del_object(v___x_1136_);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = lean_array_get_size(v_val_1134_);
v___x_1148_ = lean_nat_dec_lt(v___x_1146_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_dec(v_val_1134_);
v___y_1125_ = v___x_1141_;
v___y_1126_ = v___x_1146_;
goto v___jp_1124_;
}
else
{
size_t v___x_1149_; size_t v___x_1150_; lean_object* v___x_1151_; 
v___x_1149_ = lean_usize_of_nat(v___x_1147_);
v___x_1150_ = ((size_t)0ULL);
v___x_1151_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(v_val_1134_, v___x_1149_, v___x_1150_, v___x_1146_);
lean_dec(v_val_1134_);
v___y_1125_ = v___x_1141_;
v___y_1126_ = v___x_1151_;
goto v___jp_1124_;
}
}
}
}
}
else
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_box(0);
return v___x_1133_;
}
v___jp_1124_:
{
lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1127_ = lean_unsigned_to_nat(1u);
v___x_1128_ = lean_nat_dec_eq(v___y_1126_, v___x_1127_);
lean_dec(v___y_1126_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_box(0);
return v___x_1129_;
}
else
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = lean_box(v___y_1125_);
v___x_1131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
return v___x_1131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f___boxed(lean_object* v_values_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(v_values_1160_);
lean_dec_ref(v_values_1160_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_serialize(lean_object* v_te_1162_){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v_value_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1163_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1));
v___x_1164_ = lean_array_to_list(v_te_1162_);
v_value_1165_ = l_String_intercalate(v___x_1163_, v___x_1164_);
v___x_1166_ = l_Std_Http_Header_Name_transferEncoding;
v___x_1167_ = l_Std_Http_Header_Value_ofString_x21(v_value_1165_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___redArg(lean_object* v_x_1187_){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; uint8_t v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1188_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5));
v___x_1189_ = ((lean_object*)(l_Std_Http_Header_instReprConnection_repr___redArg___closed__3));
v___x_1190_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7);
v___x_1191_ = l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0(v_x_1187_);
v___x_1192_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1190_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = 0;
v___x_1194_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1194_, 0, v___x_1192_);
lean_ctor_set_uint8(v___x_1194_, sizeof(void*)*1, v___x_1193_);
v___x_1195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1189_);
lean_ctor_set(v___x_1195_, 1, v___x_1194_);
v___x_1196_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2));
v___x_1197_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1195_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v___x_1198_ = lean_box(1);
v___x_1199_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1197_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v___x_1200_ = ((lean_object*)(l_Std_Http_Header_instReprConnection_repr___redArg___closed__5));
v___x_1201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1199_);
lean_ctor_set(v___x_1201_, 1, v___x_1200_);
v___x_1202_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v___x_1188_);
v___x_1203_ = ((lean_object*)(l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8));
v___x_1204_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1206_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_1207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
lean_ctor_set(v___x_1207_, 1, v___x_1204_);
v___x_1208_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_1209_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1207_);
lean_ctor_set(v___x_1209_, 1, v___x_1208_);
v___x_1210_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1205_);
lean_ctor_set(v___x_1210_, 1, v___x_1209_);
v___x_1211_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
lean_ctor_set_uint8(v___x_1211_, sizeof(void*)*1, v___x_1193_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr(lean_object* v_x_1212_, lean_object* v_prec_1213_){
_start:
{
lean_object* v___x_1214_; 
v___x_1214_ = l_Std_Http_Header_instReprConnection_repr___redArg(v_x_1212_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___boxed(lean_object* v_x_1215_, lean_object* v_prec_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Std_Http_Header_instReprConnection_repr(v_x_1215_, v_prec_1216_);
lean_dec(v_prec_1216_);
return v_res_1217_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(lean_object* v_token_1220_, lean_object* v_as_1221_, size_t v_i_1222_, size_t v_stop_1223_){
_start:
{
uint8_t v___x_1224_; 
v___x_1224_ = lean_usize_dec_eq(v_i_1222_, v_stop_1223_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = lean_array_uget_borrowed(v_as_1221_, v_i_1222_);
v___x_1226_ = lean_string_dec_eq(v___x_1225_, v_token_1220_);
if (v___x_1226_ == 0)
{
size_t v___x_1227_; size_t v___x_1228_; 
v___x_1227_ = ((size_t)1ULL);
v___x_1228_ = lean_usize_add(v_i_1222_, v___x_1227_);
v_i_1222_ = v___x_1228_;
goto _start;
}
else
{
return v___x_1226_;
}
}
else
{
uint8_t v___x_1230_; 
v___x_1230_ = 0;
return v___x_1230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0___boxed(lean_object* v_token_1231_, lean_object* v_as_1232_, lean_object* v_i_1233_, lean_object* v_stop_1234_){
_start:
{
size_t v_i_boxed_1235_; size_t v_stop_boxed_1236_; uint8_t v_res_1237_; lean_object* v_r_1238_; 
v_i_boxed_1235_ = lean_unbox_usize(v_i_1233_);
lean_dec(v_i_1233_);
v_stop_boxed_1236_ = lean_unbox_usize(v_stop_1234_);
lean_dec(v_stop_1234_);
v_res_1237_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(v_token_1231_, v_as_1232_, v_i_boxed_1235_, v_stop_boxed_1236_);
lean_dec_ref(v_as_1232_);
lean_dec_ref(v_token_1231_);
v_r_1238_ = lean_box(v_res_1237_);
return v_r_1238_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_containsToken(lean_object* v_connection_1239_, lean_object* v_token_1240_){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; 
v___x_1241_ = lean_unsigned_to_nat(0u);
v___x_1242_ = lean_array_get_size(v_connection_1239_);
v___x_1243_ = lean_nat_dec_lt(v___x_1241_, v___x_1242_);
if (v___x_1243_ == 0)
{
lean_dec_ref(v_token_1240_);
return v___x_1243_;
}
else
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_string_utf8_byte_size(v_token_1240_);
if (v___x_1243_ == 0)
{
lean_dec_ref(v_token_1240_);
return v___x_1243_;
}
else
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v_token_1248_; size_t v___x_1249_; size_t v___x_1250_; uint8_t v___x_1251_; 
v___x_1245_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1245_, 0, v_token_1240_);
lean_ctor_set(v___x_1245_, 1, v___x_1241_);
lean_ctor_set(v___x_1245_, 2, v___x_1244_);
v___x_1246_ = l_String_Slice_trimAscii(v___x_1245_);
v___x_1247_ = l_String_Slice_toString(v___x_1246_);
lean_dec_ref(v___x_1246_);
v_token_1248_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_1247_, v___x_1241_);
v___x_1249_ = ((size_t)0ULL);
v___x_1250_ = lean_usize_of_nat(v___x_1242_);
v___x_1251_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(v_token_1248_, v_connection_1239_, v___x_1249_, v___x_1250_);
lean_dec_ref(v_token_1248_);
return v___x_1251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_containsToken___boxed(lean_object* v_connection_1252_, lean_object* v_token_1253_){
_start:
{
uint8_t v_res_1254_; lean_object* v_r_1255_; 
v_res_1254_ = l_Std_Http_Header_Connection_containsToken(v_connection_1252_, v_token_1253_);
lean_dec_ref(v_connection_1252_);
v_r_1255_ = lean_box(v_res_1254_);
return v_r_1255_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_shouldClose(lean_object* v_connection_1257_){
_start:
{
lean_object* v___x_1258_; uint8_t v___x_1259_; 
v___x_1258_ = ((lean_object*)(l_Std_Http_Header_Connection_shouldClose___closed__0));
v___x_1259_ = l_Std_Http_Header_Connection_containsToken(v_connection_1257_, v___x_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_shouldClose___boxed(lean_object* v_connection_1260_){
_start:
{
uint8_t v_res_1261_; lean_object* v_r_1262_; 
v_res_1261_ = l_Std_Http_Header_Connection_shouldClose(v_connection_1260_);
lean_dec_ref(v_connection_1260_);
v_r_1262_ = lean_box(v_res_1261_);
return v_r_1262_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(lean_object* v_as_1263_, size_t v_i_1264_, size_t v_stop_1265_){
_start:
{
uint8_t v___x_1266_; 
v___x_1266_ = lean_usize_dec_eq(v_i_1264_, v_stop_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = lean_array_uget_borrowed(v_as_1263_, v_i_1264_);
lean_inc(v___x_1267_);
v___x_1268_ = l_Std_Http_Internal_isTokenImpl(v___x_1267_);
if (v___x_1268_ == 0)
{
uint8_t v___x_1269_; 
v___x_1269_ = 1;
return v___x_1269_;
}
else
{
size_t v___x_1270_; size_t v___x_1271_; 
v___x_1270_ = ((size_t)1ULL);
v___x_1271_ = lean_usize_add(v_i_1264_, v___x_1270_);
v_i_1264_ = v___x_1271_;
goto _start;
}
}
else
{
uint8_t v___x_1273_; 
v___x_1273_ = 0;
return v___x_1273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0___boxed(lean_object* v_as_1274_, lean_object* v_i_1275_, lean_object* v_stop_1276_){
_start:
{
size_t v_i_boxed_1277_; size_t v_stop_boxed_1278_; uint8_t v_res_1279_; lean_object* v_r_1280_; 
v_i_boxed_1277_ = lean_unbox_usize(v_i_1275_);
lean_dec(v_i_1275_);
v_stop_boxed_1278_ = lean_unbox_usize(v_stop_1276_);
lean_dec(v_stop_1276_);
v_res_1279_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(v_as_1274_, v_i_boxed_1277_, v_stop_boxed_1278_);
lean_dec_ref(v_as_1274_);
v_r_1280_ = lean_box(v_res_1279_);
return v_r_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse(lean_object* v_v_1281_){
_start:
{
lean_object* v___x_1282_; lean_object* v_val_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1303_; 
v___x_1282_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList(v_v_1281_);
v_val_1283_ = lean_ctor_get(v___x_1282_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___x_1282_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1285_ = v___x_1282_;
v_isShared_1286_ = v_isSharedCheck_1303_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_val_1283_);
lean_dec(v___x_1282_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1303_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = lean_array_get_size(v_val_1283_);
v___x_1289_ = lean_nat_dec_lt(v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1291_; 
if (v_isShared_1286_ == 0)
{
v___x_1291_ = v___x_1285_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_val_1283_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
else
{
if (v___x_1289_ == 0)
{
lean_object* v___x_1294_; 
if (v_isShared_1286_ == 0)
{
v___x_1294_ = v___x_1285_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v_val_1283_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
return v___x_1294_;
}
}
else
{
size_t v___x_1296_; size_t v___x_1297_; uint8_t v___x_1298_; 
v___x_1296_ = ((size_t)0ULL);
v___x_1297_ = lean_usize_of_nat(v___x_1288_);
v___x_1298_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(v_val_1283_, v___x_1296_, v___x_1297_);
if (v___x_1298_ == 0)
{
lean_object* v___x_1300_; 
if (v_isShared_1286_ == 0)
{
v___x_1300_ = v___x_1285_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v_val_1283_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
else
{
lean_object* v___x_1302_; 
lean_del_object(v___x_1285_);
lean_dec(v_val_1283_);
v___x_1302_ = lean_box(0);
return v___x_1302_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse___boxed(lean_object* v_v_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l_Std_Http_Header_Connection_parse(v_v_1304_);
lean_dec_ref(v_v_1304_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_serialize(lean_object* v_connection_1306_){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v_value_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1307_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1));
v___x_1308_ = lean_array_to_list(v_connection_1306_);
v_value_1309_ = l_String_intercalate(v___x_1307_, v___x_1308_);
v___x_1310_ = l_Std_Http_Header_Name_connection;
v___x_1311_ = l_Std_Http_Header_Value_ofString_x21(v_value_1309_);
v___x_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1310_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
return v___x_1312_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_unsigned_to_nat(8u);
v___x_1329_ = lean_nat_to_int(v___x_1328_);
return v___x_1329_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = lean_unsigned_to_nat(2u);
v___x_1334_ = lean_nat_to_int(v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___redArg(lean_object* v_x_1342_){
_start:
{
lean_object* v_host_1343_; lean_object* v_port_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1424_; 
v_host_1343_ = lean_ctor_get(v_x_1342_, 0);
v_port_1344_ = lean_ctor_get(v_x_1342_, 1);
v_isSharedCheck_1424_ = !lean_is_exclusive(v_x_1342_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1346_ = v_x_1342_;
v_isShared_1347_ = v_isSharedCheck_1424_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_port_1344_);
lean_inc(v_host_1343_);
lean_dec(v_x_1342_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1424_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___y_1352_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v_ctr_1381_; lean_object* v_a_1382_; 
v___x_1348_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5));
v___x_1349_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__3));
v___x_1350_ = lean_obj_once(&l_Std_Http_Header_instReprHost_repr___redArg___closed__4, &l_Std_Http_Header_instReprHost_repr___redArg___closed__4_once, _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__4);
v___x_1378_ = lean_unsigned_to_nat(0u);
v___x_1379_ = lean_obj_once(&l_Std_Http_Header_instReprHost_repr___redArg___closed__7, &l_Std_Http_Header_instReprHost_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__7);
switch(lean_obj_tag(v_host_1343_))
{
case 0:
{
lean_object* v_name_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1402_; 
v_name_1393_ = lean_ctor_get(v_host_1343_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_host_1343_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1395_ = v_host_1343_;
v_isShared_1396_ = v_isSharedCheck_1402_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_name_1393_);
lean_dec(v_host_1343_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1402_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1397_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__9));
v___x_1398_ = l_String_quote(v_name_1393_);
if (v_isShared_1396_ == 0)
{
lean_ctor_set_tag(v___x_1395_, 3);
lean_ctor_set(v___x_1395_, 0, v___x_1398_);
v___x_1400_ = v___x_1395_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
v_ctr_1381_ = v___x_1397_;
v_a_1382_ = v___x_1400_;
goto v___jp_1380_;
}
}
}
case 1:
{
lean_object* v_ipv4_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1412_; 
v_ipv4_1403_ = lean_ctor_get(v_host_1343_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_host_1343_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1405_ = v_host_1343_;
v_isShared_1406_ = v_isSharedCheck_1412_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_ipv4_1403_);
lean_dec(v_host_1343_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1412_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1407_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__10));
v___x_1408_ = lean_uv_ntop_v4(v_ipv4_1403_);
lean_dec_ref(v_ipv4_1403_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set_tag(v___x_1405_, 3);
lean_ctor_set(v___x_1405_, 0, v___x_1408_);
v___x_1410_ = v___x_1405_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v___x_1408_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
v_ctr_1381_ = v___x_1407_;
v_a_1382_ = v___x_1410_;
goto v___jp_1380_;
}
}
}
case 2:
{
lean_object* v_ipv6_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1422_; 
v_ipv6_1413_ = lean_ctor_get(v_host_1343_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_host_1343_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1415_ = v_host_1343_;
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_ipv6_1413_);
lean_dec(v_host_1343_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1417_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__11));
v___x_1418_ = lean_uv_ntop_v6(v_ipv6_1413_);
lean_dec_ref(v_ipv6_1413_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set_tag(v___x_1415_, 3);
lean_ctor_set(v___x_1415_, 0, v___x_1418_);
v___x_1420_ = v___x_1415_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1418_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
v_ctr_1381_ = v___x_1417_;
v_a_1382_ = v___x_1420_;
goto v___jp_1380_;
}
}
}
case 3:
{
lean_object* v___x_1423_; 
v___x_1423_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__13));
v___y_1352_ = v___x_1423_;
goto v___jp_1351_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1351_:
{
lean_object* v___x_1354_; 
if (v_isShared_1347_ == 0)
{
lean_ctor_set_tag(v___x_1346_, 4);
lean_ctor_set(v___x_1346_, 1, v___y_1352_);
lean_ctor_set(v___x_1346_, 0, v___x_1350_);
v___x_1354_ = v___x_1346_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v___y_1352_);
v___x_1354_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1355_ = 0;
v___x_1356_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1356_, 0, v___x_1354_);
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*1, v___x_1355_);
v___x_1357_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1349_);
lean_ctor_set(v___x_1357_, 1, v___x_1356_);
v___x_1358_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2));
v___x_1359_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v___x_1360_ = lean_box(1);
v___x_1361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1359_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
v___x_1362_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__6));
v___x_1363_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1361_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
v___x_1364_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1363_);
lean_ctor_set(v___x_1364_, 1, v___x_1348_);
v___x_1365_ = lean_unsigned_to_nat(0u);
v___x_1366_ = l_Std_Http_URI_instReprPort_repr(v_port_1344_, v___x_1365_);
lean_dec(v_port_1344_);
v___x_1367_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1350_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
v___x_1368_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1368_, 0, v___x_1367_);
lean_ctor_set_uint8(v___x_1368_, sizeof(void*)*1, v___x_1355_);
v___x_1369_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1364_);
lean_ctor_set(v___x_1369_, 1, v___x_1368_);
v___x_1370_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1371_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_1372_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v___x_1369_);
v___x_1373_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_1374_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1372_);
lean_ctor_set(v___x_1374_, 1, v___x_1373_);
v___x_1375_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1375_, 0, v___x_1370_);
lean_ctor_set(v___x_1375_, 1, v___x_1374_);
v___x_1376_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
lean_ctor_set_uint8(v___x_1376_, sizeof(void*)*1, v___x_1355_);
return v___x_1376_;
}
}
v___jp_1380_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1383_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__8));
v___x_1384_ = lean_string_append(v___x_1383_, v_ctr_1381_);
v___x_1385_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
v___x_1386_ = lean_box(1);
v___x_1387_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1385_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
v___x_1388_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
lean_ctor_set(v___x_1388_, 1, v_a_1382_);
v___x_1389_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1379_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = 0;
v___x_1391_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1391_, 0, v___x_1389_);
lean_ctor_set_uint8(v___x_1391_, sizeof(void*)*1, v___x_1390_);
v___x_1392_ = l_Repr_addAppParen(v___x_1391_, v___x_1378_);
v___y_1352_ = v___x_1392_;
goto v___jp_1351_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr(lean_object* v_x_1425_, lean_object* v_prec_1426_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l_Std_Http_Header_instReprHost_repr___redArg(v_x_1425_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___boxed(lean_object* v_x_1428_, lean_object* v_prec_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Std_Http_Header_instReprHost_repr(v_x_1428_, v_prec_1429_);
lean_dec(v_prec_1429_);
return v_res_1430_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqHost_beq(lean_object* v_x_1433_, lean_object* v_x_1434_){
_start:
{
lean_object* v_host_1435_; lean_object* v_port_1436_; lean_object* v_host_1437_; lean_object* v_port_1438_; uint8_t v___x_1439_; 
v_host_1435_ = lean_ctor_get(v_x_1433_, 0);
v_port_1436_ = lean_ctor_get(v_x_1433_, 1);
v_host_1437_ = lean_ctor_get(v_x_1434_, 0);
v_port_1438_ = lean_ctor_get(v_x_1434_, 1);
v___x_1439_ = l_Std_Http_URI_instBEqHost_beq(v_host_1435_, v_host_1437_);
if (v___x_1439_ == 0)
{
return v___x_1439_;
}
else
{
uint8_t v___x_1440_; 
v___x_1440_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_1436_, v_port_1438_);
return v___x_1440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqHost_beq___boxed(lean_object* v_x_1441_, lean_object* v_x_1442_){
_start:
{
uint8_t v_res_1443_; lean_object* v_r_1444_; 
v_res_1443_ = l_Std_Http_Header_instBEqHost_beq(v_x_1441_, v_x_1442_);
lean_dec_ref(v_x_1442_);
lean_dec_ref(v_x_1441_);
v_r_1444_ = lean_box(v_res_1443_);
return v_r_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0(lean_object* v___x_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Std_Http_URI_Parser_parseHostHeader(v___x_1450_, v___y_1451_);
if (lean_ptr_tag(v___x_1452_) == 0)
{
lean_object* v_pos_1453_; lean_object* v_array_1454_; lean_object* v_idx_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
v_pos_1453_ = lean_ctor_get(v___x_1452_, 0);
v_array_1454_ = lean_ctor_get(v_pos_1453_, 0);
v_idx_1455_ = lean_ctor_get(v_pos_1453_, 1);
v___x_1456_ = lean_byte_array_size(v_array_1454_);
v___x_1457_ = lean_nat_dec_lt(v_idx_1455_, v___x_1456_);
if (v___x_1457_ == 0)
{
return v___x_1452_;
}
else
{
lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1465_; 
lean_inc(v_pos_1453_);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1452_);
if (v_isSharedCheck_1465_ == 0)
{
lean_object* v_unused_1466_; lean_object* v_unused_1467_; 
v_unused_1466_ = lean_ctor_get(v___x_1452_, 1);
lean_dec(v_unused_1466_);
v_unused_1467_ = lean_ctor_get(v___x_1452_, 0);
lean_dec(v_unused_1467_);
v___x_1459_ = v___x_1452_;
v_isShared_1460_ = v_isSharedCheck_1465_;
goto v_resetjp_1458_;
}
else
{
lean_dec(v___x_1452_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1465_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1461_; lean_object* v___x_1463_; 
v___x_1461_ = ((lean_object*)(l_Std_Http_Header_Host_parse___lam__0___closed__1));
if (v_isShared_1460_ == 0)
{
lean_ctor_set_tag(v___x_1459_, 1);
lean_ctor_set(v___x_1459_, 1, v___x_1461_);
v___x_1463_ = v___x_1459_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_pos_1453_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v___x_1461_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
else
{
return v___x_1452_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0___boxed(lean_object* v___x_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v_res_1470_; 
v_res_1470_ = l_Std_Http_Header_Host_parse___lam__0(v___x_1468_, v___y_1469_);
lean_dec_ref(v___x_1468_);
return v_res_1470_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse(lean_object* v_v_1478_){
_start:
{
lean_object* v___f_1479_; lean_object* v___x_1480_; lean_object* v_parsed_1481_; 
v___f_1479_ = ((lean_object*)(l_Std_Http_Header_Host_parse___closed__1));
v___x_1480_ = lean_string_to_utf8(v_v_1478_);
v_parsed_1481_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_1479_, v___x_1480_);
if (lean_ptr_tag(v_parsed_1481_) == 0)
{
lean_object* v___x_1482_; 
lean_dec_ref_known(v_parsed_1481_, 1);
v___x_1482_ = lean_box(0);
return v___x_1482_;
}
else
{
lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1499_; 
v_a_1483_ = lean_ctor_get(v_parsed_1481_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_parsed_1481_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1485_ = v_parsed_1481_;
v_isShared_1486_ = v_isSharedCheck_1499_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v_parsed_1481_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1499_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v_fst_1487_; lean_object* v_snd_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1498_; 
v_fst_1487_ = lean_ctor_get(v_a_1483_, 0);
v_snd_1488_ = lean_ctor_get(v_a_1483_, 1);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_a_1483_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1490_ = v_a_1483_;
v_isShared_1491_ = v_isSharedCheck_1498_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_snd_1488_);
lean_inc(v_fst_1487_);
lean_dec(v_a_1483_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1498_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1493_; 
if (v_isShared_1491_ == 0)
{
v___x_1493_ = v___x_1490_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_fst_1487_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_snd_1488_);
v___x_1493_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
lean_object* v___x_1495_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 0, v___x_1493_);
v___x_1495_ = v___x_1485_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1493_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
}
}
static lean_object* _init_l_Std_Http_Header_Host_serialize___closed__2(void){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___x_1503_ = l_Std_Http_Header_Value_ofString_x21(v___x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_serialize(lean_object* v_host_1504_){
_start:
{
lean_object* v___y_1506_; lean_object* v___y_1510_; lean_object* v_port_1514_; 
v_port_1514_ = lean_ctor_get(v_host_1504_, 1);
if (!lean_is_scalar(v_port_1514_))
{
lean_object* v_host_1540_; uint16_t v_port_1541_; lean_object* v___y_1543_; 
lean_inc_ref(v_port_1514_);
v_host_1540_ = lean_ctor_get(v_host_1504_, 0);
lean_inc(v_host_1540_);
lean_dec_ref(v_host_1504_);
v_port_1541_ = lean_ctor_get_uint16(v_port_1514_, 0);
lean_dec_ref_known(v_port_1514_, 0);
switch(lean_obj_tag(v_host_1540_))
{
case 0:
{
lean_object* v_name_1550_; 
v_name_1550_ = lean_ctor_get(v_host_1540_, 0);
lean_inc_ref(v_name_1550_);
lean_dec_ref_known(v_host_1540_, 1);
v___y_1543_ = v_name_1550_;
goto v___jp_1542_;
}
case 1:
{
lean_object* v_ipv4_1551_; lean_object* v___x_1552_; 
v_ipv4_1551_ = lean_ctor_get(v_host_1540_, 0);
lean_inc_ref(v_ipv4_1551_);
lean_dec_ref_known(v_host_1540_, 1);
v___x_1552_ = lean_uv_ntop_v4(v_ipv4_1551_);
lean_dec_ref(v_ipv4_1551_);
v___y_1543_ = v___x_1552_;
goto v___jp_1542_;
}
case 2:
{
lean_object* v_ipv6_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v_ipv6_1553_ = lean_ctor_get(v_host_1540_, 0);
lean_inc_ref(v_ipv6_1553_);
lean_dec_ref_known(v_host_1540_, 1);
v___x_1554_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1555_ = lean_uv_ntop_v6(v_ipv6_1553_);
lean_dec_ref(v_ipv6_1553_);
v___x_1556_ = lean_string_append(v___x_1554_, v___x_1555_);
lean_dec_ref(v___x_1555_);
v___x_1557_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1558_ = lean_string_append(v___x_1556_, v___x_1557_);
v___y_1543_ = v___x_1558_;
goto v___jp_1542_;
}
case 3:
{
lean_object* v___x_1559_; 
v___x_1559_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___y_1543_ = v___x_1559_;
goto v___jp_1542_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1542_:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1544_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__0));
v___x_1545_ = lean_string_append(v___y_1543_, v___x_1544_);
v___x_1546_ = lean_uint16_to_nat(v_port_1541_);
v___x_1547_ = l_Nat_reprFast(v___x_1546_);
v___x_1548_ = lean_string_append(v___x_1545_, v___x_1547_);
lean_dec_ref(v___x_1547_);
v___x_1549_ = l_Std_Http_Header_Value_ofString_x21(v___x_1548_);
v___y_1506_ = v___x_1549_;
goto v___jp_1505_;
}
}
else
switch(lean_unbox(v_port_1514_))
{
case 0:
{
lean_object* v_host_1515_; 
v_host_1515_ = lean_ctor_get(v_host_1504_, 0);
lean_inc(v_host_1515_);
lean_dec_ref(v_host_1504_);
switch(lean_obj_tag(v_host_1515_))
{
case 0:
{
lean_object* v_name_1516_; lean_object* v___x_1517_; 
v_name_1516_ = lean_ctor_get(v_host_1515_, 0);
lean_inc_ref(v_name_1516_);
lean_dec_ref_known(v_host_1515_, 1);
v___x_1517_ = l_Std_Http_Header_Value_ofString_x21(v_name_1516_);
v___y_1506_ = v___x_1517_;
goto v___jp_1505_;
}
case 1:
{
lean_object* v_ipv4_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
v_ipv4_1518_ = lean_ctor_get(v_host_1515_, 0);
lean_inc_ref(v_ipv4_1518_);
lean_dec_ref_known(v_host_1515_, 1);
v___x_1519_ = lean_uv_ntop_v4(v_ipv4_1518_);
lean_dec_ref(v_ipv4_1518_);
v___x_1520_ = l_Std_Http_Header_Value_ofString_x21(v___x_1519_);
v___y_1506_ = v___x_1520_;
goto v___jp_1505_;
}
case 2:
{
lean_object* v_ipv6_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; 
v_ipv6_1521_ = lean_ctor_get(v_host_1515_, 0);
lean_inc_ref(v_ipv6_1521_);
lean_dec_ref_known(v_host_1515_, 1);
v___x_1522_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1523_ = lean_uv_ntop_v6(v_ipv6_1521_);
lean_dec_ref(v_ipv6_1521_);
v___x_1524_ = lean_string_append(v___x_1522_, v___x_1523_);
lean_dec_ref(v___x_1523_);
v___x_1525_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1526_ = lean_string_append(v___x_1524_, v___x_1525_);
v___x_1527_ = l_Std_Http_Header_Value_ofString_x21(v___x_1526_);
v___y_1506_ = v___x_1527_;
goto v___jp_1505_;
}
case 3:
{
lean_object* v___x_1528_; 
v___x_1528_ = lean_obj_once(&l_Std_Http_Header_Host_serialize___closed__2, &l_Std_Http_Header_Host_serialize___closed__2_once, _init_l_Std_Http_Header_Host_serialize___closed__2);
v___y_1506_ = v___x_1528_;
goto v___jp_1505_;
}
default: LEAN_UNREACHABLE();
}
}
case 1:
{
lean_object* v_host_1529_; 
v_host_1529_ = lean_ctor_get(v_host_1504_, 0);
lean_inc(v_host_1529_);
lean_dec_ref(v_host_1504_);
switch(lean_obj_tag(v_host_1529_))
{
case 0:
{
lean_object* v_name_1530_; 
v_name_1530_ = lean_ctor_get(v_host_1529_, 0);
lean_inc_ref(v_name_1530_);
lean_dec_ref_known(v_host_1529_, 1);
v___y_1510_ = v_name_1530_;
goto v___jp_1509_;
}
case 1:
{
lean_object* v_ipv4_1531_; lean_object* v___x_1532_; 
v_ipv4_1531_ = lean_ctor_get(v_host_1529_, 0);
lean_inc_ref(v_ipv4_1531_);
lean_dec_ref_known(v_host_1529_, 1);
v___x_1532_ = lean_uv_ntop_v4(v_ipv4_1531_);
lean_dec_ref(v_ipv4_1531_);
v___y_1510_ = v___x_1532_;
goto v___jp_1509_;
}
case 2:
{
lean_object* v_ipv6_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v_ipv6_1533_ = lean_ctor_get(v_host_1529_, 0);
lean_inc_ref(v_ipv6_1533_);
lean_dec_ref_known(v_host_1529_, 1);
v___x_1534_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1535_ = lean_uv_ntop_v6(v_ipv6_1533_);
lean_dec_ref(v_ipv6_1533_);
v___x_1536_ = lean_string_append(v___x_1534_, v___x_1535_);
lean_dec_ref(v___x_1535_);
v___x_1537_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1538_ = lean_string_append(v___x_1536_, v___x_1537_);
v___y_1510_ = v___x_1538_;
goto v___jp_1509_;
}
case 3:
{
lean_object* v___x_1539_; 
v___x_1539_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___y_1510_ = v___x_1539_;
goto v___jp_1509_;
}
default: LEAN_UNREACHABLE();
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1505_:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; 
v___x_1507_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__0));
v___x_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
lean_ctor_set(v___x_1508_, 1, v___y_1506_);
return v___x_1508_;
}
v___jp_1509_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1511_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__0));
v___x_1512_ = lean_string_append(v___y_1510_, v___x_1511_);
v___x_1513_ = l_Std_Http_Header_Value_ofString_x21(v___x_1512_);
v___y_1506_ = v___x_1513_;
goto v___jp_1505_;
}
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1572_ = ((lean_object*)(l_Std_Http_Header_instReprExpect_repr___redArg___closed__1));
v___x_1573_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1574_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
lean_ctor_set(v___x_1574_, 1, v___x_1572_);
return v___x_1574_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__3(void){
_start:
{
uint8_t v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1575_ = 0;
v___x_1576_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___redArg___closed__2, &l_Std_Http_Header_instReprExpect_repr___redArg___closed__2_once, _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__2);
v___x_1577_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
lean_ctor_set_uint8(v___x_1577_, sizeof(void*)*1, v___x_1575_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg(){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___redArg___closed__3, &l_Std_Http_Header_instReprExpect_repr___redArg___closed__3_once, _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__3);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___boxed(lean_object* v___dummy_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Std_Http_Header_instReprExpect_repr___redArg();
return v_res_1581_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___closed__0(void){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = l_Std_Http_Header_instReprExpect_repr___redArg();
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr(lean_object* v_x_1583_, lean_object* v_prec_1584_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___closed__0, &l_Std_Http_Header_instReprExpect_repr___closed__0_once, _init_l_Std_Http_Header_instReprExpect_repr___closed__0);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___boxed(lean_object* v_x_1586_, lean_object* v_prec_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l_Std_Http_Header_instReprExpect_repr(v_x_1586_, v_prec_1587_);
lean_dec(v_prec_1587_);
return v_res_1588_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq___redArg(){
_start:
{
uint8_t v___x_1592_; 
v___x_1592_ = 1;
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___redArg___boxed(lean_object* v___dummy_1593_){
_start:
{
uint8_t v_res_1594_; lean_object* v_r_1595_; 
v_res_1594_ = l_Std_Http_Header_instBEqExpect_beq___redArg();
v_r_1595_ = lean_box(v_res_1594_);
return v_r_1595_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq(lean_object* v_x_1596_, lean_object* v_y_1597_){
_start:
{
uint8_t v___x_1598_; 
v___x_1598_ = 1;
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___boxed(lean_object* v_x_1599_, lean_object* v_y_1600_){
_start:
{
uint8_t v_res_1601_; lean_object* v_r_1602_; 
v_res_1601_ = l_Std_Http_Header_instBEqExpect_beq(v_x_1599_, v_y_1600_);
v_r_1602_ = lean_box(v_res_1601_);
return v_r_1602_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_parse(lean_object* v_v_1608_){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v_normalized_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1609_ = lean_unsigned_to_nat(0u);
v___x_1610_ = lean_string_utf8_byte_size(v_v_1608_);
v___x_1611_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1611_, 0, v_v_1608_);
lean_ctor_set(v___x_1611_, 1, v___x_1609_);
lean_ctor_set(v___x_1611_, 2, v___x_1610_);
v___x_1612_ = l_String_Slice_trimAscii(v___x_1611_);
v___x_1613_ = l_String_Slice_toString(v___x_1612_);
lean_dec_ref(v___x_1612_);
v_normalized_1614_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_1613_, v___x_1609_);
v___x_1615_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__0));
v___x_1616_ = lean_string_dec_eq(v_normalized_1614_, v___x_1615_);
lean_dec_ref(v_normalized_1614_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_box(0);
return v___x_1617_;
}
else
{
lean_object* v___x_1618_; 
v___x_1618_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__1));
return v___x_1618_;
}
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___redArg___closed__0(void){
_start:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__0));
v___x_1620_ = l_Std_Http_Header_Value_ofString_x21(v___x_1619_);
return v___x_1620_;
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___redArg___closed__1(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1621_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___redArg___closed__0, &l_Std_Http_Header_Expect_serialize___redArg___closed__0_once, _init_l_Std_Http_Header_Expect_serialize___redArg___closed__0);
v___x_1622_ = l_Std_Http_Header_Name_expect;
v___x_1623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1622_);
lean_ctor_set(v___x_1623_, 1, v___x_1621_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg(){
_start:
{
lean_object* v___x_1625_; 
v___x_1625_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___redArg___closed__1, &l_Std_Http_Header_Expect_serialize___redArg___closed__1_once, _init_l_Std_Http_Header_Expect_serialize___redArg___closed__1);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg___boxed(lean_object* v___dummy_1626_){
_start:
{
lean_object* v_res_1627_; 
v_res_1627_ = l_Std_Http_Header_Expect_serialize___redArg();
return v_res_1627_;
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___closed__0(void){
_start:
{
lean_object* v___x_1628_; 
v___x_1628_ = l_Std_Http_Header_Expect_serialize___redArg();
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize(lean_object* v_x_1629_){
_start:
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___closed__0, &l_Std_Http_Header_Expect_serialize___closed__0_once, _init_l_Std_Http_Header_Expect_serialize___closed__0);
return v___x_1630_;
}
}
lean_object* runtime_initialize_Std_Http_Data_URI(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Headers_Name(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Headers_Value(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_Headers_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Data_URI(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_Headers_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Data_URI(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Headers_Name(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Headers_Value(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_Headers_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Data_URI(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Headers_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Headers_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_Headers_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_Headers_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
