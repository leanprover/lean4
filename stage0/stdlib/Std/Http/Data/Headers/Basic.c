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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_Http_Internal_isTokenImpl(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_Parser_parseHostHeader(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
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
size_t lean_usize_sub(size_t, size_t);
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
extern lean_object* l_Std_Http_Header_Name_contentLength;
extern lean_object* l_Std_Http_Header_Name_connection;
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
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg(){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___closed__0));
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg___boxed(lean_object* v___dummy_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg();
return v_res_608_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0(void){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___redArg();
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0(lean_object* v_s_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___boxed(lean_object* v_s_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0(v_s_612_);
lean_dec_ref(v_s_612_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(lean_object* v_param_614_, lean_object* v___x_615_, lean_object* v___x_616_, lean_object* v_a_617_, lean_object* v_b_618_){
_start:
{
lean_object* v_it_620_; lean_object* v_startInclusive_621_; lean_object* v_endExclusive_622_; 
if (!lean_is_scalar(v_a_617_))
{
lean_object* v_currPos_627_; lean_object* v_searcher_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_651_; 
v_currPos_627_ = lean_ctor_get(v_a_617_, 0);
v_searcher_628_ = lean_ctor_get(v_a_617_, 1);
v_isSharedCheck_651_ = !lean_is_exclusive(v_a_617_);
if (v_isSharedCheck_651_ == 0)
{
v___x_630_ = v_a_617_;
v_isShared_631_ = v_isSharedCheck_651_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_searcher_628_);
lean_inc(v_currPos_627_);
lean_dec(v_a_617_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_651_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
uint8_t v_decide_632_; 
v_decide_632_ = lean_nat_dec_eq(v_searcher_628_, v___x_616_);
if (v_decide_632_ == 0)
{
uint32_t v___x_633_; uint32_t v___x_634_; uint8_t v___x_635_; 
v___x_633_ = 61;
v___x_634_ = lean_string_utf8_get_fast(v_param_614_, v_searcher_628_);
v___x_635_ = lean_uint32_dec_eq(v___x_634_, v___x_633_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_638_; 
v___x_636_ = lean_string_utf8_next_fast(v_param_614_, v_searcher_628_);
lean_dec(v_searcher_628_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v___x_636_);
v___x_638_ = v___x_630_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_currPos_627_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___x_636_);
v___x_638_ = v_reuseFailAlloc_640_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
v_a_617_ = v___x_638_;
goto _start;
}
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v_slice_644_; lean_object* v_nextIt_646_; 
v___x_641_ = lean_string_utf8_next_fast(v_param_614_, v_searcher_628_);
v___x_642_ = lean_nat_sub(v___x_641_, v_searcher_628_);
v___x_643_ = lean_nat_add(v_searcher_628_, v___x_642_);
lean_dec(v___x_642_);
v_slice_644_ = l_String_Slice_subslice_x21(v___x_615_, v_currPos_627_, v_searcher_628_);
lean_inc(v___x_643_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v___x_643_);
lean_ctor_set(v___x_630_, 0, v___x_643_);
v_nextIt_646_ = v___x_630_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v___x_643_);
v_nextIt_646_ = v_reuseFailAlloc_649_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v_startInclusive_647_; lean_object* v_endExclusive_648_; 
v_startInclusive_647_ = lean_ctor_get(v_slice_644_, 0);
lean_inc(v_startInclusive_647_);
v_endExclusive_648_ = lean_ctor_get(v_slice_644_, 1);
lean_inc(v_endExclusive_648_);
lean_dec_ref(v_slice_644_);
v_it_620_ = v_nextIt_646_;
v_startInclusive_621_ = v_startInclusive_647_;
v_endExclusive_622_ = v_endExclusive_648_;
goto v___jp_619_;
}
}
}
else
{
lean_object* v___x_650_; 
lean_del_object(v___x_630_);
lean_dec(v_searcher_628_);
v___x_650_ = lean_box(1);
lean_inc(v___x_616_);
v_it_620_ = v___x_650_;
v_startInclusive_621_ = v_currPos_627_;
v_endExclusive_622_ = v___x_616_;
goto v___jp_619_;
}
}
}
else
{
lean_dec(v___x_616_);
lean_dec_ref(v_param_614_);
return v_b_618_;
}
v___jp_619_:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
lean_inc_ref(v_param_614_);
v___x_623_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_623_, 0, v_param_614_);
lean_ctor_set(v___x_623_, 1, v_startInclusive_621_);
lean_ctor_set(v___x_623_, 2, v_endExclusive_622_);
v___x_624_ = l_String_Slice_toString(v___x_623_);
lean_dec_ref_known(v___x_623_, 3);
v___x_625_ = lean_array_push(v_b_618_, v___x_624_);
v_a_617_ = v_it_620_;
v_b_618_ = v___x_625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg___boxed(lean_object* v_param_652_, lean_object* v___x_653_, lean_object* v___x_654_, lean_object* v_a_655_, lean_object* v_b_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_652_, v___x_653_, v___x_654_, v_a_655_, v_b_656_);
lean_dec_ref(v___x_653_);
return v_res_657_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(lean_object* v_param_659_){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = lean_string_utf8_byte_size(v_param_659_);
lean_inc_ref(v_param_659_);
v___x_662_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_662_, 0, v_param_659_);
lean_ctor_set(v___x_662_, 1, v___x_660_);
lean_ctor_set(v___x_662_, 2, v___x_661_);
v___x_663_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__0___closed__0);
v___x_664_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_665_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_659_, v___x_662_, v___x_661_, v___x_663_, v___x_664_);
lean_dec_ref_known(v___x_662_, 3);
v___x_666_ = lean_array_to_list(v___x_665_);
if (lean_obj_tag(v___x_666_) == 1)
{
lean_object* v_tail_667_; 
v_tail_667_ = lean_ctor_get(v___x_666_, 1);
lean_inc(v_tail_667_);
if (lean_obj_tag(v_tail_667_) == 1)
{
lean_object* v_head_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_head_668_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_head_668_);
lean_dec_ref_known(v___x_666_, 2);
v___x_669_ = lean_string_utf8_byte_size(v_head_668_);
v___x_670_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_670_, 0, v_head_668_);
lean_ctor_set(v___x_670_, 1, v___x_660_);
lean_ctor_set(v___x_670_, 2, v___x_669_);
v___x_671_ = l_String_Slice_trimAscii(v___x_670_);
v___x_672_ = l_String_Slice_toString(v___x_671_);
lean_dec_ref(v___x_671_);
v___x_673_ = l_Std_Http_Internal_isTokenImpl(v___x_672_);
if (v___x_673_ == 0)
{
lean_dec_ref_known(v_tail_667_, 2);
return v___x_673_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v_value_679_; lean_object* v___x_680_; uint8_t v___x_681_; 
v___x_674_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___closed__0));
v___x_675_ = l_String_intercalate(v___x_674_, v_tail_667_);
v___x_676_ = lean_string_utf8_byte_size(v___x_675_);
v___x_677_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_677_, 0, v___x_675_);
lean_ctor_set(v___x_677_, 1, v___x_660_);
lean_ctor_set(v___x_677_, 2, v___x_676_);
v___x_678_ = l_String_Slice_trimAscii(v___x_677_);
v_value_679_ = l_String_Slice_toString(v___x_678_);
lean_dec_ref(v___x_678_);
v___x_680_ = lean_string_utf8_byte_size(v_value_679_);
v___x_681_ = lean_nat_dec_eq(v___x_680_, v___x_660_);
if (v___x_681_ == 0)
{
lean_object* v___x_682_; 
v___x_682_ = l_Std_Http_Internal_unquoteHttpString_x3f(v_value_679_);
if (!lean_is_scalar(v___x_682_))
{
lean_dec_ref_known(v___x_682_, 1);
return v___x_673_;
}
else
{
return v___x_681_;
}
}
else
{
uint8_t v___x_683_; 
lean_dec_ref(v_value_679_);
v___x_683_ = 0;
return v___x_683_;
}
}
}
else
{
uint8_t v___x_684_; 
lean_dec_ref_known(v___x_666_, 2);
lean_dec(v_tail_667_);
v___x_684_ = 0;
return v___x_684_;
}
}
else
{
uint8_t v___x_685_; 
lean_dec(v___x_666_);
v___x_685_ = 0;
return v___x_685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter___boxed(lean_object* v_param_686_){
_start:
{
uint8_t v_res_687_; lean_object* v_r_688_; 
v_res_687_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(v_param_686_);
v_r_688_ = lean_box(v_res_687_);
return v_r_688_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1(lean_object* v_param_689_, lean_object* v___x_690_, lean_object* v___x_691_, lean_object* v_inst_692_, lean_object* v_R_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___redArg(v_param_689_, v___x_690_, v___x_691_, v_a_694_, v_b_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1___boxed(lean_object* v_param_697_, lean_object* v___x_698_, lean_object* v___x_699_, lean_object* v_inst_700_, lean_object* v_R_701_, lean_object* v_a_702_, lean_object* v_b_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter_spec__1(v_param_697_, v___x_698_, v___x_699_, v_inst_700_, v_R_701_, v_a_702_, v_b_703_);
lean_dec_ref(v___x_698_);
return v_res_704_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(lean_object* v_s_705_, lean_object* v_i_706_, lean_object* v_j_707_){
_start:
{
uint32_t v___y_713_; uint32_t v___y_719_; uint8_t v___y_725_; uint8_t v___x_761_; 
v___x_761_ = lean_nat_dec_lt(v_i_706_, v_j_707_);
if (v___x_761_ == 0)
{
uint8_t v___x_762_; 
lean_dec(v_i_706_);
v___x_762_ = 1;
return v___x_762_;
}
else
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = lean_string_utf8_byte_size(v_s_705_);
v___x_764_ = lean_nat_dec_lt(v_i_706_, v___x_763_);
if (v___x_764_ == 0)
{
uint8_t v___x_765_; 
v___x_765_ = 0;
v___y_725_ = v___x_765_;
goto v___jp_724_;
}
else
{
uint8_t v___x_766_; 
lean_inc(v_i_706_);
v___x_766_ = lean_string_get_byte_fast(v_s_705_, v_i_706_);
v___y_725_ = v___x_766_;
goto v___jp_724_;
}
}
v___jp_708_:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_unsigned_to_nat(1u);
v___x_710_ = lean_nat_add(v_i_706_, v___x_709_);
lean_dec(v_i_706_);
v_i_706_ = v___x_710_;
goto _start;
}
v___jp_712_:
{
uint32_t v___x_714_; uint8_t v___x_715_; 
v___x_714_ = 97;
v___x_715_ = lean_uint32_dec_le(v___x_714_, v___y_713_);
if (v___x_715_ == 0)
{
lean_dec(v_i_706_);
return v___x_715_;
}
else
{
uint32_t v___x_716_; uint8_t v___x_717_; 
v___x_716_ = 122;
v___x_717_ = lean_uint32_dec_le(v___y_713_, v___x_716_);
if (v___x_717_ == 0)
{
lean_dec(v_i_706_);
return v___x_717_;
}
else
{
goto v___jp_708_;
}
}
}
v___jp_718_:
{
uint32_t v___x_720_; uint8_t v___x_721_; 
v___x_720_ = 65;
v___x_721_ = lean_uint32_dec_le(v___x_720_, v___y_719_);
if (v___x_721_ == 0)
{
v___y_713_ = v___y_719_;
goto v___jp_712_;
}
else
{
uint32_t v___x_722_; uint8_t v___x_723_; 
v___x_722_ = 90;
v___x_723_ = lean_uint32_dec_le(v___y_719_, v___x_722_);
if (v___x_723_ == 0)
{
v___y_713_ = v___y_719_;
goto v___jp_712_;
}
else
{
goto v___jp_708_;
}
}
}
v___jp_724_:
{
uint32_t v___x_726_; uint32_t v___x_727_; uint8_t v___x_728_; 
v___x_726_ = lean_uint8_to_uint32(v___y_725_);
v___x_727_ = 33;
v___x_728_ = lean_uint32_dec_eq(v___x_726_, v___x_727_);
if (v___x_728_ == 0)
{
uint32_t v___x_729_; uint8_t v___x_730_; 
v___x_729_ = 35;
v___x_730_ = lean_uint32_dec_eq(v___x_726_, v___x_729_);
if (v___x_730_ == 0)
{
uint32_t v___x_731_; uint8_t v___x_732_; 
v___x_731_ = 36;
v___x_732_ = lean_uint32_dec_eq(v___x_726_, v___x_731_);
if (v___x_732_ == 0)
{
uint32_t v___x_733_; uint8_t v___x_734_; 
v___x_733_ = 37;
v___x_734_ = lean_uint32_dec_eq(v___x_726_, v___x_733_);
if (v___x_734_ == 0)
{
uint32_t v___x_735_; uint8_t v___x_736_; 
v___x_735_ = 38;
v___x_736_ = lean_uint32_dec_eq(v___x_726_, v___x_735_);
if (v___x_736_ == 0)
{
uint32_t v___x_737_; uint8_t v___x_738_; 
v___x_737_ = 39;
v___x_738_ = lean_uint32_dec_eq(v___x_726_, v___x_737_);
if (v___x_738_ == 0)
{
uint32_t v___x_739_; uint8_t v___x_740_; 
v___x_739_ = 42;
v___x_740_ = lean_uint32_dec_eq(v___x_726_, v___x_739_);
if (v___x_740_ == 0)
{
uint32_t v___x_741_; uint8_t v___x_742_; 
v___x_741_ = 43;
v___x_742_ = lean_uint32_dec_eq(v___x_726_, v___x_741_);
if (v___x_742_ == 0)
{
uint32_t v___x_743_; uint8_t v___x_744_; 
v___x_743_ = 45;
v___x_744_ = lean_uint32_dec_eq(v___x_726_, v___x_743_);
if (v___x_744_ == 0)
{
uint32_t v___x_745_; uint8_t v___x_746_; 
v___x_745_ = 46;
v___x_746_ = lean_uint32_dec_eq(v___x_726_, v___x_745_);
if (v___x_746_ == 0)
{
uint32_t v___x_747_; uint8_t v___x_748_; 
v___x_747_ = 94;
v___x_748_ = lean_uint32_dec_eq(v___x_726_, v___x_747_);
if (v___x_748_ == 0)
{
uint32_t v___x_749_; uint8_t v___x_750_; 
v___x_749_ = 95;
v___x_750_ = lean_uint32_dec_eq(v___x_726_, v___x_749_);
if (v___x_750_ == 0)
{
uint32_t v___x_751_; uint8_t v___x_752_; 
v___x_751_ = 96;
v___x_752_ = lean_uint32_dec_eq(v___x_726_, v___x_751_);
if (v___x_752_ == 0)
{
uint32_t v___x_753_; uint8_t v___x_754_; 
v___x_753_ = 124;
v___x_754_ = lean_uint32_dec_eq(v___x_726_, v___x_753_);
if (v___x_754_ == 0)
{
uint32_t v___x_755_; uint8_t v___x_756_; 
v___x_755_ = 126;
v___x_756_ = lean_uint32_dec_eq(v___x_726_, v___x_755_);
if (v___x_756_ == 0)
{
uint32_t v___x_757_; uint8_t v___x_758_; 
v___x_757_ = 48;
v___x_758_ = lean_uint32_dec_le(v___x_757_, v___x_726_);
if (v___x_758_ == 0)
{
v___y_719_ = v___x_726_;
goto v___jp_718_;
}
else
{
uint32_t v___x_759_; uint8_t v___x_760_; 
v___x_759_ = 57;
v___x_760_ = lean_uint32_dec_le(v___x_726_, v___x_759_);
if (v___x_760_ == 0)
{
v___y_719_ = v___x_726_;
goto v___jp_718_;
}
else
{
goto v___jp_708_;
}
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
else
{
goto v___jp_708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0___boxed(lean_object* v_s_767_, lean_object* v_i_768_, lean_object* v_j_769_){
_start:
{
uint8_t v_res_770_; lean_object* v_r_771_; 
v_res_770_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(v_s_767_, v_i_768_, v_j_769_);
lean_dec(v_j_769_);
lean_dec_ref(v_s_767_);
v_r_771_ = lean_box(v_res_770_);
return v_r_771_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(lean_object* v_s_772_, lean_object* v_start_773_, lean_object* v_acc_774_){
_start:
{
uint8_t v___x_775_; lean_object* v_stop_776_; lean_object* v___y_778_; lean_object* v_a_785_; lean_object* v_b_786_; uint8_t v___x_787_; 
v___x_775_ = 44;
lean_inc(v_start_773_);
v_stop_776_ = l_Std_Http_Internal_Bytes_findByte(v_s_772_, v___x_775_, v_start_773_);
v_a_785_ = l_Std_Http_Internal_Bytes_skipWhitespace(v_s_772_, v_start_773_, v_stop_776_);
lean_inc(v_stop_776_);
v_b_786_ = l_Std_Http_Internal_Bytes_skipWhitespaceBack(v_s_772_, v_a_785_, v_stop_776_);
v___x_787_ = lean_nat_dec_lt(v_a_785_, v_b_786_);
if (v___x_787_ == 0)
{
goto v___jp_788_;
}
else
{
uint8_t v___x_793_; 
lean_inc(v_a_785_);
v___x_793_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names_spec__0(v_s_772_, v_a_785_, v_b_786_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
lean_dec(v_b_786_);
lean_dec(v_a_785_);
lean_dec(v_stop_776_);
lean_dec_ref(v_acc_774_);
v___x_794_ = lean_box(0);
return v___x_794_;
}
else
{
goto v___jp_788_;
}
}
v___jp_777_:
{
lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_779_ = lean_string_utf8_byte_size(v_s_772_);
v___x_780_ = lean_nat_dec_lt(v_stop_776_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; 
lean_dec(v_stop_776_);
v___x_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_781_, 0, v___y_778_);
return v___x_781_;
}
else
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = lean_nat_add(v_stop_776_, v___x_782_);
lean_dec(v_stop_776_);
v_start_773_ = v___x_783_;
v_acc_774_ = v___y_778_;
goto _start;
}
}
v___jp_788_:
{
if (v___x_787_ == 0)
{
lean_dec(v_b_786_);
lean_dec(v_a_785_);
v___y_778_ = v_acc_774_;
goto v___jp_777_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_789_ = lean_string_utf8_extract(v_s_772_, v_a_785_, v_b_786_);
lean_dec(v_b_786_);
lean_dec(v_a_785_);
v___x_790_ = lean_unsigned_to_nat(0u);
v___x_791_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_789_, v___x_790_);
v___x_792_ = lean_array_push(v_acc_774_, v___x_791_);
v___y_778_ = v___x_792_;
goto v___jp_777_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names___boxed(lean_object* v_s_795_, lean_object* v_start_796_, lean_object* v_acc_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(v_s_795_, v_start_796_, v_acc_797_);
lean_dec_ref(v_s_795_);
return v_res_798_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(lean_object* v_x_799_){
_start:
{
if (!lean_is_scalar(v_x_799_))
{
lean_object* v_head_801_; lean_object* v_tail_802_; uint8_t v___x_803_; 
v_head_801_ = lean_ctor_get(v_x_799_, 0);
lean_inc(v_head_801_);
v_tail_802_ = lean_ctor_get(v_x_799_, 1);
lean_inc(v_tail_802_);
lean_dec_ref_known(v_x_799_, 2);
v___x_803_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_isTransferParameter(v_head_801_);
if (v___x_803_ == 0)
{
lean_dec(v_tail_802_);
return v___x_803_;
}
else
{
v_x_799_ = v_tail_802_;
goto _start;
}
}
else
{
uint8_t v___x_800_; 
v___x_800_ = 1;
return v___x_800_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0___boxed(lean_object* v_x_805_){
_start:
{
uint8_t v_res_806_; lean_object* v_r_807_; 
v_res_806_ = l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(v_x_805_);
v_r_807_ = lean_box(v_res_806_);
return v_r_807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(lean_object* v_as_808_, size_t v_i_809_, size_t v_stop_810_, lean_object* v_b_811_){
_start:
{
lean_object* v_val_813_; lean_object* v_val_818_; uint8_t v___x_820_; 
v___x_820_ = lean_usize_dec_eq(v_i_809_, v_stop_810_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v_startInclusive_826_; lean_object* v_endExclusive_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_853_; 
v___x_821_ = lean_array_uget_borrowed(v_as_808_, v_i_809_);
v___x_822_ = lean_unsigned_to_nat(0u);
v___x_823_ = lean_string_utf8_byte_size(v___x_821_);
lean_inc(v___x_821_);
v___x_824_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_824_, 0, v___x_821_);
lean_ctor_set(v___x_824_, 1, v___x_822_);
lean_ctor_set(v___x_824_, 2, v___x_823_);
v___x_825_ = l_String_Slice_trimAscii(v___x_824_);
v_startInclusive_826_ = lean_ctor_get(v___x_825_, 1);
v_endExclusive_827_ = lean_ctor_get(v___x_825_, 2);
v_isSharedCheck_853_ = !lean_is_exclusive(v___x_825_);
if (v_isSharedCheck_853_ == 0)
{
lean_object* v_unused_854_; 
v_unused_854_ = lean_ctor_get(v___x_825_, 0);
lean_dec(v_unused_854_);
v___x_829_ = v___x_825_;
v_isShared_830_ = v_isSharedCheck_853_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_endExclusive_827_);
lean_inc(v_startInclusive_826_);
lean_dec(v___x_825_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_853_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_831_; uint8_t v___x_832_; 
v___x_831_ = lean_nat_sub(v_endExclusive_827_, v_startInclusive_826_);
lean_dec(v_startInclusive_826_);
lean_dec(v_endExclusive_827_);
v___x_832_ = lean_nat_dec_eq(v___x_831_, v___x_822_);
lean_dec(v___x_831_);
if (v___x_832_ == 0)
{
uint32_t v___x_833_; lean_object* v___x_834_; 
v___x_833_ = 59;
v___x_834_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v___x_821_, v___x_833_);
if (lean_obj_tag(v___x_834_) == 1)
{
lean_object* v_head_835_; lean_object* v_tail_836_; lean_object* v___x_837_; lean_object* v___x_839_; 
v_head_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_head_835_);
v_tail_836_ = lean_ctor_get(v___x_834_, 1);
lean_inc(v_tail_836_);
lean_dec_ref_known(v___x_834_, 2);
v___x_837_ = lean_string_utf8_byte_size(v_head_835_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 2, v___x_837_);
lean_ctor_set(v___x_829_, 1, v___x_822_);
lean_ctor_set(v___x_829_, 0, v_head_835_);
v___x_839_ = v___x_829_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v___x_822_);
lean_ctor_set(v_reuseFailAlloc_851_, 2, v___x_837_);
v___x_839_ = v_reuseFailAlloc_851_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v_name_842_; uint8_t v___x_843_; 
v___x_840_ = l_String_Slice_trimAscii(v___x_839_);
v___x_841_ = l_String_Slice_toString(v___x_840_);
lean_dec_ref(v___x_840_);
v_name_842_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_841_, v___x_822_);
lean_inc_ref(v_name_842_);
v___x_843_ = l_Std_Http_Internal_isTokenImpl(v_name_842_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; 
lean_dec_ref(v_name_842_);
lean_dec(v_tail_836_);
lean_dec_ref(v_b_811_);
v___x_844_ = lean_box(0);
return v___x_844_;
}
else
{
uint8_t v___x_845_; 
lean_inc(v_tail_836_);
v___x_845_ = l_List_all___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__0(v_tail_836_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; 
lean_dec_ref(v_name_842_);
lean_dec(v_tail_836_);
lean_dec_ref(v_b_811_);
v___x_846_ = lean_box(0);
return v___x_846_;
}
else
{
uint8_t v___x_847_; 
v___x_847_ = l_List_isEmpty___redArg(v_tail_836_);
lean_dec(v_tail_836_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_848_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0));
v___x_849_ = lean_string_dec_eq(v_name_842_, v___x_848_);
if (v___x_849_ == 0)
{
v_val_818_ = v_name_842_;
goto v___jp_817_;
}
else
{
lean_object* v___x_850_; 
lean_dec_ref(v_name_842_);
lean_dec_ref(v_b_811_);
v___x_850_ = lean_box(0);
return v___x_850_;
}
}
else
{
v_val_818_ = v_name_842_;
goto v___jp_817_;
}
}
}
}
}
else
{
lean_object* v___x_852_; 
lean_dec(v___x_834_);
lean_del_object(v___x_829_);
lean_dec_ref(v_b_811_);
v___x_852_ = lean_box(0);
return v___x_852_;
}
}
else
{
lean_del_object(v___x_829_);
v_val_813_ = v_b_811_;
goto v___jp_812_;
}
}
}
else
{
lean_object* v___x_855_; 
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v_b_811_);
return v___x_855_;
}
v___jp_812_:
{
size_t v___x_814_; size_t v___x_815_; 
v___x_814_ = ((size_t)1ULL);
v___x_815_ = lean_usize_add(v_i_809_, v___x_814_);
v_i_809_ = v___x_815_;
v_b_811_ = v_val_813_;
goto _start;
}
v___jp_817_:
{
lean_object* v___x_819_; 
v___x_819_ = lean_array_push(v_b_811_, v_val_818_);
v_val_813_ = v___x_819_;
goto v___jp_812_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2___boxed(lean_object* v_as_856_, lean_object* v_i_857_, lean_object* v_stop_858_, lean_object* v_b_859_){
_start:
{
size_t v_i_boxed_860_; size_t v_stop_boxed_861_; lean_object* v_res_862_; 
v_i_boxed_860_ = lean_unbox_usize(v_i_857_);
lean_dec(v_i_857_);
v_stop_boxed_861_ = lean_unbox_usize(v_stop_858_);
lean_dec(v_stop_858_);
v_res_862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_856_, v_i_boxed_860_, v_stop_boxed_861_, v_b_859_);
lean_dec_ref(v_as_856_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(lean_object* v_as_865_, lean_object* v_start_866_, lean_object* v_stop_867_){
_start:
{
lean_object* v___x_868_; uint8_t v___x_869_; 
v___x_868_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_869_ = lean_nat_dec_lt(v_start_866_, v_stop_867_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; 
v___x_870_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_870_;
}
else
{
lean_object* v___x_871_; uint8_t v___x_872_; 
v___x_871_ = lean_array_get_size(v_as_865_);
v___x_872_ = lean_nat_dec_le(v_stop_867_, v___x_871_);
if (v___x_872_ == 0)
{
uint8_t v___x_873_; 
v___x_873_ = lean_nat_dec_lt(v_start_866_, v___x_871_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; 
v___x_874_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_874_;
}
else
{
size_t v___x_875_; size_t v___x_876_; lean_object* v___x_877_; 
v___x_875_ = lean_usize_of_nat(v_start_866_);
v___x_876_ = lean_usize_of_nat(v___x_871_);
v___x_877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_865_, v___x_875_, v___x_876_, v___x_868_);
return v___x_877_;
}
}
else
{
size_t v___x_878_; size_t v___x_879_; lean_object* v___x_880_; 
v___x_878_ = lean_usize_of_nat(v_start_866_);
v___x_879_ = lean_usize_of_nat(v_stop_867_);
v___x_880_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2_spec__2(v_as_865_, v___x_878_, v___x_879_, v___x_868_);
return v___x_880_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___boxed(lean_object* v_as_881_, lean_object* v_start_882_, lean_object* v_stop_883_){
_start:
{
lean_object* v_res_884_; 
v_res_884_ = l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(v_as_881_, v_start_882_, v_stop_883_);
lean_dec(v_stop_883_);
lean_dec(v_start_882_);
lean_dec_ref(v_as_881_);
return v_res_884_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(lean_object* v_s_885_, lean_object* v_i_886_){
_start:
{
lean_object* v___x_891_; uint8_t v___x_892_; 
v___x_891_ = lean_string_utf8_byte_size(v_s_885_);
v___x_892_ = lean_nat_dec_lt(v_i_886_, v___x_891_);
if (v___x_892_ == 0)
{
uint8_t v___x_893_; 
lean_dec(v_i_886_);
v___x_893_ = 1;
return v___x_893_;
}
else
{
uint8_t v___x_894_; uint32_t v___x_902_; uint32_t v___x_913_; uint8_t v___x_914_; 
lean_inc(v_i_886_);
v___x_894_ = lean_string_get_byte_fast(v_s_885_, v_i_886_);
v___x_902_ = lean_uint8_to_uint32(v___x_894_);
v___x_913_ = 33;
v___x_914_ = lean_uint32_dec_eq(v___x_902_, v___x_913_);
if (v___x_914_ == 0)
{
uint32_t v___x_915_; uint8_t v___x_916_; 
v___x_915_ = 35;
v___x_916_ = lean_uint32_dec_eq(v___x_902_, v___x_915_);
if (v___x_916_ == 0)
{
uint32_t v___x_917_; uint8_t v___x_918_; 
v___x_917_ = 36;
v___x_918_ = lean_uint32_dec_eq(v___x_902_, v___x_917_);
if (v___x_918_ == 0)
{
uint32_t v___x_919_; uint8_t v___x_920_; 
v___x_919_ = 37;
v___x_920_ = lean_uint32_dec_eq(v___x_902_, v___x_919_);
if (v___x_920_ == 0)
{
uint32_t v___x_921_; uint8_t v___x_922_; 
v___x_921_ = 38;
v___x_922_ = lean_uint32_dec_eq(v___x_902_, v___x_921_);
if (v___x_922_ == 0)
{
uint32_t v___x_923_; uint8_t v___x_924_; 
v___x_923_ = 39;
v___x_924_ = lean_uint32_dec_eq(v___x_902_, v___x_923_);
if (v___x_924_ == 0)
{
uint32_t v___x_925_; uint8_t v___x_926_; 
v___x_925_ = 42;
v___x_926_ = lean_uint32_dec_eq(v___x_902_, v___x_925_);
if (v___x_926_ == 0)
{
uint32_t v___x_927_; uint8_t v___x_928_; 
v___x_927_ = 43;
v___x_928_ = lean_uint32_dec_eq(v___x_902_, v___x_927_);
if (v___x_928_ == 0)
{
uint32_t v___x_929_; uint8_t v___x_930_; 
v___x_929_ = 45;
v___x_930_ = lean_uint32_dec_eq(v___x_902_, v___x_929_);
if (v___x_930_ == 0)
{
uint32_t v___x_931_; uint8_t v___x_932_; 
v___x_931_ = 46;
v___x_932_ = lean_uint32_dec_eq(v___x_902_, v___x_931_);
if (v___x_932_ == 0)
{
uint32_t v___x_933_; uint8_t v___x_934_; 
v___x_933_ = 94;
v___x_934_ = lean_uint32_dec_eq(v___x_902_, v___x_933_);
if (v___x_934_ == 0)
{
uint32_t v___x_935_; uint8_t v___x_936_; 
v___x_935_ = 95;
v___x_936_ = lean_uint32_dec_eq(v___x_902_, v___x_935_);
if (v___x_936_ == 0)
{
uint32_t v___x_937_; uint8_t v___x_938_; 
v___x_937_ = 96;
v___x_938_ = lean_uint32_dec_eq(v___x_902_, v___x_937_);
if (v___x_938_ == 0)
{
uint32_t v___x_939_; uint8_t v___x_940_; 
v___x_939_ = 124;
v___x_940_ = lean_uint32_dec_eq(v___x_902_, v___x_939_);
if (v___x_940_ == 0)
{
uint32_t v___x_941_; uint8_t v___x_942_; 
v___x_941_ = 126;
v___x_942_ = lean_uint32_dec_eq(v___x_902_, v___x_941_);
if (v___x_942_ == 0)
{
uint32_t v___x_943_; uint8_t v___x_944_; 
v___x_943_ = 48;
v___x_944_ = lean_uint32_dec_le(v___x_943_, v___x_902_);
if (v___x_944_ == 0)
{
goto v___jp_908_;
}
else
{
uint32_t v___x_945_; uint8_t v___x_946_; 
v___x_945_ = 57;
v___x_946_ = lean_uint32_dec_le(v___x_902_, v___x_945_);
if (v___x_946_ == 0)
{
goto v___jp_908_;
}
else
{
goto v___jp_887_;
}
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
v___jp_895_:
{
uint8_t v___x_896_; uint8_t v___x_897_; 
v___x_896_ = 32;
v___x_897_ = lean_uint8_dec_eq(v___x_894_, v___x_896_);
if (v___x_897_ == 0)
{
uint8_t v___x_898_; uint8_t v___x_899_; 
v___x_898_ = 9;
v___x_899_ = lean_uint8_dec_eq(v___x_894_, v___x_898_);
if (v___x_899_ == 0)
{
uint8_t v___x_900_; uint8_t v___x_901_; 
v___x_900_ = 44;
v___x_901_ = lean_uint8_dec_eq(v___x_894_, v___x_900_);
if (v___x_901_ == 0)
{
lean_dec(v_i_886_);
return v___x_901_;
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
else
{
goto v___jp_887_;
}
}
v___jp_903_:
{
uint32_t v___x_904_; uint8_t v___x_905_; 
v___x_904_ = 97;
v___x_905_ = lean_uint32_dec_le(v___x_904_, v___x_902_);
if (v___x_905_ == 0)
{
goto v___jp_895_;
}
else
{
uint32_t v___x_906_; uint8_t v___x_907_; 
v___x_906_ = 122;
v___x_907_ = lean_uint32_dec_le(v___x_902_, v___x_906_);
if (v___x_907_ == 0)
{
goto v___jp_895_;
}
else
{
goto v___jp_887_;
}
}
}
v___jp_908_:
{
uint32_t v___x_909_; uint8_t v___x_910_; 
v___x_909_ = 65;
v___x_910_ = lean_uint32_dec_le(v___x_909_, v___x_902_);
if (v___x_910_ == 0)
{
goto v___jp_903_;
}
else
{
uint32_t v___x_911_; uint8_t v___x_912_; 
v___x_911_ = 90;
v___x_912_ = lean_uint32_dec_le(v___x_902_, v___x_911_);
if (v___x_912_ == 0)
{
goto v___jp_903_;
}
else
{
goto v___jp_887_;
}
}
}
}
v___jp_887_:
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = lean_unsigned_to_nat(1u);
v___x_889_ = lean_nat_add(v_i_886_, v___x_888_);
lean_dec(v_i_886_);
v_i_886_ = v___x_889_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1___boxed(lean_object* v_s_947_, lean_object* v_i_948_){
_start:
{
uint8_t v_res_949_; lean_object* v_r_950_; 
v_res_949_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(v_s_947_, v_i_948_);
lean_dec_ref(v_s_947_);
v_r_950_ = lean_box(v_res_949_);
return v_r_950_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f(lean_object* v_v_951_){
_start:
{
lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_952_ = lean_unsigned_to_nat(0u);
v___x_953_ = l_Std_Http_Internal_Bytes_allFrom___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__1(v_v_951_, v___x_952_);
if (v___x_953_ == 0)
{
uint32_t v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_954_ = 44;
v___x_955_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes(v_v_951_, v___x_954_);
v___x_956_ = lean_array_mk(v___x_955_);
v___x_957_ = lean_array_get_size(v___x_956_);
v___x_958_ = l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2(v___x_956_, v___x_952_, v___x_957_);
lean_dec_ref(v___x_956_);
return v___x_958_;
}
else
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_960_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_parseCodings_x3f_names(v_v_951_, v___x_952_, v___x_959_);
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseCodings_x3f___boxed(lean_object* v_v_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v_v_961_);
lean_dec_ref(v_v_961_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(lean_object* v_as_963_, size_t v_i_964_, size_t v_stop_965_, lean_object* v_b_966_){
_start:
{
uint8_t v___x_967_; 
v___x_967_ = lean_usize_dec_eq(v_i_964_, v_stop_965_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = lean_array_uget_borrowed(v_as_963_, v_i_964_);
v___x_969_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v___x_968_);
if (!lean_is_scalar(v___x_969_))
{
lean_object* v_val_970_; lean_object* v___x_971_; size_t v___x_972_; size_t v___x_973_; 
v_val_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_val_970_);
lean_dec_ref_known(v___x_969_, 1);
v___x_971_ = l_Array_append___redArg(v_b_966_, v_val_970_);
lean_dec(v_val_970_);
v___x_972_ = ((size_t)1ULL);
v___x_973_ = lean_usize_add(v_i_964_, v___x_972_);
v_i_964_ = v___x_973_;
v_b_966_ = v___x_971_;
goto _start;
}
else
{
lean_dec_ref(v_b_966_);
return v___x_969_;
}
}
else
{
lean_object* v___x_975_; 
v___x_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_975_, 0, v_b_966_);
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0___boxed(lean_object* v_as_976_, lean_object* v_i_977_, lean_object* v_stop_978_, lean_object* v_b_979_){
_start:
{
size_t v_i_boxed_980_; size_t v_stop_boxed_981_; lean_object* v_res_982_; 
v_i_boxed_980_ = lean_unbox_usize(v_i_977_);
lean_dec(v_i_977_);
v_stop_boxed_981_ = lean_unbox_usize(v_stop_978_);
lean_dec(v_stop_978_);
v_res_982_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(v_as_976_, v_i_boxed_980_, v_stop_boxed_981_, v_b_979_);
lean_dec_ref(v_as_976_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(lean_object* v_values_983_){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_984_ = lean_unsigned_to_nat(0u);
v___x_985_ = ((lean_object*)(l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList___closed__0));
v___x_986_ = lean_array_get_size(v_values_983_);
v___x_987_ = lean_nat_dec_lt(v___x_984_, v___x_986_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; 
v___x_988_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Header_TransferEncoding_parseCodings_x3f_spec__2___closed__0));
return v___x_988_;
}
else
{
size_t v___x_989_; size_t v___x_990_; lean_object* v___x_991_; 
v___x_989_ = ((size_t)0ULL);
v___x_990_ = lean_usize_of_nat(v___x_986_);
v___x_991_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_parseFieldLines_x3f_spec__0(v_values_983_, v___x_989_, v___x_990_, v___x_985_);
return v___x_991_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f___boxed(lean_object* v_values_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(v_values_992_);
lean_dec_ref(v_values_992_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse(lean_object* v_v_994_){
_start:
{
lean_object* v___x_995_; 
v___x_995_ = l_Std_Http_Header_TransferEncoding_parseCodings_x3f(v_v_994_);
if (!lean_is_scalar(v___x_995_))
{
lean_object* v_val_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1006_; 
v_val_997_ = lean_ctor_get(v___x_995_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_999_ = v___x_995_;
v_isShared_1000_ = v_isSharedCheck_1006_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_val_997_);
lean_dec(v___x_995_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1006_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
uint8_t v___x_1001_; 
v___x_1001_ = l_Std_Http_Header_TransferEncoding_Validate(v_val_997_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; 
lean_del_object(v___x_999_);
lean_dec(v_val_997_);
v___x_1002_ = lean_box(0);
return v___x_1002_;
}
else
{
lean_object* v___x_1004_; 
if (v_isShared_1000_ == 0)
{
v___x_1004_ = v___x_999_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_val_997_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
}
}
else
{
lean_object* v___x_996_; 
v___x_996_ = lean_box(0);
return v___x_996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_parse___boxed(lean_object* v_v_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Std_Http_Header_TransferEncoding_parse(v_v_1007_);
lean_dec_ref(v_v_1007_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(lean_object* v_as_1009_, size_t v_i_1010_, size_t v_stop_1011_, lean_object* v_b_1012_){
_start:
{
uint8_t v___x_1013_; 
v___x_1013_ = lean_usize_dec_eq(v_i_1010_, v_stop_1011_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1014_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_Validate_spec__1___closed__0));
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_sub(v_i_1010_, v___x_1015_);
v___x_1017_ = lean_array_uget_borrowed(v_as_1009_, v___x_1016_);
v___x_1018_ = lean_string_dec_eq(v___x_1017_, v___x_1014_);
if (v___x_1018_ == 0)
{
v_i_1010_ = v___x_1016_;
goto _start;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = lean_unsigned_to_nat(1u);
v___x_1021_ = lean_nat_add(v_b_1012_, v___x_1020_);
lean_dec(v_b_1012_);
v_i_1010_ = v___x_1016_;
v_b_1012_ = v___x_1021_;
goto _start;
}
}
else
{
return v_b_1012_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0___boxed(lean_object* v_as_1023_, lean_object* v_i_1024_, lean_object* v_stop_1025_, lean_object* v_b_1026_){
_start:
{
size_t v_i_boxed_1027_; size_t v_stop_boxed_1028_; lean_object* v_res_1029_; 
v_i_boxed_1027_ = lean_unbox_usize(v_i_1024_);
lean_dec(v_i_1024_);
v_stop_boxed_1028_ = lean_unbox_usize(v_stop_1025_);
lean_dec(v_stop_1025_);
v_res_1029_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(v_as_1023_, v_i_boxed_1027_, v_stop_boxed_1028_, v_b_1026_);
lean_dec_ref(v_as_1023_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object* v_values_1030_){
_start:
{
uint8_t v___y_1032_; lean_object* v___y_1033_; lean_object* v___x_1039_; 
v___x_1039_ = l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(v_values_1030_);
if (!lean_is_scalar(v___x_1039_))
{
lean_object* v_val_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1066_; 
v_val_1041_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1066_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1043_ = v___x_1039_;
v_isShared_1044_ = v_isSharedCheck_1066_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_val_1041_);
lean_dec(v___x_1039_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1066_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___y_1046_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1059_ = lean_array_get_size(v_val_1041_);
v___x_1060_ = lean_unsigned_to_nat(1u);
v___x_1061_ = lean_nat_sub(v___x_1059_, v___x_1060_);
v___x_1062_ = lean_nat_dec_lt(v___x_1061_, v___x_1059_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; 
lean_dec(v___x_1061_);
v___x_1063_ = lean_box(0);
v___y_1046_ = v___x_1063_;
goto v___jp_1045_;
}
else
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = lean_array_fget_borrowed(v_val_1041_, v___x_1061_);
lean_dec(v___x_1061_);
lean_inc(v___x_1064_);
v___x_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
v___y_1046_ = v___x_1065_;
goto v___jp_1045_;
}
v___jp_1045_:
{
lean_object* v___x_1047_; uint8_t v___x_1048_; 
v___x_1047_ = ((lean_object*)(l_Std_Http_Header_TransferEncoding_Validate___closed__0));
v___x_1048_ = l_instBEqOption_beq___at___00Std_Http_Header_TransferEncoding_Validate_spec__0(v___y_1046_, v___x_1047_);
lean_dec(v___y_1046_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1049_; lean_object* v___x_1051_; 
lean_dec(v_val_1041_);
v___x_1049_ = lean_box(v___x_1048_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v___x_1049_);
v___x_1051_ = v___x_1043_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
else
{
lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; 
lean_del_object(v___x_1043_);
v___x_1053_ = lean_unsigned_to_nat(0u);
v___x_1054_ = lean_array_get_size(v_val_1041_);
v___x_1055_ = lean_nat_dec_lt(v___x_1053_, v___x_1054_);
if (v___x_1055_ == 0)
{
lean_dec(v_val_1041_);
v___y_1032_ = v___x_1048_;
v___y_1033_ = v___x_1053_;
goto v___jp_1031_;
}
else
{
size_t v___x_1056_; size_t v___x_1057_; lean_object* v___x_1058_; 
v___x_1056_ = lean_usize_of_nat(v___x_1054_);
v___x_1057_ = ((size_t)0ULL);
v___x_1058_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f_spec__0(v_val_1041_, v___x_1056_, v___x_1057_, v___x_1053_);
lean_dec(v_val_1041_);
v___y_1032_ = v___x_1048_;
v___y_1033_ = v___x_1058_;
goto v___jp_1031_;
}
}
}
}
}
else
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_box(0);
return v___x_1040_;
}
v___jp_1031_:
{
lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = lean_nat_dec_eq(v___y_1033_, v___x_1034_);
lean_dec(v___y_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
v___x_1036_ = lean_box(0);
return v___x_1036_;
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = lean_box(v___y_1032_);
v___x_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1037_);
return v___x_1038_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f___boxed(lean_object* v_values_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(v_values_1067_);
lean_dec_ref(v_values_1067_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_TransferEncoding_serialize(lean_object* v_te_1069_){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v_value_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1070_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1));
v___x_1071_ = lean_array_to_list(v_te_1069_);
v_value_1072_ = l_String_intercalate(v___x_1070_, v___x_1071_);
v___x_1073_ = l_Std_Http_Header_Name_transferEncoding;
v___x_1074_ = l_Std_Http_Header_Value_ofString_x21(v_value_1072_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1073_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___redArg(lean_object* v_x_1094_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1095_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5));
v___x_1096_ = ((lean_object*)(l_Std_Http_Header_instReprConnection_repr___redArg___closed__3));
v___x_1097_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__7);
v___x_1098_ = l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0(v_x_1094_);
v___x_1099_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
v___x_1100_ = 0;
v___x_1101_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1101_, 0, v___x_1099_);
lean_ctor_set_uint8(v___x_1101_, sizeof(void*)*1, v___x_1100_);
v___x_1102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1096_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
v___x_1103_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2));
v___x_1104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1102_);
lean_ctor_set(v___x_1104_, 1, v___x_1103_);
v___x_1105_ = lean_box(1);
v___x_1106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1104_);
lean_ctor_set(v___x_1106_, 1, v___x_1105_);
v___x_1107_ = ((lean_object*)(l_Std_Http_Header_instReprConnection_repr___redArg___closed__5));
v___x_1108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
v___x_1109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v___x_1095_);
v___x_1110_ = ((lean_object*)(l_Std_Http_Header_instReprTransferEncoding_repr___redArg___closed__8));
v___x_1111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1113_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_1114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
lean_ctor_set(v___x_1114_, 1, v___x_1111_);
v___x_1115_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_1116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1114_);
lean_ctor_set(v___x_1116_, 1, v___x_1115_);
v___x_1117_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1112_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
v___x_1118_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
lean_ctor_set_uint8(v___x_1118_, sizeof(void*)*1, v___x_1100_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr(lean_object* v_x_1119_, lean_object* v_prec_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Std_Http_Header_instReprConnection_repr___redArg(v_x_1119_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprConnection_repr___boxed(lean_object* v_x_1122_, lean_object* v_prec_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Std_Http_Header_instReprConnection_repr(v_x_1122_, v_prec_1123_);
lean_dec(v_prec_1123_);
return v_res_1124_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(lean_object* v_token_1127_, lean_object* v_as_1128_, size_t v_i_1129_, size_t v_stop_1130_){
_start:
{
uint8_t v___x_1131_; 
v___x_1131_ = lean_usize_dec_eq(v_i_1129_, v_stop_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1132_ = lean_array_uget_borrowed(v_as_1128_, v_i_1129_);
v___x_1133_ = lean_string_dec_eq(v___x_1132_, v_token_1127_);
if (v___x_1133_ == 0)
{
size_t v___x_1134_; size_t v___x_1135_; 
v___x_1134_ = ((size_t)1ULL);
v___x_1135_ = lean_usize_add(v_i_1129_, v___x_1134_);
v_i_1129_ = v___x_1135_;
goto _start;
}
else
{
return v___x_1133_;
}
}
else
{
uint8_t v___x_1137_; 
v___x_1137_ = 0;
return v___x_1137_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0___boxed(lean_object* v_token_1138_, lean_object* v_as_1139_, lean_object* v_i_1140_, lean_object* v_stop_1141_){
_start:
{
size_t v_i_boxed_1142_; size_t v_stop_boxed_1143_; uint8_t v_res_1144_; lean_object* v_r_1145_; 
v_i_boxed_1142_ = lean_unbox_usize(v_i_1140_);
lean_dec(v_i_1140_);
v_stop_boxed_1143_ = lean_unbox_usize(v_stop_1141_);
lean_dec(v_stop_1141_);
v_res_1144_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(v_token_1138_, v_as_1139_, v_i_boxed_1142_, v_stop_boxed_1143_);
lean_dec_ref(v_as_1139_);
lean_dec_ref(v_token_1138_);
v_r_1145_ = lean_box(v_res_1144_);
return v_r_1145_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_containsToken(lean_object* v_connection_1146_, lean_object* v_token_1147_){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v___x_1148_ = lean_unsigned_to_nat(0u);
v___x_1149_ = lean_array_get_size(v_connection_1146_);
v___x_1150_ = lean_nat_dec_lt(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_dec_ref(v_token_1147_);
return v___x_1150_;
}
else
{
lean_object* v___x_1151_; 
v___x_1151_ = lean_string_utf8_byte_size(v_token_1147_);
if (v___x_1150_ == 0)
{
lean_dec_ref(v_token_1147_);
return v___x_1150_;
}
else
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v_token_1155_; size_t v___x_1156_; size_t v___x_1157_; uint8_t v___x_1158_; 
v___x_1152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1152_, 0, v_token_1147_);
lean_ctor_set(v___x_1152_, 1, v___x_1148_);
lean_ctor_set(v___x_1152_, 2, v___x_1151_);
v___x_1153_ = l_String_Slice_trimAscii(v___x_1152_);
v___x_1154_ = l_String_Slice_toString(v___x_1153_);
lean_dec_ref(v___x_1153_);
v_token_1155_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_1154_, v___x_1148_);
v___x_1156_ = ((size_t)0ULL);
v___x_1157_ = lean_usize_of_nat(v___x_1149_);
v___x_1158_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_containsToken_spec__0(v_token_1155_, v_connection_1146_, v___x_1156_, v___x_1157_);
lean_dec_ref(v_token_1155_);
return v___x_1158_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_containsToken___boxed(lean_object* v_connection_1159_, lean_object* v_token_1160_){
_start:
{
uint8_t v_res_1161_; lean_object* v_r_1162_; 
v_res_1161_ = l_Std_Http_Header_Connection_containsToken(v_connection_1159_, v_token_1160_);
lean_dec_ref(v_connection_1159_);
v_r_1162_ = lean_box(v_res_1161_);
return v_r_1162_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_Connection_shouldClose(lean_object* v_connection_1164_){
_start:
{
lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1165_ = ((lean_object*)(l_Std_Http_Header_Connection_shouldClose___closed__0));
v___x_1166_ = l_Std_Http_Header_Connection_containsToken(v_connection_1164_, v___x_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_shouldClose___boxed(lean_object* v_connection_1167_){
_start:
{
uint8_t v_res_1168_; lean_object* v_r_1169_; 
v_res_1168_ = l_Std_Http_Header_Connection_shouldClose(v_connection_1167_);
lean_dec_ref(v_connection_1167_);
v_r_1169_ = lean_box(v_res_1168_);
return v_r_1169_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(lean_object* v_as_1170_, size_t v_i_1171_, size_t v_stop_1172_){
_start:
{
uint8_t v___x_1173_; 
v___x_1173_ = lean_usize_dec_eq(v_i_1171_, v_stop_1172_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1174_ = lean_array_uget_borrowed(v_as_1170_, v_i_1171_);
lean_inc(v___x_1174_);
v___x_1175_ = l_Std_Http_Internal_isTokenImpl(v___x_1174_);
if (v___x_1175_ == 0)
{
uint8_t v___x_1176_; 
v___x_1176_ = 1;
return v___x_1176_;
}
else
{
size_t v___x_1177_; size_t v___x_1178_; 
v___x_1177_ = ((size_t)1ULL);
v___x_1178_ = lean_usize_add(v_i_1171_, v___x_1177_);
v_i_1171_ = v___x_1178_;
goto _start;
}
}
else
{
uint8_t v___x_1180_; 
v___x_1180_ = 0;
return v___x_1180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0___boxed(lean_object* v_as_1181_, lean_object* v_i_1182_, lean_object* v_stop_1183_){
_start:
{
size_t v_i_boxed_1184_; size_t v_stop_boxed_1185_; uint8_t v_res_1186_; lean_object* v_r_1187_; 
v_i_boxed_1184_ = lean_unbox_usize(v_i_1182_);
lean_dec(v_i_1182_);
v_stop_boxed_1185_ = lean_unbox_usize(v_stop_1183_);
lean_dec(v_stop_1183_);
v_res_1186_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(v_as_1181_, v_i_boxed_1184_, v_stop_boxed_1185_);
lean_dec_ref(v_as_1181_);
v_r_1187_ = lean_box(v_res_1186_);
return v_r_1187_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse(lean_object* v_v_1188_){
_start:
{
lean_object* v___x_1189_; lean_object* v_val_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1210_; 
v___x_1189_ = l___private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList(v_v_1188_);
v_val_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1210_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1210_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1210_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_val_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1210_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = lean_array_get_size(v_val_1190_);
v___x_1196_ = lean_nat_dec_lt(v___x_1194_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1198_; 
if (v_isShared_1193_ == 0)
{
v___x_1198_ = v___x_1192_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_val_1190_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
else
{
if (v___x_1196_ == 0)
{
lean_object* v___x_1201_; 
if (v_isShared_1193_ == 0)
{
v___x_1201_ = v___x_1192_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_val_1190_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
else
{
size_t v___x_1203_; size_t v___x_1204_; uint8_t v___x_1205_; 
v___x_1203_ = ((size_t)0ULL);
v___x_1204_ = lean_usize_of_nat(v___x_1195_);
v___x_1205_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Header_Connection_parse_spec__0(v_val_1190_, v___x_1203_, v___x_1204_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1207_; 
if (v_isShared_1193_ == 0)
{
v___x_1207_ = v___x_1192_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_val_1190_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
return v___x_1207_;
}
}
else
{
lean_object* v___x_1209_; 
lean_del_object(v___x_1192_);
lean_dec(v_val_1190_);
v___x_1209_ = lean_box(0);
return v___x_1209_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_parse___boxed(lean_object* v_v_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l_Std_Http_Header_Connection_parse(v_v_1211_);
lean_dec_ref(v_v_1211_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Connection_serialize(lean_object* v_connection_1213_){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v_value_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1214_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__1));
v___x_1215_ = lean_array_to_list(v_connection_1213_);
v_value_1216_ = l_String_intercalate(v___x_1214_, v___x_1215_);
v___x_1217_ = l_Std_Http_Header_Name_connection;
v___x_1218_ = l_Std_Http_Header_Value_ofString_x21(v_value_1216_);
v___x_1219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1217_);
lean_ctor_set(v___x_1219_, 1, v___x_1218_);
return v___x_1219_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = lean_unsigned_to_nat(8u);
v___x_1236_ = lean_nat_to_int(v___x_1235_);
return v___x_1236_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1240_ = lean_unsigned_to_nat(2u);
v___x_1241_ = lean_nat_to_int(v___x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___redArg(lean_object* v_x_1249_){
_start:
{
lean_object* v_host_1250_; lean_object* v_port_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1331_; 
v_host_1250_ = lean_ctor_get(v_x_1249_, 0);
v_port_1251_ = lean_ctor_get(v_x_1249_, 1);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_x_1249_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1253_ = v_x_1249_;
v_isShared_1254_ = v_isSharedCheck_1331_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_port_1251_);
lean_inc(v_host_1250_);
lean_dec(v_x_1249_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1331_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___y_1259_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v_ctr_1288_; lean_object* v_a_1289_; 
v___x_1255_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__5));
v___x_1256_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__3));
v___x_1257_ = lean_obj_once(&l_Std_Http_Header_instReprHost_repr___redArg___closed__4, &l_Std_Http_Header_instReprHost_repr___redArg___closed__4_once, _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__4);
v___x_1285_ = lean_unsigned_to_nat(0u);
v___x_1286_ = lean_obj_once(&l_Std_Http_Header_instReprHost_repr___redArg___closed__7, &l_Std_Http_Header_instReprHost_repr___redArg___closed__7_once, _init_l_Std_Http_Header_instReprHost_repr___redArg___closed__7);
switch(lean_obj_tag(v_host_1250_))
{
case 0:
{
lean_object* v_name_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1309_; 
v_name_1300_ = lean_ctor_get(v_host_1250_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_host_1250_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1302_ = v_host_1250_;
v_isShared_1303_ = v_isSharedCheck_1309_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_name_1300_);
lean_dec(v_host_1250_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1309_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1307_; 
v___x_1304_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__9));
v___x_1305_ = l_String_quote(v_name_1300_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set_tag(v___x_1302_, 3);
lean_ctor_set(v___x_1302_, 0, v___x_1305_);
v___x_1307_ = v___x_1302_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1305_);
v___x_1307_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
v_ctr_1288_ = v___x_1304_;
v_a_1289_ = v___x_1307_;
goto v___jp_1287_;
}
}
}
case 1:
{
lean_object* v_ipv4_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1319_; 
v_ipv4_1310_ = lean_ctor_get(v_host_1250_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_host_1250_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1312_ = v_host_1250_;
v_isShared_1313_ = v_isSharedCheck_1319_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_ipv4_1310_);
lean_dec(v_host_1250_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1319_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1317_; 
v___x_1314_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__10));
v___x_1315_ = lean_uv_ntop_v4(v_ipv4_1310_);
lean_dec_ref(v_ipv4_1310_);
if (v_isShared_1313_ == 0)
{
lean_ctor_set_tag(v___x_1312_, 3);
lean_ctor_set(v___x_1312_, 0, v___x_1315_);
v___x_1317_ = v___x_1312_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v___x_1315_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
v_ctr_1288_ = v___x_1314_;
v_a_1289_ = v___x_1317_;
goto v___jp_1287_;
}
}
}
case 2:
{
lean_object* v_ipv6_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1329_; 
v_ipv6_1320_ = lean_ctor_get(v_host_1250_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_host_1250_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1322_ = v_host_1250_;
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_ipv6_1320_);
lean_dec(v_host_1250_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1324_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__11));
v___x_1325_ = lean_uv_ntop_v6(v_ipv6_1320_);
lean_dec_ref(v_ipv6_1320_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set_tag(v___x_1322_, 3);
lean_ctor_set(v___x_1322_, 0, v___x_1325_);
v___x_1327_ = v___x_1322_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
v_ctr_1288_ = v___x_1324_;
v_a_1289_ = v___x_1327_;
goto v___jp_1287_;
}
}
}
case 3:
{
lean_object* v___x_1330_; 
v___x_1330_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__13));
v___y_1259_ = v___x_1330_;
goto v___jp_1258_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1258_:
{
lean_object* v___x_1261_; 
if (v_isShared_1254_ == 0)
{
lean_ctor_set_tag(v___x_1253_, 4);
lean_ctor_set(v___x_1253_, 1, v___y_1259_);
lean_ctor_set(v___x_1253_, 0, v___x_1257_);
v___x_1261_ = v___x_1253_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1257_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v___y_1259_);
v___x_1261_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
uint8_t v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1262_ = 0;
v___x_1263_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1263_, 0, v___x_1261_);
lean_ctor_set_uint8(v___x_1263_, sizeof(void*)*1, v___x_1262_);
v___x_1264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1256_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
v___x_1265_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__2));
v___x_1266_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1264_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = lean_box(1);
v___x_1268_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1266_);
lean_ctor_set(v___x_1268_, 1, v___x_1267_);
v___x_1269_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__6));
v___x_1270_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1268_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v___x_1255_);
v___x_1272_ = lean_unsigned_to_nat(0u);
v___x_1273_ = l_Std_Http_URI_instReprPort_repr(v_port_1251_, v___x_1272_);
lean_dec(v_port_1251_);
v___x_1274_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1257_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1275_, 0, v___x_1274_);
lean_ctor_set_uint8(v___x_1275_, sizeof(void*)*1, v___x_1262_);
v___x_1276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1271_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1278_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__11));
v___x_1279_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set(v___x_1279_, 1, v___x_1276_);
v___x_1280_ = ((lean_object*)(l_Std_Http_Header_instReprContentLength_repr___redArg___closed__12));
v___x_1281_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1279_);
lean_ctor_set(v___x_1281_, 1, v___x_1280_);
v___x_1282_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1277_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
v___x_1283_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*1, v___x_1262_);
return v___x_1283_;
}
}
v___jp_1287_:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1290_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__8));
v___x_1291_ = lean_string_append(v___x_1290_, v_ctr_1288_);
v___x_1292_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
v___x_1293_ = lean_box(1);
v___x_1294_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1292_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
v___x_1295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
lean_ctor_set(v___x_1295_, 1, v_a_1289_);
v___x_1296_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1286_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
v___x_1297_ = 0;
v___x_1298_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1298_, 0, v___x_1296_);
lean_ctor_set_uint8(v___x_1298_, sizeof(void*)*1, v___x_1297_);
v___x_1299_ = l_Repr_addAppParen(v___x_1298_, v___x_1285_);
v___y_1259_ = v___x_1299_;
goto v___jp_1258_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr(lean_object* v_x_1332_, lean_object* v_prec_1333_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_Std_Http_Header_instReprHost_repr___redArg(v_x_1332_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprHost_repr___boxed(lean_object* v_x_1335_, lean_object* v_prec_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_Http_Header_instReprHost_repr(v_x_1335_, v_prec_1336_);
lean_dec(v_prec_1336_);
return v_res_1337_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqHost_beq(lean_object* v_x_1340_, lean_object* v_x_1341_){
_start:
{
lean_object* v_host_1342_; lean_object* v_port_1343_; lean_object* v_host_1344_; lean_object* v_port_1345_; uint8_t v___x_1346_; 
v_host_1342_ = lean_ctor_get(v_x_1340_, 0);
v_port_1343_ = lean_ctor_get(v_x_1340_, 1);
v_host_1344_ = lean_ctor_get(v_x_1341_, 0);
v_port_1345_ = lean_ctor_get(v_x_1341_, 1);
v___x_1346_ = l_Std_Http_URI_instBEqHost_beq(v_host_1342_, v_host_1344_);
if (v___x_1346_ == 0)
{
return v___x_1346_;
}
else
{
uint8_t v___x_1347_; 
v___x_1347_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_1343_, v_port_1345_);
return v___x_1347_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqHost_beq___boxed(lean_object* v_x_1348_, lean_object* v_x_1349_){
_start:
{
uint8_t v_res_1350_; lean_object* v_r_1351_; 
v_res_1350_ = l_Std_Http_Header_instBEqHost_beq(v_x_1348_, v_x_1349_);
lean_dec_ref(v_x_1349_);
lean_dec_ref(v_x_1348_);
v_r_1351_ = lean_box(v_res_1350_);
return v_r_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0(lean_object* v___x_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v___x_1359_; 
v___x_1359_ = l_Std_Http_URI_Parser_parseHostHeader(v___x_1357_, v___y_1358_);
if (lean_ptr_tag(v___x_1359_) == 0)
{
lean_object* v_pos_1360_; lean_object* v_array_1361_; lean_object* v_idx_1362_; lean_object* v___x_1363_; uint8_t v___x_1364_; 
v_pos_1360_ = lean_ctor_get(v___x_1359_, 0);
v_array_1361_ = lean_ctor_get(v_pos_1360_, 0);
v_idx_1362_ = lean_ctor_get(v_pos_1360_, 1);
v___x_1363_ = lean_byte_array_size(v_array_1361_);
v___x_1364_ = lean_nat_dec_lt(v_idx_1362_, v___x_1363_);
if (v___x_1364_ == 0)
{
return v___x_1359_;
}
else
{
lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1372_; 
lean_inc(v_pos_1360_);
v_isSharedCheck_1372_ = !lean_is_exclusive(v___x_1359_);
if (v_isSharedCheck_1372_ == 0)
{
lean_object* v_unused_1373_; lean_object* v_unused_1374_; 
v_unused_1373_ = lean_ctor_get(v___x_1359_, 1);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v___x_1359_, 0);
lean_dec(v_unused_1374_);
v___x_1366_ = v___x_1359_;
v_isShared_1367_ = v_isSharedCheck_1372_;
goto v_resetjp_1365_;
}
else
{
lean_dec(v___x_1359_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1372_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___x_1368_; lean_object* v___x_1370_; 
v___x_1368_ = ((lean_object*)(l_Std_Http_Header_Host_parse___lam__0___closed__1));
if (v_isShared_1367_ == 0)
{
lean_ctor_set_tag(v___x_1366_, 1);
lean_ctor_set(v___x_1366_, 1, v___x_1368_);
v___x_1370_ = v___x_1366_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_pos_1360_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
return v___x_1370_;
}
}
}
}
else
{
return v___x_1359_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse___lam__0___boxed(lean_object* v___x_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Std_Http_Header_Host_parse___lam__0(v___x_1375_, v___y_1376_);
lean_dec_ref(v___x_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_parse(lean_object* v_v_1385_){
_start:
{
lean_object* v___f_1386_; lean_object* v___x_1387_; lean_object* v_parsed_1388_; 
v___f_1386_ = ((lean_object*)(l_Std_Http_Header_Host_parse___closed__1));
v___x_1387_ = lean_string_to_utf8(v_v_1385_);
v_parsed_1388_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_1386_, v___x_1387_);
if (lean_ptr_tag(v_parsed_1388_) == 0)
{
lean_object* v___x_1389_; 
lean_dec_ref_known(v_parsed_1388_, 1);
v___x_1389_ = lean_box(0);
return v___x_1389_;
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1406_; 
v_a_1390_ = lean_ctor_get(v_parsed_1388_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_parsed_1388_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1392_ = v_parsed_1388_;
v_isShared_1393_ = v_isSharedCheck_1406_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v_parsed_1388_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1406_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v_fst_1394_; lean_object* v_snd_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1405_; 
v_fst_1394_ = lean_ctor_get(v_a_1390_, 0);
v_snd_1395_ = lean_ctor_get(v_a_1390_, 1);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_a_1390_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1397_ = v_a_1390_;
v_isShared_1398_ = v_isSharedCheck_1405_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_snd_1395_);
lean_inc(v_fst_1394_);
lean_dec(v_a_1390_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1405_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1400_; 
if (v_isShared_1398_ == 0)
{
v___x_1400_ = v___x_1397_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_fst_1394_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v_snd_1395_);
v___x_1400_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
lean_object* v___x_1402_; 
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 0, v___x_1400_);
v___x_1402_ = v___x_1392_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v___x_1400_);
v___x_1402_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
return v___x_1402_;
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
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___x_1410_ = l_Std_Http_Header_Value_ofString_x21(v___x_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Host_serialize(lean_object* v_host_1411_){
_start:
{
lean_object* v___y_1413_; lean_object* v___y_1417_; lean_object* v_port_1421_; 
v_port_1421_ = lean_ctor_get(v_host_1411_, 1);
if (!lean_is_scalar(v_port_1421_))
{
lean_object* v_host_1447_; uint16_t v_port_1448_; lean_object* v___y_1450_; 
lean_inc_ref(v_port_1421_);
v_host_1447_ = lean_ctor_get(v_host_1411_, 0);
lean_inc(v_host_1447_);
lean_dec_ref(v_host_1411_);
v_port_1448_ = lean_ctor_get_uint16(v_port_1421_, 0);
lean_dec_ref_known(v_port_1421_, 0);
switch(lean_obj_tag(v_host_1447_))
{
case 0:
{
lean_object* v_name_1457_; 
v_name_1457_ = lean_ctor_get(v_host_1447_, 0);
lean_inc_ref(v_name_1457_);
lean_dec_ref_known(v_host_1447_, 1);
v___y_1450_ = v_name_1457_;
goto v___jp_1449_;
}
case 1:
{
lean_object* v_ipv4_1458_; lean_object* v___x_1459_; 
v_ipv4_1458_ = lean_ctor_get(v_host_1447_, 0);
lean_inc_ref(v_ipv4_1458_);
lean_dec_ref_known(v_host_1447_, 1);
v___x_1459_ = lean_uv_ntop_v4(v_ipv4_1458_);
lean_dec_ref(v_ipv4_1458_);
v___y_1450_ = v___x_1459_;
goto v___jp_1449_;
}
case 2:
{
lean_object* v_ipv6_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v_ipv6_1460_ = lean_ctor_get(v_host_1447_, 0);
lean_inc_ref(v_ipv6_1460_);
lean_dec_ref_known(v_host_1447_, 1);
v___x_1461_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1462_ = lean_uv_ntop_v6(v_ipv6_1460_);
lean_dec_ref(v_ipv6_1460_);
v___x_1463_ = lean_string_append(v___x_1461_, v___x_1462_);
lean_dec_ref(v___x_1462_);
v___x_1464_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1465_ = lean_string_append(v___x_1463_, v___x_1464_);
v___y_1450_ = v___x_1465_;
goto v___jp_1449_;
}
case 3:
{
lean_object* v___x_1466_; 
v___x_1466_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___y_1450_ = v___x_1466_;
goto v___jp_1449_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1449_:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1451_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__0));
v___x_1452_ = lean_string_append(v___y_1450_, v___x_1451_);
v___x_1453_ = lean_uint16_to_nat(v_port_1448_);
v___x_1454_ = l_Nat_reprFast(v___x_1453_);
v___x_1455_ = lean_string_append(v___x_1452_, v___x_1454_);
lean_dec_ref(v___x_1454_);
v___x_1456_ = l_Std_Http_Header_Value_ofString_x21(v___x_1455_);
v___y_1413_ = v___x_1456_;
goto v___jp_1412_;
}
}
else
switch(lean_unbox(v_port_1421_))
{
case 0:
{
lean_object* v_host_1422_; 
v_host_1422_ = lean_ctor_get(v_host_1411_, 0);
lean_inc(v_host_1422_);
lean_dec_ref(v_host_1411_);
switch(lean_obj_tag(v_host_1422_))
{
case 0:
{
lean_object* v_name_1423_; lean_object* v___x_1424_; 
v_name_1423_ = lean_ctor_get(v_host_1422_, 0);
lean_inc_ref(v_name_1423_);
lean_dec_ref_known(v_host_1422_, 1);
v___x_1424_ = l_Std_Http_Header_Value_ofString_x21(v_name_1423_);
v___y_1413_ = v___x_1424_;
goto v___jp_1412_;
}
case 1:
{
lean_object* v_ipv4_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v_ipv4_1425_ = lean_ctor_get(v_host_1422_, 0);
lean_inc_ref(v_ipv4_1425_);
lean_dec_ref_known(v_host_1422_, 1);
v___x_1426_ = lean_uv_ntop_v4(v_ipv4_1425_);
lean_dec_ref(v_ipv4_1425_);
v___x_1427_ = l_Std_Http_Header_Value_ofString_x21(v___x_1426_);
v___y_1413_ = v___x_1427_;
goto v___jp_1412_;
}
case 2:
{
lean_object* v_ipv6_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v_ipv6_1428_ = lean_ctor_get(v_host_1422_, 0);
lean_inc_ref(v_ipv6_1428_);
lean_dec_ref_known(v_host_1422_, 1);
v___x_1429_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1430_ = lean_uv_ntop_v6(v_ipv6_1428_);
lean_dec_ref(v_ipv6_1428_);
v___x_1431_ = lean_string_append(v___x_1429_, v___x_1430_);
lean_dec_ref(v___x_1430_);
v___x_1432_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1433_ = lean_string_append(v___x_1431_, v___x_1432_);
v___x_1434_ = l_Std_Http_Header_Value_ofString_x21(v___x_1433_);
v___y_1413_ = v___x_1434_;
goto v___jp_1412_;
}
case 3:
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_obj_once(&l_Std_Http_Header_Host_serialize___closed__2, &l_Std_Http_Header_Host_serialize___closed__2_once, _init_l_Std_Http_Header_Host_serialize___closed__2);
v___y_1413_ = v___x_1435_;
goto v___jp_1412_;
}
default: LEAN_UNREACHABLE();
}
}
case 1:
{
lean_object* v_host_1436_; 
v_host_1436_ = lean_ctor_get(v_host_1411_, 0);
lean_inc(v_host_1436_);
lean_dec_ref(v_host_1411_);
switch(lean_obj_tag(v_host_1436_))
{
case 0:
{
lean_object* v_name_1437_; 
v_name_1437_ = lean_ctor_get(v_host_1436_, 0);
lean_inc_ref(v_name_1437_);
lean_dec_ref_known(v_host_1436_, 1);
v___y_1417_ = v_name_1437_;
goto v___jp_1416_;
}
case 1:
{
lean_object* v_ipv4_1438_; lean_object* v___x_1439_; 
v_ipv4_1438_ = lean_ctor_get(v_host_1436_, 0);
lean_inc_ref(v_ipv4_1438_);
lean_dec_ref_known(v_host_1436_, 1);
v___x_1439_ = lean_uv_ntop_v4(v_ipv4_1438_);
lean_dec_ref(v_ipv4_1438_);
v___y_1417_ = v___x_1439_;
goto v___jp_1416_;
}
case 2:
{
lean_object* v_ipv6_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; 
v_ipv6_1440_ = lean_ctor_get(v_host_1436_, 0);
lean_inc_ref(v_ipv6_1440_);
lean_dec_ref_known(v_host_1436_, 1);
v___x_1441_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__1));
v___x_1442_ = lean_uv_ntop_v6(v_ipv6_1440_);
lean_dec_ref(v_ipv6_1440_);
v___x_1443_ = lean_string_append(v___x_1441_, v___x_1442_);
lean_dec_ref(v___x_1442_);
v___x_1444_ = ((lean_object*)(l_Array_repr___at___00Std_Http_Header_instReprTransferEncoding_repr_spec__0___closed__4));
v___x_1445_ = lean_string_append(v___x_1443_, v___x_1444_);
v___y_1417_ = v___x_1445_;
goto v___jp_1416_;
}
case 3:
{
lean_object* v___x_1446_; 
v___x_1446_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_TransferEncoding_splitOutsideQuotes_spec__0___redArg___closed__0));
v___y_1417_ = v___x_1446_;
goto v___jp_1416_;
}
default: LEAN_UNREACHABLE();
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1412_:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = ((lean_object*)(l_Std_Http_Header_instReprHost_repr___redArg___closed__0));
v___x_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
lean_ctor_set(v___x_1415_, 1, v___y_1413_);
return v___x_1415_;
}
v___jp_1416_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1418_ = ((lean_object*)(l_Std_Http_Header_Host_serialize___closed__0));
v___x_1419_ = lean_string_append(v___y_1417_, v___x_1418_);
v___x_1420_ = l_Std_Http_Header_Value_ofString_x21(v___x_1419_);
v___y_1413_ = v___x_1420_;
goto v___jp_1412_;
}
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1479_ = ((lean_object*)(l_Std_Http_Header_instReprExpect_repr___redArg___closed__1));
v___x_1480_ = lean_obj_once(&l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10, &l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10_once, _init_l_Std_Http_Header_instReprContentLength_repr___redArg___closed__10);
v___x_1481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
lean_ctor_set(v___x_1481_, 1, v___x_1479_);
return v___x_1481_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__3(void){
_start:
{
uint8_t v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = 0;
v___x_1483_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___redArg___closed__2, &l_Std_Http_Header_instReprExpect_repr___redArg___closed__2_once, _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__2);
v___x_1484_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set_uint8(v___x_1484_, sizeof(void*)*1, v___x_1482_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg(){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___redArg___closed__3, &l_Std_Http_Header_instReprExpect_repr___redArg___closed__3_once, _init_l_Std_Http_Header_instReprExpect_repr___redArg___closed__3);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___redArg___boxed(lean_object* v___dummy_1487_){
_start:
{
lean_object* v_res_1488_; 
v_res_1488_ = l_Std_Http_Header_instReprExpect_repr___redArg();
return v_res_1488_;
}
}
static lean_object* _init_l_Std_Http_Header_instReprExpect_repr___closed__0(void){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Std_Http_Header_instReprExpect_repr___redArg();
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr(lean_object* v_x_1490_, lean_object* v_prec_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = lean_obj_once(&l_Std_Http_Header_instReprExpect_repr___closed__0, &l_Std_Http_Header_instReprExpect_repr___closed__0_once, _init_l_Std_Http_Header_instReprExpect_repr___closed__0);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instReprExpect_repr___boxed(lean_object* v_x_1493_, lean_object* v_prec_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Std_Http_Header_instReprExpect_repr(v_x_1493_, v_prec_1494_);
lean_dec(v_prec_1494_);
return v_res_1495_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq___redArg(){
_start:
{
uint8_t v___x_1499_; 
v___x_1499_ = 1;
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___redArg___boxed(lean_object* v___dummy_1500_){
_start:
{
uint8_t v_res_1501_; lean_object* v_r_1502_; 
v_res_1501_ = l_Std_Http_Header_instBEqExpect_beq___redArg();
v_r_1502_ = lean_box(v_res_1501_);
return v_r_1502_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Header_instBEqExpect_beq(lean_object* v_x_1503_, lean_object* v_y_1504_){
_start:
{
uint8_t v___x_1505_; 
v___x_1505_ = 1;
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_instBEqExpect_beq___boxed(lean_object* v_x_1506_, lean_object* v_y_1507_){
_start:
{
uint8_t v_res_1508_; lean_object* v_r_1509_; 
v_res_1508_ = l_Std_Http_Header_instBEqExpect_beq(v_x_1506_, v_y_1507_);
v_r_1509_ = lean_box(v_res_1508_);
return v_r_1509_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_parse(lean_object* v_v_1515_){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v_normalized_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___x_1516_ = lean_unsigned_to_nat(0u);
v___x_1517_ = lean_string_utf8_byte_size(v_v_1515_);
v___x_1518_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1518_, 0, v_v_1515_);
lean_ctor_set(v___x_1518_, 1, v___x_1516_);
lean_ctor_set(v___x_1518_, 2, v___x_1517_);
v___x_1519_ = l_String_Slice_trimAscii(v___x_1518_);
v___x_1520_ = l_String_Slice_toString(v___x_1519_);
lean_dec_ref(v___x_1519_);
v_normalized_1521_ = l_String_mapAux___at___00__private_Std_Http_Data_Headers_Basic_0__Std_Http_Header_parseTokenList_go_spec__0(v___x_1520_, v___x_1516_);
v___x_1522_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__0));
v___x_1523_ = lean_string_dec_eq(v_normalized_1521_, v___x_1522_);
lean_dec_ref(v_normalized_1521_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_box(0);
return v___x_1524_;
}
else
{
lean_object* v___x_1525_; 
v___x_1525_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__1));
return v___x_1525_;
}
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___redArg___closed__0(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = ((lean_object*)(l_Std_Http_Header_Expect_parse___closed__0));
v___x_1527_ = l_Std_Http_Header_Value_ofString_x21(v___x_1526_);
return v___x_1527_;
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___redArg___closed__1(void){
_start:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1528_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___redArg___closed__0, &l_Std_Http_Header_Expect_serialize___redArg___closed__0_once, _init_l_Std_Http_Header_Expect_serialize___redArg___closed__0);
v___x_1529_ = l_Std_Http_Header_Name_expect;
v___x_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
lean_ctor_set(v___x_1530_, 1, v___x_1528_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg(){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___redArg___closed__1, &l_Std_Http_Header_Expect_serialize___redArg___closed__1_once, _init_l_Std_Http_Header_Expect_serialize___redArg___closed__1);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize___redArg___boxed(lean_object* v___dummy_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Std_Http_Header_Expect_serialize___redArg();
return v_res_1534_;
}
}
static lean_object* _init_l_Std_Http_Header_Expect_serialize___closed__0(void){
_start:
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Std_Http_Header_Expect_serialize___redArg();
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Header_Expect_serialize(lean_object* v_x_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_obj_once(&l_Std_Http_Header_Expect_serialize___closed__0, &l_Std_Http_Header_Expect_serialize___closed__0_once, _init_l_Std_Http_Header_Expect_serialize___closed__0);
return v___x_1537_;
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
