// Lean compiler output
// Module: Std.Http.Data.URI.Parser
// Imports: import Init.While public import Init.Data.String.Basic public import Std.Internal.Parsec public import Std.Internal.Parsec.ByteArray public import Std.Http.Data.URI.Basic public import Std.Http.Data.URI.Config import Init.Data.String.Search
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ByteArray_toByteSlice(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_ByteSlice_toByteArray(lean_object*);
lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object*);
lean_object* l_ByteSlice_size(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_URI_isValidDomainLabel(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_URI_endsInNumber(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_uv_pton_v4(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x3f(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedString_decode___redArg(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_uv_pton_v6(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_ByteArray_Iterator_remainingBytes(lean_object*);
uint16_t lean_uint16_of_nat(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
size_t lean_usize_add(size_t, size_t);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(lean_object*);
uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Std_Http_URI_Query_empty;
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Http_URI_EncodedQueryParam_fromString_x3f(lean_object*);
lean_object* l_Std_Http_URI_Query_insertEncoded(lean_object*, lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(lean_object*);
lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg(lean_object*);
uint8_t l_Std_Http_Internal_instDecidableIsLowerCase(lean_object*);
lean_object* l_String_toListImpl(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_tryOpt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_tryOpt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_peekIs(lean_object*, lean_object*);
static const lean_string_object l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "condition not satisfied"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid scheme"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__3_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__4 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__4_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__5 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__5_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__6 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__6_value;
static lean_once_cell_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7;
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__8 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__8_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "scheme length limit is 0 (no scheme allowed)"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__9 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__9_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__9_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__10 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__10_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__0_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "port number too large: "};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "port number too large"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__3_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "expected a port number"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__4 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__4_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__5 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "invalid percent encoding in user info"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__1_value;
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid IPv6 address: "};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__0_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '91'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__2_value;
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__3_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '93'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__4 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__4_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__5 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__5_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected at least one char"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__6 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__6_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__6_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___boxed(lean_object*);
static const lean_string_object l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0 = (const lean_object*)&l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "invalid host"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid domain name: "};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__2_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "host too long (limit: "};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__3_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " bytes)"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4_value;
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__5 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__5_value;
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__6 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__6_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "invalid port number"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '58'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '64'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__4 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__4_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__5 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "too many path segments (limit: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "path too long (limit: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "invalid percent encoding in path segment"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__3_value)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Parser_parsePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "require '/' in path"};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__0 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parsePath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__0_value)}};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__1 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__1_value;
static const lean_string_object l_Std_Http_URI_Parser_parsePath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "need a path"};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__2 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parsePath___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__2_value)}};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__3 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__3_value;
static const lean_array_object l_Std_Http_URI_Parser_parsePath___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__4 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parsePath___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__4_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_URI_Parser_parsePath___closed__5 = (const lean_object*)&l_Std_Http_URI_Parser_parsePath___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid query string"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__1_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "too many query parameters (limit: "};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "invalid percent encoding in fragment"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "//"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__0_value;
static lean_once_cell_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Parser_parseURI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '35'"};
static const lean_object* l_Std_Http_URI_Parser_parseURI___closed__0 = (const lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parseURI___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__0_value)}};
static const lean_object* l_Std_Http_URI_Parser_parseURI___closed__1 = (const lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__1_value;
static const lean_string_object l_Std_Http_URI_Parser_parseURI___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '63'"};
static const lean_object* l_Std_Http_URI_Parser_parseURI___closed__2 = (const lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parseURI___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__2_value)}};
static const lean_object* l_Std_Http_URI_Parser_parseURI___closed__3 = (const lean_object*)&l_Std_Http_URI_Parser_parseURI___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '42'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk(lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "not origin"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "empty host in an http(s) URI"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "http"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "https"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "not http absolute uri with path"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__1_value;
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "not http absolute uri"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__2 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__2_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__3 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "invalid authority"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "the first segment of a relative path cannot contain ':'"};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__0_value)}};
static const lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__1 = (const lean_object*)&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Parser_parseHostHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "invalid host header"};
static const lean_object* l_Std_Http_URI_Parser_parseHostHeader___closed__0 = (const lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parseHostHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__0_value)}};
static const lean_object* l_Std_Http_URI_Parser_parseHostHeader___closed__1 = (const lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__1_value;
static const lean_string_object l_Std_Http_URI_Parser_parseHostHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "invalid host header port"};
static const lean_object* l_Std_Http_URI_Parser_parseHostHeader___closed__2 = (const lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_Parser_parseHostHeader___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__2_value)}};
static const lean_object* l_Std_Http_URI_Parser_parseHostHeader___closed__3 = (const lean_object*)&l_Std_Http_URI_Parser_parseHostHeader___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_tryOpt___redArg(lean_object* v_p_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_3_; 
lean_inc_ref(v_a_2_);
v___x_3_ = lean_apply_1(v_p_1_, v_a_2_);
if (lean_ptr_tag(v___x_3_) == 0)
{
lean_object* v_pos_4_; lean_object* v_res_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_13_; 
lean_dec_ref(v_a_2_);
v_pos_4_ = lean_ctor_get(v___x_3_, 0);
v_res_5_ = lean_ctor_get(v___x_3_, 1);
v_isSharedCheck_13_ = !lean_is_exclusive(v___x_3_);
if (v_isSharedCheck_13_ == 0)
{
v___x_7_ = v___x_3_;
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_res_5_);
lean_inc(v_pos_4_);
lean_dec(v___x_3_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_9_; lean_object* v___x_11_; 
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_res_5_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 1, v___x_9_);
v___x_11_ = v___x_7_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_pos_4_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v___x_9_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
}
else
{
lean_object* v_err_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_27_; 
v_err_14_ = lean_ctor_get(v___x_3_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_3_);
if (v_isSharedCheck_27_ == 0)
{
lean_object* v_unused_28_; 
v_unused_28_ = lean_ctor_get(v___x_3_, 0);
lean_dec(v_unused_28_);
v___x_16_ = v___x_3_;
v_isShared_17_ = v_isSharedCheck_27_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_err_14_);
lean_dec(v___x_3_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_27_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v_idx_18_; uint8_t v___x_19_; 
v_idx_18_ = lean_ctor_get(v_a_2_, 1);
v___x_19_ = lean_nat_dec_eq(v_idx_18_, v_idx_18_);
if (v___x_19_ == 0)
{
lean_object* v___x_21_; 
if (v_isShared_17_ == 0)
{
lean_ctor_set(v___x_16_, 0, v_a_2_);
v___x_21_ = v___x_16_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v_a_2_);
lean_ctor_set(v_reuseFailAlloc_22_, 1, v_err_14_);
v___x_21_ = v_reuseFailAlloc_22_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
return v___x_21_;
}
}
else
{
lean_object* v___x_23_; lean_object* v___x_25_; 
lean_dec(v_err_14_);
v___x_23_ = lean_box(0);
if (v_isShared_17_ == 0)
{
lean_ctor_set_tag(v___x_16_, 0);
lean_ctor_set(v___x_16_, 1, v___x_23_);
lean_ctor_set(v___x_16_, 0, v_a_2_);
v___x_25_ = v___x_16_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_a_2_);
lean_ctor_set(v_reuseFailAlloc_26_, 1, v___x_23_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_tryOpt(lean_object* v_00_u03b1_29_, lean_object* v_p_30_, lean_object* v_a_31_){
_start:
{
lean_object* v___x_32_; 
lean_inc_ref(v_a_31_);
v___x_32_ = lean_apply_1(v_p_30_, v_a_31_);
if (lean_ptr_tag(v___x_32_) == 0)
{
lean_object* v_pos_33_; lean_object* v_res_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_42_; 
lean_dec_ref(v_a_31_);
v_pos_33_ = lean_ctor_get(v___x_32_, 0);
v_res_34_ = lean_ctor_get(v___x_32_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_42_ == 0)
{
v___x_36_ = v___x_32_;
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_res_34_);
lean_inc(v_pos_33_);
lean_dec(v___x_32_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_38_; lean_object* v___x_40_; 
v___x_38_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_38_, 0, v_res_34_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 1, v___x_38_);
v___x_40_ = v___x_36_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_pos_33_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v___x_38_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
else
{
lean_object* v_err_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_56_; 
v_err_43_ = lean_ctor_get(v___x_32_, 1);
v_isSharedCheck_56_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_56_ == 0)
{
lean_object* v_unused_57_; 
v_unused_57_ = lean_ctor_get(v___x_32_, 0);
lean_dec(v_unused_57_);
v___x_45_ = v___x_32_;
v_isShared_46_ = v_isSharedCheck_56_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_err_43_);
lean_dec(v___x_32_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_56_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v_idx_47_; uint8_t v___x_48_; 
v_idx_47_ = lean_ctor_get(v_a_31_, 1);
v___x_48_ = lean_nat_dec_eq(v_idx_47_, v_idx_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_50_; 
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 0, v_a_31_);
v___x_50_ = v___x_45_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_a_31_);
lean_ctor_set(v_reuseFailAlloc_51_, 1, v_err_43_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
return v___x_50_;
}
}
else
{
lean_object* v___x_52_; lean_object* v___x_54_; 
lean_dec(v_err_43_);
v___x_52_ = lean_box(0);
if (v_isShared_46_ == 0)
{
lean_ctor_set_tag(v___x_45_, 0);
lean_ctor_set(v___x_45_, 1, v___x_52_);
lean_ctor_set(v___x_45_, 0, v_a_31_);
v___x_54_ = v___x_45_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v_a_31_);
lean_ctor_set(v_reuseFailAlloc_55_, 1, v___x_52_);
v___x_54_ = v_reuseFailAlloc_55_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
return v___x_54_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_peekIs(lean_object* v_p_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_pos_61_; lean_object* v_array_65_; lean_object* v_idx_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v_array_65_ = lean_ctor_get(v_a_59_, 0);
v_idx_66_ = lean_ctor_get(v_a_59_, 1);
v___x_67_ = lean_byte_array_size(v_array_65_);
v___x_68_ = lean_nat_dec_lt(v_idx_66_, v___x_67_);
if (v___x_68_ == 0)
{
lean_dec_ref(v_p_58_);
v_pos_61_ = v_a_59_;
goto v___jp_60_;
}
else
{
uint8_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_69_ = lean_byte_array_fget(v_array_65_, v_idx_66_);
v___x_70_ = lean_box(v___x_69_);
v___x_71_ = lean_apply_1(v_p_58_, v___x_70_);
v___x_72_ = lean_unbox(v___x_71_);
if (v___x_72_ == 0)
{
v_pos_61_ = v_a_59_;
goto v___jp_60_;
}
else
{
lean_object* v___x_73_; 
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v_a_59_);
lean_ctor_set(v___x_73_, 1, v___x_71_);
return v___x_73_;
}
}
v___jp_60_:
{
uint8_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = 0;
v___x_63_ = lean_box(v___x_62_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v_pos_61_);
lean_ctor_set(v___x_64_, 1, v___x_63_);
return v___x_64_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2(lean_object* v_msg_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = ((lean_object*)(l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2___closed__0));
v___x_77_ = lean_panic_fn_borrowed(v___x_76_, v_msg_75_);
return v___x_77_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0(uint8_t v_c_78_){
_start:
{
uint8_t v___x_96_; uint8_t v___x_97_; 
v___x_96_ = 48;
v___x_97_ = lean_uint8_dec_le(v___x_96_, v_c_78_);
if (v___x_97_ == 0)
{
goto v___jp_91_;
}
else
{
uint8_t v___x_98_; uint8_t v___x_99_; 
v___x_98_ = 57;
v___x_99_ = lean_uint8_dec_le(v_c_78_, v___x_98_);
if (v___x_99_ == 0)
{
goto v___jp_91_;
}
else
{
return v___x_99_;
}
}
v___jp_79_:
{
uint8_t v___x_80_; uint8_t v___x_81_; 
v___x_80_ = 43;
v___x_81_ = lean_uint8_dec_eq(v_c_78_, v___x_80_);
if (v___x_81_ == 0)
{
uint8_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 45;
v___x_83_ = lean_uint8_dec_eq(v_c_78_, v___x_82_);
if (v___x_83_ == 0)
{
uint8_t v___x_84_; uint8_t v___x_85_; 
v___x_84_ = 46;
v___x_85_ = lean_uint8_dec_eq(v_c_78_, v___x_84_);
return v___x_85_;
}
else
{
return v___x_83_;
}
}
else
{
return v___x_81_;
}
}
v___jp_86_:
{
uint8_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 65;
v___x_88_ = lean_uint8_dec_le(v___x_87_, v_c_78_);
if (v___x_88_ == 0)
{
goto v___jp_79_;
}
else
{
uint8_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 90;
v___x_90_ = lean_uint8_dec_le(v_c_78_, v___x_89_);
if (v___x_90_ == 0)
{
goto v___jp_79_;
}
else
{
return v___x_90_;
}
}
}
v___jp_91_:
{
uint8_t v___x_92_; uint8_t v___x_93_; 
v___x_92_ = 97;
v___x_93_ = lean_uint8_dec_le(v___x_92_, v_c_78_);
if (v___x_93_ == 0)
{
goto v___jp_86_;
}
else
{
uint8_t v___x_94_; uint8_t v___x_95_; 
v___x_94_ = 122;
v___x_95_ = lean_uint8_dec_le(v_c_78_, v___x_94_);
if (v___x_95_ == 0)
{
goto v___jp_86_;
}
else
{
return v___x_95_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0___boxed(lean_object* v_c_100_){
_start:
{
uint8_t v_c_boxed_101_; uint8_t v_res_102_; lean_object* v_r_103_; 
v_c_boxed_101_ = lean_unbox(v_c_100_);
v_res_102_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___lam__0(v_c_boxed_101_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1(lean_object* v_x_104_){
_start:
{
if (!lean_is_scalar(v_x_104_))
{
lean_object* v_head_106_; lean_object* v_tail_107_; uint32_t v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v_head_106_ = lean_ctor_get(v_x_104_, 0);
v_tail_107_ = lean_ctor_get(v_x_104_, 1);
v___x_137_ = lean_unbox_uint32(v_head_106_);
v___x_138_ = lean_uint32_to_nat(v___x_137_);
v___x_139_ = lean_unsigned_to_nat(128u);
v___x_140_ = lean_nat_dec_lt(v___x_138_, v___x_139_);
lean_dec(v___x_138_);
if (v___x_140_ == 0)
{
goto v___jp_108_;
}
else
{
uint32_t v___x_141_; uint32_t v___x_142_; uint8_t v___x_143_; 
v___x_141_ = 48;
v___x_142_ = lean_unbox_uint32(v_head_106_);
v___x_143_ = lean_uint32_dec_le(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
goto v___jp_129_;
}
else
{
uint32_t v___x_144_; uint32_t v___x_145_; uint8_t v___x_146_; 
v___x_144_ = 57;
v___x_145_ = lean_unbox_uint32(v_head_106_);
v___x_146_ = lean_uint32_dec_le(v___x_145_, v___x_144_);
if (v___x_146_ == 0)
{
goto v___jp_129_;
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
}
v___jp_108_:
{
uint32_t v___x_109_; uint32_t v___x_110_; uint8_t v___x_111_; 
v___x_109_ = 43;
v___x_110_ = lean_unbox_uint32(v_head_106_);
v___x_111_ = lean_uint32_dec_eq(v___x_110_, v___x_109_);
if (v___x_111_ == 0)
{
uint32_t v___x_112_; uint32_t v___x_113_; uint8_t v___x_114_; 
v___x_112_ = 45;
v___x_113_ = lean_unbox_uint32(v_head_106_);
v___x_114_ = lean_uint32_dec_eq(v___x_113_, v___x_112_);
if (v___x_114_ == 0)
{
uint32_t v___x_115_; uint32_t v___x_116_; uint8_t v___x_117_; 
v___x_115_ = 46;
v___x_116_ = lean_unbox_uint32(v_head_106_);
v___x_117_ = lean_uint32_dec_eq(v___x_116_, v___x_115_);
if (v___x_117_ == 0)
{
return v___x_117_;
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
v___jp_121_:
{
uint32_t v___x_122_; uint32_t v___x_123_; uint8_t v___x_124_; 
v___x_122_ = 97;
v___x_123_ = lean_unbox_uint32(v_head_106_);
v___x_124_ = lean_uint32_dec_le(v___x_122_, v___x_123_);
if (v___x_124_ == 0)
{
goto v___jp_108_;
}
else
{
uint32_t v___x_125_; uint32_t v___x_126_; uint8_t v___x_127_; 
v___x_125_ = 122;
v___x_126_ = lean_unbox_uint32(v_head_106_);
v___x_127_ = lean_uint32_dec_le(v___x_126_, v___x_125_);
if (v___x_127_ == 0)
{
goto v___jp_108_;
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
}
v___jp_129_:
{
uint32_t v___x_130_; uint32_t v___x_131_; uint8_t v___x_132_; 
v___x_130_ = 65;
v___x_131_ = lean_unbox_uint32(v_head_106_);
v___x_132_ = lean_uint32_dec_le(v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
goto v___jp_121_;
}
else
{
uint32_t v___x_133_; uint32_t v___x_134_; uint8_t v___x_135_; 
v___x_133_ = 90;
v___x_134_ = lean_unbox_uint32(v_head_106_);
v___x_135_ = lean_uint32_dec_le(v___x_134_, v___x_133_);
if (v___x_135_ == 0)
{
goto v___jp_121_;
}
else
{
v_x_104_ = v_tail_107_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_105_; 
v___x_105_ = 1;
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1___boxed(lean_object* v_x_148_){
_start:
{
uint8_t v_res_149_; lean_object* v_r_150_; 
v_res_149_ = l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1(v_x_148_);
lean_dec(v_x_148_);
v_r_150_ = lean_box(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__0(lean_object* v_s_151_, lean_object* v_p_152_){
_start:
{
lean_object* v___y_154_; lean_object* v___y_155_; uint32_t v___y_159_; lean_object* v___x_171_; uint8_t v_decide_172_; 
v___x_171_ = lean_string_utf8_byte_size(v_s_151_);
v_decide_172_ = lean_nat_dec_eq(v_p_152_, v___x_171_);
if (v_decide_172_ == 0)
{
uint32_t v___x_173_; uint32_t v___x_174_; uint8_t v___x_175_; 
v___x_173_ = lean_string_utf8_get_fast(v_s_151_, v_p_152_);
v___x_174_ = 65;
v___x_175_ = lean_uint32_dec_le(v___x_174_, v___x_173_);
if (v___x_175_ == 0)
{
v___y_159_ = v___x_173_;
goto v___jp_158_;
}
else
{
uint32_t v___x_176_; uint8_t v___x_177_; 
v___x_176_ = 90;
v___x_177_ = lean_uint32_dec_le(v___x_173_, v___x_176_);
if (v___x_177_ == 0)
{
v___y_159_ = v___x_173_;
goto v___jp_158_;
}
else
{
uint32_t v___x_178_; uint32_t v___x_179_; 
v___x_178_ = 32;
v___x_179_ = lean_uint32_add(v___x_173_, v___x_178_);
v___y_159_ = v___x_179_;
goto v___jp_158_;
}
}
}
else
{
lean_dec(v_p_152_);
return v_s_151_;
}
v___jp_153_:
{
lean_object* v___x_156_; 
v___x_156_ = lean_nat_add(v_p_152_, v___y_155_);
lean_dec(v_p_152_);
v_s_151_ = v___y_154_;
v_p_152_ = v___x_156_;
goto _start;
}
v___jp_158_:
{
lean_object* v___x_160_; uint32_t v___x_161_; uint8_t v___x_162_; 
lean_inc(v_p_152_);
v___x_160_ = lean_string_utf8_set(v_s_151_, v_p_152_, v___y_159_);
v___x_161_ = 127;
v___x_162_ = lean_uint32_dec_le(v___y_159_, v___x_161_);
if (v___x_162_ == 0)
{
uint32_t v___x_163_; uint8_t v___x_164_; 
v___x_163_ = 2047;
v___x_164_ = lean_uint32_dec_le(v___y_159_, v___x_163_);
if (v___x_164_ == 0)
{
uint32_t v___x_165_; uint8_t v___x_166_; 
v___x_165_ = 65535;
v___x_166_ = lean_uint32_dec_le(v___y_159_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
v___x_167_ = lean_unsigned_to_nat(4u);
v___y_154_ = v___x_160_;
v___y_155_ = v___x_167_;
goto v___jp_153_;
}
else
{
lean_object* v___x_168_; 
v___x_168_ = lean_unsigned_to_nat(3u);
v___y_154_ = v___x_160_;
v___y_155_ = v___x_168_;
goto v___jp_153_;
}
}
else
{
lean_object* v___x_169_; 
v___x_169_ = lean_unsigned_to_nat(2u);
v___y_154_ = v___x_160_;
v___y_155_ = v___x_169_;
goto v___jp_153_;
}
}
else
{
lean_object* v___x_170_; 
v___x_170_ = lean_unsigned_to_nat(1u);
v___y_154_ = v___x_160_;
v___y_155_ = v___x_170_;
goto v___jp_153_;
}
}
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_189_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__6));
v___x_190_ = lean_unsigned_to_nat(46u);
v___x_191_ = lean_unsigned_to_nat(193u);
v___x_192_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__5));
v___x_193_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__4));
v___x_194_ = l_mkPanicMessageWithDecl(v___x_193_, v___x_192_, v___x_191_, v___x_190_, v___x_189_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(lean_object* v_config_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___y_205_; lean_object* v___y_209_; uint32_t v___y_210_; lean_object* v___y_211_; lean_object* v_maxSchemeLength_217_; lean_object* v___x_218_; lean_object* v___y_220_; lean_object* v___y_221_; uint8_t v___x_237_; lean_object* v___y_239_; lean_object* v___y_240_; uint8_t v___y_241_; lean_object* v_lower_242_; lean_object* v_upper_243_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_259_; uint8_t v___y_260_; lean_object* v___y_261_; 
v_maxSchemeLength_217_ = lean_ctor_get(v_config_199_, 0);
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_237_ = lean_nat_dec_eq(v_maxSchemeLength_217_, v___x_218_);
if (v___x_237_ == 0)
{
lean_object* v_array_263_; lean_object* v_idx_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v_array_263_ = lean_ctor_get(v_a_200_, 0);
v_idx_264_ = lean_ctor_get(v_a_200_, 1);
v___x_265_ = lean_byte_array_size(v_array_263_);
v___x_266_ = lean_nat_dec_lt(v_idx_264_, v___x_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_box(0);
v___x_268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_268_, 0, v_a_200_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
return v___x_268_;
}
else
{
lean_object* v___f_269_; lean_object* v_pos_271_; uint8_t v_res_272_; uint8_t v_c_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v_it_x27_287_; uint8_t v___x_293_; uint8_t v___x_294_; 
v___f_269_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__8));
v_c_284_ = lean_byte_array_fget(v_array_263_, v_idx_264_);
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v_idx_264_, v___x_285_);
lean_inc_ref(v_array_263_);
v_it_x27_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_287_, 0, v_array_263_);
lean_ctor_set(v_it_x27_287_, 1, v___x_286_);
v___x_293_ = 65;
v___x_294_ = lean_uint8_dec_le(v___x_293_, v_c_284_);
if (v___x_294_ == 0)
{
goto v___jp_288_;
}
else
{
uint8_t v___x_295_; uint8_t v___x_296_; 
v___x_295_ = 90;
v___x_296_ = lean_uint8_dec_le(v_c_284_, v___x_295_);
if (v___x_296_ == 0)
{
goto v___jp_288_;
}
else
{
lean_dec_ref(v_a_200_);
v_pos_271_ = v_it_x27_287_;
v_res_272_ = v_c_284_;
goto v___jp_270_;
}
}
v___jp_270_:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v_snd_276_; lean_object* v_fst_277_; lean_object* v_fst_278_; lean_object* v_array_279_; lean_object* v_idx_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_nat_sub(v_maxSchemeLength_217_, v___x_273_);
lean_inc_ref(v_pos_271_);
v___x_275_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_269_, v___x_274_, v___x_218_, v_pos_271_);
lean_dec(v___x_274_);
v_snd_276_ = lean_ctor_get(v___x_275_, 1);
lean_inc(v_snd_276_);
v_fst_277_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_fst_277_);
lean_dec_ref(v___x_275_);
v_fst_278_ = lean_ctor_get(v_snd_276_, 0);
lean_inc(v_fst_278_);
lean_dec(v_snd_276_);
v_array_279_ = lean_ctor_get(v_pos_271_, 0);
lean_inc_ref(v_array_279_);
v_idx_280_ = lean_ctor_get(v_pos_271_, 1);
lean_inc(v_idx_280_);
lean_dec_ref(v_pos_271_);
v___x_281_ = lean_nat_add(v_idx_280_, v_fst_277_);
lean_dec(v_fst_277_);
v___x_282_ = lean_byte_array_size(v_array_279_);
v___x_283_ = lean_nat_dec_le(v_idx_280_, v___x_218_);
if (v___x_283_ == 0)
{
v___y_256_ = v___x_281_;
v___y_257_ = v_array_279_;
v___y_258_ = v___x_282_;
v___y_259_ = v_fst_278_;
v___y_260_ = v_res_272_;
v___y_261_ = v_idx_280_;
goto v___jp_255_;
}
else
{
lean_dec(v_idx_280_);
v___y_256_ = v___x_281_;
v___y_257_ = v_array_279_;
v___y_258_ = v___x_282_;
v___y_259_ = v_fst_278_;
v___y_260_ = v_res_272_;
v___y_261_ = v___x_218_;
goto v___jp_255_;
}
}
v___jp_288_:
{
uint8_t v___x_289_; uint8_t v___x_290_; 
v___x_289_ = 97;
v___x_290_ = lean_uint8_dec_le(v___x_289_, v_c_284_);
if (v___x_290_ == 0)
{
lean_dec_ref_known(v_it_x27_287_, 2);
goto v___jp_201_;
}
else
{
uint8_t v___x_291_; uint8_t v___x_292_; 
v___x_291_ = 122;
v___x_292_ = lean_uint8_dec_le(v_c_284_, v___x_291_);
if (v___x_292_ == 0)
{
lean_dec_ref_known(v_it_x27_287_, 2);
goto v___jp_201_;
}
else
{
lean_dec_ref(v_a_200_);
v_pos_271_ = v_it_x27_287_;
v_res_272_ = v_c_284_;
goto v___jp_270_;
}
}
}
}
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__10));
v___x_298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_298_, 0, v_a_200_);
lean_ctor_set(v___x_298_, 1, v___x_297_);
return v___x_298_;
}
v___jp_201_:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__1));
v___x_203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_203_, 0, v_a_200_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
return v___x_203_;
}
v___jp_204_:
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__3));
v___x_207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_207_, 0, v___y_205_);
lean_ctor_set(v___x_207_, 1, v___x_206_);
return v___x_207_;
}
v___jp_208_:
{
uint32_t v___x_212_; uint8_t v___x_213_; 
v___x_212_ = 97;
v___x_213_ = lean_uint32_dec_le(v___x_212_, v___y_210_);
if (v___x_213_ == 0)
{
lean_dec_ref(v___y_209_);
v___y_205_ = v___y_211_;
goto v___jp_204_;
}
else
{
uint32_t v___x_214_; uint8_t v___x_215_; 
v___x_214_ = 122;
v___x_215_ = lean_uint32_dec_le(v___y_210_, v___x_214_);
if (v___x_215_ == 0)
{
lean_dec_ref(v___y_209_);
v___y_205_ = v___y_211_;
goto v___jp_204_;
}
else
{
lean_object* v___x_216_; 
v___x_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_216_, 0, v___y_211_);
lean_ctor_set(v___x_216_, 1, v___y_209_);
return v___x_216_;
}
}
}
v___jp_219_:
{
lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_222_ = l_String_mapAux___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__0(v___y_221_, v___x_218_);
lean_inc_ref(v___x_222_);
v___x_223_ = l_Std_Http_Internal_instDecidableIsLowerCase(v___x_222_);
if (v___x_223_ == 0)
{
lean_dec_ref(v___x_222_);
v___y_205_ = v___y_220_;
goto v___jp_204_;
}
else
{
lean_object* v___x_224_; uint8_t v___x_225_; 
lean_inc_ref(v___x_222_);
v___x_224_ = l_String_toListImpl(v___x_222_);
v___x_225_ = l_List_all___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__1(v___x_224_);
if (v___x_225_ == 0)
{
lean_dec(v___x_224_);
lean_dec_ref(v___x_222_);
v___y_205_ = v___y_220_;
goto v___jp_204_;
}
else
{
lean_object* v___x_226_; 
v___x_226_ = l_List_head_x3f___redArg(v___x_224_);
lean_dec(v___x_224_);
if (!lean_is_scalar(v___x_226_))
{
lean_object* v_val_227_; uint32_t v___x_228_; uint32_t v___x_229_; uint8_t v___x_230_; 
v_val_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v___x_226_, 1);
v___x_228_ = 65;
v___x_229_ = lean_unbox_uint32(v_val_227_);
v___x_230_ = lean_uint32_dec_le(v___x_228_, v___x_229_);
if (v___x_230_ == 0)
{
uint32_t v___x_231_; 
v___x_231_ = lean_unbox_uint32(v_val_227_);
lean_dec(v_val_227_);
v___y_209_ = v___x_222_;
v___y_210_ = v___x_231_;
v___y_211_ = v___y_220_;
goto v___jp_208_;
}
else
{
uint32_t v___x_232_; uint32_t v___x_233_; uint8_t v___x_234_; 
v___x_232_ = 90;
v___x_233_ = lean_unbox_uint32(v_val_227_);
v___x_234_ = lean_uint32_dec_le(v___x_233_, v___x_232_);
if (v___x_234_ == 0)
{
uint32_t v___x_235_; 
v___x_235_ = lean_unbox_uint32(v_val_227_);
lean_dec(v_val_227_);
v___y_209_ = v___x_222_;
v___y_210_ = v___x_235_;
v___y_211_ = v___y_220_;
goto v___jp_208_;
}
else
{
lean_object* v___x_236_; 
lean_dec(v_val_227_);
v___x_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_236_, 0, v___y_220_);
lean_ctor_set(v___x_236_, 1, v___x_222_);
return v___x_236_;
}
}
}
else
{
lean_dec_ref(v___x_222_);
v___y_205_ = v___y_220_;
goto v___jp_204_;
}
}
}
}
v___jp_238_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_244_ = l_ByteArray_toByteSlice(v___y_239_, v_lower_242_, v_upper_243_);
v___x_245_ = l_ByteArray_empty;
v___x_246_ = lean_byte_array_push(v___x_245_, v___y_241_);
v___x_247_ = l_ByteSlice_toByteArray(v___x_244_);
lean_dec_ref(v___x_244_);
v___x_248_ = lean_byte_array_size(v___x_246_);
v___x_249_ = lean_byte_array_size(v___x_247_);
v___x_250_ = lean_byte_array_copy_slice(v___x_247_, v___x_218_, v___x_246_, v___x_248_, v___x_249_, v___x_237_);
lean_dec_ref(v___x_247_);
v___x_251_ = lean_string_validate_utf8(v___x_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; 
lean_dec_ref(v___x_250_);
v___x_252_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7);
v___x_253_ = l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2(v___x_252_);
v___y_220_ = v___y_240_;
v___y_221_ = v___x_253_;
goto v___jp_219_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_string_from_utf8_unchecked(v___x_250_);
v___y_220_ = v___y_240_;
v___y_221_ = v___x_254_;
goto v___jp_219_;
}
}
v___jp_255_:
{
uint8_t v___x_262_; 
v___x_262_ = lean_nat_dec_le(v___y_256_, v___y_258_);
if (v___x_262_ == 0)
{
lean_dec(v___y_256_);
v___y_239_ = v___y_257_;
v___y_240_ = v___y_259_;
v___y_241_ = v___y_260_;
v_lower_242_ = v___y_261_;
v_upper_243_ = v___y_258_;
goto v___jp_238_;
}
else
{
lean_dec(v___y_258_);
v___y_239_ = v___y_257_;
v___y_240_ = v___y_259_;
v___y_241_ = v___y_260_;
v_lower_242_ = v___y_261_;
v_upper_243_ = v___y_256_;
goto v___jp_238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___boxed(lean_object* v_config_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_299_, v_a_300_);
lean_dec_ref(v_config_299_);
return v_res_301_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0(uint8_t v___y_302_){
_start:
{
uint8_t v___x_303_; uint8_t v___x_304_; 
v___x_303_ = 48;
v___x_304_ = lean_uint8_dec_le(v___x_303_, v___y_302_);
if (v___x_304_ == 0)
{
return v___x_304_;
}
else
{
uint8_t v___x_305_; uint8_t v___x_306_; 
v___x_305_ = 57;
v___x_306_ = lean_uint8_dec_le(v___y_302_, v___x_305_);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0___boxed(lean_object* v___y_307_){
_start:
{
uint8_t v___y_896__boxed_308_; uint8_t v_res_309_; lean_object* v_r_310_; 
v___y_896__boxed_308_ = lean_unbox(v___y_307_);
v_res_309_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0(v___y_896__boxed_308_);
v_r_310_ = lean_box(v_res_309_);
return v_r_310_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1(uint8_t v___x_311_, lean_object* v_a_312_, lean_object* v_i_313_){
_start:
{
lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_314_ = lean_byte_array_size(v_a_312_);
v___x_315_ = lean_nat_dec_lt(v_i_313_, v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; 
lean_dec(v_i_313_);
v___x_316_ = lean_box(0);
return v___x_316_;
}
else
{
uint8_t v___x_317_; uint8_t v___x_318_; uint8_t v___x_319_; 
v___x_317_ = lean_byte_array_fget(v_a_312_, v_i_313_);
v___x_318_ = 48;
v___x_319_ = lean_uint8_dec_eq(v___x_317_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; 
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v_i_313_);
return v___x_320_;
}
else
{
if (v___x_311_ == 0)
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = lean_nat_add(v_i_313_, v___x_321_);
lean_dec(v_i_313_);
v_i_313_ = v___x_322_;
goto _start;
}
else
{
lean_object* v___x_324_; 
v___x_324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_324_, 0, v_i_313_);
return v___x_324_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1___boxed(lean_object* v___x_325_, lean_object* v_a_326_, lean_object* v_i_327_){
_start:
{
uint8_t v___x_907__boxed_328_; lean_object* v_res_329_; 
v___x_907__boxed_328_ = lean_unbox(v___x_325_);
v_res_329_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1(v___x_907__boxed_328_, v_a_326_, v_i_327_);
lean_dec_ref(v_a_326_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0(lean_object* v_as_330_, size_t v_i_331_, size_t v_stop_332_, lean_object* v_b_333_){
_start:
{
uint8_t v___x_334_; 
v___x_334_ = lean_usize_dec_eq(v_i_331_, v_stop_332_);
if (v___x_334_ == 0)
{
uint8_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; uint8_t v___x_338_; uint8_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; size_t v___x_342_; size_t v___x_343_; 
v___x_335_ = lean_byte_array_uget(v_as_330_, v_i_331_);
v___x_336_ = lean_unsigned_to_nat(10u);
v___x_337_ = lean_nat_mul(v_b_333_, v___x_336_);
lean_dec(v_b_333_);
v___x_338_ = 48;
v___x_339_ = lean_uint8_sub(v___x_335_, v___x_338_);
v___x_340_ = lean_uint8_to_nat(v___x_339_);
v___x_341_ = lean_nat_add(v___x_337_, v___x_340_);
lean_dec(v___x_337_);
v___x_342_ = ((size_t)1ULL);
v___x_343_ = lean_usize_add(v_i_331_, v___x_342_);
v_i_331_ = v___x_343_;
v_b_333_ = v___x_341_;
goto _start;
}
else
{
return v_b_333_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0___boxed(lean_object* v_as_345_, lean_object* v_i_346_, lean_object* v_stop_347_, lean_object* v_b_348_){
_start:
{
size_t v_i_boxed_349_; size_t v_stop_boxed_350_; lean_object* v_res_351_; 
v_i_boxed_349_ = lean_unbox_usize(v_i_346_);
lean_dec(v_i_346_);
v_stop_boxed_350_ = lean_unbox_usize(v_stop_347_);
lean_dec(v_stop_347_);
v_res_351_ = l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0(v_as_345_, v_i_boxed_349_, v_stop_boxed_350_, v_b_348_);
lean_dec_ref(v_as_345_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(lean_object* v_a_360_){
_start:
{
lean_object* v___f_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v_snd_365_; lean_object* v_fst_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_432_; 
v___f_361_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__0));
v___x_362_ = l_ByteArray_Iterator_remainingBytes(v_a_360_);
v___x_363_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_360_);
v___x_364_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_361_, v___x_362_, v___x_363_, v_a_360_);
lean_dec(v___x_362_);
v_snd_365_ = lean_ctor_get(v___x_364_, 1);
v_fst_366_ = lean_ctor_get(v___x_364_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_364_);
if (v_isSharedCheck_432_ == 0)
{
v___x_368_ = v___x_364_;
v_isShared_369_ = v_isSharedCheck_432_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_snd_365_);
lean_inc(v_fst_366_);
lean_dec(v___x_364_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_432_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v_fst_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_430_; 
v_fst_370_ = lean_ctor_get(v_snd_365_, 0);
v_isSharedCheck_430_ = !lean_is_exclusive(v_snd_365_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; 
v_unused_431_ = lean_ctor_get(v_snd_365_, 1);
lean_dec(v_unused_431_);
v___x_372_ = v_snd_365_;
v_isShared_373_ = v_isSharedCheck_430_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_fst_370_);
lean_dec(v_snd_365_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_430_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___y_375_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v_array_405_; lean_object* v_idx_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_429_; 
v_array_405_ = lean_ctor_get(v_a_360_, 0);
v_idx_406_ = lean_ctor_get(v_a_360_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v_a_360_);
if (v_isSharedCheck_429_ == 0)
{
v___x_408_ = v_a_360_;
v_isShared_409_ = v_isSharedCheck_429_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_idx_406_);
lean_inc(v_array_405_);
lean_dec(v_a_360_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_429_;
goto v_resetjp_407_;
}
v___jp_374_:
{
lean_object* v___x_376_; uint8_t v___x_377_; 
v___x_376_ = lean_unsigned_to_nat(65535u);
v___x_377_ = lean_nat_dec_lt(v___x_376_, v___y_375_);
if (v___x_377_ == 0)
{
uint16_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_378_ = lean_uint16_of_nat(v___y_375_);
lean_dec(v___y_375_);
v___x_379_ = lean_box(v___x_378_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 1, v___x_379_);
v___x_381_ = v___x_372_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_fst_370_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_383_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__1));
v___x_384_ = l_Nat_reprFast(v___y_375_);
lean_dec(v___y_375_);
v___x_385_ = lean_string_append(v___x_383_, v___x_384_);
lean_dec_ref(v___x_384_);
v___x_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
if (v_isShared_373_ == 0)
{
lean_ctor_set_tag(v___x_372_, 1);
lean_ctor_set(v___x_372_, 1, v___x_386_);
v___x_388_ = v___x_372_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_fst_370_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v___x_386_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
v___jp_390_:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_393_ = lean_unsigned_to_nat(5u);
v___x_394_ = lean_byte_array_size(v___y_391_);
v___x_395_ = lean_nat_sub(v___x_394_, v___y_392_);
v___x_396_ = lean_nat_dec_lt(v___x_393_, v___x_395_);
lean_dec(v___x_395_);
if (v___x_396_ == 0)
{
uint8_t v___x_397_; 
lean_del_object(v___x_368_);
v___x_397_ = lean_nat_dec_lt(v___y_392_, v___x_394_);
if (v___x_397_ == 0)
{
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
v___y_375_ = v___x_363_;
goto v___jp_374_;
}
else
{
size_t v___x_398_; size_t v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_usize_of_nat(v___y_392_);
lean_dec(v___y_392_);
v___x_399_ = lean_usize_of_nat(v___x_394_);
v___x_400_ = l_ByteArray_foldlMUnsafe_fold___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__0(v___y_391_, v___x_398_, v___x_399_, v___x_363_);
lean_dec_ref(v___y_391_);
v___y_375_ = v___x_400_;
goto v___jp_374_;
}
}
else
{
lean_object* v___x_401_; lean_object* v___x_403_; 
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_del_object(v___x_372_);
v___x_401_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__3));
if (v_isShared_369_ == 0)
{
lean_ctor_set_tag(v___x_368_, 1);
lean_ctor_set(v___x_368_, 1, v___x_401_);
lean_ctor_set(v___x_368_, 0, v_fst_370_);
v___x_403_ = v___x_368_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_fst_370_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v___x_401_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
v_resetjp_407_:
{
lean_object* v_lower_411_; lean_object* v_upper_412_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___y_426_; uint8_t v___x_428_; 
v___x_423_ = lean_nat_add(v_idx_406_, v_fst_366_);
lean_dec(v_fst_366_);
v___x_424_ = lean_byte_array_size(v_array_405_);
v___x_428_ = lean_nat_dec_le(v_idx_406_, v___x_363_);
if (v___x_428_ == 0)
{
v___y_426_ = v_idx_406_;
goto v___jp_425_;
}
else
{
lean_dec(v_idx_406_);
v___y_426_ = v___x_363_;
goto v___jp_425_;
}
v___jp_410_:
{
lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_413_ = l_ByteArray_toByteSlice(v_array_405_, v_lower_411_, v_upper_412_);
v___x_414_ = l_ByteSlice_toByteArray(v___x_413_);
lean_dec_ref(v___x_413_);
v___x_415_ = l_ByteArray_isEmpty(v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; 
lean_del_object(v___x_408_);
v___x_416_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1(v___x_415_, v___x_414_, v___x_363_);
if (!lean_is_scalar(v___x_416_))
{
lean_object* v_val_418_; 
v_val_418_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v___x_416_, 1);
v___y_391_ = v___x_414_;
v___y_392_ = v_val_418_;
goto v___jp_390_;
}
else
{
lean_object* v___x_417_; 
v___x_417_ = lean_byte_array_size(v___x_414_);
v___y_391_ = v___x_414_;
v___y_392_ = v___x_417_;
goto v___jp_390_;
}
}
else
{
lean_object* v___x_419_; lean_object* v___x_421_; 
lean_dec_ref(v___x_414_);
lean_del_object(v___x_372_);
lean_del_object(v___x_368_);
v___x_419_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___closed__5));
if (v_isShared_409_ == 0)
{
lean_ctor_set_tag(v___x_408_, 1);
lean_ctor_set(v___x_408_, 1, v___x_419_);
lean_ctor_set(v___x_408_, 0, v_fst_370_);
v___x_421_ = v___x_408_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_fst_370_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v___x_419_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
v___jp_425_:
{
uint8_t v___x_427_; 
v___x_427_ = lean_nat_dec_le(v___x_423_, v___x_424_);
if (v___x_427_ == 0)
{
lean_dec(v___x_423_);
v_lower_411_ = v___y_426_;
v_upper_412_ = v___x_424_;
goto v___jp_410_;
}
else
{
v_lower_411_ = v___y_426_;
v_upper_412_ = v___x_423_;
goto v___jp_410_;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0(uint8_t v_x_433_){
_start:
{
uint8_t v___x_479_; uint8_t v___x_480_; 
v___x_479_ = 58;
v___x_480_ = lean_uint8_dec_eq(v_x_433_, v___x_479_);
if (v___x_480_ == 0)
{
uint8_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = 48;
v___x_482_ = lean_uint8_dec_le(v___x_481_, v_x_433_);
if (v___x_482_ == 0)
{
goto v___jp_474_;
}
else
{
uint8_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 57;
v___x_484_ = lean_uint8_dec_le(v_x_433_, v___x_483_);
if (v___x_484_ == 0)
{
goto v___jp_474_;
}
else
{
return v___x_484_;
}
}
}
else
{
uint8_t v___x_485_; 
v___x_485_ = 0;
return v___x_485_;
}
v___jp_434_:
{
uint8_t v___x_435_; uint8_t v___x_436_; 
v___x_435_ = 45;
v___x_436_ = lean_uint8_dec_eq(v_x_433_, v___x_435_);
if (v___x_436_ == 0)
{
uint8_t v___x_437_; uint8_t v___x_438_; 
v___x_437_ = 46;
v___x_438_ = lean_uint8_dec_eq(v_x_433_, v___x_437_);
if (v___x_438_ == 0)
{
uint8_t v___x_439_; uint8_t v___x_440_; 
v___x_439_ = 95;
v___x_440_ = lean_uint8_dec_eq(v_x_433_, v___x_439_);
if (v___x_440_ == 0)
{
uint8_t v___x_441_; uint8_t v___x_442_; 
v___x_441_ = 126;
v___x_442_ = lean_uint8_dec_eq(v_x_433_, v___x_441_);
if (v___x_442_ == 0)
{
uint8_t v___x_443_; uint8_t v___x_444_; 
v___x_443_ = 33;
v___x_444_ = lean_uint8_dec_eq(v_x_433_, v___x_443_);
if (v___x_444_ == 0)
{
uint8_t v___x_445_; uint8_t v___x_446_; 
v___x_445_ = 36;
v___x_446_ = lean_uint8_dec_eq(v_x_433_, v___x_445_);
if (v___x_446_ == 0)
{
uint8_t v___x_447_; uint8_t v___x_448_; 
v___x_447_ = 38;
v___x_448_ = lean_uint8_dec_eq(v_x_433_, v___x_447_);
if (v___x_448_ == 0)
{
uint8_t v___x_449_; uint8_t v___x_450_; 
v___x_449_ = 39;
v___x_450_ = lean_uint8_dec_eq(v_x_433_, v___x_449_);
if (v___x_450_ == 0)
{
uint8_t v___x_451_; uint8_t v___x_452_; 
v___x_451_ = 40;
v___x_452_ = lean_uint8_dec_eq(v_x_433_, v___x_451_);
if (v___x_452_ == 0)
{
uint8_t v___x_453_; uint8_t v___x_454_; 
v___x_453_ = 41;
v___x_454_ = lean_uint8_dec_eq(v_x_433_, v___x_453_);
if (v___x_454_ == 0)
{
uint8_t v___x_455_; uint8_t v___x_456_; 
v___x_455_ = 42;
v___x_456_ = lean_uint8_dec_eq(v_x_433_, v___x_455_);
if (v___x_456_ == 0)
{
uint8_t v___x_457_; uint8_t v___x_458_; 
v___x_457_ = 43;
v___x_458_ = lean_uint8_dec_eq(v_x_433_, v___x_457_);
if (v___x_458_ == 0)
{
uint8_t v___x_459_; uint8_t v___x_460_; 
v___x_459_ = 44;
v___x_460_ = lean_uint8_dec_eq(v_x_433_, v___x_459_);
if (v___x_460_ == 0)
{
uint8_t v___x_461_; uint8_t v___x_462_; 
v___x_461_ = 59;
v___x_462_ = lean_uint8_dec_eq(v_x_433_, v___x_461_);
if (v___x_462_ == 0)
{
uint8_t v___x_463_; uint8_t v___x_464_; 
v___x_463_ = 61;
v___x_464_ = lean_uint8_dec_eq(v_x_433_, v___x_463_);
if (v___x_464_ == 0)
{
uint8_t v___x_465_; uint8_t v___x_466_; 
v___x_465_ = 58;
v___x_466_ = lean_uint8_dec_eq(v_x_433_, v___x_465_);
if (v___x_466_ == 0)
{
uint8_t v___x_467_; uint8_t v___x_468_; 
v___x_467_ = 37;
v___x_468_ = lean_uint8_dec_eq(v_x_433_, v___x_467_);
return v___x_468_;
}
else
{
return v___x_466_;
}
}
else
{
return v___x_464_;
}
}
else
{
return v___x_462_;
}
}
else
{
return v___x_460_;
}
}
else
{
return v___x_458_;
}
}
else
{
return v___x_456_;
}
}
else
{
return v___x_454_;
}
}
else
{
return v___x_452_;
}
}
else
{
return v___x_450_;
}
}
else
{
return v___x_448_;
}
}
else
{
return v___x_446_;
}
}
else
{
return v___x_444_;
}
}
else
{
return v___x_442_;
}
}
else
{
return v___x_440_;
}
}
else
{
return v___x_438_;
}
}
else
{
return v___x_436_;
}
}
v___jp_469_:
{
uint8_t v___x_470_; uint8_t v___x_471_; 
v___x_470_ = 65;
v___x_471_ = lean_uint8_dec_le(v___x_470_, v_x_433_);
if (v___x_471_ == 0)
{
goto v___jp_434_;
}
else
{
uint8_t v___x_472_; uint8_t v___x_473_; 
v___x_472_ = 90;
v___x_473_ = lean_uint8_dec_le(v_x_433_, v___x_472_);
if (v___x_473_ == 0)
{
goto v___jp_434_;
}
else
{
return v___x_473_;
}
}
}
v___jp_474_:
{
uint8_t v___x_475_; uint8_t v___x_476_; 
v___x_475_ = 97;
v___x_476_ = lean_uint8_dec_le(v___x_475_, v_x_433_);
if (v___x_476_ == 0)
{
goto v___jp_469_;
}
else
{
uint8_t v___x_477_; uint8_t v___x_478_; 
v___x_477_ = 122;
v___x_478_ = lean_uint8_dec_le(v_x_433_, v___x_477_);
if (v___x_478_ == 0)
{
goto v___jp_469_;
}
else
{
return v___x_478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0___boxed(lean_object* v_x_486_){
_start:
{
uint8_t v_x_boxed_487_; uint8_t v_res_488_; lean_object* v_r_489_; 
v_x_boxed_487_ = lean_unbox(v_x_486_);
v_res_488_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__0(v_x_boxed_487_);
v_r_489_ = lean_box(v_res_488_);
return v_r_489_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1(uint8_t v___x_490_, uint8_t v___x_491_, uint8_t v_x_492_){
_start:
{
uint8_t v___x_537_; uint8_t v___x_538_; 
v___x_537_ = 48;
v___x_538_ = lean_uint8_dec_le(v___x_537_, v_x_492_);
if (v___x_538_ == 0)
{
goto v___jp_532_;
}
else
{
uint8_t v___x_539_; uint8_t v___x_540_; 
v___x_539_ = 57;
v___x_540_ = lean_uint8_dec_le(v_x_492_, v___x_539_);
if (v___x_540_ == 0)
{
goto v___jp_532_;
}
else
{
return v___x_491_;
}
}
v___jp_493_:
{
uint8_t v___x_494_; uint8_t v___x_495_; 
v___x_494_ = 45;
v___x_495_ = lean_uint8_dec_eq(v_x_492_, v___x_494_);
if (v___x_495_ == 0)
{
uint8_t v___x_496_; uint8_t v___x_497_; 
v___x_496_ = 46;
v___x_497_ = lean_uint8_dec_eq(v_x_492_, v___x_496_);
if (v___x_497_ == 0)
{
uint8_t v___x_498_; uint8_t v___x_499_; 
v___x_498_ = 95;
v___x_499_ = lean_uint8_dec_eq(v_x_492_, v___x_498_);
if (v___x_499_ == 0)
{
uint8_t v___x_500_; uint8_t v___x_501_; 
v___x_500_ = 126;
v___x_501_ = lean_uint8_dec_eq(v_x_492_, v___x_500_);
if (v___x_501_ == 0)
{
uint8_t v___x_502_; uint8_t v___x_503_; 
v___x_502_ = 33;
v___x_503_ = lean_uint8_dec_eq(v_x_492_, v___x_502_);
if (v___x_503_ == 0)
{
uint8_t v___x_504_; uint8_t v___x_505_; 
v___x_504_ = 36;
v___x_505_ = lean_uint8_dec_eq(v_x_492_, v___x_504_);
if (v___x_505_ == 0)
{
uint8_t v___x_506_; uint8_t v___x_507_; 
v___x_506_ = 38;
v___x_507_ = lean_uint8_dec_eq(v_x_492_, v___x_506_);
if (v___x_507_ == 0)
{
uint8_t v___x_508_; uint8_t v___x_509_; 
v___x_508_ = 39;
v___x_509_ = lean_uint8_dec_eq(v_x_492_, v___x_508_);
if (v___x_509_ == 0)
{
uint8_t v___x_510_; uint8_t v___x_511_; 
v___x_510_ = 40;
v___x_511_ = lean_uint8_dec_eq(v_x_492_, v___x_510_);
if (v___x_511_ == 0)
{
uint8_t v___x_512_; uint8_t v___x_513_; 
v___x_512_ = 41;
v___x_513_ = lean_uint8_dec_eq(v_x_492_, v___x_512_);
if (v___x_513_ == 0)
{
uint8_t v___x_514_; uint8_t v___x_515_; 
v___x_514_ = 42;
v___x_515_ = lean_uint8_dec_eq(v_x_492_, v___x_514_);
if (v___x_515_ == 0)
{
uint8_t v___x_516_; uint8_t v___x_517_; 
v___x_516_ = 43;
v___x_517_ = lean_uint8_dec_eq(v_x_492_, v___x_516_);
if (v___x_517_ == 0)
{
uint8_t v___x_518_; uint8_t v___x_519_; 
v___x_518_ = 44;
v___x_519_ = lean_uint8_dec_eq(v_x_492_, v___x_518_);
if (v___x_519_ == 0)
{
uint8_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 59;
v___x_521_ = lean_uint8_dec_eq(v_x_492_, v___x_520_);
if (v___x_521_ == 0)
{
uint8_t v___x_522_; uint8_t v___x_523_; 
v___x_522_ = 61;
v___x_523_ = lean_uint8_dec_eq(v_x_492_, v___x_522_);
if (v___x_523_ == 0)
{
uint8_t v___x_524_; 
v___x_524_ = lean_uint8_dec_eq(v_x_492_, v___x_490_);
if (v___x_524_ == 0)
{
uint8_t v___x_525_; uint8_t v___x_526_; 
v___x_525_ = 37;
v___x_526_ = lean_uint8_dec_eq(v_x_492_, v___x_525_);
return v___x_526_;
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
else
{
return v___x_491_;
}
}
v___jp_527_:
{
uint8_t v___x_528_; uint8_t v___x_529_; 
v___x_528_ = 65;
v___x_529_ = lean_uint8_dec_le(v___x_528_, v_x_492_);
if (v___x_529_ == 0)
{
goto v___jp_493_;
}
else
{
uint8_t v___x_530_; uint8_t v___x_531_; 
v___x_530_ = 90;
v___x_531_ = lean_uint8_dec_le(v_x_492_, v___x_530_);
if (v___x_531_ == 0)
{
goto v___jp_493_;
}
else
{
return v___x_491_;
}
}
}
v___jp_532_:
{
uint8_t v___x_533_; uint8_t v___x_534_; 
v___x_533_ = 97;
v___x_534_ = lean_uint8_dec_le(v___x_533_, v_x_492_);
if (v___x_534_ == 0)
{
goto v___jp_527_;
}
else
{
uint8_t v___x_535_; uint8_t v___x_536_; 
v___x_535_ = 122;
v___x_536_ = lean_uint8_dec_le(v_x_492_, v___x_535_);
if (v___x_536_ == 0)
{
goto v___jp_527_;
}
else
{
return v___x_491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1___boxed(lean_object* v___x_541_, lean_object* v___x_542_, lean_object* v_x_543_){
_start:
{
uint8_t v___x_4182__boxed_544_; uint8_t v___x_4183__boxed_545_; uint8_t v_x_boxed_546_; uint8_t v_res_547_; lean_object* v_r_548_; 
v___x_4182__boxed_544_ = lean_unbox(v___x_541_);
v___x_4183__boxed_545_ = lean_unbox(v___x_542_);
v_x_boxed_546_ = lean_unbox(v_x_543_);
v_res_547_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1(v___x_4182__boxed_544_, v___x_4183__boxed_545_, v_x_boxed_546_);
v_r_548_ = lean_box(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo(lean_object* v_config_553_, lean_object* v_a_554_){
_start:
{
lean_object* v___y_556_; lean_object* v_userPassEncoded_557_; lean_object* v___y_558_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v_lower_565_; lean_object* v_upper_566_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v___y_578_; lean_object* v___y_581_; lean_object* v_pos_582_; lean_object* v_maxUserInfoLength_584_; lean_object* v___f_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v_snd_588_; lean_object* v_fst_589_; lean_object* v_fst_590_; lean_object* v_array_591_; lean_object* v_idx_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_640_; 
v_maxUserInfoLength_584_ = lean_ctor_get(v_config_553_, 2);
v___f_585_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__2));
v___x_586_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_554_);
v___x_587_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_585_, v_maxUserInfoLength_584_, v___x_586_, v_a_554_);
v_snd_588_ = lean_ctor_get(v___x_587_, 1);
lean_inc(v_snd_588_);
v_fst_589_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_fst_589_);
lean_dec_ref(v___x_587_);
v_fst_590_ = lean_ctor_get(v_snd_588_, 0);
lean_inc(v_fst_590_);
lean_dec(v_snd_588_);
v_array_591_ = lean_ctor_get(v_a_554_, 0);
v_idx_592_ = lean_ctor_get(v_a_554_, 1);
v_isSharedCheck_640_ = !lean_is_exclusive(v_a_554_);
if (v_isSharedCheck_640_ == 0)
{
v___x_594_ = v_a_554_;
v_isShared_595_ = v_isSharedCheck_640_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_idx_592_);
lean_inc(v_array_591_);
lean_dec(v_a_554_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_640_;
goto v_resetjp_593_;
}
v___jp_555_:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v___y_556_);
lean_ctor_set(v___x_559_, 1, v_userPassEncoded_557_);
v___x_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_560_, 0, v___y_558_);
lean_ctor_set(v___x_560_, 1, v___x_559_);
return v___x_560_;
}
v___jp_561_:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = l_ByteArray_toByteSlice(v___y_564_, v_lower_565_, v_upper_566_);
v___x_568_ = l_ByteSlice_toByteArray(v___x_567_);
lean_dec_ref(v___x_567_);
v___x_569_ = l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(v___x_568_);
if (lean_obj_tag(v___x_569_) == 1)
{
v___y_556_ = v___y_562_;
v_userPassEncoded_557_ = v___x_569_;
v___y_558_ = v___y_563_;
goto v___jp_555_;
}
else
{
lean_object* v___x_570_; lean_object* v___x_571_; 
lean_dec(v___x_569_);
lean_dec_ref(v___y_562_);
v___x_570_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__1));
v___x_571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_571_, 0, v___y_563_);
lean_ctor_set(v___x_571_, 1, v___x_570_);
return v___x_571_;
}
}
v___jp_572_:
{
uint8_t v___x_579_; 
v___x_579_ = lean_nat_dec_le(v___y_574_, v___y_576_);
if (v___x_579_ == 0)
{
lean_dec(v___y_574_);
v___y_562_ = v___y_573_;
v___y_563_ = v___y_575_;
v___y_564_ = v___y_577_;
v_lower_565_ = v___y_578_;
v_upper_566_ = v___y_576_;
goto v___jp_561_;
}
else
{
lean_dec(v___y_576_);
v___y_562_ = v___y_573_;
v___y_563_ = v___y_575_;
v___y_564_ = v___y_577_;
v_lower_565_ = v___y_578_;
v_upper_566_ = v___y_574_;
goto v___jp_561_;
}
}
v___jp_580_:
{
lean_object* v___x_583_; 
v___x_583_ = lean_box(0);
v___y_556_ = v___y_581_;
v_userPassEncoded_557_ = v___x_583_;
v___y_558_ = v_pos_582_;
goto v___jp_555_;
}
v_resetjp_593_:
{
lean_object* v_lower_597_; lean_object* v_upper_598_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___y_637_; uint8_t v___x_639_; 
v___x_634_ = lean_nat_add(v_idx_592_, v_fst_589_);
lean_dec(v_fst_589_);
v___x_635_ = lean_byte_array_size(v_array_591_);
v___x_639_ = lean_nat_dec_le(v_idx_592_, v___x_586_);
if (v___x_639_ == 0)
{
v___y_637_ = v_idx_592_;
goto v___jp_636_;
}
else
{
lean_dec(v_idx_592_);
v___y_637_ = v___x_586_;
goto v___jp_636_;
}
v___jp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_599_ = l_ByteArray_toByteSlice(v_array_591_, v_lower_597_, v_upper_598_);
v___x_600_ = l_ByteSlice_toByteArray(v___x_599_);
lean_dec_ref(v___x_599_);
v___x_601_ = l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(v___x_600_);
if (lean_obj_tag(v___x_601_) == 1)
{
lean_object* v_val_602_; lean_object* v_array_603_; lean_object* v_idx_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
lean_del_object(v___x_594_);
v_val_602_ = lean_ctor_get(v___x_601_, 0);
lean_inc(v_val_602_);
lean_dec_ref_known(v___x_601_, 1);
v_array_603_ = lean_ctor_get(v_fst_590_, 0);
v_idx_604_ = lean_ctor_get(v_fst_590_, 1);
v___x_605_ = lean_byte_array_size(v_array_603_);
v___x_606_ = lean_nat_dec_lt(v_idx_604_, v___x_605_);
if (v___x_606_ == 0)
{
v___y_581_ = v_val_602_;
v_pos_582_ = v_fst_590_;
goto v___jp_580_;
}
else
{
uint8_t v___x_607_; uint8_t v___x_608_; uint8_t v___x_609_; 
v___x_607_ = lean_byte_array_fget(v_array_603_, v_idx_604_);
v___x_608_ = 58;
v___x_609_ = lean_uint8_dec_eq(v___x_607_, v___x_608_);
if (v___x_609_ == 0)
{
v___y_581_ = v_val_602_;
v_pos_582_ = v_fst_590_;
goto v___jp_580_;
}
else
{
lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_627_; 
lean_inc(v_idx_604_);
lean_inc_ref(v_array_603_);
v_isSharedCheck_627_ = !lean_is_exclusive(v_fst_590_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; lean_object* v_unused_629_; 
v_unused_628_ = lean_ctor_get(v_fst_590_, 1);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_fst_590_, 0);
lean_dec(v_unused_629_);
v___x_611_ = v_fst_590_;
v_isShared_612_ = v_isSharedCheck_627_;
goto v_resetjp_610_;
}
else
{
lean_dec(v_fst_590_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_627_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___f_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
v___x_613_ = lean_box(v___x_608_);
v___x_614_ = lean_box(v___x_606_);
v___f_615_ = lean_alloc_closure((void*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1___boxed), 3, 2);
lean_closure_set(v___f_615_, 0, v___x_613_);
lean_closure_set(v___f_615_, 1, v___x_614_);
v___x_616_ = lean_unsigned_to_nat(1u);
v___x_617_ = lean_nat_add(v_idx_604_, v___x_616_);
lean_inc(v___x_617_);
lean_inc_ref(v_array_603_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v___x_617_);
v___x_619_ = v___x_611_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_array_603_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v___x_617_);
v___x_619_ = v_reuseFailAlloc_626_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_620_; lean_object* v_snd_621_; lean_object* v_fst_622_; lean_object* v_fst_623_; lean_object* v___x_624_; uint8_t v___x_625_; 
v___x_620_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_615_, v_maxUserInfoLength_584_, v___x_586_, v___x_619_);
v_snd_621_ = lean_ctor_get(v___x_620_, 1);
lean_inc(v_snd_621_);
v_fst_622_ = lean_ctor_get(v___x_620_, 0);
lean_inc(v_fst_622_);
lean_dec_ref(v___x_620_);
v_fst_623_ = lean_ctor_get(v_snd_621_, 0);
lean_inc(v_fst_623_);
lean_dec(v_snd_621_);
v___x_624_ = lean_nat_add(v___x_617_, v_fst_622_);
lean_dec(v_fst_622_);
v___x_625_ = lean_nat_dec_lt(v_idx_604_, v___x_586_);
lean_dec(v_idx_604_);
if (v___x_625_ == 0)
{
v___y_573_ = v_val_602_;
v___y_574_ = v___x_624_;
v___y_575_ = v_fst_623_;
v___y_576_ = v___x_605_;
v___y_577_ = v_array_603_;
v___y_578_ = v___x_617_;
goto v___jp_572_;
}
else
{
lean_dec(v___x_617_);
v___y_573_ = v_val_602_;
v___y_574_ = v___x_624_;
v___y_575_ = v_fst_623_;
v___y_576_ = v___x_605_;
v___y_577_ = v_array_603_;
v___y_578_ = v___x_586_;
goto v___jp_572_;
}
}
}
}
}
}
else
{
lean_object* v___x_630_; lean_object* v___x_632_; 
lean_dec(v___x_601_);
v___x_630_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___closed__1));
if (v_isShared_595_ == 0)
{
lean_ctor_set_tag(v___x_594_, 1);
lean_ctor_set(v___x_594_, 1, v___x_630_);
lean_ctor_set(v___x_594_, 0, v_fst_590_);
v___x_632_ = v___x_594_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_fst_590_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
v___jp_636_:
{
uint8_t v___x_638_; 
v___x_638_ = lean_nat_dec_le(v___x_634_, v___x_635_);
if (v___x_638_ == 0)
{
lean_dec(v___x_634_);
v_lower_597_ = v___y_637_;
v_upper_598_ = v___x_635_;
goto v___jp_596_;
}
else
{
v_lower_597_ = v___y_637_;
v_upper_598_ = v___x_634_;
goto v___jp_596_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___boxed(lean_object* v_config_641_, lean_object* v_a_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo(v_config_641_, v_a_642_);
lean_dec_ref(v_config_641_);
return v_res_643_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0(uint8_t v_x_644_){
_start:
{
uint8_t v___x_655_; uint8_t v___x_656_; 
v___x_655_ = 58;
v___x_656_ = lean_uint8_dec_eq(v_x_644_, v___x_655_);
if (v___x_656_ == 0)
{
uint8_t v___x_657_; uint8_t v___x_658_; 
v___x_657_ = 46;
v___x_658_ = lean_uint8_dec_eq(v_x_644_, v___x_657_);
if (v___x_658_ == 0)
{
uint8_t v___x_659_; uint8_t v___x_660_; 
v___x_659_ = 48;
v___x_660_ = lean_uint8_dec_le(v___x_659_, v_x_644_);
if (v___x_660_ == 0)
{
goto v___jp_650_;
}
else
{
uint8_t v___x_661_; uint8_t v___x_662_; 
v___x_661_ = 57;
v___x_662_ = lean_uint8_dec_le(v_x_644_, v___x_661_);
if (v___x_662_ == 0)
{
goto v___jp_650_;
}
else
{
return v___x_662_;
}
}
}
else
{
return v___x_658_;
}
}
else
{
return v___x_656_;
}
v___jp_645_:
{
uint8_t v___x_646_; uint8_t v___x_647_; 
v___x_646_ = 65;
v___x_647_ = lean_uint8_dec_le(v___x_646_, v_x_644_);
if (v___x_647_ == 0)
{
return v___x_647_;
}
else
{
uint8_t v___x_648_; uint8_t v___x_649_; 
v___x_648_ = 70;
v___x_649_ = lean_uint8_dec_le(v_x_644_, v___x_648_);
return v___x_649_;
}
}
v___jp_650_:
{
uint8_t v___x_651_; uint8_t v___x_652_; 
v___x_651_ = 97;
v___x_652_ = lean_uint8_dec_le(v___x_651_, v_x_644_);
if (v___x_652_ == 0)
{
goto v___jp_645_;
}
else
{
uint8_t v___x_653_; uint8_t v___x_654_; 
v___x_653_ = 102;
v___x_654_ = lean_uint8_dec_le(v_x_644_, v___x_653_);
if (v___x_654_ == 0)
{
goto v___jp_645_;
}
else
{
return v___x_654_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0___boxed(lean_object* v_x_663_){
_start:
{
uint8_t v_x_boxed_664_; uint8_t v_res_665_; lean_object* v_r_666_; 
v_x_boxed_664_ = lean_unbox(v_x_663_);
v_res_665_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___lam__0(v_x_boxed_664_);
v_r_666_ = lean_box(v_res_665_);
return v_r_666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6(lean_object* v_a_678_){
_start:
{
lean_object* v___y_680_; lean_object* v___y_681_; lean_object* v_array_689_; lean_object* v_idx_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_array_689_ = lean_ctor_get(v_a_678_, 0);
v_idx_690_ = lean_ctor_get(v_a_678_, 1);
v___x_691_ = lean_byte_array_size(v_array_689_);
v___x_692_ = lean_nat_dec_lt(v_idx_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = lean_box(0);
v___x_694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_694_, 0, v_a_678_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
return v___x_694_;
}
else
{
uint8_t v___x_695_; uint8_t v_got_696_; uint8_t v___x_697_; 
v___x_695_ = 91;
v_got_696_ = lean_byte_array_fget(v_array_689_, v_idx_690_);
v___x_697_ = lean_uint8_dec_eq(v_got_696_, v___x_695_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__2));
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v_a_678_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
return v___x_699_;
}
else
{
lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_775_; 
lean_inc(v_idx_690_);
lean_inc_ref(v_array_689_);
v_isSharedCheck_775_ = !lean_is_exclusive(v_a_678_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; lean_object* v_unused_777_; 
v_unused_776_ = lean_ctor_get(v_a_678_, 1);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_a_678_, 0);
lean_dec(v_unused_777_);
v___x_701_ = v_a_678_;
v_isShared_702_ = v_isSharedCheck_775_;
goto v_resetjp_700_;
}
else
{
lean_dec(v_a_678_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_775_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___f_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_707_; 
v___f_703_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__3));
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_idx_690_, v___x_704_);
lean_inc(v___x_705_);
lean_inc_ref(v_array_689_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 1, v___x_705_);
v___x_707_ = v___x_701_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_array_689_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___x_705_);
v___x_707_ = v_reuseFailAlloc_774_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v_snd_711_; lean_object* v_fst_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_773_; 
v___x_708_ = lean_unsigned_to_nat(256u);
v___x_709_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___x_707_);
v___x_710_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_703_, v___x_708_, v___x_709_, v___x_707_);
v_snd_711_ = lean_ctor_get(v___x_710_, 1);
v_fst_712_ = lean_ctor_get(v___x_710_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_773_ == 0)
{
v___x_714_ = v___x_710_;
v_isShared_715_ = v_isSharedCheck_773_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_snd_711_);
lean_inc(v_fst_712_);
lean_dec(v___x_710_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_773_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v_fst_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_771_; 
v_fst_716_ = lean_ctor_get(v_snd_711_, 0);
v_isSharedCheck_771_ = !lean_is_exclusive(v_snd_711_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; 
v_unused_772_ = lean_ctor_get(v_snd_711_, 1);
lean_dec(v_unused_772_);
v___x_718_ = v_snd_711_;
v_isShared_719_ = v_isSharedCheck_771_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_fst_716_);
lean_dec(v_snd_711_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_771_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___y_721_; uint8_t v___x_755_; 
v___x_755_ = lean_nat_dec_eq(v_fst_712_, v___x_709_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; lean_object* v___y_758_; uint8_t v___x_766_; 
lean_dec_ref(v___x_707_);
v___x_756_ = lean_nat_add(v___x_705_, v_fst_712_);
lean_dec(v_fst_712_);
v___x_766_ = lean_nat_dec_lt(v_idx_690_, v___x_709_);
lean_dec(v_idx_690_);
if (v___x_766_ == 0)
{
v___y_758_ = v___x_705_;
goto v___jp_757_;
}
else
{
lean_dec(v___x_705_);
v___y_758_ = v___x_709_;
goto v___jp_757_;
}
v___jp_757_:
{
uint8_t v___x_759_; 
v___x_759_ = lean_nat_dec_le(v___x_756_, v___x_691_);
if (v___x_759_ == 0)
{
lean_object* v___x_761_; 
lean_dec(v___x_756_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 1, v___x_691_);
lean_ctor_set(v___x_714_, 0, v___y_758_);
v___x_761_ = v___x_714_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___y_758_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v___x_691_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
v___y_721_ = v___x_761_;
goto v___jp_720_;
}
}
else
{
lean_object* v___x_764_; 
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 1, v___x_756_);
lean_ctor_set(v___x_714_, 0, v___y_758_);
v___x_764_ = v___x_714_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___y_758_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v___x_756_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
v___y_721_ = v___x_764_;
goto v___jp_720_;
}
}
}
}
else
{
lean_object* v___x_767_; lean_object* v___x_769_; 
lean_del_object(v___x_718_);
lean_dec(v_fst_716_);
lean_dec(v_fst_712_);
lean_dec(v___x_705_);
lean_dec(v_idx_690_);
lean_dec_ref(v_array_689_);
v___x_767_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7));
if (v_isShared_715_ == 0)
{
lean_ctor_set_tag(v___x_714_, 1);
lean_ctor_set(v___x_714_, 1, v___x_767_);
lean_ctor_set(v___x_714_, 0, v___x_707_);
v___x_769_ = v___x_714_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v___x_767_);
v___x_769_ = v_reuseFailAlloc_770_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
return v___x_769_;
}
}
v___jp_720_:
{
lean_object* v_array_722_; lean_object* v_idx_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
v_array_722_ = lean_ctor_get(v_fst_716_, 0);
v_idx_723_ = lean_ctor_get(v_fst_716_, 1);
v___x_724_ = lean_byte_array_size(v_array_722_);
v___x_725_ = lean_nat_dec_lt(v_idx_723_, v___x_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; lean_object* v___x_728_; 
lean_dec_ref(v___y_721_);
lean_dec_ref(v_array_689_);
v___x_726_ = lean_box(0);
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 1);
lean_ctor_set(v___x_718_, 1, v___x_726_);
v___x_728_ = v___x_718_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v_fst_716_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v___x_726_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
else
{
uint8_t v___x_730_; uint8_t v_got_731_; uint8_t v___x_732_; 
v___x_730_ = 93;
v_got_731_ = lean_byte_array_fget(v_array_722_, v_idx_723_);
v___x_732_ = lean_uint8_dec_eq(v_got_731_, v___x_730_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_735_; 
lean_dec_ref(v___y_721_);
lean_dec_ref(v_array_689_);
v___x_733_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__5));
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 1);
lean_ctor_set(v___x_718_, 1, v___x_733_);
v___x_735_ = v___x_718_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_fst_716_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
else
{
lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_752_; 
lean_inc(v_idx_723_);
lean_inc_ref(v_array_722_);
lean_del_object(v___x_718_);
v_isSharedCheck_752_ = !lean_is_exclusive(v_fst_716_);
if (v_isSharedCheck_752_ == 0)
{
lean_object* v_unused_753_; lean_object* v_unused_754_; 
v_unused_753_ = lean_ctor_get(v_fst_716_, 1);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_fst_716_, 0);
lean_dec(v_unused_754_);
v___x_738_ = v_fst_716_;
v_isShared_739_ = v_isSharedCheck_752_;
goto v_resetjp_737_;
}
else
{
lean_dec(v_fst_716_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_752_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v_lower_740_; lean_object* v_upper_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; 
v_lower_740_ = lean_ctor_get(v___y_721_, 0);
lean_inc(v_lower_740_);
v_upper_741_ = lean_ctor_get(v___y_721_, 1);
lean_inc(v_upper_741_);
lean_dec_ref(v___y_721_);
v___x_742_ = l_ByteArray_toByteSlice(v_array_689_, v_lower_740_, v_upper_741_);
v___x_743_ = lean_nat_add(v_idx_723_, v___x_704_);
lean_dec(v_idx_723_);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 1, v___x_743_);
v___x_745_ = v___x_738_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_array_722_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_743_);
v___x_745_ = v_reuseFailAlloc_751_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = l_ByteSlice_toByteArray(v___x_742_);
lean_dec_ref(v___x_742_);
v___x_747_ = lean_string_validate_utf8(v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; 
lean_dec_ref(v___x_746_);
v___x_748_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme___closed__7);
v___x_749_ = l_panic___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__2(v___x_748_);
v___y_680_ = v___x_745_;
v___y_681_ = v___x_749_;
goto v___jp_679_;
}
else
{
lean_object* v___x_750_; 
v___x_750_ = lean_string_from_utf8_unchecked(v___x_746_);
v___y_680_ = v___x_745_;
v___y_681_ = v___x_750_;
goto v___jp_679_;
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
}
v___jp_679_:
{
lean_object* v___x_682_; 
v___x_682_ = lean_uv_pton_v6(v___y_681_);
if (lean_obj_tag(v___x_682_) == 1)
{
lean_object* v_val_683_; lean_object* v___x_684_; 
lean_dec_ref(v___y_681_);
v_val_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_val_683_);
lean_dec_ref_known(v___x_682_, 1);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v___y_680_);
lean_ctor_set(v___x_684_, 1, v_val_683_);
return v___x_684_;
}
else
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
lean_dec(v___x_682_);
v___x_685_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__0));
v___x_686_ = lean_string_append(v___x_685_, v___y_681_);
lean_dec_ref(v___y_681_);
v___x_687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
v___x_688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_688_, 0, v___y_680_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
return v___x_688_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg(){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0));
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___boxed(lean_object* v___dummy_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg();
return v_res_783_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0(void){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg();
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0(lean_object* v_s_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___boxed(lean_object* v_s_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0(v_s_787_);
lean_dec_ref(v_s_787_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg(lean_object* v_s_790_){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_791_ = lean_string_utf8_byte_size(v_s_790_);
v___x_792_ = lean_unsigned_to_nat(1u);
v___x_793_ = lean_nat_dec_le(v___x_792_, v___x_791_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
lean_dec_ref(v_s_790_);
v___x_794_ = lean_box(0);
return v___x_794_;
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
v___x_795_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0));
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = lean_nat_sub(v___x_791_, v___x_792_);
v___x_798_ = lean_string_memcmp(v_s_790_, v___x_795_, v___x_797_, v___x_796_, v___x_792_);
if (v___x_798_ == 0)
{
lean_object* v___x_799_; 
lean_dec(v___x_797_);
lean_dec_ref(v_s_790_);
v___x_799_ = lean_box(0);
return v___x_799_;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
lean_inc_ref(v_s_790_);
v___x_800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_800_, 0, v_s_790_);
lean_ctor_set(v___x_800_, 1, v___x_796_);
lean_ctor_set(v___x_800_, 2, v___x_791_);
v___x_801_ = l_String_Slice_pos_x21(v___x_800_, v___x_797_);
lean_dec(v___x_797_);
lean_dec_ref_known(v___x_800_, 3);
v___x_802_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_802_, 0, v_s_790_);
lean_ctor_set(v___x_802_, 1, v___x_796_);
lean_ctor_set(v___x_802_, 2, v___x_801_);
v___x_803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
return v___x_803_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3(lean_object* v_s_804_, lean_object* v_pat_805_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg(v_s_804_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___boxed(lean_object* v_s_807_, lean_object* v_pat_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3(v_s_807_, v_pat_808_);
lean_dec_ref(v_pat_808_);
return v_res_809_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0(uint8_t v___y_810_){
_start:
{
uint8_t v___x_830_; uint8_t v___x_831_; 
v___x_830_ = 48;
v___x_831_ = lean_uint8_dec_le(v___x_830_, v___y_810_);
if (v___x_831_ == 0)
{
goto v___jp_825_;
}
else
{
uint8_t v___x_832_; uint8_t v___x_833_; 
v___x_832_ = 57;
v___x_833_ = lean_uint8_dec_le(v___y_810_, v___x_832_);
if (v___x_833_ == 0)
{
goto v___jp_825_;
}
else
{
return v___x_833_;
}
}
v___jp_811_:
{
uint8_t v___x_812_; uint8_t v___x_813_; 
v___x_812_ = 45;
v___x_813_ = lean_uint8_dec_eq(v___y_810_, v___x_812_);
if (v___x_813_ == 0)
{
uint8_t v___x_814_; uint8_t v___x_815_; 
v___x_814_ = 46;
v___x_815_ = lean_uint8_dec_eq(v___y_810_, v___x_814_);
if (v___x_815_ == 0)
{
uint8_t v___x_816_; uint8_t v___x_817_; 
v___x_816_ = 95;
v___x_817_ = lean_uint8_dec_eq(v___y_810_, v___x_816_);
if (v___x_817_ == 0)
{
uint8_t v___x_818_; uint8_t v___x_819_; 
v___x_818_ = 126;
v___x_819_ = lean_uint8_dec_eq(v___y_810_, v___x_818_);
return v___x_819_;
}
else
{
return v___x_817_;
}
}
else
{
return v___x_815_;
}
}
else
{
return v___x_813_;
}
}
v___jp_820_:
{
uint8_t v___x_821_; uint8_t v___x_822_; 
v___x_821_ = 65;
v___x_822_ = lean_uint8_dec_le(v___x_821_, v___y_810_);
if (v___x_822_ == 0)
{
goto v___jp_811_;
}
else
{
uint8_t v___x_823_; uint8_t v___x_824_; 
v___x_823_ = 90;
v___x_824_ = lean_uint8_dec_le(v___y_810_, v___x_823_);
if (v___x_824_ == 0)
{
goto v___jp_811_;
}
else
{
return v___x_824_;
}
}
}
v___jp_825_:
{
uint8_t v___x_826_; uint8_t v___x_827_; 
v___x_826_ = 97;
v___x_827_ = lean_uint8_dec_le(v___x_826_, v___y_810_);
if (v___x_827_ == 0)
{
goto v___jp_820_;
}
else
{
uint8_t v___x_828_; uint8_t v___x_829_; 
v___x_828_ = 122;
v___x_829_ = lean_uint8_dec_le(v___y_810_, v___x_828_);
if (v___x_829_ == 0)
{
goto v___jp_820_;
}
else
{
return v___x_829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0___boxed(lean_object* v___y_834_){
_start:
{
uint8_t v___y_11612__boxed_835_; uint8_t v_res_836_; lean_object* v_r_837_; 
v___y_11612__boxed_835_ = lean_unbox(v___y_834_);
v_res_836_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0(v___y_11612__boxed_835_);
v_r_837_ = lean_box(v_res_836_);
return v_r_837_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1(uint8_t v___x_838_, uint8_t v_x_839_){
_start:
{
uint8_t v___x_861_; uint8_t v___x_862_; 
v___x_861_ = 48;
v___x_862_ = lean_uint8_dec_le(v___x_861_, v_x_839_);
if (v___x_862_ == 0)
{
goto v___jp_856_;
}
else
{
uint8_t v___x_863_; uint8_t v___x_864_; 
v___x_863_ = 57;
v___x_864_ = lean_uint8_dec_le(v_x_839_, v___x_863_);
if (v___x_864_ == 0)
{
goto v___jp_856_;
}
else
{
return v___x_838_;
}
}
v___jp_840_:
{
uint8_t v___x_841_; uint8_t v___x_842_; 
v___x_841_ = 45;
v___x_842_ = lean_uint8_dec_eq(v_x_839_, v___x_841_);
if (v___x_842_ == 0)
{
uint8_t v___x_843_; uint8_t v___x_844_; 
v___x_843_ = 46;
v___x_844_ = lean_uint8_dec_eq(v_x_839_, v___x_843_);
if (v___x_844_ == 0)
{
uint8_t v___x_845_; uint8_t v___x_846_; 
v___x_845_ = 95;
v___x_846_ = lean_uint8_dec_eq(v_x_839_, v___x_845_);
if (v___x_846_ == 0)
{
uint8_t v___x_847_; uint8_t v___x_848_; 
v___x_847_ = 126;
v___x_848_ = lean_uint8_dec_eq(v_x_839_, v___x_847_);
if (v___x_848_ == 0)
{
uint8_t v___x_849_; uint8_t v___x_850_; 
v___x_849_ = 37;
v___x_850_ = lean_uint8_dec_eq(v_x_839_, v___x_849_);
return v___x_850_;
}
else
{
return v___x_838_;
}
}
else
{
return v___x_838_;
}
}
else
{
return v___x_838_;
}
}
else
{
return v___x_838_;
}
}
v___jp_851_:
{
uint8_t v___x_852_; uint8_t v___x_853_; 
v___x_852_ = 65;
v___x_853_ = lean_uint8_dec_le(v___x_852_, v_x_839_);
if (v___x_853_ == 0)
{
goto v___jp_840_;
}
else
{
uint8_t v___x_854_; uint8_t v___x_855_; 
v___x_854_ = 90;
v___x_855_ = lean_uint8_dec_le(v_x_839_, v___x_854_);
if (v___x_855_ == 0)
{
goto v___jp_840_;
}
else
{
return v___x_838_;
}
}
}
v___jp_856_:
{
uint8_t v___x_857_; uint8_t v___x_858_; 
v___x_857_ = 97;
v___x_858_ = lean_uint8_dec_le(v___x_857_, v_x_839_);
if (v___x_858_ == 0)
{
goto v___jp_851_;
}
else
{
uint8_t v___x_859_; uint8_t v___x_860_; 
v___x_859_ = 122;
v___x_860_ = lean_uint8_dec_le(v_x_839_, v___x_859_);
if (v___x_860_ == 0)
{
goto v___jp_851_;
}
else
{
return v___x_838_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1___boxed(lean_object* v___x_865_, lean_object* v_x_866_){
_start:
{
uint8_t v___x_11661__boxed_867_; uint8_t v_x_boxed_868_; uint8_t v_res_869_; lean_object* v_r_870_; 
v___x_11661__boxed_867_ = lean_unbox(v___x_865_);
v_x_boxed_868_ = lean_unbox(v_x_866_);
v_res_869_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1(v___x_11661__boxed_867_, v_x_boxed_868_);
v_r_870_ = lean_box(v_res_869_);
return v_r_870_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(lean_object* v_fst_871_, lean_object* v___y_872_, lean_object* v___x_873_, lean_object* v_a_874_, uint8_t v_b_875_){
_start:
{
if (!lean_is_scalar(v_a_874_))
{
lean_object* v_currPos_876_; lean_object* v_searcher_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_892_; 
v_currPos_876_ = lean_ctor_get(v_a_874_, 0);
v_searcher_877_ = lean_ctor_get(v_a_874_, 1);
v_isSharedCheck_892_ = !lean_is_exclusive(v_a_874_);
if (v_isSharedCheck_892_ == 0)
{
v___x_879_ = v_a_874_;
v_isShared_880_ = v_isSharedCheck_892_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_searcher_877_);
lean_inc(v_currPos_876_);
lean_dec(v_a_874_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_892_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; uint8_t v___x_882_; uint8_t v_decide_883_; 
v___x_881_ = lean_unsigned_to_nat(0u);
v___x_882_ = lean_nat_dec_eq(v_fst_871_, v___x_881_);
v_decide_883_ = lean_nat_dec_eq(v_searcher_877_, v___x_873_);
if (v_decide_883_ == 0)
{
uint32_t v___x_884_; uint32_t v___x_885_; uint8_t v___x_886_; 
v___x_884_ = 46;
v___x_885_ = lean_string_utf8_get_fast(v___y_872_, v_searcher_877_);
v___x_886_ = lean_uint32_dec_eq(v___x_885_, v___x_884_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_887_ = lean_string_utf8_next_fast(v___y_872_, v_searcher_877_);
lean_dec(v_searcher_877_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v___x_887_);
v___x_889_ = v___x_879_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_currPos_876_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_891_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
v_a_874_ = v___x_889_;
goto _start;
}
}
else
{
lean_del_object(v___x_879_);
lean_dec(v_searcher_877_);
lean_dec(v_currPos_876_);
return v___x_882_;
}
}
else
{
lean_del_object(v___x_879_);
lean_dec(v_searcher_877_);
lean_dec(v_currPos_876_);
return v___x_882_;
}
}
}
else
{
return v_b_875_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg___boxed(lean_object* v_fst_893_, lean_object* v___y_894_, lean_object* v___x_895_, lean_object* v_a_896_, lean_object* v_b_897_){
_start:
{
uint8_t v_b_boxed_898_; uint8_t v_res_899_; lean_object* v_r_900_; 
v_b_boxed_898_ = lean_unbox(v_b_897_);
v_res_899_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(v_fst_893_, v___y_894_, v___x_895_, v_a_896_, v_b_boxed_898_);
lean_dec(v___x_895_);
lean_dec_ref(v___y_894_);
lean_dec(v_fst_893_);
v_r_900_ = lean_box(v_res_899_);
return v_r_900_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(uint8_t v___x_901_, lean_object* v___y_902_, lean_object* v___x_903_, lean_object* v___x_904_, lean_object* v_a_905_, uint8_t v_b_906_){
_start:
{
uint8_t v___y_908_; lean_object* v_it_909_; lean_object* v_startInclusive_910_; lean_object* v_endExclusive_911_; uint8_t v___y_916_; 
if (v___x_901_ == 0)
{
uint8_t v___x_942_; 
v___x_942_ = 1;
v___y_916_ = v___x_942_;
goto v___jp_915_;
}
else
{
uint8_t v___x_943_; 
v___x_943_ = 0;
v___y_916_ = v___x_943_;
goto v___jp_915_;
}
v___jp_907_:
{
lean_object* v___x_912_; uint8_t v___x_913_; 
v___x_912_ = lean_string_utf8_extract_fast(v___y_902_, v_startInclusive_910_, v_endExclusive_911_);
lean_dec(v_endExclusive_911_);
lean_dec(v_startInclusive_910_);
v___x_913_ = l_Std_Http_URI_isValidDomainLabel(v___x_912_);
if (v___x_913_ == 0)
{
lean_dec(v_it_909_);
lean_dec(v___x_904_);
return v___x_913_;
}
else
{
v_a_905_ = v_it_909_;
v_b_906_ = v___y_908_;
goto _start;
}
}
v___jp_915_:
{
if (!lean_is_scalar(v_a_905_))
{
lean_object* v_currPos_917_; lean_object* v_searcher_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_941_; 
v_currPos_917_ = lean_ctor_get(v_a_905_, 0);
v_searcher_918_ = lean_ctor_get(v_a_905_, 1);
v_isSharedCheck_941_ = !lean_is_exclusive(v_a_905_);
if (v_isSharedCheck_941_ == 0)
{
v___x_920_ = v_a_905_;
v_isShared_921_ = v_isSharedCheck_941_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_searcher_918_);
lean_inc(v_currPos_917_);
lean_dec(v_a_905_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_941_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
uint8_t v_decide_922_; 
v_decide_922_ = lean_nat_dec_eq(v_searcher_918_, v___x_904_);
if (v_decide_922_ == 0)
{
uint32_t v___x_923_; uint32_t v___x_924_; uint8_t v___x_925_; 
v___x_923_ = 46;
v___x_924_ = lean_string_utf8_get_fast(v___y_902_, v_searcher_918_);
v___x_925_ = lean_uint32_dec_eq(v___x_924_, v___x_923_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_string_utf8_next_fast(v___y_902_, v_searcher_918_);
lean_dec(v_searcher_918_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_926_);
v___x_928_ = v___x_920_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_currPos_917_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v___x_926_);
v___x_928_ = v_reuseFailAlloc_930_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
v_a_905_ = v___x_928_;
goto _start;
}
}
else
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v_slice_934_; lean_object* v_nextIt_936_; 
v___x_931_ = lean_string_utf8_next_fast(v___y_902_, v_searcher_918_);
v___x_932_ = lean_nat_sub(v___x_931_, v_searcher_918_);
v___x_933_ = lean_nat_add(v_searcher_918_, v___x_932_);
lean_dec(v___x_932_);
v_slice_934_ = l_String_Slice_subslice_x21(v___x_903_, v_currPos_917_, v_searcher_918_);
lean_inc(v___x_933_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_933_);
lean_ctor_set(v___x_920_, 0, v___x_933_);
v_nextIt_936_ = v___x_920_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v___x_933_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v___x_933_);
v_nextIt_936_ = v_reuseFailAlloc_939_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v_startInclusive_937_; lean_object* v_endExclusive_938_; 
v_startInclusive_937_ = lean_ctor_get(v_slice_934_, 0);
lean_inc(v_startInclusive_937_);
v_endExclusive_938_ = lean_ctor_get(v_slice_934_, 1);
lean_inc(v_endExclusive_938_);
lean_dec_ref(v_slice_934_);
v___y_908_ = v___y_916_;
v_it_909_ = v_nextIt_936_;
v_startInclusive_910_ = v_startInclusive_937_;
v_endExclusive_911_ = v_endExclusive_938_;
goto v___jp_907_;
}
}
}
else
{
lean_object* v___x_940_; 
lean_del_object(v___x_920_);
lean_dec(v_searcher_918_);
v___x_940_ = lean_box(1);
lean_inc(v___x_904_);
v___y_908_ = v___y_916_;
v_it_909_ = v___x_940_;
v_startInclusive_910_ = v_currPos_917_;
v_endExclusive_911_ = v___x_904_;
goto v___jp_907_;
}
}
}
else
{
lean_dec(v___x_904_);
return v_b_906_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg___boxed(lean_object* v___x_944_, lean_object* v___y_945_, lean_object* v___x_946_, lean_object* v___x_947_, lean_object* v_a_948_, lean_object* v_b_949_){
_start:
{
uint8_t v___x_11757__boxed_950_; uint8_t v_b_boxed_951_; uint8_t v_res_952_; lean_object* v_r_953_; 
v___x_11757__boxed_950_ = lean_unbox(v___x_944_);
v_b_boxed_951_ = lean_unbox(v_b_949_);
v_res_952_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___x_11757__boxed_950_, v___y_945_, v___x_946_, v___x_947_, v_a_948_, v_b_boxed_951_);
lean_dec_ref(v___x_946_);
lean_dec_ref(v___y_945_);
v_r_953_ = lean_box(v_res_952_);
return v_r_953_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4(lean_object* v_a_954_, lean_object* v_i_955_){
_start:
{
lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_956_ = lean_byte_array_size(v_a_954_);
v___x_957_ = lean_nat_dec_lt(v_i_955_, v___x_956_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; 
lean_dec(v_i_955_);
v___x_958_ = lean_box(0);
return v___x_958_;
}
else
{
uint8_t v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; 
v___x_959_ = lean_byte_array_fget(v_a_954_, v_i_955_);
v___x_960_ = 37;
v___x_961_ = lean_uint8_dec_eq(v___x_959_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_unsigned_to_nat(1u);
v___x_963_ = lean_nat_add(v_i_955_, v___x_962_);
lean_dec(v_i_955_);
v_i_955_ = v___x_963_;
goto _start;
}
else
{
lean_object* v___x_965_; 
v___x_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_965_, 0, v_i_955_);
return v___x_965_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4___boxed(lean_object* v_a_966_, lean_object* v_i_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4(v_a_966_, v_i_967_);
lean_dec_ref(v_a_966_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(lean_object* v_config_979_, lean_object* v_a_980_){
_start:
{
lean_object* v___y_982_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_993_; uint8_t v___y_994_; uint8_t v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1013_; uint8_t v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; uint8_t v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; uint8_t v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; uint32_t v___y_1049_; uint8_t v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; uint8_t v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1090_; uint8_t v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v_val_1099_; lean_object* v_array_1105_; lean_object* v_idx_1106_; lean_object* v___f_1107_; uint8_t v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v_lower_1116_; lean_object* v_upper_1117_; uint8_t v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v_pos_1140_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_array_1105_ = lean_ctor_get(v_a_980_, 0);
v_idx_1106_ = lean_ctor_get(v_a_980_, 1);
v___f_1107_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__5));
v___x_1168_ = lean_byte_array_size(v_array_1105_);
v___x_1169_ = lean_nat_dec_lt(v_idx_1106_, v___x_1168_);
if (v___x_1169_ == 0)
{
v_pos_1140_ = v_a_980_;
goto v___jp_1139_;
}
else
{
uint8_t v___x_1170_; uint8_t v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = lean_byte_array_fget(v_array_1105_, v_idx_1106_);
v___x_1171_ = 91;
v___x_1172_ = lean_uint8_dec_eq(v___x_1170_, v___x_1171_);
if (v___x_1172_ == 0)
{
v_pos_1140_ = v_a_980_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1173_; 
v___x_1173_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6(v_a_980_);
if (lean_ptr_tag(v___x_1173_) == 0)
{
lean_object* v_pos_1174_; lean_object* v_res_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1183_; 
v_pos_1174_ = lean_ctor_get(v___x_1173_, 0);
v_res_1175_ = lean_ctor_get(v___x_1173_, 1);
v_isSharedCheck_1183_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1177_ = v___x_1173_;
v_isShared_1178_ = v_isSharedCheck_1183_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_res_1175_);
lean_inc(v_pos_1174_);
lean_dec(v___x_1173_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1183_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1179_; lean_object* v___x_1181_; 
v___x_1179_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1179_, 0, v_res_1175_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 1, v___x_1179_);
v___x_1181_ = v___x_1177_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_pos_1174_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v___x_1179_);
v___x_1181_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
return v___x_1181_;
}
}
}
else
{
lean_object* v_pos_1184_; lean_object* v_err_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1192_; 
v_pos_1184_ = lean_ctor_get(v___x_1173_, 0);
v_err_1185_ = lean_ctor_get(v___x_1173_, 1);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1187_ = v___x_1173_;
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_err_1185_);
lean_inc(v_pos_1184_);
lean_dec(v___x_1173_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1190_; 
if (v_isShared_1188_ == 0)
{
v___x_1190_ = v___x_1187_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_pos_1184_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_err_1185_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
}
}
}
v___jp_981_:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__1));
v___x_984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_984_, 0, v___y_982_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
return v___x_984_;
}
v___jp_985_:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_988_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__2));
v___x_989_ = lean_string_append(v___x_988_, v___y_986_);
lean_dec_ref(v___y_986_);
v___x_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
v___x_991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_991_, 0, v___y_987_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
return v___x_991_;
}
v___jp_992_:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1000_ = lean_string_utf8_byte_size(v___y_999_);
lean_inc(v___y_997_);
lean_inc_ref(v___y_999_);
v___x_1001_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1001_, 0, v___y_999_);
lean_ctor_set(v___x_1001_, 1, v___y_997_);
lean_ctor_set(v___x_1001_, 2, v___x_1000_);
v___x_1002_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0);
v___x_1003_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___y_995_, v___y_999_, v___x_1001_, v___x_1000_, v___x_1002_, v___y_994_);
lean_dec_ref_known(v___x_1001_, 3);
lean_dec_ref(v___y_999_);
if (v___x_1003_ == 0)
{
lean_dec(v___y_997_);
lean_dec_ref(v___y_993_);
v___y_986_ = v___y_996_;
v___y_987_ = v___y_998_;
goto v___jp_985_;
}
else
{
uint8_t v___x_1004_; 
lean_inc_ref(v___y_993_);
v___x_1004_ = l_Std_Http_URI_endsInNumber(v___y_993_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1005_ = lean_string_length(v___y_993_);
v___x_1006_ = lean_unsigned_to_nat(255u);
v___x_1007_ = lean_nat_dec_le(v___x_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_dec(v___y_997_);
lean_dec_ref(v___y_993_);
v___y_986_ = v___y_996_;
v___y_987_ = v___y_998_;
goto v___jp_985_;
}
else
{
lean_object* v___x_1008_; uint8_t v___x_1009_; 
v___x_1008_ = lean_string_utf8_byte_size(v___y_993_);
v___x_1009_ = lean_nat_dec_eq(v___x_1008_, v___y_997_);
lean_dec(v___y_997_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec_ref(v___y_996_);
v___x_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___y_993_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___y_998_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
return v___x_1011_;
}
else
{
lean_dec_ref(v___y_993_);
v___y_986_ = v___y_996_;
v___y_987_ = v___y_998_;
goto v___jp_985_;
}
}
}
else
{
lean_dec(v___y_997_);
lean_dec_ref(v___y_993_);
v___y_986_ = v___y_996_;
v___y_987_ = v___y_998_;
goto v___jp_985_;
}
}
}
v___jp_1012_:
{
lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = lean_string_utf8_byte_size(v___y_1019_);
v___x_1021_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___closed__0);
v___x_1022_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(v___y_1018_, v___y_1019_, v___x_1020_, v___x_1021_, v___y_1014_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
if (v___x_1022_ == 0)
{
uint8_t v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = 1;
lean_inc_ref(v___y_1013_);
v___x_1024_ = l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg(v___y_1013_);
if (!lean_is_scalar(v___x_1024_))
{
lean_object* v_val_1025_; lean_object* v_str_1026_; lean_object* v_endExclusive_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v_val_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_val_1025_);
lean_dec_ref_known(v___x_1024_, 1);
v_str_1026_ = lean_ctor_get(v_val_1025_, 0);
lean_inc_ref(v_str_1026_);
v_endExclusive_1027_ = lean_ctor_get(v_val_1025_, 2);
lean_inc(v_endExclusive_1027_);
lean_dec(v_val_1025_);
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = lean_string_utf8_extract_fast(v_str_1026_, v___x_1028_, v_endExclusive_1027_);
lean_dec(v_endExclusive_1027_);
lean_dec_ref(v_str_1026_);
v___y_993_ = v___y_1013_;
v___y_994_ = v___x_1023_;
v___y_995_ = v___x_1022_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___x_1029_;
goto v___jp_992_;
}
else
{
lean_inc_ref(v___y_1013_);
v___y_993_ = v___y_1013_;
v___y_994_ = v___x_1023_;
v___y_995_ = v___x_1022_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___y_1013_;
goto v___jp_992_;
}
}
else
{
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1013_);
v___y_986_ = v___y_1015_;
v___y_987_ = v___y_1017_;
goto v___jp_985_;
}
}
v___jp_1030_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
lean_inc(v___y_1033_);
lean_inc_ref(v___y_1032_);
v___x_1036_ = l_String_mapAux___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme_spec__0(v___y_1032_, v___y_1033_);
lean_inc_ref(v___x_1036_);
v___x_1037_ = l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg(v___x_1036_);
if (!lean_is_scalar(v___x_1037_))
{
lean_object* v_val_1038_; lean_object* v_str_1039_; lean_object* v_endExclusive_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v_val_1038_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_val_1038_);
lean_dec_ref_known(v___x_1037_, 1);
v_str_1039_ = lean_ctor_get(v_val_1038_, 0);
lean_inc_ref(v_str_1039_);
v_endExclusive_1040_ = lean_ctor_get(v_val_1038_, 2);
lean_inc(v_endExclusive_1040_);
lean_dec(v_val_1038_);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_string_utf8_extract_fast(v_str_1039_, v___x_1041_, v_endExclusive_1040_);
lean_dec(v_endExclusive_1040_);
lean_dec_ref(v_str_1039_);
v___y_1013_ = v___x_1036_;
v___y_1014_ = v___y_1031_;
v___y_1015_ = v___y_1032_;
v___y_1016_ = v___y_1033_;
v___y_1017_ = v___y_1035_;
v___y_1018_ = v___y_1034_;
v___y_1019_ = v___x_1042_;
goto v___jp_1012_;
}
else
{
lean_inc_ref(v___x_1036_);
v___y_1013_ = v___x_1036_;
v___y_1014_ = v___y_1031_;
v___y_1015_ = v___y_1032_;
v___y_1016_ = v___y_1033_;
v___y_1017_ = v___y_1035_;
v___y_1018_ = v___y_1034_;
v___y_1019_ = v___x_1036_;
goto v___jp_1012_;
}
}
v___jp_1043_:
{
uint32_t v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = 48;
v___x_1051_ = lean_uint32_dec_le(v___x_1050_, v___y_1049_);
if (v___x_1051_ == 0)
{
v___y_1031_ = v___y_1044_;
v___y_1032_ = v___y_1045_;
v___y_1033_ = v___y_1047_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1046_;
goto v___jp_1030_;
}
else
{
uint32_t v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = 57;
v___x_1053_ = lean_uint32_dec_le(v___y_1049_, v___x_1052_);
if (v___x_1053_ == 0)
{
v___y_1031_ = v___y_1044_;
v___y_1032_ = v___y_1045_;
v___y_1033_ = v___y_1047_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1046_;
goto v___jp_1030_;
}
else
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_uv_pton_v4(v___y_1045_);
if (lean_obj_tag(v___x_1054_) == 1)
{
lean_object* v_val_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1063_; 
lean_dec(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1045_);
v_val_1055_ = lean_ctor_get(v___x_1054_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_1054_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1057_ = v___x_1054_;
v_isShared_1058_ = v_isSharedCheck_1063_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_val_1055_);
lean_dec(v___x_1054_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1063_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_val_1055_);
v___x_1060_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___y_1046_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
return v___x_1061_;
}
}
}
else
{
lean_dec(v___x_1054_);
v___y_1031_ = v___y_1044_;
v___y_1032_ = v___y_1045_;
v___y_1033_ = v___y_1047_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1046_;
goto v___jp_1030_;
}
}
}
}
v___jp_1064_:
{
uint8_t v___x_1072_; 
v___x_1072_ = lean_nat_dec_lt(v___y_1066_, v___y_1071_);
lean_dec(v___y_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; uint8_t v_decide_1074_; 
v___x_1073_ = lean_string_utf8_byte_size(v___y_1068_);
v_decide_1074_ = lean_nat_dec_eq(v___y_1069_, v___x_1073_);
if (v_decide_1074_ == 0)
{
uint32_t v___x_1075_; 
v___x_1075_ = lean_string_utf8_get_fast(v___y_1068_, v___y_1069_);
v___y_1044_ = v___y_1065_;
v___y_1045_ = v___y_1068_;
v___y_1046_ = v___y_1067_;
v___y_1047_ = v___y_1069_;
v___y_1048_ = v___y_1070_;
v___y_1049_ = v___x_1075_;
goto v___jp_1043_;
}
else
{
uint32_t v___x_1076_; 
v___x_1076_ = 65;
v___y_1044_ = v___y_1065_;
v___y_1045_ = v___y_1068_;
v___y_1046_ = v___y_1067_;
v___y_1047_ = v___y_1069_;
v___y_1048_ = v___y_1070_;
v___y_1049_ = v___x_1076_;
goto v___jp_1043_;
}
}
else
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
lean_dec(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
v___x_1077_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__3));
v___x_1078_ = l_Nat_reprFast(v___y_1066_);
v___x_1079_ = lean_string_append(v___x_1077_, v___x_1078_);
lean_dec_ref(v___x_1078_);
v___x_1080_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1081_ = lean_string_append(v___x_1079_, v___x_1080_);
v___x_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1081_);
v___x_1083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___y_1067_);
lean_ctor_set(v___x_1083_, 1, v___x_1082_);
return v___x_1083_;
}
}
v___jp_1084_:
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_string_utf8_byte_size(v___y_1088_);
v___y_1065_ = v___y_1085_;
v___y_1066_ = v___y_1086_;
v___y_1067_ = v___y_1087_;
v___y_1068_ = v___y_1088_;
v___y_1069_ = v___y_1089_;
v___y_1070_ = v___y_1090_;
v___y_1071_ = v___x_1091_;
goto v___jp_1064_;
}
v___jp_1092_:
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = lean_string_utf8_byte_size(v_val_1099_);
v___x_1101_ = lean_nat_dec_le(v___y_1096_, v___x_1100_);
if (v___x_1101_ == 0)
{
v___y_1085_ = v___y_1093_;
v___y_1086_ = v___y_1094_;
v___y_1087_ = v___y_1095_;
v___y_1088_ = v_val_1099_;
v___y_1089_ = v___y_1097_;
v___y_1090_ = v___y_1098_;
goto v___jp_1084_;
}
else
{
lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1102_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0));
v___x_1103_ = lean_nat_sub(v___x_1100_, v___y_1096_);
v___x_1104_ = lean_string_memcmp(v_val_1099_, v___x_1102_, v___x_1103_, v___y_1097_, v___y_1096_);
if (v___x_1104_ == 0)
{
lean_dec(v___x_1103_);
v___y_1085_ = v___y_1093_;
v___y_1086_ = v___y_1094_;
v___y_1087_ = v___y_1095_;
v___y_1088_ = v_val_1099_;
v___y_1089_ = v___y_1097_;
v___y_1090_ = v___y_1098_;
goto v___jp_1084_;
}
else
{
v___y_1065_ = v___y_1093_;
v___y_1066_ = v___y_1094_;
v___y_1067_ = v___y_1095_;
v___y_1068_ = v_val_1099_;
v___y_1069_ = v___y_1097_;
v___y_1070_ = v___y_1098_;
v___y_1071_ = v___x_1103_;
goto v___jp_1064_;
}
}
}
v___jp_1108_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = l_ByteArray_toByteSlice(v___y_1110_, v_lower_1116_, v_upper_1117_);
v___x_1119_ = l_ByteSlice_toByteArray(v___x_1118_);
lean_dec_ref(v___x_1118_);
lean_inc(v___y_1114_);
v___x_1120_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4(v___x_1119_, v___y_1114_);
if (!lean_is_scalar(v___x_1120_))
{
lean_object* v___x_1123_; 
lean_dec_ref_known(v___x_1120_, 1);
v___x_1123_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1107_, v___x_1119_);
if (!lean_is_scalar(v___x_1123_))
{
lean_object* v_val_1124_; lean_object* v___x_1125_; 
v_val_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_val_1124_);
lean_dec_ref_known(v___x_1123_, 1);
v___x_1125_ = l_Std_Http_URI_EncodedString_decode___redArg(v_val_1124_);
lean_dec(v_val_1124_);
if (lean_obj_tag(v___x_1125_) == 1)
{
lean_object* v_val_1126_; 
v_val_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_val_1126_);
lean_dec_ref_known(v___x_1125_, 1);
v___y_1093_ = v___y_1109_;
v___y_1094_ = v___y_1111_;
v___y_1095_ = v___y_1112_;
v___y_1096_ = v___y_1113_;
v___y_1097_ = v___y_1114_;
v___y_1098_ = v___y_1115_;
v_val_1099_ = v_val_1126_;
goto v___jp_1092_;
}
else
{
lean_dec(v___x_1125_);
lean_dec(v___y_1115_);
lean_dec(v___y_1114_);
v___y_982_ = v___y_1112_;
goto v___jp_981_;
}
}
else
{
lean_dec(v___y_1115_);
lean_dec(v___y_1114_);
v___y_982_ = v___y_1112_;
goto v___jp_981_;
}
}
else
{
uint8_t v___x_1121_; 
v___x_1121_ = lean_string_validate_utf8(v___x_1119_);
if (v___x_1121_ == 0)
{
lean_dec_ref(v___x_1119_);
lean_dec(v___y_1115_);
lean_dec(v___y_1114_);
v___y_982_ = v___y_1112_;
goto v___jp_981_;
}
else
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_string_from_utf8_unchecked(v___x_1119_);
v___y_1093_ = v___y_1109_;
v___y_1094_ = v___y_1111_;
v___y_1095_ = v___y_1112_;
v___y_1096_ = v___y_1113_;
v___y_1097_ = v___y_1114_;
v___y_1098_ = v___y_1115_;
v_val_1099_ = v___x_1122_;
goto v___jp_1092_;
}
}
}
v___jp_1127_:
{
uint8_t v___x_1138_; 
v___x_1138_ = lean_nat_dec_le(v___y_1136_, v___y_1134_);
if (v___x_1138_ == 0)
{
lean_dec(v___y_1136_);
v___y_1109_ = v___y_1128_;
v___y_1110_ = v___y_1129_;
v___y_1111_ = v___y_1130_;
v___y_1112_ = v___y_1131_;
v___y_1113_ = v___y_1133_;
v___y_1114_ = v___y_1132_;
v___y_1115_ = v___y_1135_;
v_lower_1116_ = v___y_1137_;
v_upper_1117_ = v___y_1134_;
goto v___jp_1108_;
}
else
{
lean_dec(v___y_1134_);
v___y_1109_ = v___y_1128_;
v___y_1110_ = v___y_1129_;
v___y_1111_ = v___y_1130_;
v___y_1112_ = v___y_1131_;
v___y_1113_ = v___y_1133_;
v___y_1114_ = v___y_1132_;
v___y_1115_ = v___y_1135_;
v_lower_1116_ = v___y_1137_;
v_upper_1117_ = v___y_1136_;
goto v___jp_1108_;
}
}
v___jp_1139_:
{
lean_object* v_maxHostLength_1141_; uint8_t v___x_1142_; lean_object* v___f_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v_snd_1150_; lean_object* v_fst_1151_; lean_object* v_fst_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1166_; 
v_maxHostLength_1141_ = lean_ctor_get(v_config_979_, 1);
v___x_1142_ = 1;
v___f_1143_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__6));
v___x_1144_ = lean_unsigned_to_nat(3u);
v___x_1145_ = lean_unsigned_to_nat(1u);
v___x_1146_ = lean_nat_add(v_maxHostLength_1141_, v___x_1145_);
v___x_1147_ = lean_nat_mul(v___x_1144_, v___x_1146_);
lean_dec(v___x_1146_);
v___x_1148_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pos_1140_);
v___x_1149_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_1143_, v___x_1147_, v___x_1148_, v_pos_1140_);
lean_dec(v___x_1147_);
v_snd_1150_ = lean_ctor_get(v___x_1149_, 1);
lean_inc(v_snd_1150_);
v_fst_1151_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_fst_1151_);
lean_dec_ref(v___x_1149_);
v_fst_1152_ = lean_ctor_get(v_snd_1150_, 0);
v_isSharedCheck_1166_ = !lean_is_exclusive(v_snd_1150_);
if (v_isSharedCheck_1166_ == 0)
{
lean_object* v_unused_1167_; 
v_unused_1167_ = lean_ctor_get(v_snd_1150_, 1);
lean_dec(v_unused_1167_);
v___x_1154_ = v_snd_1150_;
v_isShared_1155_ = v_isSharedCheck_1166_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_fst_1152_);
lean_dec(v_snd_1150_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1166_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
uint8_t v___x_1156_; 
v___x_1156_ = lean_nat_dec_eq(v_fst_1151_, v___x_1148_);
if (v___x_1156_ == 0)
{
lean_object* v_array_1157_; lean_object* v_idx_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; 
lean_del_object(v___x_1154_);
v_array_1157_ = lean_ctor_get(v_pos_1140_, 0);
lean_inc_ref(v_array_1157_);
v_idx_1158_ = lean_ctor_get(v_pos_1140_, 1);
lean_inc(v_idx_1158_);
lean_dec_ref(v_pos_1140_);
v___x_1159_ = lean_nat_add(v_idx_1158_, v_fst_1151_);
v___x_1160_ = lean_byte_array_size(v_array_1157_);
v___x_1161_ = lean_nat_dec_le(v_idx_1158_, v___x_1148_);
if (v___x_1161_ == 0)
{
v___y_1128_ = v___x_1142_;
v___y_1129_ = v_array_1157_;
v___y_1130_ = v_maxHostLength_1141_;
v___y_1131_ = v_fst_1152_;
v___y_1132_ = v___x_1148_;
v___y_1133_ = v___x_1145_;
v___y_1134_ = v___x_1160_;
v___y_1135_ = v_fst_1151_;
v___y_1136_ = v___x_1159_;
v___y_1137_ = v_idx_1158_;
goto v___jp_1127_;
}
else
{
lean_dec(v_idx_1158_);
v___y_1128_ = v___x_1142_;
v___y_1129_ = v_array_1157_;
v___y_1130_ = v_maxHostLength_1141_;
v___y_1131_ = v_fst_1152_;
v___y_1132_ = v___x_1148_;
v___y_1133_ = v___x_1145_;
v___y_1134_ = v___x_1160_;
v___y_1135_ = v_fst_1151_;
v___y_1136_ = v___x_1159_;
v___y_1137_ = v___x_1148_;
goto v___jp_1127_;
}
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1164_; 
lean_dec(v_fst_1152_);
lean_dec(v_fst_1151_);
v___x_1162_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7));
if (v_isShared_1155_ == 0)
{
lean_ctor_set_tag(v___x_1154_, 1);
lean_ctor_set(v___x_1154_, 1, v___x_1162_);
lean_ctor_set(v___x_1154_, 0, v_pos_1140_);
v___x_1164_ = v___x_1154_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_pos_1140_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v___x_1162_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___boxed(lean_object* v_config_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_1193_, v_a_1194_);
lean_dec_ref(v_config_1193_);
return v_res_1195_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1(lean_object* v_fst_1196_, lean_object* v___y_1197_, lean_object* v___x_1198_, lean_object* v___x_1199_, lean_object* v_inst_1200_, lean_object* v_R_1201_, lean_object* v_a_1202_, uint8_t v_b_1203_, lean_object* v_c_1204_){
_start:
{
uint8_t v___x_1205_; 
v___x_1205_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(v_fst_1196_, v___y_1197_, v___x_1199_, v_a_1202_, v_b_1203_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___boxed(lean_object* v_fst_1206_, lean_object* v___y_1207_, lean_object* v___x_1208_, lean_object* v___x_1209_, lean_object* v_inst_1210_, lean_object* v_R_1211_, lean_object* v_a_1212_, lean_object* v_b_1213_, lean_object* v_c_1214_){
_start:
{
uint8_t v_b_boxed_1215_; uint8_t v_res_1216_; lean_object* v_r_1217_; 
v_b_boxed_1215_ = lean_unbox(v_b_1213_);
v_res_1216_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1(v_fst_1206_, v___y_1207_, v___x_1208_, v___x_1209_, v_inst_1210_, v_R_1211_, v_a_1212_, v_b_boxed_1215_, v_c_1214_);
lean_dec(v___x_1209_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v_fst_1206_);
v_r_1217_ = lean_box(v_res_1216_);
return v_r_1217_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2(uint8_t v___x_1218_, lean_object* v___y_1219_, lean_object* v___x_1220_, lean_object* v___x_1221_, lean_object* v_inst_1222_, lean_object* v_R_1223_, lean_object* v_a_1224_, uint8_t v_b_1225_, lean_object* v_c_1226_){
_start:
{
uint8_t v___x_1227_; 
v___x_1227_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___x_1218_, v___y_1219_, v___x_1220_, v___x_1221_, v_a_1224_, v_b_1225_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___boxed(lean_object* v___x_1228_, lean_object* v___y_1229_, lean_object* v___x_1230_, lean_object* v___x_1231_, lean_object* v_inst_1232_, lean_object* v_R_1233_, lean_object* v_a_1234_, lean_object* v_b_1235_, lean_object* v_c_1236_){
_start:
{
uint8_t v___x_12316__boxed_1237_; uint8_t v_b_boxed_1238_; uint8_t v_res_1239_; lean_object* v_r_1240_; 
v___x_12316__boxed_1237_ = lean_unbox(v___x_1228_);
v_b_boxed_1238_ = lean_unbox(v_b_1235_);
v_res_1239_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2(v___x_12316__boxed_1237_, v___y_1229_, v___x_1230_, v___x_1231_, v_inst_1232_, v_R_1233_, v_a_1234_, v_b_boxed_1238_, v_c_1236_);
lean_dec_ref(v___x_1230_);
lean_dec_ref(v___y_1229_);
v_r_1240_ = lean_box(v_res_1239_);
return v_r_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(lean_object* v_config_1250_, lean_object* v_a_1251_){
_start:
{
lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v_port_1255_; lean_object* v___y_1256_; lean_object* v___y_1260_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1269_; lean_object* v___y_1270_; uint8_t v_val_1271_; lean_object* v___y_1272_; lean_object* v___y_1280_; uint8_t v___y_1281_; lean_object* v___y_1282_; lean_object* v_pos_1283_; lean_object* v_array_1284_; lean_object* v_idx_1285_; lean_object* v_res_1286_; lean_object* v___y_1291_; lean_object* v___y_1292_; uint8_t v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v_pos_1301_; lean_object* v_pos_1304_; lean_object* v_res_1305_; lean_object* v_err_1370_; lean_object* v___x_1375_; 
lean_inc_ref(v_a_1251_);
v___x_1375_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo(v_config_1250_, v_a_1251_);
if (lean_ptr_tag(v___x_1375_) == 0)
{
lean_object* v_pos_1376_; lean_object* v_res_1377_; lean_object* v_array_1378_; lean_object* v_idx_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1396_; 
v_pos_1376_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_pos_1376_);
v_res_1377_ = lean_ctor_get(v___x_1375_, 1);
lean_inc(v_res_1377_);
lean_dec_ref_known(v___x_1375_, 2);
v_array_1378_ = lean_ctor_get(v_pos_1376_, 0);
v_idx_1379_ = lean_ctor_get(v_pos_1376_, 1);
v_isSharedCheck_1396_ = !lean_is_exclusive(v_pos_1376_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1381_ = v_pos_1376_;
v_isShared_1382_ = v_isSharedCheck_1396_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_idx_1379_);
lean_inc(v_array_1378_);
lean_dec(v_pos_1376_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1396_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = lean_byte_array_size(v_array_1378_);
v___x_1384_ = lean_nat_dec_lt(v_idx_1379_, v___x_1383_);
if (v___x_1384_ == 0)
{
lean_object* v___x_1385_; 
lean_del_object(v___x_1381_);
lean_dec(v_idx_1379_);
lean_dec_ref(v_array_1378_);
lean_dec(v_res_1377_);
v___x_1385_ = lean_box(0);
v_err_1370_ = v___x_1385_;
goto v___jp_1369_;
}
else
{
uint8_t v___x_1386_; uint8_t v_got_1387_; uint8_t v___x_1388_; 
v___x_1386_ = 64;
v_got_1387_ = lean_byte_array_fget(v_array_1378_, v_idx_1379_);
v___x_1388_ = lean_uint8_dec_eq(v_got_1387_, v___x_1386_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; 
lean_del_object(v___x_1381_);
lean_dec(v_idx_1379_);
lean_dec_ref(v_array_1378_);
lean_dec(v_res_1377_);
v___x_1389_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__5));
v_err_1370_ = v___x_1389_;
goto v___jp_1369_;
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1393_; 
lean_dec_ref(v_a_1251_);
v___x_1390_ = lean_unsigned_to_nat(1u);
v___x_1391_ = lean_nat_add(v_idx_1379_, v___x_1390_);
lean_dec(v_idx_1379_);
if (v_isShared_1382_ == 0)
{
lean_ctor_set(v___x_1381_, 1, v___x_1391_);
v___x_1393_ = v___x_1381_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_array_1378_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v___x_1391_);
v___x_1393_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1394_, 0, v_res_1377_);
v_pos_1304_ = v___x_1393_;
v_res_1305_ = v___x_1394_;
goto v___jp_1303_;
}
}
}
}
}
else
{
lean_object* v_err_1397_; 
v_err_1397_ = lean_ctor_get(v___x_1375_, 1);
lean_inc(v_err_1397_);
lean_dec_ref_known(v___x_1375_, 2);
v_err_1370_ = v_err_1397_;
goto v___jp_1369_;
}
v___jp_1252_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1257_, 0, v___y_1254_);
lean_ctor_set(v___x_1257_, 1, v___y_1253_);
lean_ctor_set(v___x_1257_, 2, v_port_1255_);
v___x_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___y_1256_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
return v___x_1258_;
}
v___jp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__1));
v___x_1262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___y_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
return v___x_1262_;
}
v___jp_1263_:
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_box(1);
v___y_1253_ = v___y_1264_;
v___y_1254_ = v___y_1266_;
v_port_1255_ = v___x_1267_;
v___y_1256_ = v___y_1265_;
goto v___jp_1252_;
}
v___jp_1268_:
{
uint8_t v___x_1273_; uint8_t v___x_1274_; 
v___x_1273_ = 47;
v___x_1274_ = lean_uint8_dec_eq(v_val_1271_, v___x_1273_);
if (v___x_1274_ == 0)
{
uint8_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = 63;
v___x_1276_ = lean_uint8_dec_eq(v_val_1271_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = 35;
v___x_1278_ = lean_uint8_dec_eq(v_val_1271_, v___x_1277_);
if (v___x_1278_ == 0)
{
lean_dec(v___y_1272_);
lean_dec(v___y_1269_);
v___y_1260_ = v___y_1270_;
goto v___jp_1259_;
}
else
{
v___y_1264_ = v___y_1269_;
v___y_1265_ = v___y_1270_;
v___y_1266_ = v___y_1272_;
goto v___jp_1263_;
}
}
else
{
v___y_1264_ = v___y_1269_;
v___y_1265_ = v___y_1270_;
v___y_1266_ = v___y_1272_;
goto v___jp_1263_;
}
}
else
{
v___y_1264_ = v___y_1269_;
v___y_1265_ = v___y_1270_;
v___y_1266_ = v___y_1272_;
goto v___jp_1263_;
}
}
v___jp_1279_:
{
lean_object* v___x_1287_; uint8_t v___x_1288_; 
v___x_1287_ = lean_byte_array_size(v_array_1284_);
v___x_1288_ = lean_nat_dec_lt(v_idx_1285_, v___x_1287_);
if (v___x_1288_ == 0)
{
lean_dec(v_idx_1285_);
lean_dec_ref(v_array_1284_);
if (v___y_1281_ == 0)
{
lean_dec(v___y_1282_);
lean_dec(v___y_1280_);
v___y_1260_ = v_pos_1283_;
goto v___jp_1259_;
}
else
{
v___y_1264_ = v___y_1280_;
v___y_1265_ = v_pos_1283_;
v___y_1266_ = v___y_1282_;
goto v___jp_1263_;
}
}
else
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_byte_array_fget(v_array_1284_, v_idx_1285_);
lean_dec(v_idx_1285_);
lean_dec_ref(v_array_1284_);
v___y_1269_ = v___y_1280_;
v___y_1270_ = v_pos_1283_;
v_val_1271_ = v___x_1289_;
v___y_1272_ = v___y_1282_;
goto v___jp_1268_;
}
}
v___jp_1290_:
{
lean_object* v___x_1297_; 
v___x_1297_ = lean_box(0);
v___y_1280_ = v___y_1291_;
v___y_1281_ = v___y_1293_;
v___y_1282_ = v___y_1294_;
v_pos_1283_ = v___y_1296_;
v_array_1284_ = v___y_1292_;
v_idx_1285_ = v___y_1295_;
v_res_1286_ = v___x_1297_;
goto v___jp_1279_;
}
v___jp_1298_:
{
lean_object* v___x_1302_; 
v___x_1302_ = lean_box(0);
v___y_1253_ = v___y_1299_;
v___y_1254_ = v___y_1300_;
v_port_1255_ = v___x_1302_;
v___y_1256_ = v_pos_1301_;
goto v___jp_1252_;
}
v___jp_1303_:
{
lean_object* v___x_1306_; 
v___x_1306_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_1250_, v_pos_1304_);
if (lean_ptr_tag(v___x_1306_) == 0)
{
lean_object* v_pos_1307_; lean_object* v_res_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1359_; 
v_pos_1307_ = lean_ctor_get(v___x_1306_, 0);
v_res_1308_ = lean_ctor_get(v___x_1306_, 1);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1310_ = v___x_1306_;
v_isShared_1311_ = v_isSharedCheck_1359_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_res_1308_);
lean_inc(v_pos_1307_);
lean_dec(v___x_1306_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1359_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_array_1312_; lean_object* v_idx_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v_array_1312_ = lean_ctor_get(v_pos_1307_, 0);
v_idx_1313_ = lean_ctor_get(v_pos_1307_, 1);
v___x_1314_ = lean_byte_array_size(v_array_1312_);
v___x_1315_ = lean_nat_dec_lt(v_idx_1313_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_del_object(v___x_1310_);
v___y_1299_ = v_res_1308_;
v___y_1300_ = v_res_1305_;
v_pos_1301_ = v_pos_1307_;
goto v___jp_1298_;
}
else
{
uint8_t v___x_1316_; uint8_t v___x_1317_; uint8_t v___x_1318_; 
v___x_1316_ = lean_byte_array_fget(v_array_1312_, v_idx_1313_);
v___x_1317_ = 58;
v___x_1318_ = lean_uint8_dec_eq(v___x_1316_, v___x_1317_);
if (v___x_1318_ == 0)
{
lean_del_object(v___x_1310_);
v___y_1299_ = v_res_1308_;
v___y_1300_ = v_res_1305_;
v_pos_1301_ = v_pos_1307_;
goto v___jp_1298_;
}
else
{
if (v___x_1315_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1321_; 
lean_dec(v_res_1308_);
lean_dec(v_res_1305_);
v___x_1319_ = lean_box(0);
if (v_isShared_1311_ == 0)
{
lean_ctor_set_tag(v___x_1310_, 1);
lean_ctor_set(v___x_1310_, 1, v___x_1319_);
v___x_1321_ = v___x_1310_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v_pos_1307_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v___x_1319_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
else
{
if (v___x_1318_ == 0)
{
lean_object* v___x_1323_; lean_object* v___x_1325_; 
lean_dec(v_res_1308_);
lean_dec(v_res_1305_);
v___x_1323_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_1311_ == 0)
{
lean_ctor_set_tag(v___x_1310_, 1);
lean_ctor_set(v___x_1310_, 1, v___x_1323_);
v___x_1325_ = v___x_1310_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_pos_1307_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v___x_1323_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
return v___x_1325_;
}
}
else
{
lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1356_; 
lean_inc(v_idx_1313_);
lean_inc_ref(v_array_1312_);
lean_del_object(v___x_1310_);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_pos_1307_);
if (v_isSharedCheck_1356_ == 0)
{
lean_object* v_unused_1357_; lean_object* v_unused_1358_; 
v_unused_1357_ = lean_ctor_get(v_pos_1307_, 1);
lean_dec(v_unused_1357_);
v_unused_1358_ = lean_ctor_get(v_pos_1307_, 0);
lean_dec(v_unused_1358_);
v___x_1328_ = v_pos_1307_;
v_isShared_1329_ = v_isSharedCheck_1356_;
goto v_resetjp_1327_;
}
else
{
lean_dec(v_pos_1307_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1356_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1333_; 
v___x_1330_ = lean_unsigned_to_nat(1u);
v___x_1331_ = lean_nat_add(v_idx_1313_, v___x_1330_);
lean_dec(v_idx_1313_);
lean_inc(v___x_1331_);
lean_inc_ref(v_array_1312_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 1, v___x_1331_);
v___x_1333_ = v___x_1328_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_array_1312_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___x_1331_);
v___x_1333_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
uint8_t v___x_1334_; 
v___x_1334_ = lean_nat_dec_lt(v___x_1331_, v___x_1314_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_box(0);
v___y_1280_ = v_res_1308_;
v___y_1281_ = v___x_1318_;
v___y_1282_ = v_res_1305_;
v_pos_1283_ = v___x_1333_;
v_array_1284_ = v_array_1312_;
v_idx_1285_ = v___x_1331_;
v_res_1286_ = v___x_1335_;
goto v___jp_1279_;
}
else
{
uint8_t v___x_1336_; uint8_t v___x_1337_; uint8_t v___x_1338_; 
v___x_1336_ = lean_byte_array_fget(v_array_1312_, v___x_1331_);
v___x_1337_ = 48;
v___x_1338_ = lean_uint8_dec_le(v___x_1337_, v___x_1336_);
if (v___x_1338_ == 0)
{
v___y_1291_ = v_res_1308_;
v___y_1292_ = v_array_1312_;
v___y_1293_ = v___x_1318_;
v___y_1294_ = v_res_1305_;
v___y_1295_ = v___x_1331_;
v___y_1296_ = v___x_1333_;
goto v___jp_1290_;
}
else
{
uint8_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = 57;
v___x_1340_ = lean_uint8_dec_le(v___x_1336_, v___x_1339_);
if (v___x_1340_ == 0)
{
v___y_1291_ = v_res_1308_;
v___y_1292_ = v_array_1312_;
v___y_1293_ = v___x_1318_;
v___y_1294_ = v_res_1305_;
v___y_1295_ = v___x_1331_;
v___y_1296_ = v___x_1333_;
goto v___jp_1290_;
}
else
{
lean_object* v___x_1341_; 
lean_dec(v___x_1331_);
lean_dec_ref(v_array_1312_);
v___x_1341_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_1333_);
if (lean_ptr_tag(v___x_1341_) == 0)
{
lean_object* v_pos_1342_; lean_object* v_res_1343_; lean_object* v___x_1344_; uint16_t v___x_1345_; 
v_pos_1342_ = lean_ctor_get(v___x_1341_, 0);
lean_inc(v_pos_1342_);
v_res_1343_ = lean_ctor_get(v___x_1341_, 1);
lean_inc(v_res_1343_);
lean_dec_ref_known(v___x_1341_, 2);
v___x_1344_ = lean_alloc_ctor(2, 0, 2);
v___x_1345_ = lean_unbox(v_res_1343_);
lean_dec(v_res_1343_);
lean_ctor_set_uint16(v___x_1344_, 0, v___x_1345_);
v___y_1253_ = v_res_1308_;
v___y_1254_ = v_res_1305_;
v_port_1255_ = v___x_1344_;
v___y_1256_ = v_pos_1342_;
goto v___jp_1252_;
}
else
{
lean_object* v_pos_1346_; lean_object* v_err_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec(v_res_1308_);
lean_dec(v_res_1305_);
v_pos_1346_ = lean_ctor_get(v___x_1341_, 0);
v_err_1347_ = lean_ctor_get(v___x_1341_, 1);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1341_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1341_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_err_1347_);
lean_inc(v_pos_1346_);
lean_dec(v___x_1341_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_pos_1346_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_err_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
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
}
}
}
else
{
lean_object* v_pos_1360_; lean_object* v_err_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1368_; 
lean_dec(v_res_1305_);
v_pos_1360_ = lean_ctor_get(v___x_1306_, 0);
v_err_1361_ = lean_ctor_get(v___x_1306_, 1);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1363_ = v___x_1306_;
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_err_1361_);
lean_inc(v_pos_1360_);
lean_dec(v___x_1306_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1368_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_pos_1360_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v_err_1361_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
}
}
v___jp_1369_:
{
lean_object* v_idx_1371_; uint8_t v___x_1372_; 
v_idx_1371_ = lean_ctor_get(v_a_1251_, 1);
v___x_1372_ = lean_nat_dec_eq(v_idx_1371_, v_idx_1371_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1373_, 0, v_a_1251_);
lean_ctor_set(v___x_1373_, 1, v_err_1370_);
return v___x_1373_;
}
else
{
lean_object* v___x_1374_; 
lean_dec(v_err_1370_);
v___x_1374_ = lean_box(0);
v_pos_1304_ = v_a_1251_;
v_res_1305_ = v___x_1374_;
goto v___jp_1303_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___boxed(lean_object* v_config_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(v_config_1398_, v_a_1399_);
lean_dec_ref(v_config_1398_);
return v_res_1400_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0(uint8_t v_c_1401_){
_start:
{
uint8_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1449_ = 48;
v___x_1450_ = lean_uint8_dec_le(v___x_1449_, v_c_1401_);
if (v___x_1450_ == 0)
{
goto v___jp_1444_;
}
else
{
uint8_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = 57;
v___x_1452_ = lean_uint8_dec_le(v_c_1401_, v___x_1451_);
if (v___x_1452_ == 0)
{
goto v___jp_1444_;
}
else
{
return v___x_1452_;
}
}
v___jp_1402_:
{
uint8_t v___x_1403_; uint8_t v___x_1404_; 
v___x_1403_ = 45;
v___x_1404_ = lean_uint8_dec_eq(v_c_1401_, v___x_1403_);
if (v___x_1404_ == 0)
{
uint8_t v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = 46;
v___x_1406_ = lean_uint8_dec_eq(v_c_1401_, v___x_1405_);
if (v___x_1406_ == 0)
{
uint8_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1407_ = 95;
v___x_1408_ = lean_uint8_dec_eq(v_c_1401_, v___x_1407_);
if (v___x_1408_ == 0)
{
uint8_t v___x_1409_; uint8_t v___x_1410_; 
v___x_1409_ = 126;
v___x_1410_ = lean_uint8_dec_eq(v_c_1401_, v___x_1409_);
if (v___x_1410_ == 0)
{
uint8_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1411_ = 33;
v___x_1412_ = lean_uint8_dec_eq(v_c_1401_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1413_ = 36;
v___x_1414_ = lean_uint8_dec_eq(v_c_1401_, v___x_1413_);
if (v___x_1414_ == 0)
{
uint8_t v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = 38;
v___x_1416_ = lean_uint8_dec_eq(v_c_1401_, v___x_1415_);
if (v___x_1416_ == 0)
{
uint8_t v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = 39;
v___x_1418_ = lean_uint8_dec_eq(v_c_1401_, v___x_1417_);
if (v___x_1418_ == 0)
{
uint8_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = 40;
v___x_1420_ = lean_uint8_dec_eq(v_c_1401_, v___x_1419_);
if (v___x_1420_ == 0)
{
uint8_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = 41;
v___x_1422_ = lean_uint8_dec_eq(v_c_1401_, v___x_1421_);
if (v___x_1422_ == 0)
{
uint8_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = 42;
v___x_1424_ = lean_uint8_dec_eq(v_c_1401_, v___x_1423_);
if (v___x_1424_ == 0)
{
uint8_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1425_ = 43;
v___x_1426_ = lean_uint8_dec_eq(v_c_1401_, v___x_1425_);
if (v___x_1426_ == 0)
{
uint8_t v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = 44;
v___x_1428_ = lean_uint8_dec_eq(v_c_1401_, v___x_1427_);
if (v___x_1428_ == 0)
{
uint8_t v___x_1429_; uint8_t v___x_1430_; 
v___x_1429_ = 59;
v___x_1430_ = lean_uint8_dec_eq(v_c_1401_, v___x_1429_);
if (v___x_1430_ == 0)
{
uint8_t v___x_1431_; uint8_t v___x_1432_; 
v___x_1431_ = 61;
v___x_1432_ = lean_uint8_dec_eq(v_c_1401_, v___x_1431_);
if (v___x_1432_ == 0)
{
uint8_t v___x_1433_; uint8_t v___x_1434_; 
v___x_1433_ = 58;
v___x_1434_ = lean_uint8_dec_eq(v_c_1401_, v___x_1433_);
if (v___x_1434_ == 0)
{
uint8_t v___x_1435_; uint8_t v___x_1436_; 
v___x_1435_ = 64;
v___x_1436_ = lean_uint8_dec_eq(v_c_1401_, v___x_1435_);
if (v___x_1436_ == 0)
{
uint8_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1437_ = 37;
v___x_1438_ = lean_uint8_dec_eq(v_c_1401_, v___x_1437_);
return v___x_1438_;
}
else
{
return v___x_1436_;
}
}
else
{
return v___x_1434_;
}
}
else
{
return v___x_1432_;
}
}
else
{
return v___x_1430_;
}
}
else
{
return v___x_1428_;
}
}
else
{
return v___x_1426_;
}
}
else
{
return v___x_1424_;
}
}
else
{
return v___x_1422_;
}
}
else
{
return v___x_1420_;
}
}
else
{
return v___x_1418_;
}
}
else
{
return v___x_1416_;
}
}
else
{
return v___x_1414_;
}
}
else
{
return v___x_1412_;
}
}
else
{
return v___x_1410_;
}
}
else
{
return v___x_1408_;
}
}
else
{
return v___x_1406_;
}
}
else
{
return v___x_1404_;
}
}
v___jp_1439_:
{
uint8_t v___x_1440_; uint8_t v___x_1441_; 
v___x_1440_ = 65;
v___x_1441_ = lean_uint8_dec_le(v___x_1440_, v_c_1401_);
if (v___x_1441_ == 0)
{
goto v___jp_1402_;
}
else
{
uint8_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1442_ = 90;
v___x_1443_ = lean_uint8_dec_le(v_c_1401_, v___x_1442_);
if (v___x_1443_ == 0)
{
goto v___jp_1402_;
}
else
{
return v___x_1443_;
}
}
}
v___jp_1444_:
{
uint8_t v___x_1445_; uint8_t v___x_1446_; 
v___x_1445_ = 97;
v___x_1446_ = lean_uint8_dec_le(v___x_1445_, v_c_1401_);
if (v___x_1446_ == 0)
{
goto v___jp_1439_;
}
else
{
uint8_t v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = 122;
v___x_1448_ = lean_uint8_dec_le(v_c_1401_, v___x_1447_);
if (v___x_1448_ == 0)
{
goto v___jp_1439_;
}
else
{
return v___x_1448_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0___boxed(lean_object* v_c_1453_){
_start:
{
uint8_t v_c_boxed_1454_; uint8_t v_res_1455_; lean_object* v_r_1456_; 
v_c_boxed_1454_ = lean_unbox(v_c_1453_);
v_res_1455_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0(v_c_boxed_1454_);
v_r_1456_ = lean_box(v_res_1455_);
return v_r_1456_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(lean_object* v_config_1458_, lean_object* v_a_1459_){
_start:
{
lean_object* v_maxSegmentLength_1460_; lean_object* v___f_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v_snd_1464_; lean_object* v_fst_1465_; lean_object* v_fst_1466_; lean_object* v_array_1467_; lean_object* v_idx_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1485_; 
v_maxSegmentLength_1460_ = lean_ctor_get(v_config_1458_, 3);
v___f_1461_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___closed__0));
v___x_1462_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_1459_);
v___x_1463_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_1461_, v_maxSegmentLength_1460_, v___x_1462_, v_a_1459_);
v_snd_1464_ = lean_ctor_get(v___x_1463_, 1);
lean_inc(v_snd_1464_);
v_fst_1465_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_fst_1465_);
lean_dec_ref(v___x_1463_);
v_fst_1466_ = lean_ctor_get(v_snd_1464_, 0);
lean_inc(v_fst_1466_);
lean_dec(v_snd_1464_);
v_array_1467_ = lean_ctor_get(v_a_1459_, 0);
v_idx_1468_ = lean_ctor_get(v_a_1459_, 1);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_a_1459_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1470_ = v_a_1459_;
v_isShared_1471_ = v_isSharedCheck_1485_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_idx_1468_);
lean_inc(v_array_1467_);
lean_dec(v_a_1459_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1485_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v_lower_1473_; lean_object* v_upper_1474_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___y_1482_; uint8_t v___x_1484_; 
v___x_1479_ = lean_nat_add(v_idx_1468_, v_fst_1465_);
lean_dec(v_fst_1465_);
v___x_1480_ = lean_byte_array_size(v_array_1467_);
v___x_1484_ = lean_nat_dec_le(v_idx_1468_, v___x_1462_);
if (v___x_1484_ == 0)
{
v___y_1482_ = v_idx_1468_;
goto v___jp_1481_;
}
else
{
lean_dec(v_idx_1468_);
v___y_1482_ = v___x_1462_;
goto v___jp_1481_;
}
v___jp_1472_:
{
lean_object* v___x_1475_; lean_object* v___x_1477_; 
v___x_1475_ = l_ByteArray_toByteSlice(v_array_1467_, v_lower_1473_, v_upper_1474_);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v___x_1475_);
lean_ctor_set(v___x_1470_, 0, v_fst_1466_);
v___x_1477_ = v___x_1470_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_fst_1466_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v___x_1475_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
v___jp_1481_:
{
uint8_t v___x_1483_; 
v___x_1483_ = lean_nat_dec_le(v___x_1479_, v___x_1480_);
if (v___x_1483_ == 0)
{
lean_dec(v___x_1479_);
v_lower_1473_ = v___y_1482_;
v_upper_1474_ = v___x_1480_;
goto v___jp_1472_;
}
else
{
v_lower_1473_ = v___y_1482_;
v_upper_1474_ = v___x_1479_;
goto v___jp_1472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___boxed(lean_object* v_config_1486_, lean_object* v_a_1487_){
_start:
{
lean_object* v_res_1488_; 
v_res_1488_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1486_, v_a_1487_);
lean_dec_ref(v_config_1486_);
return v_res_1488_;
}
}
LEAN_EXPORT uint8_t l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(uint8_t v_c_1489_){
_start:
{
uint8_t v___x_1490_; uint8_t v___x_1491_; 
v___x_1490_ = 63;
v___x_1491_ = lean_uint8_dec_eq(v_c_1489_, v___x_1490_);
if (v___x_1491_ == 0)
{
uint8_t v___x_1492_; uint8_t v___x_1493_; 
v___x_1492_ = 35;
v___x_1493_ = lean_uint8_dec_eq(v_c_1489_, v___x_1492_);
return v___x_1493_;
}
else
{
return v___x_1491_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0___boxed(lean_object* v_c_1494_){
_start:
{
uint8_t v_c_boxed_1495_; uint8_t v_res_1496_; lean_object* v_r_1497_; 
v_c_boxed_1495_ = lean_unbox(v_c_1494_);
v_res_1496_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v_c_boxed_1495_);
v_r_1497_ = lean_box(v_res_1496_);
return v_r_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(lean_object* v_config_1504_, lean_object* v_a_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v_array_1531_; lean_object* v_idx_1532_; lean_object* v_fst_1533_; lean_object* v_snd_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1699_; 
v_array_1531_ = lean_ctor_get(v___y_1506_, 0);
v_idx_1532_ = lean_ctor_get(v___y_1506_, 1);
v_fst_1533_ = lean_ctor_get(v_a_1505_, 0);
v_snd_1534_ = lean_ctor_get(v_a_1505_, 1);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_a_1505_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1536_ = v_a_1505_;
v_isShared_1537_ = v_isSharedCheck_1699_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_snd_1534_);
lean_inc(v_fst_1533_);
lean_dec(v_a_1505_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1699_;
goto v_resetjp_1535_;
}
v___jp_1507_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___y_1510_);
lean_ctor_set(v___x_1511_, 1, v___y_1508_);
v___x_1512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1512_, 0, v___y_1509_);
lean_ctor_set(v___x_1512_, 1, v___x_1511_);
return v___x_1512_;
}
v___jp_1513_:
{
lean_object* v___x_1518_; uint8_t v___x_1519_; 
v___x_1518_ = lean_array_get_size(v___y_1516_);
v___x_1519_ = lean_nat_dec_le(v___y_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1520_ = l_ByteArray_empty;
v___x_1521_ = lean_array_push(v___y_1516_, v___x_1520_);
v___x_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v___y_1515_);
v_a_1505_ = v___x_1522_;
v___y_1506_ = v___y_1514_;
goto _start;
}
else
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
v___x_1524_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1525_ = l_Nat_reprFast(v___y_1517_);
v___x_1526_ = lean_string_append(v___x_1524_, v___x_1525_);
lean_dec_ref(v___x_1525_);
v___x_1527_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1528_ = lean_string_append(v___x_1526_, v___x_1527_);
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
v___x_1530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___y_1514_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
return v___x_1530_;
}
}
v_resetjp_1535_:
{
lean_object* v___x_1538_; uint8_t v___x_1539_; 
v___x_1538_ = lean_byte_array_size(v_array_1531_);
v___x_1539_ = lean_nat_dec_lt(v_idx_1532_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1541_; 
if (v_isShared_1537_ == 0)
{
v___x_1541_ = v___x_1536_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_fst_1533_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_snd_1534_);
v___x_1541_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
lean_object* v___x_1542_; 
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___y_1506_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
return v___x_1542_;
}
}
else
{
uint8_t v___x_1640_; uint8_t v___x_1690_; 
v___x_1640_ = lean_byte_array_fget(v_array_1531_, v_idx_1532_);
v___x_1690_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1640_);
if (v___x_1690_ == 0)
{
uint8_t v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = 47;
v___x_1692_ = lean_uint8_dec_eq(v___x_1640_, v___x_1691_);
if (v___x_1692_ == 0)
{
uint8_t v___x_1693_; uint8_t v___x_1694_; 
v___x_1693_ = 48;
v___x_1694_ = lean_uint8_dec_le(v___x_1693_, v___x_1640_);
if (v___x_1694_ == 0)
{
goto v___jp_1685_;
}
else
{
uint8_t v___x_1695_; uint8_t v___x_1696_; 
v___x_1695_ = 57;
v___x_1696_ = lean_uint8_dec_le(v___x_1640_, v___x_1695_);
if (v___x_1696_ == 0)
{
goto v___jp_1685_;
}
else
{
goto v___jp_1544_;
}
}
}
else
{
goto v___jp_1544_;
}
}
else
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
lean_del_object(v___x_1536_);
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_fst_1533_);
lean_ctor_set(v___x_1697_, 1, v_snd_1534_);
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___y_1506_);
lean_ctor_set(v___x_1698_, 1, v___x_1697_);
return v___x_1698_;
}
v___jp_1544_:
{
lean_object* v_maxPathSegments_1545_; lean_object* v_maxTotalPathLength_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v_maxPathSegments_1545_ = lean_ctor_get(v_config_1504_, 6);
v_maxTotalPathLength_1546_ = lean_ctor_get(v_config_1504_, 7);
v___x_1547_ = lean_array_get_size(v_fst_1533_);
v___x_1548_ = lean_nat_dec_le(v_maxPathSegments_1545_, v___x_1547_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; 
v___x_1549_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1504_, v___y_1506_);
if (lean_ptr_tag(v___x_1549_) == 0)
{
lean_object* v_pos_1550_; lean_object* v_res_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1623_; 
v_pos_1550_ = lean_ctor_get(v___x_1549_, 0);
v_res_1551_ = lean_ctor_get(v___x_1549_, 1);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1549_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1553_ = v___x_1549_;
v_isShared_1554_ = v_isSharedCheck_1623_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_res_1551_);
lean_inc(v_pos_1550_);
lean_dec(v___x_1549_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1623_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = l_ByteSlice_toByteArray(v_res_1551_);
v___x_1556_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1555_);
if (lean_obj_tag(v___x_1556_) == 1)
{
lean_object* v_val_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1618_; 
v_val_1557_ = lean_ctor_get(v___x_1556_, 0);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1556_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1559_ = v___x_1556_;
v_isShared_1560_ = v_isSharedCheck_1618_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_val_1557_);
lean_dec(v___x_1556_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1618_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1561_ = l_ByteSlice_size(v_res_1551_);
lean_dec(v_res_1551_);
v___x_1562_ = lean_nat_add(v_snd_1534_, v___x_1561_);
lean_dec(v___x_1561_);
lean_dec(v_snd_1534_);
v___x_1563_ = lean_nat_dec_lt(v_maxTotalPathLength_1546_, v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v_array_1564_; lean_object* v_idx_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; uint8_t v___x_1568_; 
v_array_1564_ = lean_ctor_get(v_pos_1550_, 0);
v_idx_1565_ = lean_ctor_get(v_pos_1550_, 1);
v___x_1566_ = lean_array_push(v_fst_1533_, v_val_1557_);
v___x_1567_ = lean_byte_array_size(v_array_1564_);
v___x_1568_ = lean_nat_dec_lt(v_idx_1565_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_del_object(v___x_1559_);
lean_del_object(v___x_1553_);
lean_del_object(v___x_1536_);
v___y_1508_ = v___x_1562_;
v___y_1509_ = v_pos_1550_;
v___y_1510_ = v___x_1566_;
goto v___jp_1507_;
}
else
{
uint8_t v___x_1569_; uint8_t v___x_1570_; uint8_t v___x_1571_; 
v___x_1569_ = lean_byte_array_fget(v_array_1564_, v_idx_1565_);
v___x_1570_ = 47;
v___x_1571_ = lean_uint8_dec_eq(v___x_1569_, v___x_1570_);
if (v___x_1571_ == 0)
{
lean_del_object(v___x_1559_);
lean_del_object(v___x_1553_);
lean_del_object(v___x_1536_);
v___y_1508_ = v___x_1562_;
v___y_1509_ = v_pos_1550_;
v___y_1510_ = v___x_1566_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v___x_1572_ = lean_unsigned_to_nat(1u);
v___x_1573_ = lean_nat_add(v___x_1562_, v___x_1572_);
lean_dec(v___x_1562_);
v___x_1574_ = lean_nat_dec_lt(v_maxTotalPathLength_1546_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_del_object(v___x_1559_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1577_; 
lean_dec(v___x_1573_);
lean_dec_ref(v___x_1566_);
lean_del_object(v___x_1536_);
v___x_1575_ = lean_box(0);
if (v_isShared_1554_ == 0)
{
lean_ctor_set_tag(v___x_1553_, 1);
lean_ctor_set(v___x_1553_, 1, v___x_1575_);
v___x_1577_ = v___x_1553_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_pos_1550_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
else
{
lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1593_; 
lean_inc(v_idx_1565_);
lean_inc_ref(v_array_1564_);
lean_del_object(v___x_1553_);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_pos_1550_);
if (v_isSharedCheck_1593_ == 0)
{
lean_object* v_unused_1594_; lean_object* v_unused_1595_; 
v_unused_1594_ = lean_ctor_get(v_pos_1550_, 1);
lean_dec(v_unused_1594_);
v_unused_1595_ = lean_ctor_get(v_pos_1550_, 0);
lean_dec(v_unused_1595_);
v___x_1580_ = v_pos_1550_;
v_isShared_1581_ = v_isSharedCheck_1593_;
goto v_resetjp_1579_;
}
else
{
lean_dec(v_pos_1550_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1593_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1582_ = lean_nat_add(v_idx_1565_, v___x_1572_);
lean_dec(v_idx_1565_);
lean_inc(v___x_1582_);
lean_inc_ref(v_array_1564_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_array_1564_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
uint8_t v___x_1585_; 
v___x_1585_ = lean_nat_dec_lt(v___x_1582_, v___x_1567_);
if (v___x_1585_ == 0)
{
lean_dec(v___x_1582_);
lean_dec_ref(v_array_1564_);
lean_del_object(v___x_1536_);
v___y_1514_ = v___x_1584_;
v___y_1515_ = v___x_1573_;
v___y_1516_ = v___x_1566_;
v___y_1517_ = v_maxPathSegments_1545_;
goto v___jp_1513_;
}
else
{
uint8_t v___x_1586_; uint8_t v___x_1587_; 
v___x_1586_ = lean_byte_array_fget(v_array_1564_, v___x_1582_);
lean_dec(v___x_1582_);
lean_dec_ref(v_array_1564_);
v___x_1587_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1589_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1573_);
lean_ctor_set(v___x_1536_, 0, v___x_1566_);
v___x_1589_ = v___x_1536_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v___x_1573_);
v___x_1589_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
v_a_1505_ = v___x_1589_;
v___y_1506_ = v___x_1584_;
goto _start;
}
}
else
{
lean_del_object(v___x_1536_);
v___y_1514_ = v___x_1584_;
v___y_1515_ = v___x_1573_;
v___y_1516_ = v___x_1566_;
v___y_1517_ = v_maxPathSegments_1545_;
goto v___jp_1513_;
}
}
}
}
}
}
else
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_dec(v___x_1573_);
lean_dec_ref(v___x_1566_);
lean_del_object(v___x_1536_);
v___x_1596_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1597_ = l_Nat_reprFast(v_maxTotalPathLength_1546_);
v___x_1598_ = lean_string_append(v___x_1596_, v___x_1597_);
lean_dec_ref(v___x_1597_);
v___x_1599_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1600_ = lean_string_append(v___x_1598_, v___x_1599_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 0, v___x_1600_);
v___x_1602_ = v___x_1559_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1600_);
v___x_1602_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set_tag(v___x_1553_, 1);
lean_ctor_set(v___x_1553_, 1, v___x_1602_);
v___x_1604_ = v___x_1553_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v_pos_1550_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
}
}
else
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
lean_dec(v___x_1562_);
lean_dec(v_val_1557_);
lean_del_object(v___x_1536_);
lean_dec(v_fst_1533_);
v___x_1607_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1608_ = l_Nat_reprFast(v_maxTotalPathLength_1546_);
v___x_1609_ = lean_string_append(v___x_1607_, v___x_1608_);
lean_dec_ref(v___x_1608_);
v___x_1610_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1611_ = lean_string_append(v___x_1609_, v___x_1610_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 0, v___x_1611_);
v___x_1613_ = v___x_1559_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set_tag(v___x_1553_, 1);
lean_ctor_set(v___x_1553_, 1, v___x_1613_);
v___x_1615_ = v___x_1553_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_pos_1550_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
}
else
{
lean_object* v___x_1619_; lean_object* v___x_1621_; 
lean_dec(v___x_1556_);
lean_dec(v_res_1551_);
lean_del_object(v___x_1536_);
lean_dec(v_snd_1534_);
lean_dec(v_fst_1533_);
v___x_1619_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4));
if (v_isShared_1554_ == 0)
{
lean_ctor_set_tag(v___x_1553_, 1);
lean_ctor_set(v___x_1553_, 1, v___x_1619_);
v___x_1621_ = v___x_1553_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_pos_1550_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
}
else
{
lean_object* v_pos_1624_; lean_object* v_err_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1632_; 
lean_del_object(v___x_1536_);
lean_dec(v_snd_1534_);
lean_dec(v_fst_1533_);
v_pos_1624_ = lean_ctor_get(v___x_1549_, 0);
v_err_1625_ = lean_ctor_get(v___x_1549_, 1);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1549_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1627_ = v___x_1549_;
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_err_1625_);
lean_inc(v_pos_1624_);
lean_dec(v___x_1549_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1630_; 
if (v_isShared_1628_ == 0)
{
v___x_1630_ = v___x_1627_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_pos_1624_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v_err_1625_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
else
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
lean_del_object(v___x_1536_);
lean_dec(v_snd_1534_);
lean_dec(v_fst_1533_);
v___x_1633_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1634_ = l_Nat_reprFast(v_maxPathSegments_1545_);
v___x_1635_ = lean_string_append(v___x_1633_, v___x_1634_);
lean_dec_ref(v___x_1634_);
v___x_1636_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1637_ = lean_string_append(v___x_1635_, v___x_1636_);
v___x_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
v___x_1639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___y_1506_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
return v___x_1639_;
}
}
v___jp_1641_:
{
uint8_t v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = 45;
v___x_1643_ = lean_uint8_dec_eq(v___x_1640_, v___x_1642_);
if (v___x_1643_ == 0)
{
uint8_t v___x_1644_; uint8_t v___x_1645_; 
v___x_1644_ = 46;
v___x_1645_ = lean_uint8_dec_eq(v___x_1640_, v___x_1644_);
if (v___x_1645_ == 0)
{
uint8_t v___x_1646_; uint8_t v___x_1647_; 
v___x_1646_ = 95;
v___x_1647_ = lean_uint8_dec_eq(v___x_1640_, v___x_1646_);
if (v___x_1647_ == 0)
{
uint8_t v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = 126;
v___x_1649_ = lean_uint8_dec_eq(v___x_1640_, v___x_1648_);
if (v___x_1649_ == 0)
{
uint8_t v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = 33;
v___x_1651_ = lean_uint8_dec_eq(v___x_1640_, v___x_1650_);
if (v___x_1651_ == 0)
{
uint8_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = 36;
v___x_1653_ = lean_uint8_dec_eq(v___x_1640_, v___x_1652_);
if (v___x_1653_ == 0)
{
uint8_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1654_ = 38;
v___x_1655_ = lean_uint8_dec_eq(v___x_1640_, v___x_1654_);
if (v___x_1655_ == 0)
{
uint8_t v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = 39;
v___x_1657_ = lean_uint8_dec_eq(v___x_1640_, v___x_1656_);
if (v___x_1657_ == 0)
{
uint8_t v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = 40;
v___x_1659_ = lean_uint8_dec_eq(v___x_1640_, v___x_1658_);
if (v___x_1659_ == 0)
{
uint8_t v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = 41;
v___x_1661_ = lean_uint8_dec_eq(v___x_1640_, v___x_1660_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; uint8_t v___x_1663_; 
v___x_1662_ = 42;
v___x_1663_ = lean_uint8_dec_eq(v___x_1640_, v___x_1662_);
if (v___x_1663_ == 0)
{
uint8_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1664_ = 43;
v___x_1665_ = lean_uint8_dec_eq(v___x_1640_, v___x_1664_);
if (v___x_1665_ == 0)
{
uint8_t v___x_1666_; uint8_t v___x_1667_; 
v___x_1666_ = 44;
v___x_1667_ = lean_uint8_dec_eq(v___x_1640_, v___x_1666_);
if (v___x_1667_ == 0)
{
uint8_t v___x_1668_; uint8_t v___x_1669_; 
v___x_1668_ = 59;
v___x_1669_ = lean_uint8_dec_eq(v___x_1640_, v___x_1668_);
if (v___x_1669_ == 0)
{
uint8_t v___x_1670_; uint8_t v___x_1671_; 
v___x_1670_ = 61;
v___x_1671_ = lean_uint8_dec_eq(v___x_1640_, v___x_1670_);
if (v___x_1671_ == 0)
{
uint8_t v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = 58;
v___x_1673_ = lean_uint8_dec_eq(v___x_1640_, v___x_1672_);
if (v___x_1673_ == 0)
{
uint8_t v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = 64;
v___x_1675_ = lean_uint8_dec_eq(v___x_1640_, v___x_1674_);
if (v___x_1675_ == 0)
{
uint8_t v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = 37;
v___x_1677_ = lean_uint8_dec_eq(v___x_1640_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_del_object(v___x_1536_);
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v_fst_1533_);
lean_ctor_set(v___x_1678_, 1, v_snd_1534_);
v___x_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___y_1506_);
lean_ctor_set(v___x_1679_, 1, v___x_1678_);
return v___x_1679_;
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
else
{
goto v___jp_1544_;
}
}
v___jp_1680_:
{
uint8_t v___x_1681_; uint8_t v___x_1682_; 
v___x_1681_ = 65;
v___x_1682_ = lean_uint8_dec_le(v___x_1681_, v___x_1640_);
if (v___x_1682_ == 0)
{
goto v___jp_1641_;
}
else
{
uint8_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1683_ = 90;
v___x_1684_ = lean_uint8_dec_le(v___x_1640_, v___x_1683_);
if (v___x_1684_ == 0)
{
goto v___jp_1641_;
}
else
{
goto v___jp_1544_;
}
}
}
v___jp_1685_:
{
uint8_t v___x_1686_; uint8_t v___x_1687_; 
v___x_1686_ = 97;
v___x_1687_ = lean_uint8_dec_le(v___x_1686_, v___x_1640_);
if (v___x_1687_ == 0)
{
goto v___jp_1680_;
}
else
{
uint8_t v___x_1688_; uint8_t v___x_1689_; 
v___x_1688_ = 122;
v___x_1689_ = lean_uint8_dec_le(v___x_1640_, v___x_1688_);
if (v___x_1689_ == 0)
{
goto v___jp_1680_;
}
else
{
goto v___jp_1544_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___boxed(lean_object* v_config_1700_, lean_object* v_a_1701_, lean_object* v___y_1702_){
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1700_, v_a_1701_, v___y_1702_);
lean_dec_ref(v_config_1700_);
return v_res_1703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(lean_object* v_config_1704_, lean_object* v_a_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v_array_1731_; lean_object* v_idx_1732_; lean_object* v_fst_1733_; lean_object* v_snd_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1899_; 
v_array_1731_ = lean_ctor_get(v___y_1706_, 0);
v_idx_1732_ = lean_ctor_get(v___y_1706_, 1);
v_fst_1733_ = lean_ctor_get(v_a_1705_, 0);
v_snd_1734_ = lean_ctor_get(v_a_1705_, 1);
v_isSharedCheck_1899_ = !lean_is_exclusive(v_a_1705_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1736_ = v_a_1705_;
v_isShared_1737_ = v_isSharedCheck_1899_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_snd_1734_);
lean_inc(v_fst_1733_);
lean_dec(v_a_1705_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1899_;
goto v_resetjp_1735_;
}
v___jp_1707_:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___y_1708_);
lean_ctor_set(v___x_1711_, 1, v___y_1710_);
v___x_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___y_1709_);
lean_ctor_set(v___x_1712_, 1, v___x_1711_);
return v___x_1712_;
}
v___jp_1713_:
{
lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1718_ = lean_array_get_size(v___y_1714_);
v___x_1719_ = lean_nat_dec_le(v___y_1716_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1720_ = l_ByteArray_empty;
v___x_1721_ = lean_array_push(v___y_1714_, v___x_1720_);
v___x_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
lean_ctor_set(v___x_1722_, 1, v___y_1715_);
v___x_1723_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1704_, v___x_1722_, v___y_1717_);
return v___x_1723_;
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
v___x_1724_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1725_ = l_Nat_reprFast(v___y_1716_);
v___x_1726_ = lean_string_append(v___x_1724_, v___x_1725_);
lean_dec_ref(v___x_1725_);
v___x_1727_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1728_ = lean_string_append(v___x_1726_, v___x_1727_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___y_1717_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
return v___x_1730_;
}
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1738_ = lean_byte_array_size(v_array_1731_);
v___x_1739_ = lean_nat_dec_lt(v_idx_1732_, v___x_1738_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1741_; 
if (v_isShared_1737_ == 0)
{
v___x_1741_ = v___x_1736_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_fst_1733_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_snd_1734_);
v___x_1741_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
lean_object* v___x_1742_; 
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___y_1706_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
return v___x_1742_;
}
}
else
{
uint8_t v___x_1840_; uint8_t v___x_1890_; 
v___x_1840_ = lean_byte_array_fget(v_array_1731_, v_idx_1732_);
v___x_1890_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1840_);
if (v___x_1890_ == 0)
{
uint8_t v___x_1891_; uint8_t v___x_1892_; 
v___x_1891_ = 47;
v___x_1892_ = lean_uint8_dec_eq(v___x_1840_, v___x_1891_);
if (v___x_1892_ == 0)
{
uint8_t v___x_1893_; uint8_t v___x_1894_; 
v___x_1893_ = 48;
v___x_1894_ = lean_uint8_dec_le(v___x_1893_, v___x_1840_);
if (v___x_1894_ == 0)
{
goto v___jp_1885_;
}
else
{
uint8_t v___x_1895_; uint8_t v___x_1896_; 
v___x_1895_ = 57;
v___x_1896_ = lean_uint8_dec_le(v___x_1840_, v___x_1895_);
if (v___x_1896_ == 0)
{
goto v___jp_1885_;
}
else
{
goto v___jp_1744_;
}
}
}
else
{
goto v___jp_1744_;
}
}
else
{
lean_object* v___x_1897_; lean_object* v___x_1898_; 
lean_del_object(v___x_1736_);
v___x_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1897_, 0, v_fst_1733_);
lean_ctor_set(v___x_1897_, 1, v_snd_1734_);
v___x_1898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___y_1706_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
return v___x_1898_;
}
v___jp_1744_:
{
lean_object* v_maxPathSegments_1745_; lean_object* v_maxTotalPathLength_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; 
v_maxPathSegments_1745_ = lean_ctor_get(v_config_1704_, 6);
v_maxTotalPathLength_1746_ = lean_ctor_get(v_config_1704_, 7);
v___x_1747_ = lean_array_get_size(v_fst_1733_);
v___x_1748_ = lean_nat_dec_le(v_maxPathSegments_1745_, v___x_1747_);
if (v___x_1748_ == 0)
{
lean_object* v___x_1749_; 
v___x_1749_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1704_, v___y_1706_);
if (lean_ptr_tag(v___x_1749_) == 0)
{
lean_object* v_pos_1750_; lean_object* v_res_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1823_; 
v_pos_1750_ = lean_ctor_get(v___x_1749_, 0);
v_res_1751_ = lean_ctor_get(v___x_1749_, 1);
v_isSharedCheck_1823_ = !lean_is_exclusive(v___x_1749_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1753_ = v___x_1749_;
v_isShared_1754_ = v_isSharedCheck_1823_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_res_1751_);
lean_inc(v_pos_1750_);
lean_dec(v___x_1749_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1823_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = l_ByteSlice_toByteArray(v_res_1751_);
v___x_1756_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1755_);
if (lean_obj_tag(v___x_1756_) == 1)
{
lean_object* v_val_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1818_; 
v_val_1757_ = lean_ctor_get(v___x_1756_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1759_ = v___x_1756_;
v_isShared_1760_ = v_isSharedCheck_1818_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_val_1757_);
lean_dec(v___x_1756_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1818_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v___x_1761_ = l_ByteSlice_size(v_res_1751_);
lean_dec(v_res_1751_);
v___x_1762_ = lean_nat_add(v_snd_1734_, v___x_1761_);
lean_dec(v___x_1761_);
lean_dec(v_snd_1734_);
v___x_1763_ = lean_nat_dec_lt(v_maxTotalPathLength_1746_, v___x_1762_);
if (v___x_1763_ == 0)
{
lean_object* v_array_1764_; lean_object* v_idx_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; uint8_t v___x_1768_; 
v_array_1764_ = lean_ctor_get(v_pos_1750_, 0);
v_idx_1765_ = lean_ctor_get(v_pos_1750_, 1);
v___x_1766_ = lean_array_push(v_fst_1733_, v_val_1757_);
v___x_1767_ = lean_byte_array_size(v_array_1764_);
v___x_1768_ = lean_nat_dec_lt(v_idx_1765_, v___x_1767_);
if (v___x_1768_ == 0)
{
lean_del_object(v___x_1759_);
lean_del_object(v___x_1753_);
lean_del_object(v___x_1736_);
v___y_1708_ = v___x_1766_;
v___y_1709_ = v_pos_1750_;
v___y_1710_ = v___x_1762_;
goto v___jp_1707_;
}
else
{
uint8_t v___x_1769_; uint8_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1769_ = lean_byte_array_fget(v_array_1764_, v_idx_1765_);
v___x_1770_ = 47;
v___x_1771_ = lean_uint8_dec_eq(v___x_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
lean_del_object(v___x_1759_);
lean_del_object(v___x_1753_);
lean_del_object(v___x_1736_);
v___y_1708_ = v___x_1766_;
v___y_1709_ = v_pos_1750_;
v___y_1710_ = v___x_1762_;
goto v___jp_1707_;
}
else
{
lean_object* v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; 
v___x_1772_ = lean_unsigned_to_nat(1u);
v___x_1773_ = lean_nat_add(v___x_1762_, v___x_1772_);
lean_dec(v___x_1762_);
v___x_1774_ = lean_nat_dec_lt(v_maxTotalPathLength_1746_, v___x_1773_);
if (v___x_1774_ == 0)
{
lean_del_object(v___x_1759_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1775_; lean_object* v___x_1777_; 
lean_dec(v___x_1773_);
lean_dec_ref(v___x_1766_);
lean_del_object(v___x_1736_);
v___x_1775_ = lean_box(0);
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 1);
lean_ctor_set(v___x_1753_, 1, v___x_1775_);
v___x_1777_ = v___x_1753_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_pos_1750_);
lean_ctor_set(v_reuseFailAlloc_1778_, 1, v___x_1775_);
v___x_1777_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
return v___x_1777_;
}
}
else
{
lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1793_; 
lean_inc(v_idx_1765_);
lean_inc_ref(v_array_1764_);
lean_del_object(v___x_1753_);
v_isSharedCheck_1793_ = !lean_is_exclusive(v_pos_1750_);
if (v_isSharedCheck_1793_ == 0)
{
lean_object* v_unused_1794_; lean_object* v_unused_1795_; 
v_unused_1794_ = lean_ctor_get(v_pos_1750_, 1);
lean_dec(v_unused_1794_);
v_unused_1795_ = lean_ctor_get(v_pos_1750_, 0);
lean_dec(v_unused_1795_);
v___x_1780_ = v_pos_1750_;
v_isShared_1781_ = v_isSharedCheck_1793_;
goto v_resetjp_1779_;
}
else
{
lean_dec(v_pos_1750_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1793_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___x_1782_; lean_object* v___x_1784_; 
v___x_1782_ = lean_nat_add(v_idx_1765_, v___x_1772_);
lean_dec(v_idx_1765_);
lean_inc(v___x_1782_);
lean_inc_ref(v_array_1764_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 1, v___x_1782_);
v___x_1784_ = v___x_1780_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_array_1764_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v___x_1782_);
v___x_1784_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
uint8_t v___x_1785_; 
v___x_1785_ = lean_nat_dec_lt(v___x_1782_, v___x_1767_);
if (v___x_1785_ == 0)
{
lean_dec(v___x_1782_);
lean_dec_ref(v_array_1764_);
lean_del_object(v___x_1736_);
v___y_1714_ = v___x_1766_;
v___y_1715_ = v___x_1773_;
v___y_1716_ = v_maxPathSegments_1745_;
v___y_1717_ = v___x_1784_;
goto v___jp_1713_;
}
else
{
uint8_t v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = lean_byte_array_fget(v_array_1764_, v___x_1782_);
lean_dec(v___x_1782_);
lean_dec_ref(v_array_1764_);
v___x_1787_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1786_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1789_; 
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 1, v___x_1773_);
lean_ctor_set(v___x_1736_, 0, v___x_1766_);
v___x_1789_ = v___x_1736_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v___x_1773_);
v___x_1789_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; 
v___x_1790_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1704_, v___x_1789_, v___x_1784_);
return v___x_1790_;
}
}
else
{
lean_del_object(v___x_1736_);
v___y_1714_ = v___x_1766_;
v___y_1715_ = v___x_1773_;
v___y_1716_ = v_maxPathSegments_1745_;
v___y_1717_ = v___x_1784_;
goto v___jp_1713_;
}
}
}
}
}
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1802_; 
lean_dec(v___x_1773_);
lean_dec_ref(v___x_1766_);
lean_del_object(v___x_1736_);
v___x_1796_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1797_ = l_Nat_reprFast(v_maxTotalPathLength_1746_);
v___x_1798_ = lean_string_append(v___x_1796_, v___x_1797_);
lean_dec_ref(v___x_1797_);
v___x_1799_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1800_ = lean_string_append(v___x_1798_, v___x_1799_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 0, v___x_1800_);
v___x_1802_ = v___x_1759_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___x_1800_);
v___x_1802_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
lean_object* v___x_1804_; 
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 1);
lean_ctor_set(v___x_1753_, 1, v___x_1802_);
v___x_1804_ = v___x_1753_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_pos_1750_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
}
}
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1813_; 
lean_dec(v___x_1762_);
lean_dec(v_val_1757_);
lean_del_object(v___x_1736_);
lean_dec(v_fst_1733_);
v___x_1807_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1808_ = l_Nat_reprFast(v_maxTotalPathLength_1746_);
v___x_1809_ = lean_string_append(v___x_1807_, v___x_1808_);
lean_dec_ref(v___x_1808_);
v___x_1810_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1811_ = lean_string_append(v___x_1809_, v___x_1810_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 0, v___x_1811_);
v___x_1813_ = v___x_1759_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v___x_1811_);
v___x_1813_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1815_; 
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 1);
lean_ctor_set(v___x_1753_, 1, v___x_1813_);
v___x_1815_ = v___x_1753_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_pos_1750_);
lean_ctor_set(v_reuseFailAlloc_1816_, 1, v___x_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1821_; 
lean_dec(v___x_1756_);
lean_dec(v_res_1751_);
lean_del_object(v___x_1736_);
lean_dec(v_snd_1734_);
lean_dec(v_fst_1733_);
v___x_1819_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4));
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 1);
lean_ctor_set(v___x_1753_, 1, v___x_1819_);
v___x_1821_ = v___x_1753_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_pos_1750_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
return v___x_1821_;
}
}
}
}
else
{
lean_object* v_pos_1824_; lean_object* v_err_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1832_; 
lean_del_object(v___x_1736_);
lean_dec(v_snd_1734_);
lean_dec(v_fst_1733_);
v_pos_1824_ = lean_ctor_get(v___x_1749_, 0);
v_err_1825_ = lean_ctor_get(v___x_1749_, 1);
v_isSharedCheck_1832_ = !lean_is_exclusive(v___x_1749_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1827_ = v___x_1749_;
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_err_1825_);
lean_inc(v_pos_1824_);
lean_dec(v___x_1749_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1830_; 
if (v_isShared_1828_ == 0)
{
v___x_1830_ = v___x_1827_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v_pos_1824_);
lean_ctor_set(v_reuseFailAlloc_1831_, 1, v_err_1825_);
v___x_1830_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
return v___x_1830_;
}
}
}
}
else
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_del_object(v___x_1736_);
lean_dec(v_snd_1734_);
lean_dec(v_fst_1733_);
v___x_1833_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1834_ = l_Nat_reprFast(v_maxPathSegments_1745_);
v___x_1835_ = lean_string_append(v___x_1833_, v___x_1834_);
lean_dec_ref(v___x_1834_);
v___x_1836_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1837_ = lean_string_append(v___x_1835_, v___x_1836_);
v___x_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1837_);
v___x_1839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___y_1706_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
return v___x_1839_;
}
}
v___jp_1841_:
{
uint8_t v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = 45;
v___x_1843_ = lean_uint8_dec_eq(v___x_1840_, v___x_1842_);
if (v___x_1843_ == 0)
{
uint8_t v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = 46;
v___x_1845_ = lean_uint8_dec_eq(v___x_1840_, v___x_1844_);
if (v___x_1845_ == 0)
{
uint8_t v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = 95;
v___x_1847_ = lean_uint8_dec_eq(v___x_1840_, v___x_1846_);
if (v___x_1847_ == 0)
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 126;
v___x_1849_ = lean_uint8_dec_eq(v___x_1840_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 33;
v___x_1851_ = lean_uint8_dec_eq(v___x_1840_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = 36;
v___x_1853_ = lean_uint8_dec_eq(v___x_1840_, v___x_1852_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = 38;
v___x_1855_ = lean_uint8_dec_eq(v___x_1840_, v___x_1854_);
if (v___x_1855_ == 0)
{
uint8_t v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = 39;
v___x_1857_ = lean_uint8_dec_eq(v___x_1840_, v___x_1856_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 40;
v___x_1859_ = lean_uint8_dec_eq(v___x_1840_, v___x_1858_);
if (v___x_1859_ == 0)
{
uint8_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 41;
v___x_1861_ = lean_uint8_dec_eq(v___x_1840_, v___x_1860_);
if (v___x_1861_ == 0)
{
uint8_t v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = 42;
v___x_1863_ = lean_uint8_dec_eq(v___x_1840_, v___x_1862_);
if (v___x_1863_ == 0)
{
uint8_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 43;
v___x_1865_ = lean_uint8_dec_eq(v___x_1840_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 44;
v___x_1867_ = lean_uint8_dec_eq(v___x_1840_, v___x_1866_);
if (v___x_1867_ == 0)
{
uint8_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = 59;
v___x_1869_ = lean_uint8_dec_eq(v___x_1840_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint8_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 61;
v___x_1871_ = lean_uint8_dec_eq(v___x_1840_, v___x_1870_);
if (v___x_1871_ == 0)
{
uint8_t v___x_1872_; uint8_t v___x_1873_; 
v___x_1872_ = 58;
v___x_1873_ = lean_uint8_dec_eq(v___x_1840_, v___x_1872_);
if (v___x_1873_ == 0)
{
uint8_t v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = 64;
v___x_1875_ = lean_uint8_dec_eq(v___x_1840_, v___x_1874_);
if (v___x_1875_ == 0)
{
uint8_t v___x_1876_; uint8_t v___x_1877_; 
v___x_1876_ = 37;
v___x_1877_ = lean_uint8_dec_eq(v___x_1840_, v___x_1876_);
if (v___x_1877_ == 0)
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
lean_del_object(v___x_1736_);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v_fst_1733_);
lean_ctor_set(v___x_1878_, 1, v_snd_1734_);
v___x_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___y_1706_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
return v___x_1879_;
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
else
{
goto v___jp_1744_;
}
}
v___jp_1880_:
{
uint8_t v___x_1881_; uint8_t v___x_1882_; 
v___x_1881_ = 65;
v___x_1882_ = lean_uint8_dec_le(v___x_1881_, v___x_1840_);
if (v___x_1882_ == 0)
{
goto v___jp_1841_;
}
else
{
uint8_t v___x_1883_; uint8_t v___x_1884_; 
v___x_1883_ = 90;
v___x_1884_ = lean_uint8_dec_le(v___x_1840_, v___x_1883_);
if (v___x_1884_ == 0)
{
goto v___jp_1841_;
}
else
{
goto v___jp_1744_;
}
}
}
v___jp_1885_:
{
uint8_t v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = 97;
v___x_1887_ = lean_uint8_dec_le(v___x_1886_, v___x_1840_);
if (v___x_1887_ == 0)
{
goto v___jp_1880_;
}
else
{
uint8_t v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = 122;
v___x_1889_ = lean_uint8_dec_le(v___x_1840_, v___x_1888_);
if (v___x_1889_ == 0)
{
goto v___jp_1880_;
}
else
{
goto v___jp_1744_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___boxed(lean_object* v_config_1900_, lean_object* v_a_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_1900_, v_a_1901_, v___y_1902_);
lean_dec_ref(v_config_1900_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath(lean_object* v_config_1915_, uint8_t v_forceAbsolute_1916_, uint8_t v_allowEmpty_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___y_1920_; lean_object* v___y_1924_; lean_object* v_array_1927_; lean_object* v_idx_1928_; uint8_t v_isAbsolute_1929_; lean_object* v___x_1930_; lean_object* v_segments_1931_; uint8_t v_isAbsolute_1933_; lean_object* v_totalLength_1934_; lean_object* v___y_1935_; lean_object* v_pos_1959_; lean_object* v_array_1960_; lean_object* v_idx_1961_; lean_object* v___y_1970_; uint8_t v___y_1974_; lean_object* v_pos_1975_; uint8_t v_res_1976_; uint8_t v___y_1978_; lean_object* v_pos_1979_; uint8_t v_res_1980_; uint8_t v___y_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; uint8_t v___y_1999_; lean_object* v_pos_2000_; uint8_t v_res_2001_; lean_object* v_pos_2003_; lean_object* v_array_2004_; lean_object* v_idx_2005_; uint8_t v_res_2006_; lean_object* v___x_2010_; uint8_t v___x_2011_; 
v_array_1927_ = lean_ctor_get(v_a_1918_, 0);
lean_inc_ref(v_array_1927_);
v_idx_1928_ = lean_ctor_get(v_a_1918_, 1);
lean_inc(v_idx_1928_);
v_isAbsolute_1929_ = 0;
v___x_1930_ = lean_unsigned_to_nat(0u);
v_segments_1931_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__4));
v___x_2010_ = lean_byte_array_size(v_array_1927_);
v___x_2011_ = lean_nat_dec_lt(v_idx_1928_, v___x_2010_);
if (v___x_2011_ == 0)
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v_isAbsolute_1929_;
goto v___jp_2002_;
}
else
{
uint8_t v___x_2012_; uint8_t v___x_2062_; uint8_t v___x_2063_; 
v___x_2012_ = lean_byte_array_fget(v_array_1927_, v_idx_1928_);
v___x_2062_ = 48;
v___x_2063_ = lean_uint8_dec_le(v___x_2062_, v___x_2012_);
if (v___x_2063_ == 0)
{
goto v___jp_2057_;
}
else
{
uint8_t v___x_2064_; uint8_t v___x_2065_; 
v___x_2064_ = 57;
v___x_2065_ = lean_uint8_dec_le(v___x_2012_, v___x_2064_);
if (v___x_2065_ == 0)
{
goto v___jp_2057_;
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2065_;
goto v___jp_2002_;
}
}
v___jp_2013_:
{
uint8_t v___x_2014_; uint8_t v___x_2015_; 
v___x_2014_ = 45;
v___x_2015_ = lean_uint8_dec_eq(v___x_2012_, v___x_2014_);
if (v___x_2015_ == 0)
{
uint8_t v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = 46;
v___x_2017_ = lean_uint8_dec_eq(v___x_2012_, v___x_2016_);
if (v___x_2017_ == 0)
{
uint8_t v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = 95;
v___x_2019_ = lean_uint8_dec_eq(v___x_2012_, v___x_2018_);
if (v___x_2019_ == 0)
{
uint8_t v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = 126;
v___x_2021_ = lean_uint8_dec_eq(v___x_2012_, v___x_2020_);
if (v___x_2021_ == 0)
{
uint8_t v___x_2022_; uint8_t v___x_2023_; 
v___x_2022_ = 33;
v___x_2023_ = lean_uint8_dec_eq(v___x_2012_, v___x_2022_);
if (v___x_2023_ == 0)
{
uint8_t v___x_2024_; uint8_t v___x_2025_; 
v___x_2024_ = 36;
v___x_2025_ = lean_uint8_dec_eq(v___x_2012_, v___x_2024_);
if (v___x_2025_ == 0)
{
uint8_t v___x_2026_; uint8_t v___x_2027_; 
v___x_2026_ = 38;
v___x_2027_ = lean_uint8_dec_eq(v___x_2012_, v___x_2026_);
if (v___x_2027_ == 0)
{
uint8_t v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = 39;
v___x_2029_ = lean_uint8_dec_eq(v___x_2012_, v___x_2028_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; uint8_t v___x_2031_; 
v___x_2030_ = 40;
v___x_2031_ = lean_uint8_dec_eq(v___x_2012_, v___x_2030_);
if (v___x_2031_ == 0)
{
uint8_t v___x_2032_; uint8_t v___x_2033_; 
v___x_2032_ = 41;
v___x_2033_ = lean_uint8_dec_eq(v___x_2012_, v___x_2032_);
if (v___x_2033_ == 0)
{
uint8_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2034_ = 42;
v___x_2035_ = lean_uint8_dec_eq(v___x_2012_, v___x_2034_);
if (v___x_2035_ == 0)
{
uint8_t v___x_2036_; uint8_t v___x_2037_; 
v___x_2036_ = 43;
v___x_2037_ = lean_uint8_dec_eq(v___x_2012_, v___x_2036_);
if (v___x_2037_ == 0)
{
uint8_t v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = 44;
v___x_2039_ = lean_uint8_dec_eq(v___x_2012_, v___x_2038_);
if (v___x_2039_ == 0)
{
uint8_t v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = 59;
v___x_2041_ = lean_uint8_dec_eq(v___x_2012_, v___x_2040_);
if (v___x_2041_ == 0)
{
uint8_t v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = 61;
v___x_2043_ = lean_uint8_dec_eq(v___x_2012_, v___x_2042_);
if (v___x_2043_ == 0)
{
uint8_t v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = 58;
v___x_2045_ = lean_uint8_dec_eq(v___x_2012_, v___x_2044_);
if (v___x_2045_ == 0)
{
uint8_t v___x_2046_; uint8_t v___x_2047_; 
v___x_2046_ = 64;
v___x_2047_ = lean_uint8_dec_eq(v___x_2012_, v___x_2046_);
if (v___x_2047_ == 0)
{
uint8_t v___x_2048_; uint8_t v___x_2049_; 
v___x_2048_ = 37;
v___x_2049_ = lean_uint8_dec_eq(v___x_2012_, v___x_2048_);
if (v___x_2049_ == 0)
{
uint8_t v___x_2050_; uint8_t v___x_2051_; 
v___x_2050_ = 47;
v___x_2051_ = lean_uint8_dec_eq(v___x_2012_, v___x_2050_);
if (v___x_2051_ == 0)
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v_isAbsolute_1929_;
goto v___jp_2002_;
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2051_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2049_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2047_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2045_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2043_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2041_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2039_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2037_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2035_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2033_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2031_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2029_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2027_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2025_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2023_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2021_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2019_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2017_;
goto v___jp_2002_;
}
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2015_;
goto v___jp_2002_;
}
}
v___jp_2052_:
{
uint8_t v___x_2053_; uint8_t v___x_2054_; 
v___x_2053_ = 65;
v___x_2054_ = lean_uint8_dec_le(v___x_2053_, v___x_2012_);
if (v___x_2054_ == 0)
{
goto v___jp_2013_;
}
else
{
uint8_t v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = 90;
v___x_2056_ = lean_uint8_dec_le(v___x_2012_, v___x_2055_);
if (v___x_2056_ == 0)
{
goto v___jp_2013_;
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2056_;
goto v___jp_2002_;
}
}
}
v___jp_2057_:
{
uint8_t v___x_2058_; uint8_t v___x_2059_; 
v___x_2058_ = 97;
v___x_2059_ = lean_uint8_dec_le(v___x_2058_, v___x_2012_);
if (v___x_2059_ == 0)
{
goto v___jp_2052_;
}
else
{
uint8_t v___x_2060_; uint8_t v___x_2061_; 
v___x_2060_ = 122;
v___x_2061_ = lean_uint8_dec_le(v___x_2012_, v___x_2060_);
if (v___x_2061_ == 0)
{
goto v___jp_2052_;
}
else
{
v_pos_2003_ = v_a_1918_;
v_array_2004_ = v_array_1927_;
v_idx_2005_ = v_idx_1928_;
v_res_2006_ = v___x_2061_;
goto v___jp_2002_;
}
}
}
}
v___jp_1919_:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__1));
v___x_1922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___y_1920_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
return v___x_1922_;
}
v___jp_1923_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__3));
v___x_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___y_1924_);
lean_ctor_set(v___x_1926_, 1, v___x_1925_);
return v___x_1926_;
}
v___jp_1932_:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_segments_1931_);
lean_ctor_set(v___x_1936_, 1, v_totalLength_1934_);
v___x_1937_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_1915_, v___x_1936_, v___y_1935_);
if (lean_ptr_tag(v___x_1937_) == 0)
{
lean_object* v_res_1938_; lean_object* v_pos_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1948_; 
v_res_1938_ = lean_ctor_get(v___x_1937_, 1);
v_pos_1939_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1941_ = v___x_1937_;
v_isShared_1942_ = v_isSharedCheck_1948_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_res_1938_);
lean_inc(v_pos_1939_);
lean_dec(v___x_1937_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1948_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v_fst_1943_; lean_object* v___x_1944_; lean_object* v___x_1946_; 
v_fst_1943_ = lean_ctor_get(v_res_1938_, 0);
lean_inc(v_fst_1943_);
lean_dec(v_res_1938_);
v___x_1944_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1944_, 0, v_fst_1943_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*1, v_isAbsolute_1933_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 1, v___x_1944_);
v___x_1946_ = v___x_1941_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_pos_1939_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v___x_1944_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
}
else
{
lean_object* v_pos_1949_; lean_object* v_err_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1957_; 
v_pos_1949_ = lean_ctor_get(v___x_1937_, 0);
v_err_1950_ = lean_ctor_get(v___x_1937_, 1);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1952_ = v___x_1937_;
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_err_1950_);
lean_inc(v_pos_1949_);
lean_dec(v___x_1937_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1953_ == 0)
{
v___x_1955_ = v___x_1952_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_pos_1949_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v_err_1950_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
v___jp_1958_:
{
lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1962_ = lean_byte_array_size(v_array_1960_);
v___x_1963_ = lean_nat_dec_lt(v_idx_1961_, v___x_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___x_1965_; 
lean_dec(v_idx_1961_);
lean_dec_ref(v_array_1960_);
v___x_1964_ = lean_box(0);
v___x_1965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1965_, 0, v_pos_1959_);
lean_ctor_set(v___x_1965_, 1, v___x_1964_);
return v___x_1965_;
}
else
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
lean_dec_ref(v_pos_1959_);
v___x_1966_ = lean_unsigned_to_nat(1u);
v___x_1967_ = lean_nat_add(v_idx_1961_, v___x_1966_);
lean_dec(v_idx_1961_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_array_1960_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
v_isAbsolute_1933_ = v___x_1963_;
v_totalLength_1934_ = v___x_1966_;
v___y_1935_ = v___x_1968_;
goto v___jp_1932_;
}
}
v___jp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1971_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__5));
v___x_1972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1972_, 0, v___y_1970_);
lean_ctor_set(v___x_1972_, 1, v___x_1971_);
return v___x_1972_;
}
v___jp_1973_:
{
if (v_allowEmpty_1917_ == 0)
{
v___y_1920_ = v_pos_1975_;
goto v___jp_1919_;
}
else
{
if (v_res_1976_ == 0)
{
if (v___y_1974_ == 0)
{
v___y_1970_ = v_pos_1975_;
goto v___jp_1969_;
}
else
{
v___y_1920_ = v_pos_1975_;
goto v___jp_1919_;
}
}
else
{
v___y_1970_ = v_pos_1975_;
goto v___jp_1969_;
}
}
}
v___jp_1977_:
{
if (v_res_1980_ == 0)
{
if (v_forceAbsolute_1916_ == 0)
{
v_isAbsolute_1933_ = v_isAbsolute_1929_;
v_totalLength_1934_ = v___x_1930_;
v___y_1935_ = v_pos_1979_;
goto v___jp_1932_;
}
else
{
lean_object* v_array_1981_; lean_object* v_idx_1982_; lean_object* v___x_1983_; uint8_t v___x_1984_; 
v_array_1981_ = lean_ctor_get(v_pos_1979_, 0);
v_idx_1982_ = lean_ctor_get(v_pos_1979_, 1);
v___x_1983_ = lean_byte_array_size(v_array_1981_);
v___x_1984_ = lean_nat_dec_lt(v_idx_1982_, v___x_1983_);
if (v___x_1984_ == 0)
{
v___y_1974_ = v___y_1978_;
v_pos_1975_ = v_pos_1979_;
v_res_1976_ = v_forceAbsolute_1916_;
goto v___jp_1973_;
}
else
{
v___y_1974_ = v___y_1978_;
v_pos_1975_ = v_pos_1979_;
v_res_1976_ = v_res_1980_;
goto v___jp_1973_;
}
}
}
else
{
lean_object* v_array_1985_; lean_object* v_idx_1986_; 
v_array_1985_ = lean_ctor_get(v_pos_1979_, 0);
lean_inc_ref(v_array_1985_);
v_idx_1986_ = lean_ctor_get(v_pos_1979_, 1);
lean_inc(v_idx_1986_);
v_pos_1959_ = v_pos_1979_;
v_array_1960_ = v_array_1985_;
v_idx_1961_ = v_idx_1986_;
goto v___jp_1958_;
}
}
v___jp_1987_:
{
lean_object* v_array_1991_; lean_object* v_idx_1992_; lean_object* v___x_1993_; uint8_t v___x_1994_; 
v_array_1991_ = lean_ctor_get(v___y_1989_, 0);
v_idx_1992_ = lean_ctor_get(v___y_1989_, 1);
v___x_1993_ = lean_byte_array_size(v_array_1991_);
v___x_1994_ = lean_nat_dec_lt(v_idx_1992_, v___x_1993_);
if (v___x_1994_ == 0)
{
v___y_1978_ = v___y_1988_;
v_pos_1979_ = v___y_1989_;
v_res_1980_ = v___y_1990_;
goto v___jp_1977_;
}
else
{
uint8_t v___x_1995_; uint8_t v___x_1996_; uint8_t v___x_1997_; 
v___x_1995_ = lean_byte_array_fget(v_array_1991_, v_idx_1992_);
v___x_1996_ = 47;
v___x_1997_ = lean_uint8_dec_eq(v___x_1995_, v___x_1996_);
if (v___x_1997_ == 0)
{
v___y_1978_ = v___y_1988_;
v_pos_1979_ = v___y_1989_;
v_res_1980_ = v___y_1990_;
goto v___jp_1977_;
}
else
{
lean_inc(v_idx_1992_);
lean_inc_ref(v_array_1991_);
v_pos_1959_ = v___y_1989_;
v_array_1960_ = v_array_1991_;
v_idx_1961_ = v_idx_1992_;
goto v___jp_1958_;
}
}
}
v___jp_1998_:
{
if (v_allowEmpty_1917_ == 0)
{
if (v_res_2001_ == 0)
{
if (v___y_1999_ == 0)
{
v___y_1924_ = v_pos_2000_;
goto v___jp_1923_;
}
else
{
v___y_1988_ = v___y_1999_;
v___y_1989_ = v_pos_2000_;
v___y_1990_ = v_res_2001_;
goto v___jp_1987_;
}
}
else
{
v___y_1924_ = v_pos_2000_;
goto v___jp_1923_;
}
}
else
{
v___y_1988_ = v___y_1999_;
v___y_1989_ = v_pos_2000_;
v___y_1990_ = v_isAbsolute_1929_;
goto v___jp_1987_;
}
}
v___jp_2002_:
{
lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2007_ = lean_byte_array_size(v_array_2004_);
lean_dec_ref(v_array_2004_);
v___x_2008_ = lean_nat_dec_lt(v_idx_2005_, v___x_2007_);
lean_dec(v_idx_2005_);
if (v___x_2008_ == 0)
{
uint8_t v___x_2009_; 
v___x_2009_ = 1;
v___y_1999_ = v_res_2006_;
v_pos_2000_ = v_pos_2003_;
v_res_2001_ = v___x_2009_;
goto v___jp_1998_;
}
else
{
v___y_1999_ = v_res_2006_;
v_pos_2000_ = v_pos_2003_;
v_res_2001_ = v_isAbsolute_1929_;
goto v___jp_1998_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath___boxed(lean_object* v_config_2066_, lean_object* v_forceAbsolute_2067_, lean_object* v_allowEmpty_2068_, lean_object* v_a_2069_){
_start:
{
uint8_t v_forceAbsolute_boxed_2070_; uint8_t v_allowEmpty_boxed_2071_; lean_object* v_res_2072_; 
v_forceAbsolute_boxed_2070_ = lean_unbox(v_forceAbsolute_2067_);
v_allowEmpty_boxed_2071_ = lean_unbox(v_allowEmpty_2068_);
v_res_2072_ = l_Std_Http_URI_Parser_parsePath(v_config_2066_, v_forceAbsolute_boxed_2070_, v_allowEmpty_boxed_2071_, v_a_2069_);
lean_dec_ref(v_config_2066_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0(lean_object* v_config_2073_, lean_object* v_inst_2074_, lean_object* v_a_2075_, lean_object* v___y_2076_){
_start:
{
lean_object* v___x_2077_; 
v___x_2077_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_2073_, v_a_2075_, v___y_2076_);
return v___x_2077_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___boxed(lean_object* v_config_2078_, lean_object* v_inst_2079_, lean_object* v_a_2080_, lean_object* v___y_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0(v_config_2078_, v_inst_2079_, v_a_2080_, v___y_2081_);
lean_dec_ref(v_config_2078_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0(lean_object* v_config_2083_, lean_object* v_inst_2084_, lean_object* v_a_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v___x_2087_; 
v___x_2087_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_2083_, v_a_2085_, v___y_2086_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___boxed(lean_object* v_config_2088_, lean_object* v_inst_2089_, lean_object* v_a_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0(v_config_2088_, v_inst_2089_, v_a_2090_, v___y_2091_);
lean_dec_ref(v_config_2088_);
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg(){
_start:
{
lean_object* v___x_2094_; 
v___x_2094_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0));
return v___x_2094_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg___boxed(lean_object* v___dummy_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg();
return v_res_2096_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2097_; 
v___x_2097_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg();
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0(lean_object* v_s_2098_){
_start:
{
lean_object* v___x_2099_; 
v___x_2099_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___boxed(lean_object* v_s_2100_){
_start:
{
lean_object* v_res_2101_; 
v_res_2101_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0(v_s_2100_);
lean_dec_ref(v_s_2100_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg(){
_start:
{
lean_object* v___x_2103_; 
v___x_2103_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0));
return v___x_2103_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg___boxed(lean_object* v___dummy_2104_){
_start:
{
lean_object* v_res_2105_; 
v_res_2105_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg();
return v_res_2105_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg();
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2(lean_object* v_s_2107_){
_start:
{
lean_object* v___x_2108_; 
v___x_2108_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___boxed(lean_object* v_s_2109_){
_start:
{
lean_object* v_res_2110_; 
v_res_2110_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2(v_s_2109_);
lean_dec_ref(v_s_2109_);
return v_res_2110_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0(uint8_t v_c_2111_){
_start:
{
uint8_t v___x_2163_; uint8_t v___x_2164_; 
v___x_2163_ = 48;
v___x_2164_ = lean_uint8_dec_le(v___x_2163_, v_c_2111_);
if (v___x_2164_ == 0)
{
goto v___jp_2158_;
}
else
{
uint8_t v___x_2165_; uint8_t v___x_2166_; 
v___x_2165_ = 57;
v___x_2166_ = lean_uint8_dec_le(v_c_2111_, v___x_2165_);
if (v___x_2166_ == 0)
{
goto v___jp_2158_;
}
else
{
return v___x_2166_;
}
}
v___jp_2112_:
{
uint8_t v___x_2113_; uint8_t v___x_2114_; 
v___x_2113_ = 45;
v___x_2114_ = lean_uint8_dec_eq(v_c_2111_, v___x_2113_);
if (v___x_2114_ == 0)
{
uint8_t v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = 46;
v___x_2116_ = lean_uint8_dec_eq(v_c_2111_, v___x_2115_);
if (v___x_2116_ == 0)
{
uint8_t v___x_2117_; uint8_t v___x_2118_; 
v___x_2117_ = 95;
v___x_2118_ = lean_uint8_dec_eq(v_c_2111_, v___x_2117_);
if (v___x_2118_ == 0)
{
uint8_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = 126;
v___x_2120_ = lean_uint8_dec_eq(v_c_2111_, v___x_2119_);
if (v___x_2120_ == 0)
{
uint8_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = 33;
v___x_2122_ = lean_uint8_dec_eq(v_c_2111_, v___x_2121_);
if (v___x_2122_ == 0)
{
uint8_t v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = 36;
v___x_2124_ = lean_uint8_dec_eq(v_c_2111_, v___x_2123_);
if (v___x_2124_ == 0)
{
uint8_t v___x_2125_; uint8_t v___x_2126_; 
v___x_2125_ = 38;
v___x_2126_ = lean_uint8_dec_eq(v_c_2111_, v___x_2125_);
if (v___x_2126_ == 0)
{
uint8_t v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = 39;
v___x_2128_ = lean_uint8_dec_eq(v_c_2111_, v___x_2127_);
if (v___x_2128_ == 0)
{
uint8_t v___x_2129_; uint8_t v___x_2130_; 
v___x_2129_ = 40;
v___x_2130_ = lean_uint8_dec_eq(v_c_2111_, v___x_2129_);
if (v___x_2130_ == 0)
{
uint8_t v___x_2131_; uint8_t v___x_2132_; 
v___x_2131_ = 41;
v___x_2132_ = lean_uint8_dec_eq(v_c_2111_, v___x_2131_);
if (v___x_2132_ == 0)
{
uint8_t v___x_2133_; uint8_t v___x_2134_; 
v___x_2133_ = 42;
v___x_2134_ = lean_uint8_dec_eq(v_c_2111_, v___x_2133_);
if (v___x_2134_ == 0)
{
uint8_t v___x_2135_; uint8_t v___x_2136_; 
v___x_2135_ = 43;
v___x_2136_ = lean_uint8_dec_eq(v_c_2111_, v___x_2135_);
if (v___x_2136_ == 0)
{
uint8_t v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = 44;
v___x_2138_ = lean_uint8_dec_eq(v_c_2111_, v___x_2137_);
if (v___x_2138_ == 0)
{
uint8_t v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = 59;
v___x_2140_ = lean_uint8_dec_eq(v_c_2111_, v___x_2139_);
if (v___x_2140_ == 0)
{
uint8_t v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = 61;
v___x_2142_ = lean_uint8_dec_eq(v_c_2111_, v___x_2141_);
if (v___x_2142_ == 0)
{
uint8_t v___x_2143_; uint8_t v___x_2144_; 
v___x_2143_ = 58;
v___x_2144_ = lean_uint8_dec_eq(v_c_2111_, v___x_2143_);
if (v___x_2144_ == 0)
{
uint8_t v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = 64;
v___x_2146_ = lean_uint8_dec_eq(v_c_2111_, v___x_2145_);
if (v___x_2146_ == 0)
{
uint8_t v___x_2147_; uint8_t v___x_2148_; 
v___x_2147_ = 47;
v___x_2148_ = lean_uint8_dec_eq(v_c_2111_, v___x_2147_);
if (v___x_2148_ == 0)
{
uint8_t v___x_2149_; uint8_t v___x_2150_; 
v___x_2149_ = 63;
v___x_2150_ = lean_uint8_dec_eq(v_c_2111_, v___x_2149_);
if (v___x_2150_ == 0)
{
uint8_t v___x_2151_; uint8_t v___x_2152_; 
v___x_2151_ = 37;
v___x_2152_ = lean_uint8_dec_eq(v_c_2111_, v___x_2151_);
return v___x_2152_;
}
else
{
return v___x_2150_;
}
}
else
{
return v___x_2148_;
}
}
else
{
return v___x_2146_;
}
}
else
{
return v___x_2144_;
}
}
else
{
return v___x_2142_;
}
}
else
{
return v___x_2140_;
}
}
else
{
return v___x_2138_;
}
}
else
{
return v___x_2136_;
}
}
else
{
return v___x_2134_;
}
}
else
{
return v___x_2132_;
}
}
else
{
return v___x_2130_;
}
}
else
{
return v___x_2128_;
}
}
else
{
return v___x_2126_;
}
}
else
{
return v___x_2124_;
}
}
else
{
return v___x_2122_;
}
}
else
{
return v___x_2120_;
}
}
else
{
return v___x_2118_;
}
}
else
{
return v___x_2116_;
}
}
else
{
return v___x_2114_;
}
}
v___jp_2153_:
{
uint8_t v___x_2154_; uint8_t v___x_2155_; 
v___x_2154_ = 65;
v___x_2155_ = lean_uint8_dec_le(v___x_2154_, v_c_2111_);
if (v___x_2155_ == 0)
{
goto v___jp_2112_;
}
else
{
uint8_t v___x_2156_; uint8_t v___x_2157_; 
v___x_2156_ = 90;
v___x_2157_ = lean_uint8_dec_le(v_c_2111_, v___x_2156_);
if (v___x_2157_ == 0)
{
goto v___jp_2112_;
}
else
{
return v___x_2157_;
}
}
}
v___jp_2158_:
{
uint8_t v___x_2159_; uint8_t v___x_2160_; 
v___x_2159_ = 97;
v___x_2160_ = lean_uint8_dec_le(v___x_2159_, v_c_2111_);
if (v___x_2160_ == 0)
{
goto v___jp_2153_;
}
else
{
uint8_t v___x_2161_; uint8_t v___x_2162_; 
v___x_2161_ = 122;
v___x_2162_ = lean_uint8_dec_le(v_c_2111_, v___x_2161_);
if (v___x_2162_ == 0)
{
goto v___jp_2153_;
}
else
{
return v___x_2162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0___boxed(lean_object* v_c_2167_){
_start:
{
uint8_t v_c_boxed_2168_; uint8_t v_res_2169_; lean_object* v_r_2170_; 
v_c_boxed_2168_ = lean_unbox(v_c_2167_);
v_res_2169_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0(v_c_boxed_2168_);
v_r_2170_ = lean_box(v_res_2169_);
return v_r_2170_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v_a_2173_, lean_object* v_b_2174_){
_start:
{
lean_object* v_it_2176_; 
if (!lean_is_scalar(v_a_2173_))
{
lean_object* v_currPos_2180_; lean_object* v_searcher_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2207_; 
v_currPos_2180_ = lean_ctor_get(v_a_2173_, 0);
v_searcher_2181_ = lean_ctor_get(v_a_2173_, 1);
v_isSharedCheck_2207_ = !lean_is_exclusive(v_a_2173_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2183_ = v_a_2173_;
v_isShared_2184_ = v_isSharedCheck_2207_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_searcher_2181_);
lean_inc(v_currPos_2180_);
lean_dec(v_a_2173_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2207_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v_str_2185_; lean_object* v_startInclusive_2186_; lean_object* v_endExclusive_2187_; lean_object* v___x_2188_; uint8_t v_decide_2189_; 
v_str_2185_ = lean_ctor_get(v___x_2171_, 0);
v_startInclusive_2186_ = lean_ctor_get(v___x_2171_, 1);
v_endExclusive_2187_ = lean_ctor_get(v___x_2171_, 2);
v___x_2188_ = lean_nat_sub(v_endExclusive_2187_, v_startInclusive_2186_);
v_decide_2189_ = lean_nat_dec_eq(v_searcher_2181_, v___x_2188_);
lean_dec(v___x_2188_);
if (v_decide_2189_ == 0)
{
uint32_t v___x_2190_; lean_object* v___x_2191_; uint32_t v___x_2192_; uint8_t v___x_2193_; 
v___x_2190_ = 38;
v___x_2191_ = lean_nat_add(v_startInclusive_2186_, v_searcher_2181_);
v___x_2192_ = lean_string_utf8_get_fast(v_str_2185_, v___x_2191_);
v___x_2193_ = lean_uint32_dec_eq(v___x_2192_, v___x_2190_);
if (v___x_2193_ == 0)
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2197_; 
lean_dec(v_searcher_2181_);
v___x_2194_ = lean_string_utf8_next_fast(v_str_2185_, v___x_2191_);
lean_dec(v___x_2191_);
v___x_2195_ = lean_nat_sub(v___x_2194_, v_startInclusive_2186_);
if (v_isShared_2184_ == 0)
{
lean_ctor_set(v___x_2183_, 1, v___x_2195_);
v___x_2197_ = v___x_2183_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v_currPos_2180_);
lean_ctor_set(v_reuseFailAlloc_2199_, 1, v___x_2195_);
v___x_2197_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
v_a_2173_ = v___x_2197_;
goto _start;
}
}
else
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v_nextIt_2204_; 
lean_dec(v_currPos_2180_);
v___x_2200_ = lean_string_utf8_next_fast(v_str_2185_, v___x_2191_);
v___x_2201_ = lean_nat_sub(v___x_2200_, v___x_2191_);
lean_dec(v___x_2191_);
v___x_2202_ = lean_nat_add(v_searcher_2181_, v___x_2201_);
lean_dec(v___x_2201_);
lean_dec(v_searcher_2181_);
lean_inc(v___x_2202_);
if (v_isShared_2184_ == 0)
{
lean_ctor_set(v___x_2183_, 1, v___x_2202_);
lean_ctor_set(v___x_2183_, 0, v___x_2202_);
v_nextIt_2204_ = v___x_2183_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v___x_2202_);
lean_ctor_set(v_reuseFailAlloc_2205_, 1, v___x_2202_);
v_nextIt_2204_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
v_it_2176_ = v_nextIt_2204_;
goto v___jp_2175_;
}
}
}
else
{
lean_object* v___x_2206_; 
lean_del_object(v___x_2183_);
lean_dec(v_searcher_2181_);
lean_dec(v_currPos_2180_);
v___x_2206_ = lean_box(1);
v_it_2176_ = v___x_2206_;
goto v___jp_2175_;
}
}
}
else
{
return v_b_2174_;
}
v___jp_2175_:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = lean_unsigned_to_nat(1u);
v___x_2178_ = lean_nat_add(v_b_2174_, v___x_2177_);
lean_dec(v_b_2174_);
v_a_2173_ = v_it_2176_;
v_b_2174_ = v___x_2178_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg___boxed(lean_object* v___x_2208_, lean_object* v___x_2209_, lean_object* v_a_2210_, lean_object* v_b_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2208_, v___x_2209_, v_a_2210_, v_b_2211_);
lean_dec(v___x_2209_);
lean_dec_ref(v___x_2208_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(lean_object* v___x_2213_, lean_object* v___x_2214_, lean_object* v___x_2215_, lean_object* v_a_2216_, lean_object* v_b_2217_){
_start:
{
lean_object* v_it_2219_; 
if (!lean_is_scalar(v_a_2216_))
{
lean_object* v_currPos_2223_; lean_object* v_searcher_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2250_; 
v_currPos_2223_ = lean_ctor_get(v_a_2216_, 0);
v_searcher_2224_ = lean_ctor_get(v_a_2216_, 1);
v_isSharedCheck_2250_ = !lean_is_exclusive(v_a_2216_);
if (v_isSharedCheck_2250_ == 0)
{
v___x_2226_ = v_a_2216_;
v_isShared_2227_ = v_isSharedCheck_2250_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_searcher_2224_);
lean_inc(v_currPos_2223_);
lean_dec(v_a_2216_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2250_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
lean_object* v_str_2228_; lean_object* v_startInclusive_2229_; lean_object* v_endExclusive_2230_; lean_object* v___x_2231_; uint8_t v_decide_2232_; 
v_str_2228_ = lean_ctor_get(v___x_2214_, 0);
v_startInclusive_2229_ = lean_ctor_get(v___x_2214_, 1);
v_endExclusive_2230_ = lean_ctor_get(v___x_2214_, 2);
v___x_2231_ = lean_nat_sub(v_endExclusive_2230_, v_startInclusive_2229_);
v_decide_2232_ = lean_nat_dec_eq(v_searcher_2224_, v___x_2231_);
lean_dec(v___x_2231_);
if (v_decide_2232_ == 0)
{
lean_object* v___x_2233_; uint32_t v___x_2234_; uint32_t v___x_2235_; uint8_t v___x_2236_; 
v___x_2233_ = lean_nat_add(v_startInclusive_2229_, v_searcher_2224_);
v___x_2234_ = lean_string_utf8_get_fast(v_str_2228_, v___x_2233_);
v___x_2235_ = 38;
v___x_2236_ = lean_uint32_dec_eq(v___x_2234_, v___x_2235_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2240_; 
lean_dec(v_searcher_2224_);
v___x_2237_ = lean_string_utf8_next_fast(v_str_2228_, v___x_2233_);
lean_dec(v___x_2233_);
v___x_2238_ = lean_nat_sub(v___x_2237_, v_startInclusive_2229_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 1, v___x_2238_);
v___x_2240_ = v___x_2226_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_currPos_2223_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v___x_2238_);
v___x_2240_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
lean_object* v___x_2241_; 
v___x_2241_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2214_, v___x_2215_, v___x_2240_, v_b_2217_);
return v___x_2241_;
}
}
else
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v_nextIt_2247_; 
lean_dec(v_currPos_2223_);
v___x_2243_ = lean_string_utf8_next_fast(v_str_2228_, v___x_2233_);
v___x_2244_ = lean_nat_sub(v___x_2243_, v___x_2233_);
lean_dec(v___x_2233_);
v___x_2245_ = lean_nat_add(v_searcher_2224_, v___x_2244_);
lean_dec(v___x_2244_);
lean_dec(v_searcher_2224_);
lean_inc(v___x_2245_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 1, v___x_2245_);
lean_ctor_set(v___x_2226_, 0, v___x_2245_);
v_nextIt_2247_ = v___x_2226_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v___x_2245_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v___x_2245_);
v_nextIt_2247_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
v_it_2219_ = v_nextIt_2247_;
goto v___jp_2218_;
}
}
}
else
{
lean_object* v___x_2249_; 
lean_del_object(v___x_2226_);
lean_dec(v_searcher_2224_);
lean_dec(v_currPos_2223_);
v___x_2249_ = lean_box(1);
v_it_2219_ = v___x_2249_;
goto v___jp_2218_;
}
}
}
else
{
return v_b_2217_;
}
v___jp_2218_:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = lean_unsigned_to_nat(1u);
v___x_2221_ = lean_nat_add(v_b_2217_, v___x_2220_);
lean_dec(v_b_2217_);
v___x_2222_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2214_, v___x_2215_, v_it_2219_, v___x_2221_);
return v___x_2222_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg___boxed(lean_object* v___x_2251_, lean_object* v___x_2252_, lean_object* v___x_2253_, lean_object* v_a_2254_, lean_object* v_b_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2251_, v___x_2252_, v___x_2253_, v_a_2254_, v_b_2255_);
lean_dec(v___x_2253_);
lean_dec_ref(v___x_2252_);
lean_dec_ref(v___x_2251_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(lean_object* v_out_2257_, lean_object* v_a_2258_, lean_object* v_b_2259_){
_start:
{
if (!lean_is_scalar(v_a_2258_))
{
lean_object* v_currPos_2260_; lean_object* v_searcher_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2300_; 
v_currPos_2260_ = lean_ctor_get(v_a_2258_, 0);
v_searcher_2261_ = lean_ctor_get(v_a_2258_, 1);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_a_2258_);
if (v_isSharedCheck_2300_ == 0)
{
v___x_2263_ = v_a_2258_;
v_isShared_2264_ = v_isSharedCheck_2300_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_searcher_2261_);
lean_inc(v_currPos_2260_);
lean_dec(v_a_2258_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2300_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v_str_2265_; lean_object* v_startInclusive_2266_; lean_object* v_endExclusive_2267_; lean_object* v_it_2269_; lean_object* v_startInclusive_2270_; lean_object* v_endExclusive_2271_; lean_object* v___x_2278_; uint8_t v_decide_2279_; 
v_str_2265_ = lean_ctor_get(v_out_2257_, 0);
v_startInclusive_2266_ = lean_ctor_get(v_out_2257_, 1);
v_endExclusive_2267_ = lean_ctor_get(v_out_2257_, 2);
v___x_2278_ = lean_nat_sub(v_endExclusive_2267_, v_startInclusive_2266_);
v_decide_2279_ = lean_nat_dec_eq(v_searcher_2261_, v___x_2278_);
if (v_decide_2279_ == 0)
{
uint32_t v___x_2280_; lean_object* v___x_2281_; uint32_t v___x_2282_; uint8_t v___x_2283_; 
lean_dec(v___x_2278_);
v___x_2280_ = 61;
v___x_2281_ = lean_nat_add(v_startInclusive_2266_, v_searcher_2261_);
v___x_2282_ = lean_string_utf8_get_fast(v_str_2265_, v___x_2281_);
v___x_2283_ = lean_uint32_dec_eq(v___x_2282_, v___x_2280_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
lean_dec(v_searcher_2261_);
v___x_2284_ = lean_string_utf8_next_fast(v_str_2265_, v___x_2281_);
lean_dec(v___x_2281_);
v___x_2285_ = lean_nat_sub(v___x_2284_, v_startInclusive_2266_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 1, v___x_2285_);
v___x_2287_ = v___x_2263_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_currPos_2260_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
v_a_2258_ = v___x_2287_;
goto _start;
}
}
else
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v_slice_2293_; lean_object* v_nextIt_2295_; 
v___x_2290_ = lean_string_utf8_next_fast(v_str_2265_, v___x_2281_);
v___x_2291_ = lean_nat_sub(v___x_2290_, v___x_2281_);
lean_dec(v___x_2281_);
v___x_2292_ = lean_nat_add(v_searcher_2261_, v___x_2291_);
lean_dec(v___x_2291_);
v_slice_2293_ = l_String_Slice_subslice_x21(v_out_2257_, v_currPos_2260_, v_searcher_2261_);
lean_inc(v___x_2292_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 1, v___x_2292_);
lean_ctor_set(v___x_2263_, 0, v___x_2292_);
v_nextIt_2295_ = v___x_2263_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v___x_2292_);
lean_ctor_set(v_reuseFailAlloc_2298_, 1, v___x_2292_);
v_nextIt_2295_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
lean_object* v_startInclusive_2296_; lean_object* v_endExclusive_2297_; 
v_startInclusive_2296_ = lean_ctor_get(v_slice_2293_, 0);
lean_inc(v_startInclusive_2296_);
v_endExclusive_2297_ = lean_ctor_get(v_slice_2293_, 1);
lean_inc(v_endExclusive_2297_);
lean_dec_ref(v_slice_2293_);
v_it_2269_ = v_nextIt_2295_;
v_startInclusive_2270_ = v_startInclusive_2296_;
v_endExclusive_2271_ = v_endExclusive_2297_;
goto v___jp_2268_;
}
}
}
else
{
lean_object* v___x_2299_; 
lean_del_object(v___x_2263_);
lean_dec(v_searcher_2261_);
v___x_2299_ = lean_box(1);
v_it_2269_ = v___x_2299_;
v_startInclusive_2270_ = v_currPos_2260_;
v_endExclusive_2271_ = v___x_2278_;
goto v___jp_2268_;
}
v___jp_2268_:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2272_ = lean_nat_add(v_startInclusive_2266_, v_startInclusive_2270_);
lean_dec(v_startInclusive_2270_);
v___x_2273_ = lean_nat_add(v_startInclusive_2266_, v_endExclusive_2271_);
lean_dec(v_endExclusive_2271_);
lean_inc_ref(v_str_2265_);
v___x_2274_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2274_, 0, v_str_2265_);
lean_ctor_set(v___x_2274_, 1, v___x_2272_);
lean_ctor_set(v___x_2274_, 2, v___x_2273_);
v___x_2275_ = l_String_Slice_toString(v___x_2274_);
lean_dec_ref_known(v___x_2274_, 3);
v___x_2276_ = lean_array_push(v_b_2259_, v___x_2275_);
v_a_2258_ = v_it_2269_;
v_b_2259_ = v___x_2276_;
goto _start;
}
}
}
else
{
return v_b_2259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg___boxed(lean_object* v_out_2301_, lean_object* v_a_2302_, lean_object* v_b_2303_){
_start:
{
lean_object* v_res_2304_; 
v_res_2304_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v_out_2301_, v_a_2302_, v_b_2303_);
lean_dec_ref(v_out_2301_);
return v_res_2304_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(lean_object* v___x_2308_, lean_object* v___x_2309_, lean_object* v___x_2310_, lean_object* v_a_2311_, lean_object* v_b_2312_){
_start:
{
lean_object* v_it_2314_; lean_object* v_startInclusive_2315_; lean_object* v_endExclusive_2316_; 
if (!lean_is_scalar(v_a_2311_))
{
lean_object* v_currPos_2341_; lean_object* v_searcher_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2371_; 
v_currPos_2341_ = lean_ctor_get(v_a_2311_, 0);
v_searcher_2342_ = lean_ctor_get(v_a_2311_, 1);
v_isSharedCheck_2371_ = !lean_is_exclusive(v_a_2311_);
if (v_isSharedCheck_2371_ == 0)
{
v___x_2344_ = v_a_2311_;
v_isShared_2345_ = v_isSharedCheck_2371_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_searcher_2342_);
lean_inc(v_currPos_2341_);
lean_dec(v_a_2311_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2371_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v_str_2346_; lean_object* v_startInclusive_2347_; lean_object* v_endExclusive_2348_; lean_object* v___x_2349_; uint8_t v_decide_2350_; 
v_str_2346_ = lean_ctor_get(v___x_2309_, 0);
v_startInclusive_2347_ = lean_ctor_get(v___x_2309_, 1);
v_endExclusive_2348_ = lean_ctor_get(v___x_2309_, 2);
v___x_2349_ = lean_nat_sub(v_endExclusive_2348_, v_startInclusive_2347_);
v_decide_2350_ = lean_nat_dec_eq(v_searcher_2342_, v___x_2349_);
lean_dec(v___x_2349_);
if (v_decide_2350_ == 0)
{
uint32_t v___x_2351_; lean_object* v___x_2352_; uint32_t v___x_2353_; uint8_t v___x_2354_; 
v___x_2351_ = 38;
v___x_2352_ = lean_nat_add(v_startInclusive_2347_, v_searcher_2342_);
v___x_2353_ = lean_string_utf8_get_fast(v_str_2346_, v___x_2352_);
v___x_2354_ = lean_uint32_dec_eq(v___x_2353_, v___x_2351_);
if (v___x_2354_ == 0)
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2358_; 
lean_dec(v_searcher_2342_);
v___x_2355_ = lean_string_utf8_next_fast(v_str_2346_, v___x_2352_);
lean_dec(v___x_2352_);
v___x_2356_ = lean_nat_sub(v___x_2355_, v_startInclusive_2347_);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 1, v___x_2356_);
v___x_2358_ = v___x_2344_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v_currPos_2341_);
lean_ctor_set(v_reuseFailAlloc_2360_, 1, v___x_2356_);
v___x_2358_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
v_a_2311_ = v___x_2358_;
goto _start;
}
}
else
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v_slice_2364_; lean_object* v_nextIt_2366_; 
v___x_2361_ = lean_string_utf8_next_fast(v_str_2346_, v___x_2352_);
v___x_2362_ = lean_nat_sub(v___x_2361_, v___x_2352_);
lean_dec(v___x_2352_);
v___x_2363_ = lean_nat_add(v_searcher_2342_, v___x_2362_);
lean_dec(v___x_2362_);
v_slice_2364_ = l_String_Slice_subslice_x21(v___x_2309_, v_currPos_2341_, v_searcher_2342_);
lean_inc(v___x_2363_);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 1, v___x_2363_);
lean_ctor_set(v___x_2344_, 0, v___x_2363_);
v_nextIt_2366_ = v___x_2344_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v___x_2363_);
v_nextIt_2366_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
lean_object* v_startInclusive_2367_; lean_object* v_endExclusive_2368_; 
v_startInclusive_2367_ = lean_ctor_get(v_slice_2364_, 0);
lean_inc(v_startInclusive_2367_);
v_endExclusive_2368_ = lean_ctor_get(v_slice_2364_, 1);
lean_inc(v_endExclusive_2368_);
lean_dec_ref(v_slice_2364_);
v_it_2314_ = v_nextIt_2366_;
v_startInclusive_2315_ = v_startInclusive_2367_;
v_endExclusive_2316_ = v_endExclusive_2368_;
goto v___jp_2313_;
}
}
}
else
{
lean_object* v___x_2370_; 
lean_del_object(v___x_2344_);
lean_dec(v_searcher_2342_);
v___x_2370_ = lean_box(1);
lean_inc(v___x_2310_);
v_it_2314_ = v___x_2370_;
v_startInclusive_2315_ = v_currPos_2341_;
v_endExclusive_2316_ = v___x_2310_;
goto v___jp_2313_;
}
}
}
else
{
lean_object* v___x_2372_; 
lean_dec(v___x_2310_);
lean_dec_ref(v___x_2308_);
v___x_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2372_, 0, v_b_2312_);
return v___x_2372_;
}
v___jp_2313_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
lean_inc_ref(v___x_2308_);
v___x_2317_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2308_);
lean_ctor_set(v___x_2317_, 1, v_startInclusive_2315_);
lean_ctor_set(v___x_2317_, 2, v_endExclusive_2316_);
v___x_2318_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
v___x_2319_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0));
v___x_2320_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v___x_2317_, v___x_2318_, v___x_2319_);
lean_dec_ref_known(v___x_2317_, 3);
v___x_2321_ = lean_array_to_list(v___x_2320_);
if (!lean_is_scalar(v___x_2321_))
{
lean_object* v_tail_2323_; 
v_tail_2323_ = lean_ctor_get(v___x_2321_, 1);
if (lean_obj_tag(v_tail_2323_) == 0)
{
lean_object* v_head_2324_; lean_object* v___x_2325_; 
v_head_2324_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_head_2324_);
lean_dec_ref_known(v___x_2321_, 2);
v___x_2325_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2324_);
if (!lean_is_scalar(v___x_2325_))
{
lean_object* v_val_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v_val_2327_ = lean_ctor_get(v___x_2325_, 0);
lean_inc(v_val_2327_);
lean_dec_ref_known(v___x_2325_, 1);
v___x_2328_ = lean_box(0);
v___x_2329_ = l_Std_Http_URI_Query_insertEncoded(v_b_2312_, v_val_2327_, v___x_2328_);
v_a_2311_ = v_it_2314_;
v_b_2312_ = v___x_2329_;
goto _start;
}
else
{
lean_object* v___x_2326_; 
lean_dec(v_it_2314_);
lean_dec_ref(v_b_2312_);
lean_dec(v___x_2310_);
lean_dec_ref(v___x_2308_);
v___x_2326_ = lean_box(0);
return v___x_2326_;
}
}
else
{
lean_object* v_head_2331_; lean_object* v___x_2332_; 
lean_inc(v_tail_2323_);
v_head_2331_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_head_2331_);
lean_dec_ref_known(v___x_2321_, 2);
v___x_2332_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2331_);
if (!lean_is_scalar(v___x_2332_))
{
lean_object* v_val_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v_val_2334_ = lean_ctor_get(v___x_2332_, 0);
lean_inc(v_val_2334_);
lean_dec_ref_known(v___x_2332_, 1);
v___x_2335_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1));
v___x_2336_ = l_String_intercalate(v___x_2335_, v_tail_2323_);
v___x_2337_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v___x_2336_);
if (!lean_is_scalar(v___x_2337_))
{
lean_object* v___x_2339_; 
v___x_2339_ = l_Std_Http_URI_Query_insertEncoded(v_b_2312_, v_val_2334_, v___x_2337_);
v_a_2311_ = v_it_2314_;
v_b_2312_ = v___x_2339_;
goto _start;
}
else
{
lean_object* v___x_2338_; 
lean_dec(v_val_2334_);
lean_dec(v_it_2314_);
lean_dec_ref(v_b_2312_);
lean_dec(v___x_2310_);
lean_dec_ref(v___x_2308_);
v___x_2338_ = lean_box(0);
return v___x_2338_;
}
}
else
{
lean_object* v___x_2333_; 
lean_dec(v_tail_2323_);
lean_dec(v_it_2314_);
lean_dec_ref(v_b_2312_);
lean_dec(v___x_2310_);
lean_dec_ref(v___x_2308_);
v___x_2333_ = lean_box(0);
return v___x_2333_;
}
}
}
else
{
v_a_2311_ = v_it_2314_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___boxed(lean_object* v___x_2373_, lean_object* v___x_2374_, lean_object* v___x_2375_, lean_object* v_a_2376_, lean_object* v_b_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2373_, v___x_2374_, v___x_2375_, v_a_2376_, v_b_2377_);
lean_dec_ref(v___x_2374_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(lean_object* v___x_2379_, lean_object* v___x_2380_, lean_object* v___x_2381_, lean_object* v_a_2382_, lean_object* v_b_2383_){
_start:
{
lean_object* v_it_2385_; lean_object* v_startInclusive_2386_; lean_object* v_endExclusive_2387_; 
if (!lean_is_scalar(v_a_2382_))
{
lean_object* v_currPos_2412_; lean_object* v_searcher_2413_; lean_object* v___x_2415_; uint8_t v_isShared_2416_; uint8_t v_isSharedCheck_2442_; 
v_currPos_2412_ = lean_ctor_get(v_a_2382_, 0);
v_searcher_2413_ = lean_ctor_get(v_a_2382_, 1);
v_isSharedCheck_2442_ = !lean_is_exclusive(v_a_2382_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2415_ = v_a_2382_;
v_isShared_2416_ = v_isSharedCheck_2442_;
goto v_resetjp_2414_;
}
else
{
lean_inc(v_searcher_2413_);
lean_inc(v_currPos_2412_);
lean_dec(v_a_2382_);
v___x_2415_ = lean_box(0);
v_isShared_2416_ = v_isSharedCheck_2442_;
goto v_resetjp_2414_;
}
v_resetjp_2414_:
{
lean_object* v_str_2417_; lean_object* v_startInclusive_2418_; lean_object* v_endExclusive_2419_; lean_object* v___x_2420_; uint8_t v_decide_2421_; 
v_str_2417_ = lean_ctor_get(v___x_2380_, 0);
v_startInclusive_2418_ = lean_ctor_get(v___x_2380_, 1);
v_endExclusive_2419_ = lean_ctor_get(v___x_2380_, 2);
v___x_2420_ = lean_nat_sub(v_endExclusive_2419_, v_startInclusive_2418_);
v_decide_2421_ = lean_nat_dec_eq(v_searcher_2413_, v___x_2420_);
lean_dec(v___x_2420_);
if (v_decide_2421_ == 0)
{
lean_object* v___x_2422_; uint32_t v___x_2423_; uint32_t v___x_2424_; uint8_t v___x_2425_; 
v___x_2422_ = lean_nat_add(v_startInclusive_2418_, v_searcher_2413_);
v___x_2423_ = lean_string_utf8_get_fast(v_str_2417_, v___x_2422_);
v___x_2424_ = 38;
v___x_2425_ = lean_uint32_dec_eq(v___x_2423_, v___x_2424_);
if (v___x_2425_ == 0)
{
lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
lean_dec(v_searcher_2413_);
v___x_2426_ = lean_string_utf8_next_fast(v_str_2417_, v___x_2422_);
lean_dec(v___x_2422_);
v___x_2427_ = lean_nat_sub(v___x_2426_, v_startInclusive_2418_);
if (v_isShared_2416_ == 0)
{
lean_ctor_set(v___x_2415_, 1, v___x_2427_);
v___x_2429_ = v___x_2415_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_currPos_2412_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2430_; 
v___x_2430_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2379_, v___x_2380_, v___x_2381_, v___x_2429_, v_b_2383_);
return v___x_2430_;
}
}
else
{
lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v_slice_2435_; lean_object* v_nextIt_2437_; 
v___x_2432_ = lean_string_utf8_next_fast(v_str_2417_, v___x_2422_);
v___x_2433_ = lean_nat_sub(v___x_2432_, v___x_2422_);
lean_dec(v___x_2422_);
v___x_2434_ = lean_nat_add(v_searcher_2413_, v___x_2433_);
lean_dec(v___x_2433_);
v_slice_2435_ = l_String_Slice_subslice_x21(v___x_2380_, v_currPos_2412_, v_searcher_2413_);
lean_inc(v___x_2434_);
if (v_isShared_2416_ == 0)
{
lean_ctor_set(v___x_2415_, 1, v___x_2434_);
lean_ctor_set(v___x_2415_, 0, v___x_2434_);
v_nextIt_2437_ = v___x_2415_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v___x_2434_);
v_nextIt_2437_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v_startInclusive_2438_; lean_object* v_endExclusive_2439_; 
v_startInclusive_2438_ = lean_ctor_get(v_slice_2435_, 0);
lean_inc(v_startInclusive_2438_);
v_endExclusive_2439_ = lean_ctor_get(v_slice_2435_, 1);
lean_inc(v_endExclusive_2439_);
lean_dec_ref(v_slice_2435_);
v_it_2385_ = v_nextIt_2437_;
v_startInclusive_2386_ = v_startInclusive_2438_;
v_endExclusive_2387_ = v_endExclusive_2439_;
goto v___jp_2384_;
}
}
}
else
{
lean_object* v___x_2441_; 
lean_del_object(v___x_2415_);
lean_dec(v_searcher_2413_);
v___x_2441_ = lean_box(1);
lean_inc(v___x_2381_);
v_it_2385_ = v___x_2441_;
v_startInclusive_2386_ = v_currPos_2412_;
v_endExclusive_2387_ = v___x_2381_;
goto v___jp_2384_;
}
}
}
else
{
lean_object* v___x_2443_; 
lean_dec(v___x_2381_);
lean_dec_ref(v___x_2379_);
v___x_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_b_2383_);
return v___x_2443_;
}
v___jp_2384_:
{
lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; 
lean_inc_ref(v___x_2379_);
v___x_2388_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2379_);
lean_ctor_set(v___x_2388_, 1, v_startInclusive_2386_);
lean_ctor_set(v___x_2388_, 2, v_endExclusive_2387_);
v___x_2389_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
v___x_2390_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0));
v___x_2391_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v___x_2388_, v___x_2389_, v___x_2390_);
lean_dec_ref_known(v___x_2388_, 3);
v___x_2392_ = lean_array_to_list(v___x_2391_);
if (!lean_is_scalar(v___x_2392_))
{
lean_object* v_tail_2394_; 
v_tail_2394_ = lean_ctor_get(v___x_2392_, 1);
if (lean_obj_tag(v_tail_2394_) == 0)
{
lean_object* v_head_2395_; lean_object* v___x_2396_; 
v_head_2395_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_head_2395_);
lean_dec_ref_known(v___x_2392_, 2);
v___x_2396_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2395_);
if (!lean_is_scalar(v___x_2396_))
{
lean_object* v_val_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v_val_2398_ = lean_ctor_get(v___x_2396_, 0);
lean_inc(v_val_2398_);
lean_dec_ref_known(v___x_2396_, 1);
v___x_2399_ = lean_box(0);
v___x_2400_ = l_Std_Http_URI_Query_insertEncoded(v_b_2383_, v_val_2398_, v___x_2399_);
v___x_2401_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2379_, v___x_2380_, v___x_2381_, v_it_2385_, v___x_2400_);
return v___x_2401_;
}
else
{
lean_object* v___x_2397_; 
lean_dec(v_it_2385_);
lean_dec_ref(v_b_2383_);
lean_dec(v___x_2381_);
lean_dec_ref(v___x_2379_);
v___x_2397_ = lean_box(0);
return v___x_2397_;
}
}
else
{
lean_object* v_head_2402_; lean_object* v___x_2403_; 
lean_inc(v_tail_2394_);
v_head_2402_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_head_2402_);
lean_dec_ref_known(v___x_2392_, 2);
v___x_2403_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2402_);
if (!lean_is_scalar(v___x_2403_))
{
lean_object* v_val_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v_val_2405_ = lean_ctor_get(v___x_2403_, 0);
lean_inc(v_val_2405_);
lean_dec_ref_known(v___x_2403_, 1);
v___x_2406_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1));
v___x_2407_ = l_String_intercalate(v___x_2406_, v_tail_2394_);
v___x_2408_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v___x_2407_);
if (!lean_is_scalar(v___x_2408_))
{
lean_object* v___x_2410_; lean_object* v___x_2411_; 
v___x_2410_ = l_Std_Http_URI_Query_insertEncoded(v_b_2383_, v_val_2405_, v___x_2408_);
v___x_2411_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2379_, v___x_2380_, v___x_2381_, v_it_2385_, v___x_2410_);
return v___x_2411_;
}
else
{
lean_object* v___x_2409_; 
lean_dec(v_val_2405_);
lean_dec(v_it_2385_);
lean_dec_ref(v_b_2383_);
lean_dec(v___x_2381_);
lean_dec_ref(v___x_2379_);
v___x_2409_ = lean_box(0);
return v___x_2409_;
}
}
else
{
lean_object* v___x_2404_; 
lean_dec(v_tail_2394_);
lean_dec(v_it_2385_);
lean_dec_ref(v_b_2383_);
lean_dec(v___x_2381_);
lean_dec_ref(v___x_2379_);
v___x_2404_ = lean_box(0);
return v___x_2404_;
}
}
}
else
{
lean_object* v___x_2393_; 
v___x_2393_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2379_, v___x_2380_, v___x_2381_, v_it_2385_, v_b_2383_);
return v___x_2393_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg___boxed(lean_object* v___x_2444_, lean_object* v___x_2445_, lean_object* v___x_2446_, lean_object* v_a_2447_, lean_object* v_b_2448_){
_start:
{
lean_object* v_res_2449_; 
v_res_2449_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2444_, v___x_2445_, v___x_2446_, v_a_2447_, v_b_2448_);
lean_dec_ref(v___x_2445_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(lean_object* v_config_2455_, lean_object* v_a_2456_){
_start:
{
lean_object* v_maxQueryLength_2457_; lean_object* v_maxQueryParams_2458_; lean_object* v___f_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v_snd_2462_; lean_object* v_fst_2463_; lean_object* v_fst_2464_; lean_object* v_array_2465_; lean_object* v_idx_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2516_; 
v_maxQueryLength_2457_ = lean_ctor_get(v_config_2455_, 4);
v_maxQueryParams_2458_ = lean_ctor_get(v_config_2455_, 8);
v___f_2459_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0));
v___x_2460_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_2456_);
v___x_2461_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_2459_, v_maxQueryLength_2457_, v___x_2460_, v_a_2456_);
v_snd_2462_ = lean_ctor_get(v___x_2461_, 1);
lean_inc(v_snd_2462_);
v_fst_2463_ = lean_ctor_get(v___x_2461_, 0);
lean_inc(v_fst_2463_);
lean_dec_ref(v___x_2461_);
v_fst_2464_ = lean_ctor_get(v_snd_2462_, 0);
lean_inc(v_fst_2464_);
lean_dec(v_snd_2462_);
v_array_2465_ = lean_ctor_get(v_a_2456_, 0);
v_idx_2466_ = lean_ctor_get(v_a_2456_, 1);
v_isSharedCheck_2516_ = !lean_is_exclusive(v_a_2456_);
if (v_isSharedCheck_2516_ == 0)
{
v___x_2468_ = v_a_2456_;
v_isShared_2469_ = v_isSharedCheck_2516_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_idx_2466_);
lean_inc(v_array_2465_);
lean_dec(v_a_2456_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2516_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v_lower_2471_; lean_object* v_upper_2472_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___y_2513_; uint8_t v___x_2515_; 
v___x_2510_ = lean_nat_add(v_idx_2466_, v_fst_2463_);
lean_dec(v_fst_2463_);
v___x_2511_ = lean_byte_array_size(v_array_2465_);
v___x_2515_ = lean_nat_dec_le(v_idx_2466_, v___x_2460_);
if (v___x_2515_ == 0)
{
v___y_2513_ = v_idx_2466_;
goto v___jp_2512_;
}
else
{
lean_dec(v_idx_2466_);
v___y_2513_ = v___x_2460_;
goto v___jp_2512_;
}
v___jp_2470_:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; uint8_t v___x_2475_; 
v___x_2473_ = l_ByteArray_toByteSlice(v_array_2465_, v_lower_2471_, v_upper_2472_);
v___x_2474_ = l_ByteSlice_toByteArray(v___x_2473_);
lean_dec_ref(v___x_2473_);
v___x_2475_ = lean_string_validate_utf8(v___x_2474_);
if (v___x_2475_ == 0)
{
lean_object* v___x_2476_; lean_object* v___x_2478_; 
lean_dec_ref(v___x_2474_);
v___x_2476_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2));
if (v_isShared_2469_ == 0)
{
lean_ctor_set_tag(v___x_2468_, 1);
lean_ctor_set(v___x_2468_, 1, v___x_2476_);
lean_ctor_set(v___x_2468_, 0, v_fst_2464_);
v___x_2478_ = v___x_2468_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2479_, 1, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
else
{
lean_object* v___x_2480_; lean_object* v___x_2481_; uint8_t v___x_2482_; 
v___x_2480_ = lean_string_from_utf8_unchecked(v___x_2474_);
v___x_2481_ = lean_string_utf8_byte_size(v___x_2480_);
v___x_2482_ = lean_nat_dec_eq(v___x_2481_, v___x_2460_);
if (v___x_2482_ == 0)
{
lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; uint8_t v___x_2486_; 
lean_inc_ref(v___x_2480_);
v___x_2483_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2480_);
lean_ctor_set(v___x_2483_, 1, v___x_2460_);
lean_ctor_set(v___x_2483_, 2, v___x_2481_);
v___x_2484_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0);
v___x_2485_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2480_, v___x_2483_, v___x_2481_, v___x_2484_, v___x_2460_);
v___x_2486_ = lean_nat_dec_lt(v_maxQueryParams_2458_, v___x_2485_);
lean_dec(v___x_2485_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2487_; lean_object* v___x_2488_; 
v___x_2487_ = l_Std_Http_URI_Query_empty;
v___x_2488_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2480_, v___x_2483_, v___x_2481_, v___x_2484_, v___x_2487_);
lean_dec_ref_known(v___x_2483_, 3);
if (lean_obj_tag(v___x_2488_) == 1)
{
lean_object* v_val_2489_; lean_object* v___x_2491_; 
v_val_2489_ = lean_ctor_get(v___x_2488_, 0);
lean_inc(v_val_2489_);
lean_dec_ref_known(v___x_2488_, 1);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 1, v_val_2489_);
lean_ctor_set(v___x_2468_, 0, v_fst_2464_);
v___x_2491_ = v___x_2468_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2492_, 1, v_val_2489_);
v___x_2491_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
return v___x_2491_;
}
}
else
{
lean_object* v___x_2493_; lean_object* v___x_2495_; 
lean_dec(v___x_2488_);
v___x_2493_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2));
if (v_isShared_2469_ == 0)
{
lean_ctor_set_tag(v___x_2468_, 1);
lean_ctor_set(v___x_2468_, 1, v___x_2493_);
lean_ctor_set(v___x_2468_, 0, v_fst_2464_);
v___x_2495_ = v___x_2468_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2496_, 1, v___x_2493_);
v___x_2495_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
return v___x_2495_;
}
}
}
else
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
lean_dec_ref_known(v___x_2483_, 3);
lean_dec_ref(v___x_2480_);
v___x_2497_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__3));
v___x_2498_ = l_Nat_reprFast(v_maxQueryParams_2458_);
v___x_2499_ = lean_string_append(v___x_2497_, v___x_2498_);
lean_dec_ref(v___x_2498_);
v___x_2500_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_2501_ = lean_string_append(v___x_2499_, v___x_2500_);
v___x_2502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set_tag(v___x_2468_, 1);
lean_ctor_set(v___x_2468_, 1, v___x_2502_);
lean_ctor_set(v___x_2468_, 0, v_fst_2464_);
v___x_2504_ = v___x_2468_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
else
{
lean_object* v___x_2506_; lean_object* v___x_2508_; 
lean_dec_ref(v___x_2480_);
v___x_2506_ = l_Std_Http_URI_Query_empty;
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 1, v___x_2506_);
lean_ctor_set(v___x_2468_, 0, v_fst_2464_);
v___x_2508_ = v___x_2468_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_fst_2464_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v___x_2506_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
return v___x_2508_;
}
}
}
}
v___jp_2512_:
{
uint8_t v___x_2514_; 
v___x_2514_ = lean_nat_dec_le(v___x_2510_, v___x_2511_);
if (v___x_2514_ == 0)
{
lean_dec(v___x_2510_);
v_lower_2471_ = v___y_2513_;
v_upper_2472_ = v___x_2511_;
goto v___jp_2470_;
}
else
{
v_lower_2471_ = v___y_2513_;
v_upper_2472_ = v___x_2510_;
goto v___jp_2470_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___boxed(lean_object* v_config_2517_, lean_object* v_a_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2517_, v_a_2518_);
lean_dec_ref(v_config_2517_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1(lean_object* v___x_2520_, lean_object* v___x_2521_, lean_object* v___x_2522_, lean_object* v_inst_2523_, lean_object* v_R_2524_, lean_object* v_a_2525_, lean_object* v_b_2526_, lean_object* v_c_2527_){
_start:
{
lean_object* v___x_2528_; 
v___x_2528_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2520_, v___x_2521_, v___x_2522_, v_a_2525_, v_b_2526_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___boxed(lean_object* v___x_2529_, lean_object* v___x_2530_, lean_object* v___x_2531_, lean_object* v_inst_2532_, lean_object* v_R_2533_, lean_object* v_a_2534_, lean_object* v_b_2535_, lean_object* v_c_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1(v___x_2529_, v___x_2530_, v___x_2531_, v_inst_2532_, v_R_2533_, v_a_2534_, v_b_2535_, v_c_2536_);
lean_dec(v___x_2531_);
lean_dec_ref(v___x_2530_);
lean_dec_ref(v___x_2529_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3(lean_object* v_out_2538_, lean_object* v_inst_2539_, lean_object* v_R_2540_, lean_object* v_a_2541_, lean_object* v_b_2542_){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v_out_2538_, v_a_2541_, v_b_2542_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___boxed(lean_object* v_out_2544_, lean_object* v_inst_2545_, lean_object* v_R_2546_, lean_object* v_a_2547_, lean_object* v_b_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3(v_out_2544_, v_inst_2545_, v_R_2546_, v_a_2547_, v_b_2548_);
lean_dec_ref(v_out_2544_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4(lean_object* v___x_2550_, lean_object* v___x_2551_, lean_object* v___x_2552_, lean_object* v_inst_2553_, lean_object* v_R_2554_, lean_object* v_a_2555_, lean_object* v_b_2556_, lean_object* v_c_2557_){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2550_, v___x_2551_, v___x_2552_, v_a_2555_, v_b_2556_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___boxed(lean_object* v___x_2559_, lean_object* v___x_2560_, lean_object* v___x_2561_, lean_object* v_inst_2562_, lean_object* v_R_2563_, lean_object* v_a_2564_, lean_object* v_b_2565_, lean_object* v_c_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4(v___x_2559_, v___x_2560_, v___x_2561_, v_inst_2562_, v_R_2563_, v_a_2564_, v_b_2565_, v_c_2566_);
lean_dec_ref(v___x_2560_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1(lean_object* v___x_2568_, lean_object* v___x_2569_, lean_object* v___x_2570_, lean_object* v_inst_2571_, lean_object* v_R_2572_, lean_object* v_a_2573_, lean_object* v_b_2574_, lean_object* v_c_2575_){
_start:
{
lean_object* v___x_2576_; 
v___x_2576_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2569_, v___x_2570_, v_a_2573_, v_b_2574_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___boxed(lean_object* v___x_2577_, lean_object* v___x_2578_, lean_object* v___x_2579_, lean_object* v_inst_2580_, lean_object* v_R_2581_, lean_object* v_a_2582_, lean_object* v_b_2583_, lean_object* v_c_2584_){
_start:
{
lean_object* v_res_2585_; 
v_res_2585_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1(v___x_2577_, v___x_2578_, v___x_2579_, v_inst_2580_, v_R_2581_, v_a_2582_, v_b_2583_, v_c_2584_);
lean_dec(v___x_2579_);
lean_dec_ref(v___x_2578_);
lean_dec_ref(v___x_2577_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5(lean_object* v___x_2586_, lean_object* v___x_2587_, lean_object* v___x_2588_, lean_object* v_inst_2589_, lean_object* v_R_2590_, lean_object* v_a_2591_, lean_object* v_b_2592_, lean_object* v_c_2593_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2586_, v___x_2587_, v___x_2588_, v_a_2591_, v_b_2592_);
return v___x_2594_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___boxed(lean_object* v___x_2595_, lean_object* v___x_2596_, lean_object* v___x_2597_, lean_object* v_inst_2598_, lean_object* v_R_2599_, lean_object* v_a_2600_, lean_object* v_b_2601_, lean_object* v_c_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5(v___x_2595_, v___x_2596_, v___x_2597_, v_inst_2598_, v_R_2599_, v_a_2600_, v_b_2601_, v_c_2602_);
lean_dec_ref(v___x_2596_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(lean_object* v_config_2607_, lean_object* v_a_2608_){
_start:
{
lean_object* v_maxFragmentLength_2609_; lean_object* v___f_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v_snd_2613_; lean_object* v_fst_2614_; lean_object* v_fst_2615_; lean_object* v_array_2616_; lean_object* v_idx_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2641_; 
v_maxFragmentLength_2609_ = lean_ctor_get(v_config_2607_, 5);
v___f_2610_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0));
v___x_2611_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_2608_);
v___x_2612_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_2610_, v_maxFragmentLength_2609_, v___x_2611_, v_a_2608_);
v_snd_2613_ = lean_ctor_get(v___x_2612_, 1);
lean_inc(v_snd_2613_);
v_fst_2614_ = lean_ctor_get(v___x_2612_, 0);
lean_inc(v_fst_2614_);
lean_dec_ref(v___x_2612_);
v_fst_2615_ = lean_ctor_get(v_snd_2613_, 0);
lean_inc(v_fst_2615_);
lean_dec(v_snd_2613_);
v_array_2616_ = lean_ctor_get(v_a_2608_, 0);
v_idx_2617_ = lean_ctor_get(v_a_2608_, 1);
v_isSharedCheck_2641_ = !lean_is_exclusive(v_a_2608_);
if (v_isSharedCheck_2641_ == 0)
{
v___x_2619_ = v_a_2608_;
v_isShared_2620_ = v_isSharedCheck_2641_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_idx_2617_);
lean_inc(v_array_2616_);
lean_dec(v_a_2608_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2641_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v_lower_2622_; lean_object* v_upper_2623_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___y_2638_; uint8_t v___x_2640_; 
v___x_2635_ = lean_nat_add(v_idx_2617_, v_fst_2614_);
lean_dec(v_fst_2614_);
v___x_2636_ = lean_byte_array_size(v_array_2616_);
v___x_2640_ = lean_nat_dec_le(v_idx_2617_, v___x_2611_);
if (v___x_2640_ == 0)
{
v___y_2638_ = v_idx_2617_;
goto v___jp_2637_;
}
else
{
lean_dec(v_idx_2617_);
v___y_2638_ = v___x_2611_;
goto v___jp_2637_;
}
v___jp_2621_:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2624_ = l_ByteArray_toByteSlice(v_array_2616_, v_lower_2622_, v_upper_2623_);
v___x_2625_ = l_ByteSlice_toByteArray(v___x_2624_);
lean_dec_ref(v___x_2624_);
v___x_2626_ = l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(v___x_2625_);
if (lean_obj_tag(v___x_2626_) == 1)
{
lean_object* v_val_2627_; lean_object* v___x_2629_; 
v_val_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_val_2627_);
lean_dec_ref_known(v___x_2626_, 1);
if (v_isShared_2620_ == 0)
{
lean_ctor_set(v___x_2619_, 1, v_val_2627_);
lean_ctor_set(v___x_2619_, 0, v_fst_2615_);
v___x_2629_ = v___x_2619_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2630_; 
v_reuseFailAlloc_2630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2630_, 0, v_fst_2615_);
lean_ctor_set(v_reuseFailAlloc_2630_, 1, v_val_2627_);
v___x_2629_ = v_reuseFailAlloc_2630_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
return v___x_2629_;
}
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2633_; 
lean_dec(v___x_2626_);
v___x_2631_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__1));
if (v_isShared_2620_ == 0)
{
lean_ctor_set_tag(v___x_2619_, 1);
lean_ctor_set(v___x_2619_, 1, v___x_2631_);
lean_ctor_set(v___x_2619_, 0, v_fst_2615_);
v___x_2633_ = v___x_2619_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_fst_2615_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v___x_2631_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
v___jp_2637_:
{
uint8_t v___x_2639_; 
v___x_2639_ = lean_nat_dec_le(v___x_2635_, v___x_2636_);
if (v___x_2639_ == 0)
{
lean_dec(v___x_2635_);
v_lower_2622_ = v___y_2638_;
v_upper_2623_ = v___x_2636_;
goto v___jp_2621_;
}
else
{
v_lower_2622_ = v___y_2638_;
v_upper_2623_ = v___x_2635_;
goto v___jp_2621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___boxed(lean_object* v_config_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_2642_, v_a_2643_);
lean_dec_ref(v_config_2642_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(lean_object* v_config_2651_, lean_object* v_a_2652_){
_start:
{
lean_object* v___y_2654_; lean_object* v___x_2657_; 
lean_inc_ref(v_a_2652_);
v___x_2657_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(v_config_2651_, v_a_2652_);
if (lean_ptr_tag(v___x_2657_) == 0)
{
lean_object* v_pos_2658_; lean_object* v_res_2659_; lean_object* v___x_2661_; uint8_t v_isShared_2662_; uint8_t v_isSharedCheck_2667_; 
lean_dec_ref(v_a_2652_);
v_pos_2658_ = lean_ctor_get(v___x_2657_, 0);
v_res_2659_ = lean_ctor_get(v___x_2657_, 1);
v_isSharedCheck_2667_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2661_ = v___x_2657_;
v_isShared_2662_ = v_isSharedCheck_2667_;
goto v_resetjp_2660_;
}
else
{
lean_inc(v_res_2659_);
lean_inc(v_pos_2658_);
lean_dec(v___x_2657_);
v___x_2661_ = lean_box(0);
v_isShared_2662_ = v_isSharedCheck_2667_;
goto v_resetjp_2660_;
}
v_resetjp_2660_:
{
lean_object* v___x_2663_; lean_object* v___x_2665_; 
v___x_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2663_, 0, v_res_2659_);
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v___x_2663_);
v___x_2665_ = v___x_2661_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v_pos_2658_);
lean_ctor_set(v_reuseFailAlloc_2666_, 1, v___x_2663_);
v___x_2665_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
return v___x_2665_;
}
}
}
else
{
lean_object* v_err_2668_; lean_object* v___x_2670_; uint8_t v_isShared_2671_; uint8_t v_isSharedCheck_2691_; 
v_err_2668_ = lean_ctor_get(v___x_2657_, 1);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2691_ == 0)
{
lean_object* v_unused_2692_; 
v_unused_2692_ = lean_ctor_get(v___x_2657_, 0);
lean_dec(v_unused_2692_);
v___x_2670_ = v___x_2657_;
v_isShared_2671_ = v_isSharedCheck_2691_;
goto v_resetjp_2669_;
}
else
{
lean_inc(v_err_2668_);
lean_dec(v___x_2657_);
v___x_2670_ = lean_box(0);
v_isShared_2671_ = v_isSharedCheck_2691_;
goto v_resetjp_2669_;
}
v_resetjp_2669_:
{
lean_object* v_array_2672_; lean_object* v_idx_2673_; uint8_t v___x_2674_; 
v_array_2672_ = lean_ctor_get(v_a_2652_, 0);
v_idx_2673_ = lean_ctor_get(v_a_2652_, 1);
v___x_2674_ = lean_nat_dec_eq(v_idx_2673_, v_idx_2673_);
if (v___x_2674_ == 0)
{
lean_object* v___x_2676_; 
if (v_isShared_2671_ == 0)
{
lean_ctor_set(v___x_2670_, 0, v_a_2652_);
v___x_2676_ = v___x_2670_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_a_2652_);
lean_ctor_set(v_reuseFailAlloc_2677_, 1, v_err_2668_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
return v___x_2676_;
}
}
else
{
lean_object* v___x_2678_; uint8_t v___x_2679_; 
lean_dec(v_err_2668_);
v___x_2678_ = lean_byte_array_size(v_array_2672_);
v___x_2679_ = lean_nat_dec_lt(v_idx_2673_, v___x_2678_);
if (v___x_2679_ == 0)
{
lean_del_object(v___x_2670_);
v___y_2654_ = v_a_2652_;
goto v___jp_2653_;
}
else
{
uint8_t v___x_2680_; uint8_t v___x_2681_; uint8_t v___x_2682_; 
v___x_2680_ = lean_byte_array_fget(v_array_2672_, v_idx_2673_);
v___x_2681_ = 47;
v___x_2682_ = lean_uint8_dec_eq(v___x_2680_, v___x_2681_);
if (v___x_2682_ == 0)
{
uint8_t v___x_2683_; uint8_t v___x_2684_; 
v___x_2683_ = 63;
v___x_2684_ = lean_uint8_dec_eq(v___x_2680_, v___x_2683_);
if (v___x_2684_ == 0)
{
uint8_t v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = 35;
v___x_2686_ = lean_uint8_dec_eq(v___x_2680_, v___x_2685_);
if (v___x_2686_ == 0)
{
lean_object* v___x_2687_; lean_object* v___x_2689_; 
v___x_2687_ = lean_box(0);
if (v_isShared_2671_ == 0)
{
lean_ctor_set_tag(v___x_2670_, 0);
lean_ctor_set(v___x_2670_, 1, v___x_2687_);
lean_ctor_set(v___x_2670_, 0, v_a_2652_);
v___x_2689_ = v___x_2670_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_a_2652_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v___x_2687_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
else
{
lean_del_object(v___x_2670_);
v___y_2654_ = v_a_2652_;
goto v___jp_2653_;
}
}
else
{
lean_del_object(v___x_2670_);
v___y_2654_ = v_a_2652_;
goto v___jp_2653_;
}
}
else
{
lean_del_object(v___x_2670_);
v___y_2654_ = v_a_2652_;
goto v___jp_2653_;
}
}
}
}
}
v___jp_2653_:
{
lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2655_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__1));
v___x_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2656_, 0, v___y_2654_);
lean_ctor_set(v___x_2656_, 1, v___x_2655_);
return v___x_2656_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___boxed(lean_object* v_config_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v_res_2695_; 
v_res_2695_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_2693_, v_a_2694_);
lean_dec_ref(v_config_2693_);
return v_res_2695_;
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1(void){
_start:
{
lean_object* v___x_2697_; lean_object* v_utf8_2698_; 
v___x_2697_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__0));
v_utf8_2698_ = lean_string_to_utf8(v___x_2697_);
return v_utf8_2698_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(lean_object* v_config_2699_, lean_object* v_a_2700_){
_start:
{
lean_object* v_utf8_2701_; lean_object* v___x_2702_; 
v_utf8_2701_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1);
lean_inc_ref(v_a_2700_);
v___x_2702_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_2701_, v_a_2700_);
if (lean_ptr_tag(v___x_2702_) == 0)
{
lean_object* v_pos_2703_; lean_object* v___x_2704_; 
lean_dec_ref(v_a_2700_);
v_pos_2703_ = lean_ctor_get(v___x_2702_, 0);
lean_inc(v_pos_2703_);
lean_dec_ref_known(v___x_2702_, 2);
v___x_2704_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_2699_, v_pos_2703_);
if (lean_ptr_tag(v___x_2704_) == 0)
{
lean_object* v_pos_2705_; lean_object* v_res_2706_; uint8_t v___x_2707_; lean_object* v___x_2708_; 
v_pos_2705_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_pos_2705_);
v_res_2706_ = lean_ctor_get(v___x_2704_, 1);
lean_inc(v_res_2706_);
lean_dec_ref_known(v___x_2704_, 2);
v___x_2707_ = 1;
v___x_2708_ = l_Std_Http_URI_Parser_parsePath(v_config_2699_, v___x_2707_, v___x_2707_, v_pos_2705_);
if (lean_ptr_tag(v___x_2708_) == 0)
{
lean_object* v_pos_2709_; lean_object* v_res_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2718_; 
v_pos_2709_ = lean_ctor_get(v___x_2708_, 0);
v_res_2710_ = lean_ctor_get(v___x_2708_, 1);
v_isSharedCheck_2718_ = !lean_is_exclusive(v___x_2708_);
if (v_isSharedCheck_2718_ == 0)
{
v___x_2712_ = v___x_2708_;
v_isShared_2713_ = v_isSharedCheck_2718_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_res_2710_);
lean_inc(v_pos_2709_);
lean_dec(v___x_2708_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2718_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2714_; lean_object* v___x_2716_; 
v___x_2714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2714_, 0, v_res_2706_);
lean_ctor_set(v___x_2714_, 1, v_res_2710_);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 1, v___x_2714_);
v___x_2716_ = v___x_2712_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_pos_2709_);
lean_ctor_set(v_reuseFailAlloc_2717_, 1, v___x_2714_);
v___x_2716_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
return v___x_2716_;
}
}
}
else
{
lean_object* v_pos_2719_; lean_object* v_err_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2727_; 
lean_dec(v_res_2706_);
v_pos_2719_ = lean_ctor_get(v___x_2708_, 0);
v_err_2720_ = lean_ctor_get(v___x_2708_, 1);
v_isSharedCheck_2727_ = !lean_is_exclusive(v___x_2708_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2722_ = v___x_2708_;
v_isShared_2723_ = v_isSharedCheck_2727_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_err_2720_);
lean_inc(v_pos_2719_);
lean_dec(v___x_2708_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2727_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v___x_2725_; 
if (v_isShared_2723_ == 0)
{
v___x_2725_ = v___x_2722_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v_pos_2719_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v_err_2720_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
return v___x_2725_;
}
}
}
}
else
{
lean_object* v_pos_2728_; lean_object* v_err_2729_; lean_object* v___x_2731_; uint8_t v_isShared_2732_; uint8_t v_isSharedCheck_2736_; 
v_pos_2728_ = lean_ctor_get(v___x_2704_, 0);
v_err_2729_ = lean_ctor_get(v___x_2704_, 1);
v_isSharedCheck_2736_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2736_ == 0)
{
v___x_2731_ = v___x_2704_;
v_isShared_2732_ = v_isSharedCheck_2736_;
goto v_resetjp_2730_;
}
else
{
lean_inc(v_err_2729_);
lean_inc(v_pos_2728_);
lean_dec(v___x_2704_);
v___x_2731_ = lean_box(0);
v_isShared_2732_ = v_isSharedCheck_2736_;
goto v_resetjp_2730_;
}
v_resetjp_2730_:
{
lean_object* v___x_2734_; 
if (v_isShared_2732_ == 0)
{
v___x_2734_ = v___x_2731_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v_pos_2728_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_err_2729_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
}
else
{
lean_object* v_err_2737_; lean_object* v___x_2739_; uint8_t v_isShared_2740_; uint8_t v_isSharedCheck_2768_; 
v_err_2737_ = lean_ctor_get(v___x_2702_, 1);
v_isSharedCheck_2768_ = !lean_is_exclusive(v___x_2702_);
if (v_isSharedCheck_2768_ == 0)
{
lean_object* v_unused_2769_; 
v_unused_2769_ = lean_ctor_get(v___x_2702_, 0);
lean_dec(v_unused_2769_);
v___x_2739_ = v___x_2702_;
v_isShared_2740_ = v_isSharedCheck_2768_;
goto v_resetjp_2738_;
}
else
{
lean_inc(v_err_2737_);
lean_dec(v___x_2702_);
v___x_2739_ = lean_box(0);
v_isShared_2740_ = v_isSharedCheck_2768_;
goto v_resetjp_2738_;
}
v_resetjp_2738_:
{
lean_object* v_idx_2741_; uint8_t v___x_2742_; 
v_idx_2741_ = lean_ctor_get(v_a_2700_, 1);
v___x_2742_ = lean_nat_dec_eq(v_idx_2741_, v_idx_2741_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2744_; 
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v_a_2700_);
v___x_2744_ = v___x_2739_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2700_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_err_2737_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
else
{
uint8_t v___x_2746_; lean_object* v___x_2747_; 
lean_del_object(v___x_2739_);
lean_dec(v_err_2737_);
v___x_2746_ = 0;
v___x_2747_ = l_Std_Http_URI_Parser_parsePath(v_config_2699_, v___x_2746_, v___x_2742_, v_a_2700_);
if (lean_ptr_tag(v___x_2747_) == 0)
{
lean_object* v_pos_2748_; lean_object* v_res_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2758_; 
v_pos_2748_ = lean_ctor_get(v___x_2747_, 0);
v_res_2749_ = lean_ctor_get(v___x_2747_, 1);
v_isSharedCheck_2758_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2758_ == 0)
{
v___x_2751_ = v___x_2747_;
v_isShared_2752_ = v_isSharedCheck_2758_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_res_2749_);
lean_inc(v_pos_2748_);
lean_dec(v___x_2747_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2758_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2756_; 
v___x_2753_ = lean_box(0);
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2753_);
lean_ctor_set(v___x_2754_, 1, v_res_2749_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 1, v___x_2754_);
v___x_2756_ = v___x_2751_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v_pos_2748_);
lean_ctor_set(v_reuseFailAlloc_2757_, 1, v___x_2754_);
v___x_2756_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
return v___x_2756_;
}
}
}
else
{
lean_object* v_pos_2759_; lean_object* v_err_2760_; lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2767_; 
v_pos_2759_ = lean_ctor_get(v___x_2747_, 0);
v_err_2760_ = lean_ctor_get(v___x_2747_, 1);
v_isSharedCheck_2767_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2767_ == 0)
{
v___x_2762_ = v___x_2747_;
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
else
{
lean_inc(v_err_2760_);
lean_inc(v_pos_2759_);
lean_dec(v___x_2747_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v___x_2765_; 
if (v_isShared_2763_ == 0)
{
v___x_2765_ = v___x_2762_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v_pos_2759_);
lean_ctor_set(v_reuseFailAlloc_2766_, 1, v_err_2760_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___boxed(lean_object* v_config_2770_, lean_object* v_a_2771_){
_start:
{
lean_object* v_res_2772_; 
v_res_2772_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_2770_, v_a_2771_);
lean_dec_ref(v_config_2770_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI(lean_object* v_config_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v___x_2781_; 
v___x_2781_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_2779_, v_a_2780_);
if (lean_ptr_tag(v___x_2781_) == 0)
{
lean_object* v_pos_2782_; lean_object* v_res_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2914_; 
v_pos_2782_ = lean_ctor_get(v___x_2781_, 0);
v_res_2783_ = lean_ctor_get(v___x_2781_, 1);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2785_ = v___x_2781_;
v_isShared_2786_ = v_isSharedCheck_2914_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_res_2783_);
lean_inc(v_pos_2782_);
lean_dec(v___x_2781_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2914_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v_array_2787_; lean_object* v_idx_2788_; lean_object* v___x_2789_; uint8_t v___x_2790_; 
v_array_2787_ = lean_ctor_get(v_pos_2782_, 0);
v_idx_2788_ = lean_ctor_get(v_pos_2782_, 1);
v___x_2789_ = lean_byte_array_size(v_array_2787_);
v___x_2790_ = lean_nat_dec_lt(v_idx_2788_, v___x_2789_);
if (v___x_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2793_; 
lean_dec(v_res_2783_);
v___x_2791_ = lean_box(0);
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 1);
lean_ctor_set(v___x_2785_, 1, v___x_2791_);
v___x_2793_ = v___x_2785_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v_pos_2782_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v___x_2791_);
v___x_2793_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
return v___x_2793_;
}
}
else
{
uint8_t v___x_2795_; uint8_t v_got_2796_; uint8_t v___x_2797_; 
v___x_2795_ = 58;
v_got_2796_ = lean_byte_array_fget(v_array_2787_, v_idx_2788_);
v___x_2797_ = lean_uint8_dec_eq(v_got_2796_, v___x_2795_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; lean_object* v___x_2800_; 
lean_dec(v_res_2783_);
v___x_2798_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 1);
lean_ctor_set(v___x_2785_, 1, v___x_2798_);
v___x_2800_ = v___x_2785_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v_pos_2782_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v___x_2798_);
v___x_2800_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
return v___x_2800_;
}
}
else
{
lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2911_; 
lean_inc(v_idx_2788_);
lean_inc_ref(v_array_2787_);
v_isSharedCheck_2911_ = !lean_is_exclusive(v_pos_2782_);
if (v_isSharedCheck_2911_ == 0)
{
lean_object* v_unused_2912_; lean_object* v_unused_2913_; 
v_unused_2912_ = lean_ctor_get(v_pos_2782_, 1);
lean_dec(v_unused_2912_);
v_unused_2913_ = lean_ctor_get(v_pos_2782_, 0);
lean_dec(v_unused_2913_);
v___x_2803_ = v_pos_2782_;
v_isShared_2804_ = v_isSharedCheck_2911_;
goto v_resetjp_2802_;
}
else
{
lean_dec(v_pos_2782_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2911_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2808_; 
v___x_2805_ = lean_unsigned_to_nat(1u);
v___x_2806_ = lean_nat_add(v_idx_2788_, v___x_2805_);
lean_dec(v_idx_2788_);
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 1, v___x_2806_);
v___x_2808_ = v___x_2803_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v_array_2787_);
lean_ctor_set(v_reuseFailAlloc_2910_, 1, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
lean_object* v___x_2809_; 
v___x_2809_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_2779_, v___x_2808_);
if (lean_ptr_tag(v___x_2809_) == 0)
{
lean_object* v_res_2810_; lean_object* v_pos_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2900_; 
v_res_2810_ = lean_ctor_get(v___x_2809_, 1);
v_pos_2811_ = lean_ctor_get(v___x_2809_, 0);
v_isSharedCheck_2900_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2900_ == 0)
{
v___x_2813_ = v___x_2809_;
v_isShared_2814_ = v_isSharedCheck_2900_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_res_2810_);
lean_inc(v_pos_2811_);
lean_dec(v___x_2809_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2900_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v_fst_2815_; lean_object* v_snd_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2899_; 
v_fst_2815_ = lean_ctor_get(v_res_2810_, 0);
v_snd_2816_ = lean_ctor_get(v_res_2810_, 1);
v_isSharedCheck_2899_ = !lean_is_exclusive(v_res_2810_);
if (v_isSharedCheck_2899_ == 0)
{
v___x_2818_ = v_res_2810_;
v_isShared_2819_ = v_isSharedCheck_2899_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_snd_2816_);
lean_inc(v_fst_2815_);
lean_dec(v_res_2810_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2899_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___y_2821_; lean_object* v_pos_2822_; lean_object* v_res_2823_; lean_object* v___y_2829_; lean_object* v_idx_2830_; lean_object* v_pos_2831_; lean_object* v_err_2832_; lean_object* v_pos_2840_; lean_object* v_array_2841_; lean_object* v_idx_2842_; lean_object* v_res_2843_; lean_object* v_array_2862_; lean_object* v_idx_2863_; lean_object* v_pos_2865_; lean_object* v_array_2866_; lean_object* v_idx_2867_; lean_object* v_err_2868_; lean_object* v___x_2872_; uint8_t v___x_2873_; 
v_array_2862_ = lean_ctor_get(v_pos_2811_, 0);
lean_inc_ref(v_array_2862_);
v_idx_2863_ = lean_ctor_get(v_pos_2811_, 1);
lean_inc(v_idx_2863_);
v___x_2872_ = lean_byte_array_size(v_array_2862_);
v___x_2873_ = lean_nat_dec_lt(v_idx_2863_, v___x_2872_);
if (v___x_2873_ == 0)
{
lean_object* v___x_2874_; 
v___x_2874_ = lean_box(0);
lean_inc(v_idx_2863_);
v_pos_2865_ = v_pos_2811_;
v_array_2866_ = v_array_2862_;
v_idx_2867_ = v_idx_2863_;
v_err_2868_ = v___x_2874_;
goto v___jp_2864_;
}
else
{
uint8_t v___x_2875_; uint8_t v_got_2876_; uint8_t v___x_2877_; 
v___x_2875_ = 63;
v_got_2876_ = lean_byte_array_fget(v_array_2862_, v_idx_2863_);
v___x_2877_ = lean_uint8_dec_eq(v_got_2876_, v___x_2875_);
if (v___x_2877_ == 0)
{
lean_object* v___x_2878_; 
v___x_2878_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_2863_);
v_pos_2865_ = v_pos_2811_;
v_array_2866_ = v_array_2862_;
v_idx_2867_ = v_idx_2863_;
v_err_2868_ = v___x_2878_;
goto v___jp_2864_;
}
else
{
lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2896_; 
v_isSharedCheck_2896_ = !lean_is_exclusive(v_pos_2811_);
if (v_isSharedCheck_2896_ == 0)
{
lean_object* v_unused_2897_; lean_object* v_unused_2898_; 
v_unused_2897_ = lean_ctor_get(v_pos_2811_, 1);
lean_dec(v_unused_2897_);
v_unused_2898_ = lean_ctor_get(v_pos_2811_, 0);
lean_dec(v_unused_2898_);
v___x_2880_ = v_pos_2811_;
v_isShared_2881_ = v_isSharedCheck_2896_;
goto v_resetjp_2879_;
}
else
{
lean_dec(v_pos_2811_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2896_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2882_; lean_object* v___x_2884_; 
v___x_2882_ = lean_nat_add(v_idx_2863_, v___x_2805_);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 1, v___x_2882_);
v___x_2884_ = v___x_2880_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_array_2862_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v___x_2882_);
v___x_2884_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v___x_2885_; 
v___x_2885_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2779_, v___x_2884_);
if (lean_ptr_tag(v___x_2885_) == 0)
{
lean_object* v_pos_2886_; lean_object* v_res_2887_; lean_object* v_array_2888_; lean_object* v_idx_2889_; lean_object* v___x_2890_; 
lean_dec(v_idx_2863_);
v_pos_2886_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_pos_2886_);
v_res_2887_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_res_2887_);
lean_dec_ref_known(v___x_2885_, 2);
v_array_2888_ = lean_ctor_get(v_pos_2886_, 0);
lean_inc_ref(v_array_2888_);
v_idx_2889_ = lean_ctor_get(v_pos_2886_, 1);
lean_inc(v_idx_2889_);
v___x_2890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2890_, 0, v_res_2887_);
v_pos_2840_ = v_pos_2886_;
v_array_2841_ = v_array_2888_;
v_idx_2842_ = v_idx_2889_;
v_res_2843_ = v___x_2890_;
goto v___jp_2839_;
}
else
{
lean_object* v_pos_2891_; lean_object* v_err_2892_; lean_object* v_array_2893_; lean_object* v_idx_2894_; 
v_pos_2891_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_pos_2891_);
v_err_2892_ = lean_ctor_get(v___x_2885_, 1);
lean_inc(v_err_2892_);
lean_dec_ref_known(v___x_2885_, 2);
v_array_2893_ = lean_ctor_get(v_pos_2891_, 0);
lean_inc_ref(v_array_2893_);
v_idx_2894_ = lean_ctor_get(v_pos_2891_, 1);
lean_inc(v_idx_2894_);
v_pos_2865_ = v_pos_2891_;
v_array_2866_ = v_array_2893_;
v_idx_2867_ = v_idx_2894_;
v_err_2868_ = v_err_2892_;
goto v___jp_2864_;
}
}
}
}
}
v___jp_2820_:
{
lean_object* v___x_2824_; lean_object* v___x_2826_; 
v___x_2824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2824_, 0, v_res_2783_);
lean_ctor_set(v___x_2824_, 1, v_fst_2815_);
lean_ctor_set(v___x_2824_, 2, v_snd_2816_);
lean_ctor_set(v___x_2824_, 3, v___y_2821_);
lean_ctor_set(v___x_2824_, 4, v_res_2823_);
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 1, v___x_2824_);
lean_ctor_set(v___x_2813_, 0, v_pos_2822_);
v___x_2826_ = v___x_2813_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v_pos_2822_);
lean_ctor_set(v_reuseFailAlloc_2827_, 1, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
v___jp_2828_:
{
lean_object* v_idx_2833_; uint8_t v___x_2834_; 
v_idx_2833_ = lean_ctor_get(v_pos_2831_, 1);
v___x_2834_ = lean_nat_dec_eq(v_idx_2830_, v_idx_2833_);
lean_dec(v_idx_2830_);
if (v___x_2834_ == 0)
{
lean_object* v___x_2836_; 
lean_dec(v___y_2829_);
lean_dec(v_snd_2816_);
lean_dec(v_fst_2815_);
lean_del_object(v___x_2813_);
lean_dec(v_res_2783_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 1);
lean_ctor_set(v___x_2785_, 1, v_err_2832_);
lean_ctor_set(v___x_2785_, 0, v_pos_2831_);
v___x_2836_ = v___x_2785_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_pos_2831_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v_err_2832_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
else
{
lean_object* v___x_2838_; 
lean_dec(v_err_2832_);
lean_del_object(v___x_2785_);
v___x_2838_ = lean_box(0);
v___y_2821_ = v___y_2829_;
v_pos_2822_ = v_pos_2831_;
v_res_2823_ = v___x_2838_;
goto v___jp_2820_;
}
}
v___jp_2839_:
{
lean_object* v___x_2844_; uint8_t v___x_2845_; 
v___x_2844_ = lean_byte_array_size(v_array_2841_);
v___x_2845_ = lean_nat_dec_lt(v_idx_2842_, v___x_2844_);
if (v___x_2845_ == 0)
{
lean_object* v___x_2846_; 
lean_dec_ref(v_array_2841_);
lean_del_object(v___x_2818_);
v___x_2846_ = lean_box(0);
v___y_2829_ = v_res_2843_;
v_idx_2830_ = v_idx_2842_;
v_pos_2831_ = v_pos_2840_;
v_err_2832_ = v___x_2846_;
goto v___jp_2828_;
}
else
{
uint8_t v___x_2847_; uint8_t v_got_2848_; uint8_t v___x_2849_; 
v___x_2847_ = 35;
v_got_2848_ = lean_byte_array_fget(v_array_2841_, v_idx_2842_);
v___x_2849_ = lean_uint8_dec_eq(v_got_2848_, v___x_2847_);
if (v___x_2849_ == 0)
{
lean_object* v___x_2850_; 
lean_dec_ref(v_array_2841_);
lean_del_object(v___x_2818_);
v___x_2850_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_2829_ = v_res_2843_;
v_idx_2830_ = v_idx_2842_;
v_pos_2831_ = v_pos_2840_;
v_err_2832_ = v___x_2850_;
goto v___jp_2828_;
}
else
{
lean_object* v___x_2851_; lean_object* v___x_2853_; 
lean_dec_ref(v_pos_2840_);
v___x_2851_ = lean_nat_add(v_idx_2842_, v___x_2805_);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 1, v___x_2851_);
lean_ctor_set(v___x_2818_, 0, v_array_2841_);
v___x_2853_ = v___x_2818_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_array_2841_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v___x_2851_);
v___x_2853_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
lean_object* v___x_2854_; 
v___x_2854_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_2779_, v___x_2853_);
if (lean_ptr_tag(v___x_2854_) == 0)
{
lean_object* v_pos_2855_; lean_object* v_res_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; 
lean_dec(v_idx_2842_);
lean_del_object(v___x_2785_);
v_pos_2855_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_pos_2855_);
v_res_2856_ = lean_ctor_get(v___x_2854_, 1);
lean_inc(v_res_2856_);
lean_dec_ref_known(v___x_2854_, 2);
v___x_2857_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_res_2856_);
lean_dec(v_res_2856_);
v___x_2858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2858_, 0, v___x_2857_);
v___y_2821_ = v_res_2843_;
v_pos_2822_ = v_pos_2855_;
v_res_2823_ = v___x_2858_;
goto v___jp_2820_;
}
else
{
lean_object* v_pos_2859_; lean_object* v_err_2860_; 
v_pos_2859_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_pos_2859_);
v_err_2860_ = lean_ctor_get(v___x_2854_, 1);
lean_inc(v_err_2860_);
lean_dec_ref_known(v___x_2854_, 2);
v___y_2829_ = v_res_2843_;
v_idx_2830_ = v_idx_2842_;
v_pos_2831_ = v_pos_2859_;
v_err_2832_ = v_err_2860_;
goto v___jp_2828_;
}
}
}
}
}
v___jp_2864_:
{
uint8_t v___x_2869_; 
v___x_2869_ = lean_nat_dec_eq(v_idx_2863_, v_idx_2867_);
lean_dec(v_idx_2863_);
if (v___x_2869_ == 0)
{
lean_object* v___x_2870_; 
lean_dec(v_idx_2867_);
lean_dec_ref(v_array_2866_);
lean_del_object(v___x_2818_);
lean_dec(v_snd_2816_);
lean_dec(v_fst_2815_);
lean_del_object(v___x_2813_);
lean_del_object(v___x_2785_);
lean_dec(v_res_2783_);
v___x_2870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2870_, 0, v_pos_2865_);
lean_ctor_set(v___x_2870_, 1, v_err_2868_);
return v___x_2870_;
}
else
{
lean_object* v___x_2871_; 
lean_dec(v_err_2868_);
v___x_2871_ = lean_box(0);
v_pos_2840_ = v_pos_2865_;
v_array_2841_ = v_array_2866_;
v_idx_2842_ = v_idx_2867_;
v_res_2843_ = v___x_2871_;
goto v___jp_2839_;
}
}
}
}
}
else
{
lean_object* v_pos_2901_; lean_object* v_err_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2909_; 
lean_del_object(v___x_2785_);
lean_dec(v_res_2783_);
v_pos_2901_ = lean_ctor_get(v___x_2809_, 0);
v_err_2902_ = lean_ctor_get(v___x_2809_, 1);
v_isSharedCheck_2909_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2909_ == 0)
{
v___x_2904_ = v___x_2809_;
v_isShared_2905_ = v_isSharedCheck_2909_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_err_2902_);
lean_inc(v_pos_2901_);
lean_dec(v___x_2809_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2909_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
lean_object* v___x_2907_; 
if (v_isShared_2905_ == 0)
{
v___x_2907_ = v___x_2904_;
goto v_reusejp_2906_;
}
else
{
lean_object* v_reuseFailAlloc_2908_; 
v_reuseFailAlloc_2908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2908_, 0, v_pos_2901_);
lean_ctor_set(v_reuseFailAlloc_2908_, 1, v_err_2902_);
v___x_2907_ = v_reuseFailAlloc_2908_;
goto v_reusejp_2906_;
}
v_reusejp_2906_:
{
return v___x_2907_;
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
lean_object* v_pos_2915_; lean_object* v_err_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
v_pos_2915_ = lean_ctor_get(v___x_2781_, 0);
v_err_2916_ = lean_ctor_get(v___x_2781_, 1);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2781_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2781_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_err_2916_);
lean_inc(v_pos_2915_);
lean_dec(v___x_2781_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2921_; 
if (v_isShared_2919_ == 0)
{
v___x_2921_ = v___x_2918_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_pos_2915_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v_err_2916_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI___boxed(lean_object* v_config_2924_, lean_object* v_a_2925_){
_start:
{
lean_object* v_res_2926_; 
v_res_2926_ = l_Std_Http_URI_Parser_parseURI(v_config_2924_, v_a_2925_);
lean_dec_ref(v_config_2924_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk(lean_object* v_a_2930_){
_start:
{
lean_object* v_array_2931_; lean_object* v_idx_2932_; lean_object* v___x_2933_; uint8_t v___x_2934_; 
v_array_2931_ = lean_ctor_get(v_a_2930_, 0);
v_idx_2932_ = lean_ctor_get(v_a_2930_, 1);
v___x_2933_ = lean_byte_array_size(v_array_2931_);
v___x_2934_ = lean_nat_dec_lt(v_idx_2932_, v___x_2933_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2935_ = lean_box(0);
v___x_2936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2936_, 0, v_a_2930_);
lean_ctor_set(v___x_2936_, 1, v___x_2935_);
return v___x_2936_;
}
else
{
uint8_t v___x_2937_; uint8_t v_got_2938_; uint8_t v___x_2939_; 
v___x_2937_ = 42;
v_got_2938_ = lean_byte_array_fget(v_array_2931_, v_idx_2932_);
v___x_2939_ = lean_uint8_dec_eq(v_got_2938_, v___x_2937_);
if (v___x_2939_ == 0)
{
lean_object* v___x_2940_; lean_object* v___x_2941_; 
v___x_2940_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__1));
v___x_2941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2941_, 0, v_a_2930_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
return v___x_2941_;
}
else
{
lean_object* v___x_2943_; uint8_t v_isShared_2944_; uint8_t v_isSharedCheck_2952_; 
lean_inc(v_idx_2932_);
lean_inc_ref(v_array_2931_);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_a_2930_);
if (v_isSharedCheck_2952_ == 0)
{
lean_object* v_unused_2953_; lean_object* v_unused_2954_; 
v_unused_2953_ = lean_ctor_get(v_a_2930_, 1);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_a_2930_, 0);
lean_dec(v_unused_2954_);
v___x_2943_ = v_a_2930_;
v_isShared_2944_ = v_isSharedCheck_2952_;
goto v_resetjp_2942_;
}
else
{
lean_dec(v_a_2930_);
v___x_2943_ = lean_box(0);
v_isShared_2944_ = v_isSharedCheck_2952_;
goto v_resetjp_2942_;
}
v_resetjp_2942_:
{
lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2948_; 
v___x_2945_ = lean_unsigned_to_nat(1u);
v___x_2946_ = lean_nat_add(v_idx_2932_, v___x_2945_);
lean_dec(v_idx_2932_);
if (v_isShared_2944_ == 0)
{
lean_ctor_set(v___x_2943_, 1, v___x_2946_);
v___x_2948_ = v___x_2943_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_array_2931_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v___x_2946_);
v___x_2948_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = lean_box(3);
v___x_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2948_);
lean_ctor_set(v___x_2950_, 1, v___x_2949_);
return v___x_2950_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(lean_object* v_config_2958_, lean_object* v_a_2959_){
_start:
{
lean_object* v_array_2963_; lean_object* v_idx_2964_; lean_object* v___x_2965_; uint8_t v___x_2966_; 
v_array_2963_ = lean_ctor_get(v_a_2959_, 0);
v_idx_2964_ = lean_ctor_get(v_a_2959_, 1);
v___x_2965_ = lean_byte_array_size(v_array_2963_);
v___x_2966_ = lean_nat_dec_lt(v_idx_2964_, v___x_2965_);
if (v___x_2966_ == 0)
{
goto v___jp_2960_;
}
else
{
uint8_t v___x_2967_; uint8_t v___x_2968_; uint8_t v___x_2969_; 
v___x_2967_ = lean_byte_array_fget(v_array_2963_, v_idx_2964_);
v___x_2968_ = 47;
v___x_2969_ = lean_uint8_dec_eq(v___x_2967_, v___x_2968_);
if (v___x_2969_ == 0)
{
goto v___jp_2960_;
}
else
{
lean_object* v___x_2970_; 
lean_inc_ref(v_a_2959_);
v___x_2970_ = l_Std_Http_URI_Parser_parsePath(v_config_2958_, v___x_2969_, v___x_2969_, v_a_2959_);
if (lean_ptr_tag(v___x_2970_) == 0)
{
lean_object* v_pos_2971_; lean_object* v_res_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_3017_; 
v_pos_2971_ = lean_ctor_get(v___x_2970_, 0);
v_res_2972_ = lean_ctor_get(v___x_2970_, 1);
v_isSharedCheck_3017_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_3017_ == 0)
{
v___x_2974_ = v___x_2970_;
v_isShared_2975_ = v_isSharedCheck_3017_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_res_2972_);
lean_inc(v_pos_2971_);
lean_dec(v___x_2970_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_3017_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
lean_object* v_pos_2977_; lean_object* v_res_2978_; lean_object* v_array_2983_; lean_object* v_idx_2984_; lean_object* v_pos_2986_; lean_object* v_idx_2987_; lean_object* v_err_2988_; lean_object* v___x_2992_; uint8_t v___x_2993_; 
v_array_2983_ = lean_ctor_get(v_pos_2971_, 0);
v_idx_2984_ = lean_ctor_get(v_pos_2971_, 1);
lean_inc(v_idx_2984_);
v___x_2992_ = lean_byte_array_size(v_array_2983_);
v___x_2993_ = lean_nat_dec_lt(v_idx_2984_, v___x_2992_);
if (v___x_2993_ == 0)
{
lean_object* v___x_2994_; 
v___x_2994_ = lean_box(0);
lean_inc(v_idx_2984_);
v_pos_2986_ = v_pos_2971_;
v_idx_2987_ = v_idx_2984_;
v_err_2988_ = v___x_2994_;
goto v___jp_2985_;
}
else
{
uint8_t v___x_2995_; uint8_t v_got_2996_; uint8_t v___x_2997_; 
v___x_2995_ = 63;
v_got_2996_ = lean_byte_array_fget(v_array_2983_, v_idx_2984_);
v___x_2997_ = lean_uint8_dec_eq(v_got_2996_, v___x_2995_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; 
v___x_2998_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_2984_);
v_pos_2986_ = v_pos_2971_;
v_idx_2987_ = v_idx_2984_;
v_err_2988_ = v___x_2998_;
goto v___jp_2985_;
}
else
{
lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3014_; 
lean_inc_ref(v_array_2983_);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_pos_2971_);
if (v_isSharedCheck_3014_ == 0)
{
lean_object* v_unused_3015_; lean_object* v_unused_3016_; 
v_unused_3015_ = lean_ctor_get(v_pos_2971_, 1);
lean_dec(v_unused_3015_);
v_unused_3016_ = lean_ctor_get(v_pos_2971_, 0);
lean_dec(v_unused_3016_);
v___x_3000_ = v_pos_2971_;
v_isShared_3001_ = v_isSharedCheck_3014_;
goto v_resetjp_2999_;
}
else
{
lean_dec(v_pos_2971_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3014_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3005_; 
v___x_3002_ = lean_unsigned_to_nat(1u);
v___x_3003_ = lean_nat_add(v_idx_2984_, v___x_3002_);
if (v_isShared_3001_ == 0)
{
lean_ctor_set(v___x_3000_, 1, v___x_3003_);
v___x_3005_ = v___x_3000_;
goto v_reusejp_3004_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_array_2983_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v___x_3003_);
v___x_3005_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3004_;
}
v_reusejp_3004_:
{
lean_object* v___x_3006_; 
v___x_3006_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2958_, v___x_3005_);
if (lean_ptr_tag(v___x_3006_) == 0)
{
lean_object* v_pos_3007_; lean_object* v_res_3008_; lean_object* v___x_3009_; 
lean_dec(v_idx_2984_);
lean_dec_ref(v_a_2959_);
v_pos_3007_ = lean_ctor_get(v___x_3006_, 0);
lean_inc(v_pos_3007_);
v_res_3008_ = lean_ctor_get(v___x_3006_, 1);
lean_inc(v_res_3008_);
lean_dec_ref_known(v___x_3006_, 2);
v___x_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3009_, 0, v_res_3008_);
v_pos_2977_ = v_pos_3007_;
v_res_2978_ = v___x_3009_;
goto v___jp_2976_;
}
else
{
lean_object* v_pos_3010_; lean_object* v_err_3011_; lean_object* v_idx_3012_; 
v_pos_3010_ = lean_ctor_get(v___x_3006_, 0);
lean_inc(v_pos_3010_);
v_err_3011_ = lean_ctor_get(v___x_3006_, 1);
lean_inc(v_err_3011_);
lean_dec_ref_known(v___x_3006_, 2);
v_idx_3012_ = lean_ctor_get(v_pos_3010_, 1);
lean_inc(v_idx_3012_);
v_pos_2986_ = v_pos_3010_;
v_idx_2987_ = v_idx_3012_;
v_err_2988_ = v_err_3011_;
goto v___jp_2985_;
}
}
}
}
}
v___jp_2976_:
{
lean_object* v___x_2979_; lean_object* v___x_2981_; 
v___x_2979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2979_, 0, v_res_2972_);
lean_ctor_set(v___x_2979_, 1, v_res_2978_);
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 1, v___x_2979_);
lean_ctor_set(v___x_2974_, 0, v_pos_2977_);
v___x_2981_ = v___x_2974_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_pos_2977_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v___x_2979_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
return v___x_2981_;
}
}
v___jp_2985_:
{
uint8_t v___x_2989_; 
v___x_2989_ = lean_nat_dec_eq(v_idx_2984_, v_idx_2987_);
lean_dec(v_idx_2987_);
lean_dec(v_idx_2984_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2990_; 
lean_dec_ref(v_pos_2986_);
lean_del_object(v___x_2974_);
lean_dec(v_res_2972_);
v___x_2990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2990_, 0, v_a_2959_);
lean_ctor_set(v___x_2990_, 1, v_err_2988_);
return v___x_2990_;
}
else
{
lean_object* v___x_2991_; 
lean_dec(v_err_2988_);
lean_dec_ref(v_a_2959_);
v___x_2991_ = lean_box(0);
v_pos_2977_ = v_pos_2986_;
v_res_2978_ = v___x_2991_;
goto v___jp_2976_;
}
}
}
}
else
{
lean_object* v_err_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
v_err_3018_ = lean_ctor_get(v___x_2970_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_3025_ == 0)
{
lean_object* v_unused_3026_; 
v_unused_3026_ = lean_ctor_get(v___x_2970_, 0);
lean_dec(v_unused_3026_);
v___x_3020_ = v___x_2970_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_err_3018_);
lean_dec(v___x_2970_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
lean_ctor_set(v___x_3020_, 0, v_a_2959_);
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_a_2959_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_err_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
}
v___jp_2960_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; 
v___x_2961_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__1));
v___x_2962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2962_, 0, v_a_2959_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
return v___x_2962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___boxed(lean_object* v_config_3027_, lean_object* v_a_3028_){
_start:
{
lean_object* v_res_3029_; 
v_res_3029_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(v_config_3027_, v_a_3028_);
lean_dec_ref(v_config_3027_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(lean_object* v_scheme_3035_, lean_object* v_authority_3036_, lean_object* v_a_3037_){
_start:
{
lean_object* v___x_3049_; uint8_t v___x_3050_; 
v___x_3049_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2));
v___x_3050_ = lean_string_dec_eq(v_scheme_3035_, v___x_3049_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3));
v___x_3052_ = lean_string_dec_eq(v_scheme_3035_, v___x_3051_);
if (v___x_3052_ == 0)
{
goto v___jp_3038_;
}
else
{
goto v___jp_3044_;
}
}
else
{
goto v___jp_3044_;
}
v___jp_3038_:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_box(0);
v___x_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_a_3037_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
return v___x_3040_;
}
v___jp_3041_:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__1));
v___x_3043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3043_, 0, v_a_3037_);
lean_ctor_set(v___x_3043_, 1, v___x_3042_);
return v___x_3043_;
}
v___jp_3044_:
{
if (!lean_is_scalar(v_authority_3036_))
{
lean_object* v_val_3045_; lean_object* v_host_3046_; lean_object* v___x_3047_; uint8_t v___x_3048_; 
v_val_3045_ = lean_ctor_get(v_authority_3036_, 0);
v_host_3046_ = lean_ctor_get(v_val_3045_, 1);
v___x_3047_ = lean_box(3);
v___x_3048_ = l_Std_Http_URI_instBEqHost_beq(v_host_3046_, v___x_3047_);
if (v___x_3048_ == 0)
{
goto v___jp_3038_;
}
else
{
goto v___jp_3041_;
}
}
else
{
goto v___jp_3041_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___boxed(lean_object* v_scheme_3053_, lean_object* v_authority_3054_, lean_object* v_a_3055_){
_start:
{
lean_object* v_res_3056_; 
v_res_3056_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_scheme_3053_, v_authority_3054_, v_a_3055_);
lean_dec(v_authority_3054_);
lean_dec_ref(v_scheme_3053_);
return v_res_3056_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(lean_object* v_config_3057_, lean_object* v_scheme_3058_, lean_object* v_a_3059_){
_start:
{
lean_object* v_array_3060_; lean_object* v_idx_3061_; lean_object* v___x_3062_; uint8_t v___x_3063_; 
v_array_3060_ = lean_ctor_get(v_a_3059_, 0);
v_idx_3061_ = lean_ctor_get(v_a_3059_, 1);
v___x_3062_ = lean_byte_array_size(v_array_3060_);
v___x_3063_ = lean_nat_dec_lt(v_idx_3061_, v___x_3062_);
if (v___x_3063_ == 0)
{
lean_object* v___x_3064_; lean_object* v___x_3065_; 
lean_dec_ref(v_scheme_3058_);
v___x_3064_ = lean_box(0);
v___x_3065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3065_, 0, v_a_3059_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
return v___x_3065_;
}
else
{
uint8_t v___x_3066_; uint8_t v_got_3067_; uint8_t v___x_3068_; 
v___x_3066_ = 58;
v_got_3067_ = lean_byte_array_fget(v_array_3060_, v_idx_3061_);
v___x_3068_ = lean_uint8_dec_eq(v_got_3067_, v___x_3066_);
if (v___x_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
lean_dec_ref(v_scheme_3058_);
v___x_3069_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v___x_3070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3070_, 0, v_a_3059_);
lean_ctor_set(v___x_3070_, 1, v___x_3069_);
return v___x_3070_;
}
else
{
lean_object* v___x_3072_; uint8_t v_isShared_3073_; uint8_t v_isSharedCheck_3157_; 
lean_inc(v_idx_3061_);
lean_inc_ref(v_array_3060_);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_a_3059_);
if (v_isSharedCheck_3157_ == 0)
{
lean_object* v_unused_3158_; lean_object* v_unused_3159_; 
v_unused_3158_ = lean_ctor_get(v_a_3059_, 1);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_a_3059_, 0);
lean_dec(v_unused_3159_);
v___x_3072_ = v_a_3059_;
v_isShared_3073_ = v_isSharedCheck_3157_;
goto v_resetjp_3071_;
}
else
{
lean_dec(v_a_3059_);
v___x_3072_ = lean_box(0);
v_isShared_3073_ = v_isSharedCheck_3157_;
goto v_resetjp_3071_;
}
v_resetjp_3071_:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3077_; 
v___x_3074_ = lean_unsigned_to_nat(1u);
v___x_3075_ = lean_nat_add(v_idx_3061_, v___x_3074_);
lean_dec(v_idx_3061_);
if (v_isShared_3073_ == 0)
{
lean_ctor_set(v___x_3072_, 1, v___x_3075_);
v___x_3077_ = v___x_3072_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_array_3060_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v___x_3075_);
v___x_3077_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
lean_object* v___x_3078_; 
v___x_3078_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3057_, v___x_3077_);
if (lean_ptr_tag(v___x_3078_) == 0)
{
lean_object* v_res_3079_; lean_object* v_pos_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3146_; 
v_res_3079_ = lean_ctor_get(v___x_3078_, 1);
v_pos_3080_ = lean_ctor_get(v___x_3078_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_3082_ = v___x_3078_;
v_isShared_3083_ = v_isSharedCheck_3146_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_res_3079_);
lean_inc(v_pos_3080_);
lean_dec(v___x_3078_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3146_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v_fst_3084_; lean_object* v_snd_3085_; lean_object* v_pos_3087_; lean_object* v_res_3088_; lean_object* v_array_3111_; lean_object* v_idx_3112_; lean_object* v_pos_3114_; lean_object* v_idx_3115_; lean_object* v_err_3116_; lean_object* v___x_3122_; uint8_t v___x_3123_; 
v_fst_3084_ = lean_ctor_get(v_res_3079_, 0);
lean_inc(v_fst_3084_);
v_snd_3085_ = lean_ctor_get(v_res_3079_, 1);
lean_inc(v_snd_3085_);
lean_dec(v_res_3079_);
v_array_3111_ = lean_ctor_get(v_pos_3080_, 0);
v_idx_3112_ = lean_ctor_get(v_pos_3080_, 1);
lean_inc(v_idx_3112_);
v___x_3122_ = lean_byte_array_size(v_array_3111_);
v___x_3123_ = lean_nat_dec_lt(v_idx_3112_, v___x_3122_);
if (v___x_3123_ == 0)
{
lean_object* v___x_3124_; 
v___x_3124_ = lean_box(0);
lean_inc(v_idx_3112_);
v_pos_3114_ = v_pos_3080_;
v_idx_3115_ = v_idx_3112_;
v_err_3116_ = v___x_3124_;
goto v___jp_3113_;
}
else
{
uint8_t v___x_3125_; uint8_t v_got_3126_; uint8_t v___x_3127_; 
v___x_3125_ = 63;
v_got_3126_ = lean_byte_array_fget(v_array_3111_, v_idx_3112_);
v___x_3127_ = lean_uint8_dec_eq(v_got_3126_, v___x_3125_);
if (v___x_3127_ == 0)
{
lean_object* v___x_3128_; 
v___x_3128_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3112_);
v_pos_3114_ = v_pos_3080_;
v_idx_3115_ = v_idx_3112_;
v_err_3116_ = v___x_3128_;
goto v___jp_3113_;
}
else
{
lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3143_; 
lean_inc_ref(v_array_3111_);
v_isSharedCheck_3143_ = !lean_is_exclusive(v_pos_3080_);
if (v_isSharedCheck_3143_ == 0)
{
lean_object* v_unused_3144_; lean_object* v_unused_3145_; 
v_unused_3144_ = lean_ctor_get(v_pos_3080_, 1);
lean_dec(v_unused_3144_);
v_unused_3145_ = lean_ctor_get(v_pos_3080_, 0);
lean_dec(v_unused_3145_);
v___x_3130_ = v_pos_3080_;
v_isShared_3131_ = v_isSharedCheck_3143_;
goto v_resetjp_3129_;
}
else
{
lean_dec(v_pos_3080_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3143_;
goto v_resetjp_3129_;
}
v_resetjp_3129_:
{
lean_object* v___x_3132_; lean_object* v___x_3134_; 
v___x_3132_ = lean_nat_add(v_idx_3112_, v___x_3074_);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 1, v___x_3132_);
v___x_3134_ = v___x_3130_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v_array_3111_);
lean_ctor_set(v_reuseFailAlloc_3142_, 1, v___x_3132_);
v___x_3134_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
lean_object* v___x_3135_; 
v___x_3135_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3057_, v___x_3134_);
if (lean_ptr_tag(v___x_3135_) == 0)
{
lean_object* v_pos_3136_; lean_object* v_res_3137_; lean_object* v___x_3138_; 
lean_dec(v_idx_3112_);
lean_del_object(v___x_3082_);
v_pos_3136_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_pos_3136_);
v_res_3137_ = lean_ctor_get(v___x_3135_, 1);
lean_inc(v_res_3137_);
lean_dec_ref_known(v___x_3135_, 2);
v___x_3138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3138_, 0, v_res_3137_);
v_pos_3087_ = v_pos_3136_;
v_res_3088_ = v___x_3138_;
goto v___jp_3086_;
}
else
{
lean_object* v_pos_3139_; lean_object* v_err_3140_; lean_object* v_idx_3141_; 
v_pos_3139_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_pos_3139_);
v_err_3140_ = lean_ctor_get(v___x_3135_, 1);
lean_inc(v_err_3140_);
lean_dec_ref_known(v___x_3135_, 2);
v_idx_3141_ = lean_ctor_get(v_pos_3139_, 1);
lean_inc(v_idx_3141_);
v_pos_3114_ = v_pos_3139_;
v_idx_3115_ = v_idx_3141_;
v_err_3116_ = v_err_3140_;
goto v___jp_3113_;
}
}
}
}
}
v___jp_3086_:
{
lean_object* v___x_3089_; 
v___x_3089_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_scheme_3058_, v_fst_3084_, v_pos_3087_);
if (lean_ptr_tag(v___x_3089_) == 0)
{
lean_object* v_pos_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3100_; 
v_pos_3090_ = lean_ctor_get(v___x_3089_, 0);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3100_ == 0)
{
lean_object* v_unused_3101_; 
v_unused_3101_ = lean_ctor_get(v___x_3089_, 1);
lean_dec(v_unused_3101_);
v___x_3092_ = v___x_3089_;
v_isShared_3093_ = v_isSharedCheck_3100_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_pos_3090_);
lean_dec(v___x_3089_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3100_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3094_ = lean_box(0);
v___x_3095_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3095_, 0, v_scheme_3058_);
lean_ctor_set(v___x_3095_, 1, v_fst_3084_);
lean_ctor_set(v___x_3095_, 2, v_snd_3085_);
lean_ctor_set(v___x_3095_, 3, v_res_3088_);
lean_ctor_set(v___x_3095_, 4, v___x_3094_);
v___x_3096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3095_);
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 1, v___x_3096_);
v___x_3098_ = v___x_3092_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_pos_3090_);
lean_ctor_set(v_reuseFailAlloc_3099_, 1, v___x_3096_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
else
{
lean_object* v_pos_3102_; lean_object* v_err_3103_; lean_object* v___x_3105_; uint8_t v_isShared_3106_; uint8_t v_isSharedCheck_3110_; 
lean_dec(v_res_3088_);
lean_dec(v_snd_3085_);
lean_dec(v_fst_3084_);
lean_dec_ref(v_scheme_3058_);
v_pos_3102_ = lean_ctor_get(v___x_3089_, 0);
v_err_3103_ = lean_ctor_get(v___x_3089_, 1);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3105_ = v___x_3089_;
v_isShared_3106_ = v_isSharedCheck_3110_;
goto v_resetjp_3104_;
}
else
{
lean_inc(v_err_3103_);
lean_inc(v_pos_3102_);
lean_dec(v___x_3089_);
v___x_3105_ = lean_box(0);
v_isShared_3106_ = v_isSharedCheck_3110_;
goto v_resetjp_3104_;
}
v_resetjp_3104_:
{
lean_object* v___x_3108_; 
if (v_isShared_3106_ == 0)
{
v___x_3108_ = v___x_3105_;
goto v_reusejp_3107_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v_pos_3102_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v_err_3103_);
v___x_3108_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3107_;
}
v_reusejp_3107_:
{
return v___x_3108_;
}
}
}
}
v___jp_3113_:
{
uint8_t v___x_3117_; 
v___x_3117_ = lean_nat_dec_eq(v_idx_3112_, v_idx_3115_);
lean_dec(v_idx_3115_);
lean_dec(v_idx_3112_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3119_; 
lean_dec(v_snd_3085_);
lean_dec(v_fst_3084_);
lean_dec_ref(v_scheme_3058_);
if (v_isShared_3083_ == 0)
{
lean_ctor_set_tag(v___x_3082_, 1);
lean_ctor_set(v___x_3082_, 1, v_err_3116_);
lean_ctor_set(v___x_3082_, 0, v_pos_3114_);
v___x_3119_ = v___x_3082_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v_pos_3114_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_err_3116_);
v___x_3119_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
return v___x_3119_;
}
}
else
{
lean_object* v___x_3121_; 
lean_dec(v_err_3116_);
lean_del_object(v___x_3082_);
v___x_3121_ = lean_box(0);
v_pos_3087_ = v_pos_3114_;
v_res_3088_ = v___x_3121_;
goto v___jp_3086_;
}
}
}
}
else
{
lean_object* v_pos_3147_; lean_object* v_err_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3155_; 
lean_dec_ref(v_scheme_3058_);
v_pos_3147_ = lean_ctor_get(v___x_3078_, 0);
v_err_3148_ = lean_ctor_get(v___x_3078_, 1);
v_isSharedCheck_3155_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3150_ = v___x_3078_;
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_err_3148_);
lean_inc(v_pos_3147_);
lean_dec(v___x_3078_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v___x_3153_; 
if (v_isShared_3151_ == 0)
{
v___x_3153_ = v___x_3150_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v_pos_3147_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_err_3148_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
return v___x_3153_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme___boxed(lean_object* v_config_3160_, lean_object* v_scheme_3161_, lean_object* v_a_3162_){
_start:
{
lean_object* v_res_3163_; 
v_res_3163_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(v_config_3160_, v_scheme_3161_, v_a_3162_);
lean_dec_ref(v_config_3160_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(lean_object* v_config_3170_, lean_object* v_a_3171_){
_start:
{
lean_object* v___x_3175_; 
lean_inc_ref(v_a_3171_);
v___x_3175_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3170_, v_a_3171_);
if (lean_ptr_tag(v___x_3175_) == 0)
{
lean_object* v_pos_3176_; lean_object* v_res_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3291_; 
v_pos_3176_ = lean_ctor_get(v___x_3175_, 0);
v_res_3177_ = lean_ctor_get(v___x_3175_, 1);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___x_3175_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3179_ = v___x_3175_;
v_isShared_3180_ = v_isSharedCheck_3291_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_res_3177_);
lean_inc(v_pos_3176_);
lean_dec(v___x_3175_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3291_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v_pos_3184_; lean_object* v_res_3185_; lean_object* v___y_3209_; lean_object* v_idx_3210_; lean_object* v___y_3211_; lean_object* v_pos_3212_; lean_object* v_idx_3213_; lean_object* v_err_3214_; lean_object* v___x_3285_; uint8_t v___x_3286_; 
v___x_3285_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2));
v___x_3286_ = lean_string_dec_eq(v_res_3177_, v___x_3285_);
if (v___x_3286_ == 0)
{
lean_object* v___x_3287_; uint8_t v___x_3288_; 
v___x_3287_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3));
v___x_3288_ = lean_string_dec_eq(v_res_3177_, v___x_3287_);
if (v___x_3288_ == 0)
{
lean_object* v___x_3289_; lean_object* v___x_3290_; 
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
lean_dec(v_pos_3176_);
v___x_3289_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__3));
v___x_3290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3290_, 0, v_a_3171_);
lean_ctor_set(v___x_3290_, 1, v___x_3289_);
return v___x_3290_;
}
else
{
goto v___jp_3220_;
}
}
else
{
goto v___jp_3220_;
}
v___jp_3181_:
{
lean_object* v___x_3186_; 
v___x_3186_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_res_3177_, v___y_3183_, v_pos_3184_);
if (lean_ptr_tag(v___x_3186_) == 0)
{
lean_object* v_pos_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3197_; 
lean_dec_ref(v_a_3171_);
v_pos_3187_ = lean_ctor_get(v___x_3186_, 0);
v_isSharedCheck_3197_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3197_ == 0)
{
lean_object* v_unused_3198_; 
v_unused_3198_ = lean_ctor_get(v___x_3186_, 1);
lean_dec(v_unused_3198_);
v___x_3189_ = v___x_3186_;
v_isShared_3190_ = v_isSharedCheck_3197_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_pos_3187_);
lean_dec(v___x_3186_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3197_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3195_; 
v___x_3191_ = lean_box(0);
v___x_3192_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3192_, 0, v_res_3177_);
lean_ctor_set(v___x_3192_, 1, v___y_3183_);
lean_ctor_set(v___x_3192_, 2, v___y_3182_);
lean_ctor_set(v___x_3192_, 3, v_res_3185_);
lean_ctor_set(v___x_3192_, 4, v___x_3191_);
v___x_3193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
if (v_isShared_3190_ == 0)
{
lean_ctor_set(v___x_3189_, 1, v___x_3193_);
v___x_3195_ = v___x_3189_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v_pos_3187_);
lean_ctor_set(v_reuseFailAlloc_3196_, 1, v___x_3193_);
v___x_3195_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
return v___x_3195_;
}
}
}
else
{
lean_object* v_err_3199_; lean_object* v___x_3201_; uint8_t v_isShared_3202_; uint8_t v_isSharedCheck_3206_; 
lean_dec(v_res_3185_);
lean_dec(v___y_3183_);
lean_dec_ref(v___y_3182_);
lean_dec(v_res_3177_);
v_err_3199_ = lean_ctor_get(v___x_3186_, 1);
v_isSharedCheck_3206_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3206_ == 0)
{
lean_object* v_unused_3207_; 
v_unused_3207_ = lean_ctor_get(v___x_3186_, 0);
lean_dec(v_unused_3207_);
v___x_3201_ = v___x_3186_;
v_isShared_3202_ = v_isSharedCheck_3206_;
goto v_resetjp_3200_;
}
else
{
lean_inc(v_err_3199_);
lean_dec(v___x_3186_);
v___x_3201_ = lean_box(0);
v_isShared_3202_ = v_isSharedCheck_3206_;
goto v_resetjp_3200_;
}
v_resetjp_3200_:
{
lean_object* v___x_3204_; 
if (v_isShared_3202_ == 0)
{
lean_ctor_set(v___x_3201_, 0, v_a_3171_);
v___x_3204_ = v___x_3201_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_a_3171_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v_err_3199_);
v___x_3204_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
return v___x_3204_;
}
}
}
}
v___jp_3208_:
{
uint8_t v___x_3215_; 
v___x_3215_ = lean_nat_dec_eq(v_idx_3210_, v_idx_3213_);
lean_dec(v_idx_3213_);
lean_dec(v_idx_3210_);
if (v___x_3215_ == 0)
{
lean_object* v___x_3217_; 
lean_dec_ref(v_pos_3212_);
lean_dec(v___y_3211_);
lean_dec_ref(v___y_3209_);
lean_dec(v_res_3177_);
if (v_isShared_3180_ == 0)
{
lean_ctor_set_tag(v___x_3179_, 1);
lean_ctor_set(v___x_3179_, 1, v_err_3214_);
lean_ctor_set(v___x_3179_, 0, v_a_3171_);
v___x_3217_ = v___x_3179_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_a_3171_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v_err_3214_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
else
{
lean_object* v___x_3219_; 
lean_dec(v_err_3214_);
lean_del_object(v___x_3179_);
v___x_3219_ = lean_box(0);
v___y_3182_ = v___y_3209_;
v___y_3183_ = v___y_3211_;
v_pos_3184_ = v_pos_3212_;
v_res_3185_ = v___x_3219_;
goto v___jp_3181_;
}
}
v___jp_3220_:
{
lean_object* v_array_3221_; lean_object* v_idx_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3284_; 
v_array_3221_ = lean_ctor_get(v_pos_3176_, 0);
v_idx_3222_ = lean_ctor_get(v_pos_3176_, 1);
v_isSharedCheck_3284_ = !lean_is_exclusive(v_pos_3176_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3224_ = v_pos_3176_;
v_isShared_3225_ = v_isSharedCheck_3284_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_idx_3222_);
lean_inc(v_array_3221_);
lean_dec(v_pos_3176_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3284_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3226_; uint8_t v___x_3227_; 
v___x_3226_ = lean_byte_array_size(v_array_3221_);
v___x_3227_ = lean_nat_dec_lt(v_idx_3222_, v___x_3226_);
if (v___x_3227_ == 0)
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
lean_del_object(v___x_3224_);
lean_dec(v_idx_3222_);
lean_dec_ref(v_array_3221_);
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
v___x_3228_ = lean_box(0);
v___x_3229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3229_, 0, v_a_3171_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
return v___x_3229_;
}
else
{
uint8_t v___x_3230_; uint8_t v_got_3231_; uint8_t v___x_3232_; 
v___x_3230_ = 58;
v_got_3231_ = lean_byte_array_fget(v_array_3221_, v_idx_3222_);
v___x_3232_ = lean_uint8_dec_eq(v_got_3231_, v___x_3230_);
if (v___x_3232_ == 0)
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
lean_del_object(v___x_3224_);
lean_dec(v_idx_3222_);
lean_dec_ref(v_array_3221_);
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
v___x_3233_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v___x_3234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3234_, 0, v_a_3171_);
lean_ctor_set(v___x_3234_, 1, v___x_3233_);
return v___x_3234_;
}
else
{
lean_object* v___x_3235_; lean_object* v___x_3236_; uint8_t v___x_3237_; 
v___x_3235_ = lean_unsigned_to_nat(1u);
v___x_3236_ = lean_nat_add(v_idx_3222_, v___x_3235_);
lean_dec(v_idx_3222_);
v___x_3237_ = lean_nat_dec_lt(v___x_3236_, v___x_3226_);
if (v___x_3237_ == 0)
{
lean_dec(v___x_3236_);
lean_del_object(v___x_3224_);
lean_dec_ref(v_array_3221_);
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
goto v___jp_3172_;
}
else
{
uint8_t v___x_3238_; uint8_t v___x_3239_; uint8_t v___x_3240_; 
v___x_3238_ = lean_byte_array_fget(v_array_3221_, v___x_3236_);
v___x_3239_ = 47;
v___x_3240_ = lean_uint8_dec_eq(v___x_3238_, v___x_3239_);
if (v___x_3240_ == 0)
{
lean_dec(v___x_3236_);
lean_del_object(v___x_3224_);
lean_dec_ref(v_array_3221_);
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
goto v___jp_3172_;
}
else
{
lean_object* v___x_3242_; 
if (v_isShared_3225_ == 0)
{
lean_ctor_set(v___x_3224_, 1, v___x_3236_);
v___x_3242_ = v___x_3224_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v_array_3221_);
lean_ctor_set(v_reuseFailAlloc_3283_, 1, v___x_3236_);
v___x_3242_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
lean_object* v___x_3243_; 
v___x_3243_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3170_, v___x_3242_);
if (lean_ptr_tag(v___x_3243_) == 0)
{
lean_object* v_res_3244_; lean_object* v_pos_3245_; lean_object* v_fst_3246_; lean_object* v_snd_3247_; lean_object* v_array_3248_; lean_object* v_idx_3249_; lean_object* v___x_3250_; uint8_t v___x_3251_; 
v_res_3244_ = lean_ctor_get(v___x_3243_, 1);
lean_inc(v_res_3244_);
v_pos_3245_ = lean_ctor_get(v___x_3243_, 0);
lean_inc(v_pos_3245_);
lean_dec_ref_known(v___x_3243_, 2);
v_fst_3246_ = lean_ctor_get(v_res_3244_, 0);
lean_inc(v_fst_3246_);
v_snd_3247_ = lean_ctor_get(v_res_3244_, 1);
lean_inc(v_snd_3247_);
lean_dec(v_res_3244_);
v_array_3248_ = lean_ctor_get(v_pos_3245_, 0);
v_idx_3249_ = lean_ctor_get(v_pos_3245_, 1);
lean_inc(v_idx_3249_);
v___x_3250_ = lean_byte_array_size(v_array_3248_);
v___x_3251_ = lean_nat_dec_lt(v_idx_3249_, v___x_3250_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; 
v___x_3252_ = lean_box(0);
lean_inc(v_idx_3249_);
v___y_3209_ = v_snd_3247_;
v_idx_3210_ = v_idx_3249_;
v___y_3211_ = v_fst_3246_;
v_pos_3212_ = v_pos_3245_;
v_idx_3213_ = v_idx_3249_;
v_err_3214_ = v___x_3252_;
goto v___jp_3208_;
}
else
{
uint8_t v___x_3253_; uint8_t v_got_3254_; uint8_t v___x_3255_; 
v___x_3253_ = 63;
v_got_3254_ = lean_byte_array_fget(v_array_3248_, v_idx_3249_);
v___x_3255_ = lean_uint8_dec_eq(v_got_3254_, v___x_3253_);
if (v___x_3255_ == 0)
{
lean_object* v___x_3256_; 
v___x_3256_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3249_);
v___y_3209_ = v_snd_3247_;
v_idx_3210_ = v_idx_3249_;
v___y_3211_ = v_fst_3246_;
v_pos_3212_ = v_pos_3245_;
v_idx_3213_ = v_idx_3249_;
v_err_3214_ = v___x_3256_;
goto v___jp_3208_;
}
else
{
lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3271_; 
lean_inc_ref(v_array_3248_);
v_isSharedCheck_3271_ = !lean_is_exclusive(v_pos_3245_);
if (v_isSharedCheck_3271_ == 0)
{
lean_object* v_unused_3272_; lean_object* v_unused_3273_; 
v_unused_3272_ = lean_ctor_get(v_pos_3245_, 1);
lean_dec(v_unused_3272_);
v_unused_3273_ = lean_ctor_get(v_pos_3245_, 0);
lean_dec(v_unused_3273_);
v___x_3258_ = v_pos_3245_;
v_isShared_3259_ = v_isSharedCheck_3271_;
goto v_resetjp_3257_;
}
else
{
lean_dec(v_pos_3245_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3271_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3260_; lean_object* v___x_3262_; 
v___x_3260_ = lean_nat_add(v_idx_3249_, v___x_3235_);
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 1, v___x_3260_);
v___x_3262_ = v___x_3258_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v_array_3248_);
lean_ctor_set(v_reuseFailAlloc_3270_, 1, v___x_3260_);
v___x_3262_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
lean_object* v___x_3263_; 
v___x_3263_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3170_, v___x_3262_);
if (lean_ptr_tag(v___x_3263_) == 0)
{
lean_object* v_pos_3264_; lean_object* v_res_3265_; lean_object* v___x_3266_; 
lean_dec(v_idx_3249_);
lean_del_object(v___x_3179_);
v_pos_3264_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_pos_3264_);
v_res_3265_ = lean_ctor_get(v___x_3263_, 1);
lean_inc(v_res_3265_);
lean_dec_ref_known(v___x_3263_, 2);
v___x_3266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3266_, 0, v_res_3265_);
v___y_3182_ = v_snd_3247_;
v___y_3183_ = v_fst_3246_;
v_pos_3184_ = v_pos_3264_;
v_res_3185_ = v___x_3266_;
goto v___jp_3181_;
}
else
{
lean_object* v_pos_3267_; lean_object* v_err_3268_; lean_object* v_idx_3269_; 
v_pos_3267_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_pos_3267_);
v_err_3268_ = lean_ctor_get(v___x_3263_, 1);
lean_inc(v_err_3268_);
lean_dec_ref_known(v___x_3263_, 2);
v_idx_3269_ = lean_ctor_get(v_pos_3267_, 1);
lean_inc(v_idx_3269_);
v___y_3209_ = v_snd_3247_;
v_idx_3210_ = v_idx_3249_;
v___y_3211_ = v_fst_3246_;
v_pos_3212_ = v_pos_3267_;
v_idx_3213_ = v_idx_3269_;
v_err_3214_ = v_err_3268_;
goto v___jp_3208_;
}
}
}
}
}
}
else
{
lean_object* v_err_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3281_; 
lean_del_object(v___x_3179_);
lean_dec(v_res_3177_);
v_err_3274_ = lean_ctor_get(v___x_3243_, 1);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3243_);
if (v_isSharedCheck_3281_ == 0)
{
lean_object* v_unused_3282_; 
v_unused_3282_ = lean_ctor_get(v___x_3243_, 0);
lean_dec(v_unused_3282_);
v___x_3276_ = v___x_3243_;
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_err_3274_);
lean_dec(v___x_3243_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
lean_ctor_set(v___x_3276_, 0, v_a_3171_);
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_a_3171_);
lean_ctor_set(v_reuseFailAlloc_3280_, 1, v_err_3274_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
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
}
else
{
lean_object* v_err_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3299_; 
v_err_3292_ = lean_ctor_get(v___x_3175_, 1);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3175_);
if (v_isSharedCheck_3299_ == 0)
{
lean_object* v_unused_3300_; 
v_unused_3300_ = lean_ctor_get(v___x_3175_, 0);
lean_dec(v_unused_3300_);
v___x_3294_ = v___x_3175_;
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_err_3292_);
lean_dec(v___x_3175_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3297_; 
if (v_isShared_3295_ == 0)
{
lean_ctor_set(v___x_3294_, 0, v_a_3171_);
v___x_3297_ = v___x_3294_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_a_3171_);
lean_ctor_set(v_reuseFailAlloc_3298_, 1, v_err_3292_);
v___x_3297_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
return v___x_3297_;
}
}
}
v___jp_3172_:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__1));
v___x_3174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3174_, 0, v_a_3171_);
lean_ctor_set(v___x_3174_, 1, v___x_3173_);
return v___x_3174_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___boxed(lean_object* v_config_3301_, lean_object* v_a_3302_){
_start:
{
lean_object* v_res_3303_; 
v_res_3303_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(v_config_3301_, v_a_3302_);
lean_dec_ref(v_config_3301_);
return v_res_3303_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(lean_object* v_config_3304_, lean_object* v_a_3305_){
_start:
{
lean_object* v___x_3306_; 
lean_inc_ref(v_a_3305_);
v___x_3306_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3304_, v_a_3305_);
if (lean_ptr_tag(v___x_3306_) == 0)
{
lean_object* v_pos_3307_; lean_object* v_res_3308_; lean_object* v___x_3309_; 
v_pos_3307_ = lean_ctor_get(v___x_3306_, 0);
lean_inc(v_pos_3307_);
v_res_3308_ = lean_ctor_get(v___x_3306_, 1);
lean_inc(v_res_3308_);
lean_dec_ref_known(v___x_3306_, 2);
v___x_3309_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(v_config_3304_, v_res_3308_, v_pos_3307_);
if (lean_ptr_tag(v___x_3309_) == 0)
{
lean_dec_ref(v_a_3305_);
return v___x_3309_;
}
else
{
lean_object* v_err_3310_; lean_object* v___x_3312_; uint8_t v_isShared_3313_; uint8_t v_isSharedCheck_3317_; 
v_err_3310_ = lean_ctor_get(v___x_3309_, 1);
v_isSharedCheck_3317_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3317_ == 0)
{
lean_object* v_unused_3318_; 
v_unused_3318_ = lean_ctor_get(v___x_3309_, 0);
lean_dec(v_unused_3318_);
v___x_3312_ = v___x_3309_;
v_isShared_3313_ = v_isSharedCheck_3317_;
goto v_resetjp_3311_;
}
else
{
lean_inc(v_err_3310_);
lean_dec(v___x_3309_);
v___x_3312_ = lean_box(0);
v_isShared_3313_ = v_isSharedCheck_3317_;
goto v_resetjp_3311_;
}
v_resetjp_3311_:
{
lean_object* v___x_3315_; 
if (v_isShared_3313_ == 0)
{
lean_ctor_set(v___x_3312_, 0, v_a_3305_);
v___x_3315_ = v___x_3312_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v_a_3305_);
lean_ctor_set(v_reuseFailAlloc_3316_, 1, v_err_3310_);
v___x_3315_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
return v___x_3315_;
}
}
}
}
else
{
lean_object* v_err_3319_; lean_object* v___x_3321_; uint8_t v_isShared_3322_; uint8_t v_isSharedCheck_3326_; 
v_err_3319_ = lean_ctor_get(v___x_3306_, 1);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___x_3306_);
if (v_isSharedCheck_3326_ == 0)
{
lean_object* v_unused_3327_; 
v_unused_3327_ = lean_ctor_get(v___x_3306_, 0);
lean_dec(v_unused_3327_);
v___x_3321_ = v___x_3306_;
v_isShared_3322_ = v_isSharedCheck_3326_;
goto v_resetjp_3320_;
}
else
{
lean_inc(v_err_3319_);
lean_dec(v___x_3306_);
v___x_3321_ = lean_box(0);
v_isShared_3322_ = v_isSharedCheck_3326_;
goto v_resetjp_3320_;
}
v_resetjp_3320_:
{
lean_object* v___x_3324_; 
if (v_isShared_3322_ == 0)
{
lean_ctor_set(v___x_3321_, 0, v_a_3305_);
v___x_3324_ = v___x_3321_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3325_; 
v_reuseFailAlloc_3325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3325_, 0, v_a_3305_);
lean_ctor_set(v_reuseFailAlloc_3325_, 1, v_err_3319_);
v___x_3324_ = v_reuseFailAlloc_3325_;
goto v_reusejp_3323_;
}
v_reusejp_3323_:
{
return v___x_3324_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute___boxed(lean_object* v_config_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(v_config_3328_, v_a_3329_);
lean_dec_ref(v_config_3328_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(lean_object* v_config_3334_, lean_object* v_a_3335_){
_start:
{
lean_object* v___x_3336_; 
lean_inc_ref(v_a_3335_);
v___x_3336_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_3334_, v_a_3335_);
if (lean_ptr_tag(v___x_3336_) == 0)
{
lean_object* v_pos_3337_; lean_object* v_res_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3398_; 
v_pos_3337_ = lean_ctor_get(v___x_3336_, 0);
v_res_3338_ = lean_ctor_get(v___x_3336_, 1);
v_isSharedCheck_3398_ = !lean_is_exclusive(v___x_3336_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3340_ = v___x_3336_;
v_isShared_3341_ = v_isSharedCheck_3398_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_res_3338_);
lean_inc(v_pos_3337_);
lean_dec(v___x_3336_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3398_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v_array_3342_; lean_object* v_idx_3343_; lean_object* v___x_3345_; uint8_t v_isShared_3346_; uint8_t v_isSharedCheck_3397_; 
v_array_3342_ = lean_ctor_get(v_pos_3337_, 0);
v_idx_3343_ = lean_ctor_get(v_pos_3337_, 1);
v_isSharedCheck_3397_ = !lean_is_exclusive(v_pos_3337_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3345_ = v_pos_3337_;
v_isShared_3346_ = v_isSharedCheck_3397_;
goto v_resetjp_3344_;
}
else
{
lean_inc(v_idx_3343_);
lean_inc(v_array_3342_);
lean_dec(v_pos_3337_);
v___x_3345_ = lean_box(0);
v_isShared_3346_ = v_isSharedCheck_3397_;
goto v_resetjp_3344_;
}
v_resetjp_3344_:
{
lean_object* v___x_3347_; uint8_t v___x_3348_; 
v___x_3347_ = lean_byte_array_size(v_array_3342_);
v___x_3348_ = lean_nat_dec_lt(v_idx_3343_, v___x_3347_);
if (v___x_3348_ == 0)
{
lean_object* v___x_3349_; lean_object* v___x_3351_; 
lean_del_object(v___x_3345_);
lean_dec(v_idx_3343_);
lean_dec_ref(v_array_3342_);
lean_dec(v_res_3338_);
v___x_3349_ = lean_box(0);
if (v_isShared_3341_ == 0)
{
lean_ctor_set_tag(v___x_3340_, 1);
lean_ctor_set(v___x_3340_, 1, v___x_3349_);
lean_ctor_set(v___x_3340_, 0, v_a_3335_);
v___x_3351_ = v___x_3340_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3352_; 
v_reuseFailAlloc_3352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3352_, 0, v_a_3335_);
lean_ctor_set(v_reuseFailAlloc_3352_, 1, v___x_3349_);
v___x_3351_ = v_reuseFailAlloc_3352_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
return v___x_3351_;
}
}
else
{
uint8_t v___x_3353_; uint8_t v_got_3354_; uint8_t v___x_3355_; 
v___x_3353_ = 58;
v_got_3354_ = lean_byte_array_fget(v_array_3342_, v_idx_3343_);
v___x_3355_ = lean_uint8_dec_eq(v_got_3354_, v___x_3353_);
if (v___x_3355_ == 0)
{
lean_object* v___x_3356_; lean_object* v___x_3358_; 
lean_del_object(v___x_3345_);
lean_dec(v_idx_3343_);
lean_dec_ref(v_array_3342_);
lean_dec(v_res_3338_);
v___x_3356_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_3341_ == 0)
{
lean_ctor_set_tag(v___x_3340_, 1);
lean_ctor_set(v___x_3340_, 1, v___x_3356_);
lean_ctor_set(v___x_3340_, 0, v_a_3335_);
v___x_3358_ = v___x_3340_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v_a_3335_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v___x_3356_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
return v___x_3358_;
}
}
else
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3363_; 
lean_del_object(v___x_3340_);
v___x_3360_ = lean_unsigned_to_nat(1u);
v___x_3361_ = lean_nat_add(v_idx_3343_, v___x_3360_);
lean_dec(v_idx_3343_);
if (v_isShared_3346_ == 0)
{
lean_ctor_set(v___x_3345_, 1, v___x_3361_);
v___x_3363_ = v___x_3345_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_array_3342_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v___x_3361_);
v___x_3363_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
lean_object* v___x_3364_; 
v___x_3364_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_3363_);
if (lean_ptr_tag(v___x_3364_) == 0)
{
lean_object* v_pos_3365_; lean_object* v_res_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3386_; 
v_pos_3365_ = lean_ctor_get(v___x_3364_, 0);
v_res_3366_ = lean_ctor_get(v___x_3364_, 1);
v_isSharedCheck_3386_ = !lean_is_exclusive(v___x_3364_);
if (v_isSharedCheck_3386_ == 0)
{
v___x_3368_ = v___x_3364_;
v_isShared_3369_ = v_isSharedCheck_3386_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_res_3366_);
lean_inc(v_pos_3365_);
lean_dec(v___x_3364_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3386_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v_array_3370_; lean_object* v_idx_3371_; lean_object* v___x_3372_; uint8_t v___x_3373_; 
v_array_3370_ = lean_ctor_get(v_pos_3365_, 0);
v_idx_3371_ = lean_ctor_get(v_pos_3365_, 1);
v___x_3372_ = lean_byte_array_size(v_array_3370_);
v___x_3373_ = lean_nat_dec_lt(v_idx_3371_, v___x_3372_);
if (v___x_3373_ == 0)
{
lean_object* v___x_3374_; lean_object* v___x_3375_; uint16_t v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3380_; 
lean_dec_ref(v_a_3335_);
v___x_3374_ = lean_box(0);
v___x_3375_ = lean_alloc_ctor(2, 0, 2);
v___x_3376_ = lean_unbox(v_res_3366_);
lean_dec(v_res_3366_);
lean_ctor_set_uint16(v___x_3375_, 0, v___x_3376_);
v___x_3377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3374_);
lean_ctor_set(v___x_3377_, 1, v_res_3338_);
lean_ctor_set(v___x_3377_, 2, v___x_3375_);
v___x_3378_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3378_, 0, v___x_3377_);
if (v_isShared_3369_ == 0)
{
lean_ctor_set(v___x_3368_, 1, v___x_3378_);
v___x_3380_ = v___x_3368_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_pos_3365_);
lean_ctor_set(v_reuseFailAlloc_3381_, 1, v___x_3378_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
return v___x_3380_;
}
}
else
{
lean_object* v___x_3382_; lean_object* v___x_3384_; 
lean_dec(v_res_3366_);
lean_dec(v_pos_3365_);
lean_dec(v_res_3338_);
v___x_3382_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___closed__1));
if (v_isShared_3369_ == 0)
{
lean_ctor_set_tag(v___x_3368_, 1);
lean_ctor_set(v___x_3368_, 1, v___x_3382_);
lean_ctor_set(v___x_3368_, 0, v_a_3335_);
v___x_3384_ = v___x_3368_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_a_3335_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v___x_3382_);
v___x_3384_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
return v___x_3384_;
}
}
}
}
else
{
lean_object* v_err_3387_; lean_object* v___x_3389_; uint8_t v_isShared_3390_; uint8_t v_isSharedCheck_3394_; 
lean_dec(v_res_3338_);
v_err_3387_ = lean_ctor_get(v___x_3364_, 1);
v_isSharedCheck_3394_ = !lean_is_exclusive(v___x_3364_);
if (v_isSharedCheck_3394_ == 0)
{
lean_object* v_unused_3395_; 
v_unused_3395_ = lean_ctor_get(v___x_3364_, 0);
lean_dec(v_unused_3395_);
v___x_3389_ = v___x_3364_;
v_isShared_3390_ = v_isSharedCheck_3394_;
goto v_resetjp_3388_;
}
else
{
lean_inc(v_err_3387_);
lean_dec(v___x_3364_);
v___x_3389_ = lean_box(0);
v_isShared_3390_ = v_isSharedCheck_3394_;
goto v_resetjp_3388_;
}
v_resetjp_3388_:
{
lean_object* v___x_3392_; 
if (v_isShared_3390_ == 0)
{
lean_ctor_set(v___x_3389_, 0, v_a_3335_);
v___x_3392_ = v___x_3389_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3393_; 
v_reuseFailAlloc_3393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3393_, 0, v_a_3335_);
lean_ctor_set(v_reuseFailAlloc_3393_, 1, v_err_3387_);
v___x_3392_ = v_reuseFailAlloc_3393_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
return v___x_3392_;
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
lean_object* v_err_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3406_; 
v_err_3399_ = lean_ctor_get(v___x_3336_, 1);
v_isSharedCheck_3406_ = !lean_is_exclusive(v___x_3336_);
if (v_isSharedCheck_3406_ == 0)
{
lean_object* v_unused_3407_; 
v_unused_3407_ = lean_ctor_get(v___x_3336_, 0);
lean_dec(v_unused_3407_);
v___x_3401_ = v___x_3336_;
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_err_3399_);
lean_dec(v___x_3336_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3404_; 
if (v_isShared_3402_ == 0)
{
lean_ctor_set(v___x_3401_, 0, v_a_3335_);
v___x_3404_ = v___x_3401_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v_a_3335_);
lean_ctor_set(v_reuseFailAlloc_3405_, 1, v_err_3399_);
v___x_3404_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
return v___x_3404_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___boxed(lean_object* v_config_3408_, lean_object* v_a_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(v_config_3408_, v_a_3409_);
lean_dec_ref(v_config_3408_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget(lean_object* v_config_3411_, lean_object* v_a_3412_){
_start:
{
lean_object* v___x_3413_; 
lean_inc_ref(v_a_3412_);
v___x_3413_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk(v_a_3412_);
if (lean_ptr_tag(v___x_3413_) == 0)
{
lean_dec_ref(v_a_3412_);
return v___x_3413_;
}
else
{
lean_object* v_pos_3414_; lean_object* v_idx_3415_; lean_object* v_idx_3416_; uint8_t v___x_3417_; 
v_pos_3414_ = lean_ctor_get(v___x_3413_, 0);
v_idx_3415_ = lean_ctor_get(v_a_3412_, 1);
lean_inc(v_idx_3415_);
lean_dec_ref(v_a_3412_);
v_idx_3416_ = lean_ctor_get(v_pos_3414_, 1);
v___x_3417_ = lean_nat_dec_eq(v_idx_3415_, v_idx_3416_);
lean_dec(v_idx_3415_);
if (v___x_3417_ == 0)
{
return v___x_3413_;
}
else
{
lean_object* v___x_3418_; 
lean_inc(v_idx_3416_);
lean_inc(v_pos_3414_);
lean_dec_ref_known(v___x_3413_, 2);
v___x_3418_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(v_config_3411_, v_pos_3414_);
if (lean_ptr_tag(v___x_3418_) == 0)
{
lean_dec(v_idx_3416_);
return v___x_3418_;
}
else
{
lean_object* v_pos_3419_; lean_object* v_idx_3420_; uint8_t v___x_3421_; 
v_pos_3419_ = lean_ctor_get(v___x_3418_, 0);
v_idx_3420_ = lean_ctor_get(v_pos_3419_, 1);
v___x_3421_ = lean_nat_dec_eq(v_idx_3416_, v_idx_3420_);
lean_dec(v_idx_3416_);
if (v___x_3421_ == 0)
{
return v___x_3418_;
}
else
{
lean_object* v___x_3422_; 
lean_inc(v_idx_3420_);
lean_inc(v_pos_3419_);
lean_dec_ref_known(v___x_3418_, 2);
v___x_3422_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(v_config_3411_, v_pos_3419_);
if (lean_ptr_tag(v___x_3422_) == 0)
{
lean_dec(v_idx_3420_);
return v___x_3422_;
}
else
{
lean_object* v_pos_3423_; lean_object* v_idx_3424_; uint8_t v___x_3425_; 
v_pos_3423_ = lean_ctor_get(v___x_3422_, 0);
v_idx_3424_ = lean_ctor_get(v_pos_3423_, 1);
v___x_3425_ = lean_nat_dec_eq(v_idx_3420_, v_idx_3424_);
lean_dec(v_idx_3420_);
if (v___x_3425_ == 0)
{
return v___x_3422_;
}
else
{
lean_object* v___x_3426_; 
lean_inc(v_idx_3424_);
lean_inc(v_pos_3423_);
lean_dec_ref_known(v___x_3422_, 2);
v___x_3426_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(v_config_3411_, v_pos_3423_);
if (lean_ptr_tag(v___x_3426_) == 0)
{
lean_dec(v_idx_3424_);
return v___x_3426_;
}
else
{
lean_object* v_pos_3427_; lean_object* v_idx_3428_; uint8_t v___x_3429_; 
v_pos_3427_ = lean_ctor_get(v___x_3426_, 0);
v_idx_3428_ = lean_ctor_get(v_pos_3427_, 1);
v___x_3429_ = lean_nat_dec_eq(v_idx_3424_, v_idx_3428_);
lean_dec(v_idx_3424_);
if (v___x_3429_ == 0)
{
return v___x_3426_;
}
else
{
lean_object* v___x_3430_; 
lean_inc(v_pos_3427_);
lean_dec_ref_known(v___x_3426_, 2);
v___x_3430_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(v_config_3411_, v_pos_3427_);
return v___x_3430_;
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
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget___boxed(lean_object* v_config_3431_, lean_object* v_a_3432_){
_start:
{
lean_object* v_res_3433_; 
v_res_3433_ = l_Std_Http_URI_Parser_parseRequestTarget(v_config_3431_, v_a_3432_);
lean_dec_ref(v_config_3431_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(lean_object* v_config_3434_, lean_object* v_a_3435_){
_start:
{
lean_object* v___x_3436_; 
v___x_3436_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_3434_, v_a_3435_);
if (lean_ptr_tag(v___x_3436_) == 0)
{
lean_object* v_pos_3437_; lean_object* v_res_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3446_; 
v_pos_3437_ = lean_ctor_get(v___x_3436_, 0);
v_res_3438_ = lean_ctor_get(v___x_3436_, 1);
v_isSharedCheck_3446_ = !lean_is_exclusive(v___x_3436_);
if (v_isSharedCheck_3446_ == 0)
{
v___x_3440_ = v___x_3436_;
v_isShared_3441_ = v_isSharedCheck_3446_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_res_3438_);
lean_inc(v_pos_3437_);
lean_dec(v___x_3436_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3446_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3442_; lean_object* v___x_3444_; 
v___x_3442_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_res_3438_);
lean_dec(v_res_3438_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 1, v___x_3442_);
v___x_3444_ = v___x_3440_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v_pos_3437_);
lean_ctor_set(v_reuseFailAlloc_3445_, 1, v___x_3442_);
v___x_3444_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
return v___x_3444_;
}
}
}
else
{
lean_object* v_pos_3447_; lean_object* v_err_3448_; lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3455_; 
v_pos_3447_ = lean_ctor_get(v___x_3436_, 0);
v_err_3448_ = lean_ctor_get(v___x_3436_, 1);
v_isSharedCheck_3455_ = !lean_is_exclusive(v___x_3436_);
if (v_isSharedCheck_3455_ == 0)
{
v___x_3450_ = v___x_3436_;
v_isShared_3451_ = v_isSharedCheck_3455_;
goto v_resetjp_3449_;
}
else
{
lean_inc(v_err_3448_);
lean_inc(v_pos_3447_);
lean_dec(v___x_3436_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3455_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v___x_3453_; 
if (v_isShared_3451_ == 0)
{
v___x_3453_ = v___x_3450_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v_pos_3447_);
lean_ctor_set(v_reuseFailAlloc_3454_, 1, v_err_3448_);
v___x_3453_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
return v___x_3453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment___boxed(lean_object* v_config_3456_, lean_object* v_a_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3456_, v_a_3457_);
lean_dec_ref(v_config_3456_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(lean_object* v_config_3459_, lean_object* v_scheme_3460_, lean_object* v_a_3461_){
_start:
{
lean_object* v___x_3462_; 
v___x_3462_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3459_, v_a_3461_);
if (lean_ptr_tag(v___x_3462_) == 0)
{
lean_object* v_res_3463_; lean_object* v_pos_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3553_; 
v_res_3463_ = lean_ctor_get(v___x_3462_, 1);
v_pos_3464_ = lean_ctor_get(v___x_3462_, 0);
v_isSharedCheck_3553_ = !lean_is_exclusive(v___x_3462_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3466_ = v___x_3462_;
v_isShared_3467_ = v_isSharedCheck_3553_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_res_3463_);
lean_inc(v_pos_3464_);
lean_dec(v___x_3462_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3553_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v_fst_3468_; lean_object* v_snd_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3552_; 
v_fst_3468_ = lean_ctor_get(v_res_3463_, 0);
v_snd_3469_ = lean_ctor_get(v_res_3463_, 1);
v_isSharedCheck_3552_ = !lean_is_exclusive(v_res_3463_);
if (v_isSharedCheck_3552_ == 0)
{
v___x_3471_ = v_res_3463_;
v_isShared_3472_ = v_isSharedCheck_3552_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_snd_3469_);
lean_inc(v_fst_3468_);
lean_dec(v_res_3463_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3552_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___y_3474_; lean_object* v_pos_3475_; lean_object* v_res_3476_; lean_object* v_idx_3483_; lean_object* v___y_3484_; lean_object* v_pos_3485_; lean_object* v_err_3486_; lean_object* v_pos_3494_; lean_object* v_array_3495_; lean_object* v_idx_3496_; lean_object* v_res_3497_; lean_object* v_array_3514_; lean_object* v_idx_3515_; lean_object* v_pos_3517_; lean_object* v_array_3518_; lean_object* v_idx_3519_; lean_object* v_err_3520_; lean_object* v___x_3524_; uint8_t v___x_3525_; 
v_array_3514_ = lean_ctor_get(v_pos_3464_, 0);
lean_inc_ref(v_array_3514_);
v_idx_3515_ = lean_ctor_get(v_pos_3464_, 1);
lean_inc(v_idx_3515_);
v___x_3524_ = lean_byte_array_size(v_array_3514_);
v___x_3525_ = lean_nat_dec_lt(v_idx_3515_, v___x_3524_);
if (v___x_3525_ == 0)
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_box(0);
lean_inc(v_idx_3515_);
v_pos_3517_ = v_pos_3464_;
v_array_3518_ = v_array_3514_;
v_idx_3519_ = v_idx_3515_;
v_err_3520_ = v___x_3526_;
goto v___jp_3516_;
}
else
{
uint8_t v___x_3527_; uint8_t v_got_3528_; uint8_t v___x_3529_; 
v___x_3527_ = 63;
v_got_3528_ = lean_byte_array_fget(v_array_3514_, v_idx_3515_);
v___x_3529_ = lean_uint8_dec_eq(v_got_3528_, v___x_3527_);
if (v___x_3529_ == 0)
{
lean_object* v___x_3530_; 
v___x_3530_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3515_);
v_pos_3517_ = v_pos_3464_;
v_array_3518_ = v_array_3514_;
v_idx_3519_ = v_idx_3515_;
v_err_3520_ = v___x_3530_;
goto v___jp_3516_;
}
else
{
lean_object* v___x_3532_; uint8_t v_isShared_3533_; uint8_t v_isSharedCheck_3549_; 
v_isSharedCheck_3549_ = !lean_is_exclusive(v_pos_3464_);
if (v_isSharedCheck_3549_ == 0)
{
lean_object* v_unused_3550_; lean_object* v_unused_3551_; 
v_unused_3550_ = lean_ctor_get(v_pos_3464_, 1);
lean_dec(v_unused_3550_);
v_unused_3551_ = lean_ctor_get(v_pos_3464_, 0);
lean_dec(v_unused_3551_);
v___x_3532_ = v_pos_3464_;
v_isShared_3533_ = v_isSharedCheck_3549_;
goto v_resetjp_3531_;
}
else
{
lean_dec(v_pos_3464_);
v___x_3532_ = lean_box(0);
v_isShared_3533_ = v_isSharedCheck_3549_;
goto v_resetjp_3531_;
}
v_resetjp_3531_:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3537_; 
v___x_3534_ = lean_unsigned_to_nat(1u);
v___x_3535_ = lean_nat_add(v_idx_3515_, v___x_3534_);
if (v_isShared_3533_ == 0)
{
lean_ctor_set(v___x_3532_, 1, v___x_3535_);
v___x_3537_ = v___x_3532_;
goto v_reusejp_3536_;
}
else
{
lean_object* v_reuseFailAlloc_3548_; 
v_reuseFailAlloc_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3548_, 0, v_array_3514_);
lean_ctor_set(v_reuseFailAlloc_3548_, 1, v___x_3535_);
v___x_3537_ = v_reuseFailAlloc_3548_;
goto v_reusejp_3536_;
}
v_reusejp_3536_:
{
lean_object* v___x_3538_; 
v___x_3538_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3459_, v___x_3537_);
if (lean_ptr_tag(v___x_3538_) == 0)
{
lean_object* v_pos_3539_; lean_object* v_res_3540_; lean_object* v_array_3541_; lean_object* v_idx_3542_; lean_object* v___x_3543_; 
lean_dec(v_idx_3515_);
v_pos_3539_ = lean_ctor_get(v___x_3538_, 0);
lean_inc(v_pos_3539_);
v_res_3540_ = lean_ctor_get(v___x_3538_, 1);
lean_inc(v_res_3540_);
lean_dec_ref_known(v___x_3538_, 2);
v_array_3541_ = lean_ctor_get(v_pos_3539_, 0);
lean_inc_ref(v_array_3541_);
v_idx_3542_ = lean_ctor_get(v_pos_3539_, 1);
lean_inc(v_idx_3542_);
v___x_3543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3543_, 0, v_res_3540_);
v_pos_3494_ = v_pos_3539_;
v_array_3495_ = v_array_3541_;
v_idx_3496_ = v_idx_3542_;
v_res_3497_ = v___x_3543_;
goto v___jp_3493_;
}
else
{
lean_object* v_pos_3544_; lean_object* v_err_3545_; lean_object* v_array_3546_; lean_object* v_idx_3547_; 
v_pos_3544_ = lean_ctor_get(v___x_3538_, 0);
lean_inc(v_pos_3544_);
v_err_3545_ = lean_ctor_get(v___x_3538_, 1);
lean_inc(v_err_3545_);
lean_dec_ref_known(v___x_3538_, 2);
v_array_3546_ = lean_ctor_get(v_pos_3544_, 0);
lean_inc_ref(v_array_3546_);
v_idx_3547_ = lean_ctor_get(v_pos_3544_, 1);
lean_inc(v_idx_3547_);
v_pos_3517_ = v_pos_3544_;
v_array_3518_ = v_array_3546_;
v_idx_3519_ = v_idx_3547_;
v_err_3520_ = v_err_3545_;
goto v___jp_3516_;
}
}
}
}
}
v___jp_3473_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3480_; 
v___x_3477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3477_, 0, v_scheme_3460_);
lean_ctor_set(v___x_3477_, 1, v_fst_3468_);
lean_ctor_set(v___x_3477_, 2, v_snd_3469_);
lean_ctor_set(v___x_3477_, 3, v___y_3474_);
lean_ctor_set(v___x_3477_, 4, v_res_3476_);
v___x_3478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v___x_3478_);
lean_ctor_set(v___x_3466_, 0, v_pos_3475_);
v___x_3480_ = v___x_3466_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3481_; 
v_reuseFailAlloc_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3481_, 0, v_pos_3475_);
lean_ctor_set(v_reuseFailAlloc_3481_, 1, v___x_3478_);
v___x_3480_ = v_reuseFailAlloc_3481_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
return v___x_3480_;
}
}
v___jp_3482_:
{
lean_object* v_idx_3487_; uint8_t v___x_3488_; 
v_idx_3487_ = lean_ctor_get(v_pos_3485_, 1);
v___x_3488_ = lean_nat_dec_eq(v_idx_3483_, v_idx_3487_);
lean_dec(v_idx_3483_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3490_; 
lean_dec(v___y_3484_);
lean_dec(v_snd_3469_);
lean_dec(v_fst_3468_);
lean_del_object(v___x_3466_);
lean_dec_ref(v_scheme_3460_);
if (v_isShared_3472_ == 0)
{
lean_ctor_set_tag(v___x_3471_, 1);
lean_ctor_set(v___x_3471_, 1, v_err_3486_);
lean_ctor_set(v___x_3471_, 0, v_pos_3485_);
v___x_3490_ = v___x_3471_;
goto v_reusejp_3489_;
}
else
{
lean_object* v_reuseFailAlloc_3491_; 
v_reuseFailAlloc_3491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3491_, 0, v_pos_3485_);
lean_ctor_set(v_reuseFailAlloc_3491_, 1, v_err_3486_);
v___x_3490_ = v_reuseFailAlloc_3491_;
goto v_reusejp_3489_;
}
v_reusejp_3489_:
{
return v___x_3490_;
}
}
else
{
lean_object* v___x_3492_; 
lean_dec(v_err_3486_);
lean_del_object(v___x_3471_);
v___x_3492_ = lean_box(0);
v___y_3474_ = v___y_3484_;
v_pos_3475_ = v_pos_3485_;
v_res_3476_ = v___x_3492_;
goto v___jp_3473_;
}
}
v___jp_3493_:
{
lean_object* v___x_3498_; uint8_t v___x_3499_; 
v___x_3498_ = lean_byte_array_size(v_array_3495_);
v___x_3499_ = lean_nat_dec_lt(v_idx_3496_, v___x_3498_);
if (v___x_3499_ == 0)
{
lean_object* v___x_3500_; 
lean_dec_ref(v_array_3495_);
v___x_3500_ = lean_box(0);
v_idx_3483_ = v_idx_3496_;
v___y_3484_ = v_res_3497_;
v_pos_3485_ = v_pos_3494_;
v_err_3486_ = v___x_3500_;
goto v___jp_3482_;
}
else
{
uint8_t v___x_3501_; uint8_t v_got_3502_; uint8_t v___x_3503_; 
v___x_3501_ = 35;
v_got_3502_ = lean_byte_array_fget(v_array_3495_, v_idx_3496_);
v___x_3503_ = lean_uint8_dec_eq(v_got_3502_, v___x_3501_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3504_; 
lean_dec_ref(v_array_3495_);
v___x_3504_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v_idx_3483_ = v_idx_3496_;
v___y_3484_ = v_res_3497_;
v_pos_3485_ = v_pos_3494_;
v_err_3486_ = v___x_3504_;
goto v___jp_3482_;
}
else
{
lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
lean_dec_ref(v_pos_3494_);
v___x_3505_ = lean_unsigned_to_nat(1u);
v___x_3506_ = lean_nat_add(v_idx_3496_, v___x_3505_);
v___x_3507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3507_, 0, v_array_3495_);
lean_ctor_set(v___x_3507_, 1, v___x_3506_);
v___x_3508_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3459_, v___x_3507_);
if (lean_ptr_tag(v___x_3508_) == 0)
{
lean_object* v_pos_3509_; lean_object* v_res_3510_; lean_object* v___x_3511_; 
lean_dec(v_idx_3496_);
lean_del_object(v___x_3471_);
v_pos_3509_ = lean_ctor_get(v___x_3508_, 0);
lean_inc(v_pos_3509_);
v_res_3510_ = lean_ctor_get(v___x_3508_, 1);
lean_inc(v_res_3510_);
lean_dec_ref_known(v___x_3508_, 2);
v___x_3511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3511_, 0, v_res_3510_);
v___y_3474_ = v_res_3497_;
v_pos_3475_ = v_pos_3509_;
v_res_3476_ = v___x_3511_;
goto v___jp_3473_;
}
else
{
lean_object* v_pos_3512_; lean_object* v_err_3513_; 
v_pos_3512_ = lean_ctor_get(v___x_3508_, 0);
lean_inc(v_pos_3512_);
v_err_3513_ = lean_ctor_get(v___x_3508_, 1);
lean_inc(v_err_3513_);
lean_dec_ref_known(v___x_3508_, 2);
v_idx_3483_ = v_idx_3496_;
v___y_3484_ = v_res_3497_;
v_pos_3485_ = v_pos_3512_;
v_err_3486_ = v_err_3513_;
goto v___jp_3482_;
}
}
}
}
v___jp_3516_:
{
uint8_t v___x_3521_; 
v___x_3521_ = lean_nat_dec_eq(v_idx_3515_, v_idx_3519_);
lean_dec(v_idx_3515_);
if (v___x_3521_ == 0)
{
lean_object* v___x_3522_; 
lean_dec(v_idx_3519_);
lean_dec_ref(v_array_3518_);
lean_del_object(v___x_3471_);
lean_dec(v_snd_3469_);
lean_dec(v_fst_3468_);
lean_del_object(v___x_3466_);
lean_dec_ref(v_scheme_3460_);
v___x_3522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3522_, 0, v_pos_3517_);
lean_ctor_set(v___x_3522_, 1, v_err_3520_);
return v___x_3522_;
}
else
{
lean_object* v___x_3523_; 
lean_dec(v_err_3520_);
v___x_3523_ = lean_box(0);
v_pos_3494_ = v_pos_3517_;
v_array_3495_ = v_array_3518_;
v_idx_3496_ = v_idx_3519_;
v_res_3497_ = v___x_3523_;
goto v___jp_3493_;
}
}
}
}
}
else
{
lean_object* v_pos_3554_; lean_object* v_err_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3562_; 
lean_dec_ref(v_scheme_3460_);
v_pos_3554_ = lean_ctor_get(v___x_3462_, 0);
v_err_3555_ = lean_ctor_get(v___x_3462_, 1);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3462_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3557_ = v___x_3462_;
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_err_3555_);
lean_inc(v_pos_3554_);
lean_dec(v___x_3462_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3562_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3560_; 
if (v_isShared_3558_ == 0)
{
v___x_3560_ = v___x_3557_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v_pos_3554_);
lean_ctor_set(v_reuseFailAlloc_3561_, 1, v_err_3555_);
v___x_3560_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
return v___x_3560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri___boxed(lean_object* v_config_3563_, lean_object* v_scheme_3564_, lean_object* v_a_3565_){
_start:
{
lean_object* v_res_3566_; 
v_res_3566_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(v_config_3563_, v_scheme_3564_, v_a_3565_);
lean_dec_ref(v_config_3563_);
return v_res_3566_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(lean_object* v_config_3570_, lean_object* v_a_3571_){
_start:
{
lean_object* v___x_3572_; 
v___x_3572_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_3570_, v_a_3571_);
if (lean_ptr_tag(v___x_3572_) == 0)
{
lean_object* v_res_3573_; 
v_res_3573_ = lean_ctor_get(v___x_3572_, 1);
if (lean_obj_tag(v_res_3573_) == 1)
{
lean_object* v_pos_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3673_; 
lean_inc_ref(v_res_3573_);
v_pos_3574_ = lean_ctor_get(v___x_3572_, 0);
v_isSharedCheck_3673_ = !lean_is_exclusive(v___x_3572_);
if (v_isSharedCheck_3673_ == 0)
{
lean_object* v_unused_3674_; 
v_unused_3674_ = lean_ctor_get(v___x_3572_, 1);
lean_dec(v_unused_3674_);
v___x_3576_ = v___x_3572_;
v_isShared_3577_ = v_isSharedCheck_3673_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_pos_3574_);
lean_dec(v___x_3572_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3673_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
uint8_t v___x_3578_; lean_object* v___x_3579_; 
v___x_3578_ = 1;
v___x_3579_ = l_Std_Http_URI_Parser_parsePath(v_config_3570_, v___x_3578_, v___x_3578_, v_pos_3574_);
if (lean_ptr_tag(v___x_3579_) == 0)
{
lean_object* v_pos_3580_; lean_object* v_res_3581_; lean_object* v___x_3583_; uint8_t v_isShared_3584_; uint8_t v_isSharedCheck_3663_; 
v_pos_3580_ = lean_ctor_get(v___x_3579_, 0);
v_res_3581_ = lean_ctor_get(v___x_3579_, 1);
v_isSharedCheck_3663_ = !lean_is_exclusive(v___x_3579_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3583_ = v___x_3579_;
v_isShared_3584_ = v_isSharedCheck_3663_;
goto v_resetjp_3582_;
}
else
{
lean_inc(v_res_3581_);
lean_inc(v_pos_3580_);
lean_dec(v___x_3579_);
v___x_3583_ = lean_box(0);
v_isShared_3584_ = v_isSharedCheck_3663_;
goto v_resetjp_3582_;
}
v_resetjp_3582_:
{
lean_object* v___y_3586_; lean_object* v_pos_3587_; lean_object* v_res_3588_; lean_object* v___y_3594_; lean_object* v_idx_3595_; lean_object* v_pos_3596_; lean_object* v_err_3597_; lean_object* v_pos_3605_; lean_object* v_array_3606_; lean_object* v_idx_3607_; lean_object* v_res_3608_; lean_object* v_array_3625_; lean_object* v_idx_3626_; lean_object* v_pos_3628_; lean_object* v_array_3629_; lean_object* v_idx_3630_; lean_object* v_err_3631_; lean_object* v___x_3635_; uint8_t v___x_3636_; 
v_array_3625_ = lean_ctor_get(v_pos_3580_, 0);
lean_inc_ref(v_array_3625_);
v_idx_3626_ = lean_ctor_get(v_pos_3580_, 1);
lean_inc(v_idx_3626_);
v___x_3635_ = lean_byte_array_size(v_array_3625_);
v___x_3636_ = lean_nat_dec_lt(v_idx_3626_, v___x_3635_);
if (v___x_3636_ == 0)
{
lean_object* v___x_3637_; 
v___x_3637_ = lean_box(0);
lean_inc(v_idx_3626_);
v_pos_3628_ = v_pos_3580_;
v_array_3629_ = v_array_3625_;
v_idx_3630_ = v_idx_3626_;
v_err_3631_ = v___x_3637_;
goto v___jp_3627_;
}
else
{
uint8_t v___x_3638_; uint8_t v_got_3639_; uint8_t v___x_3640_; 
v___x_3638_ = 63;
v_got_3639_ = lean_byte_array_fget(v_array_3625_, v_idx_3626_);
v___x_3640_ = lean_uint8_dec_eq(v_got_3639_, v___x_3638_);
if (v___x_3640_ == 0)
{
lean_object* v___x_3641_; 
v___x_3641_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3626_);
v_pos_3628_ = v_pos_3580_;
v_array_3629_ = v_array_3625_;
v_idx_3630_ = v_idx_3626_;
v_err_3631_ = v___x_3641_;
goto v___jp_3627_;
}
else
{
lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3660_; 
v_isSharedCheck_3660_ = !lean_is_exclusive(v_pos_3580_);
if (v_isSharedCheck_3660_ == 0)
{
lean_object* v_unused_3661_; lean_object* v_unused_3662_; 
v_unused_3661_ = lean_ctor_get(v_pos_3580_, 1);
lean_dec(v_unused_3661_);
v_unused_3662_ = lean_ctor_get(v_pos_3580_, 0);
lean_dec(v_unused_3662_);
v___x_3643_ = v_pos_3580_;
v_isShared_3644_ = v_isSharedCheck_3660_;
goto v_resetjp_3642_;
}
else
{
lean_dec(v_pos_3580_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3660_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3648_; 
v___x_3645_ = lean_unsigned_to_nat(1u);
v___x_3646_ = lean_nat_add(v_idx_3626_, v___x_3645_);
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 1, v___x_3646_);
v___x_3648_ = v___x_3643_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v_array_3625_);
lean_ctor_set(v_reuseFailAlloc_3659_, 1, v___x_3646_);
v___x_3648_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
lean_object* v___x_3649_; 
v___x_3649_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3570_, v___x_3648_);
if (lean_ptr_tag(v___x_3649_) == 0)
{
lean_object* v_pos_3650_; lean_object* v_res_3651_; lean_object* v_array_3652_; lean_object* v_idx_3653_; lean_object* v___x_3654_; 
lean_dec(v_idx_3626_);
v_pos_3650_ = lean_ctor_get(v___x_3649_, 0);
lean_inc(v_pos_3650_);
v_res_3651_ = lean_ctor_get(v___x_3649_, 1);
lean_inc(v_res_3651_);
lean_dec_ref_known(v___x_3649_, 2);
v_array_3652_ = lean_ctor_get(v_pos_3650_, 0);
lean_inc_ref(v_array_3652_);
v_idx_3653_ = lean_ctor_get(v_pos_3650_, 1);
lean_inc(v_idx_3653_);
v___x_3654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3654_, 0, v_res_3651_);
v_pos_3605_ = v_pos_3650_;
v_array_3606_ = v_array_3652_;
v_idx_3607_ = v_idx_3653_;
v_res_3608_ = v___x_3654_;
goto v___jp_3604_;
}
else
{
lean_object* v_pos_3655_; lean_object* v_err_3656_; lean_object* v_array_3657_; lean_object* v_idx_3658_; 
v_pos_3655_ = lean_ctor_get(v___x_3649_, 0);
lean_inc(v_pos_3655_);
v_err_3656_ = lean_ctor_get(v___x_3649_, 1);
lean_inc(v_err_3656_);
lean_dec_ref_known(v___x_3649_, 2);
v_array_3657_ = lean_ctor_get(v_pos_3655_, 0);
lean_inc_ref(v_array_3657_);
v_idx_3658_ = lean_ctor_get(v_pos_3655_, 1);
lean_inc(v_idx_3658_);
v_pos_3628_ = v_pos_3655_;
v_array_3629_ = v_array_3657_;
v_idx_3630_ = v_idx_3658_;
v_err_3631_ = v_err_3656_;
goto v___jp_3627_;
}
}
}
}
}
v___jp_3585_:
{
lean_object* v___x_3589_; lean_object* v___x_3591_; 
v___x_3589_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3589_, 0, v_res_3573_);
lean_ctor_set(v___x_3589_, 1, v_res_3581_);
lean_ctor_set(v___x_3589_, 2, v___y_3586_);
lean_ctor_set(v___x_3589_, 3, v_res_3588_);
if (v_isShared_3584_ == 0)
{
lean_ctor_set(v___x_3583_, 1, v___x_3589_);
lean_ctor_set(v___x_3583_, 0, v_pos_3587_);
v___x_3591_ = v___x_3583_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_pos_3587_);
lean_ctor_set(v_reuseFailAlloc_3592_, 1, v___x_3589_);
v___x_3591_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
return v___x_3591_;
}
}
v___jp_3593_:
{
lean_object* v_idx_3598_; uint8_t v___x_3599_; 
v_idx_3598_ = lean_ctor_get(v_pos_3596_, 1);
v___x_3599_ = lean_nat_dec_eq(v_idx_3595_, v_idx_3598_);
lean_dec(v_idx_3595_);
if (v___x_3599_ == 0)
{
lean_object* v___x_3601_; 
lean_dec(v___y_3594_);
lean_del_object(v___x_3583_);
lean_dec(v_res_3581_);
lean_dec_ref_known(v_res_3573_, 1);
if (v_isShared_3577_ == 0)
{
lean_ctor_set_tag(v___x_3576_, 1);
lean_ctor_set(v___x_3576_, 1, v_err_3597_);
lean_ctor_set(v___x_3576_, 0, v_pos_3596_);
v___x_3601_ = v___x_3576_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v_pos_3596_);
lean_ctor_set(v_reuseFailAlloc_3602_, 1, v_err_3597_);
v___x_3601_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
return v___x_3601_;
}
}
else
{
lean_object* v___x_3603_; 
lean_dec(v_err_3597_);
lean_del_object(v___x_3576_);
v___x_3603_ = lean_box(0);
v___y_3586_ = v___y_3594_;
v_pos_3587_ = v_pos_3596_;
v_res_3588_ = v___x_3603_;
goto v___jp_3585_;
}
}
v___jp_3604_:
{
lean_object* v___x_3609_; uint8_t v___x_3610_; 
v___x_3609_ = lean_byte_array_size(v_array_3606_);
v___x_3610_ = lean_nat_dec_lt(v_idx_3607_, v___x_3609_);
if (v___x_3610_ == 0)
{
lean_object* v___x_3611_; 
lean_dec_ref(v_array_3606_);
v___x_3611_ = lean_box(0);
v___y_3594_ = v_res_3608_;
v_idx_3595_ = v_idx_3607_;
v_pos_3596_ = v_pos_3605_;
v_err_3597_ = v___x_3611_;
goto v___jp_3593_;
}
else
{
uint8_t v___x_3612_; uint8_t v_got_3613_; uint8_t v___x_3614_; 
v___x_3612_ = 35;
v_got_3613_ = lean_byte_array_fget(v_array_3606_, v_idx_3607_);
v___x_3614_ = lean_uint8_dec_eq(v_got_3613_, v___x_3612_);
if (v___x_3614_ == 0)
{
lean_object* v___x_3615_; 
lean_dec_ref(v_array_3606_);
v___x_3615_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_3594_ = v_res_3608_;
v_idx_3595_ = v_idx_3607_;
v_pos_3596_ = v_pos_3605_;
v_err_3597_ = v___x_3615_;
goto v___jp_3593_;
}
else
{
lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
lean_dec_ref(v_pos_3605_);
v___x_3616_ = lean_unsigned_to_nat(1u);
v___x_3617_ = lean_nat_add(v_idx_3607_, v___x_3616_);
v___x_3618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3618_, 0, v_array_3606_);
lean_ctor_set(v___x_3618_, 1, v___x_3617_);
v___x_3619_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3570_, v___x_3618_);
if (lean_ptr_tag(v___x_3619_) == 0)
{
lean_object* v_pos_3620_; lean_object* v_res_3621_; lean_object* v___x_3622_; 
lean_dec(v_idx_3607_);
lean_del_object(v___x_3576_);
v_pos_3620_ = lean_ctor_get(v___x_3619_, 0);
lean_inc(v_pos_3620_);
v_res_3621_ = lean_ctor_get(v___x_3619_, 1);
lean_inc(v_res_3621_);
lean_dec_ref_known(v___x_3619_, 2);
v___x_3622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3622_, 0, v_res_3621_);
v___y_3586_ = v_res_3608_;
v_pos_3587_ = v_pos_3620_;
v_res_3588_ = v___x_3622_;
goto v___jp_3585_;
}
else
{
lean_object* v_pos_3623_; lean_object* v_err_3624_; 
v_pos_3623_ = lean_ctor_get(v___x_3619_, 0);
lean_inc(v_pos_3623_);
v_err_3624_ = lean_ctor_get(v___x_3619_, 1);
lean_inc(v_err_3624_);
lean_dec_ref_known(v___x_3619_, 2);
v___y_3594_ = v_res_3608_;
v_idx_3595_ = v_idx_3607_;
v_pos_3596_ = v_pos_3623_;
v_err_3597_ = v_err_3624_;
goto v___jp_3593_;
}
}
}
}
v___jp_3627_:
{
uint8_t v___x_3632_; 
v___x_3632_ = lean_nat_dec_eq(v_idx_3626_, v_idx_3630_);
lean_dec(v_idx_3626_);
if (v___x_3632_ == 0)
{
lean_object* v___x_3633_; 
lean_dec(v_idx_3630_);
lean_dec_ref(v_array_3629_);
lean_del_object(v___x_3583_);
lean_dec(v_res_3581_);
lean_del_object(v___x_3576_);
lean_dec_ref_known(v_res_3573_, 1);
v___x_3633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3633_, 0, v_pos_3628_);
lean_ctor_set(v___x_3633_, 1, v_err_3631_);
return v___x_3633_;
}
else
{
lean_object* v___x_3634_; 
lean_dec(v_err_3631_);
v___x_3634_ = lean_box(0);
v_pos_3605_ = v_pos_3628_;
v_array_3606_ = v_array_3629_;
v_idx_3607_ = v_idx_3630_;
v_res_3608_ = v___x_3634_;
goto v___jp_3604_;
}
}
}
}
else
{
lean_object* v_pos_3664_; lean_object* v_err_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3672_; 
lean_del_object(v___x_3576_);
lean_dec_ref_known(v_res_3573_, 1);
v_pos_3664_ = lean_ctor_get(v___x_3579_, 0);
v_err_3665_ = lean_ctor_get(v___x_3579_, 1);
v_isSharedCheck_3672_ = !lean_is_exclusive(v___x_3579_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3667_ = v___x_3579_;
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_err_3665_);
lean_inc(v_pos_3664_);
lean_dec(v___x_3579_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___x_3670_; 
if (v_isShared_3668_ == 0)
{
v___x_3670_ = v___x_3667_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_pos_3664_);
lean_ctor_set(v_reuseFailAlloc_3671_, 1, v_err_3665_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
}
}
else
{
lean_object* v_pos_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3683_; 
v_pos_3675_ = lean_ctor_get(v___x_3572_, 0);
v_isSharedCheck_3683_ = !lean_is_exclusive(v___x_3572_);
if (v_isSharedCheck_3683_ == 0)
{
lean_object* v_unused_3684_; 
v_unused_3684_ = lean_ctor_get(v___x_3572_, 1);
lean_dec(v_unused_3684_);
v___x_3677_ = v___x_3572_;
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_pos_3675_);
lean_dec(v___x_3572_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v___x_3679_; lean_object* v___x_3681_; 
v___x_3679_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__1));
if (v_isShared_3678_ == 0)
{
lean_ctor_set_tag(v___x_3677_, 1);
lean_ctor_set(v___x_3677_, 1, v___x_3679_);
v___x_3681_ = v___x_3677_;
goto v_reusejp_3680_;
}
else
{
lean_object* v_reuseFailAlloc_3682_; 
v_reuseFailAlloc_3682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3682_, 0, v_pos_3675_);
lean_ctor_set(v_reuseFailAlloc_3682_, 1, v___x_3679_);
v___x_3681_ = v_reuseFailAlloc_3682_;
goto v_reusejp_3680_;
}
v_reusejp_3680_:
{
return v___x_3681_;
}
}
}
}
else
{
lean_object* v_pos_3685_; lean_object* v_err_3686_; lean_object* v___x_3688_; uint8_t v_isShared_3689_; uint8_t v_isSharedCheck_3693_; 
v_pos_3685_ = lean_ctor_get(v___x_3572_, 0);
v_err_3686_ = lean_ctor_get(v___x_3572_, 1);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3572_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3688_ = v___x_3572_;
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
else
{
lean_inc(v_err_3686_);
lean_inc(v_pos_3685_);
lean_dec(v___x_3572_);
v___x_3688_ = lean_box(0);
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
v_resetjp_3687_:
{
lean_object* v___x_3691_; 
if (v_isShared_3689_ == 0)
{
v___x_3691_ = v___x_3688_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_pos_3685_);
lean_ctor_set(v_reuseFailAlloc_3692_, 1, v_err_3686_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___boxed(lean_object* v_config_3694_, lean_object* v_a_3695_){
_start:
{
lean_object* v_res_3696_; 
v_res_3696_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(v_config_3694_, v_a_3695_);
lean_dec_ref(v_config_3694_);
return v_res_3696_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(lean_object* v_a_3697_, lean_object* v_i_3698_){
_start:
{
lean_object* v___x_3699_; uint8_t v___x_3700_; 
v___x_3699_ = lean_byte_array_size(v_a_3697_);
v___x_3700_ = lean_nat_dec_lt(v_i_3698_, v___x_3699_);
if (v___x_3700_ == 0)
{
lean_object* v___x_3701_; 
lean_dec(v_i_3698_);
v___x_3701_ = lean_box(0);
return v___x_3701_;
}
else
{
uint8_t v___x_3702_; uint8_t v___x_3703_; uint8_t v___x_3704_; 
v___x_3702_ = lean_byte_array_fget(v_a_3697_, v_i_3698_);
v___x_3703_ = 58;
v___x_3704_ = lean_uint8_dec_eq(v___x_3702_, v___x_3703_);
if (v___x_3704_ == 0)
{
lean_object* v___x_3705_; lean_object* v___x_3706_; 
v___x_3705_ = lean_unsigned_to_nat(1u);
v___x_3706_ = lean_nat_add(v_i_3698_, v___x_3705_);
lean_dec(v_i_3698_);
v_i_3698_ = v___x_3706_;
goto _start;
}
else
{
lean_object* v___x_3708_; 
v___x_3708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3708_, 0, v_i_3698_);
return v___x_3708_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0___boxed(lean_object* v_a_3709_, lean_object* v_i_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(v_a_3709_, v_i_3710_);
lean_dec_ref(v_a_3709_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(lean_object* v_config_3715_, lean_object* v_a_3716_){
_start:
{
uint8_t v___x_3717_; uint8_t v___x_3718_; lean_object* v___x_3719_; 
v___x_3717_ = 0;
v___x_3718_ = 1;
v___x_3719_ = l_Std_Http_URI_Parser_parsePath(v_config_3715_, v___x_3717_, v___x_3718_, v_a_3716_);
if (lean_ptr_tag(v___x_3719_) == 0)
{
lean_object* v_pos_3720_; lean_object* v_res_3721_; lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3810_; 
v_pos_3720_ = lean_ctor_get(v___x_3719_, 0);
v_res_3721_ = lean_ctor_get(v___x_3719_, 1);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3719_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3723_ = v___x_3719_;
v_isShared_3724_ = v_isSharedCheck_3810_;
goto v_resetjp_3722_;
}
else
{
lean_inc(v_res_3721_);
lean_inc(v_pos_3720_);
lean_dec(v___x_3719_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3810_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v___y_3726_; lean_object* v_pos_3727_; lean_object* v_res_3728_; lean_object* v___y_3735_; lean_object* v_idx_3736_; lean_object* v_pos_3737_; lean_object* v_err_3738_; lean_object* v_pos_3744_; lean_object* v_array_3745_; lean_object* v_idx_3746_; lean_object* v_res_3747_; lean_object* v_pos_3765_; lean_object* v_err_3766_; uint8_t v_absolute_3801_; 
v_absolute_3801_ = lean_ctor_get_uint8(v_res_3721_, sizeof(void*)*1);
if (v_absolute_3801_ == 0)
{
lean_object* v_segments_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; uint8_t v___x_3805_; 
v_segments_3802_ = lean_ctor_get(v_res_3721_, 0);
v___x_3803_ = lean_unsigned_to_nat(0u);
v___x_3804_ = lean_array_get_size(v_segments_3802_);
v___x_3805_ = lean_nat_dec_lt(v___x_3803_, v___x_3804_);
if (v___x_3805_ == 0)
{
goto v___jp_3780_;
}
else
{
lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3806_ = lean_array_fget_borrowed(v_segments_3802_, v___x_3803_);
v___x_3807_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(v___x_3806_, v___x_3803_);
if (!lean_is_scalar(v___x_3807_))
{
lean_object* v___x_3808_; lean_object* v___x_3809_; 
lean_dec_ref_known(v___x_3807_, 1);
lean_del_object(v___x_3723_);
lean_dec(v_res_3721_);
v___x_3808_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__1));
v___x_3809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3809_, 0, v_pos_3720_);
lean_ctor_set(v___x_3809_, 1, v___x_3808_);
return v___x_3809_;
}
else
{
goto v___jp_3780_;
}
}
}
else
{
goto v___jp_3780_;
}
v___jp_3725_:
{
lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3732_; 
v___x_3729_ = lean_box(0);
v___x_3730_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3729_);
lean_ctor_set(v___x_3730_, 1, v_res_3721_);
lean_ctor_set(v___x_3730_, 2, v___y_3726_);
lean_ctor_set(v___x_3730_, 3, v_res_3728_);
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 1, v___x_3730_);
lean_ctor_set(v___x_3723_, 0, v_pos_3727_);
v___x_3732_ = v___x_3723_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_pos_3727_);
lean_ctor_set(v_reuseFailAlloc_3733_, 1, v___x_3730_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
v___jp_3734_:
{
lean_object* v_idx_3739_; uint8_t v___x_3740_; 
v_idx_3739_ = lean_ctor_get(v_pos_3737_, 1);
v___x_3740_ = lean_nat_dec_eq(v_idx_3736_, v_idx_3739_);
lean_dec(v_idx_3736_);
if (v___x_3740_ == 0)
{
lean_object* v___x_3741_; 
lean_dec(v___y_3735_);
lean_del_object(v___x_3723_);
lean_dec(v_res_3721_);
v___x_3741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3741_, 0, v_pos_3737_);
lean_ctor_set(v___x_3741_, 1, v_err_3738_);
return v___x_3741_;
}
else
{
lean_object* v___x_3742_; 
lean_dec(v_err_3738_);
v___x_3742_ = lean_box(0);
v___y_3726_ = v___y_3735_;
v_pos_3727_ = v_pos_3737_;
v_res_3728_ = v___x_3742_;
goto v___jp_3725_;
}
}
v___jp_3743_:
{
lean_object* v___x_3748_; uint8_t v___x_3749_; 
v___x_3748_ = lean_byte_array_size(v_array_3745_);
v___x_3749_ = lean_nat_dec_lt(v_idx_3746_, v___x_3748_);
if (v___x_3749_ == 0)
{
lean_object* v___x_3750_; 
lean_dec_ref(v_array_3745_);
v___x_3750_ = lean_box(0);
v___y_3735_ = v_res_3747_;
v_idx_3736_ = v_idx_3746_;
v_pos_3737_ = v_pos_3744_;
v_err_3738_ = v___x_3750_;
goto v___jp_3734_;
}
else
{
uint8_t v___x_3751_; uint8_t v_got_3752_; uint8_t v___x_3753_; 
v___x_3751_ = 35;
v_got_3752_ = lean_byte_array_fget(v_array_3745_, v_idx_3746_);
v___x_3753_ = lean_uint8_dec_eq(v_got_3752_, v___x_3751_);
if (v___x_3753_ == 0)
{
lean_object* v___x_3754_; 
lean_dec_ref(v_array_3745_);
v___x_3754_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_3735_ = v_res_3747_;
v_idx_3736_ = v_idx_3746_;
v_pos_3737_ = v_pos_3744_;
v_err_3738_ = v___x_3754_;
goto v___jp_3734_;
}
else
{
lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; 
lean_dec_ref(v_pos_3744_);
v___x_3755_ = lean_unsigned_to_nat(1u);
v___x_3756_ = lean_nat_add(v_idx_3746_, v___x_3755_);
v___x_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3757_, 0, v_array_3745_);
lean_ctor_set(v___x_3757_, 1, v___x_3756_);
v___x_3758_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3715_, v___x_3757_);
if (lean_ptr_tag(v___x_3758_) == 0)
{
lean_object* v_pos_3759_; lean_object* v_res_3760_; lean_object* v___x_3761_; 
lean_dec(v_idx_3746_);
v_pos_3759_ = lean_ctor_get(v___x_3758_, 0);
lean_inc(v_pos_3759_);
v_res_3760_ = lean_ctor_get(v___x_3758_, 1);
lean_inc(v_res_3760_);
lean_dec_ref_known(v___x_3758_, 2);
v___x_3761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3761_, 0, v_res_3760_);
v___y_3726_ = v_res_3747_;
v_pos_3727_ = v_pos_3759_;
v_res_3728_ = v___x_3761_;
goto v___jp_3725_;
}
else
{
lean_object* v_pos_3762_; lean_object* v_err_3763_; 
v_pos_3762_ = lean_ctor_get(v___x_3758_, 0);
lean_inc(v_pos_3762_);
v_err_3763_ = lean_ctor_get(v___x_3758_, 1);
lean_inc(v_err_3763_);
lean_dec_ref_known(v___x_3758_, 2);
v___y_3735_ = v_res_3747_;
v_idx_3736_ = v_idx_3746_;
v_pos_3737_ = v_pos_3762_;
v_err_3738_ = v_err_3763_;
goto v___jp_3734_;
}
}
}
}
v___jp_3764_:
{
lean_object* v_idx_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3778_; 
v_idx_3767_ = lean_ctor_get(v_pos_3720_, 1);
v_isSharedCheck_3778_ = !lean_is_exclusive(v_pos_3720_);
if (v_isSharedCheck_3778_ == 0)
{
lean_object* v_unused_3779_; 
v_unused_3779_ = lean_ctor_get(v_pos_3720_, 0);
lean_dec(v_unused_3779_);
v___x_3769_ = v_pos_3720_;
v_isShared_3770_ = v_isSharedCheck_3778_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_idx_3767_);
lean_dec(v_pos_3720_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3778_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v_array_3771_; lean_object* v_idx_3772_; uint8_t v___x_3773_; 
v_array_3771_ = lean_ctor_get(v_pos_3765_, 0);
v_idx_3772_ = lean_ctor_get(v_pos_3765_, 1);
v___x_3773_ = lean_nat_dec_eq(v_idx_3767_, v_idx_3772_);
lean_dec(v_idx_3767_);
if (v___x_3773_ == 0)
{
lean_object* v___x_3775_; 
lean_del_object(v___x_3723_);
lean_dec(v_res_3721_);
if (v_isShared_3770_ == 0)
{
lean_ctor_set_tag(v___x_3769_, 1);
lean_ctor_set(v___x_3769_, 1, v_err_3766_);
lean_ctor_set(v___x_3769_, 0, v_pos_3765_);
v___x_3775_ = v___x_3769_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_pos_3765_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v_err_3766_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
else
{
lean_object* v___x_3777_; 
lean_inc(v_idx_3772_);
lean_inc_ref(v_array_3771_);
lean_del_object(v___x_3769_);
lean_dec(v_err_3766_);
v___x_3777_ = lean_box(0);
v_pos_3744_ = v_pos_3765_;
v_array_3745_ = v_array_3771_;
v_idx_3746_ = v_idx_3772_;
v_res_3747_ = v___x_3777_;
goto v___jp_3743_;
}
}
}
v___jp_3780_:
{
lean_object* v_array_3781_; lean_object* v_idx_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; 
v_array_3781_ = lean_ctor_get(v_pos_3720_, 0);
v_idx_3782_ = lean_ctor_get(v_pos_3720_, 1);
v___x_3783_ = lean_byte_array_size(v_array_3781_);
v___x_3784_ = lean_nat_dec_lt(v_idx_3782_, v___x_3783_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = lean_box(0);
lean_inc(v_pos_3720_);
v_pos_3765_ = v_pos_3720_;
v_err_3766_ = v___x_3785_;
goto v___jp_3764_;
}
else
{
uint8_t v___x_3786_; uint8_t v_got_3787_; uint8_t v___x_3788_; 
v___x_3786_ = 63;
v_got_3787_ = lean_byte_array_fget(v_array_3781_, v_idx_3782_);
v___x_3788_ = lean_uint8_dec_eq(v_got_3787_, v___x_3786_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; 
v___x_3789_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_pos_3720_);
v_pos_3765_ = v_pos_3720_;
v_err_3766_ = v___x_3789_;
goto v___jp_3764_;
}
else
{
lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3790_ = lean_unsigned_to_nat(1u);
v___x_3791_ = lean_nat_add(v_idx_3782_, v___x_3790_);
lean_inc_ref(v_array_3781_);
v___x_3792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3792_, 0, v_array_3781_);
lean_ctor_set(v___x_3792_, 1, v___x_3791_);
v___x_3793_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3715_, v___x_3792_);
if (lean_ptr_tag(v___x_3793_) == 0)
{
lean_object* v_pos_3794_; lean_object* v_res_3795_; lean_object* v_array_3796_; lean_object* v_idx_3797_; lean_object* v___x_3798_; 
lean_dec(v_pos_3720_);
v_pos_3794_ = lean_ctor_get(v___x_3793_, 0);
lean_inc(v_pos_3794_);
v_res_3795_ = lean_ctor_get(v___x_3793_, 1);
lean_inc(v_res_3795_);
lean_dec_ref_known(v___x_3793_, 2);
v_array_3796_ = lean_ctor_get(v_pos_3794_, 0);
lean_inc_ref(v_array_3796_);
v_idx_3797_ = lean_ctor_get(v_pos_3794_, 1);
lean_inc(v_idx_3797_);
v___x_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3798_, 0, v_res_3795_);
v_pos_3744_ = v_pos_3794_;
v_array_3745_ = v_array_3796_;
v_idx_3746_ = v_idx_3797_;
v_res_3747_ = v___x_3798_;
goto v___jp_3743_;
}
else
{
lean_object* v_pos_3799_; lean_object* v_err_3800_; 
v_pos_3799_ = lean_ctor_get(v___x_3793_, 0);
lean_inc(v_pos_3799_);
v_err_3800_ = lean_ctor_get(v___x_3793_, 1);
lean_inc(v_err_3800_);
lean_dec_ref_known(v___x_3793_, 2);
v_pos_3765_ = v_pos_3799_;
v_err_3766_ = v_err_3800_;
goto v___jp_3764_;
}
}
}
}
}
}
else
{
lean_object* v_pos_3811_; lean_object* v_err_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3819_; 
v_pos_3811_ = lean_ctor_get(v___x_3719_, 0);
v_err_3812_ = lean_ctor_get(v___x_3719_, 1);
v_isSharedCheck_3819_ = !lean_is_exclusive(v___x_3719_);
if (v_isSharedCheck_3819_ == 0)
{
v___x_3814_ = v___x_3719_;
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_err_3812_);
lean_inc(v_pos_3811_);
lean_dec(v___x_3719_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3817_; 
if (v_isShared_3815_ == 0)
{
v___x_3817_ = v___x_3814_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3818_; 
v_reuseFailAlloc_3818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3818_, 0, v_pos_3811_);
lean_ctor_set(v_reuseFailAlloc_3818_, 1, v_err_3812_);
v___x_3817_ = v_reuseFailAlloc_3818_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
return v___x_3817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___boxed(lean_object* v_config_3820_, lean_object* v_a_3821_){
_start:
{
lean_object* v_res_3822_; 
v_res_3822_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(v_config_3820_, v_a_3821_);
lean_dec_ref(v_config_3820_);
return v_res_3822_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference(lean_object* v_config_3823_, lean_object* v_a_3824_){
_start:
{
lean_object* v_err_3826_; lean_object* v___x_3873_; 
lean_inc_ref(v_a_3824_);
v___x_3873_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3823_, v_a_3824_);
if (lean_ptr_tag(v___x_3873_) == 0)
{
lean_object* v_pos_3874_; lean_object* v_res_3875_; lean_object* v_array_3876_; lean_object* v_idx_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3894_; 
v_pos_3874_ = lean_ctor_get(v___x_3873_, 0);
lean_inc(v_pos_3874_);
v_res_3875_ = lean_ctor_get(v___x_3873_, 1);
lean_inc(v_res_3875_);
lean_dec_ref_known(v___x_3873_, 2);
v_array_3876_ = lean_ctor_get(v_pos_3874_, 0);
v_idx_3877_ = lean_ctor_get(v_pos_3874_, 1);
v_isSharedCheck_3894_ = !lean_is_exclusive(v_pos_3874_);
if (v_isSharedCheck_3894_ == 0)
{
v___x_3879_ = v_pos_3874_;
v_isShared_3880_ = v_isSharedCheck_3894_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_idx_3877_);
lean_inc(v_array_3876_);
lean_dec(v_pos_3874_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3894_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v___x_3881_; uint8_t v___x_3882_; 
v___x_3881_ = lean_byte_array_size(v_array_3876_);
v___x_3882_ = lean_nat_dec_lt(v_idx_3877_, v___x_3881_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; 
lean_del_object(v___x_3879_);
lean_dec(v_idx_3877_);
lean_dec_ref(v_array_3876_);
lean_dec(v_res_3875_);
v___x_3883_ = lean_box(0);
v_err_3826_ = v___x_3883_;
goto v___jp_3825_;
}
else
{
uint8_t v___x_3884_; uint8_t v_got_3885_; uint8_t v___x_3886_; 
v___x_3884_ = 58;
v_got_3885_ = lean_byte_array_fget(v_array_3876_, v_idx_3877_);
v___x_3886_ = lean_uint8_dec_eq(v_got_3885_, v___x_3884_);
if (v___x_3886_ == 0)
{
lean_object* v___x_3887_; 
lean_del_object(v___x_3879_);
lean_dec(v_idx_3877_);
lean_dec_ref(v_array_3876_);
lean_dec(v_res_3875_);
v___x_3887_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v_err_3826_ = v___x_3887_;
goto v___jp_3825_;
}
else
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3891_; 
lean_dec_ref(v_a_3824_);
v___x_3888_ = lean_unsigned_to_nat(1u);
v___x_3889_ = lean_nat_add(v_idx_3877_, v___x_3888_);
lean_dec(v_idx_3877_);
if (v_isShared_3880_ == 0)
{
lean_ctor_set(v___x_3879_, 1, v___x_3889_);
v___x_3891_ = v___x_3879_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v_array_3876_);
lean_ctor_set(v_reuseFailAlloc_3893_, 1, v___x_3889_);
v___x_3891_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
lean_object* v___x_3892_; 
v___x_3892_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(v_config_3823_, v_res_3875_, v___x_3891_);
return v___x_3892_;
}
}
}
}
}
else
{
lean_object* v_err_3895_; 
v_err_3895_ = lean_ctor_get(v___x_3873_, 1);
lean_inc(v_err_3895_);
lean_dec_ref_known(v___x_3873_, 2);
v_err_3826_ = v_err_3895_;
goto v___jp_3825_;
}
v___jp_3825_:
{
lean_object* v_idx_3827_; uint8_t v___x_3828_; 
v_idx_3827_ = lean_ctor_get(v_a_3824_, 1);
v___x_3828_ = lean_nat_dec_eq(v_idx_3827_, v_idx_3827_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; 
v___x_3829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3829_, 0, v_a_3824_);
lean_ctor_set(v___x_3829_, 1, v_err_3826_);
return v___x_3829_;
}
else
{
lean_object* v_utf8_3830_; lean_object* v___x_3831_; 
lean_dec(v_err_3826_);
v_utf8_3830_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1);
lean_inc_ref(v_a_3824_);
v___x_3831_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_3830_, v_a_3824_);
if (lean_ptr_tag(v___x_3831_) == 0)
{
lean_object* v_pos_3832_; lean_object* v___x_3833_; 
lean_dec_ref(v_a_3824_);
v_pos_3832_ = lean_ctor_get(v___x_3831_, 0);
lean_inc(v_pos_3832_);
lean_dec_ref_known(v___x_3831_, 2);
v___x_3833_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(v_config_3823_, v_pos_3832_);
if (lean_ptr_tag(v___x_3833_) == 0)
{
lean_object* v_pos_3834_; lean_object* v_res_3835_; lean_object* v___x_3837_; uint8_t v_isShared_3838_; uint8_t v_isSharedCheck_3843_; 
v_pos_3834_ = lean_ctor_get(v___x_3833_, 0);
v_res_3835_ = lean_ctor_get(v___x_3833_, 1);
v_isSharedCheck_3843_ = !lean_is_exclusive(v___x_3833_);
if (v_isSharedCheck_3843_ == 0)
{
v___x_3837_ = v___x_3833_;
v_isShared_3838_ = v_isSharedCheck_3843_;
goto v_resetjp_3836_;
}
else
{
lean_inc(v_res_3835_);
lean_inc(v_pos_3834_);
lean_dec(v___x_3833_);
v___x_3837_ = lean_box(0);
v_isShared_3838_ = v_isSharedCheck_3843_;
goto v_resetjp_3836_;
}
v_resetjp_3836_:
{
lean_object* v___x_3839_; lean_object* v___x_3841_; 
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v_res_3835_);
if (v_isShared_3838_ == 0)
{
lean_ctor_set(v___x_3837_, 1, v___x_3839_);
v___x_3841_ = v___x_3837_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3842_; 
v_reuseFailAlloc_3842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3842_, 0, v_pos_3834_);
lean_ctor_set(v_reuseFailAlloc_3842_, 1, v___x_3839_);
v___x_3841_ = v_reuseFailAlloc_3842_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
return v___x_3841_;
}
}
}
else
{
lean_object* v_pos_3844_; lean_object* v_err_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3852_; 
v_pos_3844_ = lean_ctor_get(v___x_3833_, 0);
v_err_3845_ = lean_ctor_get(v___x_3833_, 1);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3833_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3847_ = v___x_3833_;
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_err_3845_);
lean_inc(v_pos_3844_);
lean_dec(v___x_3833_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_pos_3844_);
lean_ctor_set(v_reuseFailAlloc_3851_, 1, v_err_3845_);
v___x_3850_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
return v___x_3850_;
}
}
}
}
else
{
lean_object* v___x_3853_; 
lean_dec_ref_known(v___x_3831_, 2);
v___x_3853_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(v_config_3823_, v_a_3824_);
if (lean_ptr_tag(v___x_3853_) == 0)
{
lean_object* v_pos_3854_; lean_object* v_res_3855_; lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3863_; 
v_pos_3854_ = lean_ctor_get(v___x_3853_, 0);
v_res_3855_ = lean_ctor_get(v___x_3853_, 1);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3853_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3857_ = v___x_3853_;
v_isShared_3858_ = v_isSharedCheck_3863_;
goto v_resetjp_3856_;
}
else
{
lean_inc(v_res_3855_);
lean_inc(v_pos_3854_);
lean_dec(v___x_3853_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3863_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
lean_object* v___x_3859_; lean_object* v___x_3861_; 
v___x_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3859_, 0, v_res_3855_);
if (v_isShared_3858_ == 0)
{
lean_ctor_set(v___x_3857_, 1, v___x_3859_);
v___x_3861_ = v___x_3857_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_pos_3854_);
lean_ctor_set(v_reuseFailAlloc_3862_, 1, v___x_3859_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
else
{
lean_object* v_pos_3864_; lean_object* v_err_3865_; lean_object* v___x_3867_; uint8_t v_isShared_3868_; uint8_t v_isSharedCheck_3872_; 
v_pos_3864_ = lean_ctor_get(v___x_3853_, 0);
v_err_3865_ = lean_ctor_get(v___x_3853_, 1);
v_isSharedCheck_3872_ = !lean_is_exclusive(v___x_3853_);
if (v_isSharedCheck_3872_ == 0)
{
v___x_3867_ = v___x_3853_;
v_isShared_3868_ = v_isSharedCheck_3872_;
goto v_resetjp_3866_;
}
else
{
lean_inc(v_err_3865_);
lean_inc(v_pos_3864_);
lean_dec(v___x_3853_);
v___x_3867_ = lean_box(0);
v_isShared_3868_ = v_isSharedCheck_3872_;
goto v_resetjp_3866_;
}
v_resetjp_3866_:
{
lean_object* v___x_3870_; 
if (v_isShared_3868_ == 0)
{
v___x_3870_ = v___x_3867_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v_pos_3864_);
lean_ctor_set(v_reuseFailAlloc_3871_, 1, v_err_3865_);
v___x_3870_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
return v___x_3870_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference___boxed(lean_object* v_config_3896_, lean_object* v_a_3897_){
_start:
{
lean_object* v_res_3898_; 
v_res_3898_ = l_Std_Http_URI_Parser_parseURIReference(v_config_3896_, v_a_3897_);
lean_dec_ref(v_config_3896_);
return v_res_3898_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader(lean_object* v_config_3905_, lean_object* v_a_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_3905_, v_a_3906_);
if (lean_ptr_tag(v___x_3907_) == 0)
{
lean_object* v_pos_3908_; lean_object* v_res_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3978_; 
v_pos_3908_ = lean_ctor_get(v___x_3907_, 0);
v_res_3909_ = lean_ctor_get(v___x_3907_, 1);
v_isSharedCheck_3978_ = !lean_is_exclusive(v___x_3907_);
if (v_isSharedCheck_3978_ == 0)
{
v___x_3911_ = v___x_3907_;
v_isShared_3912_ = v_isSharedCheck_3978_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_res_3909_);
lean_inc(v_pos_3908_);
lean_dec(v___x_3907_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3978_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v_port_3914_; lean_object* v___y_3915_; lean_object* v_pos_3929_; lean_object* v_pos_3932_; lean_object* v_array_3933_; lean_object* v_idx_3934_; lean_object* v_array_3940_; lean_object* v_idx_3941_; lean_object* v___x_3942_; uint8_t v___x_3943_; 
v_array_3940_ = lean_ctor_get(v_pos_3908_, 0);
v_idx_3941_ = lean_ctor_get(v_pos_3908_, 1);
v___x_3942_ = lean_byte_array_size(v_array_3940_);
v___x_3943_ = lean_nat_dec_lt(v_idx_3941_, v___x_3942_);
if (v___x_3943_ == 0)
{
v_pos_3929_ = v_pos_3908_;
goto v___jp_3928_;
}
else
{
uint8_t v___x_3944_; uint8_t v___x_3945_; uint8_t v___x_3946_; 
v___x_3944_ = lean_byte_array_fget(v_array_3940_, v_idx_3941_);
v___x_3945_ = 58;
v___x_3946_ = lean_uint8_dec_eq(v___x_3944_, v___x_3945_);
if (v___x_3946_ == 0)
{
v_pos_3929_ = v_pos_3908_;
goto v___jp_3928_;
}
else
{
lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3975_; 
lean_inc(v_idx_3941_);
lean_inc_ref(v_array_3940_);
v_isSharedCheck_3975_ = !lean_is_exclusive(v_pos_3908_);
if (v_isSharedCheck_3975_ == 0)
{
lean_object* v_unused_3976_; lean_object* v_unused_3977_; 
v_unused_3976_ = lean_ctor_get(v_pos_3908_, 1);
lean_dec(v_unused_3976_);
v_unused_3977_ = lean_ctor_get(v_pos_3908_, 0);
lean_dec(v_unused_3977_);
v___x_3948_ = v_pos_3908_;
v_isShared_3949_ = v_isSharedCheck_3975_;
goto v_resetjp_3947_;
}
else
{
lean_dec(v_pos_3908_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3975_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3953_; 
v___x_3950_ = lean_unsigned_to_nat(1u);
v___x_3951_ = lean_nat_add(v_idx_3941_, v___x_3950_);
lean_dec(v_idx_3941_);
lean_inc(v___x_3951_);
lean_inc_ref(v_array_3940_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 1, v___x_3951_);
v___x_3953_ = v___x_3948_;
goto v_reusejp_3952_;
}
else
{
lean_object* v_reuseFailAlloc_3974_; 
v_reuseFailAlloc_3974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3974_, 0, v_array_3940_);
lean_ctor_set(v_reuseFailAlloc_3974_, 1, v___x_3951_);
v___x_3953_ = v_reuseFailAlloc_3974_;
goto v_reusejp_3952_;
}
v_reusejp_3952_:
{
uint8_t v___x_3954_; 
v___x_3954_ = lean_nat_dec_lt(v___x_3951_, v___x_3942_);
if (v___x_3954_ == 0)
{
v_pos_3932_ = v___x_3953_;
v_array_3933_ = v_array_3940_;
v_idx_3934_ = v___x_3951_;
goto v___jp_3931_;
}
else
{
uint8_t v___x_3955_; uint8_t v___x_3956_; uint8_t v___x_3957_; 
v___x_3955_ = lean_byte_array_fget(v_array_3940_, v___x_3951_);
v___x_3956_ = 48;
v___x_3957_ = lean_uint8_dec_le(v___x_3956_, v___x_3955_);
if (v___x_3957_ == 0)
{
v_pos_3932_ = v___x_3953_;
v_array_3933_ = v_array_3940_;
v_idx_3934_ = v___x_3951_;
goto v___jp_3931_;
}
else
{
uint8_t v___x_3958_; uint8_t v___x_3959_; 
v___x_3958_ = 57;
v___x_3959_ = lean_uint8_dec_le(v___x_3955_, v___x_3958_);
if (v___x_3959_ == 0)
{
v_pos_3932_ = v___x_3953_;
v_array_3933_ = v_array_3940_;
v_idx_3934_ = v___x_3951_;
goto v___jp_3931_;
}
else
{
lean_object* v___x_3960_; 
lean_dec(v___x_3951_);
lean_dec_ref(v_array_3940_);
v___x_3960_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_3953_);
if (lean_ptr_tag(v___x_3960_) == 0)
{
lean_object* v_pos_3961_; lean_object* v_res_3962_; lean_object* v___x_3963_; uint16_t v___x_3964_; 
v_pos_3961_ = lean_ctor_get(v___x_3960_, 0);
lean_inc(v_pos_3961_);
v_res_3962_ = lean_ctor_get(v___x_3960_, 1);
lean_inc(v_res_3962_);
lean_dec_ref_known(v___x_3960_, 2);
v___x_3963_ = lean_alloc_ctor(2, 0, 2);
v___x_3964_ = lean_unbox(v_res_3962_);
lean_dec(v_res_3962_);
lean_ctor_set_uint16(v___x_3963_, 0, v___x_3964_);
v_port_3914_ = v___x_3963_;
v___y_3915_ = v_pos_3961_;
goto v___jp_3913_;
}
else
{
lean_object* v_pos_3965_; lean_object* v_err_3966_; lean_object* v___x_3968_; uint8_t v_isShared_3969_; uint8_t v_isSharedCheck_3973_; 
lean_del_object(v___x_3911_);
lean_dec(v_res_3909_);
v_pos_3965_ = lean_ctor_get(v___x_3960_, 0);
v_err_3966_ = lean_ctor_get(v___x_3960_, 1);
v_isSharedCheck_3973_ = !lean_is_exclusive(v___x_3960_);
if (v_isSharedCheck_3973_ == 0)
{
v___x_3968_ = v___x_3960_;
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
else
{
lean_inc(v_err_3966_);
lean_inc(v_pos_3965_);
lean_dec(v___x_3960_);
v___x_3968_ = lean_box(0);
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
v_resetjp_3967_:
{
lean_object* v___x_3971_; 
if (v_isShared_3969_ == 0)
{
v___x_3971_ = v___x_3968_;
goto v_reusejp_3970_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v_pos_3965_);
lean_ctor_set(v_reuseFailAlloc_3972_, 1, v_err_3966_);
v___x_3971_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3970_;
}
v_reusejp_3970_:
{
return v___x_3971_;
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
v___jp_3913_:
{
lean_object* v_array_3916_; lean_object* v_idx_3917_; lean_object* v___x_3918_; uint8_t v___x_3919_; 
v_array_3916_ = lean_ctor_get(v___y_3915_, 0);
v_idx_3917_ = lean_ctor_get(v___y_3915_, 1);
v___x_3918_ = lean_byte_array_size(v_array_3916_);
v___x_3919_ = lean_nat_dec_lt(v_idx_3917_, v___x_3918_);
if (v___x_3919_ == 0)
{
lean_object* v___x_3920_; lean_object* v___x_3922_; 
v___x_3920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3920_, 0, v_res_3909_);
lean_ctor_set(v___x_3920_, 1, v_port_3914_);
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 1, v___x_3920_);
lean_ctor_set(v___x_3911_, 0, v___y_3915_);
v___x_3922_ = v___x_3911_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v___y_3915_);
lean_ctor_set(v_reuseFailAlloc_3923_, 1, v___x_3920_);
v___x_3922_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
return v___x_3922_;
}
}
else
{
lean_object* v___x_3924_; lean_object* v___x_3926_; 
lean_dec(v_port_3914_);
lean_dec(v_res_3909_);
v___x_3924_ = ((lean_object*)(l_Std_Http_URI_Parser_parseHostHeader___closed__1));
if (v_isShared_3912_ == 0)
{
lean_ctor_set_tag(v___x_3911_, 1);
lean_ctor_set(v___x_3911_, 1, v___x_3924_);
lean_ctor_set(v___x_3911_, 0, v___y_3915_);
v___x_3926_ = v___x_3911_;
goto v_reusejp_3925_;
}
else
{
lean_object* v_reuseFailAlloc_3927_; 
v_reuseFailAlloc_3927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3927_, 0, v___y_3915_);
lean_ctor_set(v_reuseFailAlloc_3927_, 1, v___x_3924_);
v___x_3926_ = v_reuseFailAlloc_3927_;
goto v_reusejp_3925_;
}
v_reusejp_3925_:
{
return v___x_3926_;
}
}
}
v___jp_3928_:
{
lean_object* v___x_3930_; 
v___x_3930_ = lean_box(0);
v_port_3914_ = v___x_3930_;
v___y_3915_ = v_pos_3929_;
goto v___jp_3913_;
}
v___jp_3931_:
{
lean_object* v___x_3935_; uint8_t v___x_3936_; 
v___x_3935_ = lean_byte_array_size(v_array_3933_);
lean_dec_ref(v_array_3933_);
v___x_3936_ = lean_nat_dec_lt(v_idx_3934_, v___x_3935_);
lean_dec(v_idx_3934_);
if (v___x_3936_ == 0)
{
lean_object* v___x_3937_; 
v___x_3937_ = lean_box(1);
v_port_3914_ = v___x_3937_;
v___y_3915_ = v_pos_3932_;
goto v___jp_3913_;
}
else
{
lean_object* v___x_3938_; lean_object* v___x_3939_; 
lean_del_object(v___x_3911_);
lean_dec(v_res_3909_);
v___x_3938_ = ((lean_object*)(l_Std_Http_URI_Parser_parseHostHeader___closed__3));
v___x_3939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3939_, 0, v_pos_3932_);
lean_ctor_set(v___x_3939_, 1, v___x_3938_);
return v___x_3939_;
}
}
}
}
else
{
lean_object* v_pos_3979_; lean_object* v_err_3980_; lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_3987_; 
v_pos_3979_ = lean_ctor_get(v___x_3907_, 0);
v_err_3980_ = lean_ctor_get(v___x_3907_, 1);
v_isSharedCheck_3987_ = !lean_is_exclusive(v___x_3907_);
if (v_isSharedCheck_3987_ == 0)
{
v___x_3982_ = v___x_3907_;
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
else
{
lean_inc(v_err_3980_);
lean_inc(v_pos_3979_);
lean_dec(v___x_3907_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
lean_object* v___x_3985_; 
if (v_isShared_3983_ == 0)
{
v___x_3985_ = v___x_3982_;
goto v_reusejp_3984_;
}
else
{
lean_object* v_reuseFailAlloc_3986_; 
v_reuseFailAlloc_3986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3986_, 0, v_pos_3979_);
lean_ctor_set(v_reuseFailAlloc_3986_, 1, v_err_3980_);
v___x_3985_ = v_reuseFailAlloc_3986_;
goto v_reusejp_3984_;
}
v_reusejp_3984_:
{
return v___x_3985_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader___boxed(lean_object* v_config_3988_, lean_object* v_a_3989_){
_start:
{
lean_object* v_res_3990_; 
v_res_3990_ = l_Std_Http_URI_Parser_parseHostHeader(v_config_3988_, v_a_3989_);
lean_dec_ref(v_config_3988_);
return v_res_3990_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_URI_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_URI_Config(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_URI_Parser(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_URI_Parser(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin);
lean_object* initialize_Std_Http_Data_URI_Basic(uint8_t builtin);
lean_object* initialize_Std_Http_Data_URI_Config(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_URI_Parser(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_URI_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_URI_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_URI_Parser(builtin);
}
#ifdef __cplusplus
}
#endif
