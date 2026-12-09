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
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_3_) == 0)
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
if (lean_obj_tag(v___x_32_) == 0)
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
if (lean_obj_tag(v_x_104_) == 0)
{
uint8_t v___x_105_; 
v___x_105_ = 1;
return v___x_105_;
}
else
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
lean_object* v___y_205_; uint32_t v___y_209_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v_maxSchemeLength_217_; lean_object* v___x_218_; lean_object* v___y_220_; lean_object* v___y_221_; uint8_t v___x_237_; lean_object* v___y_239_; lean_object* v___y_240_; uint8_t v___y_241_; lean_object* v_lower_242_; lean_object* v_upper_243_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_259_; uint8_t v___y_260_; lean_object* v___y_261_; 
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
v___y_256_ = v___x_282_;
v___y_257_ = v_fst_278_;
v___y_258_ = v_array_279_;
v___y_259_ = v___x_281_;
v___y_260_ = v_res_272_;
v___y_261_ = v_idx_280_;
goto v___jp_255_;
}
else
{
lean_dec(v_idx_280_);
v___y_256_ = v___x_282_;
v___y_257_ = v_fst_278_;
v___y_258_ = v_array_279_;
v___y_259_ = v___x_281_;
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
v___x_213_ = lean_uint32_dec_le(v___x_212_, v___y_209_);
if (v___x_213_ == 0)
{
lean_dec_ref(v___y_210_);
v___y_205_ = v___y_211_;
goto v___jp_204_;
}
else
{
uint32_t v___x_214_; uint8_t v___x_215_; 
v___x_214_ = 122;
v___x_215_ = lean_uint32_dec_le(v___y_209_, v___x_214_);
if (v___x_215_ == 0)
{
lean_dec_ref(v___y_210_);
v___y_205_ = v___y_211_;
goto v___jp_204_;
}
else
{
lean_object* v___x_216_; 
v___x_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_216_, 0, v___y_211_);
lean_ctor_set(v___x_216_, 1, v___y_210_);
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
if (lean_obj_tag(v___x_226_) == 0)
{
lean_dec_ref(v___x_222_);
v___y_205_ = v___y_220_;
goto v___jp_204_;
}
else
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
v___y_209_ = v___x_231_;
v___y_210_ = v___x_222_;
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
v___y_209_ = v___x_235_;
v___y_210_ = v___x_222_;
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
}
}
}
v___jp_238_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_244_ = l_ByteArray_toByteSlice(v___y_240_, v_lower_242_, v_upper_243_);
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
v___y_220_ = v___y_239_;
v___y_221_ = v___x_253_;
goto v___jp_219_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_string_from_utf8_unchecked(v___x_250_);
v___y_220_ = v___y_239_;
v___y_221_ = v___x_254_;
goto v___jp_219_;
}
}
v___jp_255_:
{
uint8_t v___x_262_; 
v___x_262_ = lean_nat_dec_le(v___y_259_, v___y_256_);
if (v___x_262_ == 0)
{
lean_dec(v___y_259_);
v___y_239_ = v___y_257_;
v___y_240_ = v___y_258_;
v___y_241_ = v___y_260_;
v_lower_242_ = v___y_261_;
v_upper_243_ = v___y_256_;
goto v___jp_238_;
}
else
{
lean_dec(v___y_256_);
v___y_239_ = v___y_257_;
v___y_240_ = v___y_258_;
v___y_241_ = v___y_260_;
v_lower_242_ = v___y_261_;
v_upper_243_ = v___y_259_;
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
uint8_t v___y_1152__boxed_308_; uint8_t v_res_309_; lean_object* v_r_310_; 
v___y_1152__boxed_308_ = lean_unbox(v___y_307_);
v_res_309_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber___lam__0(v___y_1152__boxed_308_);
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
uint8_t v___x_1163__boxed_328_; lean_object* v_res_329_; 
v___x_1163__boxed_328_ = lean_unbox(v___x_325_);
v_res_329_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber_spec__1(v___x_1163__boxed_328_, v_a_326_, v_i_327_);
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
if (lean_obj_tag(v___x_416_) == 0)
{
lean_object* v___x_417_; 
v___x_417_ = lean_byte_array_size(v___x_414_);
v___y_391_ = v___x_414_;
v___y_392_ = v___x_417_;
goto v___jp_390_;
}
else
{
lean_object* v_val_418_; 
v_val_418_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_val_418_);
lean_dec_ref_known(v___x_416_, 1);
v___y_391_ = v___x_414_;
v___y_392_ = v_val_418_;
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
uint8_t v___x_4638__boxed_544_; uint8_t v___x_4639__boxed_545_; uint8_t v_x_boxed_546_; uint8_t v_res_547_; lean_object* v_r_548_; 
v___x_4638__boxed_544_ = lean_unbox(v___x_541_);
v___x_4639__boxed_545_ = lean_unbox(v___x_542_);
v_x_boxed_546_ = lean_unbox(v_x_543_);
v_res_547_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo___lam__1(v___x_4638__boxed_544_, v___x_4639__boxed_545_, v_x_boxed_546_);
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
v___x_567_ = l_ByteArray_toByteSlice(v___y_562_, v_lower_565_, v_upper_566_);
v___x_568_ = l_ByteSlice_toByteArray(v___x_567_);
lean_dec_ref(v___x_567_);
v___x_569_ = l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(v___x_568_);
if (lean_obj_tag(v___x_569_) == 1)
{
v___y_556_ = v___y_564_;
v_userPassEncoded_557_ = v___x_569_;
v___y_558_ = v___y_563_;
goto v___jp_555_;
}
else
{
lean_object* v___x_570_; lean_object* v___x_571_; 
lean_dec(v___x_569_);
lean_dec_ref(v___y_564_);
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
v___x_579_ = lean_nat_dec_le(v___y_577_, v___y_573_);
if (v___x_579_ == 0)
{
lean_dec(v___y_577_);
v___y_562_ = v___y_574_;
v___y_563_ = v___y_575_;
v___y_564_ = v___y_576_;
v_lower_565_ = v___y_578_;
v_upper_566_ = v___y_573_;
goto v___jp_561_;
}
else
{
lean_dec(v___y_573_);
v___y_562_ = v___y_574_;
v___y_563_ = v___y_575_;
v___y_564_ = v___y_576_;
v_lower_565_ = v___y_578_;
v_upper_566_ = v___y_577_;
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
lean_dec(v_idx_604_);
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
v___x_625_ = lean_nat_dec_le(v___x_617_, v___x_586_);
if (v___x_625_ == 0)
{
v___y_573_ = v___x_605_;
v___y_574_ = v_array_603_;
v___y_575_ = v_fst_623_;
v___y_576_ = v_val_602_;
v___y_577_ = v___x_624_;
v___y_578_ = v___x_617_;
goto v___jp_572_;
}
else
{
lean_dec(v___x_617_);
v___y_573_ = v___x_605_;
v___y_574_ = v_array_603_;
v___y_575_ = v_fst_623_;
v___y_576_ = v_val_602_;
v___y_577_ = v___x_624_;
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
lean_dec(v_idx_690_);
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
v___x_766_ = lean_nat_dec_le(v___x_705_, v___x_709_);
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
uint8_t v___y_13020__boxed_835_; uint8_t v_res_836_; lean_object* v_r_837_; 
v___y_13020__boxed_835_ = lean_unbox(v___y_834_);
v_res_836_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__0(v___y_13020__boxed_835_);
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
uint8_t v___x_13069__boxed_867_; uint8_t v_x_boxed_868_; uint8_t v_res_869_; lean_object* v_r_870_; 
v___x_13069__boxed_867_ = lean_unbox(v___x_865_);
v_x_boxed_868_ = lean_unbox(v_x_866_);
v_res_869_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___lam__1(v___x_13069__boxed_867_, v_x_boxed_868_);
v_r_870_ = lean_box(v_res_869_);
return v_r_870_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(lean_object* v_fst_871_, lean_object* v___y_872_, lean_object* v___x_873_, lean_object* v_a_874_, uint8_t v_b_875_){
_start:
{
if (lean_obj_tag(v_a_874_) == 0)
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
if (lean_obj_tag(v_a_905_) == 0)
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
uint8_t v___x_13165__boxed_950_; uint8_t v_b_boxed_951_; uint8_t v_res_952_; lean_object* v_r_953_; 
v___x_13165__boxed_950_ = lean_unbox(v___x_944_);
v_b_boxed_951_ = lean_unbox(v_b_949_);
v_res_952_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___x_13165__boxed_950_, v___y_945_, v___x_946_, v___x_947_, v_a_948_, v_b_boxed_951_);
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
lean_object* v___y_982_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_993_; uint8_t v___y_994_; uint8_t v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1013_; uint8_t v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; uint8_t v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; uint8_t v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; uint32_t v___y_1049_; uint8_t v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; uint8_t v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; uint8_t v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v_val_1101_; lean_object* v_array_1107_; lean_object* v_idx_1108_; lean_object* v___f_1109_; uint8_t v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v_lower_1118_; lean_object* v_upper_1119_; lean_object* v___y_1130_; uint8_t v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v_pos_1142_; lean_object* v___x_1170_; uint8_t v___x_1171_; 
v_array_1107_ = lean_ctor_get(v_a_980_, 0);
v_idx_1108_ = lean_ctor_get(v_a_980_, 1);
v___f_1109_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__5));
v___x_1170_ = lean_byte_array_size(v_array_1107_);
v___x_1171_ = lean_nat_dec_lt(v_idx_1108_, v___x_1170_);
if (v___x_1171_ == 0)
{
v_pos_1142_ = v_a_980_;
goto v___jp_1141_;
}
else
{
uint8_t v___x_1172_; uint8_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = lean_byte_array_fget(v_array_1107_, v_idx_1108_);
v___x_1173_ = 91;
v___x_1174_ = lean_uint8_dec_eq(v___x_1172_, v___x_1173_);
if (v___x_1174_ == 0)
{
v_pos_1142_ = v_a_980_;
goto v___jp_1141_;
}
else
{
lean_object* v___x_1175_; 
v___x_1175_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6(v_a_980_);
if (lean_obj_tag(v___x_1175_) == 0)
{
lean_object* v_pos_1176_; lean_object* v_res_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1185_; 
v_pos_1176_ = lean_ctor_get(v___x_1175_, 0);
v_res_1177_ = lean_ctor_get(v___x_1175_, 1);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1175_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1179_ = v___x_1175_;
v_isShared_1180_ = v_isSharedCheck_1185_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_res_1177_);
lean_inc(v_pos_1176_);
lean_dec(v___x_1175_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1185_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1183_; 
v___x_1181_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1181_, 0, v_res_1177_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1181_);
v___x_1183_ = v___x_1179_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_pos_1176_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v___x_1181_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
else
{
lean_object* v_pos_1186_; lean_object* v_err_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1194_; 
v_pos_1186_ = lean_ctor_get(v___x_1175_, 0);
v_err_1187_ = lean_ctor_get(v___x_1175_, 1);
v_isSharedCheck_1194_ = !lean_is_exclusive(v___x_1175_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1189_ = v___x_1175_;
v_isShared_1190_ = v_isSharedCheck_1194_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_err_1187_);
lean_inc(v_pos_1186_);
lean_dec(v___x_1175_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1194_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v___x_1192_; 
if (v_isShared_1190_ == 0)
{
v___x_1192_ = v___x_1189_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v_pos_1186_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v_err_1187_);
v___x_1192_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
return v___x_1192_;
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
v___x_1003_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___y_994_, v___y_999_, v___x_1001_, v___x_1000_, v___x_1002_, v___y_995_);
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
if (lean_obj_tag(v___x_1024_) == 0)
{
lean_inc_ref(v___y_1013_);
v___y_993_ = v___y_1013_;
v___y_994_ = v___x_1022_;
v___y_995_ = v___x_1023_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___y_1013_;
goto v___jp_992_;
}
else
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
v___y_994_ = v___x_1022_;
v___y_995_ = v___x_1023_;
v___y_996_ = v___y_1015_;
v___y_997_ = v___y_1016_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___x_1029_;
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
if (lean_obj_tag(v___x_1037_) == 0)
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
else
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
v___y_1033_ = v___y_1046_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1047_;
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
v___y_1033_ = v___y_1046_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1047_;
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
lean_dec(v___y_1046_);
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
lean_ctor_set(v___x_1061_, 0, v___y_1047_);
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
v___y_1033_ = v___y_1046_;
v___y_1034_ = v___y_1048_;
v___y_1035_ = v___y_1047_;
goto v___jp_1030_;
}
}
}
}
v___jp_1064_:
{
uint8_t v___x_1072_; 
v___x_1072_ = lean_nat_dec_lt(v___y_1068_, v___y_1071_);
lean_dec(v___y_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1073_ = lean_string_utf8_byte_size(v___y_1066_);
lean_inc(v___y_1067_);
lean_inc_ref(v___y_1066_);
v___x_1074_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1074_, 0, v___y_1066_);
lean_ctor_set(v___x_1074_, 1, v___y_1067_);
lean_ctor_set(v___x_1074_, 2, v___x_1073_);
v___x_1075_ = l_String_Slice_Pos_get_x3f(v___x_1074_, v___y_1067_);
lean_dec_ref_known(v___x_1074_, 3);
if (lean_obj_tag(v___x_1075_) == 0)
{
uint32_t v___x_1076_; 
v___x_1076_ = 65;
v___y_1044_ = v___y_1065_;
v___y_1045_ = v___y_1066_;
v___y_1046_ = v___y_1067_;
v___y_1047_ = v___y_1069_;
v___y_1048_ = v___y_1070_;
v___y_1049_ = v___x_1076_;
goto v___jp_1043_;
}
else
{
lean_object* v_val_1077_; uint32_t v___x_1078_; 
v_val_1077_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_val_1077_);
lean_dec_ref_known(v___x_1075_, 1);
v___x_1078_ = lean_unbox_uint32(v_val_1077_);
lean_dec(v_val_1077_);
v___y_1044_ = v___y_1065_;
v___y_1045_ = v___y_1066_;
v___y_1046_ = v___y_1067_;
v___y_1047_ = v___y_1069_;
v___y_1048_ = v___y_1070_;
v___y_1049_ = v___x_1078_;
goto v___jp_1043_;
}
}
else
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
lean_dec(v___y_1070_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
v___x_1079_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__3));
v___x_1080_ = l_Nat_reprFast(v___y_1068_);
v___x_1081_ = lean_string_append(v___x_1079_, v___x_1080_);
lean_dec_ref(v___x_1080_);
v___x_1082_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1083_ = lean_string_append(v___x_1081_, v___x_1082_);
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1083_);
v___x_1085_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___y_1069_);
lean_ctor_set(v___x_1085_, 1, v___x_1084_);
return v___x_1085_;
}
}
v___jp_1086_:
{
lean_object* v___x_1093_; 
v___x_1093_ = lean_string_utf8_byte_size(v___y_1088_);
v___y_1065_ = v___y_1087_;
v___y_1066_ = v___y_1088_;
v___y_1067_ = v___y_1089_;
v___y_1068_ = v___y_1090_;
v___y_1069_ = v___y_1091_;
v___y_1070_ = v___y_1092_;
v___y_1071_ = v___x_1093_;
goto v___jp_1064_;
}
v___jp_1094_:
{
lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1102_ = lean_string_utf8_byte_size(v_val_1101_);
v___x_1103_ = lean_nat_dec_le(v___y_1097_, v___x_1102_);
if (v___x_1103_ == 0)
{
v___y_1087_ = v___y_1095_;
v___y_1088_ = v_val_1101_;
v___y_1089_ = v___y_1096_;
v___y_1090_ = v___y_1098_;
v___y_1091_ = v___y_1099_;
v___y_1092_ = v___y_1100_;
goto v___jp_1086_;
}
else
{
lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__3___redArg___closed__0));
v___x_1105_ = lean_nat_sub(v___x_1102_, v___y_1097_);
v___x_1106_ = lean_string_memcmp(v_val_1101_, v___x_1104_, v___x_1105_, v___y_1096_, v___y_1097_);
if (v___x_1106_ == 0)
{
lean_dec(v___x_1105_);
v___y_1087_ = v___y_1095_;
v___y_1088_ = v_val_1101_;
v___y_1089_ = v___y_1096_;
v___y_1090_ = v___y_1098_;
v___y_1091_ = v___y_1099_;
v___y_1092_ = v___y_1100_;
goto v___jp_1086_;
}
else
{
v___y_1065_ = v___y_1095_;
v___y_1066_ = v_val_1101_;
v___y_1067_ = v___y_1096_;
v___y_1068_ = v___y_1098_;
v___y_1069_ = v___y_1099_;
v___y_1070_ = v___y_1100_;
v___y_1071_ = v___x_1105_;
goto v___jp_1064_;
}
}
}
v___jp_1110_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1120_ = l_ByteArray_toByteSlice(v___y_1115_, v_lower_1118_, v_upper_1119_);
v___x_1121_ = l_ByteSlice_toByteArray(v___x_1120_);
lean_dec_ref(v___x_1120_);
lean_inc(v___y_1112_);
v___x_1122_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__4(v___x_1121_, v___y_1112_);
if (lean_obj_tag(v___x_1122_) == 0)
{
uint8_t v___x_1123_; 
v___x_1123_ = lean_string_validate_utf8(v___x_1121_);
if (v___x_1123_ == 0)
{
lean_dec_ref(v___x_1121_);
lean_dec(v___y_1117_);
lean_dec(v___y_1112_);
v___y_982_ = v___y_1116_;
goto v___jp_981_;
}
else
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_string_from_utf8_unchecked(v___x_1121_);
v___y_1095_ = v___y_1111_;
v___y_1096_ = v___y_1112_;
v___y_1097_ = v___y_1114_;
v___y_1098_ = v___y_1113_;
v___y_1099_ = v___y_1116_;
v___y_1100_ = v___y_1117_;
v_val_1101_ = v___x_1124_;
goto v___jp_1094_;
}
}
else
{
lean_object* v___x_1125_; 
lean_dec_ref_known(v___x_1122_, 1);
v___x_1125_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1109_, v___x_1121_);
if (lean_obj_tag(v___x_1125_) == 0)
{
lean_dec(v___y_1117_);
lean_dec(v___y_1112_);
v___y_982_ = v___y_1116_;
goto v___jp_981_;
}
else
{
lean_object* v_val_1126_; lean_object* v___x_1127_; 
v_val_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_val_1126_);
lean_dec_ref_known(v___x_1125_, 1);
v___x_1127_ = l_Std_Http_URI_EncodedString_decode___redArg(v_val_1126_);
lean_dec(v_val_1126_);
if (lean_obj_tag(v___x_1127_) == 1)
{
lean_object* v_val_1128_; 
v_val_1128_ = lean_ctor_get(v___x_1127_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___x_1127_, 1);
v___y_1095_ = v___y_1111_;
v___y_1096_ = v___y_1112_;
v___y_1097_ = v___y_1114_;
v___y_1098_ = v___y_1113_;
v___y_1099_ = v___y_1116_;
v___y_1100_ = v___y_1117_;
v_val_1101_ = v_val_1128_;
goto v___jp_1094_;
}
else
{
lean_dec(v___x_1127_);
lean_dec(v___y_1117_);
lean_dec(v___y_1112_);
v___y_982_ = v___y_1116_;
goto v___jp_981_;
}
}
}
}
v___jp_1129_:
{
uint8_t v___x_1140_; 
v___x_1140_ = lean_nat_dec_le(v___y_1130_, v___y_1138_);
if (v___x_1140_ == 0)
{
lean_dec(v___y_1130_);
v___y_1111_ = v___y_1131_;
v___y_1112_ = v___y_1132_;
v___y_1113_ = v___y_1134_;
v___y_1114_ = v___y_1133_;
v___y_1115_ = v___y_1135_;
v___y_1116_ = v___y_1136_;
v___y_1117_ = v___y_1137_;
v_lower_1118_ = v___y_1139_;
v_upper_1119_ = v___y_1138_;
goto v___jp_1110_;
}
else
{
lean_dec(v___y_1138_);
v___y_1111_ = v___y_1131_;
v___y_1112_ = v___y_1132_;
v___y_1113_ = v___y_1134_;
v___y_1114_ = v___y_1133_;
v___y_1115_ = v___y_1135_;
v___y_1116_ = v___y_1136_;
v___y_1117_ = v___y_1137_;
v_lower_1118_ = v___y_1139_;
v_upper_1119_ = v___y_1130_;
goto v___jp_1110_;
}
}
v___jp_1141_:
{
lean_object* v_maxHostLength_1143_; uint8_t v___x_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v_snd_1152_; lean_object* v_fst_1153_; lean_object* v_fst_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1168_; 
v_maxHostLength_1143_ = lean_ctor_get(v_config_979_, 1);
v___x_1144_ = 1;
v___f_1145_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__6));
v___x_1146_ = lean_unsigned_to_nat(3u);
v___x_1147_ = lean_unsigned_to_nat(1u);
v___x_1148_ = lean_nat_add(v_maxHostLength_1143_, v___x_1147_);
v___x_1149_ = lean_nat_mul(v___x_1146_, v___x_1148_);
lean_dec(v___x_1148_);
v___x_1150_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pos_1142_);
v___x_1151_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_1145_, v___x_1149_, v___x_1150_, v_pos_1142_);
lean_dec(v___x_1149_);
v_snd_1152_ = lean_ctor_get(v___x_1151_, 1);
lean_inc(v_snd_1152_);
v_fst_1153_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_fst_1153_);
lean_dec_ref(v___x_1151_);
v_fst_1154_ = lean_ctor_get(v_snd_1152_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_snd_1152_);
if (v_isSharedCheck_1168_ == 0)
{
lean_object* v_unused_1169_; 
v_unused_1169_ = lean_ctor_get(v_snd_1152_, 1);
lean_dec(v_unused_1169_);
v___x_1156_ = v_snd_1152_;
v_isShared_1157_ = v_isSharedCheck_1168_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_fst_1154_);
lean_dec(v_snd_1152_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1168_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
uint8_t v___x_1158_; 
v___x_1158_ = lean_nat_dec_eq(v_fst_1153_, v___x_1150_);
if (v___x_1158_ == 0)
{
lean_object* v_array_1159_; lean_object* v_idx_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; uint8_t v___x_1163_; 
lean_del_object(v___x_1156_);
v_array_1159_ = lean_ctor_get(v_pos_1142_, 0);
lean_inc_ref(v_array_1159_);
v_idx_1160_ = lean_ctor_get(v_pos_1142_, 1);
lean_inc(v_idx_1160_);
lean_dec_ref(v_pos_1142_);
v___x_1161_ = lean_nat_add(v_idx_1160_, v_fst_1153_);
v___x_1162_ = lean_byte_array_size(v_array_1159_);
v___x_1163_ = lean_nat_dec_le(v_idx_1160_, v___x_1150_);
if (v___x_1163_ == 0)
{
v___y_1130_ = v___x_1161_;
v___y_1131_ = v___x_1144_;
v___y_1132_ = v___x_1150_;
v___y_1133_ = v___x_1147_;
v___y_1134_ = v_maxHostLength_1143_;
v___y_1135_ = v_array_1159_;
v___y_1136_ = v_fst_1154_;
v___y_1137_ = v_fst_1153_;
v___y_1138_ = v___x_1162_;
v___y_1139_ = v_idx_1160_;
goto v___jp_1129_;
}
else
{
lean_dec(v_idx_1160_);
v___y_1130_ = v___x_1161_;
v___y_1131_ = v___x_1144_;
v___y_1132_ = v___x_1150_;
v___y_1133_ = v___x_1147_;
v___y_1134_ = v_maxHostLength_1143_;
v___y_1135_ = v_array_1159_;
v___y_1136_ = v_fst_1154_;
v___y_1137_ = v_fst_1153_;
v___y_1138_ = v___x_1162_;
v___y_1139_ = v___x_1150_;
goto v___jp_1129_;
}
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1166_; 
lean_dec(v_fst_1154_);
lean_dec(v_fst_1153_);
v___x_1164_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseIPv6___closed__7));
if (v_isShared_1157_ == 0)
{
lean_ctor_set_tag(v___x_1156_, 1);
lean_ctor_set(v___x_1156_, 1, v___x_1164_);
lean_ctor_set(v___x_1156_, 0, v_pos_1142_);
v___x_1166_ = v___x_1156_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_pos_1142_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___boxed(lean_object* v_config_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_1195_, v_a_1196_);
lean_dec_ref(v_config_1195_);
return v_res_1197_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1(lean_object* v_fst_1198_, lean_object* v___y_1199_, lean_object* v___x_1200_, lean_object* v___x_1201_, lean_object* v_inst_1202_, lean_object* v_R_1203_, lean_object* v_a_1204_, uint8_t v_b_1205_, lean_object* v_c_1206_){
_start:
{
uint8_t v___x_1207_; 
v___x_1207_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___redArg(v_fst_1198_, v___y_1199_, v___x_1201_, v_a_1204_, v_b_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1___boxed(lean_object* v_fst_1208_, lean_object* v___y_1209_, lean_object* v___x_1210_, lean_object* v___x_1211_, lean_object* v_inst_1212_, lean_object* v_R_1213_, lean_object* v_a_1214_, lean_object* v_b_1215_, lean_object* v_c_1216_){
_start:
{
uint8_t v_b_boxed_1217_; uint8_t v_res_1218_; lean_object* v_r_1219_; 
v_b_boxed_1217_ = lean_unbox(v_b_1215_);
v_res_1218_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__1(v_fst_1208_, v___y_1209_, v___x_1210_, v___x_1211_, v_inst_1212_, v_R_1213_, v_a_1214_, v_b_boxed_1217_, v_c_1216_);
lean_dec(v___x_1211_);
lean_dec_ref(v___x_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v_fst_1208_);
v_r_1219_ = lean_box(v_res_1218_);
return v_r_1219_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2(uint8_t v___x_1220_, lean_object* v___y_1221_, lean_object* v___x_1222_, lean_object* v___x_1223_, lean_object* v_inst_1224_, lean_object* v_R_1225_, lean_object* v_a_1226_, uint8_t v_b_1227_, lean_object* v_c_1228_){
_start:
{
uint8_t v___x_1229_; 
v___x_1229_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___redArg(v___x_1220_, v___y_1221_, v___x_1222_, v___x_1223_, v_a_1226_, v_b_1227_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2___boxed(lean_object* v___x_1230_, lean_object* v___y_1231_, lean_object* v___x_1232_, lean_object* v___x_1233_, lean_object* v_inst_1234_, lean_object* v_R_1235_, lean_object* v_a_1236_, lean_object* v_b_1237_, lean_object* v_c_1238_){
_start:
{
uint8_t v___x_13728__boxed_1239_; uint8_t v_b_boxed_1240_; uint8_t v_res_1241_; lean_object* v_r_1242_; 
v___x_13728__boxed_1239_ = lean_unbox(v___x_1230_);
v_b_boxed_1240_ = lean_unbox(v_b_1237_);
v_res_1241_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__2(v___x_13728__boxed_1239_, v___y_1231_, v___x_1232_, v___x_1233_, v_inst_1234_, v_R_1235_, v_a_1236_, v_b_boxed_1240_, v_c_1238_);
lean_dec_ref(v___x_1232_);
lean_dec_ref(v___y_1231_);
v_r_1242_ = lean_box(v_res_1241_);
return v_r_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(lean_object* v_config_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v_port_1257_; lean_object* v___y_1258_; lean_object* v___y_1262_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1271_; lean_object* v___y_1272_; uint8_t v_val_1273_; lean_object* v___y_1274_; lean_object* v___y_1282_; lean_object* v___y_1283_; uint8_t v___y_1284_; lean_object* v_pos_1285_; lean_object* v_array_1286_; lean_object* v_idx_1287_; lean_object* v_res_1288_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v_pos_1303_; lean_object* v_pos_1306_; lean_object* v_res_1307_; lean_object* v_err_1372_; lean_object* v___x_1377_; 
lean_inc_ref(v_a_1253_);
v___x_1377_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseUserInfo(v_config_1252_, v_a_1253_);
if (lean_obj_tag(v___x_1377_) == 0)
{
lean_object* v_pos_1378_; lean_object* v_res_1379_; lean_object* v_array_1380_; lean_object* v_idx_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1398_; 
v_pos_1378_ = lean_ctor_get(v___x_1377_, 0);
lean_inc(v_pos_1378_);
v_res_1379_ = lean_ctor_get(v___x_1377_, 1);
lean_inc(v_res_1379_);
lean_dec_ref_known(v___x_1377_, 2);
v_array_1380_ = lean_ctor_get(v_pos_1378_, 0);
v_idx_1381_ = lean_ctor_get(v_pos_1378_, 1);
v_isSharedCheck_1398_ = !lean_is_exclusive(v_pos_1378_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1383_ = v_pos_1378_;
v_isShared_1384_ = v_isSharedCheck_1398_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_idx_1381_);
lean_inc(v_array_1380_);
lean_dec(v_pos_1378_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1398_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1385_; uint8_t v___x_1386_; 
v___x_1385_ = lean_byte_array_size(v_array_1380_);
v___x_1386_ = lean_nat_dec_lt(v_idx_1381_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; 
lean_del_object(v___x_1383_);
lean_dec(v_idx_1381_);
lean_dec_ref(v_array_1380_);
lean_dec(v_res_1379_);
v___x_1387_ = lean_box(0);
v_err_1372_ = v___x_1387_;
goto v___jp_1371_;
}
else
{
uint8_t v___x_1388_; uint8_t v_got_1389_; uint8_t v___x_1390_; 
v___x_1388_ = 64;
v_got_1389_ = lean_byte_array_fget(v_array_1380_, v_idx_1381_);
v___x_1390_ = lean_uint8_dec_eq(v_got_1389_, v___x_1388_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; 
lean_del_object(v___x_1383_);
lean_dec(v_idx_1381_);
lean_dec_ref(v_array_1380_);
lean_dec(v_res_1379_);
v___x_1391_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__5));
v_err_1372_ = v___x_1391_;
goto v___jp_1371_;
}
else
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1395_; 
lean_dec_ref(v_a_1253_);
v___x_1392_ = lean_unsigned_to_nat(1u);
v___x_1393_ = lean_nat_add(v_idx_1381_, v___x_1392_);
lean_dec(v_idx_1381_);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 1, v___x_1393_);
v___x_1395_ = v___x_1383_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_array_1380_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v___x_1393_);
v___x_1395_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
lean_object* v___x_1396_; 
v___x_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1396_, 0, v_res_1379_);
v_pos_1306_ = v___x_1395_;
v_res_1307_ = v___x_1396_;
goto v___jp_1305_;
}
}
}
}
}
else
{
lean_object* v_err_1399_; 
v_err_1399_ = lean_ctor_get(v___x_1377_, 1);
lean_inc(v_err_1399_);
lean_dec_ref_known(v___x_1377_, 2);
v_err_1372_ = v_err_1399_;
goto v___jp_1371_;
}
v___jp_1254_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; 
v___x_1259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1259_, 0, v___y_1256_);
lean_ctor_set(v___x_1259_, 1, v___y_1255_);
lean_ctor_set(v___x_1259_, 2, v_port_1257_);
v___x_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___y_1258_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
return v___x_1260_;
}
v___jp_1261_:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1263_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__1));
v___x_1264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___y_1262_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
return v___x_1264_;
}
v___jp_1265_:
{
lean_object* v___x_1269_; 
v___x_1269_ = lean_box(1);
v___y_1255_ = v___y_1266_;
v___y_1256_ = v___y_1268_;
v_port_1257_ = v___x_1269_;
v___y_1258_ = v___y_1267_;
goto v___jp_1254_;
}
v___jp_1270_:
{
uint8_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = 47;
v___x_1276_ = lean_uint8_dec_eq(v_val_1273_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = 63;
v___x_1278_ = lean_uint8_dec_eq(v_val_1273_, v___x_1277_);
if (v___x_1278_ == 0)
{
uint8_t v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = 35;
v___x_1280_ = lean_uint8_dec_eq(v_val_1273_, v___x_1279_);
if (v___x_1280_ == 0)
{
lean_dec(v___y_1274_);
lean_dec(v___y_1271_);
v___y_1262_ = v___y_1272_;
goto v___jp_1261_;
}
else
{
v___y_1266_ = v___y_1271_;
v___y_1267_ = v___y_1272_;
v___y_1268_ = v___y_1274_;
goto v___jp_1265_;
}
}
else
{
v___y_1266_ = v___y_1271_;
v___y_1267_ = v___y_1272_;
v___y_1268_ = v___y_1274_;
goto v___jp_1265_;
}
}
else
{
v___y_1266_ = v___y_1271_;
v___y_1267_ = v___y_1272_;
v___y_1268_ = v___y_1274_;
goto v___jp_1265_;
}
}
v___jp_1281_:
{
lean_object* v___x_1289_; uint8_t v___x_1290_; 
v___x_1289_ = lean_byte_array_size(v_array_1286_);
v___x_1290_ = lean_nat_dec_lt(v_idx_1287_, v___x_1289_);
if (v___x_1290_ == 0)
{
lean_dec(v_idx_1287_);
lean_dec_ref(v_array_1286_);
if (v___y_1284_ == 0)
{
lean_dec(v___y_1283_);
lean_dec(v___y_1282_);
v___y_1262_ = v_pos_1285_;
goto v___jp_1261_;
}
else
{
v___y_1266_ = v___y_1282_;
v___y_1267_ = v_pos_1285_;
v___y_1268_ = v___y_1283_;
goto v___jp_1265_;
}
}
else
{
uint8_t v___x_1291_; 
v___x_1291_ = lean_byte_array_fget(v_array_1286_, v_idx_1287_);
lean_dec(v_idx_1287_);
lean_dec_ref(v_array_1286_);
v___y_1271_ = v___y_1282_;
v___y_1272_ = v_pos_1285_;
v_val_1273_ = v___x_1291_;
v___y_1274_ = v___y_1283_;
goto v___jp_1270_;
}
}
v___jp_1292_:
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_box(0);
v___y_1282_ = v___y_1293_;
v___y_1283_ = v___y_1298_;
v___y_1284_ = v___y_1297_;
v_pos_1285_ = v___y_1295_;
v_array_1286_ = v___y_1296_;
v_idx_1287_ = v___y_1294_;
v_res_1288_ = v___x_1299_;
goto v___jp_1281_;
}
v___jp_1300_:
{
lean_object* v___x_1304_; 
v___x_1304_ = lean_box(0);
v___y_1255_ = v___y_1301_;
v___y_1256_ = v___y_1302_;
v_port_1257_ = v___x_1304_;
v___y_1258_ = v_pos_1303_;
goto v___jp_1254_;
}
v___jp_1305_:
{
lean_object* v___x_1308_; 
v___x_1308_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_1252_, v_pos_1306_);
if (lean_obj_tag(v___x_1308_) == 0)
{
lean_object* v_pos_1309_; lean_object* v_res_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1361_; 
v_pos_1309_ = lean_ctor_get(v___x_1308_, 0);
v_res_1310_ = lean_ctor_get(v___x_1308_, 1);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1308_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1312_ = v___x_1308_;
v_isShared_1313_ = v_isSharedCheck_1361_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_res_1310_);
lean_inc(v_pos_1309_);
lean_dec(v___x_1308_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1361_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v_array_1314_; lean_object* v_idx_1315_; lean_object* v___x_1316_; uint8_t v___x_1317_; 
v_array_1314_ = lean_ctor_get(v_pos_1309_, 0);
v_idx_1315_ = lean_ctor_get(v_pos_1309_, 1);
v___x_1316_ = lean_byte_array_size(v_array_1314_);
v___x_1317_ = lean_nat_dec_lt(v_idx_1315_, v___x_1316_);
if (v___x_1317_ == 0)
{
lean_del_object(v___x_1312_);
v___y_1301_ = v_res_1310_;
v___y_1302_ = v_res_1307_;
v_pos_1303_ = v_pos_1309_;
goto v___jp_1300_;
}
else
{
uint8_t v___x_1318_; uint8_t v___x_1319_; uint8_t v___x_1320_; 
v___x_1318_ = lean_byte_array_fget(v_array_1314_, v_idx_1315_);
v___x_1319_ = 58;
v___x_1320_ = lean_uint8_dec_eq(v___x_1318_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_del_object(v___x_1312_);
v___y_1301_ = v_res_1310_;
v___y_1302_ = v_res_1307_;
v_pos_1303_ = v_pos_1309_;
goto v___jp_1300_;
}
else
{
if (v___x_1317_ == 0)
{
lean_object* v___x_1321_; lean_object* v___x_1323_; 
lean_dec(v_res_1310_);
lean_dec(v_res_1307_);
v___x_1321_ = lean_box(0);
if (v_isShared_1313_ == 0)
{
lean_ctor_set_tag(v___x_1312_, 1);
lean_ctor_set(v___x_1312_, 1, v___x_1321_);
v___x_1323_ = v___x_1312_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_pos_1309_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
else
{
if (v___x_1320_ == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1327_; 
lean_dec(v_res_1310_);
lean_dec(v_res_1307_);
v___x_1325_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_1313_ == 0)
{
lean_ctor_set_tag(v___x_1312_, 1);
lean_ctor_set(v___x_1312_, 1, v___x_1325_);
v___x_1327_ = v___x_1312_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_pos_1309_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
else
{
lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1358_; 
lean_inc(v_idx_1315_);
lean_inc_ref(v_array_1314_);
lean_del_object(v___x_1312_);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_pos_1309_);
if (v_isSharedCheck_1358_ == 0)
{
lean_object* v_unused_1359_; lean_object* v_unused_1360_; 
v_unused_1359_ = lean_ctor_get(v_pos_1309_, 1);
lean_dec(v_unused_1359_);
v_unused_1360_ = lean_ctor_get(v_pos_1309_, 0);
lean_dec(v_unused_1360_);
v___x_1330_ = v_pos_1309_;
v_isShared_1331_ = v_isSharedCheck_1358_;
goto v_resetjp_1329_;
}
else
{
lean_dec(v_pos_1309_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1358_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1332_ = lean_unsigned_to_nat(1u);
v___x_1333_ = lean_nat_add(v_idx_1315_, v___x_1332_);
lean_dec(v_idx_1315_);
lean_inc(v___x_1333_);
lean_inc_ref(v_array_1314_);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 1, v___x_1333_);
v___x_1335_ = v___x_1330_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_array_1314_);
lean_ctor_set(v_reuseFailAlloc_1357_, 1, v___x_1333_);
v___x_1335_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
uint8_t v___x_1336_; 
v___x_1336_ = lean_nat_dec_lt(v___x_1333_, v___x_1316_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_box(0);
v___y_1282_ = v_res_1310_;
v___y_1283_ = v_res_1307_;
v___y_1284_ = v___x_1320_;
v_pos_1285_ = v___x_1335_;
v_array_1286_ = v_array_1314_;
v_idx_1287_ = v___x_1333_;
v_res_1288_ = v___x_1337_;
goto v___jp_1281_;
}
else
{
uint8_t v___x_1338_; uint8_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1338_ = lean_byte_array_fget(v_array_1314_, v___x_1333_);
v___x_1339_ = 48;
v___x_1340_ = lean_uint8_dec_le(v___x_1339_, v___x_1338_);
if (v___x_1340_ == 0)
{
v___y_1293_ = v_res_1310_;
v___y_1294_ = v___x_1333_;
v___y_1295_ = v___x_1335_;
v___y_1296_ = v_array_1314_;
v___y_1297_ = v___x_1320_;
v___y_1298_ = v_res_1307_;
goto v___jp_1292_;
}
else
{
uint8_t v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = 57;
v___x_1342_ = lean_uint8_dec_le(v___x_1338_, v___x_1341_);
if (v___x_1342_ == 0)
{
v___y_1293_ = v_res_1310_;
v___y_1294_ = v___x_1333_;
v___y_1295_ = v___x_1335_;
v___y_1296_ = v_array_1314_;
v___y_1297_ = v___x_1320_;
v___y_1298_ = v_res_1307_;
goto v___jp_1292_;
}
else
{
lean_object* v___x_1343_; 
lean_dec(v___x_1333_);
lean_dec_ref(v_array_1314_);
v___x_1343_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_1335_);
if (lean_obj_tag(v___x_1343_) == 0)
{
lean_object* v_pos_1344_; lean_object* v_res_1345_; lean_object* v___x_1346_; uint16_t v___x_1347_; 
v_pos_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_pos_1344_);
v_res_1345_ = lean_ctor_get(v___x_1343_, 1);
lean_inc(v_res_1345_);
lean_dec_ref_known(v___x_1343_, 2);
v___x_1346_ = lean_alloc_ctor(2, 0, 2);
v___x_1347_ = lean_unbox(v_res_1345_);
lean_dec(v_res_1345_);
lean_ctor_set_uint16(v___x_1346_, 0, v___x_1347_);
v___y_1255_ = v_res_1310_;
v___y_1256_ = v_res_1307_;
v_port_1257_ = v___x_1346_;
v___y_1258_ = v_pos_1344_;
goto v___jp_1254_;
}
else
{
lean_object* v_pos_1348_; lean_object* v_err_1349_; lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1356_; 
lean_dec(v_res_1310_);
lean_dec(v_res_1307_);
v_pos_1348_ = lean_ctor_get(v___x_1343_, 0);
v_err_1349_ = lean_ctor_get(v___x_1343_, 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1351_ = v___x_1343_;
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
else
{
lean_inc(v_err_1349_);
lean_inc(v_pos_1348_);
lean_dec(v___x_1343_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1356_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
lean_object* v___x_1354_; 
if (v_isShared_1352_ == 0)
{
v___x_1354_ = v___x_1351_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_pos_1348_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_err_1349_);
v___x_1354_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
return v___x_1354_;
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
lean_object* v_pos_1362_; lean_object* v_err_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1370_; 
lean_dec(v_res_1307_);
v_pos_1362_ = lean_ctor_get(v___x_1308_, 0);
v_err_1363_ = lean_ctor_get(v___x_1308_, 1);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1308_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1365_ = v___x_1308_;
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_err_1363_);
lean_inc(v_pos_1362_);
lean_dec(v___x_1308_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1368_; 
if (v_isShared_1366_ == 0)
{
v___x_1368_ = v___x_1365_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_pos_1362_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_err_1363_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
}
v___jp_1371_:
{
lean_object* v_idx_1373_; uint8_t v___x_1374_; 
v_idx_1373_ = lean_ctor_get(v_a_1253_, 1);
v___x_1374_ = lean_nat_dec_eq(v_idx_1373_, v_idx_1373_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1375_, 0, v_a_1253_);
lean_ctor_set(v___x_1375_, 1, v_err_1372_);
return v___x_1375_;
}
else
{
lean_object* v___x_1376_; 
lean_dec(v_err_1372_);
v___x_1376_ = lean_box(0);
v_pos_1306_ = v_a_1253_;
v_res_1307_ = v___x_1376_;
goto v___jp_1305_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___boxed(lean_object* v_config_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(v_config_1400_, v_a_1401_);
lean_dec_ref(v_config_1400_);
return v_res_1402_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0(uint8_t v_c_1403_){
_start:
{
uint8_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = 48;
v___x_1452_ = lean_uint8_dec_le(v___x_1451_, v_c_1403_);
if (v___x_1452_ == 0)
{
goto v___jp_1446_;
}
else
{
uint8_t v___x_1453_; uint8_t v___x_1454_; 
v___x_1453_ = 57;
v___x_1454_ = lean_uint8_dec_le(v_c_1403_, v___x_1453_);
if (v___x_1454_ == 0)
{
goto v___jp_1446_;
}
else
{
return v___x_1454_;
}
}
v___jp_1404_:
{
uint8_t v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = 45;
v___x_1406_ = lean_uint8_dec_eq(v_c_1403_, v___x_1405_);
if (v___x_1406_ == 0)
{
uint8_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1407_ = 46;
v___x_1408_ = lean_uint8_dec_eq(v_c_1403_, v___x_1407_);
if (v___x_1408_ == 0)
{
uint8_t v___x_1409_; uint8_t v___x_1410_; 
v___x_1409_ = 95;
v___x_1410_ = lean_uint8_dec_eq(v_c_1403_, v___x_1409_);
if (v___x_1410_ == 0)
{
uint8_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1411_ = 126;
v___x_1412_ = lean_uint8_dec_eq(v_c_1403_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1413_ = 33;
v___x_1414_ = lean_uint8_dec_eq(v_c_1403_, v___x_1413_);
if (v___x_1414_ == 0)
{
uint8_t v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = 36;
v___x_1416_ = lean_uint8_dec_eq(v_c_1403_, v___x_1415_);
if (v___x_1416_ == 0)
{
uint8_t v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = 38;
v___x_1418_ = lean_uint8_dec_eq(v_c_1403_, v___x_1417_);
if (v___x_1418_ == 0)
{
uint8_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = 39;
v___x_1420_ = lean_uint8_dec_eq(v_c_1403_, v___x_1419_);
if (v___x_1420_ == 0)
{
uint8_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = 40;
v___x_1422_ = lean_uint8_dec_eq(v_c_1403_, v___x_1421_);
if (v___x_1422_ == 0)
{
uint8_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = 41;
v___x_1424_ = lean_uint8_dec_eq(v_c_1403_, v___x_1423_);
if (v___x_1424_ == 0)
{
uint8_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1425_ = 42;
v___x_1426_ = lean_uint8_dec_eq(v_c_1403_, v___x_1425_);
if (v___x_1426_ == 0)
{
uint8_t v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = 43;
v___x_1428_ = lean_uint8_dec_eq(v_c_1403_, v___x_1427_);
if (v___x_1428_ == 0)
{
uint8_t v___x_1429_; uint8_t v___x_1430_; 
v___x_1429_ = 44;
v___x_1430_ = lean_uint8_dec_eq(v_c_1403_, v___x_1429_);
if (v___x_1430_ == 0)
{
uint8_t v___x_1431_; uint8_t v___x_1432_; 
v___x_1431_ = 59;
v___x_1432_ = lean_uint8_dec_eq(v_c_1403_, v___x_1431_);
if (v___x_1432_ == 0)
{
uint8_t v___x_1433_; uint8_t v___x_1434_; 
v___x_1433_ = 61;
v___x_1434_ = lean_uint8_dec_eq(v_c_1403_, v___x_1433_);
if (v___x_1434_ == 0)
{
uint8_t v___x_1435_; uint8_t v___x_1436_; 
v___x_1435_ = 58;
v___x_1436_ = lean_uint8_dec_eq(v_c_1403_, v___x_1435_);
if (v___x_1436_ == 0)
{
uint8_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1437_ = 64;
v___x_1438_ = lean_uint8_dec_eq(v_c_1403_, v___x_1437_);
if (v___x_1438_ == 0)
{
uint8_t v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = 37;
v___x_1440_ = lean_uint8_dec_eq(v_c_1403_, v___x_1439_);
return v___x_1440_;
}
else
{
return v___x_1438_;
}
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
v___jp_1441_:
{
uint8_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1442_ = 65;
v___x_1443_ = lean_uint8_dec_le(v___x_1442_, v_c_1403_);
if (v___x_1443_ == 0)
{
goto v___jp_1404_;
}
else
{
uint8_t v___x_1444_; uint8_t v___x_1445_; 
v___x_1444_ = 90;
v___x_1445_ = lean_uint8_dec_le(v_c_1403_, v___x_1444_);
if (v___x_1445_ == 0)
{
goto v___jp_1404_;
}
else
{
return v___x_1445_;
}
}
}
v___jp_1446_:
{
uint8_t v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = 97;
v___x_1448_ = lean_uint8_dec_le(v___x_1447_, v_c_1403_);
if (v___x_1448_ == 0)
{
goto v___jp_1441_;
}
else
{
uint8_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1449_ = 122;
v___x_1450_ = lean_uint8_dec_le(v_c_1403_, v___x_1449_);
if (v___x_1450_ == 0)
{
goto v___jp_1441_;
}
else
{
return v___x_1450_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0___boxed(lean_object* v_c_1455_){
_start:
{
uint8_t v_c_boxed_1456_; uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_c_boxed_1456_ = lean_unbox(v_c_1455_);
v_res_1457_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___lam__0(v_c_boxed_1456_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(lean_object* v_config_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v_maxSegmentLength_1462_; lean_object* v___f_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v_snd_1466_; lean_object* v_fst_1467_; lean_object* v_fst_1468_; lean_object* v_array_1469_; lean_object* v_idx_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1487_; 
v_maxSegmentLength_1462_ = lean_ctor_get(v_config_1460_, 3);
v___f_1463_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___closed__0));
v___x_1464_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_1461_);
v___x_1465_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_1463_, v_maxSegmentLength_1462_, v___x_1464_, v_a_1461_);
v_snd_1466_ = lean_ctor_get(v___x_1465_, 1);
lean_inc(v_snd_1466_);
v_fst_1467_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_fst_1467_);
lean_dec_ref(v___x_1465_);
v_fst_1468_ = lean_ctor_get(v_snd_1466_, 0);
lean_inc(v_fst_1468_);
lean_dec(v_snd_1466_);
v_array_1469_ = lean_ctor_get(v_a_1461_, 0);
v_idx_1470_ = lean_ctor_get(v_a_1461_, 1);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_a_1461_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1472_ = v_a_1461_;
v_isShared_1473_ = v_isSharedCheck_1487_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_idx_1470_);
lean_inc(v_array_1469_);
lean_dec(v_a_1461_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1487_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v_lower_1475_; lean_object* v_upper_1476_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___y_1484_; uint8_t v___x_1486_; 
v___x_1481_ = lean_nat_add(v_idx_1470_, v_fst_1467_);
lean_dec(v_fst_1467_);
v___x_1482_ = lean_byte_array_size(v_array_1469_);
v___x_1486_ = lean_nat_dec_le(v_idx_1470_, v___x_1464_);
if (v___x_1486_ == 0)
{
v___y_1484_ = v_idx_1470_;
goto v___jp_1483_;
}
else
{
lean_dec(v_idx_1470_);
v___y_1484_ = v___x_1464_;
goto v___jp_1483_;
}
v___jp_1474_:
{
lean_object* v___x_1477_; lean_object* v___x_1479_; 
v___x_1477_ = l_ByteArray_toByteSlice(v_array_1469_, v_lower_1475_, v_upper_1476_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 1, v___x_1477_);
lean_ctor_set(v___x_1472_, 0, v_fst_1468_);
v___x_1479_ = v___x_1472_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_fst_1468_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v___x_1477_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
v___jp_1483_:
{
uint8_t v___x_1485_; 
v___x_1485_ = lean_nat_dec_le(v___x_1481_, v___x_1482_);
if (v___x_1485_ == 0)
{
lean_dec(v___x_1481_);
v_lower_1475_ = v___y_1484_;
v_upper_1476_ = v___x_1482_;
goto v___jp_1474_;
}
else
{
v_lower_1475_ = v___y_1484_;
v_upper_1476_ = v___x_1481_;
goto v___jp_1474_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment___boxed(lean_object* v_config_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1488_, v_a_1489_);
lean_dec_ref(v_config_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT uint8_t l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(uint8_t v_c_1491_){
_start:
{
uint8_t v___x_1492_; uint8_t v___x_1493_; 
v___x_1492_ = 63;
v___x_1493_ = lean_uint8_dec_eq(v_c_1491_, v___x_1492_);
if (v___x_1493_ == 0)
{
uint8_t v___x_1494_; uint8_t v___x_1495_; 
v___x_1494_ = 35;
v___x_1495_ = lean_uint8_dec_eq(v_c_1491_, v___x_1494_);
return v___x_1495_;
}
else
{
return v___x_1493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0___boxed(lean_object* v_c_1496_){
_start:
{
uint8_t v_c_boxed_1497_; uint8_t v_res_1498_; lean_object* v_r_1499_; 
v_c_boxed_1497_ = lean_unbox(v_c_1496_);
v_res_1498_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v_c_boxed_1497_);
v_r_1499_ = lean_box(v_res_1498_);
return v_r_1499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(lean_object* v_config_1506_, lean_object* v_a_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v_array_1533_; lean_object* v_idx_1534_; lean_object* v_fst_1535_; lean_object* v_snd_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1701_; 
v_array_1533_ = lean_ctor_get(v___y_1508_, 0);
v_idx_1534_ = lean_ctor_get(v___y_1508_, 1);
v_fst_1535_ = lean_ctor_get(v_a_1507_, 0);
v_snd_1536_ = lean_ctor_get(v_a_1507_, 1);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_a_1507_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1538_ = v_a_1507_;
v_isShared_1539_ = v_isSharedCheck_1701_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_snd_1536_);
lean_inc(v_fst_1535_);
lean_dec(v_a_1507_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1701_;
goto v_resetjp_1537_;
}
v___jp_1509_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1513_, 0, v___y_1512_);
lean_ctor_set(v___x_1513_, 1, v___y_1511_);
v___x_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___y_1510_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
return v___x_1514_;
}
v___jp_1515_:
{
lean_object* v___x_1520_; uint8_t v___x_1521_; 
v___x_1520_ = lean_array_get_size(v___y_1516_);
v___x_1521_ = lean_nat_dec_le(v___y_1518_, v___x_1520_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1522_ = l_ByteArray_empty;
v___x_1523_ = lean_array_push(v___y_1516_, v___x_1522_);
v___x_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1523_);
lean_ctor_set(v___x_1524_, 1, v___y_1517_);
v_a_1507_ = v___x_1524_;
v___y_1508_ = v___y_1519_;
goto _start;
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
v___x_1526_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1527_ = l_Nat_reprFast(v___y_1518_);
v___x_1528_ = lean_string_append(v___x_1526_, v___x_1527_);
lean_dec_ref(v___x_1527_);
v___x_1529_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1530_ = lean_string_append(v___x_1528_, v___x_1529_);
v___x_1531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
v___x_1532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___y_1519_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
return v___x_1532_;
}
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; uint8_t v___x_1541_; 
v___x_1540_ = lean_byte_array_size(v_array_1533_);
v___x_1541_ = lean_nat_dec_lt(v_idx_1534_, v___x_1540_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1543_; 
if (v_isShared_1539_ == 0)
{
v___x_1543_ = v___x_1538_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_fst_1535_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_snd_1536_);
v___x_1543_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___y_1508_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
return v___x_1544_;
}
}
else
{
uint8_t v___x_1642_; uint8_t v___x_1692_; 
v___x_1642_ = lean_byte_array_fget(v_array_1533_, v_idx_1534_);
v___x_1692_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1642_);
if (v___x_1692_ == 0)
{
uint8_t v___x_1693_; uint8_t v___x_1694_; 
v___x_1693_ = 47;
v___x_1694_ = lean_uint8_dec_eq(v___x_1642_, v___x_1693_);
if (v___x_1694_ == 0)
{
uint8_t v___x_1695_; uint8_t v___x_1696_; 
v___x_1695_ = 48;
v___x_1696_ = lean_uint8_dec_le(v___x_1695_, v___x_1642_);
if (v___x_1696_ == 0)
{
goto v___jp_1687_;
}
else
{
uint8_t v___x_1697_; uint8_t v___x_1698_; 
v___x_1697_ = 57;
v___x_1698_ = lean_uint8_dec_le(v___x_1642_, v___x_1697_);
if (v___x_1698_ == 0)
{
goto v___jp_1687_;
}
else
{
goto v___jp_1546_;
}
}
}
else
{
goto v___jp_1546_;
}
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_del_object(v___x_1538_);
v___x_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1699_, 0, v_fst_1535_);
lean_ctor_set(v___x_1699_, 1, v_snd_1536_);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___y_1508_);
lean_ctor_set(v___x_1700_, 1, v___x_1699_);
return v___x_1700_;
}
v___jp_1546_:
{
lean_object* v_maxPathSegments_1547_; lean_object* v_maxTotalPathLength_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v_maxPathSegments_1547_ = lean_ctor_get(v_config_1506_, 6);
v_maxTotalPathLength_1548_ = lean_ctor_get(v_config_1506_, 7);
v___x_1549_ = lean_array_get_size(v_fst_1535_);
v___x_1550_ = lean_nat_dec_le(v_maxPathSegments_1547_, v___x_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; 
v___x_1551_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1506_, v___y_1508_);
if (lean_obj_tag(v___x_1551_) == 0)
{
lean_object* v_pos_1552_; lean_object* v_res_1553_; lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1625_; 
v_pos_1552_ = lean_ctor_get(v___x_1551_, 0);
v_res_1553_ = lean_ctor_get(v___x_1551_, 1);
v_isSharedCheck_1625_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1555_ = v___x_1551_;
v_isShared_1556_ = v_isSharedCheck_1625_;
goto v_resetjp_1554_;
}
else
{
lean_inc(v_res_1553_);
lean_inc(v_pos_1552_);
lean_dec(v___x_1551_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1625_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1557_ = l_ByteSlice_toByteArray(v_res_1553_);
v___x_1558_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1557_);
if (lean_obj_tag(v___x_1558_) == 1)
{
lean_object* v_val_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1620_; 
v_val_1559_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1561_ = v___x_1558_;
v_isShared_1562_ = v_isSharedCheck_1620_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_val_1559_);
lean_dec(v___x_1558_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1620_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1563_ = l_ByteSlice_size(v_res_1553_);
lean_dec(v_res_1553_);
v___x_1564_ = lean_nat_add(v_snd_1536_, v___x_1563_);
lean_dec(v___x_1563_);
lean_dec(v_snd_1536_);
v___x_1565_ = lean_nat_dec_lt(v_maxTotalPathLength_1548_, v___x_1564_);
if (v___x_1565_ == 0)
{
lean_object* v_array_1566_; lean_object* v_idx_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; 
v_array_1566_ = lean_ctor_get(v_pos_1552_, 0);
v_idx_1567_ = lean_ctor_get(v_pos_1552_, 1);
v___x_1568_ = lean_array_push(v_fst_1535_, v_val_1559_);
v___x_1569_ = lean_byte_array_size(v_array_1566_);
v___x_1570_ = lean_nat_dec_lt(v_idx_1567_, v___x_1569_);
if (v___x_1570_ == 0)
{
lean_del_object(v___x_1561_);
lean_del_object(v___x_1555_);
lean_del_object(v___x_1538_);
v___y_1510_ = v_pos_1552_;
v___y_1511_ = v___x_1564_;
v___y_1512_ = v___x_1568_;
goto v___jp_1509_;
}
else
{
uint8_t v___x_1571_; uint8_t v___x_1572_; uint8_t v___x_1573_; 
v___x_1571_ = lean_byte_array_fget(v_array_1566_, v_idx_1567_);
v___x_1572_ = 47;
v___x_1573_ = lean_uint8_dec_eq(v___x_1571_, v___x_1572_);
if (v___x_1573_ == 0)
{
lean_del_object(v___x_1561_);
lean_del_object(v___x_1555_);
lean_del_object(v___x_1538_);
v___y_1510_ = v_pos_1552_;
v___y_1511_ = v___x_1564_;
v___y_1512_ = v___x_1568_;
goto v___jp_1509_;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = lean_nat_add(v___x_1564_, v___x_1574_);
lean_dec(v___x_1564_);
v___x_1576_ = lean_nat_dec_lt(v_maxTotalPathLength_1548_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_del_object(v___x_1561_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1577_; lean_object* v___x_1579_; 
lean_dec(v___x_1575_);
lean_dec_ref(v___x_1568_);
lean_del_object(v___x_1538_);
v___x_1577_ = lean_box(0);
if (v_isShared_1556_ == 0)
{
lean_ctor_set_tag(v___x_1555_, 1);
lean_ctor_set(v___x_1555_, 1, v___x_1577_);
v___x_1579_ = v___x_1555_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_pos_1552_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v___x_1577_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
else
{
lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1595_; 
lean_inc(v_idx_1567_);
lean_inc_ref(v_array_1566_);
lean_del_object(v___x_1555_);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_pos_1552_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; lean_object* v_unused_1597_; 
v_unused_1596_ = lean_ctor_get(v_pos_1552_, 1);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_pos_1552_, 0);
lean_dec(v_unused_1597_);
v___x_1582_ = v_pos_1552_;
v_isShared_1583_ = v_isSharedCheck_1595_;
goto v_resetjp_1581_;
}
else
{
lean_dec(v_pos_1552_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1595_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1586_; 
v___x_1584_ = lean_nat_add(v_idx_1567_, v___x_1574_);
lean_dec(v_idx_1567_);
lean_inc(v___x_1584_);
lean_inc_ref(v_array_1566_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 1, v___x_1584_);
v___x_1586_ = v___x_1582_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v_array_1566_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v___x_1584_);
v___x_1586_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
uint8_t v___x_1587_; 
v___x_1587_ = lean_nat_dec_lt(v___x_1584_, v___x_1569_);
if (v___x_1587_ == 0)
{
lean_dec(v___x_1584_);
lean_dec_ref(v_array_1566_);
lean_del_object(v___x_1538_);
v___y_1516_ = v___x_1568_;
v___y_1517_ = v___x_1575_;
v___y_1518_ = v_maxPathSegments_1547_;
v___y_1519_ = v___x_1586_;
goto v___jp_1515_;
}
else
{
uint8_t v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = lean_byte_array_fget(v_array_1566_, v___x_1584_);
lean_dec(v___x_1584_);
lean_dec_ref(v_array_1566_);
v___x_1589_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1588_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1591_; 
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 1, v___x_1575_);
lean_ctor_set(v___x_1538_, 0, v___x_1568_);
v___x_1591_ = v___x_1538_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v___x_1575_);
v___x_1591_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
v_a_1507_ = v___x_1591_;
v___y_1508_ = v___x_1586_;
goto _start;
}
}
else
{
lean_del_object(v___x_1538_);
v___y_1516_ = v___x_1568_;
v___y_1517_ = v___x_1575_;
v___y_1518_ = v_maxPathSegments_1547_;
v___y_1519_ = v___x_1586_;
goto v___jp_1515_;
}
}
}
}
}
}
else
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1604_; 
lean_dec(v___x_1575_);
lean_dec_ref(v___x_1568_);
lean_del_object(v___x_1538_);
v___x_1598_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1599_ = l_Nat_reprFast(v_maxTotalPathLength_1548_);
v___x_1600_ = lean_string_append(v___x_1598_, v___x_1599_);
lean_dec_ref(v___x_1599_);
v___x_1601_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1602_ = lean_string_append(v___x_1600_, v___x_1601_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 0, v___x_1602_);
v___x_1604_ = v___x_1561_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1606_; 
if (v_isShared_1556_ == 0)
{
lean_ctor_set_tag(v___x_1555_, 1);
lean_ctor_set(v___x_1555_, 1, v___x_1604_);
v___x_1606_ = v___x_1555_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_pos_1552_);
lean_ctor_set(v_reuseFailAlloc_1607_, 1, v___x_1604_);
v___x_1606_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
return v___x_1606_;
}
}
}
}
}
}
else
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
lean_dec(v___x_1564_);
lean_dec(v_val_1559_);
lean_del_object(v___x_1538_);
lean_dec(v_fst_1535_);
v___x_1609_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1610_ = l_Nat_reprFast(v_maxTotalPathLength_1548_);
v___x_1611_ = lean_string_append(v___x_1609_, v___x_1610_);
lean_dec_ref(v___x_1610_);
v___x_1612_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1613_ = lean_string_append(v___x_1611_, v___x_1612_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 0, v___x_1613_);
v___x_1615_ = v___x_1561_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1617_; 
if (v_isShared_1556_ == 0)
{
lean_ctor_set_tag(v___x_1555_, 1);
lean_ctor_set(v___x_1555_, 1, v___x_1615_);
v___x_1617_ = v___x_1555_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_pos_1552_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___x_1615_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
}
}
else
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
lean_dec(v___x_1558_);
lean_dec(v_res_1553_);
lean_del_object(v___x_1538_);
lean_dec(v_snd_1536_);
lean_dec(v_fst_1535_);
v___x_1621_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4));
if (v_isShared_1556_ == 0)
{
lean_ctor_set_tag(v___x_1555_, 1);
lean_ctor_set(v___x_1555_, 1, v___x_1621_);
v___x_1623_ = v___x_1555_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_pos_1552_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v___x_1621_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
else
{
lean_object* v_pos_1626_; lean_object* v_err_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1634_; 
lean_del_object(v___x_1538_);
lean_dec(v_snd_1536_);
lean_dec(v_fst_1535_);
v_pos_1626_ = lean_ctor_get(v___x_1551_, 0);
v_err_1627_ = lean_ctor_get(v___x_1551_, 1);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1629_ = v___x_1551_;
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_err_1627_);
lean_inc(v_pos_1626_);
lean_dec(v___x_1551_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_pos_1626_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_err_1627_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
else
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_del_object(v___x_1538_);
lean_dec(v_snd_1536_);
lean_dec(v_fst_1535_);
v___x_1635_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1636_ = l_Nat_reprFast(v_maxPathSegments_1547_);
v___x_1637_ = lean_string_append(v___x_1635_, v___x_1636_);
lean_dec_ref(v___x_1636_);
v___x_1638_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1639_ = lean_string_append(v___x_1637_, v___x_1638_);
v___x_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1639_);
v___x_1641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___y_1508_);
lean_ctor_set(v___x_1641_, 1, v___x_1640_);
return v___x_1641_;
}
}
v___jp_1643_:
{
uint8_t v___x_1644_; uint8_t v___x_1645_; 
v___x_1644_ = 45;
v___x_1645_ = lean_uint8_dec_eq(v___x_1642_, v___x_1644_);
if (v___x_1645_ == 0)
{
uint8_t v___x_1646_; uint8_t v___x_1647_; 
v___x_1646_ = 46;
v___x_1647_ = lean_uint8_dec_eq(v___x_1642_, v___x_1646_);
if (v___x_1647_ == 0)
{
uint8_t v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = 95;
v___x_1649_ = lean_uint8_dec_eq(v___x_1642_, v___x_1648_);
if (v___x_1649_ == 0)
{
uint8_t v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = 126;
v___x_1651_ = lean_uint8_dec_eq(v___x_1642_, v___x_1650_);
if (v___x_1651_ == 0)
{
uint8_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = 33;
v___x_1653_ = lean_uint8_dec_eq(v___x_1642_, v___x_1652_);
if (v___x_1653_ == 0)
{
uint8_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1654_ = 36;
v___x_1655_ = lean_uint8_dec_eq(v___x_1642_, v___x_1654_);
if (v___x_1655_ == 0)
{
uint8_t v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = 38;
v___x_1657_ = lean_uint8_dec_eq(v___x_1642_, v___x_1656_);
if (v___x_1657_ == 0)
{
uint8_t v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = 39;
v___x_1659_ = lean_uint8_dec_eq(v___x_1642_, v___x_1658_);
if (v___x_1659_ == 0)
{
uint8_t v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = 40;
v___x_1661_ = lean_uint8_dec_eq(v___x_1642_, v___x_1660_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; uint8_t v___x_1663_; 
v___x_1662_ = 41;
v___x_1663_ = lean_uint8_dec_eq(v___x_1642_, v___x_1662_);
if (v___x_1663_ == 0)
{
uint8_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1664_ = 42;
v___x_1665_ = lean_uint8_dec_eq(v___x_1642_, v___x_1664_);
if (v___x_1665_ == 0)
{
uint8_t v___x_1666_; uint8_t v___x_1667_; 
v___x_1666_ = 43;
v___x_1667_ = lean_uint8_dec_eq(v___x_1642_, v___x_1666_);
if (v___x_1667_ == 0)
{
uint8_t v___x_1668_; uint8_t v___x_1669_; 
v___x_1668_ = 44;
v___x_1669_ = lean_uint8_dec_eq(v___x_1642_, v___x_1668_);
if (v___x_1669_ == 0)
{
uint8_t v___x_1670_; uint8_t v___x_1671_; 
v___x_1670_ = 59;
v___x_1671_ = lean_uint8_dec_eq(v___x_1642_, v___x_1670_);
if (v___x_1671_ == 0)
{
uint8_t v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = 61;
v___x_1673_ = lean_uint8_dec_eq(v___x_1642_, v___x_1672_);
if (v___x_1673_ == 0)
{
uint8_t v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = 58;
v___x_1675_ = lean_uint8_dec_eq(v___x_1642_, v___x_1674_);
if (v___x_1675_ == 0)
{
uint8_t v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = 64;
v___x_1677_ = lean_uint8_dec_eq(v___x_1642_, v___x_1676_);
if (v___x_1677_ == 0)
{
uint8_t v___x_1678_; uint8_t v___x_1679_; 
v___x_1678_ = 37;
v___x_1679_ = lean_uint8_dec_eq(v___x_1642_, v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
lean_del_object(v___x_1538_);
v___x_1680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1680_, 0, v_fst_1535_);
lean_ctor_set(v___x_1680_, 1, v_snd_1536_);
v___x_1681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___y_1508_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
return v___x_1681_;
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
else
{
goto v___jp_1546_;
}
}
v___jp_1682_:
{
uint8_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1683_ = 65;
v___x_1684_ = lean_uint8_dec_le(v___x_1683_, v___x_1642_);
if (v___x_1684_ == 0)
{
goto v___jp_1643_;
}
else
{
uint8_t v___x_1685_; uint8_t v___x_1686_; 
v___x_1685_ = 90;
v___x_1686_ = lean_uint8_dec_le(v___x_1642_, v___x_1685_);
if (v___x_1686_ == 0)
{
goto v___jp_1643_;
}
else
{
goto v___jp_1546_;
}
}
}
v___jp_1687_:
{
uint8_t v___x_1688_; uint8_t v___x_1689_; 
v___x_1688_ = 97;
v___x_1689_ = lean_uint8_dec_le(v___x_1688_, v___x_1642_);
if (v___x_1689_ == 0)
{
goto v___jp_1682_;
}
else
{
uint8_t v___x_1690_; uint8_t v___x_1691_; 
v___x_1690_ = 122;
v___x_1691_ = lean_uint8_dec_le(v___x_1642_, v___x_1690_);
if (v___x_1691_ == 0)
{
goto v___jp_1682_;
}
else
{
goto v___jp_1546_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___boxed(lean_object* v_config_1702_, lean_object* v_a_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v_res_1705_; 
v_res_1705_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1702_, v_a_1703_, v___y_1704_);
lean_dec_ref(v_config_1702_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(lean_object* v_config_1706_, lean_object* v_a_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v___y_1710_; lean_object* v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v_array_1733_; lean_object* v_idx_1734_; lean_object* v_fst_1735_; lean_object* v_snd_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1901_; 
v_array_1733_ = lean_ctor_get(v___y_1708_, 0);
v_idx_1734_ = lean_ctor_get(v___y_1708_, 1);
v_fst_1735_ = lean_ctor_get(v_a_1707_, 0);
v_snd_1736_ = lean_ctor_get(v_a_1707_, 1);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_a_1707_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1738_ = v_a_1707_;
v_isShared_1739_ = v_isSharedCheck_1901_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_snd_1736_);
lean_inc(v_fst_1735_);
lean_dec(v_a_1707_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1901_;
goto v_resetjp_1737_;
}
v___jp_1709_:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___y_1710_);
lean_ctor_set(v___x_1713_, 1, v___y_1711_);
v___x_1714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1714_, 0, v___y_1712_);
lean_ctor_set(v___x_1714_, 1, v___x_1713_);
return v___x_1714_;
}
v___jp_1715_:
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_array_get_size(v___y_1716_);
v___x_1721_ = lean_nat_dec_le(v___y_1719_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1722_ = l_ByteArray_empty;
v___x_1723_ = lean_array_push(v___y_1716_, v___x_1722_);
v___x_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
lean_ctor_set(v___x_1724_, 1, v___y_1718_);
v___x_1725_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1706_, v___x_1724_, v___y_1717_);
return v___x_1725_;
}
else
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1716_);
v___x_1726_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1727_ = l_Nat_reprFast(v___y_1719_);
v___x_1728_ = lean_string_append(v___x_1726_, v___x_1727_);
lean_dec_ref(v___x_1727_);
v___x_1729_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1730_ = lean_string_append(v___x_1728_, v___x_1729_);
v___x_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
v___x_1732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1732_, 0, v___y_1717_);
lean_ctor_set(v___x_1732_, 1, v___x_1731_);
return v___x_1732_;
}
}
v_resetjp_1737_:
{
lean_object* v___x_1740_; uint8_t v___x_1741_; 
v___x_1740_ = lean_byte_array_size(v_array_1733_);
v___x_1741_ = lean_nat_dec_lt(v_idx_1734_, v___x_1740_);
if (v___x_1741_ == 0)
{
lean_object* v___x_1743_; 
if (v_isShared_1739_ == 0)
{
v___x_1743_ = v___x_1738_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v_fst_1735_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_snd_1736_);
v___x_1743_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
lean_object* v___x_1744_; 
v___x_1744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___y_1708_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
return v___x_1744_;
}
}
else
{
uint8_t v___x_1842_; uint8_t v___x_1892_; 
v___x_1842_ = lean_byte_array_fget(v_array_1733_, v_idx_1734_);
v___x_1892_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1842_);
if (v___x_1892_ == 0)
{
uint8_t v___x_1893_; uint8_t v___x_1894_; 
v___x_1893_ = 47;
v___x_1894_ = lean_uint8_dec_eq(v___x_1842_, v___x_1893_);
if (v___x_1894_ == 0)
{
uint8_t v___x_1895_; uint8_t v___x_1896_; 
v___x_1895_ = 48;
v___x_1896_ = lean_uint8_dec_le(v___x_1895_, v___x_1842_);
if (v___x_1896_ == 0)
{
goto v___jp_1887_;
}
else
{
uint8_t v___x_1897_; uint8_t v___x_1898_; 
v___x_1897_ = 57;
v___x_1898_ = lean_uint8_dec_le(v___x_1842_, v___x_1897_);
if (v___x_1898_ == 0)
{
goto v___jp_1887_;
}
else
{
goto v___jp_1746_;
}
}
}
else
{
goto v___jp_1746_;
}
}
else
{
lean_object* v___x_1899_; lean_object* v___x_1900_; 
lean_del_object(v___x_1738_);
v___x_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1899_, 0, v_fst_1735_);
lean_ctor_set(v___x_1899_, 1, v_snd_1736_);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___y_1708_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
return v___x_1900_;
}
v___jp_1746_:
{
lean_object* v_maxPathSegments_1747_; lean_object* v_maxTotalPathLength_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
v_maxPathSegments_1747_ = lean_ctor_get(v_config_1706_, 6);
v_maxTotalPathLength_1748_ = lean_ctor_get(v_config_1706_, 7);
v___x_1749_ = lean_array_get_size(v_fst_1735_);
v___x_1750_ = lean_nat_dec_le(v_maxPathSegments_1747_, v___x_1749_);
if (v___x_1750_ == 0)
{
lean_object* v___x_1751_; 
v___x_1751_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseSegment(v_config_1706_, v___y_1708_);
if (lean_obj_tag(v___x_1751_) == 0)
{
lean_object* v_pos_1752_; lean_object* v_res_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1825_; 
v_pos_1752_ = lean_ctor_get(v___x_1751_, 0);
v_res_1753_ = lean_ctor_get(v___x_1751_, 1);
v_isSharedCheck_1825_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1755_ = v___x_1751_;
v_isShared_1756_ = v_isSharedCheck_1825_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_res_1753_);
lean_inc(v_pos_1752_);
lean_dec(v___x_1751_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1825_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = l_ByteSlice_toByteArray(v_res_1753_);
v___x_1758_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1757_);
if (lean_obj_tag(v___x_1758_) == 1)
{
lean_object* v_val_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1820_; 
v_val_1759_ = lean_ctor_get(v___x_1758_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1761_ = v___x_1758_;
v_isShared_1762_ = v_isSharedCheck_1820_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_val_1759_);
lean_dec(v___x_1758_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1820_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1763_ = l_ByteSlice_size(v_res_1753_);
lean_dec(v_res_1753_);
v___x_1764_ = lean_nat_add(v_snd_1736_, v___x_1763_);
lean_dec(v___x_1763_);
lean_dec(v_snd_1736_);
v___x_1765_ = lean_nat_dec_lt(v_maxTotalPathLength_1748_, v___x_1764_);
if (v___x_1765_ == 0)
{
lean_object* v_array_1766_; lean_object* v_idx_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v_array_1766_ = lean_ctor_get(v_pos_1752_, 0);
v_idx_1767_ = lean_ctor_get(v_pos_1752_, 1);
v___x_1768_ = lean_array_push(v_fst_1735_, v_val_1759_);
v___x_1769_ = lean_byte_array_size(v_array_1766_);
v___x_1770_ = lean_nat_dec_lt(v_idx_1767_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_del_object(v___x_1761_);
lean_del_object(v___x_1755_);
lean_del_object(v___x_1738_);
v___y_1710_ = v___x_1768_;
v___y_1711_ = v___x_1764_;
v___y_1712_ = v_pos_1752_;
goto v___jp_1709_;
}
else
{
uint8_t v___x_1771_; uint8_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = lean_byte_array_fget(v_array_1766_, v_idx_1767_);
v___x_1772_ = 47;
v___x_1773_ = lean_uint8_dec_eq(v___x_1771_, v___x_1772_);
if (v___x_1773_ == 0)
{
lean_del_object(v___x_1761_);
lean_del_object(v___x_1755_);
lean_del_object(v___x_1738_);
v___y_1710_ = v___x_1768_;
v___y_1711_ = v___x_1764_;
v___y_1712_ = v_pos_1752_;
goto v___jp_1709_;
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; uint8_t v___x_1776_; 
v___x_1774_ = lean_unsigned_to_nat(1u);
v___x_1775_ = lean_nat_add(v___x_1764_, v___x_1774_);
lean_dec(v___x_1764_);
v___x_1776_ = lean_nat_dec_lt(v_maxTotalPathLength_1748_, v___x_1775_);
if (v___x_1776_ == 0)
{
lean_del_object(v___x_1761_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1779_; 
lean_dec(v___x_1775_);
lean_dec_ref(v___x_1768_);
lean_del_object(v___x_1738_);
v___x_1777_ = lean_box(0);
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 1);
lean_ctor_set(v___x_1755_, 1, v___x_1777_);
v___x_1779_ = v___x_1755_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_pos_1752_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v___x_1777_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
return v___x_1779_;
}
}
else
{
lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1795_; 
lean_inc(v_idx_1767_);
lean_inc_ref(v_array_1766_);
lean_del_object(v___x_1755_);
v_isSharedCheck_1795_ = !lean_is_exclusive(v_pos_1752_);
if (v_isSharedCheck_1795_ == 0)
{
lean_object* v_unused_1796_; lean_object* v_unused_1797_; 
v_unused_1796_ = lean_ctor_get(v_pos_1752_, 1);
lean_dec(v_unused_1796_);
v_unused_1797_ = lean_ctor_get(v_pos_1752_, 0);
lean_dec(v_unused_1797_);
v___x_1782_ = v_pos_1752_;
v_isShared_1783_ = v_isSharedCheck_1795_;
goto v_resetjp_1781_;
}
else
{
lean_dec(v_pos_1752_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1795_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1784_; lean_object* v___x_1786_; 
v___x_1784_ = lean_nat_add(v_idx_1767_, v___x_1774_);
lean_dec(v_idx_1767_);
lean_inc(v___x_1784_);
lean_inc_ref(v_array_1766_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 1, v___x_1784_);
v___x_1786_ = v___x_1782_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v_array_1766_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
uint8_t v___x_1787_; 
v___x_1787_ = lean_nat_dec_lt(v___x_1784_, v___x_1769_);
if (v___x_1787_ == 0)
{
lean_dec(v___x_1784_);
lean_dec_ref(v_array_1766_);
lean_del_object(v___x_1738_);
v___y_1716_ = v___x_1768_;
v___y_1717_ = v___x_1786_;
v___y_1718_ = v___x_1775_;
v___y_1719_ = v_maxPathSegments_1747_;
goto v___jp_1715_;
}
else
{
uint8_t v___x_1788_; uint8_t v___x_1789_; 
v___x_1788_ = lean_byte_array_fget(v_array_1766_, v___x_1784_);
lean_dec(v___x_1784_);
lean_dec_ref(v_array_1766_);
v___x_1789_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___lam__0(v___x_1788_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1791_; 
if (v_isShared_1739_ == 0)
{
lean_ctor_set(v___x_1738_, 1, v___x_1775_);
lean_ctor_set(v___x_1738_, 0, v___x_1768_);
v___x_1791_ = v___x_1738_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1793_, 1, v___x_1775_);
v___x_1791_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
lean_object* v___x_1792_; 
v___x_1792_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_1706_, v___x_1791_, v___x_1786_);
return v___x_1792_;
}
}
else
{
lean_del_object(v___x_1738_);
v___y_1716_ = v___x_1768_;
v___y_1717_ = v___x_1786_;
v___y_1718_ = v___x_1775_;
v___y_1719_ = v_maxPathSegments_1747_;
goto v___jp_1715_;
}
}
}
}
}
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1804_; 
lean_dec(v___x_1775_);
lean_dec_ref(v___x_1768_);
lean_del_object(v___x_1738_);
v___x_1798_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1799_ = l_Nat_reprFast(v_maxTotalPathLength_1748_);
v___x_1800_ = lean_string_append(v___x_1798_, v___x_1799_);
lean_dec_ref(v___x_1799_);
v___x_1801_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1802_ = lean_string_append(v___x_1800_, v___x_1801_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 0, v___x_1802_);
v___x_1804_ = v___x_1761_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1806_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 1);
lean_ctor_set(v___x_1755_, 1, v___x_1804_);
v___x_1806_ = v___x_1755_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_pos_1752_);
lean_ctor_set(v_reuseFailAlloc_1807_, 1, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
}
}
}
else
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1815_; 
lean_dec(v___x_1764_);
lean_dec(v_val_1759_);
lean_del_object(v___x_1738_);
lean_dec(v_fst_1735_);
v___x_1809_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__2));
v___x_1810_ = l_Nat_reprFast(v_maxTotalPathLength_1748_);
v___x_1811_ = lean_string_append(v___x_1809_, v___x_1810_);
lean_dec_ref(v___x_1810_);
v___x_1812_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost___closed__4));
v___x_1813_ = lean_string_append(v___x_1811_, v___x_1812_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 0, v___x_1813_);
v___x_1815_ = v___x_1761_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1813_);
v___x_1815_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___x_1817_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 1);
lean_ctor_set(v___x_1755_, 1, v___x_1815_);
v___x_1817_ = v___x_1755_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_pos_1752_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v___x_1815_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
}
else
{
lean_object* v___x_1821_; lean_object* v___x_1823_; 
lean_dec(v___x_1758_);
lean_dec(v_res_1753_);
lean_del_object(v___x_1738_);
lean_dec(v_snd_1736_);
lean_dec(v_fst_1735_);
v___x_1821_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__4));
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 1);
lean_ctor_set(v___x_1755_, 1, v___x_1821_);
v___x_1823_ = v___x_1755_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_pos_1752_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
}
else
{
lean_object* v_pos_1826_; lean_object* v_err_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1834_; 
lean_del_object(v___x_1738_);
lean_dec(v_snd_1736_);
lean_dec(v_fst_1735_);
v_pos_1826_ = lean_ctor_get(v___x_1751_, 0);
v_err_1827_ = lean_ctor_get(v___x_1751_, 1);
v_isSharedCheck_1834_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1829_ = v___x_1751_;
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_err_1827_);
lean_inc(v_pos_1826_);
lean_dec(v___x_1751_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1832_; 
if (v_isShared_1830_ == 0)
{
v___x_1832_ = v___x_1829_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_pos_1826_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_err_1827_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
}
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; 
lean_del_object(v___x_1738_);
lean_dec(v_snd_1736_);
lean_dec(v_fst_1735_);
v___x_1835_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__0));
v___x_1836_ = l_Nat_reprFast(v_maxPathSegments_1747_);
v___x_1837_ = lean_string_append(v___x_1835_, v___x_1836_);
lean_dec_ref(v___x_1836_);
v___x_1838_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_1839_ = lean_string_append(v___x_1837_, v___x_1838_);
v___x_1840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1839_);
v___x_1841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1841_, 0, v___y_1708_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
return v___x_1841_;
}
}
v___jp_1843_:
{
uint8_t v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = 45;
v___x_1845_ = lean_uint8_dec_eq(v___x_1842_, v___x_1844_);
if (v___x_1845_ == 0)
{
uint8_t v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = 46;
v___x_1847_ = lean_uint8_dec_eq(v___x_1842_, v___x_1846_);
if (v___x_1847_ == 0)
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 95;
v___x_1849_ = lean_uint8_dec_eq(v___x_1842_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 126;
v___x_1851_ = lean_uint8_dec_eq(v___x_1842_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = 33;
v___x_1853_ = lean_uint8_dec_eq(v___x_1842_, v___x_1852_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = 36;
v___x_1855_ = lean_uint8_dec_eq(v___x_1842_, v___x_1854_);
if (v___x_1855_ == 0)
{
uint8_t v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = 38;
v___x_1857_ = lean_uint8_dec_eq(v___x_1842_, v___x_1856_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 39;
v___x_1859_ = lean_uint8_dec_eq(v___x_1842_, v___x_1858_);
if (v___x_1859_ == 0)
{
uint8_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 40;
v___x_1861_ = lean_uint8_dec_eq(v___x_1842_, v___x_1860_);
if (v___x_1861_ == 0)
{
uint8_t v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = 41;
v___x_1863_ = lean_uint8_dec_eq(v___x_1842_, v___x_1862_);
if (v___x_1863_ == 0)
{
uint8_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 42;
v___x_1865_ = lean_uint8_dec_eq(v___x_1842_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 43;
v___x_1867_ = lean_uint8_dec_eq(v___x_1842_, v___x_1866_);
if (v___x_1867_ == 0)
{
uint8_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = 44;
v___x_1869_ = lean_uint8_dec_eq(v___x_1842_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint8_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 59;
v___x_1871_ = lean_uint8_dec_eq(v___x_1842_, v___x_1870_);
if (v___x_1871_ == 0)
{
uint8_t v___x_1872_; uint8_t v___x_1873_; 
v___x_1872_ = 61;
v___x_1873_ = lean_uint8_dec_eq(v___x_1842_, v___x_1872_);
if (v___x_1873_ == 0)
{
uint8_t v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = 58;
v___x_1875_ = lean_uint8_dec_eq(v___x_1842_, v___x_1874_);
if (v___x_1875_ == 0)
{
uint8_t v___x_1876_; uint8_t v___x_1877_; 
v___x_1876_ = 64;
v___x_1877_ = lean_uint8_dec_eq(v___x_1842_, v___x_1876_);
if (v___x_1877_ == 0)
{
uint8_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = 37;
v___x_1879_ = lean_uint8_dec_eq(v___x_1842_, v___x_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
lean_del_object(v___x_1738_);
v___x_1880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1880_, 0, v_fst_1735_);
lean_ctor_set(v___x_1880_, 1, v_snd_1736_);
v___x_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___y_1708_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
return v___x_1881_;
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
else
{
goto v___jp_1746_;
}
}
v___jp_1882_:
{
uint8_t v___x_1883_; uint8_t v___x_1884_; 
v___x_1883_ = 65;
v___x_1884_ = lean_uint8_dec_le(v___x_1883_, v___x_1842_);
if (v___x_1884_ == 0)
{
goto v___jp_1843_;
}
else
{
uint8_t v___x_1885_; uint8_t v___x_1886_; 
v___x_1885_ = 90;
v___x_1886_ = lean_uint8_dec_le(v___x_1842_, v___x_1885_);
if (v___x_1886_ == 0)
{
goto v___jp_1843_;
}
else
{
goto v___jp_1746_;
}
}
}
v___jp_1887_:
{
uint8_t v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = 97;
v___x_1889_ = lean_uint8_dec_le(v___x_1888_, v___x_1842_);
if (v___x_1889_ == 0)
{
goto v___jp_1882_;
}
else
{
uint8_t v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = 122;
v___x_1891_ = lean_uint8_dec_le(v___x_1842_, v___x_1890_);
if (v___x_1891_ == 0)
{
goto v___jp_1882_;
}
else
{
goto v___jp_1746_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg___boxed(lean_object* v_config_1902_, lean_object* v_a_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_1902_, v_a_1903_, v___y_1904_);
lean_dec_ref(v_config_1902_);
return v_res_1905_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath(lean_object* v_config_1917_, uint8_t v_forceAbsolute_1918_, uint8_t v_allowEmpty_1919_, lean_object* v_a_1920_){
_start:
{
lean_object* v___y_1922_; lean_object* v___y_1926_; lean_object* v_array_1929_; lean_object* v_idx_1930_; uint8_t v_isAbsolute_1931_; lean_object* v___x_1932_; lean_object* v_segments_1933_; uint8_t v_isAbsolute_1935_; lean_object* v_totalLength_1936_; lean_object* v___y_1937_; lean_object* v_pos_1961_; lean_object* v_array_1962_; lean_object* v_idx_1963_; lean_object* v___y_1972_; uint8_t v___y_1976_; lean_object* v_pos_1977_; uint8_t v_res_1978_; uint8_t v___y_1980_; lean_object* v_pos_1981_; uint8_t v_res_1982_; uint8_t v___y_1990_; lean_object* v___y_1991_; uint8_t v___y_1992_; uint8_t v___y_2001_; lean_object* v_pos_2002_; uint8_t v_res_2003_; lean_object* v_pos_2005_; lean_object* v_array_2006_; lean_object* v_idx_2007_; uint8_t v_res_2008_; lean_object* v___x_2012_; uint8_t v___x_2013_; 
v_array_1929_ = lean_ctor_get(v_a_1920_, 0);
lean_inc_ref(v_array_1929_);
v_idx_1930_ = lean_ctor_get(v_a_1920_, 1);
lean_inc(v_idx_1930_);
v_isAbsolute_1931_ = 0;
v___x_1932_ = lean_unsigned_to_nat(0u);
v_segments_1933_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__4));
v___x_2012_ = lean_byte_array_size(v_array_1929_);
v___x_2013_ = lean_nat_dec_lt(v_idx_1930_, v___x_2012_);
if (v___x_2013_ == 0)
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v_isAbsolute_1931_;
goto v___jp_2004_;
}
else
{
uint8_t v___x_2014_; uint8_t v___x_2064_; uint8_t v___x_2065_; 
v___x_2014_ = lean_byte_array_fget(v_array_1929_, v_idx_1930_);
v___x_2064_ = 48;
v___x_2065_ = lean_uint8_dec_le(v___x_2064_, v___x_2014_);
if (v___x_2065_ == 0)
{
goto v___jp_2059_;
}
else
{
uint8_t v___x_2066_; uint8_t v___x_2067_; 
v___x_2066_ = 57;
v___x_2067_ = lean_uint8_dec_le(v___x_2014_, v___x_2066_);
if (v___x_2067_ == 0)
{
goto v___jp_2059_;
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2067_;
goto v___jp_2004_;
}
}
v___jp_2015_:
{
uint8_t v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = 45;
v___x_2017_ = lean_uint8_dec_eq(v___x_2014_, v___x_2016_);
if (v___x_2017_ == 0)
{
uint8_t v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = 46;
v___x_2019_ = lean_uint8_dec_eq(v___x_2014_, v___x_2018_);
if (v___x_2019_ == 0)
{
uint8_t v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = 95;
v___x_2021_ = lean_uint8_dec_eq(v___x_2014_, v___x_2020_);
if (v___x_2021_ == 0)
{
uint8_t v___x_2022_; uint8_t v___x_2023_; 
v___x_2022_ = 126;
v___x_2023_ = lean_uint8_dec_eq(v___x_2014_, v___x_2022_);
if (v___x_2023_ == 0)
{
uint8_t v___x_2024_; uint8_t v___x_2025_; 
v___x_2024_ = 33;
v___x_2025_ = lean_uint8_dec_eq(v___x_2014_, v___x_2024_);
if (v___x_2025_ == 0)
{
uint8_t v___x_2026_; uint8_t v___x_2027_; 
v___x_2026_ = 36;
v___x_2027_ = lean_uint8_dec_eq(v___x_2014_, v___x_2026_);
if (v___x_2027_ == 0)
{
uint8_t v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = 38;
v___x_2029_ = lean_uint8_dec_eq(v___x_2014_, v___x_2028_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; uint8_t v___x_2031_; 
v___x_2030_ = 39;
v___x_2031_ = lean_uint8_dec_eq(v___x_2014_, v___x_2030_);
if (v___x_2031_ == 0)
{
uint8_t v___x_2032_; uint8_t v___x_2033_; 
v___x_2032_ = 40;
v___x_2033_ = lean_uint8_dec_eq(v___x_2014_, v___x_2032_);
if (v___x_2033_ == 0)
{
uint8_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2034_ = 41;
v___x_2035_ = lean_uint8_dec_eq(v___x_2014_, v___x_2034_);
if (v___x_2035_ == 0)
{
uint8_t v___x_2036_; uint8_t v___x_2037_; 
v___x_2036_ = 42;
v___x_2037_ = lean_uint8_dec_eq(v___x_2014_, v___x_2036_);
if (v___x_2037_ == 0)
{
uint8_t v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = 43;
v___x_2039_ = lean_uint8_dec_eq(v___x_2014_, v___x_2038_);
if (v___x_2039_ == 0)
{
uint8_t v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = 44;
v___x_2041_ = lean_uint8_dec_eq(v___x_2014_, v___x_2040_);
if (v___x_2041_ == 0)
{
uint8_t v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = 59;
v___x_2043_ = lean_uint8_dec_eq(v___x_2014_, v___x_2042_);
if (v___x_2043_ == 0)
{
uint8_t v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = 61;
v___x_2045_ = lean_uint8_dec_eq(v___x_2014_, v___x_2044_);
if (v___x_2045_ == 0)
{
uint8_t v___x_2046_; uint8_t v___x_2047_; 
v___x_2046_ = 58;
v___x_2047_ = lean_uint8_dec_eq(v___x_2014_, v___x_2046_);
if (v___x_2047_ == 0)
{
uint8_t v___x_2048_; uint8_t v___x_2049_; 
v___x_2048_ = 64;
v___x_2049_ = lean_uint8_dec_eq(v___x_2014_, v___x_2048_);
if (v___x_2049_ == 0)
{
uint8_t v___x_2050_; uint8_t v___x_2051_; 
v___x_2050_ = 37;
v___x_2051_ = lean_uint8_dec_eq(v___x_2014_, v___x_2050_);
if (v___x_2051_ == 0)
{
uint8_t v___x_2052_; uint8_t v___x_2053_; 
v___x_2052_ = 47;
v___x_2053_ = lean_uint8_dec_eq(v___x_2014_, v___x_2052_);
if (v___x_2053_ == 0)
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v_isAbsolute_1931_;
goto v___jp_2004_;
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2053_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2051_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2049_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2047_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2045_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2043_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2041_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2039_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2037_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2035_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2033_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2031_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2029_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2027_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2025_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2023_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2021_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2019_;
goto v___jp_2004_;
}
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2017_;
goto v___jp_2004_;
}
}
v___jp_2054_:
{
uint8_t v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = 65;
v___x_2056_ = lean_uint8_dec_le(v___x_2055_, v___x_2014_);
if (v___x_2056_ == 0)
{
goto v___jp_2015_;
}
else
{
uint8_t v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = 90;
v___x_2058_ = lean_uint8_dec_le(v___x_2014_, v___x_2057_);
if (v___x_2058_ == 0)
{
goto v___jp_2015_;
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2058_;
goto v___jp_2004_;
}
}
}
v___jp_2059_:
{
uint8_t v___x_2060_; uint8_t v___x_2061_; 
v___x_2060_ = 97;
v___x_2061_ = lean_uint8_dec_le(v___x_2060_, v___x_2014_);
if (v___x_2061_ == 0)
{
goto v___jp_2054_;
}
else
{
uint8_t v___x_2062_; uint8_t v___x_2063_; 
v___x_2062_ = 122;
v___x_2063_ = lean_uint8_dec_le(v___x_2014_, v___x_2062_);
if (v___x_2063_ == 0)
{
goto v___jp_2054_;
}
else
{
v_pos_2005_ = v_a_1920_;
v_array_2006_ = v_array_1929_;
v_idx_2007_ = v_idx_1930_;
v_res_2008_ = v___x_2063_;
goto v___jp_2004_;
}
}
}
}
v___jp_1921_:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
v___x_1923_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__1));
v___x_1924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___y_1922_);
lean_ctor_set(v___x_1924_, 1, v___x_1923_);
return v___x_1924_;
}
v___jp_1925_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1927_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__3));
v___x_1928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___y_1926_);
lean_ctor_set(v___x_1928_, 1, v___x_1927_);
return v___x_1928_;
}
v___jp_1934_:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v_segments_1933_);
lean_ctor_set(v___x_1938_, 1, v_totalLength_1936_);
v___x_1939_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_1917_, v___x_1938_, v___y_1937_);
if (lean_obj_tag(v___x_1939_) == 0)
{
lean_object* v_res_1940_; lean_object* v_pos_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1950_; 
v_res_1940_ = lean_ctor_get(v___x_1939_, 1);
v_pos_1941_ = lean_ctor_get(v___x_1939_, 0);
v_isSharedCheck_1950_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_1950_ == 0)
{
v___x_1943_ = v___x_1939_;
v_isShared_1944_ = v_isSharedCheck_1950_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_res_1940_);
lean_inc(v_pos_1941_);
lean_dec(v___x_1939_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1950_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v_fst_1945_; lean_object* v___x_1946_; lean_object* v___x_1948_; 
v_fst_1945_ = lean_ctor_get(v_res_1940_, 0);
lean_inc(v_fst_1945_);
lean_dec(v_res_1940_);
v___x_1946_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1946_, 0, v_fst_1945_);
lean_ctor_set_uint8(v___x_1946_, sizeof(void*)*1, v_isAbsolute_1935_);
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 1, v___x_1946_);
v___x_1948_ = v___x_1943_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v_pos_1941_);
lean_ctor_set(v_reuseFailAlloc_1949_, 1, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
return v___x_1948_;
}
}
}
else
{
lean_object* v_pos_1951_; lean_object* v_err_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1959_; 
v_pos_1951_ = lean_ctor_get(v___x_1939_, 0);
v_err_1952_ = lean_ctor_get(v___x_1939_, 1);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1954_ = v___x_1939_;
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_err_1952_);
lean_inc(v_pos_1951_);
lean_dec(v___x_1939_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v___x_1957_; 
if (v_isShared_1955_ == 0)
{
v___x_1957_ = v___x_1954_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v_pos_1951_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_err_1952_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
}
v___jp_1960_:
{
lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = lean_byte_array_size(v_array_1962_);
v___x_1965_ = lean_nat_dec_lt(v_idx_1963_, v___x_1964_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; 
lean_dec(v_idx_1963_);
lean_dec_ref(v_array_1962_);
v___x_1966_ = lean_box(0);
v___x_1967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1967_, 0, v_pos_1961_);
lean_ctor_set(v___x_1967_, 1, v___x_1966_);
return v___x_1967_;
}
else
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
lean_dec_ref(v_pos_1961_);
v___x_1968_ = lean_unsigned_to_nat(1u);
v___x_1969_ = lean_nat_add(v_idx_1963_, v___x_1968_);
lean_dec(v_idx_1963_);
v___x_1970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1970_, 0, v_array_1962_);
lean_ctor_set(v___x_1970_, 1, v___x_1969_);
v_isAbsolute_1935_ = v___x_1965_;
v_totalLength_1936_ = v___x_1968_;
v___y_1937_ = v___x_1970_;
goto v___jp_1934_;
}
}
v___jp_1971_:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1973_ = ((lean_object*)(l_Std_Http_URI_Parser_parsePath___closed__5));
v___x_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1974_, 0, v___y_1972_);
lean_ctor_set(v___x_1974_, 1, v___x_1973_);
return v___x_1974_;
}
v___jp_1975_:
{
if (v_allowEmpty_1919_ == 0)
{
v___y_1922_ = v_pos_1977_;
goto v___jp_1921_;
}
else
{
if (v_res_1978_ == 0)
{
if (v___y_1976_ == 0)
{
v___y_1972_ = v_pos_1977_;
goto v___jp_1971_;
}
else
{
v___y_1922_ = v_pos_1977_;
goto v___jp_1921_;
}
}
else
{
v___y_1972_ = v_pos_1977_;
goto v___jp_1971_;
}
}
}
v___jp_1979_:
{
if (v_res_1982_ == 0)
{
if (v_forceAbsolute_1918_ == 0)
{
v_isAbsolute_1935_ = v_isAbsolute_1931_;
v_totalLength_1936_ = v___x_1932_;
v___y_1937_ = v_pos_1981_;
goto v___jp_1934_;
}
else
{
lean_object* v_array_1983_; lean_object* v_idx_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
v_array_1983_ = lean_ctor_get(v_pos_1981_, 0);
v_idx_1984_ = lean_ctor_get(v_pos_1981_, 1);
v___x_1985_ = lean_byte_array_size(v_array_1983_);
v___x_1986_ = lean_nat_dec_lt(v_idx_1984_, v___x_1985_);
if (v___x_1986_ == 0)
{
v___y_1976_ = v___y_1980_;
v_pos_1977_ = v_pos_1981_;
v_res_1978_ = v_forceAbsolute_1918_;
goto v___jp_1975_;
}
else
{
v___y_1976_ = v___y_1980_;
v_pos_1977_ = v_pos_1981_;
v_res_1978_ = v_res_1982_;
goto v___jp_1975_;
}
}
}
else
{
lean_object* v_array_1987_; lean_object* v_idx_1988_; 
v_array_1987_ = lean_ctor_get(v_pos_1981_, 0);
lean_inc_ref(v_array_1987_);
v_idx_1988_ = lean_ctor_get(v_pos_1981_, 1);
lean_inc(v_idx_1988_);
v_pos_1961_ = v_pos_1981_;
v_array_1962_ = v_array_1987_;
v_idx_1963_ = v_idx_1988_;
goto v___jp_1960_;
}
}
v___jp_1989_:
{
lean_object* v_array_1993_; lean_object* v_idx_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; 
v_array_1993_ = lean_ctor_get(v___y_1991_, 0);
v_idx_1994_ = lean_ctor_get(v___y_1991_, 1);
v___x_1995_ = lean_byte_array_size(v_array_1993_);
v___x_1996_ = lean_nat_dec_lt(v_idx_1994_, v___x_1995_);
if (v___x_1996_ == 0)
{
v___y_1980_ = v___y_1990_;
v_pos_1981_ = v___y_1991_;
v_res_1982_ = v___y_1992_;
goto v___jp_1979_;
}
else
{
uint8_t v___x_1997_; uint8_t v___x_1998_; uint8_t v___x_1999_; 
v___x_1997_ = lean_byte_array_fget(v_array_1993_, v_idx_1994_);
v___x_1998_ = 47;
v___x_1999_ = lean_uint8_dec_eq(v___x_1997_, v___x_1998_);
if (v___x_1999_ == 0)
{
v___y_1980_ = v___y_1990_;
v_pos_1981_ = v___y_1991_;
v_res_1982_ = v___y_1992_;
goto v___jp_1979_;
}
else
{
lean_inc(v_idx_1994_);
lean_inc_ref(v_array_1993_);
v_pos_1961_ = v___y_1991_;
v_array_1962_ = v_array_1993_;
v_idx_1963_ = v_idx_1994_;
goto v___jp_1960_;
}
}
}
v___jp_2000_:
{
if (v_allowEmpty_1919_ == 0)
{
if (v_res_2003_ == 0)
{
if (v___y_2001_ == 0)
{
v___y_1926_ = v_pos_2002_;
goto v___jp_1925_;
}
else
{
v___y_1990_ = v___y_2001_;
v___y_1991_ = v_pos_2002_;
v___y_1992_ = v_res_2003_;
goto v___jp_1989_;
}
}
else
{
v___y_1926_ = v_pos_2002_;
goto v___jp_1925_;
}
}
else
{
v___y_1990_ = v___y_2001_;
v___y_1991_ = v_pos_2002_;
v___y_1992_ = v_isAbsolute_1931_;
goto v___jp_1989_;
}
}
v___jp_2004_:
{
lean_object* v___x_2009_; uint8_t v___x_2010_; 
v___x_2009_ = lean_byte_array_size(v_array_2006_);
lean_dec_ref(v_array_2006_);
v___x_2010_ = lean_nat_dec_lt(v_idx_2007_, v___x_2009_);
lean_dec(v_idx_2007_);
if (v___x_2010_ == 0)
{
uint8_t v___x_2011_; 
v___x_2011_ = 1;
v___y_2001_ = v_res_2008_;
v_pos_2002_ = v_pos_2005_;
v_res_2003_ = v___x_2011_;
goto v___jp_2000_;
}
else
{
v___y_2001_ = v_res_2008_;
v_pos_2002_ = v_pos_2005_;
v_res_2003_ = v_isAbsolute_1931_;
goto v___jp_2000_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parsePath___boxed(lean_object* v_config_2068_, lean_object* v_forceAbsolute_2069_, lean_object* v_allowEmpty_2070_, lean_object* v_a_2071_){
_start:
{
uint8_t v_forceAbsolute_boxed_2072_; uint8_t v_allowEmpty_boxed_2073_; lean_object* v_res_2074_; 
v_forceAbsolute_boxed_2072_ = lean_unbox(v_forceAbsolute_2069_);
v_allowEmpty_boxed_2073_ = lean_unbox(v_allowEmpty_2070_);
v_res_2074_ = l_Std_Http_URI_Parser_parsePath(v_config_2068_, v_forceAbsolute_boxed_2072_, v_allowEmpty_boxed_2073_, v_a_2071_);
lean_dec_ref(v_config_2068_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0(lean_object* v_config_2075_, lean_object* v_inst_2076_, lean_object* v_a_2077_, lean_object* v___y_2078_){
_start:
{
lean_object* v___x_2079_; 
v___x_2079_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___redArg(v_config_2075_, v_a_2077_, v___y_2078_);
return v___x_2079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0___boxed(lean_object* v_config_2080_, lean_object* v_inst_2081_, lean_object* v_a_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0(v_config_2080_, v_inst_2081_, v_a_2082_, v___y_2083_);
lean_dec_ref(v_config_2080_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0(lean_object* v_config_2085_, lean_object* v_inst_2086_, lean_object* v_a_2087_, lean_object* v___y_2088_){
_start:
{
lean_object* v___x_2089_; 
v___x_2089_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg(v_config_2085_, v_a_2087_, v___y_2088_);
return v___x_2089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___boxed(lean_object* v_config_2090_, lean_object* v_inst_2091_, lean_object* v_a_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v_res_2094_; 
v_res_2094_ = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0(v_config_2090_, v_inst_2091_, v_a_2092_, v___y_2093_);
lean_dec_ref(v_config_2090_);
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg(){
_start:
{
lean_object* v___x_2096_; 
v___x_2096_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0));
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg___boxed(lean_object* v___dummy_2097_){
_start:
{
lean_object* v_res_2098_; 
v_res_2098_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg();
return v_res_2098_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2099_; 
v___x_2099_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___redArg();
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0(lean_object* v_s_2100_){
_start:
{
lean_object* v___x_2101_; 
v___x_2101_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___boxed(lean_object* v_s_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0(v_s_2102_);
lean_dec_ref(v_s_2102_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg(){
_start:
{
lean_object* v___x_2105_; 
v___x_2105_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost_spec__0___redArg___closed__0));
return v___x_2105_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg___boxed(lean_object* v___dummy_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg();
return v_res_2107_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2108_; 
v___x_2108_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___redArg();
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2(lean_object* v_s_2109_){
_start:
{
lean_object* v___x_2110_; 
v___x_2110_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
return v___x_2110_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___boxed(lean_object* v_s_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2(v_s_2111_);
lean_dec_ref(v_s_2111_);
return v_res_2112_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0(uint8_t v_c_2113_){
_start:
{
uint8_t v___x_2165_; uint8_t v___x_2166_; 
v___x_2165_ = 48;
v___x_2166_ = lean_uint8_dec_le(v___x_2165_, v_c_2113_);
if (v___x_2166_ == 0)
{
goto v___jp_2160_;
}
else
{
uint8_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = 57;
v___x_2168_ = lean_uint8_dec_le(v_c_2113_, v___x_2167_);
if (v___x_2168_ == 0)
{
goto v___jp_2160_;
}
else
{
return v___x_2168_;
}
}
v___jp_2114_:
{
uint8_t v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = 45;
v___x_2116_ = lean_uint8_dec_eq(v_c_2113_, v___x_2115_);
if (v___x_2116_ == 0)
{
uint8_t v___x_2117_; uint8_t v___x_2118_; 
v___x_2117_ = 46;
v___x_2118_ = lean_uint8_dec_eq(v_c_2113_, v___x_2117_);
if (v___x_2118_ == 0)
{
uint8_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = 95;
v___x_2120_ = lean_uint8_dec_eq(v_c_2113_, v___x_2119_);
if (v___x_2120_ == 0)
{
uint8_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = 126;
v___x_2122_ = lean_uint8_dec_eq(v_c_2113_, v___x_2121_);
if (v___x_2122_ == 0)
{
uint8_t v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = 33;
v___x_2124_ = lean_uint8_dec_eq(v_c_2113_, v___x_2123_);
if (v___x_2124_ == 0)
{
uint8_t v___x_2125_; uint8_t v___x_2126_; 
v___x_2125_ = 36;
v___x_2126_ = lean_uint8_dec_eq(v_c_2113_, v___x_2125_);
if (v___x_2126_ == 0)
{
uint8_t v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = 38;
v___x_2128_ = lean_uint8_dec_eq(v_c_2113_, v___x_2127_);
if (v___x_2128_ == 0)
{
uint8_t v___x_2129_; uint8_t v___x_2130_; 
v___x_2129_ = 39;
v___x_2130_ = lean_uint8_dec_eq(v_c_2113_, v___x_2129_);
if (v___x_2130_ == 0)
{
uint8_t v___x_2131_; uint8_t v___x_2132_; 
v___x_2131_ = 40;
v___x_2132_ = lean_uint8_dec_eq(v_c_2113_, v___x_2131_);
if (v___x_2132_ == 0)
{
uint8_t v___x_2133_; uint8_t v___x_2134_; 
v___x_2133_ = 41;
v___x_2134_ = lean_uint8_dec_eq(v_c_2113_, v___x_2133_);
if (v___x_2134_ == 0)
{
uint8_t v___x_2135_; uint8_t v___x_2136_; 
v___x_2135_ = 42;
v___x_2136_ = lean_uint8_dec_eq(v_c_2113_, v___x_2135_);
if (v___x_2136_ == 0)
{
uint8_t v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = 43;
v___x_2138_ = lean_uint8_dec_eq(v_c_2113_, v___x_2137_);
if (v___x_2138_ == 0)
{
uint8_t v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = 44;
v___x_2140_ = lean_uint8_dec_eq(v_c_2113_, v___x_2139_);
if (v___x_2140_ == 0)
{
uint8_t v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = 59;
v___x_2142_ = lean_uint8_dec_eq(v_c_2113_, v___x_2141_);
if (v___x_2142_ == 0)
{
uint8_t v___x_2143_; uint8_t v___x_2144_; 
v___x_2143_ = 61;
v___x_2144_ = lean_uint8_dec_eq(v_c_2113_, v___x_2143_);
if (v___x_2144_ == 0)
{
uint8_t v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = 58;
v___x_2146_ = lean_uint8_dec_eq(v_c_2113_, v___x_2145_);
if (v___x_2146_ == 0)
{
uint8_t v___x_2147_; uint8_t v___x_2148_; 
v___x_2147_ = 64;
v___x_2148_ = lean_uint8_dec_eq(v_c_2113_, v___x_2147_);
if (v___x_2148_ == 0)
{
uint8_t v___x_2149_; uint8_t v___x_2150_; 
v___x_2149_ = 47;
v___x_2150_ = lean_uint8_dec_eq(v_c_2113_, v___x_2149_);
if (v___x_2150_ == 0)
{
uint8_t v___x_2151_; uint8_t v___x_2152_; 
v___x_2151_ = 63;
v___x_2152_ = lean_uint8_dec_eq(v_c_2113_, v___x_2151_);
if (v___x_2152_ == 0)
{
uint8_t v___x_2153_; uint8_t v___x_2154_; 
v___x_2153_ = 37;
v___x_2154_ = lean_uint8_dec_eq(v_c_2113_, v___x_2153_);
return v___x_2154_;
}
else
{
return v___x_2152_;
}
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
v___jp_2155_:
{
uint8_t v___x_2156_; uint8_t v___x_2157_; 
v___x_2156_ = 65;
v___x_2157_ = lean_uint8_dec_le(v___x_2156_, v_c_2113_);
if (v___x_2157_ == 0)
{
goto v___jp_2114_;
}
else
{
uint8_t v___x_2158_; uint8_t v___x_2159_; 
v___x_2158_ = 90;
v___x_2159_ = lean_uint8_dec_le(v_c_2113_, v___x_2158_);
if (v___x_2159_ == 0)
{
goto v___jp_2114_;
}
else
{
return v___x_2159_;
}
}
}
v___jp_2160_:
{
uint8_t v___x_2161_; uint8_t v___x_2162_; 
v___x_2161_ = 97;
v___x_2162_ = lean_uint8_dec_le(v___x_2161_, v_c_2113_);
if (v___x_2162_ == 0)
{
goto v___jp_2155_;
}
else
{
uint8_t v___x_2163_; uint8_t v___x_2164_; 
v___x_2163_ = 122;
v___x_2164_ = lean_uint8_dec_le(v_c_2113_, v___x_2163_);
if (v___x_2164_ == 0)
{
goto v___jp_2155_;
}
else
{
return v___x_2164_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0___boxed(lean_object* v_c_2169_){
_start:
{
uint8_t v_c_boxed_2170_; uint8_t v_res_2171_; lean_object* v_r_2172_; 
v_c_boxed_2170_ = lean_unbox(v_c_2169_);
v_res_2171_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___lam__0(v_c_boxed_2170_);
v_r_2172_ = lean_box(v_res_2171_);
return v_r_2172_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(lean_object* v___x_2173_, lean_object* v___x_2174_, lean_object* v_a_2175_, lean_object* v_b_2176_){
_start:
{
lean_object* v_it_2178_; 
if (lean_obj_tag(v_a_2175_) == 0)
{
lean_object* v_currPos_2182_; lean_object* v_searcher_2183_; lean_object* v___x_2185_; uint8_t v_isShared_2186_; uint8_t v_isSharedCheck_2209_; 
v_currPos_2182_ = lean_ctor_get(v_a_2175_, 0);
v_searcher_2183_ = lean_ctor_get(v_a_2175_, 1);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_a_2175_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2185_ = v_a_2175_;
v_isShared_2186_ = v_isSharedCheck_2209_;
goto v_resetjp_2184_;
}
else
{
lean_inc(v_searcher_2183_);
lean_inc(v_currPos_2182_);
lean_dec(v_a_2175_);
v___x_2185_ = lean_box(0);
v_isShared_2186_ = v_isSharedCheck_2209_;
goto v_resetjp_2184_;
}
v_resetjp_2184_:
{
lean_object* v_str_2187_; lean_object* v_startInclusive_2188_; lean_object* v_endExclusive_2189_; lean_object* v___x_2190_; uint8_t v_decide_2191_; 
v_str_2187_ = lean_ctor_get(v___x_2173_, 0);
v_startInclusive_2188_ = lean_ctor_get(v___x_2173_, 1);
v_endExclusive_2189_ = lean_ctor_get(v___x_2173_, 2);
v___x_2190_ = lean_nat_sub(v_endExclusive_2189_, v_startInclusive_2188_);
v_decide_2191_ = lean_nat_dec_eq(v_searcher_2183_, v___x_2190_);
lean_dec(v___x_2190_);
if (v_decide_2191_ == 0)
{
uint32_t v___x_2192_; lean_object* v___x_2193_; uint32_t v___x_2194_; uint8_t v___x_2195_; 
v___x_2192_ = 38;
v___x_2193_ = lean_nat_add(v_startInclusive_2188_, v_searcher_2183_);
v___x_2194_ = lean_string_utf8_get_fast(v_str_2187_, v___x_2193_);
v___x_2195_ = lean_uint32_dec_eq(v___x_2194_, v___x_2192_);
if (v___x_2195_ == 0)
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2199_; 
lean_dec(v_searcher_2183_);
v___x_2196_ = lean_string_utf8_next_fast(v_str_2187_, v___x_2193_);
lean_dec(v___x_2193_);
v___x_2197_ = lean_nat_sub(v___x_2196_, v_startInclusive_2188_);
if (v_isShared_2186_ == 0)
{
lean_ctor_set(v___x_2185_, 1, v___x_2197_);
v___x_2199_ = v___x_2185_;
goto v_reusejp_2198_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v_currPos_2182_);
lean_ctor_set(v_reuseFailAlloc_2201_, 1, v___x_2197_);
v___x_2199_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2198_;
}
v_reusejp_2198_:
{
v_a_2175_ = v___x_2199_;
goto _start;
}
}
else
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v_nextIt_2206_; 
lean_dec(v_currPos_2182_);
v___x_2202_ = lean_string_utf8_next_fast(v_str_2187_, v___x_2193_);
v___x_2203_ = lean_nat_sub(v___x_2202_, v___x_2193_);
lean_dec(v___x_2193_);
v___x_2204_ = lean_nat_add(v_searcher_2183_, v___x_2203_);
lean_dec(v___x_2203_);
lean_dec(v_searcher_2183_);
lean_inc(v___x_2204_);
if (v_isShared_2186_ == 0)
{
lean_ctor_set(v___x_2185_, 1, v___x_2204_);
lean_ctor_set(v___x_2185_, 0, v___x_2204_);
v_nextIt_2206_ = v___x_2185_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v___x_2204_);
lean_ctor_set(v_reuseFailAlloc_2207_, 1, v___x_2204_);
v_nextIt_2206_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
v_it_2178_ = v_nextIt_2206_;
goto v___jp_2177_;
}
}
}
else
{
lean_object* v___x_2208_; 
lean_del_object(v___x_2185_);
lean_dec(v_searcher_2183_);
lean_dec(v_currPos_2182_);
v___x_2208_ = lean_box(1);
v_it_2178_ = v___x_2208_;
goto v___jp_2177_;
}
}
}
else
{
return v_b_2176_;
}
v___jp_2177_:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = lean_unsigned_to_nat(1u);
v___x_2180_ = lean_nat_add(v_b_2176_, v___x_2179_);
lean_dec(v_b_2176_);
v_a_2175_ = v_it_2178_;
v_b_2176_ = v___x_2180_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg___boxed(lean_object* v___x_2210_, lean_object* v___x_2211_, lean_object* v_a_2212_, lean_object* v_b_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2210_, v___x_2211_, v_a_2212_, v_b_2213_);
lean_dec(v___x_2211_);
lean_dec_ref(v___x_2210_);
return v_res_2214_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(lean_object* v___x_2215_, lean_object* v___x_2216_, lean_object* v___x_2217_, lean_object* v_a_2218_, lean_object* v_b_2219_){
_start:
{
lean_object* v_it_2221_; 
if (lean_obj_tag(v_a_2218_) == 0)
{
lean_object* v_currPos_2225_; lean_object* v_searcher_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2252_; 
v_currPos_2225_ = lean_ctor_get(v_a_2218_, 0);
v_searcher_2226_ = lean_ctor_get(v_a_2218_, 1);
v_isSharedCheck_2252_ = !lean_is_exclusive(v_a_2218_);
if (v_isSharedCheck_2252_ == 0)
{
v___x_2228_ = v_a_2218_;
v_isShared_2229_ = v_isSharedCheck_2252_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_searcher_2226_);
lean_inc(v_currPos_2225_);
lean_dec(v_a_2218_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2252_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v_str_2230_; lean_object* v_startInclusive_2231_; lean_object* v_endExclusive_2232_; lean_object* v___x_2233_; uint8_t v_decide_2234_; 
v_str_2230_ = lean_ctor_get(v___x_2216_, 0);
v_startInclusive_2231_ = lean_ctor_get(v___x_2216_, 1);
v_endExclusive_2232_ = lean_ctor_get(v___x_2216_, 2);
v___x_2233_ = lean_nat_sub(v_endExclusive_2232_, v_startInclusive_2231_);
v_decide_2234_ = lean_nat_dec_eq(v_searcher_2226_, v___x_2233_);
lean_dec(v___x_2233_);
if (v_decide_2234_ == 0)
{
lean_object* v___x_2235_; uint32_t v___x_2236_; uint32_t v___x_2237_; uint8_t v___x_2238_; 
v___x_2235_ = lean_nat_add(v_startInclusive_2231_, v_searcher_2226_);
v___x_2236_ = lean_string_utf8_get_fast(v_str_2230_, v___x_2235_);
v___x_2237_ = 38;
v___x_2238_ = lean_uint32_dec_eq(v___x_2236_, v___x_2237_);
if (v___x_2238_ == 0)
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2242_; 
lean_dec(v_searcher_2226_);
v___x_2239_ = lean_string_utf8_next_fast(v_str_2230_, v___x_2235_);
lean_dec(v___x_2235_);
v___x_2240_ = lean_nat_sub(v___x_2239_, v_startInclusive_2231_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v___x_2240_);
v___x_2242_ = v___x_2228_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_currPos_2225_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v___x_2240_);
v___x_2242_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
lean_object* v___x_2243_; 
v___x_2243_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2216_, v___x_2217_, v___x_2242_, v_b_2219_);
return v___x_2243_;
}
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v_nextIt_2249_; 
lean_dec(v_currPos_2225_);
v___x_2245_ = lean_string_utf8_next_fast(v_str_2230_, v___x_2235_);
v___x_2246_ = lean_nat_sub(v___x_2245_, v___x_2235_);
lean_dec(v___x_2235_);
v___x_2247_ = lean_nat_add(v_searcher_2226_, v___x_2246_);
lean_dec(v___x_2246_);
lean_dec(v_searcher_2226_);
lean_inc(v___x_2247_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v___x_2247_);
lean_ctor_set(v___x_2228_, 0, v___x_2247_);
v_nextIt_2249_ = v___x_2228_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v___x_2247_);
lean_ctor_set(v_reuseFailAlloc_2250_, 1, v___x_2247_);
v_nextIt_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
v_it_2221_ = v_nextIt_2249_;
goto v___jp_2220_;
}
}
}
else
{
lean_object* v___x_2251_; 
lean_del_object(v___x_2228_);
lean_dec(v_searcher_2226_);
lean_dec(v_currPos_2225_);
v___x_2251_ = lean_box(1);
v_it_2221_ = v___x_2251_;
goto v___jp_2220_;
}
}
}
else
{
return v_b_2219_;
}
v___jp_2220_:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2222_ = lean_unsigned_to_nat(1u);
v___x_2223_ = lean_nat_add(v_b_2219_, v___x_2222_);
lean_dec(v_b_2219_);
v___x_2224_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2216_, v___x_2217_, v_it_2221_, v___x_2223_);
return v___x_2224_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg___boxed(lean_object* v___x_2253_, lean_object* v___x_2254_, lean_object* v___x_2255_, lean_object* v_a_2256_, lean_object* v_b_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2253_, v___x_2254_, v___x_2255_, v_a_2256_, v_b_2257_);
lean_dec(v___x_2255_);
lean_dec_ref(v___x_2254_);
lean_dec_ref(v___x_2253_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(lean_object* v_out_2259_, lean_object* v_a_2260_, lean_object* v_b_2261_){
_start:
{
if (lean_obj_tag(v_a_2260_) == 0)
{
lean_object* v_currPos_2262_; lean_object* v_searcher_2263_; lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2302_; 
v_currPos_2262_ = lean_ctor_get(v_a_2260_, 0);
v_searcher_2263_ = lean_ctor_get(v_a_2260_, 1);
v_isSharedCheck_2302_ = !lean_is_exclusive(v_a_2260_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2265_ = v_a_2260_;
v_isShared_2266_ = v_isSharedCheck_2302_;
goto v_resetjp_2264_;
}
else
{
lean_inc(v_searcher_2263_);
lean_inc(v_currPos_2262_);
lean_dec(v_a_2260_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2302_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v_str_2267_; lean_object* v_startInclusive_2268_; lean_object* v_endExclusive_2269_; lean_object* v_it_2271_; lean_object* v_startInclusive_2272_; lean_object* v_endExclusive_2273_; lean_object* v___x_2280_; uint8_t v_decide_2281_; 
v_str_2267_ = lean_ctor_get(v_out_2259_, 0);
v_startInclusive_2268_ = lean_ctor_get(v_out_2259_, 1);
v_endExclusive_2269_ = lean_ctor_get(v_out_2259_, 2);
v___x_2280_ = lean_nat_sub(v_endExclusive_2269_, v_startInclusive_2268_);
v_decide_2281_ = lean_nat_dec_eq(v_searcher_2263_, v___x_2280_);
if (v_decide_2281_ == 0)
{
uint32_t v___x_2282_; lean_object* v___x_2283_; uint32_t v___x_2284_; uint8_t v___x_2285_; 
lean_dec(v___x_2280_);
v___x_2282_ = 61;
v___x_2283_ = lean_nat_add(v_startInclusive_2268_, v_searcher_2263_);
v___x_2284_ = lean_string_utf8_get_fast(v_str_2267_, v___x_2283_);
v___x_2285_ = lean_uint32_dec_eq(v___x_2284_, v___x_2282_);
if (v___x_2285_ == 0)
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2289_; 
lean_dec(v_searcher_2263_);
v___x_2286_ = lean_string_utf8_next_fast(v_str_2267_, v___x_2283_);
lean_dec(v___x_2283_);
v___x_2287_ = lean_nat_sub(v___x_2286_, v_startInclusive_2268_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 1, v___x_2287_);
v___x_2289_ = v___x_2265_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_currPos_2262_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v___x_2287_);
v___x_2289_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
v_a_2260_ = v___x_2289_;
goto _start;
}
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v_slice_2295_; lean_object* v_nextIt_2297_; 
v___x_2292_ = lean_string_utf8_next_fast(v_str_2267_, v___x_2283_);
v___x_2293_ = lean_nat_sub(v___x_2292_, v___x_2283_);
lean_dec(v___x_2283_);
v___x_2294_ = lean_nat_add(v_searcher_2263_, v___x_2293_);
lean_dec(v___x_2293_);
v_slice_2295_ = l_String_Slice_subslice_x21(v_out_2259_, v_currPos_2262_, v_searcher_2263_);
lean_inc(v___x_2294_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 1, v___x_2294_);
lean_ctor_set(v___x_2265_, 0, v___x_2294_);
v_nextIt_2297_ = v___x_2265_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v___x_2294_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v___x_2294_);
v_nextIt_2297_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
lean_object* v_startInclusive_2298_; lean_object* v_endExclusive_2299_; 
v_startInclusive_2298_ = lean_ctor_get(v_slice_2295_, 0);
lean_inc(v_startInclusive_2298_);
v_endExclusive_2299_ = lean_ctor_get(v_slice_2295_, 1);
lean_inc(v_endExclusive_2299_);
lean_dec_ref(v_slice_2295_);
v_it_2271_ = v_nextIt_2297_;
v_startInclusive_2272_ = v_startInclusive_2298_;
v_endExclusive_2273_ = v_endExclusive_2299_;
goto v___jp_2270_;
}
}
}
else
{
lean_object* v___x_2301_; 
lean_del_object(v___x_2265_);
lean_dec(v_searcher_2263_);
v___x_2301_ = lean_box(1);
v_it_2271_ = v___x_2301_;
v_startInclusive_2272_ = v_currPos_2262_;
v_endExclusive_2273_ = v___x_2280_;
goto v___jp_2270_;
}
v___jp_2270_:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2274_ = lean_nat_add(v_startInclusive_2268_, v_startInclusive_2272_);
lean_dec(v_startInclusive_2272_);
v___x_2275_ = lean_nat_add(v_startInclusive_2268_, v_endExclusive_2273_);
lean_dec(v_endExclusive_2273_);
lean_inc_ref(v_str_2267_);
v___x_2276_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2276_, 0, v_str_2267_);
lean_ctor_set(v___x_2276_, 1, v___x_2274_);
lean_ctor_set(v___x_2276_, 2, v___x_2275_);
v___x_2277_ = l_String_Slice_toString(v___x_2276_);
lean_dec_ref_known(v___x_2276_, 3);
v___x_2278_ = lean_array_push(v_b_2261_, v___x_2277_);
v_a_2260_ = v_it_2271_;
v_b_2261_ = v___x_2278_;
goto _start;
}
}
}
else
{
return v_b_2261_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg___boxed(lean_object* v_out_2303_, lean_object* v_a_2304_, lean_object* v_b_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v_out_2303_, v_a_2304_, v_b_2305_);
lean_dec_ref(v_out_2303_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(lean_object* v___x_2310_, lean_object* v___x_2311_, lean_object* v___x_2312_, lean_object* v_a_2313_, lean_object* v_b_2314_){
_start:
{
lean_object* v_it_2316_; lean_object* v_startInclusive_2317_; lean_object* v_endExclusive_2318_; 
if (lean_obj_tag(v_a_2313_) == 0)
{
lean_object* v_currPos_2343_; lean_object* v_searcher_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2373_; 
v_currPos_2343_ = lean_ctor_get(v_a_2313_, 0);
v_searcher_2344_ = lean_ctor_get(v_a_2313_, 1);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_a_2313_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2346_ = v_a_2313_;
v_isShared_2347_ = v_isSharedCheck_2373_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_searcher_2344_);
lean_inc(v_currPos_2343_);
lean_dec(v_a_2313_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2373_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v_str_2348_; lean_object* v_startInclusive_2349_; lean_object* v_endExclusive_2350_; lean_object* v___x_2351_; uint8_t v_decide_2352_; 
v_str_2348_ = lean_ctor_get(v___x_2311_, 0);
v_startInclusive_2349_ = lean_ctor_get(v___x_2311_, 1);
v_endExclusive_2350_ = lean_ctor_get(v___x_2311_, 2);
v___x_2351_ = lean_nat_sub(v_endExclusive_2350_, v_startInclusive_2349_);
v_decide_2352_ = lean_nat_dec_eq(v_searcher_2344_, v___x_2351_);
lean_dec(v___x_2351_);
if (v_decide_2352_ == 0)
{
uint32_t v___x_2353_; lean_object* v___x_2354_; uint32_t v___x_2355_; uint8_t v___x_2356_; 
v___x_2353_ = 38;
v___x_2354_ = lean_nat_add(v_startInclusive_2349_, v_searcher_2344_);
v___x_2355_ = lean_string_utf8_get_fast(v_str_2348_, v___x_2354_);
v___x_2356_ = lean_uint32_dec_eq(v___x_2355_, v___x_2353_);
if (v___x_2356_ == 0)
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2360_; 
lean_dec(v_searcher_2344_);
v___x_2357_ = lean_string_utf8_next_fast(v_str_2348_, v___x_2354_);
lean_dec(v___x_2354_);
v___x_2358_ = lean_nat_sub(v___x_2357_, v_startInclusive_2349_);
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 1, v___x_2358_);
v___x_2360_ = v___x_2346_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v_currPos_2343_);
lean_ctor_set(v_reuseFailAlloc_2362_, 1, v___x_2358_);
v___x_2360_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
v_a_2313_ = v___x_2360_;
goto _start;
}
}
else
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v_slice_2366_; lean_object* v_nextIt_2368_; 
v___x_2363_ = lean_string_utf8_next_fast(v_str_2348_, v___x_2354_);
v___x_2364_ = lean_nat_sub(v___x_2363_, v___x_2354_);
lean_dec(v___x_2354_);
v___x_2365_ = lean_nat_add(v_searcher_2344_, v___x_2364_);
lean_dec(v___x_2364_);
v_slice_2366_ = l_String_Slice_subslice_x21(v___x_2311_, v_currPos_2343_, v_searcher_2344_);
lean_inc(v___x_2365_);
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 1, v___x_2365_);
lean_ctor_set(v___x_2346_, 0, v___x_2365_);
v_nextIt_2368_ = v___x_2346_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2365_);
lean_ctor_set(v_reuseFailAlloc_2371_, 1, v___x_2365_);
v_nextIt_2368_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
lean_object* v_startInclusive_2369_; lean_object* v_endExclusive_2370_; 
v_startInclusive_2369_ = lean_ctor_get(v_slice_2366_, 0);
lean_inc(v_startInclusive_2369_);
v_endExclusive_2370_ = lean_ctor_get(v_slice_2366_, 1);
lean_inc(v_endExclusive_2370_);
lean_dec_ref(v_slice_2366_);
v_it_2316_ = v_nextIt_2368_;
v_startInclusive_2317_ = v_startInclusive_2369_;
v_endExclusive_2318_ = v_endExclusive_2370_;
goto v___jp_2315_;
}
}
}
else
{
lean_object* v___x_2372_; 
lean_del_object(v___x_2346_);
lean_dec(v_searcher_2344_);
v___x_2372_ = lean_box(1);
lean_inc(v___x_2312_);
v_it_2316_ = v___x_2372_;
v_startInclusive_2317_ = v_currPos_2343_;
v_endExclusive_2318_ = v___x_2312_;
goto v___jp_2315_;
}
}
}
else
{
lean_object* v___x_2374_; 
lean_dec(v___x_2312_);
lean_dec_ref(v___x_2310_);
v___x_2374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2374_, 0, v_b_2314_);
return v___x_2374_;
}
v___jp_2315_:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
lean_inc_ref(v___x_2310_);
v___x_2319_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2310_);
lean_ctor_set(v___x_2319_, 1, v_startInclusive_2317_);
lean_ctor_set(v___x_2319_, 2, v_endExclusive_2318_);
v___x_2320_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
v___x_2321_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0));
v___x_2322_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v___x_2319_, v___x_2320_, v___x_2321_);
lean_dec_ref_known(v___x_2319_, 3);
v___x_2323_ = lean_array_to_list(v___x_2322_);
if (lean_obj_tag(v___x_2323_) == 0)
{
v_a_2313_ = v_it_2316_;
goto _start;
}
else
{
lean_object* v_tail_2325_; 
v_tail_2325_ = lean_ctor_get(v___x_2323_, 1);
if (lean_obj_tag(v_tail_2325_) == 0)
{
lean_object* v_head_2326_; lean_object* v___x_2327_; 
v_head_2326_ = lean_ctor_get(v___x_2323_, 0);
lean_inc(v_head_2326_);
lean_dec_ref_known(v___x_2323_, 2);
v___x_2327_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2326_);
if (lean_obj_tag(v___x_2327_) == 0)
{
lean_object* v___x_2328_; 
lean_dec(v_it_2316_);
lean_dec_ref(v_b_2314_);
lean_dec(v___x_2312_);
lean_dec_ref(v___x_2310_);
v___x_2328_ = lean_box(0);
return v___x_2328_;
}
else
{
lean_object* v_val_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v_val_2329_ = lean_ctor_get(v___x_2327_, 0);
lean_inc(v_val_2329_);
lean_dec_ref_known(v___x_2327_, 1);
v___x_2330_ = lean_box(0);
v___x_2331_ = l_Std_Http_URI_Query_insertEncoded(v_b_2314_, v_val_2329_, v___x_2330_);
v_a_2313_ = v_it_2316_;
v_b_2314_ = v___x_2331_;
goto _start;
}
}
else
{
lean_object* v_head_2333_; lean_object* v___x_2334_; 
lean_inc(v_tail_2325_);
v_head_2333_ = lean_ctor_get(v___x_2323_, 0);
lean_inc(v_head_2333_);
lean_dec_ref_known(v___x_2323_, 2);
v___x_2334_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2333_);
if (lean_obj_tag(v___x_2334_) == 0)
{
lean_object* v___x_2335_; 
lean_dec(v_tail_2325_);
lean_dec(v_it_2316_);
lean_dec_ref(v_b_2314_);
lean_dec(v___x_2312_);
lean_dec_ref(v___x_2310_);
v___x_2335_ = lean_box(0);
return v___x_2335_;
}
else
{
lean_object* v_val_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; 
v_val_2336_ = lean_ctor_get(v___x_2334_, 0);
lean_inc(v_val_2336_);
lean_dec_ref_known(v___x_2334_, 1);
v___x_2337_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1));
v___x_2338_ = l_String_intercalate(v___x_2337_, v_tail_2325_);
v___x_2339_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v___x_2338_);
if (lean_obj_tag(v___x_2339_) == 0)
{
lean_object* v___x_2340_; 
lean_dec(v_val_2336_);
lean_dec(v_it_2316_);
lean_dec_ref(v_b_2314_);
lean_dec(v___x_2312_);
lean_dec_ref(v___x_2310_);
v___x_2340_ = lean_box(0);
return v___x_2340_;
}
else
{
lean_object* v___x_2341_; 
v___x_2341_ = l_Std_Http_URI_Query_insertEncoded(v_b_2314_, v_val_2336_, v___x_2339_);
v_a_2313_ = v_it_2316_;
v_b_2314_ = v___x_2341_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___boxed(lean_object* v___x_2375_, lean_object* v___x_2376_, lean_object* v___x_2377_, lean_object* v_a_2378_, lean_object* v_b_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2375_, v___x_2376_, v___x_2377_, v_a_2378_, v_b_2379_);
lean_dec_ref(v___x_2376_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(lean_object* v___x_2381_, lean_object* v___x_2382_, lean_object* v___x_2383_, lean_object* v_a_2384_, lean_object* v_b_2385_){
_start:
{
lean_object* v_it_2387_; lean_object* v_startInclusive_2388_; lean_object* v_endExclusive_2389_; 
if (lean_obj_tag(v_a_2384_) == 0)
{
lean_object* v_currPos_2414_; lean_object* v_searcher_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2444_; 
v_currPos_2414_ = lean_ctor_get(v_a_2384_, 0);
v_searcher_2415_ = lean_ctor_get(v_a_2384_, 1);
v_isSharedCheck_2444_ = !lean_is_exclusive(v_a_2384_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2417_ = v_a_2384_;
v_isShared_2418_ = v_isSharedCheck_2444_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_searcher_2415_);
lean_inc(v_currPos_2414_);
lean_dec(v_a_2384_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2444_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v_str_2419_; lean_object* v_startInclusive_2420_; lean_object* v_endExclusive_2421_; lean_object* v___x_2422_; uint8_t v_decide_2423_; 
v_str_2419_ = lean_ctor_get(v___x_2382_, 0);
v_startInclusive_2420_ = lean_ctor_get(v___x_2382_, 1);
v_endExclusive_2421_ = lean_ctor_get(v___x_2382_, 2);
v___x_2422_ = lean_nat_sub(v_endExclusive_2421_, v_startInclusive_2420_);
v_decide_2423_ = lean_nat_dec_eq(v_searcher_2415_, v___x_2422_);
lean_dec(v___x_2422_);
if (v_decide_2423_ == 0)
{
lean_object* v___x_2424_; uint32_t v___x_2425_; uint32_t v___x_2426_; uint8_t v___x_2427_; 
v___x_2424_ = lean_nat_add(v_startInclusive_2420_, v_searcher_2415_);
v___x_2425_ = lean_string_utf8_get_fast(v_str_2419_, v___x_2424_);
v___x_2426_ = 38;
v___x_2427_ = lean_uint32_dec_eq(v___x_2425_, v___x_2426_);
if (v___x_2427_ == 0)
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2431_; 
lean_dec(v_searcher_2415_);
v___x_2428_ = lean_string_utf8_next_fast(v_str_2419_, v___x_2424_);
lean_dec(v___x_2424_);
v___x_2429_ = lean_nat_sub(v___x_2428_, v_startInclusive_2420_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 1, v___x_2429_);
v___x_2431_ = v___x_2417_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_currPos_2414_);
lean_ctor_set(v_reuseFailAlloc_2433_, 1, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
lean_object* v___x_2432_; 
v___x_2432_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2381_, v___x_2382_, v___x_2383_, v___x_2431_, v_b_2385_);
return v___x_2432_;
}
}
else
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v_slice_2437_; lean_object* v_nextIt_2439_; 
v___x_2434_ = lean_string_utf8_next_fast(v_str_2419_, v___x_2424_);
v___x_2435_ = lean_nat_sub(v___x_2434_, v___x_2424_);
lean_dec(v___x_2424_);
v___x_2436_ = lean_nat_add(v_searcher_2415_, v___x_2435_);
lean_dec(v___x_2435_);
v_slice_2437_ = l_String_Slice_subslice_x21(v___x_2382_, v_currPos_2414_, v_searcher_2415_);
lean_inc(v___x_2436_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 1, v___x_2436_);
lean_ctor_set(v___x_2417_, 0, v___x_2436_);
v_nextIt_2439_ = v___x_2417_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2442_; 
v_reuseFailAlloc_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2442_, 0, v___x_2436_);
lean_ctor_set(v_reuseFailAlloc_2442_, 1, v___x_2436_);
v_nextIt_2439_ = v_reuseFailAlloc_2442_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
lean_object* v_startInclusive_2440_; lean_object* v_endExclusive_2441_; 
v_startInclusive_2440_ = lean_ctor_get(v_slice_2437_, 0);
lean_inc(v_startInclusive_2440_);
v_endExclusive_2441_ = lean_ctor_get(v_slice_2437_, 1);
lean_inc(v_endExclusive_2441_);
lean_dec_ref(v_slice_2437_);
v_it_2387_ = v_nextIt_2439_;
v_startInclusive_2388_ = v_startInclusive_2440_;
v_endExclusive_2389_ = v_endExclusive_2441_;
goto v___jp_2386_;
}
}
}
else
{
lean_object* v___x_2443_; 
lean_del_object(v___x_2417_);
lean_dec(v_searcher_2415_);
v___x_2443_ = lean_box(1);
lean_inc(v___x_2383_);
v_it_2387_ = v___x_2443_;
v_startInclusive_2388_ = v_currPos_2414_;
v_endExclusive_2389_ = v___x_2383_;
goto v___jp_2386_;
}
}
}
else
{
lean_object* v___x_2445_; 
lean_dec(v___x_2383_);
lean_dec_ref(v___x_2381_);
v___x_2445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2445_, 0, v_b_2385_);
return v___x_2445_;
}
v___jp_2386_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
lean_inc_ref(v___x_2381_);
v___x_2390_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2381_);
lean_ctor_set(v___x_2390_, 1, v_startInclusive_2388_);
lean_ctor_set(v___x_2390_, 2, v_endExclusive_2389_);
v___x_2391_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__2___closed__0);
v___x_2392_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__0));
v___x_2393_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v___x_2390_, v___x_2391_, v___x_2392_);
lean_dec_ref_known(v___x_2390_, 3);
v___x_2394_ = lean_array_to_list(v___x_2393_);
if (lean_obj_tag(v___x_2394_) == 0)
{
lean_object* v___x_2395_; 
v___x_2395_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2381_, v___x_2382_, v___x_2383_, v_it_2387_, v_b_2385_);
return v___x_2395_;
}
else
{
lean_object* v_tail_2396_; 
v_tail_2396_ = lean_ctor_get(v___x_2394_, 1);
if (lean_obj_tag(v_tail_2396_) == 0)
{
lean_object* v_head_2397_; lean_object* v___x_2398_; 
v_head_2397_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_head_2397_);
lean_dec_ref_known(v___x_2394_, 2);
v___x_2398_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2397_);
if (lean_obj_tag(v___x_2398_) == 0)
{
lean_object* v___x_2399_; 
lean_dec(v_it_2387_);
lean_dec_ref(v_b_2385_);
lean_dec(v___x_2383_);
lean_dec_ref(v___x_2381_);
v___x_2399_ = lean_box(0);
return v___x_2399_;
}
else
{
lean_object* v_val_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v_val_2400_ = lean_ctor_get(v___x_2398_, 0);
lean_inc(v_val_2400_);
lean_dec_ref_known(v___x_2398_, 1);
v___x_2401_ = lean_box(0);
v___x_2402_ = l_Std_Http_URI_Query_insertEncoded(v_b_2385_, v_val_2400_, v___x_2401_);
v___x_2403_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2381_, v___x_2382_, v___x_2383_, v_it_2387_, v___x_2402_);
return v___x_2403_;
}
}
else
{
lean_object* v_head_2404_; lean_object* v___x_2405_; 
lean_inc(v_tail_2396_);
v_head_2404_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_head_2404_);
lean_dec_ref_known(v___x_2394_, 2);
v___x_2405_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v_head_2404_);
if (lean_obj_tag(v___x_2405_) == 0)
{
lean_object* v___x_2406_; 
lean_dec(v_tail_2396_);
lean_dec(v_it_2387_);
lean_dec_ref(v_b_2385_);
lean_dec(v___x_2383_);
lean_dec_ref(v___x_2381_);
v___x_2406_ = lean_box(0);
return v___x_2406_;
}
else
{
lean_object* v_val_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v_val_2407_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_val_2407_);
lean_dec_ref_known(v___x_2405_, 1);
v___x_2408_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg___closed__1));
v___x_2409_ = l_String_intercalate(v___x_2408_, v_tail_2396_);
v___x_2410_ = l_Std_Http_URI_EncodedQueryParam_fromString_x3f(v___x_2409_);
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_object* v___x_2411_; 
lean_dec(v_val_2407_);
lean_dec(v_it_2387_);
lean_dec_ref(v_b_2385_);
lean_dec(v___x_2383_);
lean_dec_ref(v___x_2381_);
v___x_2411_ = lean_box(0);
return v___x_2411_;
}
else
{
lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2412_ = l_Std_Http_URI_Query_insertEncoded(v_b_2385_, v_val_2407_, v___x_2410_);
v___x_2413_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2381_, v___x_2382_, v___x_2383_, v_it_2387_, v___x_2412_);
return v___x_2413_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg___boxed(lean_object* v___x_2446_, lean_object* v___x_2447_, lean_object* v___x_2448_, lean_object* v_a_2449_, lean_object* v_b_2450_){
_start:
{
lean_object* v_res_2451_; 
v_res_2451_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2446_, v___x_2447_, v___x_2448_, v_a_2449_, v_b_2450_);
lean_dec_ref(v___x_2447_);
return v_res_2451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(lean_object* v_config_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_maxQueryLength_2459_; lean_object* v_maxQueryParams_2460_; lean_object* v___f_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v_snd_2464_; lean_object* v_fst_2465_; lean_object* v_fst_2466_; lean_object* v_array_2467_; lean_object* v_idx_2468_; lean_object* v___x_2470_; uint8_t v_isShared_2471_; uint8_t v_isSharedCheck_2518_; 
v_maxQueryLength_2459_ = lean_ctor_get(v_config_2457_, 4);
v_maxQueryParams_2460_ = lean_ctor_get(v_config_2457_, 8);
v___f_2461_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0));
v___x_2462_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_2458_);
v___x_2463_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_2461_, v_maxQueryLength_2459_, v___x_2462_, v_a_2458_);
v_snd_2464_ = lean_ctor_get(v___x_2463_, 1);
lean_inc(v_snd_2464_);
v_fst_2465_ = lean_ctor_get(v___x_2463_, 0);
lean_inc(v_fst_2465_);
lean_dec_ref(v___x_2463_);
v_fst_2466_ = lean_ctor_get(v_snd_2464_, 0);
lean_inc(v_fst_2466_);
lean_dec(v_snd_2464_);
v_array_2467_ = lean_ctor_get(v_a_2458_, 0);
v_idx_2468_ = lean_ctor_get(v_a_2458_, 1);
v_isSharedCheck_2518_ = !lean_is_exclusive(v_a_2458_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2470_ = v_a_2458_;
v_isShared_2471_ = v_isSharedCheck_2518_;
goto v_resetjp_2469_;
}
else
{
lean_inc(v_idx_2468_);
lean_inc(v_array_2467_);
lean_dec(v_a_2458_);
v___x_2470_ = lean_box(0);
v_isShared_2471_ = v_isSharedCheck_2518_;
goto v_resetjp_2469_;
}
v_resetjp_2469_:
{
lean_object* v_lower_2473_; lean_object* v_upper_2474_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___y_2515_; uint8_t v___x_2517_; 
v___x_2512_ = lean_nat_add(v_idx_2468_, v_fst_2465_);
lean_dec(v_fst_2465_);
v___x_2513_ = lean_byte_array_size(v_array_2467_);
v___x_2517_ = lean_nat_dec_le(v_idx_2468_, v___x_2462_);
if (v___x_2517_ == 0)
{
v___y_2515_ = v_idx_2468_;
goto v___jp_2514_;
}
else
{
lean_dec(v_idx_2468_);
v___y_2515_ = v___x_2462_;
goto v___jp_2514_;
}
v___jp_2472_:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; uint8_t v___x_2477_; 
v___x_2475_ = l_ByteArray_toByteSlice(v_array_2467_, v_lower_2473_, v_upper_2474_);
v___x_2476_ = l_ByteSlice_toByteArray(v___x_2475_);
lean_dec_ref(v___x_2475_);
v___x_2477_ = lean_string_validate_utf8(v___x_2476_);
if (v___x_2477_ == 0)
{
lean_object* v___x_2478_; lean_object* v___x_2480_; 
lean_dec_ref(v___x_2476_);
v___x_2478_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2));
if (v_isShared_2471_ == 0)
{
lean_ctor_set_tag(v___x_2470_, 1);
lean_ctor_set(v___x_2470_, 1, v___x_2478_);
lean_ctor_set(v___x_2470_, 0, v_fst_2466_);
v___x_2480_ = v___x_2470_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_fst_2466_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v___x_2478_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
else
{
lean_object* v___x_2482_; lean_object* v___x_2483_; uint8_t v___x_2484_; 
v___x_2482_ = lean_string_from_utf8_unchecked(v___x_2476_);
v___x_2483_ = lean_string_utf8_byte_size(v___x_2482_);
v___x_2484_ = lean_nat_dec_eq(v___x_2483_, v___x_2462_);
if (v___x_2484_ == 0)
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; uint8_t v___x_2488_; 
lean_inc_ref(v___x_2482_);
v___x_2485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2482_);
lean_ctor_set(v___x_2485_, 1, v___x_2462_);
lean_ctor_set(v___x_2485_, 2, v___x_2483_);
v___x_2486_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__0___closed__0);
v___x_2487_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2482_, v___x_2485_, v___x_2483_, v___x_2486_, v___x_2462_);
v___x_2488_ = lean_nat_dec_lt(v_maxQueryParams_2460_, v___x_2487_);
lean_dec(v___x_2487_);
if (v___x_2488_ == 0)
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2489_ = l_Std_Http_URI_Query_empty;
v___x_2490_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2482_, v___x_2485_, v___x_2483_, v___x_2486_, v___x_2489_);
lean_dec_ref_known(v___x_2485_, 3);
if (lean_obj_tag(v___x_2490_) == 1)
{
lean_object* v_val_2491_; lean_object* v___x_2493_; 
v_val_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_val_2491_);
lean_dec_ref_known(v___x_2490_, 1);
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 1, v_val_2491_);
lean_ctor_set(v___x_2470_, 0, v_fst_2466_);
v___x_2493_ = v___x_2470_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v_fst_2466_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v_val_2491_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
return v___x_2493_;
}
}
else
{
lean_object* v___x_2495_; lean_object* v___x_2497_; 
lean_dec(v___x_2490_);
v___x_2495_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__2));
if (v_isShared_2471_ == 0)
{
lean_ctor_set_tag(v___x_2470_, 1);
lean_ctor_set(v___x_2470_, 1, v___x_2495_);
lean_ctor_set(v___x_2470_, 0, v_fst_2466_);
v___x_2497_ = v___x_2470_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_fst_2466_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v___x_2495_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
return v___x_2497_;
}
}
}
else
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2506_; 
lean_dec_ref_known(v___x_2485_, 3);
lean_dec_ref(v___x_2482_);
v___x_2499_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__3));
v___x_2500_ = l_Nat_reprFast(v_maxQueryParams_2460_);
v___x_2501_ = lean_string_append(v___x_2499_, v___x_2500_);
lean_dec_ref(v___x_2500_);
v___x_2502_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Std_Http_URI_Parser_parsePath_spec__0_spec__0___redArg___closed__1));
v___x_2503_ = lean_string_append(v___x_2501_, v___x_2502_);
v___x_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
if (v_isShared_2471_ == 0)
{
lean_ctor_set_tag(v___x_2470_, 1);
lean_ctor_set(v___x_2470_, 1, v___x_2504_);
lean_ctor_set(v___x_2470_, 0, v_fst_2466_);
v___x_2506_ = v___x_2470_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v_fst_2466_);
lean_ctor_set(v_reuseFailAlloc_2507_, 1, v___x_2504_);
v___x_2506_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
return v___x_2506_;
}
}
}
else
{
lean_object* v___x_2508_; lean_object* v___x_2510_; 
lean_dec_ref(v___x_2482_);
v___x_2508_ = l_Std_Http_URI_Query_empty;
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 1, v___x_2508_);
lean_ctor_set(v___x_2470_, 0, v_fst_2466_);
v___x_2510_ = v___x_2470_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v_fst_2466_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v___x_2508_);
v___x_2510_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
return v___x_2510_;
}
}
}
}
v___jp_2514_:
{
uint8_t v___x_2516_; 
v___x_2516_ = lean_nat_dec_le(v___x_2512_, v___x_2513_);
if (v___x_2516_ == 0)
{
lean_dec(v___x_2512_);
v_lower_2473_ = v___y_2515_;
v_upper_2474_ = v___x_2513_;
goto v___jp_2472_;
}
else
{
v_lower_2473_ = v___y_2515_;
v_upper_2474_ = v___x_2512_;
goto v___jp_2472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___boxed(lean_object* v_config_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2519_, v_a_2520_);
lean_dec_ref(v_config_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1(lean_object* v___x_2522_, lean_object* v___x_2523_, lean_object* v___x_2524_, lean_object* v_inst_2525_, lean_object* v_R_2526_, lean_object* v_a_2527_, lean_object* v_b_2528_, lean_object* v_c_2529_){
_start:
{
lean_object* v___x_2530_; 
v___x_2530_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___redArg(v___x_2522_, v___x_2523_, v___x_2524_, v_a_2527_, v_b_2528_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1___boxed(lean_object* v___x_2531_, lean_object* v___x_2532_, lean_object* v___x_2533_, lean_object* v_inst_2534_, lean_object* v_R_2535_, lean_object* v_a_2536_, lean_object* v_b_2537_, lean_object* v_c_2538_){
_start:
{
lean_object* v_res_2539_; 
v_res_2539_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1(v___x_2531_, v___x_2532_, v___x_2533_, v_inst_2534_, v_R_2535_, v_a_2536_, v_b_2537_, v_c_2538_);
lean_dec(v___x_2533_);
lean_dec_ref(v___x_2532_);
lean_dec_ref(v___x_2531_);
return v_res_2539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3(lean_object* v_out_2540_, lean_object* v_inst_2541_, lean_object* v_R_2542_, lean_object* v_a_2543_, lean_object* v_b_2544_){
_start:
{
lean_object* v___x_2545_; 
v___x_2545_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___redArg(v_out_2540_, v_a_2543_, v_b_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3___boxed(lean_object* v_out_2546_, lean_object* v_inst_2547_, lean_object* v_R_2548_, lean_object* v_a_2549_, lean_object* v_b_2550_){
_start:
{
lean_object* v_res_2551_; 
v_res_2551_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__3(v_out_2546_, v_inst_2547_, v_R_2548_, v_a_2549_, v_b_2550_);
lean_dec_ref(v_out_2546_);
return v_res_2551_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4(lean_object* v___x_2552_, lean_object* v___x_2553_, lean_object* v___x_2554_, lean_object* v_inst_2555_, lean_object* v_R_2556_, lean_object* v_a_2557_, lean_object* v_b_2558_, lean_object* v_c_2559_){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___redArg(v___x_2552_, v___x_2553_, v___x_2554_, v_a_2557_, v_b_2558_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4___boxed(lean_object* v___x_2561_, lean_object* v___x_2562_, lean_object* v___x_2563_, lean_object* v_inst_2564_, lean_object* v_R_2565_, lean_object* v_a_2566_, lean_object* v_b_2567_, lean_object* v_c_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4(v___x_2561_, v___x_2562_, v___x_2563_, v_inst_2564_, v_R_2565_, v_a_2566_, v_b_2567_, v_c_2568_);
lean_dec_ref(v___x_2562_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1(lean_object* v___x_2570_, lean_object* v___x_2571_, lean_object* v___x_2572_, lean_object* v_inst_2573_, lean_object* v_R_2574_, lean_object* v_a_2575_, lean_object* v_b_2576_, lean_object* v_c_2577_){
_start:
{
lean_object* v___x_2578_; 
v___x_2578_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___redArg(v___x_2571_, v___x_2572_, v_a_2575_, v_b_2576_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1___boxed(lean_object* v___x_2579_, lean_object* v___x_2580_, lean_object* v___x_2581_, lean_object* v_inst_2582_, lean_object* v_R_2583_, lean_object* v_a_2584_, lean_object* v_b_2585_, lean_object* v_c_2586_){
_start:
{
lean_object* v_res_2587_; 
v_res_2587_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__1_spec__1(v___x_2579_, v___x_2580_, v___x_2581_, v_inst_2582_, v_R_2583_, v_a_2584_, v_b_2585_, v_c_2586_);
lean_dec(v___x_2581_);
lean_dec_ref(v___x_2580_);
lean_dec_ref(v___x_2579_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5(lean_object* v___x_2588_, lean_object* v___x_2589_, lean_object* v___x_2590_, lean_object* v_inst_2591_, lean_object* v_R_2592_, lean_object* v_a_2593_, lean_object* v_b_2594_, lean_object* v_c_2595_){
_start:
{
lean_object* v___x_2596_; 
v___x_2596_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___redArg(v___x_2588_, v___x_2589_, v___x_2590_, v_a_2593_, v_b_2594_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5___boxed(lean_object* v___x_2597_, lean_object* v___x_2598_, lean_object* v___x_2599_, lean_object* v_inst_2600_, lean_object* v_R_2601_, lean_object* v_a_2602_, lean_object* v_b_2603_, lean_object* v_c_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery_spec__4_spec__5(v___x_2597_, v___x_2598_, v___x_2599_, v_inst_2600_, v_R_2601_, v_a_2602_, v_b_2603_, v_c_2604_);
lean_dec_ref(v___x_2598_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(lean_object* v_config_2609_, lean_object* v_a_2610_){
_start:
{
lean_object* v_maxFragmentLength_2611_; lean_object* v___f_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v_snd_2615_; lean_object* v_fst_2616_; lean_object* v_fst_2617_; lean_object* v_array_2618_; lean_object* v_idx_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2643_; 
v_maxFragmentLength_2611_ = lean_ctor_get(v_config_2609_, 5);
v___f_2612_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery___closed__0));
v___x_2613_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_2610_);
v___x_2614_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhileUpTo(v___f_2612_, v_maxFragmentLength_2611_, v___x_2613_, v_a_2610_);
v_snd_2615_ = lean_ctor_get(v___x_2614_, 1);
lean_inc(v_snd_2615_);
v_fst_2616_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_fst_2616_);
lean_dec_ref(v___x_2614_);
v_fst_2617_ = lean_ctor_get(v_snd_2615_, 0);
lean_inc(v_fst_2617_);
lean_dec(v_snd_2615_);
v_array_2618_ = lean_ctor_get(v_a_2610_, 0);
v_idx_2619_ = lean_ctor_get(v_a_2610_, 1);
v_isSharedCheck_2643_ = !lean_is_exclusive(v_a_2610_);
if (v_isSharedCheck_2643_ == 0)
{
v___x_2621_ = v_a_2610_;
v_isShared_2622_ = v_isSharedCheck_2643_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_idx_2619_);
lean_inc(v_array_2618_);
lean_dec(v_a_2610_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2643_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
lean_object* v_lower_2624_; lean_object* v_upper_2625_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___y_2640_; uint8_t v___x_2642_; 
v___x_2637_ = lean_nat_add(v_idx_2619_, v_fst_2616_);
lean_dec(v_fst_2616_);
v___x_2638_ = lean_byte_array_size(v_array_2618_);
v___x_2642_ = lean_nat_dec_le(v_idx_2619_, v___x_2613_);
if (v___x_2642_ == 0)
{
v___y_2640_ = v_idx_2619_;
goto v___jp_2639_;
}
else
{
lean_dec(v_idx_2619_);
v___y_2640_ = v___x_2613_;
goto v___jp_2639_;
}
v___jp_2623_:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2626_ = l_ByteArray_toByteSlice(v_array_2618_, v_lower_2624_, v_upper_2625_);
v___x_2627_ = l_ByteSlice_toByteArray(v___x_2626_);
lean_dec_ref(v___x_2626_);
v___x_2628_ = l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(v___x_2627_);
if (lean_obj_tag(v___x_2628_) == 1)
{
lean_object* v_val_2629_; lean_object* v___x_2631_; 
v_val_2629_ = lean_ctor_get(v___x_2628_, 0);
lean_inc(v_val_2629_);
lean_dec_ref_known(v___x_2628_, 1);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 1, v_val_2629_);
lean_ctor_set(v___x_2621_, 0, v_fst_2617_);
v___x_2631_ = v___x_2621_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v_fst_2617_);
lean_ctor_set(v_reuseFailAlloc_2632_, 1, v_val_2629_);
v___x_2631_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
return v___x_2631_;
}
}
else
{
lean_object* v___x_2633_; lean_object* v___x_2635_; 
lean_dec(v___x_2628_);
v___x_2633_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___closed__1));
if (v_isShared_2622_ == 0)
{
lean_ctor_set_tag(v___x_2621_, 1);
lean_ctor_set(v___x_2621_, 1, v___x_2633_);
lean_ctor_set(v___x_2621_, 0, v_fst_2617_);
v___x_2635_ = v___x_2621_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v_fst_2617_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v___x_2633_);
v___x_2635_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
return v___x_2635_;
}
}
}
v___jp_2639_:
{
uint8_t v___x_2641_; 
v___x_2641_ = lean_nat_dec_le(v___x_2637_, v___x_2638_);
if (v___x_2641_ == 0)
{
lean_dec(v___x_2637_);
v_lower_2624_ = v___y_2640_;
v_upper_2625_ = v___x_2638_;
goto v___jp_2623_;
}
else
{
v_lower_2624_ = v___y_2640_;
v_upper_2625_ = v___x_2637_;
goto v___jp_2623_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment___boxed(lean_object* v_config_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_2644_, v_a_2645_);
lean_dec_ref(v_config_2644_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(lean_object* v_config_2653_, lean_object* v_a_2654_){
_start:
{
lean_object* v___y_2656_; lean_object* v___x_2659_; 
lean_inc_ref(v_a_2654_);
v___x_2659_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority(v_config_2653_, v_a_2654_);
if (lean_obj_tag(v___x_2659_) == 0)
{
lean_object* v_pos_2660_; lean_object* v_res_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2669_; 
lean_dec_ref(v_a_2654_);
v_pos_2660_ = lean_ctor_get(v___x_2659_, 0);
v_res_2661_ = lean_ctor_get(v___x_2659_, 1);
v_isSharedCheck_2669_ = !lean_is_exclusive(v___x_2659_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2663_ = v___x_2659_;
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_res_2661_);
lean_inc(v_pos_2660_);
lean_dec(v___x_2659_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2665_; lean_object* v___x_2667_; 
v___x_2665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2665_, 0, v_res_2661_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2665_);
v___x_2667_ = v___x_2663_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_pos_2660_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v___x_2665_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
else
{
lean_object* v_err_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2693_; 
v_err_2670_ = lean_ctor_get(v___x_2659_, 1);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2659_);
if (v_isSharedCheck_2693_ == 0)
{
lean_object* v_unused_2694_; 
v_unused_2694_ = lean_ctor_get(v___x_2659_, 0);
lean_dec(v_unused_2694_);
v___x_2672_ = v___x_2659_;
v_isShared_2673_ = v_isSharedCheck_2693_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_err_2670_);
lean_dec(v___x_2659_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2693_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v_array_2674_; lean_object* v_idx_2675_; uint8_t v___x_2676_; 
v_array_2674_ = lean_ctor_get(v_a_2654_, 0);
v_idx_2675_ = lean_ctor_get(v_a_2654_, 1);
v___x_2676_ = lean_nat_dec_eq(v_idx_2675_, v_idx_2675_);
if (v___x_2676_ == 0)
{
lean_object* v___x_2678_; 
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 0, v_a_2654_);
v___x_2678_ = v___x_2672_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_a_2654_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v_err_2670_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
else
{
lean_object* v___x_2680_; uint8_t v___x_2681_; 
lean_dec(v_err_2670_);
v___x_2680_ = lean_byte_array_size(v_array_2674_);
v___x_2681_ = lean_nat_dec_lt(v_idx_2675_, v___x_2680_);
if (v___x_2681_ == 0)
{
lean_del_object(v___x_2672_);
v___y_2656_ = v_a_2654_;
goto v___jp_2655_;
}
else
{
uint8_t v___x_2682_; uint8_t v___x_2683_; uint8_t v___x_2684_; 
v___x_2682_ = lean_byte_array_fget(v_array_2674_, v_idx_2675_);
v___x_2683_ = 47;
v___x_2684_ = lean_uint8_dec_eq(v___x_2682_, v___x_2683_);
if (v___x_2684_ == 0)
{
uint8_t v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = 63;
v___x_2686_ = lean_uint8_dec_eq(v___x_2682_, v___x_2685_);
if (v___x_2686_ == 0)
{
uint8_t v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = 35;
v___x_2688_ = lean_uint8_dec_eq(v___x_2682_, v___x_2687_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; lean_object* v___x_2691_; 
v___x_2689_ = lean_box(0);
if (v_isShared_2673_ == 0)
{
lean_ctor_set_tag(v___x_2672_, 0);
lean_ctor_set(v___x_2672_, 1, v___x_2689_);
lean_ctor_set(v___x_2672_, 0, v_a_2654_);
v___x_2691_ = v___x_2672_;
goto v_reusejp_2690_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_a_2654_);
lean_ctor_set(v_reuseFailAlloc_2692_, 1, v___x_2689_);
v___x_2691_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2690_;
}
v_reusejp_2690_:
{
return v___x_2691_;
}
}
else
{
lean_del_object(v___x_2672_);
v___y_2656_ = v_a_2654_;
goto v___jp_2655_;
}
}
else
{
lean_del_object(v___x_2672_);
v___y_2656_ = v_a_2654_;
goto v___jp_2655_;
}
}
else
{
lean_del_object(v___x_2672_);
v___y_2656_ = v_a_2654_;
goto v___jp_2655_;
}
}
}
}
}
v___jp_2655_:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___closed__1));
v___x_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2658_, 0, v___y_2656_);
lean_ctor_set(v___x_2658_, 1, v___x_2657_);
return v___x_2658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes___boxed(lean_object* v_config_2695_, lean_object* v_a_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_2695_, v_a_2696_);
lean_dec_ref(v_config_2695_);
return v_res_2697_;
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1(void){
_start:
{
lean_object* v___x_2699_; lean_object* v_utf8_2700_; 
v___x_2699_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__0));
v_utf8_2700_ = lean_string_to_utf8(v___x_2699_);
return v_utf8_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(lean_object* v_config_2701_, lean_object* v_a_2702_){
_start:
{
lean_object* v_utf8_2703_; lean_object* v___x_2704_; 
v_utf8_2703_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1);
lean_inc_ref(v_a_2702_);
v___x_2704_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_2703_, v_a_2702_);
if (lean_obj_tag(v___x_2704_) == 0)
{
lean_object* v_pos_2705_; lean_object* v___x_2706_; 
lean_dec_ref(v_a_2702_);
v_pos_2705_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_pos_2705_);
lean_dec_ref_known(v___x_2704_, 2);
v___x_2706_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_2701_, v_pos_2705_);
if (lean_obj_tag(v___x_2706_) == 0)
{
lean_object* v_pos_2707_; lean_object* v_res_2708_; uint8_t v___x_2709_; lean_object* v___x_2710_; 
v_pos_2707_ = lean_ctor_get(v___x_2706_, 0);
lean_inc(v_pos_2707_);
v_res_2708_ = lean_ctor_get(v___x_2706_, 1);
lean_inc(v_res_2708_);
lean_dec_ref_known(v___x_2706_, 2);
v___x_2709_ = 1;
v___x_2710_ = l_Std_Http_URI_Parser_parsePath(v_config_2701_, v___x_2709_, v___x_2709_, v_pos_2707_);
if (lean_obj_tag(v___x_2710_) == 0)
{
lean_object* v_pos_2711_; lean_object* v_res_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2720_; 
v_pos_2711_ = lean_ctor_get(v___x_2710_, 0);
v_res_2712_ = lean_ctor_get(v___x_2710_, 1);
v_isSharedCheck_2720_ = !lean_is_exclusive(v___x_2710_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2714_ = v___x_2710_;
v_isShared_2715_ = v_isSharedCheck_2720_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_res_2712_);
lean_inc(v_pos_2711_);
lean_dec(v___x_2710_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2720_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v___x_2716_; lean_object* v___x_2718_; 
v___x_2716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2716_, 0, v_res_2708_);
lean_ctor_set(v___x_2716_, 1, v_res_2712_);
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 1, v___x_2716_);
v___x_2718_ = v___x_2714_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_pos_2711_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
else
{
lean_object* v_pos_2721_; lean_object* v_err_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2729_; 
lean_dec(v_res_2708_);
v_pos_2721_ = lean_ctor_get(v___x_2710_, 0);
v_err_2722_ = lean_ctor_get(v___x_2710_, 1);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2710_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2724_ = v___x_2710_;
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_err_2722_);
lean_inc(v_pos_2721_);
lean_dec(v___x_2710_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2729_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2727_; 
if (v_isShared_2725_ == 0)
{
v___x_2727_ = v___x_2724_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_pos_2721_);
lean_ctor_set(v_reuseFailAlloc_2728_, 1, v_err_2722_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
}
}
else
{
lean_object* v_pos_2730_; lean_object* v_err_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2738_; 
v_pos_2730_ = lean_ctor_get(v___x_2706_, 0);
v_err_2731_ = lean_ctor_get(v___x_2706_, 1);
v_isSharedCheck_2738_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2733_ = v___x_2706_;
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_err_2731_);
lean_inc(v_pos_2730_);
lean_dec(v___x_2706_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2738_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2736_; 
if (v_isShared_2734_ == 0)
{
v___x_2736_ = v___x_2733_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v_pos_2730_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_err_2731_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
return v___x_2736_;
}
}
}
}
else
{
lean_object* v_err_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2770_; 
v_err_2739_ = lean_ctor_get(v___x_2704_, 1);
v_isSharedCheck_2770_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2770_ == 0)
{
lean_object* v_unused_2771_; 
v_unused_2771_ = lean_ctor_get(v___x_2704_, 0);
lean_dec(v_unused_2771_);
v___x_2741_ = v___x_2704_;
v_isShared_2742_ = v_isSharedCheck_2770_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_err_2739_);
lean_dec(v___x_2704_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2770_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v_idx_2743_; uint8_t v___x_2744_; 
v_idx_2743_ = lean_ctor_get(v_a_2702_, 1);
v___x_2744_ = lean_nat_dec_eq(v_idx_2743_, v_idx_2743_);
if (v___x_2744_ == 0)
{
lean_object* v___x_2746_; 
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v_a_2702_);
v___x_2746_ = v___x_2741_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v_a_2702_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_err_2739_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
else
{
uint8_t v___x_2748_; lean_object* v___x_2749_; 
lean_del_object(v___x_2741_);
lean_dec(v_err_2739_);
v___x_2748_ = 0;
v___x_2749_ = l_Std_Http_URI_Parser_parsePath(v_config_2701_, v___x_2748_, v___x_2744_, v_a_2702_);
if (lean_obj_tag(v___x_2749_) == 0)
{
lean_object* v_pos_2750_; lean_object* v_res_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2760_; 
v_pos_2750_ = lean_ctor_get(v___x_2749_, 0);
v_res_2751_ = lean_ctor_get(v___x_2749_, 1);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2749_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2753_ = v___x_2749_;
v_isShared_2754_ = v_isSharedCheck_2760_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_res_2751_);
lean_inc(v_pos_2750_);
lean_dec(v___x_2749_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2760_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2758_; 
v___x_2755_ = lean_box(0);
v___x_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
lean_ctor_set(v___x_2756_, 1, v_res_2751_);
if (v_isShared_2754_ == 0)
{
lean_ctor_set(v___x_2753_, 1, v___x_2756_);
v___x_2758_ = v___x_2753_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v_pos_2750_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v___x_2756_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
return v___x_2758_;
}
}
}
else
{
lean_object* v_pos_2761_; lean_object* v_err_2762_; lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2769_; 
v_pos_2761_ = lean_ctor_get(v___x_2749_, 0);
v_err_2762_ = lean_ctor_get(v___x_2749_, 1);
v_isSharedCheck_2769_ = !lean_is_exclusive(v___x_2749_);
if (v_isSharedCheck_2769_ == 0)
{
v___x_2764_ = v___x_2749_;
v_isShared_2765_ = v_isSharedCheck_2769_;
goto v_resetjp_2763_;
}
else
{
lean_inc(v_err_2762_);
lean_inc(v_pos_2761_);
lean_dec(v___x_2749_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2769_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v___x_2767_; 
if (v_isShared_2765_ == 0)
{
v___x_2767_ = v___x_2764_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v_pos_2761_);
lean_ctor_set(v_reuseFailAlloc_2768_, 1, v_err_2762_);
v___x_2767_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
return v___x_2767_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___boxed(lean_object* v_config_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_2772_, v_a_2773_);
lean_dec_ref(v_config_2772_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI(lean_object* v_config_2781_, lean_object* v_a_2782_){
_start:
{
lean_object* v___x_2783_; 
v___x_2783_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_2781_, v_a_2782_);
if (lean_obj_tag(v___x_2783_) == 0)
{
lean_object* v_pos_2784_; lean_object* v_res_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2916_; 
v_pos_2784_ = lean_ctor_get(v___x_2783_, 0);
v_res_2785_ = lean_ctor_get(v___x_2783_, 1);
v_isSharedCheck_2916_ = !lean_is_exclusive(v___x_2783_);
if (v_isSharedCheck_2916_ == 0)
{
v___x_2787_ = v___x_2783_;
v_isShared_2788_ = v_isSharedCheck_2916_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_res_2785_);
lean_inc(v_pos_2784_);
lean_dec(v___x_2783_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2916_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v_array_2789_; lean_object* v_idx_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v_array_2789_ = lean_ctor_get(v_pos_2784_, 0);
v_idx_2790_ = lean_ctor_get(v_pos_2784_, 1);
v___x_2791_ = lean_byte_array_size(v_array_2789_);
v___x_2792_ = lean_nat_dec_lt(v_idx_2790_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; lean_object* v___x_2795_; 
lean_dec(v_res_2785_);
v___x_2793_ = lean_box(0);
if (v_isShared_2788_ == 0)
{
lean_ctor_set_tag(v___x_2787_, 1);
lean_ctor_set(v___x_2787_, 1, v___x_2793_);
v___x_2795_ = v___x_2787_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v_pos_2784_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v___x_2793_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
else
{
uint8_t v___x_2797_; uint8_t v_got_2798_; uint8_t v___x_2799_; 
v___x_2797_ = 58;
v_got_2798_ = lean_byte_array_fget(v_array_2789_, v_idx_2790_);
v___x_2799_ = lean_uint8_dec_eq(v_got_2798_, v___x_2797_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; lean_object* v___x_2802_; 
lean_dec(v_res_2785_);
v___x_2800_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_2788_ == 0)
{
lean_ctor_set_tag(v___x_2787_, 1);
lean_ctor_set(v___x_2787_, 1, v___x_2800_);
v___x_2802_ = v___x_2787_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2803_; 
v_reuseFailAlloc_2803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2803_, 0, v_pos_2784_);
lean_ctor_set(v_reuseFailAlloc_2803_, 1, v___x_2800_);
v___x_2802_ = v_reuseFailAlloc_2803_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
return v___x_2802_;
}
}
else
{
lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2913_; 
lean_inc(v_idx_2790_);
lean_inc_ref(v_array_2789_);
v_isSharedCheck_2913_ = !lean_is_exclusive(v_pos_2784_);
if (v_isSharedCheck_2913_ == 0)
{
lean_object* v_unused_2914_; lean_object* v_unused_2915_; 
v_unused_2914_ = lean_ctor_get(v_pos_2784_, 1);
lean_dec(v_unused_2914_);
v_unused_2915_ = lean_ctor_get(v_pos_2784_, 0);
lean_dec(v_unused_2915_);
v___x_2805_ = v_pos_2784_;
v_isShared_2806_ = v_isSharedCheck_2913_;
goto v_resetjp_2804_;
}
else
{
lean_dec(v_pos_2784_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2913_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2810_; 
v___x_2807_ = lean_unsigned_to_nat(1u);
v___x_2808_ = lean_nat_add(v_idx_2790_, v___x_2807_);
lean_dec(v_idx_2790_);
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 1, v___x_2808_);
v___x_2810_ = v___x_2805_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_array_2789_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v___x_2808_);
v___x_2810_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
lean_object* v___x_2811_; 
v___x_2811_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_2781_, v___x_2810_);
if (lean_obj_tag(v___x_2811_) == 0)
{
lean_object* v_res_2812_; lean_object* v_pos_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2902_; 
v_res_2812_ = lean_ctor_get(v___x_2811_, 1);
v_pos_2813_ = lean_ctor_get(v___x_2811_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2815_ = v___x_2811_;
v_isShared_2816_ = v_isSharedCheck_2902_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_res_2812_);
lean_inc(v_pos_2813_);
lean_dec(v___x_2811_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2902_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v_fst_2817_; lean_object* v_snd_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2901_; 
v_fst_2817_ = lean_ctor_get(v_res_2812_, 0);
v_snd_2818_ = lean_ctor_get(v_res_2812_, 1);
v_isSharedCheck_2901_ = !lean_is_exclusive(v_res_2812_);
if (v_isSharedCheck_2901_ == 0)
{
v___x_2820_ = v_res_2812_;
v_isShared_2821_ = v_isSharedCheck_2901_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_snd_2818_);
lean_inc(v_fst_2817_);
lean_dec(v_res_2812_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2901_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v___y_2823_; lean_object* v_pos_2824_; lean_object* v_res_2825_; lean_object* v_idx_2831_; lean_object* v___y_2832_; lean_object* v_pos_2833_; lean_object* v_err_2834_; lean_object* v_pos_2842_; lean_object* v_array_2843_; lean_object* v_idx_2844_; lean_object* v_res_2845_; lean_object* v_array_2864_; lean_object* v_idx_2865_; lean_object* v_pos_2867_; lean_object* v_array_2868_; lean_object* v_idx_2869_; lean_object* v_err_2870_; lean_object* v___x_2874_; uint8_t v___x_2875_; 
v_array_2864_ = lean_ctor_get(v_pos_2813_, 0);
lean_inc_ref(v_array_2864_);
v_idx_2865_ = lean_ctor_get(v_pos_2813_, 1);
lean_inc(v_idx_2865_);
v___x_2874_ = lean_byte_array_size(v_array_2864_);
v___x_2875_ = lean_nat_dec_lt(v_idx_2865_, v___x_2874_);
if (v___x_2875_ == 0)
{
lean_object* v___x_2876_; 
v___x_2876_ = lean_box(0);
lean_inc(v_idx_2865_);
v_pos_2867_ = v_pos_2813_;
v_array_2868_ = v_array_2864_;
v_idx_2869_ = v_idx_2865_;
v_err_2870_ = v___x_2876_;
goto v___jp_2866_;
}
else
{
uint8_t v___x_2877_; uint8_t v_got_2878_; uint8_t v___x_2879_; 
v___x_2877_ = 63;
v_got_2878_ = lean_byte_array_fget(v_array_2864_, v_idx_2865_);
v___x_2879_ = lean_uint8_dec_eq(v_got_2878_, v___x_2877_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; 
v___x_2880_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_2865_);
v_pos_2867_ = v_pos_2813_;
v_array_2868_ = v_array_2864_;
v_idx_2869_ = v_idx_2865_;
v_err_2870_ = v___x_2880_;
goto v___jp_2866_;
}
else
{
lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2898_; 
v_isSharedCheck_2898_ = !lean_is_exclusive(v_pos_2813_);
if (v_isSharedCheck_2898_ == 0)
{
lean_object* v_unused_2899_; lean_object* v_unused_2900_; 
v_unused_2899_ = lean_ctor_get(v_pos_2813_, 1);
lean_dec(v_unused_2899_);
v_unused_2900_ = lean_ctor_get(v_pos_2813_, 0);
lean_dec(v_unused_2900_);
v___x_2882_ = v_pos_2813_;
v_isShared_2883_ = v_isSharedCheck_2898_;
goto v_resetjp_2881_;
}
else
{
lean_dec(v_pos_2813_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2898_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2884_; lean_object* v___x_2886_; 
v___x_2884_ = lean_nat_add(v_idx_2865_, v___x_2807_);
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 1, v___x_2884_);
v___x_2886_ = v___x_2882_;
goto v_reusejp_2885_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_array_2864_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v___x_2884_);
v___x_2886_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2885_;
}
v_reusejp_2885_:
{
lean_object* v___x_2887_; 
v___x_2887_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2781_, v___x_2886_);
if (lean_obj_tag(v___x_2887_) == 0)
{
lean_object* v_pos_2888_; lean_object* v_res_2889_; lean_object* v_array_2890_; lean_object* v_idx_2891_; lean_object* v___x_2892_; 
lean_dec(v_idx_2865_);
v_pos_2888_ = lean_ctor_get(v___x_2887_, 0);
lean_inc(v_pos_2888_);
v_res_2889_ = lean_ctor_get(v___x_2887_, 1);
lean_inc(v_res_2889_);
lean_dec_ref_known(v___x_2887_, 2);
v_array_2890_ = lean_ctor_get(v_pos_2888_, 0);
lean_inc_ref(v_array_2890_);
v_idx_2891_ = lean_ctor_get(v_pos_2888_, 1);
lean_inc(v_idx_2891_);
v___x_2892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2892_, 0, v_res_2889_);
v_pos_2842_ = v_pos_2888_;
v_array_2843_ = v_array_2890_;
v_idx_2844_ = v_idx_2891_;
v_res_2845_ = v___x_2892_;
goto v___jp_2841_;
}
else
{
lean_object* v_pos_2893_; lean_object* v_err_2894_; lean_object* v_array_2895_; lean_object* v_idx_2896_; 
v_pos_2893_ = lean_ctor_get(v___x_2887_, 0);
lean_inc(v_pos_2893_);
v_err_2894_ = lean_ctor_get(v___x_2887_, 1);
lean_inc(v_err_2894_);
lean_dec_ref_known(v___x_2887_, 2);
v_array_2895_ = lean_ctor_get(v_pos_2893_, 0);
lean_inc_ref(v_array_2895_);
v_idx_2896_ = lean_ctor_get(v_pos_2893_, 1);
lean_inc(v_idx_2896_);
v_pos_2867_ = v_pos_2893_;
v_array_2868_ = v_array_2895_;
v_idx_2869_ = v_idx_2896_;
v_err_2870_ = v_err_2894_;
goto v___jp_2866_;
}
}
}
}
}
v___jp_2822_:
{
lean_object* v___x_2826_; lean_object* v___x_2828_; 
v___x_2826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2826_, 0, v_res_2785_);
lean_ctor_set(v___x_2826_, 1, v_fst_2817_);
lean_ctor_set(v___x_2826_, 2, v_snd_2818_);
lean_ctor_set(v___x_2826_, 3, v___y_2823_);
lean_ctor_set(v___x_2826_, 4, v_res_2825_);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 1, v___x_2826_);
lean_ctor_set(v___x_2815_, 0, v_pos_2824_);
v___x_2828_ = v___x_2815_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_pos_2824_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v___x_2826_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
v___jp_2830_:
{
lean_object* v_idx_2835_; uint8_t v___x_2836_; 
v_idx_2835_ = lean_ctor_get(v_pos_2833_, 1);
v___x_2836_ = lean_nat_dec_eq(v_idx_2831_, v_idx_2835_);
lean_dec(v_idx_2831_);
if (v___x_2836_ == 0)
{
lean_object* v___x_2838_; 
lean_dec(v___y_2832_);
lean_dec(v_snd_2818_);
lean_dec(v_fst_2817_);
lean_del_object(v___x_2815_);
lean_dec(v_res_2785_);
if (v_isShared_2788_ == 0)
{
lean_ctor_set_tag(v___x_2787_, 1);
lean_ctor_set(v___x_2787_, 1, v_err_2834_);
lean_ctor_set(v___x_2787_, 0, v_pos_2833_);
v___x_2838_ = v___x_2787_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v_pos_2833_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_err_2834_);
v___x_2838_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
return v___x_2838_;
}
}
else
{
lean_object* v___x_2840_; 
lean_dec(v_err_2834_);
lean_del_object(v___x_2787_);
v___x_2840_ = lean_box(0);
v___y_2823_ = v___y_2832_;
v_pos_2824_ = v_pos_2833_;
v_res_2825_ = v___x_2840_;
goto v___jp_2822_;
}
}
v___jp_2841_:
{
lean_object* v___x_2846_; uint8_t v___x_2847_; 
v___x_2846_ = lean_byte_array_size(v_array_2843_);
v___x_2847_ = lean_nat_dec_lt(v_idx_2844_, v___x_2846_);
if (v___x_2847_ == 0)
{
lean_object* v___x_2848_; 
lean_dec_ref(v_array_2843_);
lean_del_object(v___x_2820_);
v___x_2848_ = lean_box(0);
v_idx_2831_ = v_idx_2844_;
v___y_2832_ = v_res_2845_;
v_pos_2833_ = v_pos_2842_;
v_err_2834_ = v___x_2848_;
goto v___jp_2830_;
}
else
{
uint8_t v___x_2849_; uint8_t v_got_2850_; uint8_t v___x_2851_; 
v___x_2849_ = 35;
v_got_2850_ = lean_byte_array_fget(v_array_2843_, v_idx_2844_);
v___x_2851_ = lean_uint8_dec_eq(v_got_2850_, v___x_2849_);
if (v___x_2851_ == 0)
{
lean_object* v___x_2852_; 
lean_dec_ref(v_array_2843_);
lean_del_object(v___x_2820_);
v___x_2852_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v_idx_2831_ = v_idx_2844_;
v___y_2832_ = v_res_2845_;
v_pos_2833_ = v_pos_2842_;
v_err_2834_ = v___x_2852_;
goto v___jp_2830_;
}
else
{
lean_object* v___x_2853_; lean_object* v___x_2855_; 
lean_dec_ref(v_pos_2842_);
v___x_2853_ = lean_nat_add(v_idx_2844_, v___x_2807_);
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 1, v___x_2853_);
lean_ctor_set(v___x_2820_, 0, v_array_2843_);
v___x_2855_ = v___x_2820_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v_array_2843_);
lean_ctor_set(v_reuseFailAlloc_2863_, 1, v___x_2853_);
v___x_2855_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2856_; 
v___x_2856_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_2781_, v___x_2855_);
if (lean_obj_tag(v___x_2856_) == 0)
{
lean_object* v_pos_2857_; lean_object* v_res_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
lean_dec(v_idx_2844_);
lean_del_object(v___x_2787_);
v_pos_2857_ = lean_ctor_get(v___x_2856_, 0);
lean_inc(v_pos_2857_);
v_res_2858_ = lean_ctor_get(v___x_2856_, 1);
lean_inc(v_res_2858_);
lean_dec_ref_known(v___x_2856_, 2);
v___x_2859_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_res_2858_);
lean_dec(v_res_2858_);
v___x_2860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
v___y_2823_ = v_res_2845_;
v_pos_2824_ = v_pos_2857_;
v_res_2825_ = v___x_2860_;
goto v___jp_2822_;
}
else
{
lean_object* v_pos_2861_; lean_object* v_err_2862_; 
v_pos_2861_ = lean_ctor_get(v___x_2856_, 0);
lean_inc(v_pos_2861_);
v_err_2862_ = lean_ctor_get(v___x_2856_, 1);
lean_inc(v_err_2862_);
lean_dec_ref_known(v___x_2856_, 2);
v_idx_2831_ = v_idx_2844_;
v___y_2832_ = v_res_2845_;
v_pos_2833_ = v_pos_2861_;
v_err_2834_ = v_err_2862_;
goto v___jp_2830_;
}
}
}
}
}
v___jp_2866_:
{
uint8_t v___x_2871_; 
v___x_2871_ = lean_nat_dec_eq(v_idx_2865_, v_idx_2869_);
lean_dec(v_idx_2865_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; 
lean_dec(v_idx_2869_);
lean_dec_ref(v_array_2868_);
lean_del_object(v___x_2820_);
lean_dec(v_snd_2818_);
lean_dec(v_fst_2817_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2787_);
lean_dec(v_res_2785_);
v___x_2872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2872_, 0, v_pos_2867_);
lean_ctor_set(v___x_2872_, 1, v_err_2870_);
return v___x_2872_;
}
else
{
lean_object* v___x_2873_; 
lean_dec(v_err_2870_);
v___x_2873_ = lean_box(0);
v_pos_2842_ = v_pos_2867_;
v_array_2843_ = v_array_2868_;
v_idx_2844_ = v_idx_2869_;
v_res_2845_ = v___x_2873_;
goto v___jp_2841_;
}
}
}
}
}
else
{
lean_object* v_pos_2903_; lean_object* v_err_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_2911_; 
lean_del_object(v___x_2787_);
lean_dec(v_res_2785_);
v_pos_2903_ = lean_ctor_get(v___x_2811_, 0);
v_err_2904_ = lean_ctor_get(v___x_2811_, 1);
v_isSharedCheck_2911_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2906_ = v___x_2811_;
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_err_2904_);
lean_inc(v_pos_2903_);
lean_dec(v___x_2811_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___x_2909_; 
if (v_isShared_2907_ == 0)
{
v___x_2909_ = v___x_2906_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v_pos_2903_);
lean_ctor_set(v_reuseFailAlloc_2910_, 1, v_err_2904_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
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
lean_object* v_pos_2917_; lean_object* v_err_2918_; lean_object* v___x_2920_; uint8_t v_isShared_2921_; uint8_t v_isSharedCheck_2925_; 
v_pos_2917_ = lean_ctor_get(v___x_2783_, 0);
v_err_2918_ = lean_ctor_get(v___x_2783_, 1);
v_isSharedCheck_2925_ = !lean_is_exclusive(v___x_2783_);
if (v_isSharedCheck_2925_ == 0)
{
v___x_2920_ = v___x_2783_;
v_isShared_2921_ = v_isSharedCheck_2925_;
goto v_resetjp_2919_;
}
else
{
lean_inc(v_err_2918_);
lean_inc(v_pos_2917_);
lean_dec(v___x_2783_);
v___x_2920_ = lean_box(0);
v_isShared_2921_ = v_isSharedCheck_2925_;
goto v_resetjp_2919_;
}
v_resetjp_2919_:
{
lean_object* v___x_2923_; 
if (v_isShared_2921_ == 0)
{
v___x_2923_ = v___x_2920_;
goto v_reusejp_2922_;
}
else
{
lean_object* v_reuseFailAlloc_2924_; 
v_reuseFailAlloc_2924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2924_, 0, v_pos_2917_);
lean_ctor_set(v_reuseFailAlloc_2924_, 1, v_err_2918_);
v___x_2923_ = v_reuseFailAlloc_2924_;
goto v_reusejp_2922_;
}
v_reusejp_2922_:
{
return v___x_2923_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURI___boxed(lean_object* v_config_2926_, lean_object* v_a_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l_Std_Http_URI_Parser_parseURI(v_config_2926_, v_a_2927_);
lean_dec_ref(v_config_2926_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk(lean_object* v_a_2932_){
_start:
{
lean_object* v_array_2933_; lean_object* v_idx_2934_; lean_object* v___x_2935_; uint8_t v___x_2936_; 
v_array_2933_ = lean_ctor_get(v_a_2932_, 0);
v_idx_2934_ = lean_ctor_get(v_a_2932_, 1);
v___x_2935_ = lean_byte_array_size(v_array_2933_);
v___x_2936_ = lean_nat_dec_lt(v_idx_2934_, v___x_2935_);
if (v___x_2936_ == 0)
{
lean_object* v___x_2937_; lean_object* v___x_2938_; 
v___x_2937_ = lean_box(0);
v___x_2938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2938_, 0, v_a_2932_);
lean_ctor_set(v___x_2938_, 1, v___x_2937_);
return v___x_2938_;
}
else
{
uint8_t v___x_2939_; uint8_t v_got_2940_; uint8_t v___x_2941_; 
v___x_2939_ = 42;
v_got_2940_ = lean_byte_array_fget(v_array_2933_, v_idx_2934_);
v___x_2941_ = lean_uint8_dec_eq(v_got_2940_, v___x_2939_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2942_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk___closed__1));
v___x_2943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2943_, 0, v_a_2932_);
lean_ctor_set(v___x_2943_, 1, v___x_2942_);
return v___x_2943_;
}
else
{
lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2954_; 
lean_inc(v_idx_2934_);
lean_inc_ref(v_array_2933_);
v_isSharedCheck_2954_ = !lean_is_exclusive(v_a_2932_);
if (v_isSharedCheck_2954_ == 0)
{
lean_object* v_unused_2955_; lean_object* v_unused_2956_; 
v_unused_2955_ = lean_ctor_get(v_a_2932_, 1);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_a_2932_, 0);
lean_dec(v_unused_2956_);
v___x_2945_ = v_a_2932_;
v_isShared_2946_ = v_isSharedCheck_2954_;
goto v_resetjp_2944_;
}
else
{
lean_dec(v_a_2932_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2954_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2950_; 
v___x_2947_ = lean_unsigned_to_nat(1u);
v___x_2948_ = lean_nat_add(v_idx_2934_, v___x_2947_);
lean_dec(v_idx_2934_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 1, v___x_2948_);
v___x_2950_ = v___x_2945_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v_array_2933_);
lean_ctor_set(v_reuseFailAlloc_2953_, 1, v___x_2948_);
v___x_2950_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; 
v___x_2951_ = lean_box(3);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2950_);
lean_ctor_set(v___x_2952_, 1, v___x_2951_);
return v___x_2952_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(lean_object* v_config_2960_, lean_object* v_a_2961_){
_start:
{
lean_object* v_array_2965_; lean_object* v_idx_2966_; lean_object* v___x_2967_; uint8_t v___x_2968_; 
v_array_2965_ = lean_ctor_get(v_a_2961_, 0);
v_idx_2966_ = lean_ctor_get(v_a_2961_, 1);
v___x_2967_ = lean_byte_array_size(v_array_2965_);
v___x_2968_ = lean_nat_dec_lt(v_idx_2966_, v___x_2967_);
if (v___x_2968_ == 0)
{
goto v___jp_2962_;
}
else
{
uint8_t v___x_2969_; uint8_t v___x_2970_; uint8_t v___x_2971_; 
v___x_2969_ = lean_byte_array_fget(v_array_2965_, v_idx_2966_);
v___x_2970_ = 47;
v___x_2971_ = lean_uint8_dec_eq(v___x_2969_, v___x_2970_);
if (v___x_2971_ == 0)
{
goto v___jp_2962_;
}
else
{
lean_object* v___x_2972_; 
lean_inc_ref(v_a_2961_);
v___x_2972_ = l_Std_Http_URI_Parser_parsePath(v_config_2960_, v___x_2971_, v___x_2971_, v_a_2961_);
if (lean_obj_tag(v___x_2972_) == 0)
{
lean_object* v_pos_2973_; lean_object* v_res_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3019_; 
v_pos_2973_ = lean_ctor_get(v___x_2972_, 0);
v_res_2974_ = lean_ctor_get(v___x_2972_, 1);
v_isSharedCheck_3019_ = !lean_is_exclusive(v___x_2972_);
if (v_isSharedCheck_3019_ == 0)
{
v___x_2976_ = v___x_2972_;
v_isShared_2977_ = v_isSharedCheck_3019_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_res_2974_);
lean_inc(v_pos_2973_);
lean_dec(v___x_2972_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3019_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v_pos_2979_; lean_object* v_res_2980_; lean_object* v_array_2985_; lean_object* v_idx_2986_; lean_object* v_pos_2988_; lean_object* v_idx_2989_; lean_object* v_err_2990_; lean_object* v___x_2994_; uint8_t v___x_2995_; 
v_array_2985_ = lean_ctor_get(v_pos_2973_, 0);
v_idx_2986_ = lean_ctor_get(v_pos_2973_, 1);
lean_inc(v_idx_2986_);
v___x_2994_ = lean_byte_array_size(v_array_2985_);
v___x_2995_ = lean_nat_dec_lt(v_idx_2986_, v___x_2994_);
if (v___x_2995_ == 0)
{
lean_object* v___x_2996_; 
v___x_2996_ = lean_box(0);
lean_inc(v_idx_2986_);
v_pos_2988_ = v_pos_2973_;
v_idx_2989_ = v_idx_2986_;
v_err_2990_ = v___x_2996_;
goto v___jp_2987_;
}
else
{
uint8_t v___x_2997_; uint8_t v_got_2998_; uint8_t v___x_2999_; 
v___x_2997_ = 63;
v_got_2998_ = lean_byte_array_fget(v_array_2985_, v_idx_2986_);
v___x_2999_ = lean_uint8_dec_eq(v_got_2998_, v___x_2997_);
if (v___x_2999_ == 0)
{
lean_object* v___x_3000_; 
v___x_3000_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_2986_);
v_pos_2988_ = v_pos_2973_;
v_idx_2989_ = v_idx_2986_;
v_err_2990_ = v___x_3000_;
goto v___jp_2987_;
}
else
{
lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3016_; 
lean_inc_ref(v_array_2985_);
v_isSharedCheck_3016_ = !lean_is_exclusive(v_pos_2973_);
if (v_isSharedCheck_3016_ == 0)
{
lean_object* v_unused_3017_; lean_object* v_unused_3018_; 
v_unused_3017_ = lean_ctor_get(v_pos_2973_, 1);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_pos_2973_, 0);
lean_dec(v_unused_3018_);
v___x_3002_ = v_pos_2973_;
v_isShared_3003_ = v_isSharedCheck_3016_;
goto v_resetjp_3001_;
}
else
{
lean_dec(v_pos_2973_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3016_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3007_; 
v___x_3004_ = lean_unsigned_to_nat(1u);
v___x_3005_ = lean_nat_add(v_idx_2986_, v___x_3004_);
if (v_isShared_3003_ == 0)
{
lean_ctor_set(v___x_3002_, 1, v___x_3005_);
v___x_3007_ = v___x_3002_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_array_2985_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v___x_3005_);
v___x_3007_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
lean_object* v___x_3008_; 
v___x_3008_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_2960_, v___x_3007_);
if (lean_obj_tag(v___x_3008_) == 0)
{
lean_object* v_pos_3009_; lean_object* v_res_3010_; lean_object* v___x_3011_; 
lean_dec(v_idx_2986_);
lean_dec_ref(v_a_2961_);
v_pos_3009_ = lean_ctor_get(v___x_3008_, 0);
lean_inc(v_pos_3009_);
v_res_3010_ = lean_ctor_get(v___x_3008_, 1);
lean_inc(v_res_3010_);
lean_dec_ref_known(v___x_3008_, 2);
v___x_3011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3011_, 0, v_res_3010_);
v_pos_2979_ = v_pos_3009_;
v_res_2980_ = v___x_3011_;
goto v___jp_2978_;
}
else
{
lean_object* v_pos_3012_; lean_object* v_err_3013_; lean_object* v_idx_3014_; 
v_pos_3012_ = lean_ctor_get(v___x_3008_, 0);
lean_inc(v_pos_3012_);
v_err_3013_ = lean_ctor_get(v___x_3008_, 1);
lean_inc(v_err_3013_);
lean_dec_ref_known(v___x_3008_, 2);
v_idx_3014_ = lean_ctor_get(v_pos_3012_, 1);
lean_inc(v_idx_3014_);
v_pos_2988_ = v_pos_3012_;
v_idx_2989_ = v_idx_3014_;
v_err_2990_ = v_err_3013_;
goto v___jp_2987_;
}
}
}
}
}
v___jp_2978_:
{
lean_object* v___x_2981_; lean_object* v___x_2983_; 
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v_res_2974_);
lean_ctor_set(v___x_2981_, 1, v_res_2980_);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_2981_);
lean_ctor_set(v___x_2976_, 0, v_pos_2979_);
v___x_2983_ = v___x_2976_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v_pos_2979_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v___x_2981_);
v___x_2983_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
return v___x_2983_;
}
}
v___jp_2987_:
{
uint8_t v___x_2991_; 
v___x_2991_ = lean_nat_dec_eq(v_idx_2986_, v_idx_2989_);
lean_dec(v_idx_2989_);
lean_dec(v_idx_2986_);
if (v___x_2991_ == 0)
{
lean_object* v___x_2992_; 
lean_dec_ref(v_pos_2988_);
lean_del_object(v___x_2976_);
lean_dec(v_res_2974_);
v___x_2992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2992_, 0, v_a_2961_);
lean_ctor_set(v___x_2992_, 1, v_err_2990_);
return v___x_2992_;
}
else
{
lean_object* v___x_2993_; 
lean_dec(v_err_2990_);
lean_dec_ref(v_a_2961_);
v___x_2993_ = lean_box(0);
v_pos_2979_ = v_pos_2988_;
v_res_2980_ = v___x_2993_;
goto v___jp_2978_;
}
}
}
}
else
{
lean_object* v_err_3020_; lean_object* v___x_3022_; uint8_t v_isShared_3023_; uint8_t v_isSharedCheck_3027_; 
v_err_3020_ = lean_ctor_get(v___x_2972_, 1);
v_isSharedCheck_3027_ = !lean_is_exclusive(v___x_2972_);
if (v_isSharedCheck_3027_ == 0)
{
lean_object* v_unused_3028_; 
v_unused_3028_ = lean_ctor_get(v___x_2972_, 0);
lean_dec(v_unused_3028_);
v___x_3022_ = v___x_2972_;
v_isShared_3023_ = v_isSharedCheck_3027_;
goto v_resetjp_3021_;
}
else
{
lean_inc(v_err_3020_);
lean_dec(v___x_2972_);
v___x_3022_ = lean_box(0);
v_isShared_3023_ = v_isSharedCheck_3027_;
goto v_resetjp_3021_;
}
v_resetjp_3021_:
{
lean_object* v___x_3025_; 
if (v_isShared_3023_ == 0)
{
lean_ctor_set(v___x_3022_, 0, v_a_2961_);
v___x_3025_ = v___x_3022_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v_a_2961_);
lean_ctor_set(v_reuseFailAlloc_3026_, 1, v_err_3020_);
v___x_3025_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
return v___x_3025_;
}
}
}
}
}
v___jp_2962_:
{
lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2963_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___closed__1));
v___x_2964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2964_, 0, v_a_2961_);
lean_ctor_set(v___x_2964_, 1, v___x_2963_);
return v___x_2964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin___boxed(lean_object* v_config_3029_, lean_object* v_a_3030_){
_start:
{
lean_object* v_res_3031_; 
v_res_3031_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(v_config_3029_, v_a_3030_);
lean_dec_ref(v_config_3029_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(lean_object* v_scheme_3037_, lean_object* v_authority_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2));
v___x_3052_ = lean_string_dec_eq(v_scheme_3037_, v___x_3051_);
if (v___x_3052_ == 0)
{
lean_object* v___x_3053_; uint8_t v___x_3054_; 
v___x_3053_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3));
v___x_3054_ = lean_string_dec_eq(v_scheme_3037_, v___x_3053_);
if (v___x_3054_ == 0)
{
goto v___jp_3040_;
}
else
{
goto v___jp_3046_;
}
}
else
{
goto v___jp_3046_;
}
v___jp_3040_:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3041_ = lean_box(0);
v___x_3042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3042_, 0, v_a_3039_);
lean_ctor_set(v___x_3042_, 1, v___x_3041_);
return v___x_3042_;
}
v___jp_3043_:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3044_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__1));
v___x_3045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3045_, 0, v_a_3039_);
lean_ctor_set(v___x_3045_, 1, v___x_3044_);
return v___x_3045_;
}
v___jp_3046_:
{
if (lean_obj_tag(v_authority_3038_) == 0)
{
goto v___jp_3043_;
}
else
{
lean_object* v_val_3047_; lean_object* v_host_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; 
v_val_3047_ = lean_ctor_get(v_authority_3038_, 0);
v_host_3048_ = lean_ctor_get(v_val_3047_, 1);
v___x_3049_ = lean_box(3);
v___x_3050_ = l_Std_Http_URI_instBEqHost_beq(v_host_3048_, v___x_3049_);
if (v___x_3050_ == 0)
{
goto v___jp_3040_;
}
else
{
goto v___jp_3043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___boxed(lean_object* v_scheme_3055_, lean_object* v_authority_3056_, lean_object* v_a_3057_){
_start:
{
lean_object* v_res_3058_; 
v_res_3058_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_scheme_3055_, v_authority_3056_, v_a_3057_);
lean_dec(v_authority_3056_);
lean_dec_ref(v_scheme_3055_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(lean_object* v_config_3059_, lean_object* v_scheme_3060_, lean_object* v_a_3061_){
_start:
{
lean_object* v_array_3062_; lean_object* v_idx_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; 
v_array_3062_ = lean_ctor_get(v_a_3061_, 0);
v_idx_3063_ = lean_ctor_get(v_a_3061_, 1);
v___x_3064_ = lean_byte_array_size(v_array_3062_);
v___x_3065_ = lean_nat_dec_lt(v_idx_3063_, v___x_3064_);
if (v___x_3065_ == 0)
{
lean_object* v___x_3066_; lean_object* v___x_3067_; 
lean_dec_ref(v_scheme_3060_);
v___x_3066_ = lean_box(0);
v___x_3067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3067_, 0, v_a_3061_);
lean_ctor_set(v___x_3067_, 1, v___x_3066_);
return v___x_3067_;
}
else
{
uint8_t v___x_3068_; uint8_t v_got_3069_; uint8_t v___x_3070_; 
v___x_3068_ = 58;
v_got_3069_ = lean_byte_array_fget(v_array_3062_, v_idx_3063_);
v___x_3070_ = lean_uint8_dec_eq(v_got_3069_, v___x_3068_);
if (v___x_3070_ == 0)
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
lean_dec_ref(v_scheme_3060_);
v___x_3071_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v___x_3072_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3072_, 0, v_a_3061_);
lean_ctor_set(v___x_3072_, 1, v___x_3071_);
return v___x_3072_;
}
else
{
lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3159_; 
lean_inc(v_idx_3063_);
lean_inc_ref(v_array_3062_);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_a_3061_);
if (v_isSharedCheck_3159_ == 0)
{
lean_object* v_unused_3160_; lean_object* v_unused_3161_; 
v_unused_3160_ = lean_ctor_get(v_a_3061_, 1);
lean_dec(v_unused_3160_);
v_unused_3161_ = lean_ctor_get(v_a_3061_, 0);
lean_dec(v_unused_3161_);
v___x_3074_ = v_a_3061_;
v_isShared_3075_ = v_isSharedCheck_3159_;
goto v_resetjp_3073_;
}
else
{
lean_dec(v_a_3061_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3159_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3079_; 
v___x_3076_ = lean_unsigned_to_nat(1u);
v___x_3077_ = lean_nat_add(v_idx_3063_, v___x_3076_);
lean_dec(v_idx_3063_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 1, v___x_3077_);
v___x_3079_ = v___x_3074_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_array_3062_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v___x_3077_);
v___x_3079_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
lean_object* v___x_3080_; 
v___x_3080_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3059_, v___x_3079_);
if (lean_obj_tag(v___x_3080_) == 0)
{
lean_object* v_res_3081_; lean_object* v_pos_3082_; lean_object* v___x_3084_; uint8_t v_isShared_3085_; uint8_t v_isSharedCheck_3148_; 
v_res_3081_ = lean_ctor_get(v___x_3080_, 1);
v_pos_3082_ = lean_ctor_get(v___x_3080_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3080_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3084_ = v___x_3080_;
v_isShared_3085_ = v_isSharedCheck_3148_;
goto v_resetjp_3083_;
}
else
{
lean_inc(v_res_3081_);
lean_inc(v_pos_3082_);
lean_dec(v___x_3080_);
v___x_3084_ = lean_box(0);
v_isShared_3085_ = v_isSharedCheck_3148_;
goto v_resetjp_3083_;
}
v_resetjp_3083_:
{
lean_object* v_fst_3086_; lean_object* v_snd_3087_; lean_object* v_pos_3089_; lean_object* v_res_3090_; lean_object* v_array_3113_; lean_object* v_idx_3114_; lean_object* v_pos_3116_; lean_object* v_idx_3117_; lean_object* v_err_3118_; lean_object* v___x_3124_; uint8_t v___x_3125_; 
v_fst_3086_ = lean_ctor_get(v_res_3081_, 0);
lean_inc(v_fst_3086_);
v_snd_3087_ = lean_ctor_get(v_res_3081_, 1);
lean_inc(v_snd_3087_);
lean_dec(v_res_3081_);
v_array_3113_ = lean_ctor_get(v_pos_3082_, 0);
v_idx_3114_ = lean_ctor_get(v_pos_3082_, 1);
lean_inc(v_idx_3114_);
v___x_3124_ = lean_byte_array_size(v_array_3113_);
v___x_3125_ = lean_nat_dec_lt(v_idx_3114_, v___x_3124_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; 
v___x_3126_ = lean_box(0);
lean_inc(v_idx_3114_);
v_pos_3116_ = v_pos_3082_;
v_idx_3117_ = v_idx_3114_;
v_err_3118_ = v___x_3126_;
goto v___jp_3115_;
}
else
{
uint8_t v___x_3127_; uint8_t v_got_3128_; uint8_t v___x_3129_; 
v___x_3127_ = 63;
v_got_3128_ = lean_byte_array_fget(v_array_3113_, v_idx_3114_);
v___x_3129_ = lean_uint8_dec_eq(v_got_3128_, v___x_3127_);
if (v___x_3129_ == 0)
{
lean_object* v___x_3130_; 
v___x_3130_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3114_);
v_pos_3116_ = v_pos_3082_;
v_idx_3117_ = v_idx_3114_;
v_err_3118_ = v___x_3130_;
goto v___jp_3115_;
}
else
{
lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3145_; 
lean_inc_ref(v_array_3113_);
v_isSharedCheck_3145_ = !lean_is_exclusive(v_pos_3082_);
if (v_isSharedCheck_3145_ == 0)
{
lean_object* v_unused_3146_; lean_object* v_unused_3147_; 
v_unused_3146_ = lean_ctor_get(v_pos_3082_, 1);
lean_dec(v_unused_3146_);
v_unused_3147_ = lean_ctor_get(v_pos_3082_, 0);
lean_dec(v_unused_3147_);
v___x_3132_ = v_pos_3082_;
v_isShared_3133_ = v_isSharedCheck_3145_;
goto v_resetjp_3131_;
}
else
{
lean_dec(v_pos_3082_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3145_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3134_; lean_object* v___x_3136_; 
v___x_3134_ = lean_nat_add(v_idx_3114_, v___x_3076_);
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 1, v___x_3134_);
v___x_3136_ = v___x_3132_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v_array_3113_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v___x_3134_);
v___x_3136_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3137_; 
v___x_3137_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3059_, v___x_3136_);
if (lean_obj_tag(v___x_3137_) == 0)
{
lean_object* v_pos_3138_; lean_object* v_res_3139_; lean_object* v___x_3140_; 
lean_dec(v_idx_3114_);
lean_del_object(v___x_3084_);
v_pos_3138_ = lean_ctor_get(v___x_3137_, 0);
lean_inc(v_pos_3138_);
v_res_3139_ = lean_ctor_get(v___x_3137_, 1);
lean_inc(v_res_3139_);
lean_dec_ref_known(v___x_3137_, 2);
v___x_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3140_, 0, v_res_3139_);
v_pos_3089_ = v_pos_3138_;
v_res_3090_ = v___x_3140_;
goto v___jp_3088_;
}
else
{
lean_object* v_pos_3141_; lean_object* v_err_3142_; lean_object* v_idx_3143_; 
v_pos_3141_ = lean_ctor_get(v___x_3137_, 0);
lean_inc(v_pos_3141_);
v_err_3142_ = lean_ctor_get(v___x_3137_, 1);
lean_inc(v_err_3142_);
lean_dec_ref_known(v___x_3137_, 2);
v_idx_3143_ = lean_ctor_get(v_pos_3141_, 1);
lean_inc(v_idx_3143_);
v_pos_3116_ = v_pos_3141_;
v_idx_3117_ = v_idx_3143_;
v_err_3118_ = v_err_3142_;
goto v___jp_3115_;
}
}
}
}
}
v___jp_3088_:
{
lean_object* v___x_3091_; 
v___x_3091_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_scheme_3060_, v_fst_3086_, v_pos_3089_);
if (lean_obj_tag(v___x_3091_) == 0)
{
lean_object* v_pos_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3102_; 
v_pos_3092_ = lean_ctor_get(v___x_3091_, 0);
v_isSharedCheck_3102_ = !lean_is_exclusive(v___x_3091_);
if (v_isSharedCheck_3102_ == 0)
{
lean_object* v_unused_3103_; 
v_unused_3103_ = lean_ctor_get(v___x_3091_, 1);
lean_dec(v_unused_3103_);
v___x_3094_ = v___x_3091_;
v_isShared_3095_ = v_isSharedCheck_3102_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_pos_3092_);
lean_dec(v___x_3091_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3102_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3100_; 
v___x_3096_ = lean_box(0);
v___x_3097_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3097_, 0, v_scheme_3060_);
lean_ctor_set(v___x_3097_, 1, v_fst_3086_);
lean_ctor_set(v___x_3097_, 2, v_snd_3087_);
lean_ctor_set(v___x_3097_, 3, v_res_3090_);
lean_ctor_set(v___x_3097_, 4, v___x_3096_);
v___x_3098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3098_, 0, v___x_3097_);
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 1, v___x_3098_);
v___x_3100_ = v___x_3094_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v_pos_3092_);
lean_ctor_set(v_reuseFailAlloc_3101_, 1, v___x_3098_);
v___x_3100_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
return v___x_3100_;
}
}
}
else
{
lean_object* v_pos_3104_; lean_object* v_err_3105_; lean_object* v___x_3107_; uint8_t v_isShared_3108_; uint8_t v_isSharedCheck_3112_; 
lean_dec(v_res_3090_);
lean_dec(v_snd_3087_);
lean_dec(v_fst_3086_);
lean_dec_ref(v_scheme_3060_);
v_pos_3104_ = lean_ctor_get(v___x_3091_, 0);
v_err_3105_ = lean_ctor_get(v___x_3091_, 1);
v_isSharedCheck_3112_ = !lean_is_exclusive(v___x_3091_);
if (v_isSharedCheck_3112_ == 0)
{
v___x_3107_ = v___x_3091_;
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
else
{
lean_inc(v_err_3105_);
lean_inc(v_pos_3104_);
lean_dec(v___x_3091_);
v___x_3107_ = lean_box(0);
v_isShared_3108_ = v_isSharedCheck_3112_;
goto v_resetjp_3106_;
}
v_resetjp_3106_:
{
lean_object* v___x_3110_; 
if (v_isShared_3108_ == 0)
{
v___x_3110_ = v___x_3107_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_pos_3104_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_err_3105_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
}
}
v___jp_3115_:
{
uint8_t v___x_3119_; 
v___x_3119_ = lean_nat_dec_eq(v_idx_3114_, v_idx_3117_);
lean_dec(v_idx_3117_);
lean_dec(v_idx_3114_);
if (v___x_3119_ == 0)
{
lean_object* v___x_3121_; 
lean_dec(v_snd_3087_);
lean_dec(v_fst_3086_);
lean_dec_ref(v_scheme_3060_);
if (v_isShared_3085_ == 0)
{
lean_ctor_set_tag(v___x_3084_, 1);
lean_ctor_set(v___x_3084_, 1, v_err_3118_);
lean_ctor_set(v___x_3084_, 0, v_pos_3116_);
v___x_3121_ = v___x_3084_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_pos_3116_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v_err_3118_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
else
{
lean_object* v___x_3123_; 
lean_dec(v_err_3118_);
lean_del_object(v___x_3084_);
v___x_3123_ = lean_box(0);
v_pos_3089_ = v_pos_3116_;
v_res_3090_ = v___x_3123_;
goto v___jp_3088_;
}
}
}
}
else
{
lean_object* v_pos_3149_; lean_object* v_err_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3157_; 
lean_dec_ref(v_scheme_3060_);
v_pos_3149_ = lean_ctor_get(v___x_3080_, 0);
v_err_3150_ = lean_ctor_get(v___x_3080_, 1);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___x_3080_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3152_ = v___x_3080_;
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_err_3150_);
lean_inc(v_pos_3149_);
lean_dec(v___x_3080_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3155_; 
if (v_isShared_3153_ == 0)
{
v___x_3155_ = v___x_3152_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_pos_3149_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v_err_3150_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
return v___x_3155_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme___boxed(lean_object* v_config_3162_, lean_object* v_scheme_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(v_config_3162_, v_scheme_3163_, v_a_3164_);
lean_dec_ref(v_config_3162_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(lean_object* v_config_3172_, lean_object* v_a_3173_){
_start:
{
lean_object* v___x_3177_; 
lean_inc_ref(v_a_3173_);
v___x_3177_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3172_, v_a_3173_);
if (lean_obj_tag(v___x_3177_) == 0)
{
lean_object* v_pos_3178_; lean_object* v_res_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3293_; 
v_pos_3178_ = lean_ctor_get(v___x_3177_, 0);
v_res_3179_ = lean_ctor_get(v___x_3177_, 1);
v_isSharedCheck_3293_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3181_ = v___x_3177_;
v_isShared_3182_ = v_isSharedCheck_3293_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_res_3179_);
lean_inc(v_pos_3178_);
lean_dec(v___x_3177_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3293_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v_pos_3186_; lean_object* v_res_3187_; lean_object* v_idx_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v_pos_3214_; lean_object* v_idx_3215_; lean_object* v_err_3216_; lean_object* v___x_3287_; uint8_t v___x_3288_; 
v___x_3287_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__2));
v___x_3288_ = lean_string_dec_eq(v_res_3179_, v___x_3287_);
if (v___x_3288_ == 0)
{
lean_object* v___x_3289_; uint8_t v___x_3290_; 
v___x_3289_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost___closed__3));
v___x_3290_ = lean_string_dec_eq(v_res_3179_, v___x_3289_);
if (v___x_3290_ == 0)
{
lean_object* v___x_3291_; lean_object* v___x_3292_; 
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
lean_dec(v_pos_3178_);
v___x_3291_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__3));
v___x_3292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3292_, 0, v_a_3173_);
lean_ctor_set(v___x_3292_, 1, v___x_3291_);
return v___x_3292_;
}
else
{
goto v___jp_3222_;
}
}
else
{
goto v___jp_3222_;
}
v___jp_3183_:
{
lean_object* v___x_3188_; 
v___x_3188_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_requireHttpHost(v_res_3179_, v___y_3185_, v_pos_3186_);
if (lean_obj_tag(v___x_3188_) == 0)
{
lean_object* v_pos_3189_; lean_object* v___x_3191_; uint8_t v_isShared_3192_; uint8_t v_isSharedCheck_3199_; 
lean_dec_ref(v_a_3173_);
v_pos_3189_ = lean_ctor_get(v___x_3188_, 0);
v_isSharedCheck_3199_ = !lean_is_exclusive(v___x_3188_);
if (v_isSharedCheck_3199_ == 0)
{
lean_object* v_unused_3200_; 
v_unused_3200_ = lean_ctor_get(v___x_3188_, 1);
lean_dec(v_unused_3200_);
v___x_3191_ = v___x_3188_;
v_isShared_3192_ = v_isSharedCheck_3199_;
goto v_resetjp_3190_;
}
else
{
lean_inc(v_pos_3189_);
lean_dec(v___x_3188_);
v___x_3191_ = lean_box(0);
v_isShared_3192_ = v_isSharedCheck_3199_;
goto v_resetjp_3190_;
}
v_resetjp_3190_:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3197_; 
v___x_3193_ = lean_box(0);
v___x_3194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3194_, 0, v_res_3179_);
lean_ctor_set(v___x_3194_, 1, v___y_3185_);
lean_ctor_set(v___x_3194_, 2, v___y_3184_);
lean_ctor_set(v___x_3194_, 3, v_res_3187_);
lean_ctor_set(v___x_3194_, 4, v___x_3193_);
v___x_3195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3194_);
if (v_isShared_3192_ == 0)
{
lean_ctor_set(v___x_3191_, 1, v___x_3195_);
v___x_3197_ = v___x_3191_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_pos_3189_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v___x_3195_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
else
{
lean_object* v_err_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3208_; 
lean_dec(v_res_3187_);
lean_dec(v___y_3185_);
lean_dec_ref(v___y_3184_);
lean_dec(v_res_3179_);
v_err_3201_ = lean_ctor_get(v___x_3188_, 1);
v_isSharedCheck_3208_ = !lean_is_exclusive(v___x_3188_);
if (v_isSharedCheck_3208_ == 0)
{
lean_object* v_unused_3209_; 
v_unused_3209_ = lean_ctor_get(v___x_3188_, 0);
lean_dec(v_unused_3209_);
v___x_3203_ = v___x_3188_;
v_isShared_3204_ = v_isSharedCheck_3208_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_err_3201_);
lean_dec(v___x_3188_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3208_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3206_; 
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 0, v_a_3173_);
v___x_3206_ = v___x_3203_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_a_3173_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_err_3201_);
v___x_3206_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
return v___x_3206_;
}
}
}
}
v___jp_3210_:
{
uint8_t v___x_3217_; 
v___x_3217_ = lean_nat_dec_eq(v_idx_3211_, v_idx_3215_);
lean_dec(v_idx_3215_);
lean_dec(v_idx_3211_);
if (v___x_3217_ == 0)
{
lean_object* v___x_3219_; 
lean_dec_ref(v_pos_3214_);
lean_dec(v___y_3213_);
lean_dec_ref(v___y_3212_);
lean_dec(v_res_3179_);
if (v_isShared_3182_ == 0)
{
lean_ctor_set_tag(v___x_3181_, 1);
lean_ctor_set(v___x_3181_, 1, v_err_3216_);
lean_ctor_set(v___x_3181_, 0, v_a_3173_);
v___x_3219_ = v___x_3181_;
goto v_reusejp_3218_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v_a_3173_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v_err_3216_);
v___x_3219_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3218_;
}
v_reusejp_3218_:
{
return v___x_3219_;
}
}
else
{
lean_object* v___x_3221_; 
lean_dec(v_err_3216_);
lean_del_object(v___x_3181_);
v___x_3221_ = lean_box(0);
v___y_3184_ = v___y_3212_;
v___y_3185_ = v___y_3213_;
v_pos_3186_ = v_pos_3214_;
v_res_3187_ = v___x_3221_;
goto v___jp_3183_;
}
}
v___jp_3222_:
{
lean_object* v_array_3223_; lean_object* v_idx_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3286_; 
v_array_3223_ = lean_ctor_get(v_pos_3178_, 0);
v_idx_3224_ = lean_ctor_get(v_pos_3178_, 1);
v_isSharedCheck_3286_ = !lean_is_exclusive(v_pos_3178_);
if (v_isSharedCheck_3286_ == 0)
{
v___x_3226_ = v_pos_3178_;
v_isShared_3227_ = v_isSharedCheck_3286_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_idx_3224_);
lean_inc(v_array_3223_);
lean_dec(v_pos_3178_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3286_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3228_; uint8_t v___x_3229_; 
v___x_3228_ = lean_byte_array_size(v_array_3223_);
v___x_3229_ = lean_nat_dec_lt(v_idx_3224_, v___x_3228_);
if (v___x_3229_ == 0)
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
lean_del_object(v___x_3226_);
lean_dec(v_idx_3224_);
lean_dec_ref(v_array_3223_);
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
v___x_3230_ = lean_box(0);
v___x_3231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3231_, 0, v_a_3173_);
lean_ctor_set(v___x_3231_, 1, v___x_3230_);
return v___x_3231_;
}
else
{
uint8_t v___x_3232_; uint8_t v_got_3233_; uint8_t v___x_3234_; 
v___x_3232_ = 58;
v_got_3233_ = lean_byte_array_fget(v_array_3223_, v_idx_3224_);
v___x_3234_ = lean_uint8_dec_eq(v_got_3233_, v___x_3232_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3235_; lean_object* v___x_3236_; 
lean_del_object(v___x_3226_);
lean_dec(v_idx_3224_);
lean_dec_ref(v_array_3223_);
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
v___x_3235_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v___x_3236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3236_, 0, v_a_3173_);
lean_ctor_set(v___x_3236_, 1, v___x_3235_);
return v___x_3236_;
}
else
{
lean_object* v___x_3237_; lean_object* v___x_3238_; uint8_t v___x_3239_; 
v___x_3237_ = lean_unsigned_to_nat(1u);
v___x_3238_ = lean_nat_add(v_idx_3224_, v___x_3237_);
lean_dec(v_idx_3224_);
v___x_3239_ = lean_nat_dec_lt(v___x_3238_, v___x_3228_);
if (v___x_3239_ == 0)
{
lean_dec(v___x_3238_);
lean_del_object(v___x_3226_);
lean_dec_ref(v_array_3223_);
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
goto v___jp_3174_;
}
else
{
uint8_t v___x_3240_; uint8_t v___x_3241_; uint8_t v___x_3242_; 
v___x_3240_ = lean_byte_array_fget(v_array_3223_, v___x_3238_);
v___x_3241_ = 47;
v___x_3242_ = lean_uint8_dec_eq(v___x_3240_, v___x_3241_);
if (v___x_3242_ == 0)
{
lean_dec(v___x_3238_);
lean_del_object(v___x_3226_);
lean_dec_ref(v_array_3223_);
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
goto v___jp_3174_;
}
else
{
lean_object* v___x_3244_; 
if (v_isShared_3227_ == 0)
{
lean_ctor_set(v___x_3226_, 1, v___x_3238_);
v___x_3244_ = v___x_3226_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v_array_3223_);
lean_ctor_set(v_reuseFailAlloc_3285_, 1, v___x_3238_);
v___x_3244_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
lean_object* v___x_3245_; 
v___x_3245_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3172_, v___x_3244_);
if (lean_obj_tag(v___x_3245_) == 0)
{
lean_object* v_res_3246_; lean_object* v_pos_3247_; lean_object* v_fst_3248_; lean_object* v_snd_3249_; lean_object* v_array_3250_; lean_object* v_idx_3251_; lean_object* v___x_3252_; uint8_t v___x_3253_; 
v_res_3246_ = lean_ctor_get(v___x_3245_, 1);
lean_inc(v_res_3246_);
v_pos_3247_ = lean_ctor_get(v___x_3245_, 0);
lean_inc(v_pos_3247_);
lean_dec_ref_known(v___x_3245_, 2);
v_fst_3248_ = lean_ctor_get(v_res_3246_, 0);
lean_inc(v_fst_3248_);
v_snd_3249_ = lean_ctor_get(v_res_3246_, 1);
lean_inc(v_snd_3249_);
lean_dec(v_res_3246_);
v_array_3250_ = lean_ctor_get(v_pos_3247_, 0);
v_idx_3251_ = lean_ctor_get(v_pos_3247_, 1);
lean_inc(v_idx_3251_);
v___x_3252_ = lean_byte_array_size(v_array_3250_);
v___x_3253_ = lean_nat_dec_lt(v_idx_3251_, v___x_3252_);
if (v___x_3253_ == 0)
{
lean_object* v___x_3254_; 
v___x_3254_ = lean_box(0);
lean_inc(v_idx_3251_);
v_idx_3211_ = v_idx_3251_;
v___y_3212_ = v_snd_3249_;
v___y_3213_ = v_fst_3248_;
v_pos_3214_ = v_pos_3247_;
v_idx_3215_ = v_idx_3251_;
v_err_3216_ = v___x_3254_;
goto v___jp_3210_;
}
else
{
uint8_t v___x_3255_; uint8_t v_got_3256_; uint8_t v___x_3257_; 
v___x_3255_ = 63;
v_got_3256_ = lean_byte_array_fget(v_array_3250_, v_idx_3251_);
v___x_3257_ = lean_uint8_dec_eq(v_got_3256_, v___x_3255_);
if (v___x_3257_ == 0)
{
lean_object* v___x_3258_; 
v___x_3258_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3251_);
v_idx_3211_ = v_idx_3251_;
v___y_3212_ = v_snd_3249_;
v___y_3213_ = v_fst_3248_;
v_pos_3214_ = v_pos_3247_;
v_idx_3215_ = v_idx_3251_;
v_err_3216_ = v___x_3258_;
goto v___jp_3210_;
}
else
{
lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3273_; 
lean_inc_ref(v_array_3250_);
v_isSharedCheck_3273_ = !lean_is_exclusive(v_pos_3247_);
if (v_isSharedCheck_3273_ == 0)
{
lean_object* v_unused_3274_; lean_object* v_unused_3275_; 
v_unused_3274_ = lean_ctor_get(v_pos_3247_, 1);
lean_dec(v_unused_3274_);
v_unused_3275_ = lean_ctor_get(v_pos_3247_, 0);
lean_dec(v_unused_3275_);
v___x_3260_ = v_pos_3247_;
v_isShared_3261_ = v_isSharedCheck_3273_;
goto v_resetjp_3259_;
}
else
{
lean_dec(v_pos_3247_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3273_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
lean_object* v___x_3262_; lean_object* v___x_3264_; 
v___x_3262_ = lean_nat_add(v_idx_3251_, v___x_3237_);
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 1, v___x_3262_);
v___x_3264_ = v___x_3260_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_array_3250_);
lean_ctor_set(v_reuseFailAlloc_3272_, 1, v___x_3262_);
v___x_3264_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3265_; 
v___x_3265_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3172_, v___x_3264_);
if (lean_obj_tag(v___x_3265_) == 0)
{
lean_object* v_pos_3266_; lean_object* v_res_3267_; lean_object* v___x_3268_; 
lean_dec(v_idx_3251_);
lean_del_object(v___x_3181_);
v_pos_3266_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_pos_3266_);
v_res_3267_ = lean_ctor_get(v___x_3265_, 1);
lean_inc(v_res_3267_);
lean_dec_ref_known(v___x_3265_, 2);
v___x_3268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3268_, 0, v_res_3267_);
v___y_3184_ = v_snd_3249_;
v___y_3185_ = v_fst_3248_;
v_pos_3186_ = v_pos_3266_;
v_res_3187_ = v___x_3268_;
goto v___jp_3183_;
}
else
{
lean_object* v_pos_3269_; lean_object* v_err_3270_; lean_object* v_idx_3271_; 
v_pos_3269_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_pos_3269_);
v_err_3270_ = lean_ctor_get(v___x_3265_, 1);
lean_inc(v_err_3270_);
lean_dec_ref_known(v___x_3265_, 2);
v_idx_3271_ = lean_ctor_get(v_pos_3269_, 1);
lean_inc(v_idx_3271_);
v_idx_3211_ = v_idx_3251_;
v___y_3212_ = v_snd_3249_;
v___y_3213_ = v_fst_3248_;
v_pos_3214_ = v_pos_3269_;
v_idx_3215_ = v_idx_3271_;
v_err_3216_ = v_err_3270_;
goto v___jp_3210_;
}
}
}
}
}
}
else
{
lean_object* v_err_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3283_; 
lean_del_object(v___x_3181_);
lean_dec(v_res_3179_);
v_err_3276_ = lean_ctor_get(v___x_3245_, 1);
v_isSharedCheck_3283_ = !lean_is_exclusive(v___x_3245_);
if (v_isSharedCheck_3283_ == 0)
{
lean_object* v_unused_3284_; 
v_unused_3284_ = lean_ctor_get(v___x_3245_, 0);
lean_dec(v_unused_3284_);
v___x_3278_ = v___x_3245_;
v_isShared_3279_ = v_isSharedCheck_3283_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_err_3276_);
lean_dec(v___x_3245_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3283_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v___x_3281_; 
if (v_isShared_3279_ == 0)
{
lean_ctor_set(v___x_3278_, 0, v_a_3173_);
v___x_3281_ = v___x_3278_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3282_; 
v_reuseFailAlloc_3282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3282_, 0, v_a_3173_);
lean_ctor_set(v_reuseFailAlloc_3282_, 1, v_err_3276_);
v___x_3281_ = v_reuseFailAlloc_3282_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
return v___x_3281_;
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
lean_object* v_err_3294_; lean_object* v___x_3296_; uint8_t v_isShared_3297_; uint8_t v_isSharedCheck_3301_; 
v_err_3294_ = lean_ctor_get(v___x_3177_, 1);
v_isSharedCheck_3301_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3301_ == 0)
{
lean_object* v_unused_3302_; 
v_unused_3302_ = lean_ctor_get(v___x_3177_, 0);
lean_dec(v_unused_3302_);
v___x_3296_ = v___x_3177_;
v_isShared_3297_ = v_isSharedCheck_3301_;
goto v_resetjp_3295_;
}
else
{
lean_inc(v_err_3294_);
lean_dec(v___x_3177_);
v___x_3296_ = lean_box(0);
v_isShared_3297_ = v_isSharedCheck_3301_;
goto v_resetjp_3295_;
}
v_resetjp_3295_:
{
lean_object* v___x_3299_; 
if (v_isShared_3297_ == 0)
{
lean_ctor_set(v___x_3296_, 0, v_a_3173_);
v___x_3299_ = v___x_3296_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3300_; 
v_reuseFailAlloc_3300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3300_, 0, v_a_3173_);
lean_ctor_set(v_reuseFailAlloc_3300_, 1, v_err_3294_);
v___x_3299_ = v_reuseFailAlloc_3300_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
return v___x_3299_;
}
}
}
v___jp_3174_:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___x_3175_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___closed__1));
v___x_3176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3176_, 0, v_a_3173_);
lean_ctor_set(v___x_3176_, 1, v___x_3175_);
return v___x_3176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp___boxed(lean_object* v_config_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v_res_3305_; 
v_res_3305_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(v_config_3303_, v_a_3304_);
lean_dec_ref(v_config_3303_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(lean_object* v_config_3306_, lean_object* v_a_3307_){
_start:
{
lean_object* v___x_3308_; 
lean_inc_ref(v_a_3307_);
v___x_3308_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3306_, v_a_3307_);
if (lean_obj_tag(v___x_3308_) == 0)
{
lean_object* v_pos_3309_; lean_object* v_res_3310_; lean_object* v___x_3311_; 
v_pos_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc(v_pos_3309_);
v_res_3310_ = lean_ctor_get(v___x_3308_, 1);
lean_inc(v_res_3310_);
lean_dec_ref_known(v___x_3308_, 2);
v___x_3311_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteFromScheme(v_config_3306_, v_res_3310_, v_pos_3309_);
if (lean_obj_tag(v___x_3311_) == 0)
{
lean_dec_ref(v_a_3307_);
return v___x_3311_;
}
else
{
lean_object* v_err_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3319_; 
v_err_3312_ = lean_ctor_get(v___x_3311_, 1);
v_isSharedCheck_3319_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3319_ == 0)
{
lean_object* v_unused_3320_; 
v_unused_3320_ = lean_ctor_get(v___x_3311_, 0);
lean_dec(v_unused_3320_);
v___x_3314_ = v___x_3311_;
v_isShared_3315_ = v_isSharedCheck_3319_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_err_3312_);
lean_dec(v___x_3311_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3319_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v___x_3317_; 
if (v_isShared_3315_ == 0)
{
lean_ctor_set(v___x_3314_, 0, v_a_3307_);
v___x_3317_ = v___x_3314_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3318_; 
v_reuseFailAlloc_3318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3318_, 0, v_a_3307_);
lean_ctor_set(v_reuseFailAlloc_3318_, 1, v_err_3312_);
v___x_3317_ = v_reuseFailAlloc_3318_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
return v___x_3317_;
}
}
}
}
else
{
lean_object* v_err_3321_; lean_object* v___x_3323_; uint8_t v_isShared_3324_; uint8_t v_isSharedCheck_3328_; 
v_err_3321_ = lean_ctor_get(v___x_3308_, 1);
v_isSharedCheck_3328_ = !lean_is_exclusive(v___x_3308_);
if (v_isSharedCheck_3328_ == 0)
{
lean_object* v_unused_3329_; 
v_unused_3329_ = lean_ctor_get(v___x_3308_, 0);
lean_dec(v_unused_3329_);
v___x_3323_ = v___x_3308_;
v_isShared_3324_ = v_isSharedCheck_3328_;
goto v_resetjp_3322_;
}
else
{
lean_inc(v_err_3321_);
lean_dec(v___x_3308_);
v___x_3323_ = lean_box(0);
v_isShared_3324_ = v_isSharedCheck_3328_;
goto v_resetjp_3322_;
}
v_resetjp_3322_:
{
lean_object* v___x_3326_; 
if (v_isShared_3324_ == 0)
{
lean_ctor_set(v___x_3323_, 0, v_a_3307_);
v___x_3326_ = v___x_3323_;
goto v_reusejp_3325_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v_a_3307_);
lean_ctor_set(v_reuseFailAlloc_3327_, 1, v_err_3321_);
v___x_3326_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3325_;
}
v_reusejp_3325_:
{
return v___x_3326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute___boxed(lean_object* v_config_3330_, lean_object* v_a_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(v_config_3330_, v_a_3331_);
lean_dec_ref(v_config_3330_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(lean_object* v_config_3333_, lean_object* v_a_3334_){
_start:
{
lean_object* v___x_3335_; 
lean_inc_ref(v_a_3334_);
v___x_3335_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_3333_, v_a_3334_);
if (lean_obj_tag(v___x_3335_) == 0)
{
lean_object* v_pos_3336_; lean_object* v_res_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3389_; 
v_pos_3336_ = lean_ctor_get(v___x_3335_, 0);
v_res_3337_ = lean_ctor_get(v___x_3335_, 1);
v_isSharedCheck_3389_ = !lean_is_exclusive(v___x_3335_);
if (v_isSharedCheck_3389_ == 0)
{
v___x_3339_ = v___x_3335_;
v_isShared_3340_ = v_isSharedCheck_3389_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_res_3337_);
lean_inc(v_pos_3336_);
lean_dec(v___x_3335_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3389_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v_array_3341_; lean_object* v_idx_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3388_; 
v_array_3341_ = lean_ctor_get(v_pos_3336_, 0);
v_idx_3342_ = lean_ctor_get(v_pos_3336_, 1);
v_isSharedCheck_3388_ = !lean_is_exclusive(v_pos_3336_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3344_ = v_pos_3336_;
v_isShared_3345_ = v_isSharedCheck_3388_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_idx_3342_);
lean_inc(v_array_3341_);
lean_dec(v_pos_3336_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3388_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3346_ = lean_byte_array_size(v_array_3341_);
v___x_3347_ = lean_nat_dec_lt(v_idx_3342_, v___x_3346_);
if (v___x_3347_ == 0)
{
lean_object* v___x_3348_; lean_object* v___x_3350_; 
lean_del_object(v___x_3344_);
lean_dec(v_idx_3342_);
lean_dec_ref(v_array_3341_);
lean_dec(v_res_3337_);
v___x_3348_ = lean_box(0);
if (v_isShared_3340_ == 0)
{
lean_ctor_set_tag(v___x_3339_, 1);
lean_ctor_set(v___x_3339_, 1, v___x_3348_);
lean_ctor_set(v___x_3339_, 0, v_a_3334_);
v___x_3350_ = v___x_3339_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v_a_3334_);
lean_ctor_set(v_reuseFailAlloc_3351_, 1, v___x_3348_);
v___x_3350_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
return v___x_3350_;
}
}
else
{
uint8_t v___x_3352_; uint8_t v_got_3353_; uint8_t v___x_3354_; 
v___x_3352_ = 58;
v_got_3353_ = lean_byte_array_fget(v_array_3341_, v_idx_3342_);
v___x_3354_ = lean_uint8_dec_eq(v_got_3353_, v___x_3352_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; lean_object* v___x_3357_; 
lean_del_object(v___x_3344_);
lean_dec(v_idx_3342_);
lean_dec_ref(v_array_3341_);
lean_dec(v_res_3337_);
v___x_3355_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
if (v_isShared_3340_ == 0)
{
lean_ctor_set_tag(v___x_3339_, 1);
lean_ctor_set(v___x_3339_, 1, v___x_3355_);
lean_ctor_set(v___x_3339_, 0, v_a_3334_);
v___x_3357_ = v___x_3339_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v_a_3334_);
lean_ctor_set(v_reuseFailAlloc_3358_, 1, v___x_3355_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
else
{
lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3362_; 
lean_del_object(v___x_3339_);
v___x_3359_ = lean_unsigned_to_nat(1u);
v___x_3360_ = lean_nat_add(v_idx_3342_, v___x_3359_);
lean_dec(v_idx_3342_);
if (v_isShared_3345_ == 0)
{
lean_ctor_set(v___x_3344_, 1, v___x_3360_);
v___x_3362_ = v___x_3344_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_array_3341_);
lean_ctor_set(v_reuseFailAlloc_3387_, 1, v___x_3360_);
v___x_3362_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
lean_object* v___x_3363_; 
v___x_3363_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_3362_);
if (lean_obj_tag(v___x_3363_) == 0)
{
lean_object* v_pos_3364_; lean_object* v_res_3365_; lean_object* v___x_3367_; uint8_t v_isShared_3368_; uint8_t v_isSharedCheck_3377_; 
lean_dec_ref(v_a_3334_);
v_pos_3364_ = lean_ctor_get(v___x_3363_, 0);
v_res_3365_ = lean_ctor_get(v___x_3363_, 1);
v_isSharedCheck_3377_ = !lean_is_exclusive(v___x_3363_);
if (v_isSharedCheck_3377_ == 0)
{
v___x_3367_ = v___x_3363_;
v_isShared_3368_ = v_isSharedCheck_3377_;
goto v_resetjp_3366_;
}
else
{
lean_inc(v_res_3365_);
lean_inc(v_pos_3364_);
lean_dec(v___x_3363_);
v___x_3367_ = lean_box(0);
v_isShared_3368_ = v_isSharedCheck_3377_;
goto v_resetjp_3366_;
}
v_resetjp_3366_:
{
lean_object* v___x_3369_; lean_object* v___x_3370_; uint16_t v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3375_; 
v___x_3369_ = lean_box(0);
v___x_3370_ = lean_alloc_ctor(2, 0, 2);
v___x_3371_ = lean_unbox(v_res_3365_);
lean_dec(v_res_3365_);
lean_ctor_set_uint16(v___x_3370_, 0, v___x_3371_);
v___x_3372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3372_, 0, v___x_3369_);
lean_ctor_set(v___x_3372_, 1, v_res_3337_);
lean_ctor_set(v___x_3372_, 2, v___x_3370_);
v___x_3373_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3372_);
if (v_isShared_3368_ == 0)
{
lean_ctor_set(v___x_3367_, 1, v___x_3373_);
v___x_3375_ = v___x_3367_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v_pos_3364_);
lean_ctor_set(v_reuseFailAlloc_3376_, 1, v___x_3373_);
v___x_3375_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
return v___x_3375_;
}
}
}
else
{
lean_object* v_err_3378_; lean_object* v___x_3380_; uint8_t v_isShared_3381_; uint8_t v_isSharedCheck_3385_; 
lean_dec(v_res_3337_);
v_err_3378_ = lean_ctor_get(v___x_3363_, 1);
v_isSharedCheck_3385_ = !lean_is_exclusive(v___x_3363_);
if (v_isSharedCheck_3385_ == 0)
{
lean_object* v_unused_3386_; 
v_unused_3386_ = lean_ctor_get(v___x_3363_, 0);
lean_dec(v_unused_3386_);
v___x_3380_ = v___x_3363_;
v_isShared_3381_ = v_isSharedCheck_3385_;
goto v_resetjp_3379_;
}
else
{
lean_inc(v_err_3378_);
lean_dec(v___x_3363_);
v___x_3380_ = lean_box(0);
v_isShared_3381_ = v_isSharedCheck_3385_;
goto v_resetjp_3379_;
}
v_resetjp_3379_:
{
lean_object* v___x_3383_; 
if (v_isShared_3381_ == 0)
{
lean_ctor_set(v___x_3380_, 0, v_a_3334_);
v___x_3383_ = v___x_3380_;
goto v_reusejp_3382_;
}
else
{
lean_object* v_reuseFailAlloc_3384_; 
v_reuseFailAlloc_3384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3384_, 0, v_a_3334_);
lean_ctor_set(v_reuseFailAlloc_3384_, 1, v_err_3378_);
v___x_3383_ = v_reuseFailAlloc_3384_;
goto v_reusejp_3382_;
}
v_reusejp_3382_:
{
return v___x_3383_;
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
lean_object* v_err_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3397_; 
v_err_3390_ = lean_ctor_get(v___x_3335_, 1);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3335_);
if (v_isSharedCheck_3397_ == 0)
{
lean_object* v_unused_3398_; 
v_unused_3398_ = lean_ctor_get(v___x_3335_, 0);
lean_dec(v_unused_3398_);
v___x_3392_ = v___x_3335_;
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_err_3390_);
lean_dec(v___x_3335_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
if (v_isShared_3393_ == 0)
{
lean_ctor_set(v___x_3392_, 0, v_a_3334_);
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_a_3334_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v_err_3390_);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority___boxed(lean_object* v_config_3399_, lean_object* v_a_3400_){
_start:
{
lean_object* v_res_3401_; 
v_res_3401_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(v_config_3399_, v_a_3400_);
lean_dec_ref(v_config_3399_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget(lean_object* v_config_3402_, lean_object* v_a_3403_){
_start:
{
lean_object* v___x_3404_; 
lean_inc_ref(v_a_3403_);
v___x_3404_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_asterisk(v_a_3403_);
if (lean_obj_tag(v___x_3404_) == 0)
{
lean_dec_ref(v_a_3403_);
return v___x_3404_;
}
else
{
lean_object* v_pos_3405_; lean_object* v_idx_3406_; lean_object* v_idx_3407_; uint8_t v___x_3408_; 
v_pos_3405_ = lean_ctor_get(v___x_3404_, 0);
v_idx_3406_ = lean_ctor_get(v_a_3403_, 1);
lean_inc(v_idx_3406_);
lean_dec_ref(v_a_3403_);
v_idx_3407_ = lean_ctor_get(v_pos_3405_, 1);
v___x_3408_ = lean_nat_dec_eq(v_idx_3406_, v_idx_3407_);
lean_dec(v_idx_3406_);
if (v___x_3408_ == 0)
{
return v___x_3404_;
}
else
{
lean_object* v___x_3409_; 
lean_inc(v_idx_3407_);
lean_inc(v_pos_3405_);
lean_dec_ref_known(v___x_3404_, 2);
v___x_3409_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_origin(v_config_3402_, v_pos_3405_);
if (lean_obj_tag(v___x_3409_) == 0)
{
lean_dec(v_idx_3407_);
return v___x_3409_;
}
else
{
lean_object* v_pos_3410_; lean_object* v_idx_3411_; uint8_t v___x_3412_; 
v_pos_3410_ = lean_ctor_get(v___x_3409_, 0);
v_idx_3411_ = lean_ctor_get(v_pos_3410_, 1);
v___x_3412_ = lean_nat_dec_eq(v_idx_3407_, v_idx_3411_);
lean_dec(v_idx_3407_);
if (v___x_3412_ == 0)
{
return v___x_3409_;
}
else
{
lean_object* v___x_3413_; 
lean_inc(v_idx_3411_);
lean_inc(v_pos_3410_);
lean_dec_ref_known(v___x_3409_, 2);
v___x_3413_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absoluteHttp(v_config_3402_, v_pos_3410_);
if (lean_obj_tag(v___x_3413_) == 0)
{
lean_dec(v_idx_3411_);
return v___x_3413_;
}
else
{
lean_object* v_pos_3414_; lean_object* v_idx_3415_; uint8_t v___x_3416_; 
v_pos_3414_ = lean_ctor_get(v___x_3413_, 0);
v_idx_3415_ = lean_ctor_get(v_pos_3414_, 1);
v___x_3416_ = lean_nat_dec_eq(v_idx_3411_, v_idx_3415_);
lean_dec(v_idx_3411_);
if (v___x_3416_ == 0)
{
return v___x_3413_;
}
else
{
lean_object* v___x_3417_; 
lean_inc(v_idx_3415_);
lean_inc(v_pos_3414_);
lean_dec_ref_known(v___x_3413_, 2);
v___x_3417_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_authority(v_config_3402_, v_pos_3414_);
if (lean_obj_tag(v___x_3417_) == 0)
{
lean_dec(v_idx_3415_);
return v___x_3417_;
}
else
{
lean_object* v_pos_3418_; lean_object* v_idx_3419_; uint8_t v___x_3420_; 
v_pos_3418_ = lean_ctor_get(v___x_3417_, 0);
v_idx_3419_ = lean_ctor_get(v_pos_3418_, 1);
v___x_3420_ = lean_nat_dec_eq(v_idx_3415_, v_idx_3419_);
lean_dec(v_idx_3415_);
if (v___x_3420_ == 0)
{
return v___x_3417_;
}
else
{
lean_object* v___x_3421_; 
lean_inc(v_pos_3418_);
lean_dec_ref_known(v___x_3417_, 2);
v___x_3421_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseRequestTarget_absolute(v_config_3402_, v_pos_3418_);
return v___x_3421_;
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
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseRequestTarget___boxed(lean_object* v_config_3422_, lean_object* v_a_3423_){
_start:
{
lean_object* v_res_3424_; 
v_res_3424_ = l_Std_Http_URI_Parser_parseRequestTarget(v_config_3422_, v_a_3423_);
lean_dec_ref(v_config_3422_);
return v_res_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(lean_object* v_config_3425_, lean_object* v_a_3426_){
_start:
{
lean_object* v___x_3427_; 
v___x_3427_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseFragment(v_config_3425_, v_a_3426_);
if (lean_obj_tag(v___x_3427_) == 0)
{
lean_object* v_pos_3428_; lean_object* v_res_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3437_; 
v_pos_3428_ = lean_ctor_get(v___x_3427_, 0);
v_res_3429_ = lean_ctor_get(v___x_3427_, 1);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3427_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3431_ = v___x_3427_;
v_isShared_3432_ = v_isSharedCheck_3437_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_res_3429_);
lean_inc(v_pos_3428_);
lean_dec(v___x_3427_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3437_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v___x_3433_; lean_object* v___x_3435_; 
v___x_3433_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_res_3429_);
lean_dec(v_res_3429_);
if (v_isShared_3432_ == 0)
{
lean_ctor_set(v___x_3431_, 1, v___x_3433_);
v___x_3435_ = v___x_3431_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_pos_3428_);
lean_ctor_set(v_reuseFailAlloc_3436_, 1, v___x_3433_);
v___x_3435_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
return v___x_3435_;
}
}
}
else
{
lean_object* v_pos_3438_; lean_object* v_err_3439_; lean_object* v___x_3441_; uint8_t v_isShared_3442_; uint8_t v_isSharedCheck_3446_; 
v_pos_3438_ = lean_ctor_get(v___x_3427_, 0);
v_err_3439_ = lean_ctor_get(v___x_3427_, 1);
v_isSharedCheck_3446_ = !lean_is_exclusive(v___x_3427_);
if (v_isSharedCheck_3446_ == 0)
{
v___x_3441_ = v___x_3427_;
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
else
{
lean_inc(v_err_3439_);
lean_inc(v_pos_3438_);
lean_dec(v___x_3427_);
v___x_3441_ = lean_box(0);
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
v_resetjp_3440_:
{
lean_object* v___x_3444_; 
if (v_isShared_3442_ == 0)
{
v___x_3444_ = v___x_3441_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v_pos_3438_);
lean_ctor_set(v_reuseFailAlloc_3445_, 1, v_err_3439_);
v___x_3444_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
return v___x_3444_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment___boxed(lean_object* v_config_3447_, lean_object* v_a_3448_){
_start:
{
lean_object* v_res_3449_; 
v_res_3449_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3447_, v_a_3448_);
lean_dec_ref(v_config_3447_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(lean_object* v_config_3450_, lean_object* v_scheme_3451_, lean_object* v_a_3452_){
_start:
{
lean_object* v___x_3453_; 
v___x_3453_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart(v_config_3450_, v_a_3452_);
if (lean_obj_tag(v___x_3453_) == 0)
{
lean_object* v_res_3454_; lean_object* v_pos_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3544_; 
v_res_3454_ = lean_ctor_get(v___x_3453_, 1);
v_pos_3455_ = lean_ctor_get(v___x_3453_, 0);
v_isSharedCheck_3544_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3544_ == 0)
{
v___x_3457_ = v___x_3453_;
v_isShared_3458_ = v_isSharedCheck_3544_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_res_3454_);
lean_inc(v_pos_3455_);
lean_dec(v___x_3453_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3544_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
lean_object* v_fst_3459_; lean_object* v_snd_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3543_; 
v_fst_3459_ = lean_ctor_get(v_res_3454_, 0);
v_snd_3460_ = lean_ctor_get(v_res_3454_, 1);
v_isSharedCheck_3543_ = !lean_is_exclusive(v_res_3454_);
if (v_isSharedCheck_3543_ == 0)
{
v___x_3462_ = v_res_3454_;
v_isShared_3463_ = v_isSharedCheck_3543_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_snd_3460_);
lean_inc(v_fst_3459_);
lean_dec(v_res_3454_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3543_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___y_3465_; lean_object* v_pos_3466_; lean_object* v_res_3467_; lean_object* v___y_3474_; lean_object* v_idx_3475_; lean_object* v_pos_3476_; lean_object* v_err_3477_; lean_object* v_pos_3485_; lean_object* v_array_3486_; lean_object* v_idx_3487_; lean_object* v_res_3488_; lean_object* v_array_3505_; lean_object* v_idx_3506_; lean_object* v_pos_3508_; lean_object* v_array_3509_; lean_object* v_idx_3510_; lean_object* v_err_3511_; lean_object* v___x_3515_; uint8_t v___x_3516_; 
v_array_3505_ = lean_ctor_get(v_pos_3455_, 0);
lean_inc_ref(v_array_3505_);
v_idx_3506_ = lean_ctor_get(v_pos_3455_, 1);
lean_inc(v_idx_3506_);
v___x_3515_ = lean_byte_array_size(v_array_3505_);
v___x_3516_ = lean_nat_dec_lt(v_idx_3506_, v___x_3515_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; 
v___x_3517_ = lean_box(0);
lean_inc(v_idx_3506_);
v_pos_3508_ = v_pos_3455_;
v_array_3509_ = v_array_3505_;
v_idx_3510_ = v_idx_3506_;
v_err_3511_ = v___x_3517_;
goto v___jp_3507_;
}
else
{
uint8_t v___x_3518_; uint8_t v_got_3519_; uint8_t v___x_3520_; 
v___x_3518_ = 63;
v_got_3519_ = lean_byte_array_fget(v_array_3505_, v_idx_3506_);
v___x_3520_ = lean_uint8_dec_eq(v_got_3519_, v___x_3518_);
if (v___x_3520_ == 0)
{
lean_object* v___x_3521_; 
v___x_3521_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3506_);
v_pos_3508_ = v_pos_3455_;
v_array_3509_ = v_array_3505_;
v_idx_3510_ = v_idx_3506_;
v_err_3511_ = v___x_3521_;
goto v___jp_3507_;
}
else
{
lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3540_; 
v_isSharedCheck_3540_ = !lean_is_exclusive(v_pos_3455_);
if (v_isSharedCheck_3540_ == 0)
{
lean_object* v_unused_3541_; lean_object* v_unused_3542_; 
v_unused_3541_ = lean_ctor_get(v_pos_3455_, 1);
lean_dec(v_unused_3541_);
v_unused_3542_ = lean_ctor_get(v_pos_3455_, 0);
lean_dec(v_unused_3542_);
v___x_3523_ = v_pos_3455_;
v_isShared_3524_ = v_isSharedCheck_3540_;
goto v_resetjp_3522_;
}
else
{
lean_dec(v_pos_3455_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3540_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3528_; 
v___x_3525_ = lean_unsigned_to_nat(1u);
v___x_3526_ = lean_nat_add(v_idx_3506_, v___x_3525_);
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 1, v___x_3526_);
v___x_3528_ = v___x_3523_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v_array_3505_);
lean_ctor_set(v_reuseFailAlloc_3539_, 1, v___x_3526_);
v___x_3528_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
lean_object* v___x_3529_; 
v___x_3529_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3450_, v___x_3528_);
if (lean_obj_tag(v___x_3529_) == 0)
{
lean_object* v_pos_3530_; lean_object* v_res_3531_; lean_object* v_array_3532_; lean_object* v_idx_3533_; lean_object* v___x_3534_; 
lean_dec(v_idx_3506_);
v_pos_3530_ = lean_ctor_get(v___x_3529_, 0);
lean_inc(v_pos_3530_);
v_res_3531_ = lean_ctor_get(v___x_3529_, 1);
lean_inc(v_res_3531_);
lean_dec_ref_known(v___x_3529_, 2);
v_array_3532_ = lean_ctor_get(v_pos_3530_, 0);
lean_inc_ref(v_array_3532_);
v_idx_3533_ = lean_ctor_get(v_pos_3530_, 1);
lean_inc(v_idx_3533_);
v___x_3534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3534_, 0, v_res_3531_);
v_pos_3485_ = v_pos_3530_;
v_array_3486_ = v_array_3532_;
v_idx_3487_ = v_idx_3533_;
v_res_3488_ = v___x_3534_;
goto v___jp_3484_;
}
else
{
lean_object* v_pos_3535_; lean_object* v_err_3536_; lean_object* v_array_3537_; lean_object* v_idx_3538_; 
v_pos_3535_ = lean_ctor_get(v___x_3529_, 0);
lean_inc(v_pos_3535_);
v_err_3536_ = lean_ctor_get(v___x_3529_, 1);
lean_inc(v_err_3536_);
lean_dec_ref_known(v___x_3529_, 2);
v_array_3537_ = lean_ctor_get(v_pos_3535_, 0);
lean_inc_ref(v_array_3537_);
v_idx_3538_ = lean_ctor_get(v_pos_3535_, 1);
lean_inc(v_idx_3538_);
v_pos_3508_ = v_pos_3535_;
v_array_3509_ = v_array_3537_;
v_idx_3510_ = v_idx_3538_;
v_err_3511_ = v_err_3536_;
goto v___jp_3507_;
}
}
}
}
}
v___jp_3464_:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3471_; 
v___x_3468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3468_, 0, v_scheme_3451_);
lean_ctor_set(v___x_3468_, 1, v_fst_3459_);
lean_ctor_set(v___x_3468_, 2, v_snd_3460_);
lean_ctor_set(v___x_3468_, 3, v___y_3465_);
lean_ctor_set(v___x_3468_, 4, v_res_3467_);
v___x_3469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3468_);
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 1, v___x_3469_);
lean_ctor_set(v___x_3457_, 0, v_pos_3466_);
v___x_3471_ = v___x_3457_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_pos_3466_);
lean_ctor_set(v_reuseFailAlloc_3472_, 1, v___x_3469_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
v___jp_3473_:
{
lean_object* v_idx_3478_; uint8_t v___x_3479_; 
v_idx_3478_ = lean_ctor_get(v_pos_3476_, 1);
v___x_3479_ = lean_nat_dec_eq(v_idx_3475_, v_idx_3478_);
lean_dec(v_idx_3475_);
if (v___x_3479_ == 0)
{
lean_object* v___x_3481_; 
lean_dec(v___y_3474_);
lean_dec(v_snd_3460_);
lean_dec(v_fst_3459_);
lean_del_object(v___x_3457_);
lean_dec_ref(v_scheme_3451_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set_tag(v___x_3462_, 1);
lean_ctor_set(v___x_3462_, 1, v_err_3477_);
lean_ctor_set(v___x_3462_, 0, v_pos_3476_);
v___x_3481_ = v___x_3462_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_pos_3476_);
lean_ctor_set(v_reuseFailAlloc_3482_, 1, v_err_3477_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
else
{
lean_object* v___x_3483_; 
lean_dec(v_err_3477_);
lean_del_object(v___x_3462_);
v___x_3483_ = lean_box(0);
v___y_3465_ = v___y_3474_;
v_pos_3466_ = v_pos_3476_;
v_res_3467_ = v___x_3483_;
goto v___jp_3464_;
}
}
v___jp_3484_:
{
lean_object* v___x_3489_; uint8_t v___x_3490_; 
v___x_3489_ = lean_byte_array_size(v_array_3486_);
v___x_3490_ = lean_nat_dec_lt(v_idx_3487_, v___x_3489_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; 
lean_dec_ref(v_array_3486_);
v___x_3491_ = lean_box(0);
v___y_3474_ = v_res_3488_;
v_idx_3475_ = v_idx_3487_;
v_pos_3476_ = v_pos_3485_;
v_err_3477_ = v___x_3491_;
goto v___jp_3473_;
}
else
{
uint8_t v___x_3492_; uint8_t v_got_3493_; uint8_t v___x_3494_; 
v___x_3492_ = 35;
v_got_3493_ = lean_byte_array_fget(v_array_3486_, v_idx_3487_);
v___x_3494_ = lean_uint8_dec_eq(v_got_3493_, v___x_3492_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; 
lean_dec_ref(v_array_3486_);
v___x_3495_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_3474_ = v_res_3488_;
v_idx_3475_ = v_idx_3487_;
v_pos_3476_ = v_pos_3485_;
v_err_3477_ = v___x_3495_;
goto v___jp_3473_;
}
else
{
lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; 
lean_dec_ref(v_pos_3485_);
v___x_3496_ = lean_unsigned_to_nat(1u);
v___x_3497_ = lean_nat_add(v_idx_3487_, v___x_3496_);
v___x_3498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3498_, 0, v_array_3486_);
lean_ctor_set(v___x_3498_, 1, v___x_3497_);
v___x_3499_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3450_, v___x_3498_);
if (lean_obj_tag(v___x_3499_) == 0)
{
lean_object* v_pos_3500_; lean_object* v_res_3501_; lean_object* v___x_3502_; 
lean_dec(v_idx_3487_);
lean_del_object(v___x_3462_);
v_pos_3500_ = lean_ctor_get(v___x_3499_, 0);
lean_inc(v_pos_3500_);
v_res_3501_ = lean_ctor_get(v___x_3499_, 1);
lean_inc(v_res_3501_);
lean_dec_ref_known(v___x_3499_, 2);
v___x_3502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3502_, 0, v_res_3501_);
v___y_3465_ = v_res_3488_;
v_pos_3466_ = v_pos_3500_;
v_res_3467_ = v___x_3502_;
goto v___jp_3464_;
}
else
{
lean_object* v_pos_3503_; lean_object* v_err_3504_; 
v_pos_3503_ = lean_ctor_get(v___x_3499_, 0);
lean_inc(v_pos_3503_);
v_err_3504_ = lean_ctor_get(v___x_3499_, 1);
lean_inc(v_err_3504_);
lean_dec_ref_known(v___x_3499_, 2);
v___y_3474_ = v_res_3488_;
v_idx_3475_ = v_idx_3487_;
v_pos_3476_ = v_pos_3503_;
v_err_3477_ = v_err_3504_;
goto v___jp_3473_;
}
}
}
}
v___jp_3507_:
{
uint8_t v___x_3512_; 
v___x_3512_ = lean_nat_dec_eq(v_idx_3506_, v_idx_3510_);
lean_dec(v_idx_3506_);
if (v___x_3512_ == 0)
{
lean_object* v___x_3513_; 
lean_dec(v_idx_3510_);
lean_dec_ref(v_array_3509_);
lean_del_object(v___x_3462_);
lean_dec(v_snd_3460_);
lean_dec(v_fst_3459_);
lean_del_object(v___x_3457_);
lean_dec_ref(v_scheme_3451_);
v___x_3513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3513_, 0, v_pos_3508_);
lean_ctor_set(v___x_3513_, 1, v_err_3511_);
return v___x_3513_;
}
else
{
lean_object* v___x_3514_; 
lean_dec(v_err_3511_);
v___x_3514_ = lean_box(0);
v_pos_3485_ = v_pos_3508_;
v_array_3486_ = v_array_3509_;
v_idx_3487_ = v_idx_3510_;
v_res_3488_ = v___x_3514_;
goto v___jp_3484_;
}
}
}
}
}
else
{
lean_object* v_pos_3545_; lean_object* v_err_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3553_; 
lean_dec_ref(v_scheme_3451_);
v_pos_3545_ = lean_ctor_get(v___x_3453_, 0);
v_err_3546_ = lean_ctor_get(v___x_3453_, 1);
v_isSharedCheck_3553_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3548_ = v___x_3453_;
v_isShared_3549_ = v_isSharedCheck_3553_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_err_3546_);
lean_inc(v_pos_3545_);
lean_dec(v___x_3453_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3553_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v___x_3551_; 
if (v_isShared_3549_ == 0)
{
v___x_3551_ = v___x_3548_;
goto v_reusejp_3550_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v_pos_3545_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v_err_3546_);
v___x_3551_ = v_reuseFailAlloc_3552_;
goto v_reusejp_3550_;
}
v_reusejp_3550_:
{
return v___x_3551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri___boxed(lean_object* v_config_3554_, lean_object* v_scheme_3555_, lean_object* v_a_3556_){
_start:
{
lean_object* v_res_3557_; 
v_res_3557_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(v_config_3554_, v_scheme_3555_, v_a_3556_);
lean_dec_ref(v_config_3554_);
return v_res_3557_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(lean_object* v_config_3561_, lean_object* v_a_3562_){
_start:
{
lean_object* v___x_3563_; 
v___x_3563_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthorityAfterSlashes(v_config_3561_, v_a_3562_);
if (lean_obj_tag(v___x_3563_) == 0)
{
lean_object* v_res_3564_; 
v_res_3564_ = lean_ctor_get(v___x_3563_, 1);
if (lean_obj_tag(v_res_3564_) == 1)
{
lean_object* v_pos_3565_; lean_object* v___x_3567_; uint8_t v_isShared_3568_; uint8_t v_isSharedCheck_3664_; 
lean_inc_ref(v_res_3564_);
v_pos_3565_ = lean_ctor_get(v___x_3563_, 0);
v_isSharedCheck_3664_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3664_ == 0)
{
lean_object* v_unused_3665_; 
v_unused_3665_ = lean_ctor_get(v___x_3563_, 1);
lean_dec(v_unused_3665_);
v___x_3567_ = v___x_3563_;
v_isShared_3568_ = v_isSharedCheck_3664_;
goto v_resetjp_3566_;
}
else
{
lean_inc(v_pos_3565_);
lean_dec(v___x_3563_);
v___x_3567_ = lean_box(0);
v_isShared_3568_ = v_isSharedCheck_3664_;
goto v_resetjp_3566_;
}
v_resetjp_3566_:
{
uint8_t v___x_3569_; lean_object* v___x_3570_; 
v___x_3569_ = 1;
v___x_3570_ = l_Std_Http_URI_Parser_parsePath(v_config_3561_, v___x_3569_, v___x_3569_, v_pos_3565_);
if (lean_obj_tag(v___x_3570_) == 0)
{
lean_object* v_pos_3571_; lean_object* v_res_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3654_; 
v_pos_3571_ = lean_ctor_get(v___x_3570_, 0);
v_res_3572_ = lean_ctor_get(v___x_3570_, 1);
v_isSharedCheck_3654_ = !lean_is_exclusive(v___x_3570_);
if (v_isSharedCheck_3654_ == 0)
{
v___x_3574_ = v___x_3570_;
v_isShared_3575_ = v_isSharedCheck_3654_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_res_3572_);
lean_inc(v_pos_3571_);
lean_dec(v___x_3570_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3654_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v___y_3577_; lean_object* v_pos_3578_; lean_object* v_res_3579_; lean_object* v___y_3585_; lean_object* v_idx_3586_; lean_object* v_pos_3587_; lean_object* v_err_3588_; lean_object* v_pos_3596_; lean_object* v_array_3597_; lean_object* v_idx_3598_; lean_object* v_res_3599_; lean_object* v_array_3616_; lean_object* v_idx_3617_; lean_object* v_pos_3619_; lean_object* v_array_3620_; lean_object* v_idx_3621_; lean_object* v_err_3622_; lean_object* v___x_3626_; uint8_t v___x_3627_; 
v_array_3616_ = lean_ctor_get(v_pos_3571_, 0);
lean_inc_ref(v_array_3616_);
v_idx_3617_ = lean_ctor_get(v_pos_3571_, 1);
lean_inc(v_idx_3617_);
v___x_3626_ = lean_byte_array_size(v_array_3616_);
v___x_3627_ = lean_nat_dec_lt(v_idx_3617_, v___x_3626_);
if (v___x_3627_ == 0)
{
lean_object* v___x_3628_; 
v___x_3628_ = lean_box(0);
lean_inc(v_idx_3617_);
v_pos_3619_ = v_pos_3571_;
v_array_3620_ = v_array_3616_;
v_idx_3621_ = v_idx_3617_;
v_err_3622_ = v___x_3628_;
goto v___jp_3618_;
}
else
{
uint8_t v___x_3629_; uint8_t v_got_3630_; uint8_t v___x_3631_; 
v___x_3629_ = 63;
v_got_3630_ = lean_byte_array_fget(v_array_3616_, v_idx_3617_);
v___x_3631_ = lean_uint8_dec_eq(v_got_3630_, v___x_3629_);
if (v___x_3631_ == 0)
{
lean_object* v___x_3632_; 
v___x_3632_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_idx_3617_);
v_pos_3619_ = v_pos_3571_;
v_array_3620_ = v_array_3616_;
v_idx_3621_ = v_idx_3617_;
v_err_3622_ = v___x_3632_;
goto v___jp_3618_;
}
else
{
lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3651_; 
v_isSharedCheck_3651_ = !lean_is_exclusive(v_pos_3571_);
if (v_isSharedCheck_3651_ == 0)
{
lean_object* v_unused_3652_; lean_object* v_unused_3653_; 
v_unused_3652_ = lean_ctor_get(v_pos_3571_, 1);
lean_dec(v_unused_3652_);
v_unused_3653_ = lean_ctor_get(v_pos_3571_, 0);
lean_dec(v_unused_3653_);
v___x_3634_ = v_pos_3571_;
v_isShared_3635_ = v_isSharedCheck_3651_;
goto v_resetjp_3633_;
}
else
{
lean_dec(v_pos_3571_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3651_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3639_; 
v___x_3636_ = lean_unsigned_to_nat(1u);
v___x_3637_ = lean_nat_add(v_idx_3617_, v___x_3636_);
if (v_isShared_3635_ == 0)
{
lean_ctor_set(v___x_3634_, 1, v___x_3637_);
v___x_3639_ = v___x_3634_;
goto v_reusejp_3638_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v_array_3616_);
lean_ctor_set(v_reuseFailAlloc_3650_, 1, v___x_3637_);
v___x_3639_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3638_;
}
v_reusejp_3638_:
{
lean_object* v___x_3640_; 
v___x_3640_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3561_, v___x_3639_);
if (lean_obj_tag(v___x_3640_) == 0)
{
lean_object* v_pos_3641_; lean_object* v_res_3642_; lean_object* v_array_3643_; lean_object* v_idx_3644_; lean_object* v___x_3645_; 
lean_dec(v_idx_3617_);
v_pos_3641_ = lean_ctor_get(v___x_3640_, 0);
lean_inc(v_pos_3641_);
v_res_3642_ = lean_ctor_get(v___x_3640_, 1);
lean_inc(v_res_3642_);
lean_dec_ref_known(v___x_3640_, 2);
v_array_3643_ = lean_ctor_get(v_pos_3641_, 0);
lean_inc_ref(v_array_3643_);
v_idx_3644_ = lean_ctor_get(v_pos_3641_, 1);
lean_inc(v_idx_3644_);
v___x_3645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3645_, 0, v_res_3642_);
v_pos_3596_ = v_pos_3641_;
v_array_3597_ = v_array_3643_;
v_idx_3598_ = v_idx_3644_;
v_res_3599_ = v___x_3645_;
goto v___jp_3595_;
}
else
{
lean_object* v_pos_3646_; lean_object* v_err_3647_; lean_object* v_array_3648_; lean_object* v_idx_3649_; 
v_pos_3646_ = lean_ctor_get(v___x_3640_, 0);
lean_inc(v_pos_3646_);
v_err_3647_ = lean_ctor_get(v___x_3640_, 1);
lean_inc(v_err_3647_);
lean_dec_ref_known(v___x_3640_, 2);
v_array_3648_ = lean_ctor_get(v_pos_3646_, 0);
lean_inc_ref(v_array_3648_);
v_idx_3649_ = lean_ctor_get(v_pos_3646_, 1);
lean_inc(v_idx_3649_);
v_pos_3619_ = v_pos_3646_;
v_array_3620_ = v_array_3648_;
v_idx_3621_ = v_idx_3649_;
v_err_3622_ = v_err_3647_;
goto v___jp_3618_;
}
}
}
}
}
v___jp_3576_:
{
lean_object* v___x_3580_; lean_object* v___x_3582_; 
v___x_3580_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3580_, 0, v_res_3564_);
lean_ctor_set(v___x_3580_, 1, v_res_3572_);
lean_ctor_set(v___x_3580_, 2, v___y_3577_);
lean_ctor_set(v___x_3580_, 3, v_res_3579_);
if (v_isShared_3575_ == 0)
{
lean_ctor_set(v___x_3574_, 1, v___x_3580_);
lean_ctor_set(v___x_3574_, 0, v_pos_3578_);
v___x_3582_ = v___x_3574_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v_pos_3578_);
lean_ctor_set(v_reuseFailAlloc_3583_, 1, v___x_3580_);
v___x_3582_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
return v___x_3582_;
}
}
v___jp_3584_:
{
lean_object* v_idx_3589_; uint8_t v___x_3590_; 
v_idx_3589_ = lean_ctor_get(v_pos_3587_, 1);
v___x_3590_ = lean_nat_dec_eq(v_idx_3586_, v_idx_3589_);
lean_dec(v_idx_3586_);
if (v___x_3590_ == 0)
{
lean_object* v___x_3592_; 
lean_dec(v___y_3585_);
lean_del_object(v___x_3574_);
lean_dec(v_res_3572_);
lean_dec_ref_known(v_res_3564_, 1);
if (v_isShared_3568_ == 0)
{
lean_ctor_set_tag(v___x_3567_, 1);
lean_ctor_set(v___x_3567_, 1, v_err_3588_);
lean_ctor_set(v___x_3567_, 0, v_pos_3587_);
v___x_3592_ = v___x_3567_;
goto v_reusejp_3591_;
}
else
{
lean_object* v_reuseFailAlloc_3593_; 
v_reuseFailAlloc_3593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3593_, 0, v_pos_3587_);
lean_ctor_set(v_reuseFailAlloc_3593_, 1, v_err_3588_);
v___x_3592_ = v_reuseFailAlloc_3593_;
goto v_reusejp_3591_;
}
v_reusejp_3591_:
{
return v___x_3592_;
}
}
else
{
lean_object* v___x_3594_; 
lean_dec(v_err_3588_);
lean_del_object(v___x_3567_);
v___x_3594_ = lean_box(0);
v___y_3577_ = v___y_3585_;
v_pos_3578_ = v_pos_3587_;
v_res_3579_ = v___x_3594_;
goto v___jp_3576_;
}
}
v___jp_3595_:
{
lean_object* v___x_3600_; uint8_t v___x_3601_; 
v___x_3600_ = lean_byte_array_size(v_array_3597_);
v___x_3601_ = lean_nat_dec_lt(v_idx_3598_, v___x_3600_);
if (v___x_3601_ == 0)
{
lean_object* v___x_3602_; 
lean_dec_ref(v_array_3597_);
v___x_3602_ = lean_box(0);
v___y_3585_ = v_res_3599_;
v_idx_3586_ = v_idx_3598_;
v_pos_3587_ = v_pos_3596_;
v_err_3588_ = v___x_3602_;
goto v___jp_3584_;
}
else
{
uint8_t v___x_3603_; uint8_t v_got_3604_; uint8_t v___x_3605_; 
v___x_3603_ = 35;
v_got_3604_ = lean_byte_array_fget(v_array_3597_, v_idx_3598_);
v___x_3605_ = lean_uint8_dec_eq(v_got_3604_, v___x_3603_);
if (v___x_3605_ == 0)
{
lean_object* v___x_3606_; 
lean_dec_ref(v_array_3597_);
v___x_3606_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_3585_ = v_res_3599_;
v_idx_3586_ = v_idx_3598_;
v_pos_3587_ = v_pos_3596_;
v_err_3588_ = v___x_3606_;
goto v___jp_3584_;
}
else
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; 
lean_dec_ref(v_pos_3596_);
v___x_3607_ = lean_unsigned_to_nat(1u);
v___x_3608_ = lean_nat_add(v_idx_3598_, v___x_3607_);
v___x_3609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3609_, 0, v_array_3597_);
lean_ctor_set(v___x_3609_, 1, v___x_3608_);
v___x_3610_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3561_, v___x_3609_);
if (lean_obj_tag(v___x_3610_) == 0)
{
lean_object* v_pos_3611_; lean_object* v_res_3612_; lean_object* v___x_3613_; 
lean_dec(v_idx_3598_);
lean_del_object(v___x_3567_);
v_pos_3611_ = lean_ctor_get(v___x_3610_, 0);
lean_inc(v_pos_3611_);
v_res_3612_ = lean_ctor_get(v___x_3610_, 1);
lean_inc(v_res_3612_);
lean_dec_ref_known(v___x_3610_, 2);
v___x_3613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3613_, 0, v_res_3612_);
v___y_3577_ = v_res_3599_;
v_pos_3578_ = v_pos_3611_;
v_res_3579_ = v___x_3613_;
goto v___jp_3576_;
}
else
{
lean_object* v_pos_3614_; lean_object* v_err_3615_; 
v_pos_3614_ = lean_ctor_get(v___x_3610_, 0);
lean_inc(v_pos_3614_);
v_err_3615_ = lean_ctor_get(v___x_3610_, 1);
lean_inc(v_err_3615_);
lean_dec_ref_known(v___x_3610_, 2);
v___y_3585_ = v_res_3599_;
v_idx_3586_ = v_idx_3598_;
v_pos_3587_ = v_pos_3614_;
v_err_3588_ = v_err_3615_;
goto v___jp_3584_;
}
}
}
}
v___jp_3618_:
{
uint8_t v___x_3623_; 
v___x_3623_ = lean_nat_dec_eq(v_idx_3617_, v_idx_3621_);
lean_dec(v_idx_3617_);
if (v___x_3623_ == 0)
{
lean_object* v___x_3624_; 
lean_dec(v_idx_3621_);
lean_dec_ref(v_array_3620_);
lean_del_object(v___x_3574_);
lean_dec(v_res_3572_);
lean_del_object(v___x_3567_);
lean_dec_ref_known(v_res_3564_, 1);
v___x_3624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3624_, 0, v_pos_3619_);
lean_ctor_set(v___x_3624_, 1, v_err_3622_);
return v___x_3624_;
}
else
{
lean_object* v___x_3625_; 
lean_dec(v_err_3622_);
v___x_3625_ = lean_box(0);
v_pos_3596_ = v_pos_3619_;
v_array_3597_ = v_array_3620_;
v_idx_3598_ = v_idx_3621_;
v_res_3599_ = v___x_3625_;
goto v___jp_3595_;
}
}
}
}
else
{
lean_object* v_pos_3655_; lean_object* v_err_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3663_; 
lean_del_object(v___x_3567_);
lean_dec_ref_known(v_res_3564_, 1);
v_pos_3655_ = lean_ctor_get(v___x_3570_, 0);
v_err_3656_ = lean_ctor_get(v___x_3570_, 1);
v_isSharedCheck_3663_ = !lean_is_exclusive(v___x_3570_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3658_ = v___x_3570_;
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_err_3656_);
lean_inc(v_pos_3655_);
lean_dec(v___x_3570_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v___x_3661_; 
if (v_isShared_3659_ == 0)
{
v___x_3661_ = v___x_3658_;
goto v_reusejp_3660_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_pos_3655_);
lean_ctor_set(v_reuseFailAlloc_3662_, 1, v_err_3656_);
v___x_3661_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3660_;
}
v_reusejp_3660_:
{
return v___x_3661_;
}
}
}
}
}
else
{
lean_object* v_pos_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3674_; 
v_pos_3666_ = lean_ctor_get(v___x_3563_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3674_ == 0)
{
lean_object* v_unused_3675_; 
v_unused_3675_ = lean_ctor_get(v___x_3563_, 1);
lean_dec(v_unused_3675_);
v___x_3668_ = v___x_3563_;
v_isShared_3669_ = v_isSharedCheck_3674_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_pos_3666_);
lean_dec(v___x_3563_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3674_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v___x_3670_; lean_object* v___x_3672_; 
v___x_3670_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___closed__1));
if (v_isShared_3669_ == 0)
{
lean_ctor_set_tag(v___x_3668_, 1);
lean_ctor_set(v___x_3668_, 1, v___x_3670_);
v___x_3672_ = v___x_3668_;
goto v_reusejp_3671_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_pos_3666_);
lean_ctor_set(v_reuseFailAlloc_3673_, 1, v___x_3670_);
v___x_3672_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3671_;
}
v_reusejp_3671_:
{
return v___x_3672_;
}
}
}
}
else
{
lean_object* v_pos_3676_; lean_object* v_err_3677_; lean_object* v___x_3679_; uint8_t v_isShared_3680_; uint8_t v_isSharedCheck_3684_; 
v_pos_3676_ = lean_ctor_get(v___x_3563_, 0);
v_err_3677_ = lean_ctor_get(v___x_3563_, 1);
v_isSharedCheck_3684_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3684_ == 0)
{
v___x_3679_ = v___x_3563_;
v_isShared_3680_ = v_isSharedCheck_3684_;
goto v_resetjp_3678_;
}
else
{
lean_inc(v_err_3677_);
lean_inc(v_pos_3676_);
lean_dec(v___x_3563_);
v___x_3679_ = lean_box(0);
v_isShared_3680_ = v_isSharedCheck_3684_;
goto v_resetjp_3678_;
}
v_resetjp_3678_:
{
lean_object* v___x_3682_; 
if (v_isShared_3680_ == 0)
{
v___x_3682_ = v___x_3679_;
goto v_reusejp_3681_;
}
else
{
lean_object* v_reuseFailAlloc_3683_; 
v_reuseFailAlloc_3683_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3683_, 0, v_pos_3676_);
lean_ctor_set(v_reuseFailAlloc_3683_, 1, v_err_3677_);
v___x_3682_ = v_reuseFailAlloc_3683_;
goto v_reusejp_3681_;
}
v_reusejp_3681_:
{
return v___x_3682_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority___boxed(lean_object* v_config_3685_, lean_object* v_a_3686_){
_start:
{
lean_object* v_res_3687_; 
v_res_3687_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(v_config_3685_, v_a_3686_);
lean_dec_ref(v_config_3685_);
return v_res_3687_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(lean_object* v_a_3688_, lean_object* v_i_3689_){
_start:
{
lean_object* v___x_3690_; uint8_t v___x_3691_; 
v___x_3690_ = lean_byte_array_size(v_a_3688_);
v___x_3691_ = lean_nat_dec_lt(v_i_3689_, v___x_3690_);
if (v___x_3691_ == 0)
{
lean_object* v___x_3692_; 
lean_dec(v_i_3689_);
v___x_3692_ = lean_box(0);
return v___x_3692_;
}
else
{
uint8_t v___x_3693_; uint8_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3693_ = lean_byte_array_fget(v_a_3688_, v_i_3689_);
v___x_3694_ = 58;
v___x_3695_ = lean_uint8_dec_eq(v___x_3693_, v___x_3694_);
if (v___x_3695_ == 0)
{
lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3696_ = lean_unsigned_to_nat(1u);
v___x_3697_ = lean_nat_add(v_i_3689_, v___x_3696_);
lean_dec(v_i_3689_);
v_i_3689_ = v___x_3697_;
goto _start;
}
else
{
lean_object* v___x_3699_; 
v___x_3699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3699_, 0, v_i_3689_);
return v___x_3699_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0___boxed(lean_object* v_a_3700_, lean_object* v_i_3701_){
_start:
{
lean_object* v_res_3702_; 
v_res_3702_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(v_a_3700_, v_i_3701_);
lean_dec_ref(v_a_3700_);
return v_res_3702_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(lean_object* v_config_3706_, lean_object* v_a_3707_){
_start:
{
uint8_t v___x_3708_; uint8_t v___x_3709_; lean_object* v___x_3710_; 
v___x_3708_ = 0;
v___x_3709_ = 1;
v___x_3710_ = l_Std_Http_URI_Parser_parsePath(v_config_3706_, v___x_3708_, v___x_3709_, v_a_3707_);
if (lean_obj_tag(v___x_3710_) == 0)
{
lean_object* v_pos_3711_; lean_object* v_res_3712_; lean_object* v___x_3714_; uint8_t v_isShared_3715_; uint8_t v_isSharedCheck_3801_; 
v_pos_3711_ = lean_ctor_get(v___x_3710_, 0);
v_res_3712_ = lean_ctor_get(v___x_3710_, 1);
v_isSharedCheck_3801_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3801_ == 0)
{
v___x_3714_ = v___x_3710_;
v_isShared_3715_ = v_isSharedCheck_3801_;
goto v_resetjp_3713_;
}
else
{
lean_inc(v_res_3712_);
lean_inc(v_pos_3711_);
lean_dec(v___x_3710_);
v___x_3714_ = lean_box(0);
v_isShared_3715_ = v_isSharedCheck_3801_;
goto v_resetjp_3713_;
}
v_resetjp_3713_:
{
lean_object* v___y_3717_; lean_object* v_pos_3718_; lean_object* v_res_3719_; lean_object* v___y_3726_; lean_object* v_idx_3727_; lean_object* v_pos_3728_; lean_object* v_err_3729_; lean_object* v_pos_3735_; lean_object* v_array_3736_; lean_object* v_idx_3737_; lean_object* v_res_3738_; lean_object* v_pos_3756_; lean_object* v_err_3757_; uint8_t v_absolute_3792_; 
v_absolute_3792_ = lean_ctor_get_uint8(v_res_3712_, sizeof(void*)*1);
if (v_absolute_3792_ == 0)
{
lean_object* v_segments_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; uint8_t v___x_3796_; 
v_segments_3793_ = lean_ctor_get(v_res_3712_, 0);
v___x_3794_ = lean_unsigned_to_nat(0u);
v___x_3795_ = lean_array_get_size(v_segments_3793_);
v___x_3796_ = lean_nat_dec_lt(v___x_3794_, v___x_3795_);
if (v___x_3796_ == 0)
{
goto v___jp_3771_;
}
else
{
lean_object* v___x_3797_; lean_object* v___x_3798_; 
v___x_3797_ = lean_array_fget_borrowed(v_segments_3793_, v___x_3794_);
v___x_3798_ = l_ByteArray_findIdx_x3f_loop___at___00__private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath_spec__0(v___x_3797_, v___x_3794_);
if (lean_obj_tag(v___x_3798_) == 0)
{
goto v___jp_3771_;
}
else
{
lean_object* v___x_3799_; lean_object* v___x_3800_; 
lean_dec_ref_known(v___x_3798_, 1);
lean_del_object(v___x_3714_);
lean_dec(v_res_3712_);
v___x_3799_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___closed__1));
v___x_3800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3800_, 0, v_pos_3711_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
return v___x_3800_;
}
}
}
else
{
goto v___jp_3771_;
}
v___jp_3716_:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3723_; 
v___x_3720_ = lean_box(0);
v___x_3721_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3721_, 0, v___x_3720_);
lean_ctor_set(v___x_3721_, 1, v_res_3712_);
lean_ctor_set(v___x_3721_, 2, v___y_3717_);
lean_ctor_set(v___x_3721_, 3, v_res_3719_);
if (v_isShared_3715_ == 0)
{
lean_ctor_set(v___x_3714_, 1, v___x_3721_);
lean_ctor_set(v___x_3714_, 0, v_pos_3718_);
v___x_3723_ = v___x_3714_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v_pos_3718_);
lean_ctor_set(v_reuseFailAlloc_3724_, 1, v___x_3721_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
v___jp_3725_:
{
lean_object* v_idx_3730_; uint8_t v___x_3731_; 
v_idx_3730_ = lean_ctor_get(v_pos_3728_, 1);
v___x_3731_ = lean_nat_dec_eq(v_idx_3727_, v_idx_3730_);
lean_dec(v_idx_3727_);
if (v___x_3731_ == 0)
{
lean_object* v___x_3732_; 
lean_dec(v___y_3726_);
lean_del_object(v___x_3714_);
lean_dec(v_res_3712_);
v___x_3732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3732_, 0, v_pos_3728_);
lean_ctor_set(v___x_3732_, 1, v_err_3729_);
return v___x_3732_;
}
else
{
lean_object* v___x_3733_; 
lean_dec(v_err_3729_);
v___x_3733_ = lean_box(0);
v___y_3717_ = v___y_3726_;
v_pos_3718_ = v_pos_3728_;
v_res_3719_ = v___x_3733_;
goto v___jp_3716_;
}
}
v___jp_3734_:
{
lean_object* v___x_3739_; uint8_t v___x_3740_; 
v___x_3739_ = lean_byte_array_size(v_array_3736_);
v___x_3740_ = lean_nat_dec_lt(v_idx_3737_, v___x_3739_);
if (v___x_3740_ == 0)
{
lean_object* v___x_3741_; 
lean_dec_ref(v_array_3736_);
v___x_3741_ = lean_box(0);
v___y_3726_ = v_res_3738_;
v_idx_3727_ = v_idx_3737_;
v_pos_3728_ = v_pos_3735_;
v_err_3729_ = v___x_3741_;
goto v___jp_3725_;
}
else
{
uint8_t v___x_3742_; uint8_t v_got_3743_; uint8_t v___x_3744_; 
v___x_3742_ = 35;
v_got_3743_ = lean_byte_array_fget(v_array_3736_, v_idx_3737_);
v___x_3744_ = lean_uint8_dec_eq(v_got_3743_, v___x_3742_);
if (v___x_3744_ == 0)
{
lean_object* v___x_3745_; 
lean_dec_ref(v_array_3736_);
v___x_3745_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__1));
v___y_3726_ = v_res_3738_;
v_idx_3727_ = v_idx_3737_;
v_pos_3728_ = v_pos_3735_;
v_err_3729_ = v___x_3745_;
goto v___jp_3725_;
}
else
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
lean_dec_ref(v_pos_3735_);
v___x_3746_ = lean_unsigned_to_nat(1u);
v___x_3747_ = lean_nat_add(v_idx_3737_, v___x_3746_);
v___x_3748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3748_, 0, v_array_3736_);
lean_ctor_set(v___x_3748_, 1, v___x_3747_);
v___x_3749_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_fragment(v_config_3706_, v___x_3748_);
if (lean_obj_tag(v___x_3749_) == 0)
{
lean_object* v_pos_3750_; lean_object* v_res_3751_; lean_object* v___x_3752_; 
lean_dec(v_idx_3737_);
v_pos_3750_ = lean_ctor_get(v___x_3749_, 0);
lean_inc(v_pos_3750_);
v_res_3751_ = lean_ctor_get(v___x_3749_, 1);
lean_inc(v_res_3751_);
lean_dec_ref_known(v___x_3749_, 2);
v___x_3752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3752_, 0, v_res_3751_);
v___y_3717_ = v_res_3738_;
v_pos_3718_ = v_pos_3750_;
v_res_3719_ = v___x_3752_;
goto v___jp_3716_;
}
else
{
lean_object* v_pos_3753_; lean_object* v_err_3754_; 
v_pos_3753_ = lean_ctor_get(v___x_3749_, 0);
lean_inc(v_pos_3753_);
v_err_3754_ = lean_ctor_get(v___x_3749_, 1);
lean_inc(v_err_3754_);
lean_dec_ref_known(v___x_3749_, 2);
v___y_3726_ = v_res_3738_;
v_idx_3727_ = v_idx_3737_;
v_pos_3728_ = v_pos_3753_;
v_err_3729_ = v_err_3754_;
goto v___jp_3725_;
}
}
}
}
v___jp_3755_:
{
lean_object* v_idx_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3769_; 
v_idx_3758_ = lean_ctor_get(v_pos_3711_, 1);
v_isSharedCheck_3769_ = !lean_is_exclusive(v_pos_3711_);
if (v_isSharedCheck_3769_ == 0)
{
lean_object* v_unused_3770_; 
v_unused_3770_ = lean_ctor_get(v_pos_3711_, 0);
lean_dec(v_unused_3770_);
v___x_3760_ = v_pos_3711_;
v_isShared_3761_ = v_isSharedCheck_3769_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_idx_3758_);
lean_dec(v_pos_3711_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3769_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v_array_3762_; lean_object* v_idx_3763_; uint8_t v___x_3764_; 
v_array_3762_ = lean_ctor_get(v_pos_3756_, 0);
v_idx_3763_ = lean_ctor_get(v_pos_3756_, 1);
v___x_3764_ = lean_nat_dec_eq(v_idx_3758_, v_idx_3763_);
lean_dec(v_idx_3758_);
if (v___x_3764_ == 0)
{
lean_object* v___x_3766_; 
lean_del_object(v___x_3714_);
lean_dec(v_res_3712_);
if (v_isShared_3761_ == 0)
{
lean_ctor_set_tag(v___x_3760_, 1);
lean_ctor_set(v___x_3760_, 1, v_err_3757_);
lean_ctor_set(v___x_3760_, 0, v_pos_3756_);
v___x_3766_ = v___x_3760_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v_pos_3756_);
lean_ctor_set(v_reuseFailAlloc_3767_, 1, v_err_3757_);
v___x_3766_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
return v___x_3766_;
}
}
else
{
lean_object* v___x_3768_; 
lean_inc(v_idx_3763_);
lean_inc_ref(v_array_3762_);
lean_del_object(v___x_3760_);
lean_dec(v_err_3757_);
v___x_3768_ = lean_box(0);
v_pos_3735_ = v_pos_3756_;
v_array_3736_ = v_array_3762_;
v_idx_3737_ = v_idx_3763_;
v_res_3738_ = v___x_3768_;
goto v___jp_3734_;
}
}
}
v___jp_3771_:
{
lean_object* v_array_3772_; lean_object* v_idx_3773_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
v_array_3772_ = lean_ctor_get(v_pos_3711_, 0);
v_idx_3773_ = lean_ctor_get(v_pos_3711_, 1);
v___x_3774_ = lean_byte_array_size(v_array_3772_);
v___x_3775_ = lean_nat_dec_lt(v_idx_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; 
v___x_3776_ = lean_box(0);
lean_inc(v_pos_3711_);
v_pos_3756_ = v_pos_3711_;
v_err_3757_ = v___x_3776_;
goto v___jp_3755_;
}
else
{
uint8_t v___x_3777_; uint8_t v_got_3778_; uint8_t v___x_3779_; 
v___x_3777_ = 63;
v_got_3778_ = lean_byte_array_fget(v_array_3772_, v_idx_3773_);
v___x_3779_ = lean_uint8_dec_eq(v_got_3778_, v___x_3777_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; 
v___x_3780_ = ((lean_object*)(l_Std_Http_URI_Parser_parseURI___closed__3));
lean_inc(v_pos_3711_);
v_pos_3756_ = v_pos_3711_;
v_err_3757_ = v___x_3780_;
goto v___jp_3755_;
}
else
{
lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; 
v___x_3781_ = lean_unsigned_to_nat(1u);
v___x_3782_ = lean_nat_add(v_idx_3773_, v___x_3781_);
lean_inc_ref(v_array_3772_);
v___x_3783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3783_, 0, v_array_3772_);
lean_ctor_set(v___x_3783_, 1, v___x_3782_);
v___x_3784_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseQuery(v_config_3706_, v___x_3783_);
if (lean_obj_tag(v___x_3784_) == 0)
{
lean_object* v_pos_3785_; lean_object* v_res_3786_; lean_object* v_array_3787_; lean_object* v_idx_3788_; lean_object* v___x_3789_; 
lean_dec(v_pos_3711_);
v_pos_3785_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_pos_3785_);
v_res_3786_ = lean_ctor_get(v___x_3784_, 1);
lean_inc(v_res_3786_);
lean_dec_ref_known(v___x_3784_, 2);
v_array_3787_ = lean_ctor_get(v_pos_3785_, 0);
lean_inc_ref(v_array_3787_);
v_idx_3788_ = lean_ctor_get(v_pos_3785_, 1);
lean_inc(v_idx_3788_);
v___x_3789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3789_, 0, v_res_3786_);
v_pos_3735_ = v_pos_3785_;
v_array_3736_ = v_array_3787_;
v_idx_3737_ = v_idx_3788_;
v_res_3738_ = v___x_3789_;
goto v___jp_3734_;
}
else
{
lean_object* v_pos_3790_; lean_object* v_err_3791_; 
v_pos_3790_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_pos_3790_);
v_err_3791_ = lean_ctor_get(v___x_3784_, 1);
lean_inc(v_err_3791_);
lean_dec_ref_known(v___x_3784_, 2);
v_pos_3756_ = v_pos_3790_;
v_err_3757_ = v_err_3791_;
goto v___jp_3755_;
}
}
}
}
}
}
else
{
lean_object* v_pos_3802_; lean_object* v_err_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3810_; 
v_pos_3802_ = lean_ctor_get(v___x_3710_, 0);
v_err_3803_ = lean_ctor_get(v___x_3710_, 1);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3805_ = v___x_3710_;
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_err_3803_);
lean_inc(v_pos_3802_);
lean_dec(v___x_3710_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3810_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v___x_3808_; 
if (v_isShared_3806_ == 0)
{
v___x_3808_ = v___x_3805_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v_pos_3802_);
lean_ctor_set(v_reuseFailAlloc_3809_, 1, v_err_3803_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath___boxed(lean_object* v_config_3811_, lean_object* v_a_3812_){
_start:
{
lean_object* v_res_3813_; 
v_res_3813_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(v_config_3811_, v_a_3812_);
lean_dec_ref(v_config_3811_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference(lean_object* v_config_3814_, lean_object* v_a_3815_){
_start:
{
lean_object* v_err_3817_; lean_object* v___x_3864_; 
lean_inc_ref(v_a_3815_);
v___x_3864_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseScheme(v_config_3814_, v_a_3815_);
if (lean_obj_tag(v___x_3864_) == 0)
{
lean_object* v_pos_3865_; lean_object* v_res_3866_; lean_object* v_array_3867_; lean_object* v_idx_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3885_; 
v_pos_3865_ = lean_ctor_get(v___x_3864_, 0);
lean_inc(v_pos_3865_);
v_res_3866_ = lean_ctor_get(v___x_3864_, 1);
lean_inc(v_res_3866_);
lean_dec_ref_known(v___x_3864_, 2);
v_array_3867_ = lean_ctor_get(v_pos_3865_, 0);
v_idx_3868_ = lean_ctor_get(v_pos_3865_, 1);
v_isSharedCheck_3885_ = !lean_is_exclusive(v_pos_3865_);
if (v_isSharedCheck_3885_ == 0)
{
v___x_3870_ = v_pos_3865_;
v_isShared_3871_ = v_isSharedCheck_3885_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_idx_3868_);
lean_inc(v_array_3867_);
lean_dec(v_pos_3865_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3885_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
lean_object* v___x_3872_; uint8_t v___x_3873_; 
v___x_3872_ = lean_byte_array_size(v_array_3867_);
v___x_3873_ = lean_nat_dec_lt(v_idx_3868_, v___x_3872_);
if (v___x_3873_ == 0)
{
lean_object* v___x_3874_; 
lean_del_object(v___x_3870_);
lean_dec(v_idx_3868_);
lean_dec_ref(v_array_3867_);
lean_dec(v_res_3866_);
v___x_3874_ = lean_box(0);
v_err_3817_ = v___x_3874_;
goto v___jp_3816_;
}
else
{
uint8_t v___x_3875_; uint8_t v_got_3876_; uint8_t v___x_3877_; 
v___x_3875_ = 58;
v_got_3876_ = lean_byte_array_fget(v_array_3867_, v_idx_3868_);
v___x_3877_ = lean_uint8_dec_eq(v_got_3876_, v___x_3875_);
if (v___x_3877_ == 0)
{
lean_object* v___x_3878_; 
lean_del_object(v___x_3870_);
lean_dec(v_idx_3868_);
lean_dec_ref(v_array_3867_);
lean_dec(v_res_3866_);
v___x_3878_ = ((lean_object*)(l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseAuthority___closed__3));
v_err_3817_ = v___x_3878_;
goto v___jp_3816_;
}
else
{
lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3882_; 
lean_dec_ref(v_a_3815_);
v___x_3879_ = lean_unsigned_to_nat(1u);
v___x_3880_ = lean_nat_add(v_idx_3868_, v___x_3879_);
lean_dec(v_idx_3868_);
if (v_isShared_3871_ == 0)
{
lean_ctor_set(v___x_3870_, 1, v___x_3880_);
v___x_3882_ = v___x_3870_;
goto v_reusejp_3881_;
}
else
{
lean_object* v_reuseFailAlloc_3884_; 
v_reuseFailAlloc_3884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3884_, 0, v_array_3867_);
lean_ctor_set(v_reuseFailAlloc_3884_, 1, v___x_3880_);
v___x_3882_ = v_reuseFailAlloc_3884_;
goto v_reusejp_3881_;
}
v_reusejp_3881_:
{
lean_object* v___x_3883_; 
v___x_3883_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_uri(v_config_3814_, v_res_3866_, v___x_3882_);
return v___x_3883_;
}
}
}
}
}
else
{
lean_object* v_err_3886_; 
v_err_3886_ = lean_ctor_get(v___x_3864_, 1);
lean_inc(v_err_3886_);
lean_dec_ref_known(v___x_3864_, 2);
v_err_3817_ = v_err_3886_;
goto v___jp_3816_;
}
v___jp_3816_:
{
lean_object* v_idx_3818_; uint8_t v___x_3819_; 
v_idx_3818_ = lean_ctor_get(v_a_3815_, 1);
v___x_3819_ = lean_nat_dec_eq(v_idx_3818_, v_idx_3818_);
if (v___x_3819_ == 0)
{
lean_object* v___x_3820_; 
v___x_3820_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3820_, 0, v_a_3815_);
lean_ctor_set(v___x_3820_, 1, v_err_3817_);
return v___x_3820_;
}
else
{
lean_object* v_utf8_3821_; lean_object* v___x_3822_; 
lean_dec(v_err_3817_);
v_utf8_3821_ = lean_obj_once(&l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1, &l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1_once, _init_l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHierPart___closed__1);
lean_inc_ref(v_a_3815_);
v___x_3822_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v_utf8_3821_, v_a_3815_);
if (lean_obj_tag(v___x_3822_) == 0)
{
lean_object* v_pos_3823_; lean_object* v___x_3824_; 
lean_dec_ref(v_a_3815_);
v_pos_3823_ = lean_ctor_get(v___x_3822_, 0);
lean_inc(v_pos_3823_);
lean_dec_ref_known(v___x_3822_, 2);
v___x_3824_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withAuthority(v_config_3814_, v_pos_3823_);
if (lean_obj_tag(v___x_3824_) == 0)
{
lean_object* v_pos_3825_; lean_object* v_res_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3834_; 
v_pos_3825_ = lean_ctor_get(v___x_3824_, 0);
v_res_3826_ = lean_ctor_get(v___x_3824_, 1);
v_isSharedCheck_3834_ = !lean_is_exclusive(v___x_3824_);
if (v_isSharedCheck_3834_ == 0)
{
v___x_3828_ = v___x_3824_;
v_isShared_3829_ = v_isSharedCheck_3834_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_res_3826_);
lean_inc(v_pos_3825_);
lean_dec(v___x_3824_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3834_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v___x_3830_; lean_object* v___x_3832_; 
v___x_3830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3830_, 0, v_res_3826_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 1, v___x_3830_);
v___x_3832_ = v___x_3828_;
goto v_reusejp_3831_;
}
else
{
lean_object* v_reuseFailAlloc_3833_; 
v_reuseFailAlloc_3833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3833_, 0, v_pos_3825_);
lean_ctor_set(v_reuseFailAlloc_3833_, 1, v___x_3830_);
v___x_3832_ = v_reuseFailAlloc_3833_;
goto v_reusejp_3831_;
}
v_reusejp_3831_:
{
return v___x_3832_;
}
}
}
else
{
lean_object* v_pos_3835_; lean_object* v_err_3836_; lean_object* v___x_3838_; uint8_t v_isShared_3839_; uint8_t v_isSharedCheck_3843_; 
v_pos_3835_ = lean_ctor_get(v___x_3824_, 0);
v_err_3836_ = lean_ctor_get(v___x_3824_, 1);
v_isSharedCheck_3843_ = !lean_is_exclusive(v___x_3824_);
if (v_isSharedCheck_3843_ == 0)
{
v___x_3838_ = v___x_3824_;
v_isShared_3839_ = v_isSharedCheck_3843_;
goto v_resetjp_3837_;
}
else
{
lean_inc(v_err_3836_);
lean_inc(v_pos_3835_);
lean_dec(v___x_3824_);
v___x_3838_ = lean_box(0);
v_isShared_3839_ = v_isSharedCheck_3843_;
goto v_resetjp_3837_;
}
v_resetjp_3837_:
{
lean_object* v___x_3841_; 
if (v_isShared_3839_ == 0)
{
v___x_3841_ = v___x_3838_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3842_; 
v_reuseFailAlloc_3842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3842_, 0, v_pos_3835_);
lean_ctor_set(v_reuseFailAlloc_3842_, 1, v_err_3836_);
v___x_3841_ = v_reuseFailAlloc_3842_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
return v___x_3841_;
}
}
}
}
else
{
lean_object* v___x_3844_; 
lean_dec_ref_known(v___x_3822_, 2);
v___x_3844_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseURIReference_withPath(v_config_3814_, v_a_3815_);
if (lean_obj_tag(v___x_3844_) == 0)
{
lean_object* v_pos_3845_; lean_object* v_res_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3854_; 
v_pos_3845_ = lean_ctor_get(v___x_3844_, 0);
v_res_3846_ = lean_ctor_get(v___x_3844_, 1);
v_isSharedCheck_3854_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3854_ == 0)
{
v___x_3848_ = v___x_3844_;
v_isShared_3849_ = v_isSharedCheck_3854_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_res_3846_);
lean_inc(v_pos_3845_);
lean_dec(v___x_3844_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3854_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v___x_3850_; lean_object* v___x_3852_; 
v___x_3850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3850_, 0, v_res_3846_);
if (v_isShared_3849_ == 0)
{
lean_ctor_set(v___x_3848_, 1, v___x_3850_);
v___x_3852_ = v___x_3848_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v_pos_3845_);
lean_ctor_set(v_reuseFailAlloc_3853_, 1, v___x_3850_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
else
{
lean_object* v_pos_3855_; lean_object* v_err_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3863_; 
v_pos_3855_ = lean_ctor_get(v___x_3844_, 0);
v_err_3856_ = lean_ctor_get(v___x_3844_, 1);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3858_ = v___x_3844_;
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_err_3856_);
lean_inc(v_pos_3855_);
lean_dec(v___x_3844_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
if (v_isShared_3859_ == 0)
{
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_pos_3855_);
lean_ctor_set(v_reuseFailAlloc_3862_, 1, v_err_3856_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseURIReference___boxed(lean_object* v_config_3887_, lean_object* v_a_3888_){
_start:
{
lean_object* v_res_3889_; 
v_res_3889_ = l_Std_Http_URI_Parser_parseURIReference(v_config_3887_, v_a_3888_);
lean_dec_ref(v_config_3887_);
return v_res_3889_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader(lean_object* v_config_3896_, lean_object* v_a_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parseHost(v_config_3896_, v_a_3897_);
if (lean_obj_tag(v___x_3898_) == 0)
{
lean_object* v_pos_3899_; lean_object* v_res_3900_; lean_object* v___x_3902_; uint8_t v_isShared_3903_; uint8_t v_isSharedCheck_3969_; 
v_pos_3899_ = lean_ctor_get(v___x_3898_, 0);
v_res_3900_ = lean_ctor_get(v___x_3898_, 1);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3969_ == 0)
{
v___x_3902_ = v___x_3898_;
v_isShared_3903_ = v_isSharedCheck_3969_;
goto v_resetjp_3901_;
}
else
{
lean_inc(v_res_3900_);
lean_inc(v_pos_3899_);
lean_dec(v___x_3898_);
v___x_3902_ = lean_box(0);
v_isShared_3903_ = v_isSharedCheck_3969_;
goto v_resetjp_3901_;
}
v_resetjp_3901_:
{
lean_object* v_port_3905_; lean_object* v___y_3906_; lean_object* v_pos_3920_; lean_object* v_pos_3923_; lean_object* v_array_3924_; lean_object* v_idx_3925_; lean_object* v_array_3931_; lean_object* v_idx_3932_; lean_object* v___x_3933_; uint8_t v___x_3934_; 
v_array_3931_ = lean_ctor_get(v_pos_3899_, 0);
v_idx_3932_ = lean_ctor_get(v_pos_3899_, 1);
v___x_3933_ = lean_byte_array_size(v_array_3931_);
v___x_3934_ = lean_nat_dec_lt(v_idx_3932_, v___x_3933_);
if (v___x_3934_ == 0)
{
v_pos_3920_ = v_pos_3899_;
goto v___jp_3919_;
}
else
{
uint8_t v___x_3935_; uint8_t v___x_3936_; uint8_t v___x_3937_; 
v___x_3935_ = lean_byte_array_fget(v_array_3931_, v_idx_3932_);
v___x_3936_ = 58;
v___x_3937_ = lean_uint8_dec_eq(v___x_3935_, v___x_3936_);
if (v___x_3937_ == 0)
{
v_pos_3920_ = v_pos_3899_;
goto v___jp_3919_;
}
else
{
lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3966_; 
lean_inc(v_idx_3932_);
lean_inc_ref(v_array_3931_);
v_isSharedCheck_3966_ = !lean_is_exclusive(v_pos_3899_);
if (v_isSharedCheck_3966_ == 0)
{
lean_object* v_unused_3967_; lean_object* v_unused_3968_; 
v_unused_3967_ = lean_ctor_get(v_pos_3899_, 1);
lean_dec(v_unused_3967_);
v_unused_3968_ = lean_ctor_get(v_pos_3899_, 0);
lean_dec(v_unused_3968_);
v___x_3939_ = v_pos_3899_;
v_isShared_3940_ = v_isSharedCheck_3966_;
goto v_resetjp_3938_;
}
else
{
lean_dec(v_pos_3899_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3966_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3944_; 
v___x_3941_ = lean_unsigned_to_nat(1u);
v___x_3942_ = lean_nat_add(v_idx_3932_, v___x_3941_);
lean_dec(v_idx_3932_);
lean_inc(v___x_3942_);
lean_inc_ref(v_array_3931_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 1, v___x_3942_);
v___x_3944_ = v___x_3939_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v_array_3931_);
lean_ctor_set(v_reuseFailAlloc_3965_, 1, v___x_3942_);
v___x_3944_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_nat_dec_lt(v___x_3942_, v___x_3933_);
if (v___x_3945_ == 0)
{
v_pos_3923_ = v___x_3944_;
v_array_3924_ = v_array_3931_;
v_idx_3925_ = v___x_3942_;
goto v___jp_3922_;
}
else
{
uint8_t v___x_3946_; uint8_t v___x_3947_; uint8_t v___x_3948_; 
v___x_3946_ = lean_byte_array_fget(v_array_3931_, v___x_3942_);
v___x_3947_ = 48;
v___x_3948_ = lean_uint8_dec_le(v___x_3947_, v___x_3946_);
if (v___x_3948_ == 0)
{
v_pos_3923_ = v___x_3944_;
v_array_3924_ = v_array_3931_;
v_idx_3925_ = v___x_3942_;
goto v___jp_3922_;
}
else
{
uint8_t v___x_3949_; uint8_t v___x_3950_; 
v___x_3949_ = 57;
v___x_3950_ = lean_uint8_dec_le(v___x_3946_, v___x_3949_);
if (v___x_3950_ == 0)
{
v_pos_3923_ = v___x_3944_;
v_array_3924_ = v_array_3931_;
v_idx_3925_ = v___x_3942_;
goto v___jp_3922_;
}
else
{
lean_object* v___x_3951_; 
lean_dec(v___x_3942_);
lean_dec_ref(v_array_3931_);
v___x_3951_ = l___private_Std_Http_Data_URI_Parser_0__Std_Http_URI_Parser_parsePortNumber(v___x_3944_);
if (lean_obj_tag(v___x_3951_) == 0)
{
lean_object* v_pos_3952_; lean_object* v_res_3953_; lean_object* v___x_3954_; uint16_t v___x_3955_; 
v_pos_3952_ = lean_ctor_get(v___x_3951_, 0);
lean_inc(v_pos_3952_);
v_res_3953_ = lean_ctor_get(v___x_3951_, 1);
lean_inc(v_res_3953_);
lean_dec_ref_known(v___x_3951_, 2);
v___x_3954_ = lean_alloc_ctor(2, 0, 2);
v___x_3955_ = lean_unbox(v_res_3953_);
lean_dec(v_res_3953_);
lean_ctor_set_uint16(v___x_3954_, 0, v___x_3955_);
v_port_3905_ = v___x_3954_;
v___y_3906_ = v_pos_3952_;
goto v___jp_3904_;
}
else
{
lean_object* v_pos_3956_; lean_object* v_err_3957_; lean_object* v___x_3959_; uint8_t v_isShared_3960_; uint8_t v_isSharedCheck_3964_; 
lean_del_object(v___x_3902_);
lean_dec(v_res_3900_);
v_pos_3956_ = lean_ctor_get(v___x_3951_, 0);
v_err_3957_ = lean_ctor_get(v___x_3951_, 1);
v_isSharedCheck_3964_ = !lean_is_exclusive(v___x_3951_);
if (v_isSharedCheck_3964_ == 0)
{
v___x_3959_ = v___x_3951_;
v_isShared_3960_ = v_isSharedCheck_3964_;
goto v_resetjp_3958_;
}
else
{
lean_inc(v_err_3957_);
lean_inc(v_pos_3956_);
lean_dec(v___x_3951_);
v___x_3959_ = lean_box(0);
v_isShared_3960_ = v_isSharedCheck_3964_;
goto v_resetjp_3958_;
}
v_resetjp_3958_:
{
lean_object* v___x_3962_; 
if (v_isShared_3960_ == 0)
{
v___x_3962_ = v___x_3959_;
goto v_reusejp_3961_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v_pos_3956_);
lean_ctor_set(v_reuseFailAlloc_3963_, 1, v_err_3957_);
v___x_3962_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3961_;
}
v_reusejp_3961_:
{
return v___x_3962_;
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
v___jp_3904_:
{
lean_object* v_array_3907_; lean_object* v_idx_3908_; lean_object* v___x_3909_; uint8_t v___x_3910_; 
v_array_3907_ = lean_ctor_get(v___y_3906_, 0);
v_idx_3908_ = lean_ctor_get(v___y_3906_, 1);
v___x_3909_ = lean_byte_array_size(v_array_3907_);
v___x_3910_ = lean_nat_dec_lt(v_idx_3908_, v___x_3909_);
if (v___x_3910_ == 0)
{
lean_object* v___x_3911_; lean_object* v___x_3913_; 
v___x_3911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3911_, 0, v_res_3900_);
lean_ctor_set(v___x_3911_, 1, v_port_3905_);
if (v_isShared_3903_ == 0)
{
lean_ctor_set(v___x_3902_, 1, v___x_3911_);
lean_ctor_set(v___x_3902_, 0, v___y_3906_);
v___x_3913_ = v___x_3902_;
goto v_reusejp_3912_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v___y_3906_);
lean_ctor_set(v_reuseFailAlloc_3914_, 1, v___x_3911_);
v___x_3913_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3912_;
}
v_reusejp_3912_:
{
return v___x_3913_;
}
}
else
{
lean_object* v___x_3915_; lean_object* v___x_3917_; 
lean_dec(v_port_3905_);
lean_dec(v_res_3900_);
v___x_3915_ = ((lean_object*)(l_Std_Http_URI_Parser_parseHostHeader___closed__1));
if (v_isShared_3903_ == 0)
{
lean_ctor_set_tag(v___x_3902_, 1);
lean_ctor_set(v___x_3902_, 1, v___x_3915_);
lean_ctor_set(v___x_3902_, 0, v___y_3906_);
v___x_3917_ = v___x_3902_;
goto v_reusejp_3916_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v___y_3906_);
lean_ctor_set(v_reuseFailAlloc_3918_, 1, v___x_3915_);
v___x_3917_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3916_;
}
v_reusejp_3916_:
{
return v___x_3917_;
}
}
}
v___jp_3919_:
{
lean_object* v___x_3921_; 
v___x_3921_ = lean_box(0);
v_port_3905_ = v___x_3921_;
v___y_3906_ = v_pos_3920_;
goto v___jp_3904_;
}
v___jp_3922_:
{
lean_object* v___x_3926_; uint8_t v___x_3927_; 
v___x_3926_ = lean_byte_array_size(v_array_3924_);
lean_dec_ref(v_array_3924_);
v___x_3927_ = lean_nat_dec_lt(v_idx_3925_, v___x_3926_);
lean_dec(v_idx_3925_);
if (v___x_3927_ == 0)
{
lean_object* v___x_3928_; 
v___x_3928_ = lean_box(1);
v_port_3905_ = v___x_3928_;
v___y_3906_ = v_pos_3923_;
goto v___jp_3904_;
}
else
{
lean_object* v___x_3929_; lean_object* v___x_3930_; 
lean_del_object(v___x_3902_);
lean_dec(v_res_3900_);
v___x_3929_ = ((lean_object*)(l_Std_Http_URI_Parser_parseHostHeader___closed__3));
v___x_3930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3930_, 0, v_pos_3923_);
lean_ctor_set(v___x_3930_, 1, v___x_3929_);
return v___x_3930_;
}
}
}
}
else
{
lean_object* v_pos_3970_; lean_object* v_err_3971_; lean_object* v___x_3973_; uint8_t v_isShared_3974_; uint8_t v_isSharedCheck_3978_; 
v_pos_3970_ = lean_ctor_get(v___x_3898_, 0);
v_err_3971_ = lean_ctor_get(v___x_3898_, 1);
v_isSharedCheck_3978_ = !lean_is_exclusive(v___x_3898_);
if (v_isSharedCheck_3978_ == 0)
{
v___x_3973_ = v___x_3898_;
v_isShared_3974_ = v_isSharedCheck_3978_;
goto v_resetjp_3972_;
}
else
{
lean_inc(v_err_3971_);
lean_inc(v_pos_3970_);
lean_dec(v___x_3898_);
v___x_3973_ = lean_box(0);
v_isShared_3974_ = v_isSharedCheck_3978_;
goto v_resetjp_3972_;
}
v_resetjp_3972_:
{
lean_object* v___x_3976_; 
if (v_isShared_3974_ == 0)
{
v___x_3976_ = v___x_3973_;
goto v_reusejp_3975_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v_pos_3970_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v_err_3971_);
v___x_3976_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3975_;
}
v_reusejp_3975_:
{
return v___x_3976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Parser_parseHostHeader___boxed(lean_object* v_config_3979_, lean_object* v_a_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Std_Http_URI_Parser_parseHostHeader(v_config_3979_, v_a_3980_);
lean_dec_ref(v_config_3979_);
return v_res_3981_;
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
