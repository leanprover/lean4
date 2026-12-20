// Lean compiler output
// Module: Std.Http.Protocol.H1.Parser
// Imports: public import Std.Internal.Parsec public import Std.Http.Data public import Std.Internal.Parsec.ByteArray public import Std.Http.Protocol.H1.Config import Init.Data.String.Lossy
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
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_ByteSlice_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
lean_object* lean_string_to_utf8(lean_object*);
extern lean_object* l_Std_Http_Header_Name_referer;
lean_object* l_Std_Http_URI_Query_insertEncoded(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* lean_nat_pow(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Std_Internal_Parsec_ByteArray_skipBytes(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_String_toListImpl(lean_object*);
uint16_t lean_uint16_of_nat(lean_object*);
lean_object* l_Std_Http_Status_ofCode(lean_object*, uint16_t);
lean_object* l_ByteSlice_toByteArray(lean_object*);
lean_object* l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(lean_object*, lean_object*, lean_object*);
lean_object* l_ByteArray_toByteSlice(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Http_Headers_empty;
extern lean_object* l_Std_Http_Header_Name_lastModified;
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint8_t lean_uint8_add(uint8_t, uint8_t);
lean_object* l_Char_quote(uint32_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Method_all;
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
extern lean_object* l_Std_Http_Header_Name_proxyAuthorization;
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
extern lean_object* l_Std_Http_Header_Name_ifModifiedSince;
extern lean_object* l_Std_Http_Header_Name_contentEncoding;
extern lean_object* l_Std_Http_Header_Name_contentLanguage;
extern lean_object* l_Std_Http_Header_Name_contentLocation;
extern lean_object* l_Std_Http_Header_Name_contentLength;
extern lean_object* l_Std_Http_Header_Name_authorization;
extern lean_object* l_Std_Http_Header_Name_ifNoneMatch;
extern lean_object* l_Std_Http_Header_Name_contentType;
extern lean_object* l_Std_Http_Header_Name_userAgent;
extern lean_object* l_Std_Http_Header_Name_connection;
extern lean_object* l_Std_Http_Header_Name_setCookie;
extern lean_object* l_Std_Http_Header_Name_keepAlive;
extern lean_object* l_Std_Http_Header_Name_location;
extern lean_object* l_Std_Http_Header_Name_accept;
extern lean_object* l_Std_Http_Header_Name_cookie;
extern lean_object* l_Std_Http_Header_Name_origin;
extern lean_object* l_Std_Http_Header_Name_server;
extern lean_object* l_Std_Http_Header_Name_expect;
extern lean_object* l_Std_Http_Header_Name_host;
extern lean_object* l_Std_Http_Header_Name_date;
lean_object* l_Std_Http_Header_Name_ofAsciiBytes_x3f(lean_object*);
lean_object* l_Std_Http_Header_Value_ofAsciiBytes_x3f(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Std_Http_Header_Value_ofString_x3f(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Std_Http_URI_Query_empty;
lean_object* l_Std_Http_URI_Parser_parseRequestTarget(lean_object*, lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
lean_object* l_Std_Http_Version_ofNumber_x3f(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_ByteArray_Iterator_remainingBytes(lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* l_Std_Http_Internal_Bytes_isTchar___boxed(lean_object*);
lean_object* l_Std_Http_Chunk_ExtensionValue_ofString_x3f(lean_object*);
lean_object* l_Std_Http_Chunk_ExtensionName_ofString_x3f(lean_object*);
lean_object* l_Std_Internal_Parsec_ByteArray_take(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQdText(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQdText___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_optionalUnlessEof___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_optionalUnlessEof(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "too many items: "};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " > "};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "expected value but got none"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected at least one char"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Bytes_isTchar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\r\n"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf(lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "too many leading empty lines"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '32'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp(lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid space sequence"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid hex digit "};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_maxChunkSizeDigits;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "chunk size too large"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "expected hex digit"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HTTP/"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "digit expected"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '46'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__4 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__4_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersion(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_maxMethodLength;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ACL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "BASELINE-CONTROL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "BIND"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CHECKIN"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CHECKOUT"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CONNECT"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COPY"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DELETE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "GET"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "LABEL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LINK"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LOCK"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MERGE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKACTIVITY"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKCALENDAR"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MKCOL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "MKREDIRECTREF"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MKWORKSPACE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "MOVE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "OPTIONS"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ORDERPATCH"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PATCH"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "POST"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PRI"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "PROPFIND"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "PROPPATCH"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PUT"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "QUERY"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REBIND"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REPORT"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "SEARCH"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TRACE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNBIND"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "UNCHECKOUT"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLINK"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLOCK"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UPDATE"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "UPDATEREDIRECTREF"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "VERSION-CONTROL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__1_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__2_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__3_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__4 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__4_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__5 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__5_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__6 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__6_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__7 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__7_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__1_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__8 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__8_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__8_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__3_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__4_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__5_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__6_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__9 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__9_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__9_value),((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__7_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unrecognized method"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid method"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "uri too long"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte___boxed(lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(63) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1_value;
static const lean_array_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(47) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "expected end of input"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_parseRequestLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "unsupported HTTP version"};
static const lean_object* l_Std_Http_Protocol_H1_parseRequestLine___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_parseRequestLine___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_parseRequestLine___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_parseRequestLine___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_parseRequestLine___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_parseRequestLine___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "header value too long"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "header name too long"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid field line"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3_value;
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '58'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__5 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__5_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__5_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_parseSingleHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_parseSingleHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "accept-language"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "accept-encoding"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "upgrade-insecure-requests"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "sec-fetch-dest"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "sec-fetch-mode"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "sec-fetch-site"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "sec-fetch-user"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "cache-control"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "pragma"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "te"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "upgrade"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trailer"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "etag"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "vary"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "expires"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "accept-ranges"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "x-forwarded-for"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "priority"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dnt"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "content-disposition"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "range"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40_value;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41;
static lean_once_cell_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_parseSingleHeader___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '92'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "invalid quoted-pair byte: "};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "quoted-string too long"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "invalid qdtext byte: "};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '34'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "invalid extension value"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid extension name"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__2_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "expected: '59'"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__4 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__4_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__4_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "content-length"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "transfer-encoding"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "connection"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "expect"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "authorization"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "max-forwards"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2_value;
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "content-encoding"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3_value;
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "forbidden trailer field: "};
static const lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "invalid status code"};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__0_value)}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(13) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_startsWithHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(32) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_startsWithHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_startsWithHead___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_startsWithHead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(68) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_startsWithHead___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_startsWithHead___closed__1_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_startsWithHead___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(65) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_startsWithHead___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_startsWithHead___closed__2_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_startsWithHead___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(69) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_startsWithHead___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_startsWithHead___closed__3_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_startsWithHead___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(72) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_startsWithHead___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_startsWithHead___closed__4_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar(uint8_t v_c_1_){
_start:
{
uint32_t v___x_2_; uint32_t v___x_10_; uint8_t v___x_11_; 
v___x_2_ = lean_uint8_to_uint32(v_c_1_);
v___x_10_ = 33;
v___x_11_ = lean_uint32_dec_le(v___x_10_, v___x_2_);
if (v___x_11_ == 0)
{
goto v___jp_3_;
}
else
{
uint32_t v___x_12_; uint8_t v___x_13_; 
v___x_12_ = 126;
v___x_13_ = lean_uint32_dec_le(v___x_2_, v___x_12_);
if (v___x_13_ == 0)
{
goto v___jp_3_;
}
else
{
return v___x_13_;
}
}
v___jp_3_:
{
uint32_t v___x_4_; uint8_t v___x_5_; 
v___x_4_ = 128;
v___x_5_ = lean_uint32_dec_le(v___x_4_, v___x_2_);
if (v___x_5_ == 0)
{
uint32_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = 32;
v___x_7_ = lean_uint32_dec_eq(v___x_2_, v___x_6_);
if (v___x_7_ == 0)
{
uint32_t v___x_8_; uint8_t v___x_9_; 
v___x_8_ = 9;
v___x_9_ = lean_uint32_dec_eq(v___x_2_, v___x_8_);
return v___x_9_;
}
else
{
return v___x_7_;
}
}
else
{
return v___x_5_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar___boxed(lean_object* v_c_14_){
_start:
{
uint8_t v_c_boxed_15_; uint8_t v_res_16_; lean_object* v_r_17_; 
v_c_boxed_15_ = lean_unbox(v_c_14_);
v_res_16_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFieldVChar(v_c_boxed_15_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQdText(uint8_t v_c_18_){
_start:
{
uint32_t v___x_19_; uint32_t v___x_25_; uint8_t v___x_26_; 
v___x_19_ = lean_uint8_to_uint32(v_c_18_);
v___x_25_ = 9;
v___x_26_ = lean_uint32_dec_eq(v___x_19_, v___x_25_);
if (v___x_26_ == 0)
{
uint32_t v___x_27_; uint8_t v___x_28_; 
v___x_27_ = 32;
v___x_28_ = lean_uint32_dec_eq(v___x_19_, v___x_27_);
if (v___x_28_ == 0)
{
uint32_t v___x_29_; uint8_t v___x_30_; 
v___x_29_ = 33;
v___x_30_ = lean_uint32_dec_eq(v___x_19_, v___x_29_);
if (v___x_30_ == 0)
{
uint32_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 35;
v___x_32_ = lean_uint32_dec_le(v___x_31_, v___x_19_);
if (v___x_32_ == 0)
{
goto v___jp_20_;
}
else
{
uint32_t v___x_33_; uint8_t v___x_34_; 
v___x_33_ = 91;
v___x_34_ = lean_uint32_dec_le(v___x_19_, v___x_33_);
if (v___x_34_ == 0)
{
goto v___jp_20_;
}
else
{
return v___x_34_;
}
}
}
else
{
return v___x_30_;
}
}
else
{
return v___x_28_;
}
}
else
{
return v___x_26_;
}
v___jp_20_:
{
uint32_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 93;
v___x_22_ = lean_uint32_dec_le(v___x_21_, v___x_19_);
if (v___x_22_ == 0)
{
return v___x_22_;
}
else
{
uint32_t v___x_23_; uint8_t v___x_24_; 
v___x_23_ = 126;
v___x_24_ = lean_uint32_dec_le(v___x_19_, v___x_23_);
return v___x_24_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQdText___boxed(lean_object* v_c_35_){
_start:
{
uint8_t v_c_boxed_36_; uint8_t v_res_37_; lean_object* v_r_38_; 
v_c_boxed_36_ = lean_unbox(v_c_35_);
v_res_37_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQdText(v_c_boxed_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte(uint8_t v_c_39_){
_start:
{
uint32_t v___x_40_; uint32_t v___x_41_; uint8_t v___x_42_; 
v___x_40_ = lean_uint8_to_uint32(v_c_39_);
v___x_41_ = 32;
v___x_42_ = lean_uint32_dec_eq(v___x_40_, v___x_41_);
if (v___x_42_ == 0)
{
uint32_t v___x_43_; uint8_t v___x_44_; 
v___x_43_ = 9;
v___x_44_ = lean_uint32_dec_eq(v___x_40_, v___x_43_);
return v___x_44_;
}
else
{
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte___boxed(lean_object* v_c_45_){
_start:
{
uint8_t v_c_boxed_46_; uint8_t v_res_47_; lean_object* v_r_48_; 
v_c_boxed_46_ = lean_unbox(v_c_45_);
v_res_47_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOwsByte(v_c_boxed_46_);
v_r_48_ = lean_box(v_res_47_);
return v_r_48_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_optionalUnlessEof___redArg(lean_object* v_p_49_, lean_object* v_it_50_){
_start:
{
lean_object* v___x_51_; 
lean_inc_ref(v_it_50_);
v___x_51_ = lean_apply_1(v_p_49_, v_it_50_);
if (lean_obj_tag(v___x_51_) == 0)
{
lean_object* v_pos_52_; lean_object* v_res_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_61_; 
lean_dec_ref(v_it_50_);
v_pos_52_ = lean_ctor_get(v___x_51_, 0);
v_res_53_ = lean_ctor_get(v___x_51_, 1);
v_isSharedCheck_61_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_61_ == 0)
{
v___x_55_ = v___x_51_;
v_isShared_56_ = v_isSharedCheck_61_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_res_53_);
lean_inc(v_pos_52_);
lean_dec(v___x_51_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_61_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_57_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_57_, 0, v_res_53_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v___x_57_);
v___x_59_ = v___x_55_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_60_; 
v_reuseFailAlloc_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_60_, 0, v_pos_52_);
lean_ctor_set(v_reuseFailAlloc_60_, 1, v___x_57_);
v___x_59_ = v_reuseFailAlloc_60_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
return v___x_59_;
}
}
}
else
{
lean_object* v_err_62_; 
v_err_62_ = lean_ctor_get(v___x_51_, 1);
lean_inc(v_err_62_);
if (lean_obj_tag(v_err_62_) == 0)
{
lean_object* v_pos_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_70_; 
lean_dec_ref(v_it_50_);
v_pos_63_ = lean_ctor_get(v___x_51_, 0);
v_isSharedCheck_70_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_70_ == 0)
{
lean_object* v_unused_71_; 
v_unused_71_ = lean_ctor_get(v___x_51_, 1);
lean_dec(v_unused_71_);
v___x_65_ = v___x_51_;
v_isShared_66_ = v_isSharedCheck_70_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_pos_63_);
lean_dec(v___x_51_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_70_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_68_; 
if (v_isShared_66_ == 0)
{
v___x_68_ = v___x_65_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_pos_63_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_err_62_);
v___x_68_ = v_reuseFailAlloc_69_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
return v___x_68_;
}
}
}
else
{
lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_79_; 
lean_dec(v_err_62_);
v_isSharedCheck_79_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_79_ == 0)
{
lean_object* v_unused_80_; lean_object* v_unused_81_; 
v_unused_80_ = lean_ctor_get(v___x_51_, 1);
lean_dec(v_unused_80_);
v_unused_81_ = lean_ctor_get(v___x_51_, 0);
lean_dec(v_unused_81_);
v___x_73_ = v___x_51_;
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
else
{
lean_dec(v___x_51_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_75_ = lean_box(0);
if (v_isShared_74_ == 0)
{
lean_ctor_set_tag(v___x_73_, 0);
lean_ctor_set(v___x_73_, 1, v___x_75_);
lean_ctor_set(v___x_73_, 0, v_it_50_);
v___x_77_ = v___x_73_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_it_50_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_optionalUnlessEof(lean_object* v_00_u03b1_82_, lean_object* v_p_83_, lean_object* v_it_84_){
_start:
{
lean_object* v___x_85_; 
lean_inc_ref(v_it_84_);
v___x_85_ = lean_apply_1(v_p_83_, v_it_84_);
if (lean_obj_tag(v___x_85_) == 0)
{
lean_object* v_pos_86_; lean_object* v_res_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_95_; 
lean_dec_ref(v_it_84_);
v_pos_86_ = lean_ctor_get(v___x_85_, 0);
v_res_87_ = lean_ctor_get(v___x_85_, 1);
v_isSharedCheck_95_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_95_ == 0)
{
v___x_89_ = v___x_85_;
v_isShared_90_ = v_isSharedCheck_95_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_res_87_);
lean_inc(v_pos_86_);
lean_dec(v___x_85_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_95_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v_res_87_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 1, v___x_91_);
v___x_93_ = v___x_89_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_pos_86_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v___x_91_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
}
else
{
lean_object* v_err_96_; 
v_err_96_ = lean_ctor_get(v___x_85_, 1);
lean_inc(v_err_96_);
if (lean_obj_tag(v_err_96_) == 0)
{
lean_object* v_pos_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_104_; 
lean_dec_ref(v_it_84_);
v_pos_97_ = lean_ctor_get(v___x_85_, 0);
v_isSharedCheck_104_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; 
v_unused_105_ = lean_ctor_get(v___x_85_, 1);
lean_dec(v_unused_105_);
v___x_99_ = v___x_85_;
v_isShared_100_ = v_isSharedCheck_104_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_pos_97_);
lean_dec(v___x_85_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_104_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_102_; 
if (v_isShared_100_ == 0)
{
v___x_102_ = v___x_99_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_pos_97_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v_err_96_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
return v___x_102_;
}
}
}
else
{
lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_113_; 
lean_dec(v_err_96_);
v_isSharedCheck_113_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_113_ == 0)
{
lean_object* v_unused_114_; lean_object* v_unused_115_; 
v_unused_114_ = lean_ctor_get(v___x_85_, 1);
lean_dec(v_unused_114_);
v_unused_115_ = lean_ctor_get(v___x_85_, 0);
lean_dec(v_unused_115_);
v___x_107_ = v___x_85_;
v_isShared_108_ = v_isSharedCheck_113_;
goto v_resetjp_106_;
}
else
{
lean_dec(v___x_85_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_113_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_109_; lean_object* v___x_111_; 
v___x_109_ = lean_box(0);
if (v_isShared_108_ == 0)
{
lean_ctor_set_tag(v___x_107_, 0);
lean_ctor_set(v___x_107_, 1, v___x_109_);
lean_ctor_set(v___x_107_, 0, v_it_84_);
v___x_111_ = v___x_107_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_it_84_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v___x_109_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(lean_object* v_parser_118_, lean_object* v_maxCount_119_, lean_object* v_acc_120_, lean_object* v_a_121_){
_start:
{
lean_object* v___x_122_; 
lean_inc_ref(v_parser_118_);
lean_inc_ref(v_a_121_);
v___x_122_ = lean_apply_1(v_parser_118_, v_a_121_);
if (lean_obj_tag(v___x_122_) == 0)
{
lean_object* v_res_123_; 
v_res_123_ = lean_ctor_get(v___x_122_, 1);
lean_inc(v_res_123_);
if (lean_obj_tag(v_res_123_) == 0)
{
lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_130_; 
lean_dec_ref(v_parser_118_);
v_isSharedCheck_130_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_130_ == 0)
{
lean_object* v_unused_131_; lean_object* v_unused_132_; 
v_unused_131_ = lean_ctor_get(v___x_122_, 1);
lean_dec(v_unused_131_);
v_unused_132_ = lean_ctor_get(v___x_122_, 0);
lean_dec(v_unused_132_);
v___x_125_ = v___x_122_;
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
else
{
lean_dec(v___x_122_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_128_; 
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v_acc_120_);
lean_ctor_set(v___x_125_, 0, v_a_121_);
v___x_128_ = v___x_125_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_a_121_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_acc_120_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
else
{
lean_object* v_pos_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_161_; 
lean_dec_ref(v_a_121_);
v_pos_133_ = lean_ctor_get(v___x_122_, 0);
v_isSharedCheck_161_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_161_ == 0)
{
lean_object* v_unused_162_; 
v_unused_162_ = lean_ctor_get(v___x_122_, 1);
lean_dec(v_unused_162_);
v___x_135_ = v___x_122_;
v_isShared_136_ = v_isSharedCheck_161_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_pos_133_);
lean_dec(v___x_122_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_161_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v_val_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_160_; 
v_val_137_ = lean_ctor_get(v_res_123_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v_res_123_);
if (v_isSharedCheck_160_ == 0)
{
v___x_139_ = v_res_123_;
v_isShared_140_ = v_isSharedCheck_160_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_val_137_);
lean_dec(v_res_123_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_160_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_141_ = lean_array_get_size(v_acc_120_);
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = lean_nat_add(v___x_141_, v___x_142_);
v___x_144_ = lean_nat_dec_lt(v_maxCount_119_, v___x_143_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; 
lean_dec(v___x_143_);
lean_del_object(v___x_139_);
lean_del_object(v___x_135_);
v___x_145_ = lean_array_push(v_acc_120_, v_val_137_);
v_acc_120_ = v___x_145_;
v_a_121_ = v_pos_133_;
goto _start;
}
else
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; 
lean_dec(v_val_137_);
lean_dec_ref(v_acc_120_);
lean_dec_ref(v_parser_118_);
v___x_147_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__0));
v___x_148_ = l_Nat_reprFast(v___x_143_);
lean_dec(v___x_143_);
v___x_149_ = lean_string_append(v___x_147_, v___x_148_);
lean_dec_ref(v___x_148_);
v___x_150_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___closed__1));
v___x_151_ = lean_string_append(v___x_149_, v___x_150_);
v___x_152_ = l_Nat_reprFast(v_maxCount_119_);
v___x_153_ = lean_string_append(v___x_151_, v___x_152_);
lean_dec_ref(v___x_152_);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 0, v___x_153_);
v___x_155_ = v___x_139_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_153_);
v___x_155_ = v_reuseFailAlloc_159_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_157_; 
if (v_isShared_136_ == 0)
{
lean_ctor_set_tag(v___x_135_, 1);
lean_ctor_set(v___x_135_, 1, v___x_155_);
v___x_157_ = v___x_135_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v_pos_133_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v___x_155_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
}
}
}
}
}
else
{
lean_object* v_err_163_; 
lean_dec_ref(v_parser_118_);
v_err_163_ = lean_ctor_get(v___x_122_, 1);
lean_inc(v_err_163_);
if (lean_obj_tag(v_err_163_) == 0)
{
lean_object* v_pos_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
lean_dec_ref(v_a_121_);
lean_dec_ref(v_acc_120_);
v_pos_164_ = lean_ctor_get(v___x_122_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; 
v_unused_172_ = lean_ctor_get(v___x_122_, 1);
lean_dec(v_unused_172_);
v___x_166_ = v___x_122_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_pos_164_);
lean_dec(v___x_122_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_pos_164_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_err_163_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
else
{
lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_179_; 
lean_dec(v_err_163_);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_179_ == 0)
{
lean_object* v_unused_180_; lean_object* v_unused_181_; 
v_unused_180_ = lean_ctor_get(v___x_122_, 1);
lean_dec(v_unused_180_);
v_unused_181_ = lean_ctor_get(v___x_122_, 0);
lean_dec(v_unused_181_);
v___x_174_ = v___x_122_;
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
else
{
lean_dec(v___x_122_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_177_; 
if (v_isShared_175_ == 0)
{
lean_ctor_set_tag(v___x_174_, 0);
lean_ctor_set(v___x_174_, 1, v_acc_120_);
lean_ctor_set(v___x_174_, 0, v_a_121_);
v___x_177_ = v___x_174_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_a_121_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_acc_120_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg___boxed(lean_object* v_parser_182_, lean_object* v_maxCount_183_, lean_object* v_acc_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_182_, v_maxCount_183_, v_acc_184_, v_a_185_);
lean_dec(v_maxCount_183_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go(lean_object* v_00_u03b1_187_, lean_object* v_parser_188_, lean_object* v_maxCount_189_, lean_object* v_acc_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_188_, v_maxCount_189_, v_acc_190_, v_a_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___boxed(lean_object* v_00_u03b1_193_, lean_object* v_parser_194_, lean_object* v_maxCount_195_, lean_object* v_acc_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go(v_00_u03b1_193_, v_parser_194_, v_maxCount_195_, v_acc_196_, v_a_197_);
lean_dec(v_maxCount_195_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(lean_object* v_parser_201_, lean_object* v_maxCount_202_, lean_object* v_a_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0));
v___x_205_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_201_, v_maxCount_202_, v___x_204_, v_a_203_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___boxed(lean_object* v_parser_206_, lean_object* v_maxCount_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v_parser_206_, v_maxCount_207_, v_a_208_);
lean_dec(v_maxCount_207_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(lean_object* v_00_u03b1_210_, lean_object* v_parser_211_, lean_object* v_maxCount_212_, lean_object* v_a_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v_parser_211_, v_maxCount_212_, v_a_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___boxed(lean_object* v_00_u03b1_215_, lean_object* v_parser_216_, lean_object* v_maxCount_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(v_00_u03b1_215_, v_parser_216_, v_maxCount_217_, v_a_218_);
lean_dec(v_maxCount_217_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(lean_object* v_x_223_, lean_object* v_a_224_){
_start:
{
if (lean_obj_tag(v_x_223_) == 1)
{
lean_object* v_val_225_; lean_object* v___x_226_; 
v_val_225_ = lean_ctor_get(v_x_223_, 0);
lean_inc(v_val_225_);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v_a_224_);
lean_ctor_set(v___x_226_, 1, v_val_225_);
return v___x_226_;
}
else
{
lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_227_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1));
v___x_228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_228_, 0, v_a_224_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___boxed(lean_object* v_x_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_229_, v_a_230_);
lean_dec(v_x_229_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(lean_object* v_00_u03b1_232_, lean_object* v_x_233_, lean_object* v_a_234_){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_233_, v_a_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___boxed(lean_object* v_00_u03b1_236_, lean_object* v_x_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(v_00_u03b1_236_, v_x_237_, v_a_238_);
lean_dec(v_x_237_);
return v_res_239_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(lean_object* v_p_240_, lean_object* v_a_241_, size_t v_i_242_, size_t v_stop_243_){
_start:
{
uint8_t v___x_244_; 
v___x_244_ = lean_usize_dec_lt(v_i_242_, v_stop_243_);
if (v___x_244_ == 0)
{
lean_dec_ref(v_p_240_);
return v_i_242_;
}
else
{
uint8_t v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_245_ = lean_byte_array_uget(v_a_241_, v_i_242_);
v___x_246_ = lean_box(v___x_245_);
lean_inc_ref(v_p_240_);
v___x_247_ = lean_apply_1(v_p_240_, v___x_246_);
v___x_248_ = lean_unbox(v___x_247_);
if (v___x_248_ == 0)
{
lean_dec_ref(v_p_240_);
return v_i_242_;
}
else
{
size_t v___x_249_; size_t v___x_250_; 
v___x_249_ = ((size_t)1ULL);
v___x_250_ = lean_usize_add(v_i_242_, v___x_249_);
v_i_242_ = v___x_250_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg___boxed(lean_object* v_p_252_, lean_object* v_a_253_, lean_object* v_i_254_, lean_object* v_stop_255_){
_start:
{
size_t v_i_boxed_256_; size_t v_stop_boxed_257_; size_t v_res_258_; lean_object* v_r_259_; 
v_i_boxed_256_ = lean_unbox_usize(v_i_254_);
lean_dec(v_i_254_);
v_stop_boxed_257_ = lean_unbox_usize(v_stop_255_);
lean_dec(v_stop_255_);
v_res_258_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_252_, v_a_253_, v_i_boxed_256_, v_stop_boxed_257_);
lean_dec_ref(v_a_253_);
v_r_259_ = lean_box_usize(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(lean_object* v_p_260_, lean_object* v_a_261_, size_t v_i_262_, size_t v_stop_263_, lean_object* v_hs_264_){
_start:
{
size_t v___x_265_; 
v___x_265_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_260_, v_a_261_, v_i_262_, v_stop_263_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___boxed(lean_object* v_p_266_, lean_object* v_a_267_, lean_object* v_i_268_, lean_object* v_stop_269_, lean_object* v_hs_270_){
_start:
{
size_t v_i_boxed_271_; size_t v_stop_boxed_272_; size_t v_res_273_; lean_object* v_r_274_; 
v_i_boxed_271_ = lean_unbox_usize(v_i_268_);
lean_dec(v_i_268_);
v_stop_boxed_272_ = lean_unbox_usize(v_stop_269_);
lean_dec(v_stop_269_);
v_res_273_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(v_p_266_, v_a_267_, v_i_boxed_271_, v_stop_boxed_272_, v_hs_270_);
lean_dec_ref(v_a_267_);
v_r_274_ = lean_box_usize(v_res_273_);
return v_r_274_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = l_System_Platform_numBits;
v___x_276_ = lean_unsigned_to_nat(2u);
v___x_277_ = lean_nat_pow(v___x_276_, v___x_275_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(lean_object* v_p_278_, lean_object* v_a_279_, lean_object* v_i_280_, lean_object* v_stop_281_){
_start:
{
lean_object* v___y_283_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_byte_array_size(v_a_279_);
v___x_292_ = lean_nat_dec_le(v_stop_281_, v___x_291_);
if (v___x_292_ == 0)
{
lean_dec(v_stop_281_);
v___y_283_ = v___x_291_;
goto v___jp_282_;
}
else
{
v___y_283_ = v_stop_281_;
goto v___jp_282_;
}
v___jp_282_:
{
uint8_t v___x_284_; 
v___x_284_ = lean_nat_dec_le(v_i_280_, v___y_283_);
if (v___x_284_ == 0)
{
lean_dec(v___y_283_);
lean_dec_ref(v_p_278_);
lean_inc(v_i_280_);
return v_i_280_;
}
else
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_286_ = lean_nat_dec_lt(v___y_283_, v___x_285_);
if (v___x_286_ == 0)
{
lean_dec(v___y_283_);
lean_dec_ref(v_p_278_);
lean_inc(v_i_280_);
return v_i_280_;
}
else
{
size_t v___x_287_; size_t v___x_288_; size_t v___x_289_; lean_object* v___x_290_; 
v___x_287_ = lean_usize_of_nat(v_i_280_);
v___x_288_ = lean_usize_of_nat(v___y_283_);
lean_dec(v___y_283_);
v___x_289_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_278_, v_a_279_, v___x_287_, v___x_288_);
v___x_290_ = lean_usize_to_nat(v___x_289_);
return v___x_290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___boxed(lean_object* v_p_293_, lean_object* v_a_294_, lean_object* v_i_295_, lean_object* v_stop_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(v_p_293_, v_a_294_, v_i_295_, v_stop_296_);
lean_dec(v_i_295_);
lean_dec_ref(v_a_294_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(lean_object* v_p_298_, lean_object* v_limit_299_, lean_object* v_it_300_){
_start:
{
lean_object* v_array_301_; lean_object* v_idx_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_346_; 
v_array_301_ = lean_ctor_get(v_it_300_, 0);
v_idx_302_ = lean_ctor_get(v_it_300_, 1);
v_isSharedCheck_346_ = !lean_is_exclusive(v_it_300_);
if (v_isSharedCheck_346_ == 0)
{
v___x_304_ = v_it_300_;
v_isShared_305_ = v_isSharedCheck_346_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_idx_302_);
lean_inc(v_array_301_);
lean_dec(v_it_300_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_346_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v___y_307_; lean_object* v_lower_308_; lean_object* v_upper_309_; lean_object* v___y_313_; lean_object* v___y_314_; lean_object* v___y_315_; lean_object* v___y_316_; lean_object* v___y_319_; lean_object* v_stop_326_; lean_object* v___y_328_; lean_object* v___y_336_; lean_object* v___x_344_; uint8_t v___x_345_; 
v_stop_326_ = lean_nat_add(v_idx_302_, v_limit_299_);
v___x_344_ = lean_byte_array_size(v_array_301_);
v___x_345_ = lean_nat_dec_le(v_stop_326_, v___x_344_);
if (v___x_345_ == 0)
{
v___y_336_ = v___x_344_;
goto v___jp_335_;
}
else
{
lean_inc(v_stop_326_);
v___y_336_ = v_stop_326_;
goto v___jp_335_;
}
v___jp_306_:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = l_ByteArray_toByteSlice(v_array_301_, v_lower_308_, v_upper_309_);
v___x_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_311_, 0, v___y_307_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
return v___x_311_;
}
v___jp_312_:
{
uint8_t v___x_317_; 
v___x_317_ = lean_nat_dec_le(v___y_315_, v___y_313_);
if (v___x_317_ == 0)
{
lean_dec(v___y_315_);
v___y_307_ = v___y_314_;
v_lower_308_ = v___y_316_;
v_upper_309_ = v___y_313_;
goto v___jp_306_;
}
else
{
lean_dec(v___y_313_);
v___y_307_ = v___y_314_;
v_lower_308_ = v___y_316_;
v_upper_309_ = v___y_315_;
goto v___jp_306_;
}
}
v___jp_318_:
{
lean_object* v___x_321_; 
lean_inc(v___y_319_);
lean_inc_ref(v_array_301_);
if (v_isShared_305_ == 0)
{
lean_ctor_set(v___x_304_, 1, v___y_319_);
v___x_321_ = v___x_304_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_array_301_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v___y_319_);
v___x_321_ = v_reuseFailAlloc_325_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_322_ = lean_unsigned_to_nat(0u);
v___x_323_ = lean_byte_array_size(v_array_301_);
v___x_324_ = lean_nat_dec_le(v_idx_302_, v___x_322_);
if (v___x_324_ == 0)
{
v___y_313_ = v___x_323_;
v___y_314_ = v___x_321_;
v___y_315_ = v___y_319_;
v___y_316_ = v_idx_302_;
goto v___jp_312_;
}
else
{
lean_dec(v_idx_302_);
v___y_313_ = v___x_323_;
v___y_314_ = v___x_321_;
v___y_315_ = v___y_319_;
v___y_316_ = v___x_322_;
goto v___jp_312_;
}
}
}
v___jp_327_:
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = lean_byte_array_size(v_array_301_);
v___x_330_ = lean_nat_dec_le(v___x_329_, v___y_328_);
if (v___x_330_ == 0)
{
lean_dec(v_stop_326_);
v___y_319_ = v___y_328_;
goto v___jp_318_;
}
else
{
uint8_t v___x_331_; 
v___x_331_ = lean_nat_dec_lt(v___y_328_, v_stop_326_);
lean_dec(v_stop_326_);
if (v___x_331_ == 0)
{
v___y_319_ = v___y_328_;
goto v___jp_318_;
}
else
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
lean_del_object(v___x_304_);
lean_dec(v_idx_302_);
v___x_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_332_, 0, v_array_301_);
lean_ctor_set(v___x_332_, 1, v___y_328_);
v___x_333_ = lean_box(0);
v___x_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
return v___x_334_;
}
}
}
v___jp_335_:
{
uint8_t v___x_337_; 
v___x_337_ = lean_nat_dec_le(v_idx_302_, v___y_336_);
if (v___x_337_ == 0)
{
lean_dec(v___y_336_);
lean_dec_ref(v_p_298_);
lean_inc(v_idx_302_);
v___y_328_ = v_idx_302_;
goto v___jp_327_;
}
else
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_339_ = lean_nat_dec_lt(v___y_336_, v___x_338_);
if (v___x_339_ == 0)
{
lean_dec(v___y_336_);
lean_dec_ref(v_p_298_);
lean_inc(v_idx_302_);
v___y_328_ = v_idx_302_;
goto v___jp_327_;
}
else
{
size_t v___x_340_; size_t v___x_341_; size_t v___x_342_; lean_object* v___x_343_; 
v___x_340_ = lean_usize_of_nat(v_idx_302_);
v___x_341_ = lean_usize_of_nat(v___y_336_);
lean_dec(v___y_336_);
v___x_342_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_298_, v_array_301_, v___x_340_, v___x_341_);
v___x_343_ = lean_usize_to_nat(v___x_342_);
v___y_328_ = v___x_343_;
goto v___jp_327_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo___boxed(lean_object* v_p_347_, lean_object* v_limit_348_, lean_object* v_it_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(v_p_347_, v_limit_348_, v_it_349_);
lean_dec(v_limit_348_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(lean_object* v_p_354_, lean_object* v_limit_355_, lean_object* v_it_356_){
_start:
{
lean_object* v_array_357_; lean_object* v_idx_358_; lean_object* v___y_360_; lean_object* v_lower_361_; lean_object* v_upper_362_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___y_369_; lean_object* v___y_372_; lean_object* v_stop_388_; lean_object* v___y_390_; lean_object* v___y_406_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_array_357_ = lean_ctor_get(v_it_356_, 0);
v_idx_358_ = lean_ctor_get(v_it_356_, 1);
v_stop_388_ = lean_nat_add(v_idx_358_, v_limit_355_);
v___x_414_ = lean_byte_array_size(v_array_357_);
v___x_415_ = lean_nat_dec_le(v_stop_388_, v___x_414_);
if (v___x_415_ == 0)
{
v___y_406_ = v___x_414_;
goto v___jp_405_;
}
else
{
lean_inc(v_stop_388_);
v___y_406_ = v_stop_388_;
goto v___jp_405_;
}
v___jp_359_:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = l_ByteArray_toByteSlice(v_array_357_, v_lower_361_, v_upper_362_);
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v___y_360_);
lean_ctor_set(v___x_364_, 1, v___x_363_);
return v___x_364_;
}
v___jp_365_:
{
uint8_t v___x_370_; 
v___x_370_ = lean_nat_dec_le(v___y_366_, v___y_368_);
if (v___x_370_ == 0)
{
lean_dec(v___y_366_);
v___y_360_ = v___y_367_;
v_lower_361_ = v___y_369_;
v_upper_362_ = v___y_368_;
goto v___jp_359_;
}
else
{
lean_dec(v___y_368_);
v___y_360_ = v___y_367_;
v_lower_361_ = v___y_369_;
v_upper_362_ = v___y_366_;
goto v___jp_359_;
}
}
v___jp_371_:
{
uint8_t v___x_373_; 
v___x_373_ = lean_nat_dec_eq(v___y_372_, v_idx_358_);
if (v___x_373_ == 0)
{
lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_383_; 
lean_inc(v_idx_358_);
lean_inc_ref(v_array_357_);
v_isSharedCheck_383_ = !lean_is_exclusive(v_it_356_);
if (v_isSharedCheck_383_ == 0)
{
lean_object* v_unused_384_; lean_object* v_unused_385_; 
v_unused_384_ = lean_ctor_get(v_it_356_, 1);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_it_356_, 0);
lean_dec(v_unused_385_);
v___x_375_ = v_it_356_;
v_isShared_376_ = v_isSharedCheck_383_;
goto v_resetjp_374_;
}
else
{
lean_dec(v_it_356_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_383_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
lean_inc(v___y_372_);
lean_inc_ref(v_array_357_);
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 1, v___y_372_);
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_array_357_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v___y_372_);
v___x_378_ = v_reuseFailAlloc_382_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = lean_byte_array_size(v_array_357_);
v___x_381_ = lean_nat_dec_le(v_idx_358_, v___x_379_);
if (v___x_381_ == 0)
{
v___y_366_ = v___y_372_;
v___y_367_ = v___x_378_;
v___y_368_ = v___x_380_;
v___y_369_ = v_idx_358_;
goto v___jp_365_;
}
else
{
lean_dec(v_idx_358_);
v___y_366_ = v___y_372_;
v___y_367_ = v___x_378_;
v___y_368_ = v___x_380_;
v___y_369_ = v___x_379_;
goto v___jp_365_;
}
}
}
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; 
lean_dec(v___y_372_);
v___x_386_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_387_, 0, v_it_356_);
lean_ctor_set(v___x_387_, 1, v___x_386_);
return v___x_387_;
}
}
v___jp_389_:
{
lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_391_ = lean_byte_array_size(v_array_357_);
v___x_392_ = lean_nat_dec_le(v___x_391_, v___y_390_);
if (v___x_392_ == 0)
{
lean_dec(v_stop_388_);
v___y_372_ = v___y_390_;
goto v___jp_371_;
}
else
{
uint8_t v___x_393_; 
v___x_393_ = lean_nat_dec_lt(v___y_390_, v_stop_388_);
lean_dec(v_stop_388_);
if (v___x_393_ == 0)
{
v___y_372_ = v___y_390_;
goto v___jp_371_;
}
else
{
lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_402_; 
lean_inc_ref(v_array_357_);
v_isSharedCheck_402_ = !lean_is_exclusive(v_it_356_);
if (v_isSharedCheck_402_ == 0)
{
lean_object* v_unused_403_; lean_object* v_unused_404_; 
v_unused_403_ = lean_ctor_get(v_it_356_, 1);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_it_356_, 0);
lean_dec(v_unused_404_);
v___x_395_ = v_it_356_;
v_isShared_396_ = v_isSharedCheck_402_;
goto v_resetjp_394_;
}
else
{
lean_dec(v_it_356_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_402_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 1, v___y_390_);
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_array_357_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v___y_390_);
v___x_398_ = v_reuseFailAlloc_401_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = lean_box(0);
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_398_);
lean_ctor_set(v___x_400_, 1, v___x_399_);
return v___x_400_;
}
}
}
}
}
v___jp_405_:
{
uint8_t v___x_407_; 
v___x_407_ = lean_nat_dec_le(v_idx_358_, v___y_406_);
if (v___x_407_ == 0)
{
lean_dec(v___y_406_);
lean_dec_ref(v_p_354_);
lean_inc(v_idx_358_);
v___y_390_ = v_idx_358_;
goto v___jp_389_;
}
else
{
lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_408_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_409_ = lean_nat_dec_lt(v___y_406_, v___x_408_);
if (v___x_409_ == 0)
{
lean_dec(v___y_406_);
lean_dec_ref(v_p_354_);
lean_inc(v_idx_358_);
v___y_390_ = v_idx_358_;
goto v___jp_389_;
}
else
{
size_t v___x_410_; size_t v___x_411_; size_t v___x_412_; lean_object* v___x_413_; 
v___x_410_ = lean_usize_of_nat(v_idx_358_);
v___x_411_ = lean_usize_of_nat(v___y_406_);
lean_dec(v___y_406_);
v___x_412_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_354_, v_array_357_, v___x_410_, v___x_411_);
v___x_413_ = lean_usize_to_nat(v___x_412_);
v___y_390_ = v___x_413_;
goto v___jp_389_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___boxed(lean_object* v_p_416_, lean_object* v_limit_417_, lean_object* v_it_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(v_p_416_, v_limit_417_, v_it_418_);
lean_dec(v_limit_417_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(lean_object* v_limit_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_array_423_; lean_object* v_idx_424_; lean_object* v___y_426_; lean_object* v_lower_427_; lean_object* v_upper_428_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_438_; lean_object* v___x_454_; lean_object* v_stop_455_; lean_object* v___y_457_; lean_object* v___y_473_; lean_object* v___x_481_; uint8_t v___x_482_; 
v_array_423_ = lean_ctor_get(v_a_422_, 0);
v_idx_424_ = lean_ctor_get(v_a_422_, 1);
v___x_454_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_455_ = lean_nat_add(v_idx_424_, v_limit_421_);
v___x_481_ = lean_byte_array_size(v_array_423_);
v___x_482_ = lean_nat_dec_le(v_stop_455_, v___x_481_);
if (v___x_482_ == 0)
{
v___y_473_ = v___x_481_;
goto v___jp_472_;
}
else
{
lean_inc(v_stop_455_);
v___y_473_ = v_stop_455_;
goto v___jp_472_;
}
v___jp_425_:
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = l_ByteArray_toByteSlice(v_array_423_, v_lower_427_, v_upper_428_);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___y_426_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
return v___x_430_;
}
v___jp_431_:
{
uint8_t v___x_436_; 
v___x_436_ = lean_nat_dec_le(v___y_432_, v___y_434_);
if (v___x_436_ == 0)
{
lean_dec(v___y_432_);
v___y_426_ = v___y_433_;
v_lower_427_ = v___y_435_;
v_upper_428_ = v___y_434_;
goto v___jp_425_;
}
else
{
lean_dec(v___y_434_);
v___y_426_ = v___y_433_;
v_lower_427_ = v___y_435_;
v_upper_428_ = v___y_432_;
goto v___jp_425_;
}
}
v___jp_437_:
{
uint8_t v___x_439_; 
v___x_439_ = lean_nat_dec_eq(v___y_438_, v_idx_424_);
if (v___x_439_ == 0)
{
lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_449_; 
lean_inc(v_idx_424_);
lean_inc_ref(v_array_423_);
v_isSharedCheck_449_ = !lean_is_exclusive(v_a_422_);
if (v_isSharedCheck_449_ == 0)
{
lean_object* v_unused_450_; lean_object* v_unused_451_; 
v_unused_450_ = lean_ctor_get(v_a_422_, 1);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_a_422_, 0);
lean_dec(v_unused_451_);
v___x_441_ = v_a_422_;
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
else
{
lean_dec(v_a_422_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_444_; 
lean_inc(v___y_438_);
lean_inc_ref(v_array_423_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 1, v___y_438_);
v___x_444_ = v___x_441_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_array_423_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v___y_438_);
v___x_444_ = v_reuseFailAlloc_448_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_445_ = lean_unsigned_to_nat(0u);
v___x_446_ = lean_byte_array_size(v_array_423_);
v___x_447_ = lean_nat_dec_le(v_idx_424_, v___x_445_);
if (v___x_447_ == 0)
{
v___y_432_ = v___y_438_;
v___y_433_ = v___x_444_;
v___y_434_ = v___x_446_;
v___y_435_ = v_idx_424_;
goto v___jp_431_;
}
else
{
lean_dec(v_idx_424_);
v___y_432_ = v___y_438_;
v___y_433_ = v___x_444_;
v___y_434_ = v___x_446_;
v___y_435_ = v___x_445_;
goto v___jp_431_;
}
}
}
}
else
{
lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v___y_438_);
v___x_452_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_453_, 0, v_a_422_);
lean_ctor_set(v___x_453_, 1, v___x_452_);
return v___x_453_;
}
}
v___jp_456_:
{
lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_458_ = lean_byte_array_size(v_array_423_);
v___x_459_ = lean_nat_dec_le(v___x_458_, v___y_457_);
if (v___x_459_ == 0)
{
lean_dec(v_stop_455_);
v___y_438_ = v___y_457_;
goto v___jp_437_;
}
else
{
uint8_t v___x_460_; 
v___x_460_ = lean_nat_dec_lt(v___y_457_, v_stop_455_);
lean_dec(v_stop_455_);
if (v___x_460_ == 0)
{
v___y_438_ = v___y_457_;
goto v___jp_437_;
}
else
{
lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_469_; 
lean_inc_ref(v_array_423_);
v_isSharedCheck_469_ = !lean_is_exclusive(v_a_422_);
if (v_isSharedCheck_469_ == 0)
{
lean_object* v_unused_470_; lean_object* v_unused_471_; 
v_unused_470_ = lean_ctor_get(v_a_422_, 1);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_a_422_, 0);
lean_dec(v_unused_471_);
v___x_462_ = v_a_422_;
v_isShared_463_ = v_isSharedCheck_469_;
goto v_resetjp_461_;
}
else
{
lean_dec(v_a_422_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_469_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 1, v___y_457_);
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_array_423_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v___y_457_);
v___x_465_ = v_reuseFailAlloc_468_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = lean_box(0);
v___x_467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_467_, 0, v___x_465_);
lean_ctor_set(v___x_467_, 1, v___x_466_);
return v___x_467_;
}
}
}
}
}
v___jp_472_:
{
uint8_t v___x_474_; 
v___x_474_ = lean_nat_dec_le(v_idx_424_, v___y_473_);
if (v___x_474_ == 0)
{
lean_dec(v___y_473_);
lean_inc(v_idx_424_);
v___y_457_ = v_idx_424_;
goto v___jp_456_;
}
else
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_476_ = lean_nat_dec_lt(v___y_473_, v___x_475_);
if (v___x_476_ == 0)
{
lean_dec(v___y_473_);
lean_inc(v_idx_424_);
v___y_457_ = v_idx_424_;
goto v___jp_456_;
}
else
{
size_t v___x_477_; size_t v___x_478_; size_t v___x_479_; lean_object* v___x_480_; 
v___x_477_ = lean_usize_of_nat(v_idx_424_);
v___x_478_ = lean_usize_of_nat(v___y_473_);
lean_dec(v___y_473_);
v___x_479_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_454_, v_array_423_, v___x_477_, v___x_478_);
v___x_480_ = lean_usize_to_nat(v___x_479_);
v___y_457_ = v___x_480_;
goto v___jp_456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___boxed(lean_object* v_limit_483_, lean_object* v_a_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(v_limit_483_, v_a_484_);
lean_dec(v_limit_483_);
return v_res_485_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0));
v___x_488_ = lean_string_to_utf8(v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf(lean_object* v_a_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_491_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_490_, v_a_489_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(lean_object* v_limits_495_, lean_object* v_a_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_array_498_; lean_object* v_idx_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v_array_498_ = lean_ctor_get(v___y_497_, 0);
v_idx_499_ = lean_ctor_get(v___y_497_, 1);
v___x_500_ = lean_byte_array_size(v_array_498_);
v___x_501_ = lean_nat_dec_lt(v_idx_499_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; 
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___y_497_);
lean_ctor_set(v___x_502_, 1, v_a_496_);
return v___x_502_;
}
else
{
uint8_t v___x_503_; uint8_t v___x_504_; uint8_t v___x_505_; 
v___x_503_ = lean_byte_array_fget(v_array_498_, v_idx_499_);
v___x_504_ = 13;
v___x_505_ = lean_uint8_dec_eq(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v___y_497_);
lean_ctor_set(v___x_506_, 1, v_a_496_);
return v___x_506_;
}
else
{
lean_object* v_maxLeadingEmptyLines_507_; uint8_t v___x_508_; 
v_maxLeadingEmptyLines_507_ = lean_ctor_get(v_limits_495_, 11);
v___x_508_ = lean_nat_dec_le(v_maxLeadingEmptyLines_507_, v_a_496_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_510_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_509_, v___y_497_);
if (lean_obj_tag(v___x_510_) == 0)
{
lean_object* v_pos_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v_pos_511_ = lean_ctor_get(v___x_510_, 0);
lean_inc(v_pos_511_);
lean_dec_ref_known(v___x_510_, 2);
v___x_512_ = lean_unsigned_to_nat(1u);
v___x_513_ = lean_nat_add(v_a_496_, v___x_512_);
lean_dec(v_a_496_);
v_a_496_ = v___x_513_;
v___y_497_ = v_pos_511_;
goto _start;
}
else
{
lean_object* v_pos_515_; lean_object* v_err_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec(v_a_496_);
v_pos_515_ = lean_ctor_get(v___x_510_, 0);
v_err_516_ = lean_ctor_get(v___x_510_, 1);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_510_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_err_516_);
lean_inc(v_pos_515_);
lean_dec(v___x_510_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_pos_515_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_err_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
}
else
{
lean_object* v___x_524_; lean_object* v___x_525_; 
lean_dec(v_a_496_);
v___x_524_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1));
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v___y_497_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
return v___x_525_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___boxed(lean_object* v_limits_526_, lean_object* v_a_527_, lean_object* v___y_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_526_, v_a_527_, v___y_528_);
lean_dec_ref(v_limits_526_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(lean_object* v_limits_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_count_532_; lean_object* v___x_533_; 
v_count_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_530_, v_count_532_, v_a_531_);
if (lean_obj_tag(v___x_533_) == 0)
{
lean_object* v_pos_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_542_; 
v_pos_534_ = lean_ctor_get(v___x_533_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v___x_533_);
if (v_isSharedCheck_542_ == 0)
{
lean_object* v_unused_543_; 
v_unused_543_ = lean_ctor_get(v___x_533_, 1);
lean_dec(v_unused_543_);
v___x_536_ = v___x_533_;
v_isShared_537_ = v_isSharedCheck_542_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_pos_534_);
lean_dec(v___x_533_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_542_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_538_ = lean_box(0);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 1, v___x_538_);
v___x_540_ = v___x_536_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_pos_534_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v___x_538_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
}
else
{
lean_object* v_pos_544_; lean_object* v_err_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_552_; 
v_pos_544_ = lean_ctor_get(v___x_533_, 0);
v_err_545_ = lean_ctor_get(v___x_533_, 1);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_533_);
if (v_isSharedCheck_552_ == 0)
{
v___x_547_ = v___x_533_;
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_err_545_);
lean_inc(v_pos_544_);
lean_dec(v___x_533_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_pos_544_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_err_545_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines___boxed(lean_object* v_limits_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_553_, v_a_554_);
lean_dec_ref(v_limits_553_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(lean_object* v_limits_556_, lean_object* v_inst_557_, lean_object* v_a_558_, lean_object* v___y_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_556_, v_a_558_, v___y_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___boxed(lean_object* v_limits_561_, lean_object* v_inst_562_, lean_object* v_a_563_, lean_object* v___y_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(v_limits_561_, v_inst_562_, v_a_563_, v___y_564_);
lean_dec_ref(v_limits_561_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp(lean_object* v_a_569_){
_start:
{
lean_object* v_array_570_; lean_object* v_idx_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v_array_570_ = lean_ctor_get(v_a_569_, 0);
v_idx_571_ = lean_ctor_get(v_a_569_, 1);
v___x_572_ = lean_byte_array_size(v_array_570_);
v___x_573_ = lean_nat_dec_lt(v_idx_571_, v___x_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_box(0);
v___x_575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_575_, 0, v_a_569_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
return v___x_575_;
}
else
{
uint8_t v___x_576_; uint8_t v_got_577_; uint8_t v___x_578_; 
v___x_576_ = 32;
v_got_577_ = lean_byte_array_fget(v_array_570_, v_idx_571_);
v___x_578_ = lean_uint8_dec_eq(v_got_577_, v___x_576_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_579_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v_a_569_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
return v___x_580_;
}
else
{
lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_591_; 
lean_inc(v_idx_571_);
lean_inc_ref(v_array_570_);
v_isSharedCheck_591_ = !lean_is_exclusive(v_a_569_);
if (v_isSharedCheck_591_ == 0)
{
lean_object* v_unused_592_; lean_object* v_unused_593_; 
v_unused_592_ = lean_ctor_get(v_a_569_, 1);
lean_dec(v_unused_592_);
v_unused_593_ = lean_ctor_get(v_a_569_, 0);
lean_dec(v_unused_593_);
v___x_582_ = v_a_569_;
v_isShared_583_ = v_isSharedCheck_591_;
goto v_resetjp_581_;
}
else
{
lean_dec(v_a_569_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_591_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_587_; 
v___x_584_ = lean_unsigned_to_nat(1u);
v___x_585_ = lean_nat_add(v_idx_571_, v___x_584_);
lean_dec(v_idx_571_);
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 1, v___x_585_);
v___x_587_ = v___x_582_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_array_570_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v___x_585_);
v___x_587_ = v_reuseFailAlloc_590_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_588_ = lean_box(0);
v___x_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_589_, 0, v___x_587_);
lean_ctor_set(v___x_589_, 1, v___x_588_);
return v___x_589_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(lean_object* v_limits_598_, lean_object* v_a_599_){
_start:
{
lean_object* v_pos_601_; lean_object* v_pos_605_; lean_object* v_maxSpaceSequence_608_; lean_object* v_array_609_; lean_object* v_idx_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_648_; 
v_maxSpaceSequence_608_ = lean_ctor_get(v_limits_598_, 10);
v_array_609_ = lean_ctor_get(v_a_599_, 0);
v_idx_610_ = lean_ctor_get(v_a_599_, 1);
v_isSharedCheck_648_ = !lean_is_exclusive(v_a_599_);
if (v_isSharedCheck_648_ == 0)
{
v___x_612_ = v_a_599_;
v_isShared_613_ = v_isSharedCheck_648_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_idx_610_);
lean_inc(v_array_609_);
lean_dec(v_a_599_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_648_;
goto v_resetjp_611_;
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_603_, 0, v_pos_601_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
return v___x_603_;
}
v___jp_604_:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_box(0);
v___x_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_607_, 0, v_pos_605_);
lean_ctor_set(v___x_607_, 1, v___x_606_);
return v___x_607_;
}
v_resetjp_611_:
{
lean_object* v___y_615_; lean_object* v___x_627_; lean_object* v_stop_628_; lean_object* v___y_630_; lean_object* v___y_638_; lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_627_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_628_ = lean_nat_add(v_idx_610_, v_maxSpaceSequence_608_);
v___x_646_ = lean_byte_array_size(v_array_609_);
v___x_647_ = lean_nat_dec_le(v_stop_628_, v___x_646_);
if (v___x_647_ == 0)
{
v___y_638_ = v___x_646_;
goto v___jp_637_;
}
else
{
lean_inc(v_stop_628_);
v___y_638_ = v_stop_628_;
goto v___jp_637_;
}
v___jp_614_:
{
lean_object* v___x_617_; 
lean_inc(v___y_615_);
lean_inc_ref(v_array_609_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 1, v___y_615_);
v___x_617_ = v___x_612_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_array_609_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v___y_615_);
v___x_617_ = v_reuseFailAlloc_626_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_618_; uint8_t v___x_619_; 
v___x_618_ = lean_byte_array_size(v_array_609_);
v___x_619_ = lean_nat_dec_lt(v___y_615_, v___x_618_);
if (v___x_619_ == 0)
{
lean_dec(v___y_615_);
lean_dec_ref(v_array_609_);
v_pos_605_ = v___x_617_;
goto v___jp_604_;
}
else
{
uint8_t v___x_620_; uint32_t v___x_621_; uint32_t v___x_622_; uint8_t v___x_623_; 
v___x_620_ = lean_byte_array_fget(v_array_609_, v___y_615_);
lean_dec(v___y_615_);
lean_dec_ref(v_array_609_);
v___x_621_ = lean_uint8_to_uint32(v___x_620_);
v___x_622_ = 32;
v___x_623_ = lean_uint32_dec_eq(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
uint32_t v___x_624_; uint8_t v___x_625_; 
v___x_624_ = 9;
v___x_625_ = lean_uint32_dec_eq(v___x_621_, v___x_624_);
if (v___x_625_ == 0)
{
v_pos_605_ = v___x_617_;
goto v___jp_604_;
}
else
{
v_pos_601_ = v___x_617_;
goto v___jp_600_;
}
}
else
{
v_pos_601_ = v___x_617_;
goto v___jp_600_;
}
}
}
}
v___jp_629_:
{
lean_object* v___x_631_; uint8_t v___x_632_; 
v___x_631_ = lean_byte_array_size(v_array_609_);
v___x_632_ = lean_nat_dec_le(v___x_631_, v___y_630_);
if (v___x_632_ == 0)
{
lean_dec(v_stop_628_);
v___y_615_ = v___y_630_;
goto v___jp_614_;
}
else
{
uint8_t v___x_633_; 
v___x_633_ = lean_nat_dec_lt(v___y_630_, v_stop_628_);
lean_dec(v_stop_628_);
if (v___x_633_ == 0)
{
v___y_615_ = v___y_630_;
goto v___jp_614_;
}
else
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
lean_del_object(v___x_612_);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v_array_609_);
lean_ctor_set(v___x_634_, 1, v___y_630_);
v___x_635_ = lean_box(0);
v___x_636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_634_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
return v___x_636_;
}
}
}
v___jp_637_:
{
uint8_t v___x_639_; 
v___x_639_ = lean_nat_dec_le(v_idx_610_, v___y_638_);
if (v___x_639_ == 0)
{
lean_dec(v___y_638_);
v___y_630_ = v_idx_610_;
goto v___jp_629_;
}
else
{
lean_object* v___x_640_; uint8_t v___x_641_; 
v___x_640_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_641_ = lean_nat_dec_lt(v___y_638_, v___x_640_);
if (v___x_641_ == 0)
{
lean_dec(v___y_638_);
v___y_630_ = v_idx_610_;
goto v___jp_629_;
}
else
{
size_t v___x_642_; size_t v___x_643_; size_t v___x_644_; lean_object* v___x_645_; 
v___x_642_ = lean_usize_of_nat(v_idx_610_);
lean_dec(v_idx_610_);
v___x_643_ = lean_usize_of_nat(v___y_638_);
lean_dec(v___y_638_);
v___x_644_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_627_, v_array_609_, v___x_642_, v___x_643_);
v___x_645_ = lean_usize_to_nat(v___x_644_);
v___y_630_ = v___x_645_;
goto v___jp_629_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___boxed(lean_object* v_limits_649_, lean_object* v_a_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(v_limits_649_, v_a_650_);
lean_dec_ref(v_limits_649_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(lean_object* v_a_653_){
_start:
{
lean_object* v_array_654_; lean_object* v_idx_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v_array_654_ = lean_ctor_get(v_a_653_, 0);
v_idx_655_ = lean_ctor_get(v_a_653_, 1);
v___x_656_ = lean_byte_array_size(v_array_654_);
v___x_657_ = lean_nat_dec_lt(v_idx_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_658_ = lean_box(0);
v___x_659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_659_, 0, v_a_653_);
lean_ctor_set(v___x_659_, 1, v___x_658_);
return v___x_659_;
}
else
{
lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_715_; 
lean_inc(v_idx_655_);
lean_inc_ref(v_array_654_);
v_isSharedCheck_715_ = !lean_is_exclusive(v_a_653_);
if (v_isSharedCheck_715_ == 0)
{
lean_object* v_unused_716_; lean_object* v_unused_717_; 
v_unused_716_ = lean_ctor_get(v_a_653_, 1);
lean_dec(v_unused_716_);
v_unused_717_ = lean_ctor_get(v_a_653_, 0);
lean_dec(v_unused_717_);
v___x_661_ = v_a_653_;
v_isShared_662_ = v_isSharedCheck_715_;
goto v_resetjp_660_;
}
else
{
lean_dec(v_a_653_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_715_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
uint8_t v_c_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v_it_x27_667_; 
v_c_663_ = lean_byte_array_fget(v_array_654_, v_idx_655_);
v___x_664_ = lean_unsigned_to_nat(1u);
v___x_665_ = lean_nat_add(v_idx_655_, v___x_664_);
lean_dec(v_idx_655_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v___x_665_);
v_it_x27_667_ = v___x_661_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_array_654_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v___x_665_);
v_it_x27_667_ = v_reuseFailAlloc_714_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
uint8_t v___x_710_; uint8_t v___x_711_; 
v___x_710_ = 48;
v___x_711_ = lean_uint8_dec_le(v___x_710_, v_c_663_);
if (v___x_711_ == 0)
{
goto v___jp_705_;
}
else
{
uint8_t v___x_712_; uint8_t v___x_713_; 
v___x_712_ = 57;
v___x_713_ = lean_uint8_dec_le(v_c_663_, v___x_712_);
if (v___x_713_ == 0)
{
goto v___jp_705_;
}
else
{
goto v___jp_685_;
}
}
v___jp_668_:
{
uint8_t v___x_669_; uint8_t v___x_670_; uint8_t v___x_671_; uint8_t v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_669_ = 97;
v___x_670_ = lean_uint8_sub(v_c_663_, v___x_669_);
v___x_671_ = 10;
v___x_672_ = lean_uint8_add(v___x_670_, v___x_671_);
v___x_673_ = lean_box(v___x_672_);
v___x_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_674_, 0, v_it_x27_667_);
lean_ctor_set(v___x_674_, 1, v___x_673_);
return v___x_674_;
}
v___jp_675_:
{
uint8_t v___x_676_; uint8_t v___x_677_; 
v___x_676_ = 65;
v___x_677_ = lean_uint8_dec_le(v___x_676_, v_c_663_);
if (v___x_677_ == 0)
{
goto v___jp_668_;
}
else
{
uint8_t v___x_678_; uint8_t v___x_679_; 
v___x_678_ = 70;
v___x_679_ = lean_uint8_dec_le(v_c_663_, v___x_678_);
if (v___x_679_ == 0)
{
goto v___jp_668_;
}
else
{
uint8_t v___x_680_; uint8_t v___x_681_; uint8_t v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_680_ = lean_uint8_sub(v_c_663_, v___x_676_);
v___x_681_ = 10;
v___x_682_ = lean_uint8_add(v___x_680_, v___x_681_);
v___x_683_ = lean_box(v___x_682_);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v_it_x27_667_);
lean_ctor_set(v___x_684_, 1, v___x_683_);
return v___x_684_;
}
}
}
v___jp_685_:
{
uint8_t v___x_686_; uint8_t v___x_687_; 
v___x_686_ = 48;
v___x_687_ = lean_uint8_dec_le(v___x_686_, v_c_663_);
if (v___x_687_ == 0)
{
goto v___jp_675_;
}
else
{
uint8_t v___x_688_; uint8_t v___x_689_; 
v___x_688_ = 57;
v___x_689_ = lean_uint8_dec_le(v_c_663_, v___x_688_);
if (v___x_689_ == 0)
{
goto v___jp_675_;
}
else
{
uint8_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_690_ = lean_uint8_sub(v_c_663_, v___x_686_);
v___x_691_ = lean_box(v___x_690_);
v___x_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_692_, 0, v_it_x27_667_);
lean_ctor_set(v___x_692_, 1, v___x_691_);
return v___x_692_;
}
}
}
v___jp_693_:
{
lean_object* v___x_694_; uint32_t v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_694_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0));
v___x_695_ = lean_uint8_to_uint32(v_c_663_);
v___x_696_ = l_Char_quote(v___x_695_);
v___x_697_ = lean_string_append(v___x_694_, v___x_696_);
lean_dec_ref(v___x_696_);
v___x_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v_it_x27_667_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
return v___x_699_;
}
v___jp_700_:
{
uint8_t v___x_701_; uint8_t v___x_702_; 
v___x_701_ = 65;
v___x_702_ = lean_uint8_dec_le(v___x_701_, v_c_663_);
if (v___x_702_ == 0)
{
goto v___jp_693_;
}
else
{
uint8_t v___x_703_; uint8_t v___x_704_; 
v___x_703_ = 70;
v___x_704_ = lean_uint8_dec_le(v_c_663_, v___x_703_);
if (v___x_704_ == 0)
{
goto v___jp_693_;
}
else
{
goto v___jp_685_;
}
}
}
v___jp_705_:
{
uint8_t v___x_706_; uint8_t v___x_707_; 
v___x_706_ = 97;
v___x_707_ = lean_uint8_dec_le(v___x_706_, v_c_663_);
if (v___x_707_ == 0)
{
goto v___jp_700_;
}
else
{
uint8_t v___x_708_; uint8_t v___x_709_; 
v___x_708_ = 102;
v___x_709_ = lean_uint8_dec_le(v_c_663_, v___x_708_);
if (v___x_709_ == 0)
{
goto v___jp_700_;
}
else
{
goto v___jp_685_;
}
}
}
}
}
}
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_maxChunkSizeDigits(void){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = lean_unsigned_to_nat(16u);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(lean_object* v_acc_725_, lean_object* v_count_726_, lean_object* v_a_727_){
_start:
{
lean_object* v___x_728_; 
lean_inc_ref(v_a_727_);
v___x_728_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(v_a_727_);
if (lean_obj_tag(v___x_728_) == 0)
{
lean_object* v_pos_729_; lean_object* v_res_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_747_; 
lean_dec_ref(v_a_727_);
v_pos_729_ = lean_ctor_get(v___x_728_, 0);
v_res_730_ = lean_ctor_get(v___x_728_, 1);
v_isSharedCheck_747_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_747_ == 0)
{
v___x_732_ = v___x_728_;
v_isShared_733_ = v_isSharedCheck_747_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_res_730_);
lean_inc(v_pos_729_);
lean_dec(v___x_728_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_747_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v___x_734_ = lean_unsigned_to_nat(16u);
v___x_735_ = lean_unsigned_to_nat(1u);
v___x_736_ = lean_nat_add(v_count_726_, v___x_735_);
lean_dec(v_count_726_);
v___x_737_ = lean_nat_dec_lt(v___x_734_, v___x_736_);
if (v___x_737_ == 0)
{
lean_object* v___x_738_; uint8_t v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
lean_del_object(v___x_732_);
v___x_738_ = lean_nat_mul(v_acc_725_, v___x_734_);
lean_dec(v_acc_725_);
v___x_739_ = lean_unbox(v_res_730_);
lean_dec(v_res_730_);
v___x_740_ = lean_uint8_to_nat(v___x_739_);
v___x_741_ = lean_nat_add(v___x_738_, v___x_740_);
lean_dec(v___x_738_);
v_acc_725_ = v___x_741_;
v_count_726_ = v___x_736_;
v_a_727_ = v_pos_729_;
goto _start;
}
else
{
lean_object* v___x_743_; lean_object* v___x_745_; 
lean_dec(v___x_736_);
lean_dec(v_res_730_);
lean_dec(v_acc_725_);
v___x_743_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1));
if (v_isShared_733_ == 0)
{
lean_ctor_set_tag(v___x_732_, 1);
lean_ctor_set(v___x_732_, 1, v___x_743_);
v___x_745_ = v___x_732_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_pos_729_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v___x_743_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
else
{
lean_object* v_err_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_773_; 
v_err_748_ = lean_ctor_get(v___x_728_, 1);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; 
v_unused_774_ = lean_ctor_get(v___x_728_, 0);
lean_dec(v_unused_774_);
v___x_750_ = v___x_728_;
v_isShared_751_ = v_isSharedCheck_773_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_err_748_);
lean_dec(v___x_728_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_773_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v_array_752_; lean_object* v_idx_753_; uint8_t v___x_754_; 
v_array_752_ = lean_ctor_get(v_a_727_, 0);
v_idx_753_ = lean_ctor_get(v_a_727_, 1);
v___x_754_ = lean_nat_dec_eq(v_idx_753_, v_idx_753_);
if (v___x_754_ == 0)
{
lean_object* v___x_756_; 
lean_dec(v_count_726_);
lean_dec(v_acc_725_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 0, v_a_727_);
v___x_756_ = v___x_750_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_727_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_err_748_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
else
{
lean_object* v___x_758_; uint8_t v___x_759_; 
lean_dec(v_err_748_);
v___x_758_ = lean_unsigned_to_nat(0u);
v___x_759_ = lean_nat_dec_eq(v_count_726_, v___x_758_);
lean_dec(v_count_726_);
if (v___x_759_ == 0)
{
lean_object* v___x_761_; 
if (v_isShared_751_ == 0)
{
lean_ctor_set_tag(v___x_750_, 0);
lean_ctor_set(v___x_750_, 1, v_acc_725_);
lean_ctor_set(v___x_750_, 0, v_a_727_);
v___x_761_ = v___x_750_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_727_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_acc_725_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
else
{
lean_object* v___x_763_; uint8_t v___x_764_; 
lean_dec(v_acc_725_);
v___x_763_ = lean_byte_array_size(v_array_752_);
v___x_764_ = lean_nat_dec_lt(v_idx_753_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_767_; 
v___x_765_ = lean_box(0);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v___x_765_);
lean_ctor_set(v___x_750_, 0, v_a_727_);
v___x_767_ = v___x_750_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_a_727_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v___x_765_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_769_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3));
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v___x_769_);
lean_ctor_set(v___x_750_, 0, v_a_727_);
v___x_771_ = v___x_750_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_a_727_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_769_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(uint8_t v_x_775_){
_start:
{
uint8_t v___x_776_; uint8_t v___x_777_; 
v___x_776_ = 48;
v___x_777_ = lean_uint8_dec_eq(v_x_775_, v___x_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0___boxed(lean_object* v_x_778_){
_start:
{
uint8_t v_x_760__boxed_779_; uint8_t v_res_780_; lean_object* v_r_781_; 
v_x_760__boxed_779_ = lean_unbox(v_x_778_);
v_res_780_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(v_x_760__boxed_779_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(lean_object* v_a_783_){
_start:
{
lean_object* v___f_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v_snd_787_; lean_object* v_fst_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_855_; 
v___f_784_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0));
v___x_785_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_783_);
v___x_786_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_784_, v___x_785_, v_a_783_);
v_snd_787_ = lean_ctor_get(v___x_786_, 1);
v_fst_788_ = lean_ctor_get(v___x_786_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_786_);
if (v_isSharedCheck_855_ == 0)
{
v___x_790_ = v___x_786_;
v_isShared_791_ = v_isSharedCheck_855_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_snd_787_);
lean_inc(v_fst_788_);
lean_dec(v___x_786_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_855_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v_fst_792_; lean_object* v_snd_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_854_; 
v_fst_792_ = lean_ctor_get(v_snd_787_, 0);
v_snd_793_ = lean_ctor_get(v_snd_787_, 1);
v_isSharedCheck_854_ = !lean_is_exclusive(v_snd_787_);
if (v_isSharedCheck_854_ == 0)
{
v___x_795_ = v_snd_787_;
v_isShared_796_ = v_isSharedCheck_854_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_snd_793_);
lean_inc(v_fst_792_);
lean_dec(v_snd_787_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_854_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
uint8_t v___y_798_; uint8_t v___y_811_; uint8_t v___x_817_; 
v___x_817_ = lean_unbox(v_snd_793_);
lean_dec(v_snd_793_);
if (v___x_817_ == 0)
{
lean_object* v_array_818_; lean_object* v_idx_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_849_; 
lean_del_object(v___x_790_);
v_array_818_ = lean_ctor_get(v_a_783_, 0);
v_idx_819_ = lean_ctor_get(v_a_783_, 1);
v_isSharedCheck_849_ = !lean_is_exclusive(v_a_783_);
if (v_isSharedCheck_849_ == 0)
{
v___x_821_ = v_a_783_;
v_isShared_822_ = v_isSharedCheck_849_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_idx_819_);
lean_inc(v_array_818_);
lean_dec(v_a_783_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_849_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v_lower_824_; lean_object* v_upper_825_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___y_846_; uint8_t v___x_848_; 
v___x_843_ = lean_nat_add(v_idx_819_, v_fst_788_);
lean_dec(v_fst_788_);
v___x_844_ = lean_byte_array_size(v_array_818_);
v___x_848_ = lean_nat_dec_le(v_idx_819_, v___x_785_);
if (v___x_848_ == 0)
{
v___y_846_ = v_idx_819_;
goto v___jp_845_;
}
else
{
lean_dec(v_idx_819_);
v___y_846_ = v___x_785_;
goto v___jp_845_;
}
v___jp_823_:
{
lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_826_ = l_ByteArray_toByteSlice(v_array_818_, v_lower_824_, v_upper_825_);
v___x_827_ = l_ByteSlice_size(v___x_826_);
lean_dec_ref(v___x_826_);
v___x_828_ = lean_nat_dec_lt(v___x_785_, v___x_827_);
lean_dec(v___x_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; 
lean_del_object(v___x_821_);
lean_del_object(v___x_795_);
v___x_829_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_785_, v___x_785_, v_fst_792_);
return v___x_829_;
}
else
{
lean_object* v_array_830_; lean_object* v_idx_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_array_830_ = lean_ctor_get(v_fst_792_, 0);
v_idx_831_ = lean_ctor_get(v_fst_792_, 1);
v___x_832_ = lean_byte_array_size(v_array_830_);
v___x_833_ = lean_nat_dec_lt(v_idx_831_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_835_; 
lean_del_object(v___x_795_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_785_);
lean_ctor_set(v___x_821_, 0, v_fst_792_);
v___x_835_ = v___x_821_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_fst_792_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v___x_785_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
else
{
uint8_t v___x_837_; uint8_t v___x_838_; uint8_t v___x_839_; 
lean_del_object(v___x_821_);
v___x_837_ = lean_byte_array_fget(v_array_830_, v_idx_831_);
v___x_838_ = 48;
v___x_839_ = lean_uint8_dec_le(v___x_838_, v___x_837_);
if (v___x_839_ == 0)
{
v___y_811_ = v___x_837_;
goto v___jp_810_;
}
else
{
uint8_t v___x_840_; uint8_t v___x_841_; 
v___x_840_ = 57;
v___x_841_ = lean_uint8_dec_le(v___x_837_, v___x_840_);
if (v___x_841_ == 0)
{
v___y_811_ = v___x_837_;
goto v___jp_810_;
}
else
{
lean_object* v___x_842_; 
lean_del_object(v___x_795_);
v___x_842_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_785_, v___x_785_, v_fst_792_);
return v___x_842_;
}
}
}
}
}
v___jp_845_:
{
uint8_t v___x_847_; 
v___x_847_ = lean_nat_dec_le(v___x_843_, v___x_844_);
if (v___x_847_ == 0)
{
lean_dec(v___x_843_);
v_lower_824_ = v___y_846_;
v_upper_825_ = v___x_844_;
goto v___jp_823_;
}
else
{
v_lower_824_ = v___y_846_;
v_upper_825_ = v___x_843_;
goto v___jp_823_;
}
}
}
}
else
{
lean_object* v___x_850_; lean_object* v___x_852_; 
lean_del_object(v___x_795_);
lean_dec(v_fst_788_);
lean_dec_ref(v_a_783_);
v___x_850_ = lean_box(0);
if (v_isShared_791_ == 0)
{
lean_ctor_set_tag(v___x_790_, 1);
lean_ctor_set(v___x_790_, 1, v___x_850_);
lean_ctor_set(v___x_790_, 0, v_fst_792_);
v___x_852_ = v___x_790_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_fst_792_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v___x_850_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
v___jp_797_:
{
uint8_t v___x_799_; uint8_t v___x_800_; 
v___x_799_ = 65;
v___x_800_ = lean_uint8_dec_le(v___x_799_, v___y_798_);
if (v___x_800_ == 0)
{
lean_object* v___x_802_; 
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v___x_785_);
v___x_802_ = v___x_795_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v_fst_792_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v___x_785_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
else
{
uint8_t v___x_804_; uint8_t v___x_805_; 
v___x_804_ = 70;
v___x_805_ = lean_uint8_dec_le(v___y_798_, v___x_804_);
if (v___x_805_ == 0)
{
lean_object* v___x_807_; 
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v___x_785_);
v___x_807_ = v___x_795_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_fst_792_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v___x_785_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
else
{
lean_object* v___x_809_; 
lean_del_object(v___x_795_);
v___x_809_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_785_, v___x_785_, v_fst_792_);
return v___x_809_;
}
}
}
v___jp_810_:
{
uint8_t v___x_812_; uint8_t v___x_813_; 
v___x_812_ = 97;
v___x_813_ = lean_uint8_dec_le(v___x_812_, v___y_811_);
if (v___x_813_ == 0)
{
v___y_798_ = v___y_811_;
goto v___jp_797_;
}
else
{
uint8_t v___x_814_; uint8_t v___x_815_; 
v___x_814_ = 102;
v___x_815_ = lean_uint8_dec_le(v___y_811_, v___x_814_);
if (v___x_815_ == 0)
{
v___y_798_ = v___y_811_;
goto v___jp_797_;
}
else
{
lean_object* v___x_816_; 
lean_del_object(v___x_795_);
v___x_816_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_785_, v___x_785_, v_fst_792_);
return v___x_816_;
}
}
}
}
}
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0));
v___x_858_ = lean_string_to_utf8(v___x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(lean_object* v_a_865_){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1);
v___x_867_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_866_, v_a_865_);
if (lean_obj_tag(v___x_867_) == 0)
{
lean_object* v_pos_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_929_; 
v_pos_868_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_929_ == 0)
{
lean_object* v_unused_930_; 
v_unused_930_ = lean_ctor_get(v___x_867_, 1);
lean_dec(v_unused_930_);
v___x_870_ = v___x_867_;
v_isShared_871_ = v_isSharedCheck_929_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_pos_868_);
lean_dec(v___x_867_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_929_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v_array_877_; lean_object* v_idx_878_; lean_object* v___x_879_; uint8_t v___x_880_; 
v_array_877_ = lean_ctor_get(v_pos_868_, 0);
v_idx_878_ = lean_ctor_get(v_pos_868_, 1);
v___x_879_ = lean_byte_array_size(v_array_877_);
v___x_880_ = lean_nat_dec_lt(v_idx_878_, v___x_879_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v___x_882_; 
lean_del_object(v___x_870_);
v___x_881_ = lean_box(0);
v___x_882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_882_, 0, v_pos_868_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
return v___x_882_;
}
else
{
uint8_t v_c_883_; uint8_t v___x_884_; uint8_t v___x_885_; 
v_c_883_ = lean_byte_array_fget(v_array_877_, v_idx_878_);
v___x_884_ = 48;
v___x_885_ = lean_uint8_dec_le(v___x_884_, v_c_883_);
if (v___x_885_ == 0)
{
goto v___jp_872_;
}
else
{
uint8_t v___x_886_; uint8_t v___x_887_; 
v___x_886_ = 57;
v___x_887_ = lean_uint8_dec_le(v_c_883_, v___x_886_);
if (v___x_887_ == 0)
{
goto v___jp_872_;
}
else
{
lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_926_; 
lean_inc(v_idx_878_);
lean_inc_ref(v_array_877_);
lean_del_object(v___x_870_);
v_isSharedCheck_926_ = !lean_is_exclusive(v_pos_868_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; lean_object* v_unused_928_; 
v_unused_927_ = lean_ctor_get(v_pos_868_, 1);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_pos_868_, 0);
lean_dec(v_unused_928_);
v___x_889_ = v_pos_868_;
v_isShared_890_ = v_isSharedCheck_926_;
goto v_resetjp_888_;
}
else
{
lean_dec(v_pos_868_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_926_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v_it_x27_894_; 
v___x_891_ = lean_unsigned_to_nat(1u);
v___x_892_ = lean_nat_add(v_idx_878_, v___x_891_);
lean_dec(v_idx_878_);
lean_inc(v___x_892_);
lean_inc_ref(v_array_877_);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 1, v___x_892_);
v_it_x27_894_ = v___x_889_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_array_877_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v___x_892_);
v_it_x27_894_ = v_reuseFailAlloc_925_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
uint8_t v___x_895_; 
v___x_895_ = lean_nat_dec_lt(v___x_892_, v___x_879_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; lean_object* v___x_897_; 
lean_dec(v___x_892_);
lean_dec_ref(v_array_877_);
v___x_896_ = lean_box(0);
v___x_897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_897_, 0, v_it_x27_894_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
return v___x_897_;
}
else
{
uint8_t v___x_898_; uint8_t v_got_899_; uint8_t v___x_900_; 
v___x_898_ = 46;
v_got_899_ = lean_byte_array_fget(v_array_877_, v___x_892_);
v___x_900_ = lean_uint8_dec_eq(v_got_899_, v___x_898_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; lean_object* v___x_902_; 
lean_dec(v___x_892_);
lean_dec_ref(v_array_877_);
v___x_901_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5));
v___x_902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_902_, 0, v_it_x27_894_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
return v___x_902_;
}
else
{
lean_object* v___x_903_; lean_object* v___x_904_; uint8_t v___x_908_; 
lean_dec_ref(v_it_x27_894_);
v___x_903_ = lean_nat_add(v___x_892_, v___x_891_);
lean_dec(v___x_892_);
lean_inc(v___x_903_);
lean_inc_ref(v_array_877_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_array_877_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___x_908_ = lean_nat_dec_lt(v___x_903_, v___x_879_);
if (v___x_908_ == 0)
{
lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec(v___x_903_);
lean_dec_ref(v_array_877_);
v___x_909_ = lean_box(0);
v___x_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_904_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
return v___x_910_;
}
else
{
uint8_t v_c_911_; uint8_t v___x_912_; 
v_c_911_ = lean_byte_array_fget(v_array_877_, v___x_903_);
v___x_912_ = lean_uint8_dec_le(v___x_884_, v_c_911_);
if (v___x_912_ == 0)
{
lean_dec(v___x_903_);
lean_dec_ref(v_array_877_);
goto v___jp_905_;
}
else
{
uint8_t v___x_913_; 
v___x_913_ = lean_uint8_dec_le(v_c_911_, v___x_886_);
if (v___x_913_ == 0)
{
lean_dec(v___x_903_);
lean_dec_ref(v_array_877_);
goto v___jp_905_;
}
else
{
lean_object* v___x_914_; uint32_t v___x_915_; lean_object* v___x_916_; lean_object* v_it_x27_917_; uint32_t v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
lean_dec_ref_known(v___x_904_, 2);
v___x_914_ = lean_unsigned_to_nat(48u);
v___x_915_ = lean_uint8_to_uint32(v_c_883_);
v___x_916_ = lean_nat_add(v___x_903_, v___x_891_);
lean_dec(v___x_903_);
v_it_x27_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_917_, 0, v_array_877_);
lean_ctor_set(v_it_x27_917_, 1, v___x_916_);
v___x_918_ = lean_uint8_to_uint32(v_c_911_);
v___x_919_ = lean_uint32_to_nat(v___x_915_);
v___x_920_ = lean_nat_sub(v___x_919_, v___x_914_);
lean_dec(v___x_919_);
v___x_921_ = lean_uint32_to_nat(v___x_918_);
v___x_922_ = lean_nat_sub(v___x_921_, v___x_914_);
lean_dec(v___x_921_);
v___x_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_920_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_924_, 0, v_it_x27_917_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
return v___x_924_;
}
}
}
v___jp_905_:
{
lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_906_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_904_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
return v___x_907_;
}
}
}
}
}
}
}
}
v___jp_872_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
if (v_isShared_871_ == 0)
{
lean_ctor_set_tag(v___x_870_, 1);
lean_ctor_set(v___x_870_, 1, v___x_873_);
v___x_875_ = v___x_870_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_pos_868_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_873_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
}
else
{
lean_object* v_pos_931_; lean_object* v_err_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_939_; 
v_pos_931_ = lean_ctor_get(v___x_867_, 0);
v_err_932_ = lean_ctor_get(v___x_867_, 1);
v_isSharedCheck_939_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_939_ == 0)
{
v___x_934_ = v___x_867_;
v_isShared_935_ = v_isSharedCheck_939_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_err_932_);
lean_inc(v_pos_931_);
lean_dec(v___x_867_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_939_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_937_; 
if (v_isShared_935_ == 0)
{
v___x_937_ = v___x_934_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_pos_931_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v_err_932_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
return v___x_937_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersion(lean_object* v_a_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_940_);
if (lean_obj_tag(v___x_941_) == 0)
{
lean_object* v_res_942_; lean_object* v_pos_943_; lean_object* v_fst_944_; lean_object* v_snd_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v_res_942_ = lean_ctor_get(v___x_941_, 1);
lean_inc(v_res_942_);
v_pos_943_ = lean_ctor_get(v___x_941_, 0);
lean_inc(v_pos_943_);
lean_dec_ref_known(v___x_941_, 2);
v_fst_944_ = lean_ctor_get(v_res_942_, 0);
lean_inc(v_fst_944_);
v_snd_945_ = lean_ctor_get(v_res_942_, 1);
lean_inc(v_snd_945_);
lean_dec(v_res_942_);
v___x_946_ = l_Std_Http_Version_ofNumber_x3f(v_fst_944_, v_snd_945_);
lean_dec(v_snd_945_);
lean_dec(v_fst_944_);
v___x_947_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v___x_946_, v_pos_943_);
lean_dec(v___x_946_);
return v___x_947_;
}
else
{
lean_object* v_pos_948_; lean_object* v_err_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_956_; 
v_pos_948_ = lean_ctor_get(v___x_941_, 0);
v_err_949_ = lean_ctor_get(v___x_941_, 1);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_956_ == 0)
{
v___x_951_ = v___x_941_;
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_err_949_);
lean_inc(v_pos_948_);
lean_dec(v___x_941_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_954_; 
if (v_isShared_952_ == 0)
{
v___x_954_ = v___x_951_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_pos_948_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_err_949_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_maxMethodLength(void){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = lean_unsigned_to_nat(64u);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(lean_object* v_as_998_, size_t v_i_999_, size_t v_stop_1000_, lean_object* v_b_1001_){
_start:
{
lean_object* v___y_1003_; uint8_t v___x_1007_; 
v___x_1007_ = lean_usize_dec_eq(v_i_999_, v_stop_1000_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; lean_object* v___y_1010_; uint8_t v___x_1021_; 
v___x_1008_ = lean_array_uget_borrowed(v_as_998_, v_i_999_);
v___x_1021_ = lean_unbox(v___x_1008_);
switch(v___x_1021_)
{
case 0:
{
lean_object* v___x_1022_; 
v___x_1022_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0));
v___y_1010_ = v___x_1022_;
goto v___jp_1009_;
}
case 1:
{
lean_object* v___x_1023_; 
v___x_1023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1));
v___y_1010_ = v___x_1023_;
goto v___jp_1009_;
}
case 2:
{
lean_object* v___x_1024_; 
v___x_1024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2));
v___y_1010_ = v___x_1024_;
goto v___jp_1009_;
}
case 3:
{
lean_object* v___x_1025_; 
v___x_1025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3));
v___y_1010_ = v___x_1025_;
goto v___jp_1009_;
}
case 4:
{
lean_object* v___x_1026_; 
v___x_1026_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4));
v___y_1010_ = v___x_1026_;
goto v___jp_1009_;
}
case 5:
{
lean_object* v___x_1027_; 
v___x_1027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5));
v___y_1010_ = v___x_1027_;
goto v___jp_1009_;
}
case 6:
{
lean_object* v___x_1028_; 
v___x_1028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6));
v___y_1010_ = v___x_1028_;
goto v___jp_1009_;
}
case 7:
{
lean_object* v___x_1029_; 
v___x_1029_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7));
v___y_1010_ = v___x_1029_;
goto v___jp_1009_;
}
case 8:
{
lean_object* v___x_1030_; 
v___x_1030_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8));
v___y_1010_ = v___x_1030_;
goto v___jp_1009_;
}
case 9:
{
lean_object* v___x_1031_; 
v___x_1031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9));
v___y_1010_ = v___x_1031_;
goto v___jp_1009_;
}
case 10:
{
lean_object* v___x_1032_; 
v___x_1032_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10));
v___y_1010_ = v___x_1032_;
goto v___jp_1009_;
}
case 11:
{
lean_object* v___x_1033_; 
v___x_1033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11));
v___y_1010_ = v___x_1033_;
goto v___jp_1009_;
}
case 12:
{
lean_object* v___x_1034_; 
v___x_1034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12));
v___y_1010_ = v___x_1034_;
goto v___jp_1009_;
}
case 13:
{
lean_object* v___x_1035_; 
v___x_1035_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13));
v___y_1010_ = v___x_1035_;
goto v___jp_1009_;
}
case 14:
{
lean_object* v___x_1036_; 
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14));
v___y_1010_ = v___x_1036_;
goto v___jp_1009_;
}
case 15:
{
lean_object* v___x_1037_; 
v___x_1037_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15));
v___y_1010_ = v___x_1037_;
goto v___jp_1009_;
}
case 16:
{
lean_object* v___x_1038_; 
v___x_1038_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16));
v___y_1010_ = v___x_1038_;
goto v___jp_1009_;
}
case 17:
{
lean_object* v___x_1039_; 
v___x_1039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17));
v___y_1010_ = v___x_1039_;
goto v___jp_1009_;
}
case 18:
{
lean_object* v___x_1040_; 
v___x_1040_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18));
v___y_1010_ = v___x_1040_;
goto v___jp_1009_;
}
case 19:
{
lean_object* v___x_1041_; 
v___x_1041_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19));
v___y_1010_ = v___x_1041_;
goto v___jp_1009_;
}
case 20:
{
lean_object* v___x_1042_; 
v___x_1042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20));
v___y_1010_ = v___x_1042_;
goto v___jp_1009_;
}
case 21:
{
lean_object* v___x_1043_; 
v___x_1043_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21));
v___y_1010_ = v___x_1043_;
goto v___jp_1009_;
}
case 22:
{
lean_object* v___x_1044_; 
v___x_1044_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22));
v___y_1010_ = v___x_1044_;
goto v___jp_1009_;
}
case 23:
{
lean_object* v___x_1045_; 
v___x_1045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23));
v___y_1010_ = v___x_1045_;
goto v___jp_1009_;
}
case 24:
{
lean_object* v___x_1046_; 
v___x_1046_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24));
v___y_1010_ = v___x_1046_;
goto v___jp_1009_;
}
case 25:
{
lean_object* v___x_1047_; 
v___x_1047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25));
v___y_1010_ = v___x_1047_;
goto v___jp_1009_;
}
case 26:
{
lean_object* v___x_1048_; 
v___x_1048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26));
v___y_1010_ = v___x_1048_;
goto v___jp_1009_;
}
case 27:
{
lean_object* v___x_1049_; 
v___x_1049_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27));
v___y_1010_ = v___x_1049_;
goto v___jp_1009_;
}
case 28:
{
lean_object* v___x_1050_; 
v___x_1050_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28));
v___y_1010_ = v___x_1050_;
goto v___jp_1009_;
}
case 29:
{
lean_object* v___x_1051_; 
v___x_1051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29));
v___y_1010_ = v___x_1051_;
goto v___jp_1009_;
}
case 30:
{
lean_object* v___x_1052_; 
v___x_1052_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30));
v___y_1010_ = v___x_1052_;
goto v___jp_1009_;
}
case 31:
{
lean_object* v___x_1053_; 
v___x_1053_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31));
v___y_1010_ = v___x_1053_;
goto v___jp_1009_;
}
case 32:
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32));
v___y_1010_ = v___x_1054_;
goto v___jp_1009_;
}
case 33:
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33));
v___y_1010_ = v___x_1055_;
goto v___jp_1009_;
}
case 34:
{
lean_object* v___x_1056_; 
v___x_1056_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34));
v___y_1010_ = v___x_1056_;
goto v___jp_1009_;
}
case 35:
{
lean_object* v___x_1057_; 
v___x_1057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35));
v___y_1010_ = v___x_1057_;
goto v___jp_1009_;
}
case 36:
{
lean_object* v___x_1058_; 
v___x_1058_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36));
v___y_1010_ = v___x_1058_;
goto v___jp_1009_;
}
case 37:
{
lean_object* v___x_1059_; 
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37));
v___y_1010_ = v___x_1059_;
goto v___jp_1009_;
}
case 38:
{
lean_object* v___x_1060_; 
v___x_1060_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38));
v___y_1010_ = v___x_1060_;
goto v___jp_1009_;
}
default: 
{
lean_object* v___x_1061_; 
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39));
v___y_1010_ = v___x_1061_;
goto v___jp_1009_;
}
}
v___jp_1009_:
{
lean_object* v_name_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
lean_inc_ref(v___y_1010_);
v_name_1011_ = lean_string_to_utf8(v___y_1010_);
v___x_1012_ = lean_byte_array_size(v_name_1011_);
v___x_1013_ = lean_array_get_size(v_b_1001_);
v___x_1014_ = lean_nat_dec_lt(v___x_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_dec_ref(v_name_1011_);
v___y_1003_ = v_b_1001_;
goto v___jp_1002_;
}
else
{
lean_object* v_v_1015_; lean_object* v___x_1016_; lean_object* v_xs_x27_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v_v_1015_ = lean_array_fget(v_b_1001_, v___x_1012_);
v___x_1016_ = lean_box(0);
v_xs_x27_1017_ = lean_array_fset(v_b_1001_, v___x_1012_, v___x_1016_);
lean_inc(v___x_1008_);
v___x_1018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1018_, 0, v_name_1011_);
lean_ctor_set(v___x_1018_, 1, v___x_1008_);
v___x_1019_ = lean_array_push(v_v_1015_, v___x_1018_);
v___x_1020_ = lean_array_fset(v_xs_x27_1017_, v___x_1012_, v___x_1019_);
v___y_1003_ = v___x_1020_;
goto v___jp_1002_;
}
}
}
else
{
return v_b_1001_;
}
v___jp_1002_:
{
size_t v___x_1004_; size_t v___x_1005_; 
v___x_1004_ = ((size_t)1ULL);
v___x_1005_ = lean_usize_add(v_i_999_, v___x_1004_);
v_i_999_ = v___x_1005_;
v_b_1001_ = v___y_1003_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___boxed(lean_object* v_as_1062_, lean_object* v_i_1063_, lean_object* v_stop_1064_, lean_object* v_b_1065_){
_start:
{
size_t v_i_boxed_1066_; size_t v_stop_boxed_1067_; lean_object* v_res_1068_; 
v_i_boxed_1066_ = lean_unbox_usize(v_i_1063_);
lean_dec(v_i_1063_);
v_stop_boxed_1067_ = lean_unbox_usize(v_stop_1064_);
lean_dec(v_stop_1064_);
v_res_1068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v_as_1062_, v_i_boxed_1066_, v_stop_boxed_1067_, v_b_1065_);
lean_dec_ref(v_as_1062_);
return v_res_1068_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1071_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0));
v___x_1072_ = lean_unsigned_to_nat(64u);
v___x_1073_ = lean_mk_array(v___x_1072_, v___x_1071_);
return v___x_1073_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1074_ = l_Std_Http_Method_all;
v___x_1075_ = lean_array_get_size(v___x_1074_);
return v___x_1075_;
}
}
static uint8_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3(void){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1076_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1077_ = lean_unsigned_to_nat(0u);
v___x_1078_ = lean_nat_dec_lt(v___x_1077_, v___x_1076_);
return v___x_1078_;
}
}
static size_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4(void){
_start:
{
lean_object* v___x_1079_; size_t v___x_1080_; 
v___x_1079_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1080_ = lean_usize_of_nat(v___x_1079_);
return v___x_1080_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5(void){
_start:
{
lean_object* v___x_1081_; size_t v___x_1082_; size_t v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1081_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1082_ = lean_usize_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4);
v___x_1083_ = ((size_t)0ULL);
v___x_1084_ = l_Std_Http_Method_all;
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v___x_1084_, v___x_1083_, v___x_1082_, v___x_1081_);
return v___x_1085_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength(void){
_start:
{
lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1086_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1087_ = lean_uint8_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3);
if (v___x_1087_ == 0)
{
return v___x_1086_;
}
else
{
lean_object* v___x_1088_; 
v___x_1088_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5);
return v___x_1088_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(lean_object* v_x_1089_, lean_object* v_x_1090_){
_start:
{
if (lean_obj_tag(v_x_1089_) == 0)
{
if (lean_obj_tag(v_x_1090_) == 0)
{
uint8_t v___x_1091_; 
v___x_1091_ = 1;
return v___x_1091_;
}
else
{
uint8_t v___x_1092_; 
v___x_1092_ = 0;
return v___x_1092_;
}
}
else
{
if (lean_obj_tag(v_x_1090_) == 0)
{
uint8_t v___x_1093_; 
v___x_1093_ = 0;
return v___x_1093_;
}
else
{
lean_object* v_val_1094_; lean_object* v_val_1095_; uint8_t v___x_1096_; uint8_t v___x_1097_; uint8_t v___x_1098_; 
v_val_1094_ = lean_ctor_get(v_x_1089_, 0);
v_val_1095_ = lean_ctor_get(v_x_1090_, 0);
v___x_1096_ = lean_unbox(v_val_1094_);
v___x_1097_ = lean_unbox(v_val_1095_);
v___x_1098_ = lean_uint8_dec_eq(v___x_1096_, v___x_1097_);
return v___x_1098_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0___boxed(lean_object* v_x_1099_, lean_object* v_x_1100_){
_start:
{
uint8_t v_res_1101_; lean_object* v_r_1102_; 
v_res_1101_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v_x_1099_, v_x_1100_);
lean_dec(v_x_1100_);
lean_dec(v_x_1099_);
v_r_1102_ = lean_box(v_res_1101_);
return v_r_1102_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(lean_object* v_a_1103_, lean_object* v_start_1104_, lean_object* v_name_1105_, lean_object* v_i_1106_){
_start:
{
lean_object* v___y_1108_; lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = lean_byte_array_size(v_name_1105_);
v___x_1117_ = lean_nat_dec_lt(v_i_1106_, v___x_1116_);
if (v___x_1117_ == 0)
{
uint8_t v___x_1118_; 
lean_dec(v_i_1106_);
v___x_1118_ = 1;
return v___x_1118_;
}
else
{
lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1119_ = lean_nat_add(v_start_1104_, v_i_1106_);
v___x_1120_ = lean_byte_array_size(v_a_1103_);
v___x_1121_ = lean_nat_dec_lt(v___x_1119_, v___x_1120_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; 
lean_dec(v___x_1119_);
v___x_1122_ = lean_box(0);
v___y_1108_ = v___x_1122_;
goto v___jp_1107_;
}
else
{
uint8_t v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1123_ = lean_byte_array_fget(v_a_1103_, v___x_1119_);
lean_dec(v___x_1119_);
v___x_1124_ = lean_box(v___x_1123_);
v___x_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1124_);
v___y_1108_ = v___x_1125_;
goto v___jp_1107_;
}
}
v___jp_1107_:
{
uint8_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1109_ = lean_byte_array_fget(v_name_1105_, v_i_1106_);
v___x_1110_ = lean_box(v___x_1109_);
v___x_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
v___x_1112_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_1108_, v___x_1111_);
lean_dec_ref_known(v___x_1111_, 1);
lean_dec(v___y_1108_);
if (v___x_1112_ == 0)
{
lean_dec(v_i_1106_);
return v___x_1112_;
}
else
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = lean_nat_add(v_i_1106_, v___x_1113_);
lean_dec(v_i_1106_);
v_i_1106_ = v___x_1114_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt___boxed(lean_object* v_a_1126_, lean_object* v_start_1127_, lean_object* v_name_1128_, lean_object* v_i_1129_){
_start:
{
uint8_t v_res_1130_; lean_object* v_r_1131_; 
v_res_1130_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1126_, v_start_1127_, v_name_1128_, v_i_1129_);
lean_dec_ref(v_name_1128_);
lean_dec(v_start_1127_);
lean_dec_ref(v_a_1126_);
v_r_1131_ = lean_box(v_res_1130_);
return v_r_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(lean_object* v_a_1132_, lean_object* v_start_1133_, lean_object* v___x_1134_, lean_object* v___x_1135_, lean_object* v_a_1136_, lean_object* v_x_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_fst_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v_fst_1139_ = lean_ctor_get(v_a_1136_, 0);
v___x_1140_ = lean_unsigned_to_nat(0u);
v___x_1141_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1132_, v_start_1133_, v_fst_1139_, v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; 
lean_dec_ref(v_a_1136_);
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1134_);
return v___x_1142_;
}
else
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
lean_dec_ref(v___x_1134_);
v___x_1143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1143_, 0, v_a_1136_);
v___x_1144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1143_);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v___x_1135_);
v___x_1146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
return v___x_1146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed(lean_object* v_a_1147_, lean_object* v_start_1148_, lean_object* v___x_1149_, lean_object* v___x_1150_, lean_object* v_a_1151_, lean_object* v_x_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(v_a_1147_, v_start_1148_, v___x_1149_, v___x_1150_, v_a_1151_, v_x_1152_, v___y_1153_);
lean_dec_ref(v___y_1153_);
lean_dec(v_start_1148_);
lean_dec_ref(v_a_1147_);
return v_res_1154_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1156_ = lean_array_get_size(v___x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(lean_object* v_a_1179_, lean_object* v_start_1180_, lean_object* v_n_1181_){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; 
v___x_1182_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1183_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1184_ = lean_nat_dec_lt(v_n_1181_, v___x_1183_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; 
lean_dec(v_start_1180_);
lean_dec_ref(v_a_1179_);
v___x_1185_ = lean_box(0);
return v___x_1185_;
}
else
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___f_1191_; size_t v_sz_1192_; size_t v___x_1193_; lean_object* v___x_1194_; lean_object* v_fst_1195_; 
v___x_1186_ = lean_array_fget_borrowed(v___x_1182_, v_n_1181_);
v___x_1187_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10));
v___x_1188_ = lean_box(0);
v___x_1189_ = lean_box(0);
v___x_1190_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___f_1191_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed), 7, 4);
lean_closure_set(v___f_1191_, 0, v_a_1179_);
lean_closure_set(v___f_1191_, 1, v_start_1180_);
lean_closure_set(v___f_1191_, 2, v___x_1190_);
lean_closure_set(v___f_1191_, 3, v___x_1189_);
v_sz_1192_ = lean_array_size(v___x_1186_);
v___x_1193_ = ((size_t)0ULL);
lean_inc(v___x_1186_);
v___x_1194_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1187_, v___x_1186_, v___f_1191_, v_sz_1192_, v___x_1193_, v___x_1190_);
v_fst_1195_ = lean_ctor_get(v___x_1194_, 0);
lean_inc(v_fst_1195_);
lean_dec(v___x_1194_);
if (lean_obj_tag(v_fst_1195_) == 0)
{
return v___x_1188_;
}
else
{
lean_object* v_val_1196_; 
v_val_1196_ = lean_ctor_get(v_fst_1195_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v_fst_1195_, 1);
if (lean_obj_tag(v_val_1196_) == 0)
{
return v___x_1188_;
}
else
{
lean_object* v_val_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1205_; 
v_val_1197_ = lean_ctor_get(v_val_1196_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_val_1196_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1199_ = v_val_1196_;
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_val_1197_);
lean_dec(v_val_1196_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v_snd_1201_; lean_object* v___x_1203_; 
v_snd_1201_ = lean_ctor_get(v_val_1197_, 1);
lean_inc(v_snd_1201_);
lean_dec(v_val_1197_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 0, v_snd_1201_);
v___x_1203_ = v___x_1199_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_snd_1201_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___boxed(lean_object* v_a_1206_, lean_object* v_start_1207_, lean_object* v_n_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(v_a_1206_, v_start_1207_, v_n_1208_);
lean_dec(v_n_1208_);
return v_res_1209_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(lean_object* v_a_1210_, size_t v_i_1211_, size_t v_stop_1212_){
_start:
{
uint8_t v___x_1217_; 
v___x_1217_ = lean_usize_dec_lt(v_i_1211_, v_stop_1212_);
if (v___x_1217_ == 0)
{
return v_i_1211_;
}
else
{
uint8_t v___x_1218_; uint32_t v___x_1219_; uint32_t v___x_1230_; uint8_t v___x_1231_; 
v___x_1218_ = lean_byte_array_uget(v_a_1210_, v_i_1211_);
v___x_1219_ = lean_uint8_to_uint32(v___x_1218_);
v___x_1230_ = 33;
v___x_1231_ = lean_uint32_dec_eq(v___x_1219_, v___x_1230_);
if (v___x_1231_ == 0)
{
uint32_t v___x_1232_; uint8_t v___x_1233_; 
v___x_1232_ = 35;
v___x_1233_ = lean_uint32_dec_eq(v___x_1219_, v___x_1232_);
if (v___x_1233_ == 0)
{
uint32_t v___x_1234_; uint8_t v___x_1235_; 
v___x_1234_ = 36;
v___x_1235_ = lean_uint32_dec_eq(v___x_1219_, v___x_1234_);
if (v___x_1235_ == 0)
{
uint32_t v___x_1236_; uint8_t v___x_1237_; 
v___x_1236_ = 37;
v___x_1237_ = lean_uint32_dec_eq(v___x_1219_, v___x_1236_);
if (v___x_1237_ == 0)
{
uint32_t v___x_1238_; uint8_t v___x_1239_; 
v___x_1238_ = 38;
v___x_1239_ = lean_uint32_dec_eq(v___x_1219_, v___x_1238_);
if (v___x_1239_ == 0)
{
uint32_t v___x_1240_; uint8_t v___x_1241_; 
v___x_1240_ = 39;
v___x_1241_ = lean_uint32_dec_eq(v___x_1219_, v___x_1240_);
if (v___x_1241_ == 0)
{
uint32_t v___x_1242_; uint8_t v___x_1243_; 
v___x_1242_ = 42;
v___x_1243_ = lean_uint32_dec_eq(v___x_1219_, v___x_1242_);
if (v___x_1243_ == 0)
{
uint32_t v___x_1244_; uint8_t v___x_1245_; 
v___x_1244_ = 43;
v___x_1245_ = lean_uint32_dec_eq(v___x_1219_, v___x_1244_);
if (v___x_1245_ == 0)
{
uint32_t v___x_1246_; uint8_t v___x_1247_; 
v___x_1246_ = 45;
v___x_1247_ = lean_uint32_dec_eq(v___x_1219_, v___x_1246_);
if (v___x_1247_ == 0)
{
uint32_t v___x_1248_; uint8_t v___x_1249_; 
v___x_1248_ = 46;
v___x_1249_ = lean_uint32_dec_eq(v___x_1219_, v___x_1248_);
if (v___x_1249_ == 0)
{
uint32_t v___x_1250_; uint8_t v___x_1251_; 
v___x_1250_ = 94;
v___x_1251_ = lean_uint32_dec_eq(v___x_1219_, v___x_1250_);
if (v___x_1251_ == 0)
{
uint32_t v___x_1252_; uint8_t v___x_1253_; 
v___x_1252_ = 95;
v___x_1253_ = lean_uint32_dec_eq(v___x_1219_, v___x_1252_);
if (v___x_1253_ == 0)
{
uint32_t v___x_1254_; uint8_t v___x_1255_; 
v___x_1254_ = 96;
v___x_1255_ = lean_uint32_dec_eq(v___x_1219_, v___x_1254_);
if (v___x_1255_ == 0)
{
uint32_t v___x_1256_; uint8_t v___x_1257_; 
v___x_1256_ = 124;
v___x_1257_ = lean_uint32_dec_eq(v___x_1219_, v___x_1256_);
if (v___x_1257_ == 0)
{
uint32_t v___x_1258_; uint8_t v___x_1259_; 
v___x_1258_ = 126;
v___x_1259_ = lean_uint32_dec_eq(v___x_1219_, v___x_1258_);
if (v___x_1259_ == 0)
{
uint32_t v___x_1260_; uint8_t v___x_1261_; 
v___x_1260_ = 48;
v___x_1261_ = lean_uint32_dec_le(v___x_1260_, v___x_1219_);
if (v___x_1261_ == 0)
{
goto v___jp_1225_;
}
else
{
uint32_t v___x_1262_; uint8_t v___x_1263_; 
v___x_1262_ = 57;
v___x_1263_ = lean_uint32_dec_le(v___x_1219_, v___x_1262_);
if (v___x_1263_ == 0)
{
goto v___jp_1225_;
}
else
{
goto v___jp_1213_;
}
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
}
else
{
goto v___jp_1213_;
}
v___jp_1220_:
{
uint32_t v___x_1221_; uint8_t v___x_1222_; 
v___x_1221_ = 97;
v___x_1222_ = lean_uint32_dec_le(v___x_1221_, v___x_1219_);
if (v___x_1222_ == 0)
{
return v_i_1211_;
}
else
{
uint32_t v___x_1223_; uint8_t v___x_1224_; 
v___x_1223_ = 122;
v___x_1224_ = lean_uint32_dec_le(v___x_1219_, v___x_1223_);
if (v___x_1224_ == 0)
{
return v_i_1211_;
}
else
{
goto v___jp_1213_;
}
}
}
v___jp_1225_:
{
uint32_t v___x_1226_; uint8_t v___x_1227_; 
v___x_1226_ = 65;
v___x_1227_ = lean_uint32_dec_le(v___x_1226_, v___x_1219_);
if (v___x_1227_ == 0)
{
goto v___jp_1220_;
}
else
{
uint32_t v___x_1228_; uint8_t v___x_1229_; 
v___x_1228_ = 90;
v___x_1229_ = lean_uint32_dec_le(v___x_1219_, v___x_1228_);
if (v___x_1229_ == 0)
{
goto v___jp_1220_;
}
else
{
goto v___jp_1213_;
}
}
}
}
v___jp_1213_:
{
size_t v___x_1214_; size_t v___x_1215_; 
v___x_1214_ = ((size_t)1ULL);
v___x_1215_ = lean_usize_add(v_i_1211_, v___x_1214_);
v_i_1211_ = v___x_1215_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg___boxed(lean_object* v_a_1264_, lean_object* v_i_1265_, lean_object* v_stop_1266_){
_start:
{
size_t v_i_boxed_1267_; size_t v_stop_boxed_1268_; size_t v_res_1269_; lean_object* v_r_1270_; 
v_i_boxed_1267_ = lean_unbox_usize(v_i_1265_);
lean_dec(v_i_1265_);
v_stop_boxed_1268_ = lean_unbox_usize(v_stop_1266_);
lean_dec(v_stop_1266_);
v_res_1269_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1264_, v_i_boxed_1267_, v_stop_boxed_1268_);
lean_dec_ref(v_a_1264_);
v_r_1270_ = lean_box_usize(v_res_1269_);
return v_r_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(lean_object* v_limits_1277_, uint8_t v_long_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_pos_1281_; lean_object* v___y_1285_; lean_object* v_array_1286_; lean_object* v_idx_1287_; 
if (v_long_1278_ == 0)
{
lean_object* v_array_1299_; lean_object* v_idx_1300_; 
v_array_1299_ = lean_ctor_get(v_a_1279_, 0);
lean_inc_ref(v_array_1299_);
v_idx_1300_ = lean_ctor_get(v_a_1279_, 1);
lean_inc(v_idx_1300_);
v___y_1285_ = v_a_1279_;
v_array_1286_ = v_array_1299_;
v_idx_1287_ = v_idx_1300_;
goto v___jp_1284_;
}
else
{
lean_object* v_maxStartLineLength_1301_; lean_object* v_array_1302_; lean_object* v_idx_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1403_; 
v_maxStartLineLength_1301_ = lean_ctor_get(v_limits_1277_, 5);
v_array_1302_ = lean_ctor_get(v_a_1279_, 0);
v_idx_1303_ = lean_ctor_get(v_a_1279_, 1);
v_isSharedCheck_1403_ = !lean_is_exclusive(v_a_1279_);
if (v_isSharedCheck_1403_ == 0)
{
v___x_1305_ = v_a_1279_;
v_isShared_1306_ = v_isSharedCheck_1403_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_idx_1303_);
lean_inc(v_array_1302_);
lean_dec(v_a_1279_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1403_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___y_1308_; uint32_t v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1316_; uint32_t v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v_lower_1326_; lean_object* v_upper_1327_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1376_; lean_object* v_stop_1383_; lean_object* v___y_1385_; lean_object* v___y_1393_; lean_object* v___x_1401_; uint8_t v___x_1402_; 
v_stop_1383_ = lean_nat_add(v_idx_1303_, v_maxStartLineLength_1301_);
v___x_1401_ = lean_byte_array_size(v_array_1302_);
v___x_1402_ = lean_nat_dec_le(v_stop_1383_, v___x_1401_);
if (v___x_1402_ == 0)
{
v___y_1393_ = v___x_1401_;
goto v___jp_1392_;
}
else
{
lean_inc(v_stop_1383_);
v___y_1393_ = v_stop_1383_;
goto v___jp_1392_;
}
v___jp_1307_:
{
uint32_t v___x_1311_; uint8_t v___x_1312_; 
v___x_1311_ = 97;
v___x_1312_ = lean_uint32_dec_le(v___x_1311_, v___y_1309_);
if (v___x_1312_ == 0)
{
v___y_1285_ = v___y_1308_;
v_array_1286_ = v_array_1302_;
v_idx_1287_ = v___y_1310_;
goto v___jp_1284_;
}
else
{
uint32_t v___x_1313_; uint8_t v___x_1314_; 
v___x_1313_ = 122;
v___x_1314_ = lean_uint32_dec_le(v___y_1309_, v___x_1313_);
if (v___x_1314_ == 0)
{
v___y_1285_ = v___y_1308_;
v_array_1286_ = v_array_1302_;
v_idx_1287_ = v___y_1310_;
goto v___jp_1284_;
}
else
{
lean_dec(v___y_1310_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1308_;
goto v___jp_1280_;
}
}
}
v___jp_1315_:
{
uint32_t v___x_1319_; uint8_t v___x_1320_; 
v___x_1319_ = 65;
v___x_1320_ = lean_uint32_dec_le(v___x_1319_, v___y_1317_);
if (v___x_1320_ == 0)
{
v___y_1308_ = v___y_1316_;
v___y_1309_ = v___y_1317_;
v___y_1310_ = v___y_1318_;
goto v___jp_1307_;
}
else
{
uint32_t v___x_1321_; uint8_t v___x_1322_; 
v___x_1321_ = 90;
v___x_1322_ = lean_uint32_dec_le(v___y_1317_, v___x_1321_);
if (v___x_1322_ == 0)
{
v___y_1308_ = v___y_1316_;
v___y_1309_ = v___y_1317_;
v___y_1310_ = v___y_1318_;
goto v___jp_1307_;
}
else
{
lean_dec(v___y_1318_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1316_;
goto v___jp_1280_;
}
}
}
v___jp_1323_:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; 
lean_inc_ref(v_array_1302_);
v___x_1328_ = l_ByteArray_toByteSlice(v_array_1302_, v_lower_1326_, v_upper_1327_);
v___x_1329_ = l_ByteSlice_size(v___x_1328_);
lean_dec_ref(v___x_1328_);
v___x_1330_ = lean_nat_dec_eq(v___x_1329_, v_maxStartLineLength_1301_);
lean_dec(v___x_1329_);
if (v___x_1330_ == 0)
{
v___y_1285_ = v___y_1324_;
v_array_1286_ = v_array_1302_;
v_idx_1287_ = v___y_1325_;
goto v___jp_1284_;
}
else
{
lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1331_ = lean_byte_array_size(v_array_1302_);
v___x_1332_ = lean_nat_dec_lt(v___y_1325_, v___x_1331_);
if (v___x_1332_ == 0)
{
v___y_1285_ = v___y_1324_;
v_array_1286_ = v_array_1302_;
v_idx_1287_ = v___y_1325_;
goto v___jp_1284_;
}
else
{
uint8_t v___x_1333_; uint32_t v___x_1334_; uint32_t v___x_1335_; uint8_t v___x_1336_; 
v___x_1333_ = lean_byte_array_fget(v_array_1302_, v___y_1325_);
v___x_1334_ = lean_uint8_to_uint32(v___x_1333_);
v___x_1335_ = 33;
v___x_1336_ = lean_uint32_dec_eq(v___x_1334_, v___x_1335_);
if (v___x_1336_ == 0)
{
uint32_t v___x_1337_; uint8_t v___x_1338_; 
v___x_1337_ = 35;
v___x_1338_ = lean_uint32_dec_eq(v___x_1334_, v___x_1337_);
if (v___x_1338_ == 0)
{
uint32_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = 36;
v___x_1340_ = lean_uint32_dec_eq(v___x_1334_, v___x_1339_);
if (v___x_1340_ == 0)
{
uint32_t v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = 37;
v___x_1342_ = lean_uint32_dec_eq(v___x_1334_, v___x_1341_);
if (v___x_1342_ == 0)
{
uint32_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = 38;
v___x_1344_ = lean_uint32_dec_eq(v___x_1334_, v___x_1343_);
if (v___x_1344_ == 0)
{
uint32_t v___x_1345_; uint8_t v___x_1346_; 
v___x_1345_ = 39;
v___x_1346_ = lean_uint32_dec_eq(v___x_1334_, v___x_1345_);
if (v___x_1346_ == 0)
{
uint32_t v___x_1347_; uint8_t v___x_1348_; 
v___x_1347_ = 42;
v___x_1348_ = lean_uint32_dec_eq(v___x_1334_, v___x_1347_);
if (v___x_1348_ == 0)
{
uint32_t v___x_1349_; uint8_t v___x_1350_; 
v___x_1349_ = 43;
v___x_1350_ = lean_uint32_dec_eq(v___x_1334_, v___x_1349_);
if (v___x_1350_ == 0)
{
uint32_t v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = 45;
v___x_1352_ = lean_uint32_dec_eq(v___x_1334_, v___x_1351_);
if (v___x_1352_ == 0)
{
uint32_t v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = 46;
v___x_1354_ = lean_uint32_dec_eq(v___x_1334_, v___x_1353_);
if (v___x_1354_ == 0)
{
uint32_t v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = 94;
v___x_1356_ = lean_uint32_dec_eq(v___x_1334_, v___x_1355_);
if (v___x_1356_ == 0)
{
uint32_t v___x_1357_; uint8_t v___x_1358_; 
v___x_1357_ = 95;
v___x_1358_ = lean_uint32_dec_eq(v___x_1334_, v___x_1357_);
if (v___x_1358_ == 0)
{
uint32_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1359_ = 96;
v___x_1360_ = lean_uint32_dec_eq(v___x_1334_, v___x_1359_);
if (v___x_1360_ == 0)
{
uint32_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = 124;
v___x_1362_ = lean_uint32_dec_eq(v___x_1334_, v___x_1361_);
if (v___x_1362_ == 0)
{
uint32_t v___x_1363_; uint8_t v___x_1364_; 
v___x_1363_ = 126;
v___x_1364_ = lean_uint32_dec_eq(v___x_1334_, v___x_1363_);
if (v___x_1364_ == 0)
{
uint32_t v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = 48;
v___x_1366_ = lean_uint32_dec_le(v___x_1365_, v___x_1334_);
if (v___x_1366_ == 0)
{
v___y_1316_ = v___y_1324_;
v___y_1317_ = v___x_1334_;
v___y_1318_ = v___y_1325_;
goto v___jp_1315_;
}
else
{
uint32_t v___x_1367_; uint8_t v___x_1368_; 
v___x_1367_ = 57;
v___x_1368_ = lean_uint32_dec_le(v___x_1334_, v___x_1367_);
if (v___x_1368_ == 0)
{
v___y_1316_ = v___y_1324_;
v___y_1317_ = v___x_1334_;
v___y_1318_ = v___y_1325_;
goto v___jp_1315_;
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1325_);
lean_dec_ref(v_array_1302_);
v_pos_1281_ = v___y_1324_;
goto v___jp_1280_;
}
}
}
}
v___jp_1369_:
{
uint8_t v___x_1374_; 
v___x_1374_ = lean_nat_dec_le(v___y_1371_, v___y_1372_);
if (v___x_1374_ == 0)
{
v___y_1324_ = v___y_1370_;
v___y_1325_ = v___y_1371_;
v_lower_1326_ = v___y_1373_;
v_upper_1327_ = v___y_1372_;
goto v___jp_1323_;
}
else
{
lean_dec(v___y_1372_);
lean_inc(v___y_1371_);
v___y_1324_ = v___y_1370_;
v___y_1325_ = v___y_1371_;
v_lower_1326_ = v___y_1373_;
v_upper_1327_ = v___y_1371_;
goto v___jp_1323_;
}
}
v___jp_1375_:
{
lean_object* v___x_1378_; 
lean_inc(v___y_1376_);
lean_inc_ref(v_array_1302_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 1, v___y_1376_);
v___x_1378_ = v___x_1305_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v_array_1302_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v___y_1376_);
v___x_1378_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; uint8_t v___x_1381_; 
v___x_1379_ = lean_unsigned_to_nat(0u);
v___x_1380_ = lean_byte_array_size(v_array_1302_);
v___x_1381_ = lean_nat_dec_le(v_idx_1303_, v___x_1379_);
if (v___x_1381_ == 0)
{
v___y_1370_ = v___x_1378_;
v___y_1371_ = v___y_1376_;
v___y_1372_ = v___x_1380_;
v___y_1373_ = v_idx_1303_;
goto v___jp_1369_;
}
else
{
lean_dec(v_idx_1303_);
v___y_1370_ = v___x_1378_;
v___y_1371_ = v___y_1376_;
v___y_1372_ = v___x_1380_;
v___y_1373_ = v___x_1379_;
goto v___jp_1369_;
}
}
}
v___jp_1384_:
{
lean_object* v___x_1386_; uint8_t v___x_1387_; 
v___x_1386_ = lean_byte_array_size(v_array_1302_);
v___x_1387_ = lean_nat_dec_le(v___x_1386_, v___y_1385_);
if (v___x_1387_ == 0)
{
lean_dec(v_stop_1383_);
v___y_1376_ = v___y_1385_;
goto v___jp_1375_;
}
else
{
uint8_t v___x_1388_; 
v___x_1388_ = lean_nat_dec_lt(v___y_1385_, v_stop_1383_);
lean_dec(v_stop_1383_);
if (v___x_1388_ == 0)
{
v___y_1376_ = v___y_1385_;
goto v___jp_1375_;
}
else
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
lean_del_object(v___x_1305_);
lean_dec(v_idx_1303_);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_array_1302_);
lean_ctor_set(v___x_1389_, 1, v___y_1385_);
v___x_1390_ = lean_box(0);
v___x_1391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1389_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
return v___x_1391_;
}
}
}
v___jp_1392_:
{
uint8_t v___x_1394_; 
v___x_1394_ = lean_nat_dec_le(v_idx_1303_, v___y_1393_);
if (v___x_1394_ == 0)
{
lean_dec(v___y_1393_);
lean_inc(v_idx_1303_);
v___y_1385_ = v_idx_1303_;
goto v___jp_1384_;
}
else
{
lean_object* v___x_1395_; uint8_t v___x_1396_; 
v___x_1395_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1396_ = lean_nat_dec_lt(v___y_1393_, v___x_1395_);
if (v___x_1396_ == 0)
{
lean_dec(v___y_1393_);
lean_inc(v_idx_1303_);
v___y_1385_ = v_idx_1303_;
goto v___jp_1384_;
}
else
{
size_t v___x_1397_; size_t v___x_1398_; size_t v___x_1399_; lean_object* v___x_1400_; 
v___x_1397_ = lean_usize_of_nat(v_idx_1303_);
v___x_1398_ = lean_usize_of_nat(v___y_1393_);
lean_dec(v___y_1393_);
v___x_1399_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1302_, v___x_1397_, v___x_1398_);
v___x_1400_ = lean_usize_to_nat(v___x_1399_);
v___y_1385_ = v___x_1400_;
goto v___jp_1384_;
}
}
}
}
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
v___x_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1283_, 0, v_pos_1281_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
return v___x_1283_;
}
v___jp_1284_:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1288_ = lean_byte_array_size(v_array_1286_);
v___x_1289_ = lean_nat_dec_lt(v_idx_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
lean_dec(v_idx_1287_);
lean_dec_ref(v_array_1286_);
v___x_1290_ = lean_box(0);
v___x_1291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___y_1285_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
return v___x_1291_;
}
else
{
uint8_t v___x_1292_; uint8_t v___x_1293_; uint8_t v___x_1294_; 
v___x_1292_ = lean_byte_array_fget(v_array_1286_, v_idx_1287_);
lean_dec(v_idx_1287_);
lean_dec_ref(v_array_1286_);
v___x_1293_ = 32;
v___x_1294_ = lean_uint8_dec_eq(v___x_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1295_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3));
v___x_1296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___y_1285_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
return v___x_1296_;
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = lean_box(0);
v___x_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___y_1285_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
return v___x_1298_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___boxed(lean_object* v_limits_1404_, lean_object* v_long_1405_, lean_object* v_a_1406_){
_start:
{
uint8_t v_long_boxed_1407_; lean_object* v_res_1408_; 
v_long_boxed_1407_ = lean_unbox(v_long_1405_);
v_res_1408_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1404_, v_long_boxed_1407_, v_a_1406_);
lean_dec_ref(v_limits_1404_);
return v_res_1408_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(lean_object* v_a_1409_, size_t v_i_1410_, size_t v_stop_1411_, lean_object* v_hs_1412_){
_start:
{
size_t v___x_1413_; 
v___x_1413_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1409_, v_i_1410_, v_stop_1411_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___boxed(lean_object* v_a_1414_, lean_object* v_i_1415_, lean_object* v_stop_1416_, lean_object* v_hs_1417_){
_start:
{
size_t v_i_boxed_1418_; size_t v_stop_boxed_1419_; size_t v_res_1420_; lean_object* v_r_1421_; 
v_i_boxed_1418_ = lean_unbox_usize(v_i_1415_);
lean_dec(v_i_1415_);
v_stop_boxed_1419_ = lean_unbox_usize(v_stop_1416_);
lean_dec(v_stop_1416_);
v_res_1420_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(v_a_1414_, v_i_boxed_1418_, v_stop_boxed_1419_, v_hs_1417_);
lean_dec_ref(v_a_1414_);
v_r_1421_ = lean_box_usize(v_res_1420_);
return v_r_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(lean_object* v_a_1422_, lean_object* v___x_1423_, lean_object* v_as_1424_, size_t v_sz_1425_, size_t v_i_1426_, lean_object* v_b_1427_){
_start:
{
uint8_t v___x_1428_; 
v___x_1428_ = lean_usize_dec_lt(v_i_1426_, v_sz_1425_);
if (v___x_1428_ == 0)
{
lean_inc_ref(v_b_1427_);
return v_b_1427_;
}
else
{
lean_object* v_a_1429_; lean_object* v_fst_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v_a_1429_ = lean_array_uget_borrowed(v_as_1424_, v_i_1426_);
v_fst_1430_ = lean_ctor_get(v_a_1429_, 0);
v___x_1431_ = lean_box(0);
v___x_1432_ = lean_unsigned_to_nat(0u);
v___x_1433_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1422_, v___x_1423_, v_fst_1430_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; size_t v___x_1435_; size_t v___x_1436_; 
v___x_1434_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___x_1435_ = ((size_t)1ULL);
v___x_1436_ = lean_usize_add(v_i_1426_, v___x_1435_);
v_i_1426_ = v___x_1436_;
v_b_1427_ = v___x_1434_;
goto _start;
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
lean_inc(v_a_1429_);
v___x_1438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1438_, 0, v_a_1429_);
v___x_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
v___x_1440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
lean_ctor_set(v___x_1440_, 1, v___x_1431_);
return v___x_1440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0___boxed(lean_object* v_a_1441_, lean_object* v___x_1442_, lean_object* v_as_1443_, lean_object* v_sz_1444_, lean_object* v_i_1445_, lean_object* v_b_1446_){
_start:
{
size_t v_sz_boxed_1447_; size_t v_i_boxed_1448_; lean_object* v_res_1449_; 
v_sz_boxed_1447_ = lean_unbox_usize(v_sz_1444_);
lean_dec(v_sz_1444_);
v_i_boxed_1448_ = lean_unbox_usize(v_i_1445_);
lean_dec(v_i_1445_);
v_res_1449_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_a_1441_, v___x_1442_, v_as_1443_, v_sz_boxed_1447_, v_i_boxed_1448_, v_b_1446_);
lean_dec_ref(v_b_1446_);
lean_dec_ref(v_as_1443_);
lean_dec(v___x_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(lean_object* v_limits_1450_, lean_object* v_it_1451_){
_start:
{
lean_object* v_array_1452_; lean_object* v_idx_1453_; lean_object* v___x_1454_; lean_object* v___y_1456_; lean_object* v___y_1462_; lean_object* v_stop_1503_; lean_object* v___y_1505_; lean_object* v___y_1521_; lean_object* v___x_1529_; uint8_t v___x_1530_; 
v_array_1452_ = lean_ctor_get(v_it_1451_, 0);
v_idx_1453_ = lean_ctor_get(v_it_1451_, 1);
v___x_1454_ = lean_unsigned_to_nat(64u);
v_stop_1503_ = lean_nat_add(v_idx_1453_, v___x_1454_);
v___x_1529_ = lean_byte_array_size(v_array_1452_);
v___x_1530_ = lean_nat_dec_le(v_stop_1503_, v___x_1529_);
if (v___x_1530_ == 0)
{
v___y_1521_ = v___x_1529_;
goto v___jp_1520_;
}
else
{
lean_inc(v_stop_1503_);
v___y_1521_ = v_stop_1503_;
goto v___jp_1520_;
}
v___jp_1455_:
{
lean_object* v___x_1457_; uint8_t v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1457_ = lean_nat_sub(v___y_1456_, v_idx_1453_);
lean_dec(v_idx_1453_);
v___x_1458_ = lean_nat_dec_eq(v___x_1457_, v___x_1454_);
lean_dec(v___x_1457_);
v___x_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1459_, 0, v_array_1452_);
lean_ctor_set(v___x_1459_, 1, v___y_1456_);
v___x_1460_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1450_, v___x_1458_, v___x_1459_);
return v___x_1460_;
}
v___jp_1461_:
{
uint8_t v___x_1463_; 
v___x_1463_ = lean_nat_dec_eq(v___y_1462_, v_idx_1453_);
if (v___x_1463_ == 0)
{
lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1498_; 
lean_inc(v_idx_1453_);
lean_inc_ref(v_array_1452_);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_it_1451_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; lean_object* v_unused_1500_; 
v_unused_1499_ = lean_ctor_get(v_it_1451_, 1);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v_it_1451_, 0);
lean_dec(v_unused_1500_);
v___x_1465_ = v_it_1451_;
v_isShared_1466_ = v_isSharedCheck_1498_;
goto v_resetjp_1464_;
}
else
{
lean_dec(v_it_1451_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1498_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v___x_1470_; 
v___x_1467_ = lean_nat_sub(v___y_1462_, v_idx_1453_);
v___x_1468_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1469_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1470_ = lean_nat_dec_lt(v___x_1467_, v___x_1469_);
if (v___x_1470_ == 0)
{
lean_dec(v___x_1467_);
lean_del_object(v___x_1465_);
v___y_1456_ = v___y_1462_;
goto v___jp_1455_;
}
else
{
lean_object* v___x_1471_; lean_object* v___x_1472_; size_t v_sz_1473_; size_t v___x_1474_; lean_object* v___x_1475_; lean_object* v_fst_1476_; 
v___x_1471_ = lean_array_fget_borrowed(v___x_1468_, v___x_1467_);
lean_dec(v___x_1467_);
v___x_1472_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v_sz_1473_ = lean_array_size(v___x_1471_);
v___x_1474_ = ((size_t)0ULL);
v___x_1475_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_array_1452_, v_idx_1453_, v___x_1471_, v_sz_1473_, v___x_1474_, v___x_1472_);
v_fst_1476_ = lean_ctor_get(v___x_1475_, 0);
lean_inc(v_fst_1476_);
lean_dec_ref(v___x_1475_);
if (lean_obj_tag(v_fst_1476_) == 0)
{
lean_del_object(v___x_1465_);
v___y_1456_ = v___y_1462_;
goto v___jp_1455_;
}
else
{
lean_object* v_val_1477_; 
v_val_1477_ = lean_ctor_get(v_fst_1476_, 0);
lean_inc(v_val_1477_);
lean_dec_ref_known(v_fst_1476_, 1);
if (lean_obj_tag(v_val_1477_) == 0)
{
lean_del_object(v___x_1465_);
v___y_1456_ = v___y_1462_;
goto v___jp_1455_;
}
else
{
lean_object* v_val_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1497_; 
lean_dec(v_idx_1453_);
v_val_1478_ = lean_ctor_get(v_val_1477_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_val_1477_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1480_ = v_val_1477_;
v_isShared_1481_ = v_isSharedCheck_1497_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_val_1478_);
lean_dec(v_val_1477_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1497_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v_snd_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1495_; 
v_snd_1482_ = lean_ctor_get(v_val_1478_, 1);
v_isSharedCheck_1495_ = !lean_is_exclusive(v_val_1478_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; 
v_unused_1496_ = lean_ctor_get(v_val_1478_, 0);
lean_dec(v_unused_1496_);
v___x_1484_ = v_val_1478_;
v_isShared_1485_ = v_isSharedCheck_1495_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_snd_1482_);
lean_dec(v_val_1478_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1495_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 1, v___y_1462_);
v___x_1487_ = v___x_1465_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_array_1452_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v___y_1462_);
v___x_1487_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 0, v_snd_1482_);
v___x_1489_ = v___x_1480_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_snd_1482_);
v___x_1489_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___x_1491_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 1, v___x_1489_);
lean_ctor_set(v___x_1484_, 0, v___x_1487_);
v___x_1491_ = v___x_1484_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v___x_1487_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v___x_1489_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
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
lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_dec(v___y_1462_);
v___x_1501_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_1502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1502_, 0, v_it_1451_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
return v___x_1502_;
}
}
v___jp_1504_:
{
lean_object* v___x_1506_; uint8_t v___x_1507_; 
v___x_1506_ = lean_byte_array_size(v_array_1452_);
v___x_1507_ = lean_nat_dec_le(v___x_1506_, v___y_1505_);
if (v___x_1507_ == 0)
{
lean_dec(v_stop_1503_);
v___y_1462_ = v___y_1505_;
goto v___jp_1461_;
}
else
{
uint8_t v___x_1508_; 
v___x_1508_ = lean_nat_dec_lt(v___y_1505_, v_stop_1503_);
lean_dec(v_stop_1503_);
if (v___x_1508_ == 0)
{
v___y_1462_ = v___y_1505_;
goto v___jp_1461_;
}
else
{
lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1517_; 
lean_inc_ref(v_array_1452_);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_it_1451_);
if (v_isSharedCheck_1517_ == 0)
{
lean_object* v_unused_1518_; lean_object* v_unused_1519_; 
v_unused_1518_ = lean_ctor_get(v_it_1451_, 1);
lean_dec(v_unused_1518_);
v_unused_1519_ = lean_ctor_get(v_it_1451_, 0);
lean_dec(v_unused_1519_);
v___x_1510_ = v_it_1451_;
v_isShared_1511_ = v_isSharedCheck_1517_;
goto v_resetjp_1509_;
}
else
{
lean_dec(v_it_1451_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1517_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v___x_1513_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 1, v___y_1505_);
v___x_1513_ = v___x_1510_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_array_1452_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v___y_1505_);
v___x_1513_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1514_ = lean_box(0);
v___x_1515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1513_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
return v___x_1515_;
}
}
}
}
}
v___jp_1520_:
{
uint8_t v___x_1522_; 
v___x_1522_ = lean_nat_dec_le(v_idx_1453_, v___y_1521_);
if (v___x_1522_ == 0)
{
lean_dec(v___y_1521_);
lean_inc(v_idx_1453_);
v___y_1505_ = v_idx_1453_;
goto v___jp_1504_;
}
else
{
lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1524_ = lean_nat_dec_lt(v___y_1521_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_dec(v___y_1521_);
lean_inc(v_idx_1453_);
v___y_1505_ = v_idx_1453_;
goto v___jp_1504_;
}
else
{
size_t v___x_1525_; size_t v___x_1526_; size_t v___x_1527_; lean_object* v___x_1528_; 
v___x_1525_ = lean_usize_of_nat(v_idx_1453_);
v___x_1526_ = lean_usize_of_nat(v___y_1521_);
lean_dec(v___y_1521_);
v___x_1527_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1452_, v___x_1525_, v___x_1526_);
v___x_1528_ = lean_usize_to_nat(v___x_1527_);
v___y_1505_ = v___x_1528_;
goto v___jp_1504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod___boxed(lean_object* v_limits_1531_, lean_object* v_it_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_1531_, v_it_1532_);
lean_dec_ref(v_limits_1531_);
return v_res_1533_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(lean_object* v_a_1534_, size_t v_i_1535_, size_t v_stop_1536_){
_start:
{
uint8_t v___x_1541_; 
v___x_1541_ = lean_usize_dec_lt(v_i_1535_, v_stop_1536_);
if (v___x_1541_ == 0)
{
return v_i_1535_;
}
else
{
uint8_t v___x_1542_; uint8_t v___x_1598_; uint8_t v___x_1599_; 
v___x_1542_ = lean_byte_array_uget(v_a_1534_, v_i_1535_);
v___x_1598_ = 48;
v___x_1599_ = lean_uint8_dec_le(v___x_1598_, v___x_1542_);
if (v___x_1599_ == 0)
{
goto v___jp_1593_;
}
else
{
uint8_t v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = 57;
v___x_1601_ = lean_uint8_dec_le(v___x_1542_, v___x_1600_);
if (v___x_1601_ == 0)
{
goto v___jp_1593_;
}
else
{
goto v___jp_1537_;
}
}
v___jp_1543_:
{
uint8_t v___x_1544_; uint8_t v___x_1545_; 
v___x_1544_ = 45;
v___x_1545_ = lean_uint8_dec_eq(v___x_1542_, v___x_1544_);
if (v___x_1545_ == 0)
{
uint8_t v___x_1546_; uint8_t v___x_1547_; 
v___x_1546_ = 46;
v___x_1547_ = lean_uint8_dec_eq(v___x_1542_, v___x_1546_);
if (v___x_1547_ == 0)
{
uint8_t v___x_1548_; uint8_t v___x_1549_; 
v___x_1548_ = 95;
v___x_1549_ = lean_uint8_dec_eq(v___x_1542_, v___x_1548_);
if (v___x_1549_ == 0)
{
uint8_t v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = 126;
v___x_1551_ = lean_uint8_dec_eq(v___x_1542_, v___x_1550_);
if (v___x_1551_ == 0)
{
uint8_t v___x_1552_; uint8_t v___x_1553_; 
v___x_1552_ = 33;
v___x_1553_ = lean_uint8_dec_eq(v___x_1542_, v___x_1552_);
if (v___x_1553_ == 0)
{
uint8_t v___x_1554_; uint8_t v___x_1555_; 
v___x_1554_ = 36;
v___x_1555_ = lean_uint8_dec_eq(v___x_1542_, v___x_1554_);
if (v___x_1555_ == 0)
{
uint8_t v___x_1556_; uint8_t v___x_1557_; 
v___x_1556_ = 38;
v___x_1557_ = lean_uint8_dec_eq(v___x_1542_, v___x_1556_);
if (v___x_1557_ == 0)
{
uint8_t v___x_1558_; uint8_t v___x_1559_; 
v___x_1558_ = 39;
v___x_1559_ = lean_uint8_dec_eq(v___x_1542_, v___x_1558_);
if (v___x_1559_ == 0)
{
uint8_t v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = 40;
v___x_1561_ = lean_uint8_dec_eq(v___x_1542_, v___x_1560_);
if (v___x_1561_ == 0)
{
uint8_t v___x_1562_; uint8_t v___x_1563_; 
v___x_1562_ = 41;
v___x_1563_ = lean_uint8_dec_eq(v___x_1542_, v___x_1562_);
if (v___x_1563_ == 0)
{
uint8_t v___x_1564_; uint8_t v___x_1565_; 
v___x_1564_ = 42;
v___x_1565_ = lean_uint8_dec_eq(v___x_1542_, v___x_1564_);
if (v___x_1565_ == 0)
{
uint8_t v___x_1566_; uint8_t v___x_1567_; 
v___x_1566_ = 43;
v___x_1567_ = lean_uint8_dec_eq(v___x_1542_, v___x_1566_);
if (v___x_1567_ == 0)
{
uint8_t v___x_1568_; uint8_t v___x_1569_; 
v___x_1568_ = 44;
v___x_1569_ = lean_uint8_dec_eq(v___x_1542_, v___x_1568_);
if (v___x_1569_ == 0)
{
uint8_t v___x_1570_; uint8_t v___x_1571_; 
v___x_1570_ = 59;
v___x_1571_ = lean_uint8_dec_eq(v___x_1542_, v___x_1570_);
if (v___x_1571_ == 0)
{
uint8_t v___x_1572_; uint8_t v___x_1573_; 
v___x_1572_ = 61;
v___x_1573_ = lean_uint8_dec_eq(v___x_1542_, v___x_1572_);
if (v___x_1573_ == 0)
{
uint8_t v___x_1574_; uint8_t v___x_1575_; 
v___x_1574_ = 58;
v___x_1575_ = lean_uint8_dec_eq(v___x_1542_, v___x_1574_);
if (v___x_1575_ == 0)
{
uint8_t v___x_1576_; uint8_t v___x_1577_; 
v___x_1576_ = 64;
v___x_1577_ = lean_uint8_dec_eq(v___x_1542_, v___x_1576_);
if (v___x_1577_ == 0)
{
uint8_t v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = 47;
v___x_1579_ = lean_uint8_dec_eq(v___x_1542_, v___x_1578_);
if (v___x_1579_ == 0)
{
uint8_t v___x_1580_; uint8_t v___x_1581_; 
v___x_1580_ = 63;
v___x_1581_ = lean_uint8_dec_eq(v___x_1542_, v___x_1580_);
if (v___x_1581_ == 0)
{
uint8_t v___x_1582_; uint8_t v___x_1583_; 
v___x_1582_ = 37;
v___x_1583_ = lean_uint8_dec_eq(v___x_1542_, v___x_1582_);
if (v___x_1583_ == 0)
{
uint8_t v___x_1584_; uint8_t v___x_1585_; 
v___x_1584_ = 91;
v___x_1585_ = lean_uint8_dec_eq(v___x_1542_, v___x_1584_);
if (v___x_1585_ == 0)
{
uint8_t v___x_1586_; uint8_t v___x_1587_; 
v___x_1586_ = 93;
v___x_1587_ = lean_uint8_dec_eq(v___x_1542_, v___x_1586_);
if (v___x_1587_ == 0)
{
return v_i_1535_;
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
else
{
goto v___jp_1537_;
}
}
v___jp_1588_:
{
uint8_t v___x_1589_; uint8_t v___x_1590_; 
v___x_1589_ = 65;
v___x_1590_ = lean_uint8_dec_le(v___x_1589_, v___x_1542_);
if (v___x_1590_ == 0)
{
goto v___jp_1543_;
}
else
{
uint8_t v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = 90;
v___x_1592_ = lean_uint8_dec_le(v___x_1542_, v___x_1591_);
if (v___x_1592_ == 0)
{
goto v___jp_1543_;
}
else
{
goto v___jp_1537_;
}
}
}
v___jp_1593_:
{
uint8_t v___x_1594_; uint8_t v___x_1595_; 
v___x_1594_ = 97;
v___x_1595_ = lean_uint8_dec_le(v___x_1594_, v___x_1542_);
if (v___x_1595_ == 0)
{
goto v___jp_1588_;
}
else
{
uint8_t v___x_1596_; uint8_t v___x_1597_; 
v___x_1596_ = 122;
v___x_1597_ = lean_uint8_dec_le(v___x_1542_, v___x_1596_);
if (v___x_1597_ == 0)
{
goto v___jp_1588_;
}
else
{
goto v___jp_1537_;
}
}
}
}
v___jp_1537_:
{
size_t v___x_1538_; size_t v___x_1539_; 
v___x_1538_ = ((size_t)1ULL);
v___x_1539_ = lean_usize_add(v_i_1535_, v___x_1538_);
v_i_1535_ = v___x_1539_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg___boxed(lean_object* v_a_1602_, lean_object* v_i_1603_, lean_object* v_stop_1604_){
_start:
{
size_t v_i_boxed_1605_; size_t v_stop_boxed_1606_; size_t v_res_1607_; lean_object* v_r_1608_; 
v_i_boxed_1605_ = lean_unbox_usize(v_i_1603_);
lean_dec(v_i_1603_);
v_stop_boxed_1606_ = lean_unbox_usize(v_stop_1604_);
lean_dec(v_stop_1604_);
v_res_1607_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1602_, v_i_boxed_1605_, v_stop_boxed_1606_);
lean_dec_ref(v_a_1602_);
v_r_1608_ = lean_box_usize(v_res_1607_);
return v_r_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(lean_object* v_limits_1612_, lean_object* v_a_1613_){
_start:
{
lean_object* v_pos_1615_; lean_object* v___y_1619_; lean_object* v___y_1620_; uint8_t v___y_1621_; lean_object* v___y_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; lean_object* v___y_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; lean_object* v_maxUriLength_1683_; lean_object* v_array_1684_; lean_object* v_idx_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1740_; 
v_maxUriLength_1683_ = lean_ctor_get(v_limits_1612_, 4);
v_array_1684_ = lean_ctor_get(v_a_1613_, 0);
v_idx_1685_ = lean_ctor_get(v_a_1613_, 1);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_a_1613_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1687_ = v_a_1613_;
v_isShared_1688_ = v_isSharedCheck_1740_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_idx_1685_);
lean_inc(v_array_1684_);
lean_dec(v_a_1613_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1740_;
goto v_resetjp_1686_;
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1616_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_1617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1617_, 0, v_pos_1615_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
return v___x_1617_;
}
v___jp_1618_:
{
uint8_t v___x_1622_; uint8_t v___x_1623_; 
v___x_1622_ = 45;
v___x_1623_ = lean_uint8_dec_eq(v___y_1621_, v___x_1622_);
if (v___x_1623_ == 0)
{
uint8_t v___x_1624_; uint8_t v___x_1625_; 
v___x_1624_ = 46;
v___x_1625_ = lean_uint8_dec_eq(v___y_1621_, v___x_1624_);
if (v___x_1625_ == 0)
{
uint8_t v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = 95;
v___x_1627_ = lean_uint8_dec_eq(v___y_1621_, v___x_1626_);
if (v___x_1627_ == 0)
{
uint8_t v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = 126;
v___x_1629_ = lean_uint8_dec_eq(v___y_1621_, v___x_1628_);
if (v___x_1629_ == 0)
{
uint8_t v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = 33;
v___x_1631_ = lean_uint8_dec_eq(v___y_1621_, v___x_1630_);
if (v___x_1631_ == 0)
{
uint8_t v___x_1632_; uint8_t v___x_1633_; 
v___x_1632_ = 36;
v___x_1633_ = lean_uint8_dec_eq(v___y_1621_, v___x_1632_);
if (v___x_1633_ == 0)
{
uint8_t v___x_1634_; uint8_t v___x_1635_; 
v___x_1634_ = 38;
v___x_1635_ = lean_uint8_dec_eq(v___y_1621_, v___x_1634_);
if (v___x_1635_ == 0)
{
uint8_t v___x_1636_; uint8_t v___x_1637_; 
v___x_1636_ = 39;
v___x_1637_ = lean_uint8_dec_eq(v___y_1621_, v___x_1636_);
if (v___x_1637_ == 0)
{
uint8_t v___x_1638_; uint8_t v___x_1639_; 
v___x_1638_ = 40;
v___x_1639_ = lean_uint8_dec_eq(v___y_1621_, v___x_1638_);
if (v___x_1639_ == 0)
{
uint8_t v___x_1640_; uint8_t v___x_1641_; 
v___x_1640_ = 41;
v___x_1641_ = lean_uint8_dec_eq(v___y_1621_, v___x_1640_);
if (v___x_1641_ == 0)
{
uint8_t v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = 42;
v___x_1643_ = lean_uint8_dec_eq(v___y_1621_, v___x_1642_);
if (v___x_1643_ == 0)
{
uint8_t v___x_1644_; uint8_t v___x_1645_; 
v___x_1644_ = 43;
v___x_1645_ = lean_uint8_dec_eq(v___y_1621_, v___x_1644_);
if (v___x_1645_ == 0)
{
uint8_t v___x_1646_; uint8_t v___x_1647_; 
v___x_1646_ = 44;
v___x_1647_ = lean_uint8_dec_eq(v___y_1621_, v___x_1646_);
if (v___x_1647_ == 0)
{
uint8_t v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = 59;
v___x_1649_ = lean_uint8_dec_eq(v___y_1621_, v___x_1648_);
if (v___x_1649_ == 0)
{
uint8_t v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = 61;
v___x_1651_ = lean_uint8_dec_eq(v___y_1621_, v___x_1650_);
if (v___x_1651_ == 0)
{
uint8_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = 58;
v___x_1653_ = lean_uint8_dec_eq(v___y_1621_, v___x_1652_);
if (v___x_1653_ == 0)
{
uint8_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1654_ = 64;
v___x_1655_ = lean_uint8_dec_eq(v___y_1621_, v___x_1654_);
if (v___x_1655_ == 0)
{
uint8_t v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = 47;
v___x_1657_ = lean_uint8_dec_eq(v___y_1621_, v___x_1656_);
if (v___x_1657_ == 0)
{
uint8_t v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = 63;
v___x_1659_ = lean_uint8_dec_eq(v___y_1621_, v___x_1658_);
if (v___x_1659_ == 0)
{
uint8_t v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = 37;
v___x_1661_ = lean_uint8_dec_eq(v___y_1621_, v___x_1660_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; uint8_t v___x_1663_; 
v___x_1662_ = 91;
v___x_1663_ = lean_uint8_dec_eq(v___y_1621_, v___x_1662_);
if (v___x_1663_ == 0)
{
uint8_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1664_ = 93;
v___x_1665_ = lean_uint8_dec_eq(v___y_1621_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; 
v___x_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___y_1620_);
lean_ctor_set(v___x_1666_, 1, v___y_1619_);
return v___x_1666_;
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
else
{
lean_dec_ref(v___y_1619_);
v_pos_1615_ = v___y_1620_;
goto v___jp_1614_;
}
}
v___jp_1667_:
{
uint8_t v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = 65;
v___x_1672_ = lean_uint8_dec_le(v___x_1671_, v___y_1670_);
if (v___x_1672_ == 0)
{
v___y_1619_ = v___y_1668_;
v___y_1620_ = v___y_1669_;
v___y_1621_ = v___y_1670_;
goto v___jp_1618_;
}
else
{
uint8_t v___x_1673_; uint8_t v___x_1674_; 
v___x_1673_ = 90;
v___x_1674_ = lean_uint8_dec_le(v___y_1670_, v___x_1673_);
if (v___x_1674_ == 0)
{
v___y_1619_ = v___y_1668_;
v___y_1620_ = v___y_1669_;
v___y_1621_ = v___y_1670_;
goto v___jp_1618_;
}
else
{
lean_dec_ref(v___y_1668_);
v_pos_1615_ = v___y_1669_;
goto v___jp_1614_;
}
}
}
v___jp_1675_:
{
uint8_t v___x_1679_; uint8_t v___x_1680_; 
v___x_1679_ = 97;
v___x_1680_ = lean_uint8_dec_le(v___x_1679_, v___y_1678_);
if (v___x_1680_ == 0)
{
v___y_1668_ = v___y_1676_;
v___y_1669_ = v___y_1677_;
v___y_1670_ = v___y_1678_;
goto v___jp_1667_;
}
else
{
uint8_t v___x_1681_; uint8_t v___x_1682_; 
v___x_1681_ = 122;
v___x_1682_ = lean_uint8_dec_le(v___y_1678_, v___x_1681_);
if (v___x_1682_ == 0)
{
v___y_1668_ = v___y_1676_;
v___y_1669_ = v___y_1677_;
v___y_1670_ = v___y_1678_;
goto v___jp_1667_;
}
else
{
lean_dec_ref(v___y_1676_);
v_pos_1615_ = v___y_1677_;
goto v___jp_1614_;
}
}
}
v_resetjp_1686_:
{
lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v_lower_1692_; lean_object* v_upper_1693_; lean_object* v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1713_; lean_object* v_stop_1720_; lean_object* v___y_1722_; lean_object* v___y_1730_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v_stop_1720_ = lean_nat_add(v_idx_1685_, v_maxUriLength_1683_);
v___x_1738_ = lean_byte_array_size(v_array_1684_);
v___x_1739_ = lean_nat_dec_le(v_stop_1720_, v___x_1738_);
if (v___x_1739_ == 0)
{
v___y_1730_ = v___x_1738_;
goto v___jp_1729_;
}
else
{
lean_inc(v_stop_1720_);
v___y_1730_ = v_stop_1720_;
goto v___jp_1729_;
}
v___jp_1689_:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
lean_inc_ref(v_array_1684_);
v___x_1694_ = l_ByteArray_toByteSlice(v_array_1684_, v_lower_1692_, v_upper_1693_);
v___x_1695_ = l_ByteSlice_size(v___x_1694_);
v___x_1696_ = lean_nat_dec_eq(v___x_1695_, v_maxUriLength_1683_);
lean_dec(v___x_1695_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; 
lean_dec(v___y_1691_);
lean_dec_ref(v_array_1684_);
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v___y_1690_);
lean_ctor_set(v___x_1697_, 1, v___x_1694_);
return v___x_1697_;
}
else
{
lean_object* v___x_1698_; uint8_t v___x_1699_; 
v___x_1698_ = lean_byte_array_size(v_array_1684_);
v___x_1699_ = lean_nat_dec_lt(v___y_1691_, v___x_1698_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; 
lean_dec(v___y_1691_);
lean_dec_ref(v_array_1684_);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___y_1690_);
lean_ctor_set(v___x_1700_, 1, v___x_1694_);
return v___x_1700_;
}
else
{
uint8_t v___x_1701_; uint8_t v___x_1702_; uint8_t v___x_1703_; 
v___x_1701_ = lean_byte_array_fget(v_array_1684_, v___y_1691_);
lean_dec(v___y_1691_);
lean_dec_ref(v_array_1684_);
v___x_1702_ = 48;
v___x_1703_ = lean_uint8_dec_le(v___x_1702_, v___x_1701_);
if (v___x_1703_ == 0)
{
v___y_1676_ = v___x_1694_;
v___y_1677_ = v___y_1690_;
v___y_1678_ = v___x_1701_;
goto v___jp_1675_;
}
else
{
uint8_t v___x_1704_; uint8_t v___x_1705_; 
v___x_1704_ = 57;
v___x_1705_ = lean_uint8_dec_le(v___x_1701_, v___x_1704_);
if (v___x_1705_ == 0)
{
v___y_1676_ = v___x_1694_;
v___y_1677_ = v___y_1690_;
v___y_1678_ = v___x_1701_;
goto v___jp_1675_;
}
else
{
lean_dec_ref(v___x_1694_);
v_pos_1615_ = v___y_1690_;
goto v___jp_1614_;
}
}
}
}
}
v___jp_1706_:
{
uint8_t v___x_1711_; 
v___x_1711_ = lean_nat_dec_le(v___y_1709_, v___y_1708_);
if (v___x_1711_ == 0)
{
v___y_1690_ = v___y_1707_;
v___y_1691_ = v___y_1709_;
v_lower_1692_ = v___y_1710_;
v_upper_1693_ = v___y_1708_;
goto v___jp_1689_;
}
else
{
lean_dec(v___y_1708_);
lean_inc(v___y_1709_);
v___y_1690_ = v___y_1707_;
v___y_1691_ = v___y_1709_;
v_lower_1692_ = v___y_1710_;
v_upper_1693_ = v___y_1709_;
goto v___jp_1689_;
}
}
v___jp_1712_:
{
lean_object* v___x_1715_; 
lean_inc(v___y_1713_);
lean_inc_ref(v_array_1684_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 1, v___y_1713_);
v___x_1715_ = v___x_1687_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_array_1684_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v___y_1713_);
v___x_1715_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; uint8_t v___x_1718_; 
v___x_1716_ = lean_unsigned_to_nat(0u);
v___x_1717_ = lean_byte_array_size(v_array_1684_);
v___x_1718_ = lean_nat_dec_le(v_idx_1685_, v___x_1716_);
if (v___x_1718_ == 0)
{
v___y_1707_ = v___x_1715_;
v___y_1708_ = v___x_1717_;
v___y_1709_ = v___y_1713_;
v___y_1710_ = v_idx_1685_;
goto v___jp_1706_;
}
else
{
lean_dec(v_idx_1685_);
v___y_1707_ = v___x_1715_;
v___y_1708_ = v___x_1717_;
v___y_1709_ = v___y_1713_;
v___y_1710_ = v___x_1716_;
goto v___jp_1706_;
}
}
}
v___jp_1721_:
{
lean_object* v___x_1723_; uint8_t v___x_1724_; 
v___x_1723_ = lean_byte_array_size(v_array_1684_);
v___x_1724_ = lean_nat_dec_le(v___x_1723_, v___y_1722_);
if (v___x_1724_ == 0)
{
lean_dec(v_stop_1720_);
v___y_1713_ = v___y_1722_;
goto v___jp_1712_;
}
else
{
uint8_t v___x_1725_; 
v___x_1725_ = lean_nat_dec_lt(v___y_1722_, v_stop_1720_);
lean_dec(v_stop_1720_);
if (v___x_1725_ == 0)
{
v___y_1713_ = v___y_1722_;
goto v___jp_1712_;
}
else
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_del_object(v___x_1687_);
lean_dec(v_idx_1685_);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v_array_1684_);
lean_ctor_set(v___x_1726_, 1, v___y_1722_);
v___x_1727_ = lean_box(0);
v___x_1728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1726_);
lean_ctor_set(v___x_1728_, 1, v___x_1727_);
return v___x_1728_;
}
}
}
v___jp_1729_:
{
uint8_t v___x_1731_; 
v___x_1731_ = lean_nat_dec_le(v_idx_1685_, v___y_1730_);
if (v___x_1731_ == 0)
{
lean_dec(v___y_1730_);
lean_inc(v_idx_1685_);
v___y_1722_ = v_idx_1685_;
goto v___jp_1721_;
}
else
{
lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1732_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1733_ = lean_nat_dec_lt(v___y_1730_, v___x_1732_);
if (v___x_1733_ == 0)
{
lean_dec(v___y_1730_);
lean_inc(v_idx_1685_);
v___y_1722_ = v_idx_1685_;
goto v___jp_1721_;
}
else
{
size_t v___x_1734_; size_t v___x_1735_; size_t v___x_1736_; lean_object* v___x_1737_; 
v___x_1734_ = lean_usize_of_nat(v_idx_1685_);
v___x_1735_ = lean_usize_of_nat(v___y_1730_);
lean_dec(v___y_1730_);
v___x_1736_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_array_1684_, v___x_1734_, v___x_1735_);
v___x_1737_ = lean_usize_to_nat(v___x_1736_);
v___y_1722_ = v___x_1737_;
goto v___jp_1721_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___boxed(lean_object* v_limits_1741_, lean_object* v_a_1742_){
_start:
{
lean_object* v_res_1743_; 
v_res_1743_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_1741_, v_a_1742_);
lean_dec_ref(v_limits_1741_);
return v_res_1743_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(lean_object* v_a_1744_, size_t v_i_1745_, size_t v_stop_1746_, lean_object* v_hs_1747_){
_start:
{
size_t v___x_1748_; 
v___x_1748_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1744_, v_i_1745_, v_stop_1746_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___boxed(lean_object* v_a_1749_, lean_object* v_i_1750_, lean_object* v_stop_1751_, lean_object* v_hs_1752_){
_start:
{
size_t v_i_boxed_1753_; size_t v_stop_boxed_1754_; size_t v_res_1755_; lean_object* v_r_1756_; 
v_i_boxed_1753_ = lean_unbox_usize(v_i_1750_);
lean_dec(v_i_1750_);
v_stop_boxed_1754_ = lean_unbox_usize(v_stop_1751_);
lean_dec(v_stop_1751_);
v_res_1755_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(v_a_1749_, v_i_boxed_1753_, v_stop_boxed_1754_, v_hs_1752_);
lean_dec_ref(v_a_1749_);
v_r_1756_ = lean_box_usize(v_res_1755_);
return v_r_1756_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(uint8_t v_c_1757_){
_start:
{
uint8_t v___x_1807_; uint8_t v___x_1808_; 
v___x_1807_ = 48;
v___x_1808_ = lean_uint8_dec_le(v___x_1807_, v_c_1757_);
if (v___x_1808_ == 0)
{
goto v___jp_1802_;
}
else
{
uint8_t v___x_1809_; uint8_t v___x_1810_; 
v___x_1809_ = 57;
v___x_1810_ = lean_uint8_dec_le(v_c_1757_, v___x_1809_);
if (v___x_1810_ == 0)
{
goto v___jp_1802_;
}
else
{
return v___x_1810_;
}
}
v___jp_1758_:
{
uint8_t v___x_1759_; uint8_t v___x_1760_; 
v___x_1759_ = 45;
v___x_1760_ = lean_uint8_dec_eq(v_c_1757_, v___x_1759_);
if (v___x_1760_ == 0)
{
uint8_t v___x_1761_; uint8_t v___x_1762_; 
v___x_1761_ = 46;
v___x_1762_ = lean_uint8_dec_eq(v_c_1757_, v___x_1761_);
if (v___x_1762_ == 0)
{
uint8_t v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = 95;
v___x_1764_ = lean_uint8_dec_eq(v_c_1757_, v___x_1763_);
if (v___x_1764_ == 0)
{
uint8_t v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = 126;
v___x_1766_ = lean_uint8_dec_eq(v_c_1757_, v___x_1765_);
if (v___x_1766_ == 0)
{
uint8_t v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = 33;
v___x_1768_ = lean_uint8_dec_eq(v_c_1757_, v___x_1767_);
if (v___x_1768_ == 0)
{
uint8_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = 36;
v___x_1770_ = lean_uint8_dec_eq(v_c_1757_, v___x_1769_);
if (v___x_1770_ == 0)
{
uint8_t v___x_1771_; uint8_t v___x_1772_; 
v___x_1771_ = 38;
v___x_1772_ = lean_uint8_dec_eq(v_c_1757_, v___x_1771_);
if (v___x_1772_ == 0)
{
uint8_t v___x_1773_; uint8_t v___x_1774_; 
v___x_1773_ = 39;
v___x_1774_ = lean_uint8_dec_eq(v_c_1757_, v___x_1773_);
if (v___x_1774_ == 0)
{
uint8_t v___x_1775_; uint8_t v___x_1776_; 
v___x_1775_ = 40;
v___x_1776_ = lean_uint8_dec_eq(v_c_1757_, v___x_1775_);
if (v___x_1776_ == 0)
{
uint8_t v___x_1777_; uint8_t v___x_1778_; 
v___x_1777_ = 41;
v___x_1778_ = lean_uint8_dec_eq(v_c_1757_, v___x_1777_);
if (v___x_1778_ == 0)
{
uint8_t v___x_1779_; uint8_t v___x_1780_; 
v___x_1779_ = 42;
v___x_1780_ = lean_uint8_dec_eq(v_c_1757_, v___x_1779_);
if (v___x_1780_ == 0)
{
uint8_t v___x_1781_; uint8_t v___x_1782_; 
v___x_1781_ = 43;
v___x_1782_ = lean_uint8_dec_eq(v_c_1757_, v___x_1781_);
if (v___x_1782_ == 0)
{
uint8_t v___x_1783_; uint8_t v___x_1784_; 
v___x_1783_ = 44;
v___x_1784_ = lean_uint8_dec_eq(v_c_1757_, v___x_1783_);
if (v___x_1784_ == 0)
{
uint8_t v___x_1785_; uint8_t v___x_1786_; 
v___x_1785_ = 59;
v___x_1786_ = lean_uint8_dec_eq(v_c_1757_, v___x_1785_);
if (v___x_1786_ == 0)
{
uint8_t v___x_1787_; uint8_t v___x_1788_; 
v___x_1787_ = 61;
v___x_1788_ = lean_uint8_dec_eq(v_c_1757_, v___x_1787_);
if (v___x_1788_ == 0)
{
uint8_t v___x_1789_; uint8_t v___x_1790_; 
v___x_1789_ = 58;
v___x_1790_ = lean_uint8_dec_eq(v_c_1757_, v___x_1789_);
if (v___x_1790_ == 0)
{
uint8_t v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = 64;
v___x_1792_ = lean_uint8_dec_eq(v_c_1757_, v___x_1791_);
if (v___x_1792_ == 0)
{
uint8_t v___x_1793_; uint8_t v___x_1794_; 
v___x_1793_ = 37;
v___x_1794_ = lean_uint8_dec_eq(v_c_1757_, v___x_1793_);
if (v___x_1794_ == 0)
{
uint8_t v___x_1795_; uint8_t v___x_1796_; 
v___x_1795_ = 47;
v___x_1796_ = lean_uint8_dec_eq(v_c_1757_, v___x_1795_);
return v___x_1796_;
}
else
{
return v___x_1794_;
}
}
else
{
return v___x_1792_;
}
}
else
{
return v___x_1790_;
}
}
else
{
return v___x_1788_;
}
}
else
{
return v___x_1786_;
}
}
else
{
return v___x_1784_;
}
}
else
{
return v___x_1782_;
}
}
else
{
return v___x_1780_;
}
}
else
{
return v___x_1778_;
}
}
else
{
return v___x_1776_;
}
}
else
{
return v___x_1774_;
}
}
else
{
return v___x_1772_;
}
}
else
{
return v___x_1770_;
}
}
else
{
return v___x_1768_;
}
}
else
{
return v___x_1766_;
}
}
else
{
return v___x_1764_;
}
}
else
{
return v___x_1762_;
}
}
else
{
return v___x_1760_;
}
}
v___jp_1797_:
{
uint8_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = 65;
v___x_1799_ = lean_uint8_dec_le(v___x_1798_, v_c_1757_);
if (v___x_1799_ == 0)
{
goto v___jp_1758_;
}
else
{
uint8_t v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = 90;
v___x_1801_ = lean_uint8_dec_le(v_c_1757_, v___x_1800_);
if (v___x_1801_ == 0)
{
goto v___jp_1758_;
}
else
{
return v___x_1801_;
}
}
}
v___jp_1802_:
{
uint8_t v___x_1803_; uint8_t v___x_1804_; 
v___x_1803_ = 97;
v___x_1804_ = lean_uint8_dec_le(v___x_1803_, v_c_1757_);
if (v___x_1804_ == 0)
{
goto v___jp_1797_;
}
else
{
uint8_t v___x_1805_; uint8_t v___x_1806_; 
v___x_1805_ = 122;
v___x_1806_ = lean_uint8_dec_le(v_c_1757_, v___x_1805_);
if (v___x_1806_ == 0)
{
goto v___jp_1797_;
}
else
{
return v___x_1806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte___boxed(lean_object* v_c_1811_){
_start:
{
uint8_t v_c_boxed_1812_; uint8_t v_res_1813_; lean_object* v_r_1814_; 
v_c_boxed_1812_ = lean_unbox(v_c_1811_);
v_res_1813_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(v_c_boxed_1812_);
v_r_1814_ = lean_box(v_res_1813_);
return v_r_1814_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(uint8_t v_c_1815_){
_start:
{
uint8_t v___x_1867_; uint8_t v___x_1868_; 
v___x_1867_ = 48;
v___x_1868_ = lean_uint8_dec_le(v___x_1867_, v_c_1815_);
if (v___x_1868_ == 0)
{
goto v___jp_1862_;
}
else
{
uint8_t v___x_1869_; uint8_t v___x_1870_; 
v___x_1869_ = 57;
v___x_1870_ = lean_uint8_dec_le(v_c_1815_, v___x_1869_);
if (v___x_1870_ == 0)
{
goto v___jp_1862_;
}
else
{
return v___x_1870_;
}
}
v___jp_1816_:
{
uint8_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1817_ = 45;
v___x_1818_ = lean_uint8_dec_eq(v_c_1815_, v___x_1817_);
if (v___x_1818_ == 0)
{
uint8_t v___x_1819_; uint8_t v___x_1820_; 
v___x_1819_ = 46;
v___x_1820_ = lean_uint8_dec_eq(v_c_1815_, v___x_1819_);
if (v___x_1820_ == 0)
{
uint8_t v___x_1821_; uint8_t v___x_1822_; 
v___x_1821_ = 95;
v___x_1822_ = lean_uint8_dec_eq(v_c_1815_, v___x_1821_);
if (v___x_1822_ == 0)
{
uint8_t v___x_1823_; uint8_t v___x_1824_; 
v___x_1823_ = 126;
v___x_1824_ = lean_uint8_dec_eq(v_c_1815_, v___x_1823_);
if (v___x_1824_ == 0)
{
uint8_t v___x_1825_; uint8_t v___x_1826_; 
v___x_1825_ = 33;
v___x_1826_ = lean_uint8_dec_eq(v_c_1815_, v___x_1825_);
if (v___x_1826_ == 0)
{
uint8_t v___x_1827_; uint8_t v___x_1828_; 
v___x_1827_ = 36;
v___x_1828_ = lean_uint8_dec_eq(v_c_1815_, v___x_1827_);
if (v___x_1828_ == 0)
{
uint8_t v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = 38;
v___x_1830_ = lean_uint8_dec_eq(v_c_1815_, v___x_1829_);
if (v___x_1830_ == 0)
{
uint8_t v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = 39;
v___x_1832_ = lean_uint8_dec_eq(v_c_1815_, v___x_1831_);
if (v___x_1832_ == 0)
{
uint8_t v___x_1833_; uint8_t v___x_1834_; 
v___x_1833_ = 40;
v___x_1834_ = lean_uint8_dec_eq(v_c_1815_, v___x_1833_);
if (v___x_1834_ == 0)
{
uint8_t v___x_1835_; uint8_t v___x_1836_; 
v___x_1835_ = 41;
v___x_1836_ = lean_uint8_dec_eq(v_c_1815_, v___x_1835_);
if (v___x_1836_ == 0)
{
uint8_t v___x_1837_; uint8_t v___x_1838_; 
v___x_1837_ = 42;
v___x_1838_ = lean_uint8_dec_eq(v_c_1815_, v___x_1837_);
if (v___x_1838_ == 0)
{
uint8_t v___x_1839_; uint8_t v___x_1840_; 
v___x_1839_ = 43;
v___x_1840_ = lean_uint8_dec_eq(v_c_1815_, v___x_1839_);
if (v___x_1840_ == 0)
{
uint8_t v___x_1841_; uint8_t v___x_1842_; 
v___x_1841_ = 44;
v___x_1842_ = lean_uint8_dec_eq(v_c_1815_, v___x_1841_);
if (v___x_1842_ == 0)
{
uint8_t v___x_1843_; uint8_t v___x_1844_; 
v___x_1843_ = 59;
v___x_1844_ = lean_uint8_dec_eq(v_c_1815_, v___x_1843_);
if (v___x_1844_ == 0)
{
uint8_t v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = 61;
v___x_1846_ = lean_uint8_dec_eq(v_c_1815_, v___x_1845_);
if (v___x_1846_ == 0)
{
uint8_t v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = 58;
v___x_1848_ = lean_uint8_dec_eq(v_c_1815_, v___x_1847_);
if (v___x_1848_ == 0)
{
uint8_t v___x_1849_; uint8_t v___x_1850_; 
v___x_1849_ = 64;
v___x_1850_ = lean_uint8_dec_eq(v_c_1815_, v___x_1849_);
if (v___x_1850_ == 0)
{
uint8_t v___x_1851_; uint8_t v___x_1852_; 
v___x_1851_ = 47;
v___x_1852_ = lean_uint8_dec_eq(v_c_1815_, v___x_1851_);
if (v___x_1852_ == 0)
{
uint8_t v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = 63;
v___x_1854_ = lean_uint8_dec_eq(v_c_1815_, v___x_1853_);
if (v___x_1854_ == 0)
{
uint8_t v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = 37;
v___x_1856_ = lean_uint8_dec_eq(v_c_1815_, v___x_1855_);
return v___x_1856_;
}
else
{
return v___x_1854_;
}
}
else
{
return v___x_1852_;
}
}
else
{
return v___x_1850_;
}
}
else
{
return v___x_1848_;
}
}
else
{
return v___x_1846_;
}
}
else
{
return v___x_1844_;
}
}
else
{
return v___x_1842_;
}
}
else
{
return v___x_1840_;
}
}
else
{
return v___x_1838_;
}
}
else
{
return v___x_1836_;
}
}
else
{
return v___x_1834_;
}
}
else
{
return v___x_1832_;
}
}
else
{
return v___x_1830_;
}
}
else
{
return v___x_1828_;
}
}
else
{
return v___x_1826_;
}
}
else
{
return v___x_1824_;
}
}
else
{
return v___x_1822_;
}
}
else
{
return v___x_1820_;
}
}
else
{
return v___x_1818_;
}
}
v___jp_1857_:
{
uint8_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 65;
v___x_1859_ = lean_uint8_dec_le(v___x_1858_, v_c_1815_);
if (v___x_1859_ == 0)
{
goto v___jp_1816_;
}
else
{
uint8_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 90;
v___x_1861_ = lean_uint8_dec_le(v_c_1815_, v___x_1860_);
if (v___x_1861_ == 0)
{
goto v___jp_1816_;
}
else
{
return v___x_1861_;
}
}
}
v___jp_1862_:
{
uint8_t v___x_1863_; uint8_t v___x_1864_; 
v___x_1863_ = 97;
v___x_1864_ = lean_uint8_dec_le(v___x_1863_, v_c_1815_);
if (v___x_1864_ == 0)
{
goto v___jp_1857_;
}
else
{
uint8_t v___x_1865_; uint8_t v___x_1866_; 
v___x_1865_ = 122;
v___x_1866_ = lean_uint8_dec_le(v_c_1815_, v___x_1865_);
if (v___x_1866_ == 0)
{
goto v___jp_1857_;
}
else
{
return v___x_1866_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte___boxed(lean_object* v_c_1871_){
_start:
{
uint8_t v_c_boxed_1872_; uint8_t v_res_1873_; lean_object* v_r_1874_; 
v_c_boxed_1872_ = lean_unbox(v_c_1871_);
v_res_1873_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(v_c_boxed_1872_);
v_r_1874_ = lean_box(v_res_1873_);
return v_r_1874_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(lean_object* v_a_1875_, size_t v_i_1876_, size_t v_stop_1877_){
_start:
{
uint8_t v___x_1878_; 
v___x_1878_ = lean_usize_dec_lt(v_i_1876_, v_stop_1877_);
if (v___x_1878_ == 0)
{
return v_i_1876_;
}
else
{
uint8_t v___x_1879_; uint8_t v___x_1880_; uint8_t v___x_1881_; 
v___x_1879_ = lean_byte_array_uget(v_a_1875_, v_i_1876_);
v___x_1880_ = 47;
v___x_1881_ = lean_uint8_dec_eq(v___x_1879_, v___x_1880_);
if (v___x_1881_ == 0)
{
size_t v___x_1882_; size_t v___x_1883_; 
v___x_1882_ = ((size_t)1ULL);
v___x_1883_ = lean_usize_add(v_i_1876_, v___x_1882_);
v_i_1876_ = v___x_1883_;
goto _start;
}
else
{
return v_i_1876_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg___boxed(lean_object* v_a_1885_, lean_object* v_i_1886_, lean_object* v_stop_1887_){
_start:
{
size_t v_i_boxed_1888_; size_t v_stop_boxed_1889_; size_t v_res_1890_; lean_object* v_r_1891_; 
v_i_boxed_1888_ = lean_unbox_usize(v_i_1886_);
lean_dec(v_i_1886_);
v_stop_boxed_1889_ = lean_unbox_usize(v_stop_1887_);
lean_dec(v_stop_1887_);
v_res_1890_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1885_, v_i_boxed_1888_, v_stop_boxed_1889_);
lean_dec_ref(v_a_1885_);
v_r_1891_ = lean_box_usize(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(lean_object* v_a_1892_, lean_object* v_i_1893_, lean_object* v_e_1894_, lean_object* v_acc_1895_){
_start:
{
lean_object* v___y_1897_; lean_object* v___y_1919_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = lean_byte_array_size(v_a_1892_);
v___x_1928_ = lean_nat_dec_le(v_e_1894_, v___x_1927_);
if (v___x_1928_ == 0)
{
v___y_1919_ = v___x_1927_;
goto v___jp_1918_;
}
else
{
lean_inc(v_e_1894_);
v___y_1919_ = v_e_1894_;
goto v___jp_1918_;
}
v___jp_1896_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1898_ = l_ByteArray_extract(v_a_1892_, v_i_1893_, v___y_1897_);
v___x_1899_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1898_);
if (lean_obj_tag(v___x_1899_) == 0)
{
lean_object* v___x_1900_; 
lean_dec(v___y_1897_);
lean_dec_ref(v_acc_1895_);
lean_dec(v_e_1894_);
lean_dec(v_i_1893_);
v___x_1900_ = lean_box(0);
return v___x_1900_;
}
else
{
lean_object* v_val_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1917_; 
v_val_1901_ = lean_ctor_get(v___x_1899_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1899_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1903_ = v___x_1899_;
v_isShared_1904_ = v_isSharedCheck_1917_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_val_1901_);
lean_dec(v___x_1899_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1917_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; uint8_t v___x_1906_; 
v___x_1905_ = lean_array_push(v_acc_1895_, v_val_1901_);
v___x_1906_ = lean_nat_dec_le(v_i_1893_, v___y_1897_);
lean_dec(v_i_1893_);
if (v___x_1906_ == 0)
{
lean_object* v___x_1908_; 
lean_dec(v___y_1897_);
lean_dec(v_e_1894_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 0, v___x_1905_);
v___x_1908_ = v___x_1903_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1905_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
else
{
uint8_t v___x_1910_; 
v___x_1910_ = lean_nat_dec_lt(v___y_1897_, v_e_1894_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1912_; 
lean_dec(v___y_1897_);
lean_dec(v_e_1894_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 0, v___x_1905_);
v___x_1912_ = v___x_1903_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v___x_1905_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
else
{
lean_object* v___x_1914_; lean_object* v___x_1915_; 
lean_del_object(v___x_1903_);
v___x_1914_ = lean_unsigned_to_nat(1u);
v___x_1915_ = lean_nat_add(v___y_1897_, v___x_1914_);
lean_dec(v___y_1897_);
v_i_1893_ = v___x_1915_;
v_acc_1895_ = v___x_1905_;
goto _start;
}
}
}
}
}
v___jp_1918_:
{
uint8_t v___x_1920_; 
v___x_1920_ = lean_nat_dec_le(v_i_1893_, v___y_1919_);
if (v___x_1920_ == 0)
{
lean_dec(v___y_1919_);
lean_inc(v_i_1893_);
v___y_1897_ = v_i_1893_;
goto v___jp_1896_;
}
else
{
lean_object* v___x_1921_; uint8_t v___x_1922_; 
v___x_1921_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1922_ = lean_nat_dec_lt(v___y_1919_, v___x_1921_);
if (v___x_1922_ == 0)
{
lean_dec(v___y_1919_);
lean_inc(v_i_1893_);
v___y_1897_ = v_i_1893_;
goto v___jp_1896_;
}
else
{
size_t v___x_1923_; size_t v___x_1924_; size_t v___x_1925_; lean_object* v___x_1926_; 
v___x_1923_ = lean_usize_of_nat(v_i_1893_);
v___x_1924_ = lean_usize_of_nat(v___y_1919_);
lean_dec(v___y_1919_);
v___x_1925_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1892_, v___x_1923_, v___x_1924_);
v___x_1926_ = lean_usize_to_nat(v___x_1925_);
v___y_1897_ = v___x_1926_;
goto v___jp_1896_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom___boxed(lean_object* v_a_1929_, lean_object* v_i_1930_, lean_object* v_e_1931_, lean_object* v_acc_1932_){
_start:
{
lean_object* v_res_1933_; 
v_res_1933_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_1929_, v_i_1930_, v_e_1931_, v_acc_1932_);
lean_dec_ref(v_a_1929_);
return v_res_1933_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(lean_object* v_a_1934_, size_t v_i_1935_, size_t v_stop_1936_, lean_object* v_hs_1937_){
_start:
{
size_t v___x_1938_; 
v___x_1938_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1934_, v_i_1935_, v_stop_1936_);
return v___x_1938_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___boxed(lean_object* v_a_1939_, lean_object* v_i_1940_, lean_object* v_stop_1941_, lean_object* v_hs_1942_){
_start:
{
size_t v_i_boxed_1943_; size_t v_stop_boxed_1944_; size_t v_res_1945_; lean_object* v_r_1946_; 
v_i_boxed_1943_ = lean_unbox_usize(v_i_1940_);
lean_dec(v_i_1940_);
v_stop_boxed_1944_ = lean_unbox_usize(v_stop_1941_);
lean_dec(v_stop_1941_);
v_res_1945_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(v_a_1939_, v_i_boxed_1943_, v_stop_boxed_1944_, v_hs_1942_);
lean_dec_ref(v_a_1939_);
v_r_1946_ = lean_box_usize(v_res_1945_);
return v_r_1946_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(lean_object* v_a_1947_, size_t v_i_1948_, size_t v_stop_1949_){
_start:
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_usize_dec_lt(v_i_1948_, v_stop_1949_);
if (v___x_1950_ == 0)
{
return v_i_1948_;
}
else
{
uint8_t v___x_1951_; uint8_t v___x_1952_; uint8_t v___x_1953_; 
v___x_1951_ = lean_byte_array_uget(v_a_1947_, v_i_1948_);
v___x_1952_ = 38;
v___x_1953_ = lean_uint8_dec_eq(v___x_1951_, v___x_1952_);
if (v___x_1953_ == 0)
{
size_t v___x_1954_; size_t v___x_1955_; 
v___x_1954_ = ((size_t)1ULL);
v___x_1955_ = lean_usize_add(v_i_1948_, v___x_1954_);
v_i_1948_ = v___x_1955_;
goto _start;
}
else
{
return v_i_1948_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg___boxed(lean_object* v_a_1957_, lean_object* v_i_1958_, lean_object* v_stop_1959_){
_start:
{
size_t v_i_boxed_1960_; size_t v_stop_boxed_1961_; size_t v_res_1962_; lean_object* v_r_1963_; 
v_i_boxed_1960_ = lean_unbox_usize(v_i_1958_);
lean_dec(v_i_1958_);
v_stop_boxed_1961_ = lean_unbox_usize(v_stop_1959_);
lean_dec(v_stop_1959_);
v_res_1962_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1957_, v_i_boxed_1960_, v_stop_boxed_1961_);
lean_dec_ref(v_a_1957_);
v_r_1963_ = lean_box_usize(v_res_1962_);
return v_r_1963_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(lean_object* v_a_1964_, size_t v_i_1965_, size_t v_stop_1966_){
_start:
{
uint8_t v___x_1967_; 
v___x_1967_ = lean_usize_dec_lt(v_i_1965_, v_stop_1966_);
if (v___x_1967_ == 0)
{
return v_i_1965_;
}
else
{
uint8_t v___x_1968_; uint8_t v___x_1969_; uint8_t v___x_1970_; 
v___x_1968_ = lean_byte_array_uget(v_a_1964_, v_i_1965_);
v___x_1969_ = 61;
v___x_1970_ = lean_uint8_dec_eq(v___x_1968_, v___x_1969_);
if (v___x_1970_ == 0)
{
size_t v___x_1971_; size_t v___x_1972_; 
v___x_1971_ = ((size_t)1ULL);
v___x_1972_ = lean_usize_add(v_i_1965_, v___x_1971_);
v_i_1965_ = v___x_1972_;
goto _start;
}
else
{
return v_i_1965_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg___boxed(lean_object* v_a_1974_, lean_object* v_i_1975_, lean_object* v_stop_1976_){
_start:
{
size_t v_i_boxed_1977_; size_t v_stop_boxed_1978_; size_t v_res_1979_; lean_object* v_r_1980_; 
v_i_boxed_1977_ = lean_unbox_usize(v_i_1975_);
lean_dec(v_i_1975_);
v_stop_boxed_1978_ = lean_unbox_usize(v_stop_1976_);
lean_dec(v_stop_1976_);
v_res_1979_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1974_, v_i_boxed_1977_, v_stop_boxed_1978_);
lean_dec_ref(v_a_1974_);
v_r_1980_ = lean_box_usize(v_res_1979_);
return v_r_1980_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(lean_object* v_a_1981_, lean_object* v_i_1982_, lean_object* v_e_1983_, lean_object* v_acc_1984_){
_start:
{
lean_object* v___y_1986_; lean_object* v___y_1987_; lean_object* v_value_1988_; lean_object* v___y_1998_; lean_object* v___y_1999_; lean_object* v___y_2012_; lean_object* v___y_2013_; lean_object* v___y_2022_; lean_object* v___y_2026_; lean_object* v___x_2034_; uint8_t v___x_2035_; 
v___x_2034_ = lean_byte_array_size(v_a_1981_);
v___x_2035_ = lean_nat_dec_le(v_e_1983_, v___x_2034_);
if (v___x_2035_ == 0)
{
v___y_2026_ = v___x_2034_;
goto v___jp_2025_;
}
else
{
lean_inc(v_e_1983_);
v___y_2026_ = v_e_1983_;
goto v___jp_2025_;
}
v___jp_1985_:
{
lean_object* v___x_1989_; uint8_t v___x_1990_; 
v___x_1989_ = l_Std_Http_URI_Query_insertEncoded(v_acc_1984_, v___y_1986_, v_value_1988_);
v___x_1990_ = lean_nat_dec_le(v_i_1982_, v___y_1987_);
lean_dec(v_i_1982_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; 
lean_dec(v___y_1987_);
lean_dec(v_e_1983_);
v___x_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1989_);
return v___x_1991_;
}
else
{
uint8_t v___x_1992_; 
v___x_1992_ = lean_nat_dec_lt(v___y_1987_, v_e_1983_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v___y_1987_);
lean_dec(v_e_1983_);
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1989_);
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_unsigned_to_nat(1u);
v___x_1995_ = lean_nat_add(v___y_1987_, v___x_1994_);
lean_dec(v___y_1987_);
v_i_1982_ = v___x_1995_;
v_acc_1984_ = v___x_1989_;
goto _start;
}
}
}
v___jp_1997_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = l_ByteArray_extract(v_a_1981_, v_i_1982_, v___y_1999_);
v___x_2001_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2000_);
if (lean_obj_tag(v___x_2001_) == 0)
{
lean_object* v___x_2002_; 
lean_dec(v___y_1999_);
lean_dec(v___y_1998_);
lean_dec_ref(v_acc_1984_);
lean_dec(v_e_1983_);
lean_dec(v_i_1982_);
v___x_2002_ = lean_box(0);
return v___x_2002_;
}
else
{
lean_object* v_val_2003_; uint8_t v___x_2004_; 
v_val_2003_ = lean_ctor_get(v___x_2001_, 0);
lean_inc(v_val_2003_);
lean_dec_ref_known(v___x_2001_, 1);
v___x_2004_ = lean_nat_dec_lt(v___y_1999_, v___y_1998_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; 
lean_dec(v___y_1999_);
v___x_2005_ = lean_box(0);
v___y_1986_ = v_val_2003_;
v___y_1987_ = v___y_1998_;
v_value_1988_ = v___x_2005_;
goto v___jp_1985_;
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2006_ = lean_unsigned_to_nat(1u);
v___x_2007_ = lean_nat_add(v___y_1999_, v___x_2006_);
lean_dec(v___y_1999_);
v___x_2008_ = l_ByteArray_extract(v_a_1981_, v___x_2007_, v___y_1998_);
lean_dec(v___x_2007_);
v___x_2009_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2008_);
if (lean_obj_tag(v___x_2009_) == 0)
{
lean_object* v___x_2010_; 
lean_dec(v_val_2003_);
lean_dec(v___y_1998_);
lean_dec_ref(v_acc_1984_);
lean_dec(v_e_1983_);
lean_dec(v_i_1982_);
v___x_2010_ = lean_box(0);
return v___x_2010_;
}
else
{
v___y_1986_ = v_val_2003_;
v___y_1987_ = v___y_1998_;
v_value_1988_ = v___x_2009_;
goto v___jp_1985_;
}
}
}
}
v___jp_2011_:
{
uint8_t v___x_2014_; 
v___x_2014_ = lean_nat_dec_le(v_i_1982_, v___y_2013_);
if (v___x_2014_ == 0)
{
lean_dec(v___y_2013_);
lean_inc(v_i_1982_);
v___y_1998_ = v___y_2012_;
v___y_1999_ = v_i_1982_;
goto v___jp_1997_;
}
else
{
lean_object* v___x_2015_; uint8_t v___x_2016_; 
v___x_2015_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2016_ = lean_nat_dec_lt(v___y_2013_, v___x_2015_);
if (v___x_2016_ == 0)
{
lean_dec(v___y_2013_);
lean_inc(v_i_1982_);
v___y_1998_ = v___y_2012_;
v___y_1999_ = v_i_1982_;
goto v___jp_1997_;
}
else
{
size_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; lean_object* v___x_2020_; 
v___x_2017_ = lean_usize_of_nat(v_i_1982_);
v___x_2018_ = lean_usize_of_nat(v___y_2013_);
lean_dec(v___y_2013_);
v___x_2019_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1981_, v___x_2017_, v___x_2018_);
v___x_2020_ = lean_usize_to_nat(v___x_2019_);
v___y_1998_ = v___y_2012_;
v___y_1999_ = v___x_2020_;
goto v___jp_1997_;
}
}
}
v___jp_2021_:
{
lean_object* v___x_2023_; uint8_t v___x_2024_; 
v___x_2023_ = lean_byte_array_size(v_a_1981_);
v___x_2024_ = lean_nat_dec_le(v___y_2022_, v___x_2023_);
if (v___x_2024_ == 0)
{
v___y_2012_ = v___y_2022_;
v___y_2013_ = v___x_2023_;
goto v___jp_2011_;
}
else
{
lean_inc(v___y_2022_);
v___y_2012_ = v___y_2022_;
v___y_2013_ = v___y_2022_;
goto v___jp_2011_;
}
}
v___jp_2025_:
{
uint8_t v___x_2027_; 
v___x_2027_ = lean_nat_dec_le(v_i_1982_, v___y_2026_);
if (v___x_2027_ == 0)
{
lean_dec(v___y_2026_);
lean_inc(v_i_1982_);
v___y_2022_ = v_i_1982_;
goto v___jp_2021_;
}
else
{
lean_object* v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2029_ = lean_nat_dec_lt(v___y_2026_, v___x_2028_);
if (v___x_2029_ == 0)
{
lean_dec(v___y_2026_);
lean_inc(v_i_1982_);
v___y_2022_ = v_i_1982_;
goto v___jp_2021_;
}
else
{
size_t v___x_2030_; size_t v___x_2031_; size_t v___x_2032_; lean_object* v___x_2033_; 
v___x_2030_ = lean_usize_of_nat(v_i_1982_);
v___x_2031_ = lean_usize_of_nat(v___y_2026_);
lean_dec(v___y_2026_);
v___x_2032_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1981_, v___x_2030_, v___x_2031_);
v___x_2033_ = lean_usize_to_nat(v___x_2032_);
v___y_2022_ = v___x_2033_;
goto v___jp_2021_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom___boxed(lean_object* v_a_2036_, lean_object* v_i_2037_, lean_object* v_e_2038_, lean_object* v_acc_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2036_, v_i_2037_, v_e_2038_, v_acc_2039_);
lean_dec_ref(v_a_2036_);
return v_res_2040_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(lean_object* v_a_2041_, size_t v_i_2042_, size_t v_stop_2043_, lean_object* v_hs_2044_){
_start:
{
size_t v___x_2045_; 
v___x_2045_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2041_, v_i_2042_, v_stop_2043_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___boxed(lean_object* v_a_2046_, lean_object* v_i_2047_, lean_object* v_stop_2048_, lean_object* v_hs_2049_){
_start:
{
size_t v_i_boxed_2050_; size_t v_stop_boxed_2051_; size_t v_res_2052_; lean_object* v_r_2053_; 
v_i_boxed_2050_ = lean_unbox_usize(v_i_2047_);
lean_dec(v_i_2047_);
v_stop_boxed_2051_ = lean_unbox_usize(v_stop_2048_);
lean_dec(v_stop_2048_);
v_res_2052_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(v_a_2046_, v_i_boxed_2050_, v_stop_boxed_2051_, v_hs_2049_);
lean_dec_ref(v_a_2046_);
v_r_2053_ = lean_box_usize(v_res_2052_);
return v_r_2053_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(lean_object* v_a_2054_, size_t v_i_2055_, size_t v_stop_2056_, lean_object* v_hs_2057_){
_start:
{
size_t v___x_2058_; 
v___x_2058_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_2054_, v_i_2055_, v_stop_2056_);
return v___x_2058_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___boxed(lean_object* v_a_2059_, lean_object* v_i_2060_, lean_object* v_stop_2061_, lean_object* v_hs_2062_){
_start:
{
size_t v_i_boxed_2063_; size_t v_stop_boxed_2064_; size_t v_res_2065_; lean_object* v_r_2066_; 
v_i_boxed_2063_ = lean_unbox_usize(v_i_2060_);
lean_dec(v_i_2060_);
v_stop_boxed_2064_ = lean_unbox_usize(v_stop_2061_);
lean_dec(v_stop_2061_);
v_res_2065_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(v_a_2059_, v_i_boxed_2063_, v_stop_boxed_2064_, v_hs_2062_);
lean_dec_ref(v_a_2059_);
v_r_2066_ = lean_box_usize(v_res_2065_);
return v_r_2066_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(lean_object* v_xs_2067_, lean_object* v_i_2068_){
_start:
{
lean_object* v___x_2069_; uint8_t v___x_2070_; 
v___x_2069_ = lean_byte_array_size(v_xs_2067_);
v___x_2070_ = lean_nat_dec_lt(v_i_2068_, v___x_2069_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0___boxed(lean_object* v_xs_2071_, lean_object* v_i_2072_){
_start:
{
uint8_t v_res_2073_; lean_object* v_r_2074_; 
v_res_2073_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_xs_2071_, v_i_2072_);
lean_dec(v_i_2072_);
lean_dec_ref(v_xs_2071_);
v_r_2074_ = lean_box(v_res_2073_);
return v_r_2074_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(lean_object* v_a_2075_, size_t v_i_2076_, size_t v_stop_2077_){
_start:
{
uint8_t v___x_2082_; 
v___x_2082_ = lean_usize_dec_lt(v_i_2076_, v_stop_2077_);
if (v___x_2082_ == 0)
{
return v_i_2076_;
}
else
{
uint8_t v___x_2083_; uint8_t v___x_2135_; uint8_t v___x_2136_; 
v___x_2083_ = lean_byte_array_uget(v_a_2075_, v_i_2076_);
v___x_2135_ = 48;
v___x_2136_ = lean_uint8_dec_le(v___x_2135_, v___x_2083_);
if (v___x_2136_ == 0)
{
goto v___jp_2130_;
}
else
{
uint8_t v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = 57;
v___x_2138_ = lean_uint8_dec_le(v___x_2083_, v___x_2137_);
if (v___x_2138_ == 0)
{
goto v___jp_2130_;
}
else
{
goto v___jp_2078_;
}
}
v___jp_2084_:
{
uint8_t v___x_2085_; uint8_t v___x_2086_; 
v___x_2085_ = 45;
v___x_2086_ = lean_uint8_dec_eq(v___x_2083_, v___x_2085_);
if (v___x_2086_ == 0)
{
uint8_t v___x_2087_; uint8_t v___x_2088_; 
v___x_2087_ = 46;
v___x_2088_ = lean_uint8_dec_eq(v___x_2083_, v___x_2087_);
if (v___x_2088_ == 0)
{
uint8_t v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = 95;
v___x_2090_ = lean_uint8_dec_eq(v___x_2083_, v___x_2089_);
if (v___x_2090_ == 0)
{
uint8_t v___x_2091_; uint8_t v___x_2092_; 
v___x_2091_ = 126;
v___x_2092_ = lean_uint8_dec_eq(v___x_2083_, v___x_2091_);
if (v___x_2092_ == 0)
{
uint8_t v___x_2093_; uint8_t v___x_2094_; 
v___x_2093_ = 33;
v___x_2094_ = lean_uint8_dec_eq(v___x_2083_, v___x_2093_);
if (v___x_2094_ == 0)
{
uint8_t v___x_2095_; uint8_t v___x_2096_; 
v___x_2095_ = 36;
v___x_2096_ = lean_uint8_dec_eq(v___x_2083_, v___x_2095_);
if (v___x_2096_ == 0)
{
uint8_t v___x_2097_; uint8_t v___x_2098_; 
v___x_2097_ = 38;
v___x_2098_ = lean_uint8_dec_eq(v___x_2083_, v___x_2097_);
if (v___x_2098_ == 0)
{
uint8_t v___x_2099_; uint8_t v___x_2100_; 
v___x_2099_ = 39;
v___x_2100_ = lean_uint8_dec_eq(v___x_2083_, v___x_2099_);
if (v___x_2100_ == 0)
{
uint8_t v___x_2101_; uint8_t v___x_2102_; 
v___x_2101_ = 40;
v___x_2102_ = lean_uint8_dec_eq(v___x_2083_, v___x_2101_);
if (v___x_2102_ == 0)
{
uint8_t v___x_2103_; uint8_t v___x_2104_; 
v___x_2103_ = 41;
v___x_2104_ = lean_uint8_dec_eq(v___x_2083_, v___x_2103_);
if (v___x_2104_ == 0)
{
uint8_t v___x_2105_; uint8_t v___x_2106_; 
v___x_2105_ = 42;
v___x_2106_ = lean_uint8_dec_eq(v___x_2083_, v___x_2105_);
if (v___x_2106_ == 0)
{
uint8_t v___x_2107_; uint8_t v___x_2108_; 
v___x_2107_ = 43;
v___x_2108_ = lean_uint8_dec_eq(v___x_2083_, v___x_2107_);
if (v___x_2108_ == 0)
{
uint8_t v___x_2109_; uint8_t v___x_2110_; 
v___x_2109_ = 44;
v___x_2110_ = lean_uint8_dec_eq(v___x_2083_, v___x_2109_);
if (v___x_2110_ == 0)
{
uint8_t v___x_2111_; uint8_t v___x_2112_; 
v___x_2111_ = 59;
v___x_2112_ = lean_uint8_dec_eq(v___x_2083_, v___x_2111_);
if (v___x_2112_ == 0)
{
uint8_t v___x_2113_; uint8_t v___x_2114_; 
v___x_2113_ = 61;
v___x_2114_ = lean_uint8_dec_eq(v___x_2083_, v___x_2113_);
if (v___x_2114_ == 0)
{
uint8_t v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = 58;
v___x_2116_ = lean_uint8_dec_eq(v___x_2083_, v___x_2115_);
if (v___x_2116_ == 0)
{
uint8_t v___x_2117_; uint8_t v___x_2118_; 
v___x_2117_ = 64;
v___x_2118_ = lean_uint8_dec_eq(v___x_2083_, v___x_2117_);
if (v___x_2118_ == 0)
{
uint8_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = 47;
v___x_2120_ = lean_uint8_dec_eq(v___x_2083_, v___x_2119_);
if (v___x_2120_ == 0)
{
uint8_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = 63;
v___x_2122_ = lean_uint8_dec_eq(v___x_2083_, v___x_2121_);
if (v___x_2122_ == 0)
{
uint8_t v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = 37;
v___x_2124_ = lean_uint8_dec_eq(v___x_2083_, v___x_2123_);
if (v___x_2124_ == 0)
{
return v_i_2076_;
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
else
{
goto v___jp_2078_;
}
}
v___jp_2125_:
{
uint8_t v___x_2126_; uint8_t v___x_2127_; 
v___x_2126_ = 65;
v___x_2127_ = lean_uint8_dec_le(v___x_2126_, v___x_2083_);
if (v___x_2127_ == 0)
{
goto v___jp_2084_;
}
else
{
uint8_t v___x_2128_; uint8_t v___x_2129_; 
v___x_2128_ = 90;
v___x_2129_ = lean_uint8_dec_le(v___x_2083_, v___x_2128_);
if (v___x_2129_ == 0)
{
goto v___jp_2084_;
}
else
{
goto v___jp_2078_;
}
}
}
v___jp_2130_:
{
uint8_t v___x_2131_; uint8_t v___x_2132_; 
v___x_2131_ = 97;
v___x_2132_ = lean_uint8_dec_le(v___x_2131_, v___x_2083_);
if (v___x_2132_ == 0)
{
goto v___jp_2125_;
}
else
{
uint8_t v___x_2133_; uint8_t v___x_2134_; 
v___x_2133_ = 122;
v___x_2134_ = lean_uint8_dec_le(v___x_2083_, v___x_2133_);
if (v___x_2134_ == 0)
{
goto v___jp_2125_;
}
else
{
goto v___jp_2078_;
}
}
}
}
v___jp_2078_:
{
size_t v___x_2079_; size_t v___x_2080_; 
v___x_2079_ = ((size_t)1ULL);
v___x_2080_ = lean_usize_add(v_i_2076_, v___x_2079_);
v_i_2076_ = v___x_2080_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg___boxed(lean_object* v_a_2139_, lean_object* v_i_2140_, lean_object* v_stop_2141_){
_start:
{
size_t v_i_boxed_2142_; size_t v_stop_boxed_2143_; size_t v_res_2144_; lean_object* v_r_2145_; 
v_i_boxed_2142_ = lean_unbox_usize(v_i_2140_);
lean_dec(v_i_2140_);
v_stop_boxed_2143_ = lean_unbox_usize(v_stop_2141_);
lean_dec(v_stop_2141_);
v_res_2144_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2139_, v_i_boxed_2142_, v_stop_boxed_2143_);
lean_dec_ref(v_a_2139_);
v_r_2145_ = lean_box_usize(v_res_2144_);
return v_r_2145_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(lean_object* v_a_2146_, size_t v_i_2147_, size_t v_stop_2148_){
_start:
{
uint8_t v___x_2153_; 
v___x_2153_ = lean_usize_dec_lt(v_i_2147_, v_stop_2148_);
if (v___x_2153_ == 0)
{
return v_i_2147_;
}
else
{
uint8_t v___x_2154_; uint8_t v___x_2204_; uint8_t v___x_2205_; 
v___x_2154_ = lean_byte_array_uget(v_a_2146_, v_i_2147_);
v___x_2204_ = 48;
v___x_2205_ = lean_uint8_dec_le(v___x_2204_, v___x_2154_);
if (v___x_2205_ == 0)
{
goto v___jp_2199_;
}
else
{
uint8_t v___x_2206_; uint8_t v___x_2207_; 
v___x_2206_ = 57;
v___x_2207_ = lean_uint8_dec_le(v___x_2154_, v___x_2206_);
if (v___x_2207_ == 0)
{
goto v___jp_2199_;
}
else
{
goto v___jp_2149_;
}
}
v___jp_2155_:
{
uint8_t v___x_2156_; uint8_t v___x_2157_; 
v___x_2156_ = 45;
v___x_2157_ = lean_uint8_dec_eq(v___x_2154_, v___x_2156_);
if (v___x_2157_ == 0)
{
uint8_t v___x_2158_; uint8_t v___x_2159_; 
v___x_2158_ = 46;
v___x_2159_ = lean_uint8_dec_eq(v___x_2154_, v___x_2158_);
if (v___x_2159_ == 0)
{
uint8_t v___x_2160_; uint8_t v___x_2161_; 
v___x_2160_ = 95;
v___x_2161_ = lean_uint8_dec_eq(v___x_2154_, v___x_2160_);
if (v___x_2161_ == 0)
{
uint8_t v___x_2162_; uint8_t v___x_2163_; 
v___x_2162_ = 126;
v___x_2163_ = lean_uint8_dec_eq(v___x_2154_, v___x_2162_);
if (v___x_2163_ == 0)
{
uint8_t v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = 33;
v___x_2165_ = lean_uint8_dec_eq(v___x_2154_, v___x_2164_);
if (v___x_2165_ == 0)
{
uint8_t v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = 36;
v___x_2167_ = lean_uint8_dec_eq(v___x_2154_, v___x_2166_);
if (v___x_2167_ == 0)
{
uint8_t v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = 38;
v___x_2169_ = lean_uint8_dec_eq(v___x_2154_, v___x_2168_);
if (v___x_2169_ == 0)
{
uint8_t v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = 39;
v___x_2171_ = lean_uint8_dec_eq(v___x_2154_, v___x_2170_);
if (v___x_2171_ == 0)
{
uint8_t v___x_2172_; uint8_t v___x_2173_; 
v___x_2172_ = 40;
v___x_2173_ = lean_uint8_dec_eq(v___x_2154_, v___x_2172_);
if (v___x_2173_ == 0)
{
uint8_t v___x_2174_; uint8_t v___x_2175_; 
v___x_2174_ = 41;
v___x_2175_ = lean_uint8_dec_eq(v___x_2154_, v___x_2174_);
if (v___x_2175_ == 0)
{
uint8_t v___x_2176_; uint8_t v___x_2177_; 
v___x_2176_ = 42;
v___x_2177_ = lean_uint8_dec_eq(v___x_2154_, v___x_2176_);
if (v___x_2177_ == 0)
{
uint8_t v___x_2178_; uint8_t v___x_2179_; 
v___x_2178_ = 43;
v___x_2179_ = lean_uint8_dec_eq(v___x_2154_, v___x_2178_);
if (v___x_2179_ == 0)
{
uint8_t v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = 44;
v___x_2181_ = lean_uint8_dec_eq(v___x_2154_, v___x_2180_);
if (v___x_2181_ == 0)
{
uint8_t v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = 59;
v___x_2183_ = lean_uint8_dec_eq(v___x_2154_, v___x_2182_);
if (v___x_2183_ == 0)
{
uint8_t v___x_2184_; uint8_t v___x_2185_; 
v___x_2184_ = 61;
v___x_2185_ = lean_uint8_dec_eq(v___x_2154_, v___x_2184_);
if (v___x_2185_ == 0)
{
uint8_t v___x_2186_; uint8_t v___x_2187_; 
v___x_2186_ = 58;
v___x_2187_ = lean_uint8_dec_eq(v___x_2154_, v___x_2186_);
if (v___x_2187_ == 0)
{
uint8_t v___x_2188_; uint8_t v___x_2189_; 
v___x_2188_ = 64;
v___x_2189_ = lean_uint8_dec_eq(v___x_2154_, v___x_2188_);
if (v___x_2189_ == 0)
{
uint8_t v___x_2190_; uint8_t v___x_2191_; 
v___x_2190_ = 37;
v___x_2191_ = lean_uint8_dec_eq(v___x_2154_, v___x_2190_);
if (v___x_2191_ == 0)
{
uint8_t v___x_2192_; uint8_t v___x_2193_; 
v___x_2192_ = 47;
v___x_2193_ = lean_uint8_dec_eq(v___x_2154_, v___x_2192_);
if (v___x_2193_ == 0)
{
return v_i_2147_;
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
else
{
goto v___jp_2149_;
}
}
v___jp_2194_:
{
uint8_t v___x_2195_; uint8_t v___x_2196_; 
v___x_2195_ = 65;
v___x_2196_ = lean_uint8_dec_le(v___x_2195_, v___x_2154_);
if (v___x_2196_ == 0)
{
goto v___jp_2155_;
}
else
{
uint8_t v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = 90;
v___x_2198_ = lean_uint8_dec_le(v___x_2154_, v___x_2197_);
if (v___x_2198_ == 0)
{
goto v___jp_2155_;
}
else
{
goto v___jp_2149_;
}
}
}
v___jp_2199_:
{
uint8_t v___x_2200_; uint8_t v___x_2201_; 
v___x_2200_ = 97;
v___x_2201_ = lean_uint8_dec_le(v___x_2200_, v___x_2154_);
if (v___x_2201_ == 0)
{
goto v___jp_2194_;
}
else
{
uint8_t v___x_2202_; uint8_t v___x_2203_; 
v___x_2202_ = 122;
v___x_2203_ = lean_uint8_dec_le(v___x_2154_, v___x_2202_);
if (v___x_2203_ == 0)
{
goto v___jp_2194_;
}
else
{
goto v___jp_2149_;
}
}
}
}
v___jp_2149_:
{
size_t v___x_2150_; size_t v___x_2151_; 
v___x_2150_ = ((size_t)1ULL);
v___x_2151_ = lean_usize_add(v_i_2147_, v___x_2150_);
v_i_2147_ = v___x_2151_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg___boxed(lean_object* v_a_2208_, lean_object* v_i_2209_, lean_object* v_stop_2210_){
_start:
{
size_t v_i_boxed_2211_; size_t v_stop_boxed_2212_; size_t v_res_2213_; lean_object* v_r_2214_; 
v_i_boxed_2211_ = lean_unbox_usize(v_i_2209_);
lean_dec(v_i_2209_);
v_stop_boxed_2212_ = lean_unbox_usize(v_stop_2210_);
lean_dec(v_stop_2210_);
v_res_2213_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2208_, v_i_boxed_2211_, v_stop_boxed_2212_);
lean_dec_ref(v_a_2208_);
v_r_2214_ = lean_box_usize(v_res_2213_);
return v_r_2214_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = l_Std_Http_URI_Query_empty;
v___x_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(lean_object* v_a_2225_, lean_object* v_start_2226_, lean_object* v_stop_2227_){
_start:
{
lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2270_; lean_object* v___y_2271_; uint8_t v___y_2272_; lean_object* v_segments_2273_; lean_object* v___y_2285_; uint8_t v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2308_; uint8_t v___x_2316_; 
v___x_2316_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2225_, v_start_2226_);
if (v___x_2316_ == 0)
{
lean_object* v___x_2317_; 
v___x_2317_ = lean_box(0);
v___y_2308_ = v___x_2317_;
goto v___jp_2307_;
}
else
{
uint8_t v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2318_ = lean_byte_array_fget(v_a_2225_, v_start_2226_);
v___x_2319_ = lean_box(v___x_2318_);
v___x_2320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2320_, 0, v___x_2319_);
v___y_2308_ = v___x_2320_;
goto v___jp_2307_;
}
v___jp_2228_:
{
uint8_t v___x_2233_; 
v___x_2233_ = lean_nat_dec_eq(v___y_2232_, v_stop_2227_);
lean_dec(v___y_2232_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; 
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v_stop_2227_);
v___x_2234_ = lean_box(0);
return v___x_2234_;
}
else
{
lean_object* v___x_2235_; uint8_t v___x_2236_; 
v___x_2235_ = lean_nat_add(v___y_2230_, v___y_2231_);
lean_dec(v___y_2230_);
v___x_2236_ = lean_nat_dec_eq(v___x_2235_, v_stop_2227_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = l_Std_Http_URI_Query_empty;
v___x_2238_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2225_, v___x_2235_, v_stop_2227_, v___x_2237_);
if (lean_obj_tag(v___x_2238_) == 0)
{
lean_object* v___x_2239_; 
lean_dec_ref(v___y_2229_);
v___x_2239_ = lean_box(0);
return v___x_2239_;
}
else
{
lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2240_, 0, v___y_2229_);
lean_ctor_set(v___x_2240_, 1, v___x_2238_);
v___x_2241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2240_);
return v___x_2241_;
}
}
else
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
lean_dec(v___x_2235_);
lean_dec(v_stop_2227_);
v___x_2242_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0);
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v___y_2229_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
v___x_2244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2243_);
return v___x_2244_;
}
}
}
v___jp_2245_:
{
uint8_t v___x_2251_; 
v___x_2251_ = lean_nat_dec_le(v___y_2248_, v___y_2250_);
if (v___x_2251_ == 0)
{
lean_dec(v___y_2250_);
v___y_2229_ = v___y_2246_;
v___y_2230_ = v___y_2247_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___y_2248_;
goto v___jp_2228_;
}
else
{
lean_object* v___x_2252_; uint8_t v___x_2253_; 
v___x_2252_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2253_ = lean_nat_dec_lt(v___y_2250_, v___x_2252_);
if (v___x_2253_ == 0)
{
lean_dec(v___y_2250_);
v___y_2229_ = v___y_2246_;
v___y_2230_ = v___y_2247_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___y_2248_;
goto v___jp_2228_;
}
else
{
size_t v___x_2254_; size_t v___x_2255_; size_t v___x_2256_; lean_object* v___x_2257_; 
v___x_2254_ = lean_usize_of_nat(v___y_2248_);
lean_dec(v___y_2248_);
v___x_2255_ = lean_usize_of_nat(v___y_2250_);
lean_dec(v___y_2250_);
v___x_2256_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2225_, v___x_2254_, v___x_2255_);
v___x_2257_ = lean_usize_to_nat(v___x_2256_);
v___y_2229_ = v___y_2246_;
v___y_2230_ = v___y_2247_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___x_2257_;
goto v___jp_2228_;
}
}
}
v___jp_2258_:
{
lean_object* v___x_2263_; uint8_t v___x_2264_; 
v___x_2263_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1));
v___x_2264_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2262_, v___x_2263_);
lean_dec(v___y_2262_);
if (v___x_2264_ == 0)
{
lean_object* v___x_2265_; 
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec(v_stop_2227_);
v___x_2265_ = lean_box(0);
return v___x_2265_;
}
else
{
lean_object* v___x_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2266_ = lean_nat_add(v___y_2260_, v___y_2261_);
v___x_2267_ = lean_byte_array_size(v_a_2225_);
v___x_2268_ = lean_nat_dec_le(v_stop_2227_, v___x_2267_);
if (v___x_2268_ == 0)
{
v___y_2246_ = v___y_2259_;
v___y_2247_ = v___y_2260_;
v___y_2248_ = v___x_2266_;
v___y_2249_ = v___y_2261_;
v___y_2250_ = v___x_2267_;
goto v___jp_2245_;
}
else
{
lean_inc(v_stop_2227_);
v___y_2246_ = v___y_2259_;
v___y_2247_ = v___y_2260_;
v___y_2248_ = v___x_2266_;
v___y_2249_ = v___y_2261_;
v___y_2250_ = v_stop_2227_;
goto v___jp_2245_;
}
}
}
v___jp_2269_:
{
lean_object* v___x_2274_; uint8_t v___x_2275_; 
v___x_2274_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2274_, 0, v_segments_2273_);
lean_ctor_set_uint8(v___x_2274_, sizeof(void*)*1, v___y_2272_);
v___x_2275_ = lean_nat_dec_eq(v___y_2270_, v_stop_2227_);
if (v___x_2275_ == 0)
{
uint8_t v___x_2276_; 
v___x_2276_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2225_, v___y_2270_);
if (v___x_2276_ == 0)
{
lean_object* v___x_2277_; 
v___x_2277_ = lean_box(0);
v___y_2259_ = v___x_2274_;
v___y_2260_ = v___y_2270_;
v___y_2261_ = v___y_2271_;
v___y_2262_ = v___x_2277_;
goto v___jp_2258_;
}
else
{
uint8_t v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2278_ = lean_byte_array_fget(v_a_2225_, v___y_2270_);
v___x_2279_ = lean_box(v___x_2278_);
v___x_2280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
v___y_2259_ = v___x_2274_;
v___y_2260_ = v___y_2270_;
v___y_2261_ = v___y_2271_;
v___y_2262_ = v___x_2280_;
goto v___jp_2258_;
}
}
else
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
lean_dec(v___y_2270_);
lean_dec(v_stop_2227_);
v___x_2281_ = lean_box(0);
v___x_2282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2274_);
lean_ctor_set(v___x_2282_, 1, v___x_2281_);
v___x_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2282_);
return v___x_2283_;
}
}
v___jp_2284_:
{
uint8_t v___x_2289_; 
v___x_2289_ = lean_nat_dec_eq(v___y_2288_, v___y_2287_);
if (v___x_2289_ == 0)
{
lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2290_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
lean_inc(v___y_2288_);
v___x_2291_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_2225_, v___y_2287_, v___y_2288_, v___x_2290_);
if (lean_obj_tag(v___x_2291_) == 0)
{
lean_object* v___x_2292_; 
lean_dec(v___y_2288_);
lean_dec(v_stop_2227_);
v___x_2292_ = lean_box(0);
return v___x_2292_;
}
else
{
lean_object* v_val_2293_; 
v_val_2293_ = lean_ctor_get(v___x_2291_, 0);
lean_inc(v_val_2293_);
lean_dec_ref_known(v___x_2291_, 1);
v___y_2270_ = v___y_2288_;
v___y_2271_ = v___y_2285_;
v___y_2272_ = v___y_2286_;
v_segments_2273_ = v_val_2293_;
goto v___jp_2269_;
}
}
else
{
lean_object* v___x_2294_; 
lean_dec(v___y_2287_);
v___x_2294_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
v___y_2270_ = v___y_2288_;
v___y_2271_ = v___y_2285_;
v___y_2272_ = v___y_2286_;
v_segments_2273_ = v___x_2294_;
goto v___jp_2269_;
}
}
v___jp_2295_:
{
uint8_t v___x_2300_; 
v___x_2300_ = lean_nat_dec_le(v___y_2298_, v___y_2299_);
if (v___x_2300_ == 0)
{
lean_dec(v___y_2299_);
lean_inc(v___y_2298_);
v___y_2285_ = v___y_2296_;
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___y_2298_;
goto v___jp_2284_;
}
else
{
lean_object* v___x_2301_; uint8_t v___x_2302_; 
v___x_2301_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2302_ = lean_nat_dec_lt(v___y_2299_, v___x_2301_);
if (v___x_2302_ == 0)
{
lean_dec(v___y_2299_);
lean_inc(v___y_2298_);
v___y_2285_ = v___y_2296_;
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___y_2298_;
goto v___jp_2284_;
}
else
{
size_t v___x_2303_; size_t v___x_2304_; size_t v___x_2305_; lean_object* v___x_2306_; 
v___x_2303_ = lean_usize_of_nat(v___y_2298_);
v___x_2304_ = lean_usize_of_nat(v___y_2299_);
lean_dec(v___y_2299_);
v___x_2305_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2225_, v___x_2303_, v___x_2304_);
v___x_2306_ = lean_usize_to_nat(v___x_2305_);
v___y_2285_ = v___y_2296_;
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___x_2306_;
goto v___jp_2284_;
}
}
}
v___jp_2307_:
{
lean_object* v___x_2309_; uint8_t v___x_2310_; 
v___x_2309_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3));
v___x_2310_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2308_, v___x_2309_);
lean_dec(v___y_2308_);
if (v___x_2310_ == 0)
{
lean_object* v___x_2311_; 
lean_dec(v_stop_2227_);
v___x_2311_ = lean_box(0);
return v___x_2311_;
}
else
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; uint8_t v___x_2315_; 
v___x_2312_ = lean_unsigned_to_nat(1u);
v___x_2313_ = lean_nat_add(v_start_2226_, v___x_2312_);
v___x_2314_ = lean_byte_array_size(v_a_2225_);
v___x_2315_ = lean_nat_dec_le(v_stop_2227_, v___x_2314_);
if (v___x_2315_ == 0)
{
v___y_2296_ = v___x_2312_;
v___y_2297_ = v___x_2310_;
v___y_2298_ = v___x_2313_;
v___y_2299_ = v___x_2314_;
goto v___jp_2295_;
}
else
{
lean_inc(v_stop_2227_);
v___y_2296_ = v___x_2312_;
v___y_2297_ = v___x_2310_;
v___y_2298_ = v___x_2313_;
v___y_2299_ = v_stop_2227_;
goto v___jp_2295_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___boxed(lean_object* v_a_2321_, lean_object* v_start_2322_, lean_object* v_stop_2323_){
_start:
{
lean_object* v_res_2324_; 
v_res_2324_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_a_2321_, v_start_2322_, v_stop_2323_);
lean_dec(v_start_2322_);
lean_dec_ref(v_a_2321_);
return v_res_2324_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(lean_object* v_a_2325_, size_t v_i_2326_, size_t v_stop_2327_, lean_object* v_hs_2328_){
_start:
{
size_t v___x_2329_; 
v___x_2329_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2325_, v_i_2326_, v_stop_2327_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___boxed(lean_object* v_a_2330_, lean_object* v_i_2331_, lean_object* v_stop_2332_, lean_object* v_hs_2333_){
_start:
{
size_t v_i_boxed_2334_; size_t v_stop_boxed_2335_; size_t v_res_2336_; lean_object* v_r_2337_; 
v_i_boxed_2334_ = lean_unbox_usize(v_i_2331_);
lean_dec(v_i_2331_);
v_stop_boxed_2335_ = lean_unbox_usize(v_stop_2332_);
lean_dec(v_stop_2332_);
v_res_2336_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(v_a_2330_, v_i_boxed_2334_, v_stop_boxed_2335_, v_hs_2333_);
lean_dec_ref(v_a_2330_);
v_r_2337_ = lean_box_usize(v_res_2336_);
return v_r_2337_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(lean_object* v_a_2338_, size_t v_i_2339_, size_t v_stop_2340_, lean_object* v_hs_2341_){
_start:
{
size_t v___x_2342_; 
v___x_2342_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2338_, v_i_2339_, v_stop_2340_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___boxed(lean_object* v_a_2343_, lean_object* v_i_2344_, lean_object* v_stop_2345_, lean_object* v_hs_2346_){
_start:
{
size_t v_i_boxed_2347_; size_t v_stop_boxed_2348_; size_t v_res_2349_; lean_object* v_r_2350_; 
v_i_boxed_2347_ = lean_unbox_usize(v_i_2344_);
lean_dec(v_i_2344_);
v_stop_boxed_2348_ = lean_unbox_usize(v_stop_2345_);
lean_dec(v_stop_2345_);
v_res_2349_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(v_a_2343_, v_i_boxed_2347_, v_stop_boxed_2348_, v_hs_2346_);
lean_dec_ref(v_a_2343_);
v_r_2350_ = lean_box_usize(v_res_2349_);
return v_r_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(lean_object* v_limits_2351_){
_start:
{
lean_object* v_maxUriLength_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; 
v_maxUriLength_2352_ = lean_ctor_get(v_limits_2351_, 4);
v___x_2353_ = lean_unsigned_to_nat(253u);
lean_inc_n(v_maxUriLength_2352_, 8);
v___x_2354_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2354_, 0, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 1, v___x_2353_);
lean_ctor_set(v___x_2354_, 2, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 3, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 4, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 5, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 6, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 7, v_maxUriLength_2352_);
lean_ctor_set(v___x_2354_, 8, v_maxUriLength_2352_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig___boxed(lean_object* v_limits_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2355_);
lean_dec_ref(v_limits_2355_);
return v_res_2356_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(lean_object* v_limits_2357_, lean_object* v_target_2358_){
_start:
{
lean_object* v___y_2360_; lean_object* v_path_2371_; lean_object* v_query_2372_; 
switch(lean_obj_tag(v_target_2358_))
{
case 0:
{
lean_object* v_path_2378_; lean_object* v_query_2379_; 
v_path_2378_ = lean_ctor_get(v_target_2358_, 0);
v_query_2379_ = lean_ctor_get(v_target_2358_, 1);
v_path_2371_ = v_path_2378_;
v_query_2372_ = v_query_2379_;
goto v___jp_2370_;
}
case 1:
{
lean_object* v_uri_2380_; lean_object* v_path_2381_; lean_object* v_query_2382_; 
v_uri_2380_ = lean_ctor_get(v_target_2358_, 0);
v_path_2381_ = lean_ctor_get(v_uri_2380_, 2);
v_query_2382_ = lean_ctor_get(v_uri_2380_, 3);
v_path_2371_ = v_path_2381_;
v_query_2372_ = v_query_2382_;
goto v___jp_2370_;
}
default: 
{
uint8_t v___x_2383_; 
v___x_2383_ = 0;
return v___x_2383_;
}
}
v___jp_2359_:
{
lean_object* v_maxQueryParams_2361_; 
v_maxQueryParams_2361_ = lean_ctor_get(v_limits_2357_, 7);
if (lean_obj_tag(v_maxQueryParams_2361_) == 0)
{
uint8_t v___x_2362_; 
v___x_2362_ = 0;
return v___x_2362_;
}
else
{
if (lean_obj_tag(v___y_2360_) == 0)
{
lean_object* v_val_2363_; lean_object* v___x_2364_; uint8_t v___x_2365_; 
v_val_2363_ = lean_ctor_get(v_maxQueryParams_2361_, 0);
v___x_2364_ = lean_unsigned_to_nat(0u);
v___x_2365_ = lean_nat_dec_lt(v_val_2363_, v___x_2364_);
return v___x_2365_;
}
else
{
lean_object* v_val_2366_; lean_object* v_val_2367_; lean_object* v___x_2368_; uint8_t v___x_2369_; 
v_val_2366_ = lean_ctor_get(v_maxQueryParams_2361_, 0);
v_val_2367_ = lean_ctor_get(v___y_2360_, 0);
v___x_2368_ = lean_array_get_size(v_val_2367_);
v___x_2369_ = lean_nat_dec_lt(v_val_2366_, v___x_2368_);
return v___x_2369_;
}
}
}
v___jp_2370_:
{
lean_object* v_maxPathSegments_2373_; 
v_maxPathSegments_2373_ = lean_ctor_get(v_limits_2357_, 6);
if (lean_obj_tag(v_maxPathSegments_2373_) == 0)
{
v___y_2360_ = v_query_2372_;
goto v___jp_2359_;
}
else
{
lean_object* v_val_2374_; lean_object* v_segments_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; 
v_val_2374_ = lean_ctor_get(v_maxPathSegments_2373_, 0);
v_segments_2375_ = lean_ctor_get(v_path_2371_, 0);
v___x_2376_ = lean_array_get_size(v_segments_2375_);
v___x_2377_ = lean_nat_dec_lt(v_val_2374_, v___x_2376_);
if (v___x_2377_ == 0)
{
v___y_2360_ = v_query_2372_;
goto v___jp_2359_;
}
else
{
return v___x_2377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits___boxed(lean_object* v_limits_2384_, lean_object* v_target_2385_){
_start:
{
uint8_t v_res_2386_; lean_object* v_r_2387_; 
v_res_2386_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2384_, v_target_2385_);
lean_dec(v_target_2385_);
lean_dec_ref(v_limits_2384_);
v_r_2387_ = lean_box(v_res_2386_);
return v_r_2387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(lean_object* v___x_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v___x_2393_; 
v___x_2393_ = l_Std_Http_URI_Parser_parseRequestTarget(v___x_2391_, v___y_2392_);
if (lean_obj_tag(v___x_2393_) == 0)
{
lean_object* v_pos_2394_; lean_object* v_array_2395_; lean_object* v_idx_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v_pos_2394_ = lean_ctor_get(v___x_2393_, 0);
v_array_2395_ = lean_ctor_get(v_pos_2394_, 0);
v_idx_2396_ = lean_ctor_get(v_pos_2394_, 1);
v___x_2397_ = lean_byte_array_size(v_array_2395_);
v___x_2398_ = lean_nat_dec_lt(v_idx_2396_, v___x_2397_);
if (v___x_2398_ == 0)
{
return v___x_2393_;
}
else
{
lean_object* v___x_2400_; uint8_t v_isShared_2401_; uint8_t v_isSharedCheck_2406_; 
lean_inc(v_pos_2394_);
v_isSharedCheck_2406_ = !lean_is_exclusive(v___x_2393_);
if (v_isSharedCheck_2406_ == 0)
{
lean_object* v_unused_2407_; lean_object* v_unused_2408_; 
v_unused_2407_ = lean_ctor_get(v___x_2393_, 1);
lean_dec(v_unused_2407_);
v_unused_2408_ = lean_ctor_get(v___x_2393_, 0);
lean_dec(v_unused_2408_);
v___x_2400_ = v___x_2393_;
v_isShared_2401_ = v_isSharedCheck_2406_;
goto v_resetjp_2399_;
}
else
{
lean_dec(v___x_2393_);
v___x_2400_ = lean_box(0);
v_isShared_2401_ = v_isSharedCheck_2406_;
goto v_resetjp_2399_;
}
v_resetjp_2399_:
{
lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2402_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1));
if (v_isShared_2401_ == 0)
{
lean_ctor_set_tag(v___x_2400_, 1);
lean_ctor_set(v___x_2400_, 1, v___x_2402_);
v___x_2404_ = v___x_2400_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v_pos_2394_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v___x_2402_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
return v___x_2404_;
}
}
}
}
else
{
return v___x_2393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed(lean_object* v___x_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
v_res_2411_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(v___x_2409_, v___y_2410_);
lean_dec_ref(v___x_2409_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(lean_object* v_limits_2412_, lean_object* v_a_2413_){
_start:
{
lean_object* v_target_2415_; lean_object* v___y_2416_; lean_object* v___x_2453_; 
v___x_2453_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_2412_, v_a_2413_);
if (lean_obj_tag(v___x_2453_) == 0)
{
lean_object* v_pos_2454_; lean_object* v_res_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2506_; 
v_pos_2454_ = lean_ctor_get(v___x_2453_, 0);
v_res_2455_ = lean_ctor_get(v___x_2453_, 1);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2457_ = v___x_2453_;
v_isShared_2458_ = v_isSharedCheck_2506_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_res_2455_);
lean_inc(v_pos_2454_);
lean_dec(v___x_2453_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2506_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v_array_2459_; lean_object* v_idx_2460_; lean_object* v___x_2461_; uint8_t v___x_2462_; 
v_array_2459_ = lean_ctor_get(v_pos_2454_, 0);
v_idx_2460_ = lean_ctor_get(v_pos_2454_, 1);
v___x_2461_ = lean_byte_array_size(v_array_2459_);
v___x_2462_ = lean_nat_dec_lt(v_idx_2460_, v___x_2461_);
if (v___x_2462_ == 0)
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
lean_dec(v_res_2455_);
v___x_2463_ = lean_box(0);
if (v_isShared_2458_ == 0)
{
lean_ctor_set_tag(v___x_2457_, 1);
lean_ctor_set(v___x_2457_, 1, v___x_2463_);
v___x_2465_ = v___x_2457_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_pos_2454_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v___x_2463_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
else
{
uint8_t v___x_2467_; uint8_t v_got_2468_; uint8_t v___x_2469_; 
v___x_2467_ = 32;
v_got_2468_ = lean_byte_array_fget(v_array_2459_, v_idx_2460_);
v___x_2469_ = lean_uint8_dec_eq(v_got_2468_, v___x_2467_);
if (v___x_2469_ == 0)
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
lean_dec(v_res_2455_);
v___x_2470_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2458_ == 0)
{
lean_ctor_set_tag(v___x_2457_, 1);
lean_ctor_set(v___x_2457_, 1, v___x_2470_);
v___x_2472_ = v___x_2457_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v_pos_2454_);
lean_ctor_set(v_reuseFailAlloc_2473_, 1, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
else
{
lean_object* v___x_2475_; uint8_t v_isShared_2476_; uint8_t v_isSharedCheck_2503_; 
lean_inc(v_idx_2460_);
lean_inc_ref(v_array_2459_);
v_isSharedCheck_2503_ = !lean_is_exclusive(v_pos_2454_);
if (v_isSharedCheck_2503_ == 0)
{
lean_object* v_unused_2504_; lean_object* v_unused_2505_; 
v_unused_2504_ = lean_ctor_get(v_pos_2454_, 1);
lean_dec(v_unused_2504_);
v_unused_2505_ = lean_ctor_get(v_pos_2454_, 0);
lean_dec(v_unused_2505_);
v___x_2475_ = v_pos_2454_;
v_isShared_2476_ = v_isSharedCheck_2503_;
goto v_resetjp_2474_;
}
else
{
lean_dec(v_pos_2454_);
v___x_2475_ = lean_box(0);
v_isShared_2476_ = v_isSharedCheck_2503_;
goto v_resetjp_2474_;
}
v_resetjp_2474_:
{
lean_object* v_byteArray_2477_; lean_object* v_start_2478_; lean_object* v_stop_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2483_; 
v_byteArray_2477_ = lean_ctor_get(v_res_2455_, 0);
v_start_2478_ = lean_ctor_get(v_res_2455_, 1);
v_stop_2479_ = lean_ctor_get(v_res_2455_, 2);
v___x_2480_ = lean_unsigned_to_nat(1u);
v___x_2481_ = lean_nat_add(v_idx_2460_, v___x_2480_);
lean_dec(v_idx_2460_);
if (v_isShared_2476_ == 0)
{
lean_ctor_set(v___x_2475_, 1, v___x_2481_);
v___x_2483_ = v___x_2475_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_array_2459_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v___x_2481_);
v___x_2483_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
lean_object* v___x_2484_; 
lean_inc(v_stop_2479_);
v___x_2484_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_byteArray_2477_, v_start_2478_, v_stop_2479_);
if (lean_obj_tag(v___x_2484_) == 0)
{
lean_object* v___x_2485_; lean_object* v___f_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v___x_2485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2412_);
v___f_2486_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2486_, 0, v___x_2485_);
v___x_2487_ = l_ByteSlice_toByteArray(v_res_2455_);
lean_dec(v_res_2455_);
v___x_2488_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_2486_, v___x_2487_);
if (lean_obj_tag(v___x_2488_) == 0)
{
lean_object* v_a_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2499_; 
v_a_2489_ = lean_ctor_get(v___x_2488_, 0);
v_isSharedCheck_2499_ = !lean_is_exclusive(v___x_2488_);
if (v_isSharedCheck_2499_ == 0)
{
v___x_2491_ = v___x_2488_;
v_isShared_2492_ = v_isSharedCheck_2499_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_a_2489_);
lean_dec(v___x_2488_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2499_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
lean_object* v___x_2494_; 
if (v_isShared_2492_ == 0)
{
lean_ctor_set_tag(v___x_2491_, 1);
v___x_2494_ = v___x_2491_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_a_2489_);
v___x_2494_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
lean_object* v___x_2496_; 
if (v_isShared_2458_ == 0)
{
lean_ctor_set_tag(v___x_2457_, 1);
lean_ctor_set(v___x_2457_, 1, v___x_2494_);
lean_ctor_set(v___x_2457_, 0, v___x_2483_);
v___x_2496_ = v___x_2457_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v___x_2483_);
lean_ctor_set(v_reuseFailAlloc_2497_, 1, v___x_2494_);
v___x_2496_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
return v___x_2496_;
}
}
}
}
else
{
lean_object* v_a_2500_; 
lean_del_object(v___x_2457_);
v_a_2500_ = lean_ctor_get(v___x_2488_, 0);
lean_inc(v_a_2500_);
lean_dec_ref_known(v___x_2488_, 1);
v_target_2415_ = v_a_2500_;
v___y_2416_ = v___x_2483_;
goto v___jp_2414_;
}
}
else
{
lean_object* v_val_2501_; 
lean_del_object(v___x_2457_);
lean_dec(v_res_2455_);
v_val_2501_ = lean_ctor_get(v___x_2484_, 0);
lean_inc(v_val_2501_);
lean_dec_ref_known(v___x_2484_, 1);
v_target_2415_ = v_val_2501_;
v___y_2416_ = v___x_2483_;
goto v___jp_2414_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_2507_; lean_object* v_err_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2515_; 
v_pos_2507_ = lean_ctor_get(v___x_2453_, 0);
v_err_2508_ = lean_ctor_get(v___x_2453_, 1);
v_isSharedCheck_2515_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2510_ = v___x_2453_;
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_err_2508_);
lean_inc(v_pos_2507_);
lean_dec(v___x_2453_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2515_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2513_; 
if (v_isShared_2511_ == 0)
{
v___x_2513_ = v___x_2510_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_pos_2507_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v_err_2508_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
}
v___jp_2414_:
{
uint8_t v___x_2417_; 
v___x_2417_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2412_, v_target_2415_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; 
v___x_2418_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v___y_2416_);
if (lean_obj_tag(v___x_2418_) == 0)
{
lean_object* v_pos_2419_; lean_object* v_res_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; 
v_pos_2419_ = lean_ctor_get(v___x_2418_, 0);
lean_inc(v_pos_2419_);
v_res_2420_ = lean_ctor_get(v___x_2418_, 1);
lean_inc(v_res_2420_);
lean_dec_ref_known(v___x_2418_, 2);
v___x_2421_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2422_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2421_, v_pos_2419_);
if (lean_obj_tag(v___x_2422_) == 0)
{
lean_object* v_pos_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2431_; 
v_pos_2423_ = lean_ctor_get(v___x_2422_, 0);
v_isSharedCheck_2431_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2431_ == 0)
{
lean_object* v_unused_2432_; 
v_unused_2432_ = lean_ctor_get(v___x_2422_, 1);
lean_dec(v_unused_2432_);
v___x_2425_ = v___x_2422_;
v_isShared_2426_ = v_isSharedCheck_2431_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_pos_2423_);
lean_dec(v___x_2422_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2431_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2427_, 0, v_target_2415_);
lean_ctor_set(v___x_2427_, 1, v_res_2420_);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 1, v___x_2427_);
v___x_2429_ = v___x_2425_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v_pos_2423_);
lean_ctor_set(v_reuseFailAlloc_2430_, 1, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
return v___x_2429_;
}
}
}
else
{
lean_object* v_pos_2433_; lean_object* v_err_2434_; lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2441_; 
lean_dec(v_res_2420_);
lean_dec(v_target_2415_);
v_pos_2433_ = lean_ctor_get(v___x_2422_, 0);
v_err_2434_ = lean_ctor_get(v___x_2422_, 1);
v_isSharedCheck_2441_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2441_ == 0)
{
v___x_2436_ = v___x_2422_;
v_isShared_2437_ = v_isSharedCheck_2441_;
goto v_resetjp_2435_;
}
else
{
lean_inc(v_err_2434_);
lean_inc(v_pos_2433_);
lean_dec(v___x_2422_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2441_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2439_; 
if (v_isShared_2437_ == 0)
{
v___x_2439_ = v___x_2436_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v_pos_2433_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_err_2434_);
v___x_2439_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
return v___x_2439_;
}
}
}
}
else
{
lean_object* v_pos_2442_; lean_object* v_err_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2450_; 
lean_dec(v_target_2415_);
v_pos_2442_ = lean_ctor_get(v___x_2418_, 0);
v_err_2443_ = lean_ctor_get(v___x_2418_, 1);
v_isSharedCheck_2450_ = !lean_is_exclusive(v___x_2418_);
if (v_isSharedCheck_2450_ == 0)
{
v___x_2445_ = v___x_2418_;
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_err_2443_);
lean_inc(v_pos_2442_);
lean_dec(v___x_2418_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2448_; 
if (v_isShared_2446_ == 0)
{
v___x_2448_ = v___x_2445_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v_pos_2442_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_err_2443_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
}
else
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
lean_dec(v_target_2415_);
v___x_2451_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_2452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___y_2416_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
return v___x_2452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object* v_limits_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2516_, v_a_2517_);
lean_dec_ref(v_limits_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object* v_limits_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___x_2521_; 
v___x_2521_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_2519_, v_a_2520_);
if (lean_obj_tag(v___x_2521_) == 0)
{
lean_object* v_pos_2522_; lean_object* v___x_2523_; 
v_pos_2522_ = lean_ctor_get(v___x_2521_, 0);
lean_inc(v_pos_2522_);
lean_dec_ref_known(v___x_2521_, 2);
v___x_2523_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_2519_, v_pos_2522_);
if (lean_obj_tag(v___x_2523_) == 0)
{
lean_object* v_pos_2524_; lean_object* v_res_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2586_; 
v_pos_2524_ = lean_ctor_get(v___x_2523_, 0);
v_res_2525_ = lean_ctor_get(v___x_2523_, 1);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2527_ = v___x_2523_;
v_isShared_2528_ = v_isSharedCheck_2586_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_res_2525_);
lean_inc(v_pos_2524_);
lean_dec(v___x_2523_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2586_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v_array_2529_; lean_object* v_idx_2530_; lean_object* v___x_2531_; uint8_t v___x_2532_; 
v_array_2529_ = lean_ctor_get(v_pos_2524_, 0);
v_idx_2530_ = lean_ctor_get(v_pos_2524_, 1);
v___x_2531_ = lean_byte_array_size(v_array_2529_);
v___x_2532_ = lean_nat_dec_lt(v_idx_2530_, v___x_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; lean_object* v___x_2535_; 
lean_dec(v_res_2525_);
v___x_2533_ = lean_box(0);
if (v_isShared_2528_ == 0)
{
lean_ctor_set_tag(v___x_2527_, 1);
lean_ctor_set(v___x_2527_, 1, v___x_2533_);
v___x_2535_ = v___x_2527_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_pos_2524_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2533_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
else
{
uint8_t v___x_2537_; uint8_t v_got_2538_; uint8_t v___x_2539_; 
v___x_2537_ = 32;
v_got_2538_ = lean_byte_array_fget(v_array_2529_, v_idx_2530_);
v___x_2539_ = lean_uint8_dec_eq(v_got_2538_, v___x_2537_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v___x_2542_; 
lean_dec(v_res_2525_);
v___x_2540_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2528_ == 0)
{
lean_ctor_set_tag(v___x_2527_, 1);
lean_ctor_set(v___x_2527_, 1, v___x_2540_);
v___x_2542_ = v___x_2527_;
goto v_reusejp_2541_;
}
else
{
lean_object* v_reuseFailAlloc_2543_; 
v_reuseFailAlloc_2543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2543_, 0, v_pos_2524_);
lean_ctor_set(v_reuseFailAlloc_2543_, 1, v___x_2540_);
v___x_2542_ = v_reuseFailAlloc_2543_;
goto v_reusejp_2541_;
}
v_reusejp_2541_:
{
return v___x_2542_;
}
}
else
{
lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2583_; 
lean_inc(v_idx_2530_);
lean_inc_ref(v_array_2529_);
lean_del_object(v___x_2527_);
v_isSharedCheck_2583_ = !lean_is_exclusive(v_pos_2524_);
if (v_isSharedCheck_2583_ == 0)
{
lean_object* v_unused_2584_; lean_object* v_unused_2585_; 
v_unused_2584_ = lean_ctor_get(v_pos_2524_, 1);
lean_dec(v_unused_2584_);
v_unused_2585_ = lean_ctor_get(v_pos_2524_, 0);
lean_dec(v_unused_2585_);
v___x_2545_ = v_pos_2524_;
v_isShared_2546_ = v_isSharedCheck_2583_;
goto v_resetjp_2544_;
}
else
{
lean_dec(v_pos_2524_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2583_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2550_; 
v___x_2547_ = lean_unsigned_to_nat(1u);
v___x_2548_ = lean_nat_add(v_idx_2530_, v___x_2547_);
lean_dec(v_idx_2530_);
if (v_isShared_2546_ == 0)
{
lean_ctor_set(v___x_2545_, 1, v___x_2548_);
v___x_2550_ = v___x_2545_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2582_; 
v_reuseFailAlloc_2582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2582_, 0, v_array_2529_);
lean_ctor_set(v_reuseFailAlloc_2582_, 1, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2582_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___x_2551_; 
v___x_2551_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2519_, v___x_2550_);
if (lean_obj_tag(v___x_2551_) == 0)
{
if (lean_obj_tag(v_res_2525_) == 1)
{
lean_object* v_pos_2552_; lean_object* v_res_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2562_; 
v_pos_2552_ = lean_ctor_get(v___x_2551_, 0);
v_res_2553_ = lean_ctor_get(v___x_2551_, 1);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2555_ = v___x_2551_;
v_isShared_2556_ = v_isSharedCheck_2562_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_res_2553_);
lean_inc(v_pos_2552_);
lean_dec(v___x_2551_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2562_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v_val_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; 
v_val_2557_ = lean_ctor_get(v_res_2525_, 0);
lean_inc(v_val_2557_);
lean_dec_ref_known(v_res_2525_, 1);
v___x_2558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2558_, 0, v_val_2557_);
lean_ctor_set(v___x_2558_, 1, v_res_2553_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 1, v___x_2558_);
v___x_2560_ = v___x_2555_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_pos_2552_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
else
{
lean_object* v_pos_2563_; lean_object* v___x_2565_; uint8_t v_isShared_2566_; uint8_t v_isSharedCheck_2571_; 
lean_dec(v_res_2525_);
v_pos_2563_ = lean_ctor_get(v___x_2551_, 0);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2571_ == 0)
{
lean_object* v_unused_2572_; 
v_unused_2572_ = lean_ctor_get(v___x_2551_, 1);
lean_dec(v_unused_2572_);
v___x_2565_ = v___x_2551_;
v_isShared_2566_ = v_isSharedCheck_2571_;
goto v_resetjp_2564_;
}
else
{
lean_inc(v_pos_2563_);
lean_dec(v___x_2551_);
v___x_2565_ = lean_box(0);
v_isShared_2566_ = v_isSharedCheck_2571_;
goto v_resetjp_2564_;
}
v_resetjp_2564_:
{
lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2567_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
if (v_isShared_2566_ == 0)
{
lean_ctor_set_tag(v___x_2565_, 1);
lean_ctor_set(v___x_2565_, 1, v___x_2567_);
v___x_2569_ = v___x_2565_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v_pos_2563_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
}
else
{
lean_object* v_pos_2573_; lean_object* v_err_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2581_; 
lean_dec(v_res_2525_);
v_pos_2573_ = lean_ctor_get(v___x_2551_, 0);
v_err_2574_ = lean_ctor_get(v___x_2551_, 1);
v_isSharedCheck_2581_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2576_ = v___x_2551_;
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_err_2574_);
lean_inc(v_pos_2573_);
lean_dec(v___x_2551_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v_pos_2573_);
lean_ctor_set(v_reuseFailAlloc_2580_, 1, v_err_2574_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
return v___x_2579_;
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
lean_object* v_pos_2587_; lean_object* v_err_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2595_; 
v_pos_2587_ = lean_ctor_get(v___x_2523_, 0);
v_err_2588_ = lean_ctor_get(v___x_2523_, 1);
v_isSharedCheck_2595_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2590_ = v___x_2523_;
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_err_2588_);
lean_inc(v_pos_2587_);
lean_dec(v___x_2523_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2595_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2593_; 
if (v_isShared_2591_ == 0)
{
v___x_2593_ = v___x_2590_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v_pos_2587_);
lean_ctor_set(v_reuseFailAlloc_2594_, 1, v_err_2588_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
else
{
lean_object* v_pos_2596_; lean_object* v_err_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2604_; 
v_pos_2596_ = lean_ctor_get(v___x_2521_, 0);
v_err_2597_ = lean_ctor_get(v___x_2521_, 1);
v_isSharedCheck_2604_ = !lean_is_exclusive(v___x_2521_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2599_ = v___x_2521_;
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_err_2597_);
lean_inc(v_pos_2596_);
lean_dec(v___x_2521_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_pos_2596_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v_err_2597_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object* v_limits_2605_, lean_object* v_a_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2605_, v_a_2606_);
lean_dec_ref(v_limits_2605_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object* v_limits_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v___x_2613_; 
v___x_2613_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2611_, v_a_2612_);
if (lean_obj_tag(v___x_2613_) == 0)
{
lean_object* v_pos_2614_; lean_object* v_res_2615_; lean_object* v___x_2617_; uint8_t v_isShared_2618_; uint8_t v_isSharedCheck_2659_; 
v_pos_2614_ = lean_ctor_get(v___x_2613_, 0);
v_res_2615_ = lean_ctor_get(v___x_2613_, 1);
v_isSharedCheck_2659_ = !lean_is_exclusive(v___x_2613_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2617_ = v___x_2613_;
v_isShared_2618_ = v_isSharedCheck_2659_;
goto v_resetjp_2616_;
}
else
{
lean_inc(v_res_2615_);
lean_inc(v_pos_2614_);
lean_dec(v___x_2613_);
v___x_2617_ = lean_box(0);
v_isShared_2618_ = v_isSharedCheck_2659_;
goto v_resetjp_2616_;
}
v_resetjp_2616_:
{
lean_object* v_snd_2624_; lean_object* v_snd_2625_; lean_object* v_fst_2626_; lean_object* v_fst_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2657_; 
v_snd_2624_ = lean_ctor_get(v_res_2615_, 1);
lean_inc(v_snd_2624_);
v_snd_2625_ = lean_ctor_get(v_snd_2624_, 1);
lean_inc(v_snd_2625_);
v_fst_2626_ = lean_ctor_get(v_res_2615_, 0);
lean_inc(v_fst_2626_);
lean_dec(v_res_2615_);
v_fst_2627_ = lean_ctor_get(v_snd_2624_, 0);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_snd_2624_);
if (v_isSharedCheck_2657_ == 0)
{
lean_object* v_unused_2658_; 
v_unused_2658_ = lean_ctor_get(v_snd_2624_, 1);
lean_dec(v_unused_2658_);
v___x_2629_ = v_snd_2624_;
v_isShared_2630_ = v_isSharedCheck_2657_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_fst_2627_);
lean_dec(v_snd_2624_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2657_;
goto v_resetjp_2628_;
}
v___jp_2619_:
{
lean_object* v___x_2620_; lean_object* v___x_2622_; 
v___x_2620_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_2618_ == 0)
{
lean_ctor_set_tag(v___x_2617_, 1);
lean_ctor_set(v___x_2617_, 1, v___x_2620_);
v___x_2622_ = v___x_2617_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_pos_2614_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v___x_2620_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
return v___x_2622_;
}
}
v_resetjp_2628_:
{
lean_object* v_fst_2631_; lean_object* v_snd_2632_; lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2656_; 
v_fst_2631_ = lean_ctor_get(v_snd_2625_, 0);
v_snd_2632_ = lean_ctor_get(v_snd_2625_, 1);
v_isSharedCheck_2656_ = !lean_is_exclusive(v_snd_2625_);
if (v_isSharedCheck_2656_ == 0)
{
v___x_2634_ = v_snd_2625_;
v_isShared_2635_ = v_isSharedCheck_2656_;
goto v_resetjp_2633_;
}
else
{
lean_inc(v_snd_2632_);
lean_inc(v_fst_2631_);
lean_dec(v_snd_2625_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2656_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2636_ = lean_unsigned_to_nat(1u);
v___x_2637_ = lean_nat_dec_eq(v_fst_2631_, v___x_2636_);
lean_dec(v_fst_2631_);
if (v___x_2637_ == 0)
{
lean_del_object(v___x_2629_);
goto v___jp_2638_;
}
else
{
uint8_t v___x_2648_; 
v___x_2648_ = lean_nat_dec_le(v___x_2636_, v_snd_2632_);
if (v___x_2648_ == 0)
{
lean_del_object(v___x_2629_);
goto v___jp_2638_;
}
else
{
uint8_t v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; lean_object* v___x_2654_; 
lean_del_object(v___x_2634_);
lean_dec(v_snd_2632_);
lean_del_object(v___x_2617_);
v___x_2649_ = 1;
v___x_2650_ = l_Std_Http_Headers_empty;
v___x_2651_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2651_, 0, v_fst_2627_);
lean_ctor_set(v___x_2651_, 1, v___x_2650_);
v___x_2652_ = lean_unbox(v_fst_2626_);
lean_dec(v_fst_2626_);
lean_ctor_set_uint8(v___x_2651_, sizeof(void*)*2, v___x_2652_);
lean_ctor_set_uint8(v___x_2651_, sizeof(void*)*2 + 1, v___x_2649_);
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 1, v___x_2651_);
lean_ctor_set(v___x_2629_, 0, v_pos_2614_);
v___x_2654_ = v___x_2629_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_pos_2614_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v___x_2651_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
v___jp_2638_:
{
if (v___x_2637_ == 0)
{
lean_del_object(v___x_2634_);
lean_dec(v_snd_2632_);
lean_dec(v_fst_2627_);
lean_dec(v_fst_2626_);
goto v___jp_2619_;
}
else
{
lean_object* v___x_2639_; uint8_t v___x_2640_; 
v___x_2639_ = lean_unsigned_to_nat(0u);
v___x_2640_ = lean_nat_dec_eq(v_snd_2632_, v___x_2639_);
lean_dec(v_snd_2632_);
if (v___x_2640_ == 0)
{
lean_del_object(v___x_2634_);
lean_dec(v_fst_2627_);
lean_dec(v_fst_2626_);
goto v___jp_2619_;
}
else
{
uint8_t v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; uint8_t v___x_2644_; lean_object* v___x_2646_; 
lean_del_object(v___x_2617_);
v___x_2641_ = 0;
v___x_2642_ = l_Std_Http_Headers_empty;
v___x_2643_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2643_, 0, v_fst_2627_);
lean_ctor_set(v___x_2643_, 1, v___x_2642_);
v___x_2644_ = lean_unbox(v_fst_2626_);
lean_dec(v_fst_2626_);
lean_ctor_set_uint8(v___x_2643_, sizeof(void*)*2, v___x_2644_);
lean_ctor_set_uint8(v___x_2643_, sizeof(void*)*2 + 1, v___x_2641_);
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 1, v___x_2643_);
lean_ctor_set(v___x_2634_, 0, v_pos_2614_);
v___x_2646_ = v___x_2634_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v_pos_2614_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v___x_2643_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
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
lean_object* v_pos_2660_; lean_object* v_err_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2668_; 
v_pos_2660_ = lean_ctor_get(v___x_2613_, 0);
v_err_2661_ = lean_ctor_get(v___x_2613_, 1);
v_isSharedCheck_2668_ = !lean_is_exclusive(v___x_2613_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2663_ = v___x_2613_;
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_err_2661_);
lean_inc(v_pos_2660_);
lean_dec(v___x_2613_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2666_; 
if (v_isShared_2664_ == 0)
{
v___x_2666_ = v___x_2663_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_pos_2660_);
lean_ctor_set(v_reuseFailAlloc_2667_, 1, v_err_2661_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
return v___x_2666_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object* v_limits_2669_, lean_object* v_a_2670_){
_start:
{
lean_object* v_res_2671_; 
v_res_2671_ = l_Std_Http_Protocol_H1_parseRequestLine(v_limits_2669_, v_a_2670_);
lean_dec_ref(v_limits_2669_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object* v_limits_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v___x_2674_; 
v___x_2674_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2672_, v_a_2673_);
if (lean_obj_tag(v___x_2674_) == 0)
{
lean_object* v_res_2675_; lean_object* v_snd_2676_; lean_object* v_snd_2677_; lean_object* v_pos_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2710_; 
v_res_2675_ = lean_ctor_get(v___x_2674_, 1);
lean_inc(v_res_2675_);
v_snd_2676_ = lean_ctor_get(v_res_2675_, 1);
lean_inc(v_snd_2676_);
v_snd_2677_ = lean_ctor_get(v_snd_2676_, 1);
lean_inc(v_snd_2677_);
v_pos_2678_ = lean_ctor_get(v___x_2674_, 0);
v_isSharedCheck_2710_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2710_ == 0)
{
lean_object* v_unused_2711_; 
v_unused_2711_ = lean_ctor_get(v___x_2674_, 1);
lean_dec(v_unused_2711_);
v___x_2680_ = v___x_2674_;
v_isShared_2681_ = v_isSharedCheck_2710_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_pos_2678_);
lean_dec(v___x_2674_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2710_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v_fst_2682_; lean_object* v_fst_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2708_; 
v_fst_2682_ = lean_ctor_get(v_res_2675_, 0);
lean_inc(v_fst_2682_);
lean_dec(v_res_2675_);
v_fst_2683_ = lean_ctor_get(v_snd_2676_, 0);
v_isSharedCheck_2708_ = !lean_is_exclusive(v_snd_2676_);
if (v_isSharedCheck_2708_ == 0)
{
lean_object* v_unused_2709_; 
v_unused_2709_ = lean_ctor_get(v_snd_2676_, 1);
lean_dec(v_unused_2709_);
v___x_2685_ = v_snd_2676_;
v_isShared_2686_ = v_isSharedCheck_2708_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_fst_2683_);
lean_dec(v_snd_2676_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2708_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v_fst_2687_; lean_object* v_snd_2688_; lean_object* v___x_2690_; uint8_t v_isShared_2691_; uint8_t v_isSharedCheck_2707_; 
v_fst_2687_ = lean_ctor_get(v_snd_2677_, 0);
v_snd_2688_ = lean_ctor_get(v_snd_2677_, 1);
v_isSharedCheck_2707_ = !lean_is_exclusive(v_snd_2677_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2690_ = v_snd_2677_;
v_isShared_2691_ = v_isSharedCheck_2707_;
goto v_resetjp_2689_;
}
else
{
lean_inc(v_snd_2688_);
lean_inc(v_fst_2687_);
lean_dec(v_snd_2677_);
v___x_2690_ = lean_box(0);
v_isShared_2691_ = v_isSharedCheck_2707_;
goto v_resetjp_2689_;
}
v_resetjp_2689_:
{
lean_object* v___y_2693_; lean_object* v___x_2704_; uint8_t v___x_2705_; 
v___x_2704_ = lean_unsigned_to_nat(1u);
v___x_2705_ = lean_nat_dec_eq(v_fst_2687_, v___x_2704_);
if (v___x_2705_ == 0)
{
v___y_2693_ = v_snd_2688_;
goto v___jp_2692_;
}
else
{
uint8_t v___x_2706_; 
v___x_2706_ = lean_nat_dec_le(v_snd_2688_, v___x_2704_);
if (v___x_2706_ == 0)
{
lean_dec(v_snd_2688_);
v___y_2693_ = v___x_2704_;
goto v___jp_2692_;
}
else
{
v___y_2693_ = v_snd_2688_;
goto v___jp_2692_;
}
}
v___jp_2692_:
{
lean_object* v___x_2694_; lean_object* v___x_2696_; 
v___x_2694_ = l_Std_Http_Version_ofNumber_x3f(v_fst_2687_, v___y_2693_);
lean_dec(v___y_2693_);
lean_dec(v_fst_2687_);
if (v_isShared_2691_ == 0)
{
lean_ctor_set(v___x_2690_, 1, v___x_2694_);
lean_ctor_set(v___x_2690_, 0, v_fst_2683_);
v___x_2696_ = v___x_2690_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v_fst_2683_);
lean_ctor_set(v_reuseFailAlloc_2703_, 1, v___x_2694_);
v___x_2696_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
lean_object* v___x_2698_; 
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 1, v___x_2696_);
lean_ctor_set(v___x_2685_, 0, v_fst_2682_);
v___x_2698_ = v___x_2685_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_fst_2682_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v___x_2696_);
v___x_2698_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
lean_object* v___x_2700_; 
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 1, v___x_2698_);
v___x_2700_ = v___x_2680_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_pos_2678_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v___x_2698_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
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
lean_object* v_pos_2712_; lean_object* v_err_2713_; lean_object* v___x_2715_; uint8_t v_isShared_2716_; uint8_t v_isSharedCheck_2720_; 
v_pos_2712_ = lean_ctor_get(v___x_2674_, 0);
v_err_2713_ = lean_ctor_get(v___x_2674_, 1);
v_isSharedCheck_2720_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2715_ = v___x_2674_;
v_isShared_2716_ = v_isSharedCheck_2720_;
goto v_resetjp_2714_;
}
else
{
lean_inc(v_err_2713_);
lean_inc(v_pos_2712_);
lean_dec(v___x_2674_);
v___x_2715_ = lean_box(0);
v_isShared_2716_ = v_isSharedCheck_2720_;
goto v_resetjp_2714_;
}
v_resetjp_2714_:
{
lean_object* v___x_2718_; 
if (v_isShared_2716_ == 0)
{
v___x_2718_ = v___x_2715_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_pos_2712_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_err_2713_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object* v_limits_2721_, lean_object* v_a_2722_){
_start:
{
lean_object* v_res_2723_; 
v_res_2723_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_limits_2721_, v_a_2722_);
lean_dec_ref(v_limits_2721_);
return v_res_2723_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object* v_limits_2727_, lean_object* v_value_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v_pos_2731_; lean_object* v_pos_2735_; 
if (lean_obj_tag(v_value_2728_) == 1)
{
lean_object* v_val_2738_; lean_object* v_maxHeaderValueLength_2739_; lean_object* v___x_2740_; uint8_t v___x_2741_; 
v_val_2738_ = lean_ctor_get(v_value_2728_, 0);
v_maxHeaderValueLength_2739_ = lean_ctor_get(v_limits_2727_, 9);
v___x_2740_ = l_ByteSlice_size(v_val_2738_);
v___x_2741_ = lean_nat_dec_eq(v___x_2740_, v_maxHeaderValueLength_2739_);
lean_dec(v___x_2740_);
if (v___x_2741_ == 0)
{
lean_object* v___x_2742_; lean_object* v___x_2743_; 
v___x_2742_ = lean_box(0);
v___x_2743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2743_, 0, v_a_2729_);
lean_ctor_set(v___x_2743_, 1, v___x_2742_);
return v___x_2743_;
}
else
{
lean_object* v_array_2744_; lean_object* v_idx_2745_; lean_object* v___x_2746_; uint8_t v___x_2747_; 
v_array_2744_ = lean_ctor_get(v_a_2729_, 0);
v_idx_2745_ = lean_ctor_get(v_a_2729_, 1);
v___x_2746_ = lean_byte_array_size(v_array_2744_);
v___x_2747_ = lean_nat_dec_lt(v_idx_2745_, v___x_2746_);
if (v___x_2747_ == 0)
{
v_pos_2735_ = v_a_2729_;
goto v___jp_2734_;
}
else
{
uint8_t v___x_2748_; uint32_t v___x_2749_; uint32_t v___x_2757_; uint8_t v___x_2758_; 
v___x_2748_ = lean_byte_array_fget(v_array_2744_, v_idx_2745_);
v___x_2749_ = lean_uint8_to_uint32(v___x_2748_);
v___x_2757_ = 33;
v___x_2758_ = lean_uint32_dec_le(v___x_2757_, v___x_2749_);
if (v___x_2758_ == 0)
{
goto v___jp_2750_;
}
else
{
uint32_t v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = 126;
v___x_2760_ = lean_uint32_dec_le(v___x_2749_, v___x_2759_);
if (v___x_2760_ == 0)
{
goto v___jp_2750_;
}
else
{
v_pos_2731_ = v_a_2729_;
goto v___jp_2730_;
}
}
v___jp_2750_:
{
uint32_t v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = 128;
v___x_2752_ = lean_uint32_dec_le(v___x_2751_, v___x_2749_);
if (v___x_2752_ == 0)
{
uint32_t v___x_2753_; uint8_t v___x_2754_; 
v___x_2753_ = 32;
v___x_2754_ = lean_uint32_dec_eq(v___x_2749_, v___x_2753_);
if (v___x_2754_ == 0)
{
uint32_t v___x_2755_; uint8_t v___x_2756_; 
v___x_2755_ = 9;
v___x_2756_ = lean_uint32_dec_eq(v___x_2749_, v___x_2755_);
if (v___x_2756_ == 0)
{
v_pos_2735_ = v_a_2729_;
goto v___jp_2734_;
}
else
{
v_pos_2731_ = v_a_2729_;
goto v___jp_2730_;
}
}
else
{
v_pos_2731_ = v_a_2729_;
goto v___jp_2730_;
}
}
else
{
v_pos_2731_ = v_a_2729_;
goto v___jp_2730_;
}
}
}
}
}
else
{
lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2761_ = lean_box(0);
v___x_2762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2762_, 0, v_a_2729_);
lean_ctor_set(v___x_2762_, 1, v___x_2761_);
return v___x_2762_;
}
v___jp_2730_:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1));
v___x_2733_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2733_, 0, v_pos_2731_);
lean_ctor_set(v___x_2733_, 1, v___x_2732_);
return v___x_2733_;
}
v___jp_2734_:
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2736_ = lean_box(0);
v___x_2737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2737_, 0, v_pos_2735_);
lean_ctor_set(v___x_2737_, 1, v___x_2736_);
return v___x_2737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object* v_limits_2763_, lean_object* v_value_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_res_2766_; 
v_res_2766_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2763_, v_value_2764_, v_a_2765_);
lean_dec(v_value_2764_);
lean_dec_ref(v_limits_2763_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object* v_a_2767_, lean_object* v_start_2768_, lean_object* v_j_2769_){
_start:
{
uint8_t v___x_2770_; 
v___x_2770_ = lean_nat_dec_lt(v_start_2768_, v_j_2769_);
if (v___x_2770_ == 0)
{
return v_j_2769_;
}
else
{
lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = lean_byte_array_size(v_a_2767_);
v___x_2772_ = lean_nat_dec_le(v_j_2769_, v___x_2771_);
if (v___x_2772_ == 0)
{
return v_j_2769_;
}
else
{
lean_object* v___x_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; uint32_t v___x_2776_; uint32_t v___x_2777_; uint8_t v___x_2778_; 
v___x_2773_ = lean_unsigned_to_nat(1u);
v___x_2774_ = lean_nat_sub(v_j_2769_, v___x_2773_);
v___x_2775_ = lean_byte_array_fget(v_a_2767_, v___x_2774_);
v___x_2776_ = lean_uint8_to_uint32(v___x_2775_);
v___x_2777_ = 32;
v___x_2778_ = lean_uint32_dec_eq(v___x_2776_, v___x_2777_);
if (v___x_2778_ == 0)
{
uint32_t v___x_2779_; uint8_t v___x_2780_; 
v___x_2779_ = 9;
v___x_2780_ = lean_uint32_dec_eq(v___x_2776_, v___x_2779_);
if (v___x_2780_ == 0)
{
uint32_t v___x_2781_; uint8_t v___x_2782_; 
v___x_2781_ = 13;
v___x_2782_ = lean_uint32_dec_eq(v___x_2776_, v___x_2781_);
if (v___x_2782_ == 0)
{
uint32_t v___x_2783_; uint8_t v___x_2784_; 
v___x_2783_ = 10;
v___x_2784_ = lean_uint32_dec_eq(v___x_2776_, v___x_2783_);
if (v___x_2784_ == 0)
{
lean_dec(v___x_2774_);
return v_j_2769_;
}
else
{
lean_dec(v_j_2769_);
v_j_2769_ = v___x_2774_;
goto _start;
}
}
else
{
lean_dec(v_j_2769_);
v_j_2769_ = v___x_2774_;
goto _start;
}
}
else
{
lean_dec(v_j_2769_);
v_j_2769_ = v___x_2774_;
goto _start;
}
}
else
{
lean_dec(v_j_2769_);
v_j_2769_ = v___x_2774_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object* v_a_2789_, lean_object* v_start_2790_, lean_object* v_j_2791_){
_start:
{
lean_object* v_res_2792_; 
v_res_2792_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_2789_, v_start_2790_, v_j_2791_);
lean_dec(v_start_2790_);
lean_dec_ref(v_a_2789_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object* v_limits_2803_, lean_object* v_mk_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_pos_2807_; lean_object* v_pos_2811_; lean_object* v_pos_2815_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v_pos_2821_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v_lower_2910_; lean_object* v_upper_2911_; lean_object* v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v_array_2966_; lean_object* v_idx_2967_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2988_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v_array_3022_; lean_object* v_idx_3023_; lean_object* v___y_3039_; lean_object* v___y_3040_; uint32_t v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3051_; lean_object* v___y_3052_; uint32_t v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v_lower_3069_; lean_object* v_upper_3070_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3138_; lean_object* v___y_3139_; lean_object* v___y_3140_; lean_object* v___y_3141_; lean_object* v___y_3142_; lean_object* v___y_3143_; lean_object* v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v_pos_3170_; lean_object* v_pos_3181_; lean_object* v_array_3203_; lean_object* v_idx_3204_; lean_object* v___x_3205_; uint8_t v___x_3206_; 
v_array_3203_ = lean_ctor_get(v_a_2805_, 0);
v_idx_3204_ = lean_ctor_get(v_a_2805_, 1);
v___x_3205_ = lean_byte_array_size(v_array_3203_);
v___x_3206_ = lean_nat_dec_lt(v_idx_3204_, v___x_3205_);
if (v___x_3206_ == 0)
{
v_pos_3170_ = v_a_2805_;
goto v___jp_3169_;
}
else
{
uint8_t v___x_3207_; uint8_t v___x_3208_; uint8_t v___x_3209_; 
v___x_3207_ = lean_byte_array_fget(v_array_3203_, v_idx_3204_);
v___x_3208_ = 13;
v___x_3209_ = lean_uint8_dec_eq(v___x_3207_, v___x_3208_);
if (v___x_3209_ == 0)
{
uint8_t v___x_3210_; uint8_t v___x_3211_; 
v___x_3210_ = 10;
v___x_3211_ = lean_uint8_dec_eq(v___x_3207_, v___x_3210_);
if (v___x_3211_ == 0)
{
v_pos_3170_ = v_a_2805_;
goto v___jp_3169_;
}
else
{
lean_dec_ref(v_mk_2804_);
v_pos_3181_ = v_a_2805_;
goto v___jp_3180_;
}
}
else
{
lean_dec_ref(v_mk_2804_);
v_pos_3181_ = v_a_2805_;
goto v___jp_3180_;
}
}
v___jp_2806_:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_2809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2809_, 0, v_pos_2807_);
lean_ctor_set(v___x_2809_, 1, v___x_2808_);
return v___x_2809_;
}
v___jp_2810_:
{
lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2812_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2813_, 0, v_pos_2811_);
lean_ctor_set(v___x_2813_, 1, v___x_2812_);
return v___x_2813_;
}
v___jp_2814_:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2816_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2817_, 0, v_pos_2815_);
lean_ctor_set(v___x_2817_, 1, v___x_2816_);
return v___x_2817_;
}
v___jp_2818_:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; 
lean_inc_ref(v___y_2819_);
v___x_2822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2822_, 0, v___y_2819_);
v___x_2823_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2803_, v___x_2822_, v_pos_2821_);
lean_dec_ref_known(v___x_2822_, 1);
if (lean_obj_tag(v___x_2823_) == 0)
{
lean_object* v_pos_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v_pos_2824_ = lean_ctor_get(v___x_2823_, 0);
lean_inc(v_pos_2824_);
lean_dec_ref_known(v___x_2823_, 2);
v___x_2825_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2826_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2825_, v_pos_2824_);
if (lean_obj_tag(v___x_2826_) == 0)
{
lean_object* v_pos_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2844_; 
v_pos_2827_ = lean_ctor_get(v___x_2826_, 0);
v_isSharedCheck_2844_ = !lean_is_exclusive(v___x_2826_);
if (v_isSharedCheck_2844_ == 0)
{
lean_object* v_unused_2845_; 
v_unused_2845_ = lean_ctor_get(v___x_2826_, 1);
lean_dec(v_unused_2845_);
v___x_2829_ = v___x_2826_;
v_isShared_2830_ = v_isSharedCheck_2844_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_pos_2827_);
lean_dec(v___x_2826_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2844_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
lean_object* v_byteArray_2831_; lean_object* v_start_2832_; lean_object* v_stop_2833_; lean_object* v_start_2834_; lean_object* v_stop_2835_; lean_object* v___x_2836_; 
v_byteArray_2831_ = lean_ctor_get(v___y_2820_, 0);
lean_inc_ref(v_byteArray_2831_);
v_start_2832_ = lean_ctor_get(v___y_2820_, 1);
lean_inc(v_start_2832_);
v_stop_2833_ = lean_ctor_get(v___y_2820_, 2);
lean_inc(v_stop_2833_);
lean_dec_ref(v___y_2820_);
v_start_2834_ = lean_ctor_get(v___y_2819_, 1);
lean_inc(v_start_2834_);
v_stop_2835_ = lean_ctor_get(v___y_2819_, 2);
lean_inc(v_stop_2835_);
lean_dec_ref(v___y_2819_);
v___x_2836_ = lean_apply_5(v_mk_2804_, v_byteArray_2831_, v_start_2832_, v_stop_2833_, v_start_2834_, v_stop_2835_);
if (lean_obj_tag(v___x_2836_) == 0)
{
lean_object* v___x_2837_; lean_object* v___x_2839_; 
v___x_2837_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_2830_ == 0)
{
lean_ctor_set_tag(v___x_2829_, 1);
lean_ctor_set(v___x_2829_, 1, v___x_2837_);
v___x_2839_ = v___x_2829_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v_pos_2827_);
lean_ctor_set(v_reuseFailAlloc_2840_, 1, v___x_2837_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
else
{
lean_object* v___x_2842_; 
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 1, v___x_2836_);
v___x_2842_ = v___x_2829_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v_pos_2827_);
lean_ctor_set(v_reuseFailAlloc_2843_, 1, v___x_2836_);
v___x_2842_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
return v___x_2842_;
}
}
}
}
else
{
lean_object* v_pos_2846_; lean_object* v_err_2847_; lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_2854_; 
lean_dec_ref(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_mk_2804_);
v_pos_2846_ = lean_ctor_get(v___x_2826_, 0);
v_err_2847_ = lean_ctor_get(v___x_2826_, 1);
v_isSharedCheck_2854_ = !lean_is_exclusive(v___x_2826_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2849_ = v___x_2826_;
v_isShared_2850_ = v_isSharedCheck_2854_;
goto v_resetjp_2848_;
}
else
{
lean_inc(v_err_2847_);
lean_inc(v_pos_2846_);
lean_dec(v___x_2826_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_2854_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
lean_object* v___x_2852_; 
if (v_isShared_2850_ == 0)
{
v___x_2852_ = v___x_2849_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v_pos_2846_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v_err_2847_);
v___x_2852_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
return v___x_2852_;
}
}
}
}
else
{
lean_object* v_pos_2855_; lean_object* v_err_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2863_; 
lean_dec_ref(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec_ref(v_mk_2804_);
v_pos_2855_ = lean_ctor_get(v___x_2823_, 0);
v_err_2856_ = lean_ctor_get(v___x_2823_, 1);
v_isSharedCheck_2863_ = !lean_is_exclusive(v___x_2823_);
if (v_isSharedCheck_2863_ == 0)
{
v___x_2858_ = v___x_2823_;
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_err_2856_);
lean_inc(v_pos_2855_);
lean_dec(v___x_2823_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2861_; 
if (v_isShared_2859_ == 0)
{
v___x_2861_ = v___x_2858_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_pos_2855_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v_err_2856_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
}
v___jp_2864_:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; 
lean_inc(v___y_2865_);
lean_inc_ref(v___y_2866_);
v___x_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2869_, 0, v___y_2866_);
lean_ctor_set(v___x_2869_, 1, v___y_2865_);
v___x_2870_ = lean_byte_array_size(v___y_2866_);
v___x_2871_ = lean_nat_dec_lt(v___y_2865_, v___x_2870_);
if (v___x_2871_ == 0)
{
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
v___y_2819_ = v___y_2867_;
v___y_2820_ = v___y_2868_;
v_pos_2821_ = v___x_2869_;
goto v___jp_2818_;
}
else
{
uint8_t v___x_2872_; uint32_t v___x_2873_; uint32_t v___x_2874_; uint8_t v___x_2875_; 
v___x_2872_ = lean_byte_array_fget(v___y_2866_, v___y_2865_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2866_);
v___x_2873_ = lean_uint8_to_uint32(v___x_2872_);
v___x_2874_ = 32;
v___x_2875_ = lean_uint32_dec_eq(v___x_2873_, v___x_2874_);
if (v___x_2875_ == 0)
{
uint32_t v___x_2876_; uint8_t v___x_2877_; 
v___x_2876_ = 9;
v___x_2877_ = lean_uint32_dec_eq(v___x_2873_, v___x_2876_);
if (v___x_2877_ == 0)
{
v___y_2819_ = v___y_2867_;
v___y_2820_ = v___y_2868_;
v_pos_2821_ = v___x_2869_;
goto v___jp_2818_;
}
else
{
lean_dec_ref(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec_ref(v_mk_2804_);
v_pos_2815_ = v___x_2869_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec_ref(v_mk_2804_);
v_pos_2815_ = v___x_2869_;
goto v___jp_2814_;
}
}
}
v___jp_2878_:
{
lean_object* v___x_2884_; uint8_t v___x_2885_; 
v___x_2884_ = lean_byte_array_size(v___y_2880_);
v___x_2885_ = lean_nat_dec_le(v___x_2884_, v___y_2883_);
if (v___x_2885_ == 0)
{
lean_dec(v___y_2879_);
v___y_2865_ = v___y_2883_;
v___y_2866_ = v___y_2880_;
v___y_2867_ = v___y_2881_;
v___y_2868_ = v___y_2882_;
goto v___jp_2864_;
}
else
{
uint8_t v___x_2886_; 
v___x_2886_ = lean_nat_dec_lt(v___y_2883_, v___y_2879_);
lean_dec(v___y_2879_);
if (v___x_2886_ == 0)
{
v___y_2865_ = v___y_2883_;
v___y_2866_ = v___y_2880_;
v___y_2867_ = v___y_2881_;
v___y_2868_ = v___y_2882_;
goto v___jp_2864_;
}
else
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
lean_dec_ref(v___y_2882_);
lean_dec_ref(v___y_2881_);
lean_dec_ref(v_mk_2804_);
v___x_2887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2887_, 0, v___y_2880_);
lean_ctor_set(v___x_2887_, 1, v___y_2883_);
v___x_2888_ = lean_box(0);
v___x_2889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2887_);
lean_ctor_set(v___x_2889_, 1, v___x_2888_);
return v___x_2889_;
}
}
}
v___jp_2890_:
{
uint8_t v___x_2898_; 
v___x_2898_ = lean_nat_dec_le(v___y_2895_, v___y_2897_);
if (v___x_2898_ == 0)
{
lean_dec(v___y_2897_);
v___y_2879_ = v___y_2892_;
v___y_2880_ = v___y_2893_;
v___y_2881_ = v___y_2894_;
v___y_2882_ = v___y_2896_;
v___y_2883_ = v___y_2895_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2899_; uint8_t v___x_2900_; 
v___x_2899_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2900_ = lean_nat_dec_lt(v___y_2897_, v___x_2899_);
if (v___x_2900_ == 0)
{
lean_dec(v___y_2897_);
v___y_2879_ = v___y_2892_;
v___y_2880_ = v___y_2893_;
v___y_2881_ = v___y_2894_;
v___y_2882_ = v___y_2896_;
v___y_2883_ = v___y_2895_;
goto v___jp_2878_;
}
else
{
size_t v___x_2901_; size_t v___x_2902_; size_t v___x_2903_; lean_object* v___x_2904_; 
v___x_2901_ = lean_usize_of_nat(v___y_2895_);
lean_dec(v___y_2895_);
v___x_2902_ = lean_usize_of_nat(v___y_2897_);
lean_dec(v___y_2897_);
lean_inc_ref(v___y_2891_);
v___x_2903_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2891_, v___y_2893_, v___x_2901_, v___x_2902_);
v___x_2904_ = lean_usize_to_nat(v___x_2903_);
v___y_2879_ = v___y_2892_;
v___y_2880_ = v___y_2893_;
v___y_2881_ = v___y_2894_;
v___y_2882_ = v___y_2896_;
v___y_2883_ = v___x_2904_;
goto v___jp_2878_;
}
}
}
v___jp_2905_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v_stop_2914_; lean_object* v___x_2915_; uint8_t v___x_2916_; 
lean_inc_ref(v___y_2906_);
v___x_2912_ = l_ByteArray_toByteSlice(v___y_2906_, v_lower_2910_, v_upper_2911_);
v___x_2913_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_2914_ = lean_nat_add(v___y_2907_, v___y_2909_);
v___x_2915_ = lean_byte_array_size(v___y_2906_);
v___x_2916_ = lean_nat_dec_le(v_stop_2914_, v___x_2915_);
if (v___x_2916_ == 0)
{
v___y_2891_ = v___x_2913_;
v___y_2892_ = v_stop_2914_;
v___y_2893_ = v___y_2906_;
v___y_2894_ = v___x_2912_;
v___y_2895_ = v___y_2907_;
v___y_2896_ = v___y_2908_;
v___y_2897_ = v___x_2915_;
goto v___jp_2890_;
}
else
{
lean_inc(v_stop_2914_);
v___y_2891_ = v___x_2913_;
v___y_2892_ = v_stop_2914_;
v___y_2893_ = v___y_2906_;
v___y_2894_ = v___x_2912_;
v___y_2895_ = v___y_2907_;
v___y_2896_ = v___y_2908_;
v___y_2897_ = v_stop_2914_;
goto v___jp_2890_;
}
}
v___jp_2917_:
{
uint8_t v___x_2924_; 
v___x_2924_ = lean_nat_dec_le(v___y_2919_, v___y_2922_);
if (v___x_2924_ == 0)
{
v___y_2906_ = v___y_2918_;
v___y_2907_ = v___y_2919_;
v___y_2908_ = v___y_2920_;
v___y_2909_ = v___y_2921_;
v_lower_2910_ = v___y_2923_;
v_upper_2911_ = v___y_2922_;
goto v___jp_2905_;
}
else
{
lean_dec(v___y_2922_);
lean_inc(v___y_2919_);
v___y_2906_ = v___y_2918_;
v___y_2907_ = v___y_2919_;
v___y_2908_ = v___y_2920_;
v___y_2909_ = v___y_2921_;
v_lower_2910_ = v___y_2923_;
v_upper_2911_ = v___y_2919_;
goto v___jp_2905_;
}
}
v___jp_2925_:
{
lean_object* v___x_2931_; lean_object* v___x_2932_; uint8_t v___x_2933_; 
v___x_2931_ = lean_unsigned_to_nat(0u);
v___x_2932_ = lean_byte_array_size(v___y_2927_);
v___x_2933_ = lean_nat_dec_le(v___y_2926_, v___x_2931_);
if (v___x_2933_ == 0)
{
v___y_2918_ = v___y_2927_;
v___y_2919_ = v___y_2928_;
v___y_2920_ = v___y_2929_;
v___y_2921_ = v___y_2930_;
v___y_2922_ = v___x_2932_;
v___y_2923_ = v___y_2926_;
goto v___jp_2917_;
}
else
{
lean_dec(v___y_2926_);
v___y_2918_ = v___y_2927_;
v___y_2919_ = v___y_2928_;
v___y_2920_ = v___y_2929_;
v___y_2921_ = v___y_2930_;
v___y_2922_ = v___x_2932_;
v___y_2923_ = v___x_2931_;
goto v___jp_2917_;
}
}
v___jp_2934_:
{
lean_object* v___x_2941_; uint8_t v___x_2942_; 
v___x_2941_ = lean_byte_array_size(v___y_2937_);
v___x_2942_ = lean_nat_dec_le(v___x_2941_, v___y_2940_);
if (v___x_2942_ == 0)
{
lean_dec(v___y_2936_);
v___y_2926_ = v___y_2935_;
v___y_2927_ = v___y_2937_;
v___y_2928_ = v___y_2940_;
v___y_2929_ = v___y_2938_;
v___y_2930_ = v___y_2939_;
goto v___jp_2925_;
}
else
{
uint8_t v___x_2943_; 
v___x_2943_ = lean_nat_dec_lt(v___y_2940_, v___y_2936_);
lean_dec(v___y_2936_);
if (v___x_2943_ == 0)
{
v___y_2926_ = v___y_2935_;
v___y_2927_ = v___y_2937_;
v___y_2928_ = v___y_2940_;
v___y_2929_ = v___y_2938_;
v___y_2930_ = v___y_2939_;
goto v___jp_2925_;
}
else
{
lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; 
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2935_);
lean_dec_ref(v_mk_2804_);
v___x_2944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2944_, 0, v___y_2937_);
lean_ctor_set(v___x_2944_, 1, v___y_2940_);
v___x_2945_ = lean_box(0);
v___x_2946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2944_);
lean_ctor_set(v___x_2946_, 1, v___x_2945_);
return v___x_2946_;
}
}
}
v___jp_2947_:
{
uint8_t v___x_2955_; 
v___x_2955_ = lean_nat_dec_le(v___y_2948_, v___y_2954_);
if (v___x_2955_ == 0)
{
lean_dec(v___y_2954_);
lean_inc(v___y_2948_);
v___y_2935_ = v___y_2948_;
v___y_2936_ = v___y_2950_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2953_;
v___y_2940_ = v___y_2948_;
goto v___jp_2934_;
}
else
{
lean_object* v___x_2956_; uint8_t v___x_2957_; 
v___x_2956_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2957_ = lean_nat_dec_lt(v___y_2954_, v___x_2956_);
if (v___x_2957_ == 0)
{
lean_dec(v___y_2954_);
lean_inc(v___y_2948_);
v___y_2935_ = v___y_2948_;
v___y_2936_ = v___y_2950_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2953_;
v___y_2940_ = v___y_2948_;
goto v___jp_2934_;
}
else
{
size_t v___x_2958_; size_t v___x_2959_; size_t v___x_2960_; lean_object* v___x_2961_; 
v___x_2958_ = lean_usize_of_nat(v___y_2948_);
v___x_2959_ = lean_usize_of_nat(v___y_2954_);
lean_dec(v___y_2954_);
lean_inc_ref(v___y_2949_);
v___x_2960_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2949_, v___y_2951_, v___x_2958_, v___x_2959_);
v___x_2961_ = lean_usize_to_nat(v___x_2960_);
v___y_2935_ = v___y_2948_;
v___y_2936_ = v___y_2950_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2953_;
v___y_2940_ = v___x_2961_;
goto v___jp_2934_;
}
}
}
v___jp_2962_:
{
lean_object* v___x_2968_; lean_object* v_stop_2969_; lean_object* v___x_2970_; uint8_t v___x_2971_; 
v___x_2968_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_2969_ = lean_nat_add(v_idx_2967_, v___y_2963_);
v___x_2970_ = lean_byte_array_size(v_array_2966_);
v___x_2971_ = lean_nat_dec_le(v_stop_2969_, v___x_2970_);
if (v___x_2971_ == 0)
{
v___y_2948_ = v_idx_2967_;
v___y_2949_ = v___x_2968_;
v___y_2950_ = v_stop_2969_;
v___y_2951_ = v_array_2966_;
v___y_2952_ = v___y_2964_;
v___y_2953_ = v___y_2965_;
v___y_2954_ = v___x_2970_;
goto v___jp_2947_;
}
else
{
lean_inc(v_stop_2969_);
v___y_2948_ = v_idx_2967_;
v___y_2949_ = v___x_2968_;
v___y_2950_ = v_stop_2969_;
v___y_2951_ = v_array_2966_;
v___y_2952_ = v___y_2964_;
v___y_2953_ = v___y_2965_;
v___y_2954_ = v_stop_2969_;
goto v___jp_2947_;
}
}
v___jp_2972_:
{
uint8_t v___x_2979_; 
v___x_2979_ = lean_nat_dec_lt(v___y_2976_, v___y_2974_);
lean_dec(v___y_2974_);
if (v___x_2979_ == 0)
{
v___y_2963_ = v___y_2973_;
v___y_2964_ = v___y_2977_;
v___y_2965_ = v___y_2978_;
v_array_2966_ = v___y_2975_;
v_idx_2967_ = v___y_2976_;
goto v___jp_2962_;
}
else
{
lean_object* v___x_2980_; uint8_t v___x_2981_; uint32_t v___x_2982_; uint32_t v___x_2983_; uint8_t v___x_2984_; 
lean_inc(v___y_2976_);
lean_inc_ref(v___y_2975_);
v___x_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2980_, 0, v___y_2975_);
lean_ctor_set(v___x_2980_, 1, v___y_2976_);
v___x_2981_ = lean_byte_array_fget(v___y_2975_, v___y_2976_);
v___x_2982_ = lean_uint8_to_uint32(v___x_2981_);
v___x_2983_ = 32;
v___x_2984_ = lean_uint32_dec_eq(v___x_2982_, v___x_2983_);
if (v___x_2984_ == 0)
{
uint32_t v___x_2985_; uint8_t v___x_2986_; 
v___x_2985_ = 9;
v___x_2986_ = lean_uint32_dec_eq(v___x_2982_, v___x_2985_);
if (v___x_2986_ == 0)
{
lean_dec_ref_known(v___x_2980_, 2);
v___y_2963_ = v___y_2973_;
v___y_2964_ = v___y_2977_;
v___y_2965_ = v___y_2978_;
v_array_2966_ = v___y_2975_;
v_idx_2967_ = v___y_2976_;
goto v___jp_2962_;
}
else
{
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v_mk_2804_);
v_pos_2811_ = v___x_2980_;
goto v___jp_2810_;
}
}
else
{
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v_mk_2804_);
v_pos_2811_ = v___x_2980_;
goto v___jp_2810_;
}
}
}
v___jp_2987_:
{
uint8_t v___x_2995_; 
v___x_2995_ = lean_nat_dec_le(v___y_2989_, v___y_2994_);
if (v___x_2995_ == 0)
{
lean_dec(v___y_2990_);
v___y_2973_ = v___y_2988_;
v___y_2974_ = v___y_2989_;
v___y_2975_ = v___y_2991_;
v___y_2976_ = v___y_2994_;
v___y_2977_ = v___y_2992_;
v___y_2978_ = v___y_2993_;
goto v___jp_2972_;
}
else
{
uint8_t v___x_2996_; 
v___x_2996_ = lean_nat_dec_lt(v___y_2994_, v___y_2990_);
lean_dec(v___y_2990_);
if (v___x_2996_ == 0)
{
v___y_2973_ = v___y_2988_;
v___y_2974_ = v___y_2989_;
v___y_2975_ = v___y_2991_;
v___y_2976_ = v___y_2994_;
v___y_2977_ = v___y_2992_;
v___y_2978_ = v___y_2993_;
goto v___jp_2972_;
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2989_);
lean_dec_ref(v_mk_2804_);
v___x_2997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2997_, 0, v___y_2991_);
lean_ctor_set(v___x_2997_, 1, v___y_2994_);
v___x_2998_ = lean_box(0);
v___x_2999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2999_, 0, v___x_2997_);
lean_ctor_set(v___x_2999_, 1, v___x_2998_);
return v___x_2999_;
}
}
}
v___jp_3000_:
{
uint8_t v___x_3010_; 
v___x_3010_ = lean_nat_dec_le(v___y_3003_, v___y_3009_);
if (v___x_3010_ == 0)
{
lean_dec(v___y_3009_);
v___y_2988_ = v___y_3001_;
v___y_2989_ = v___y_3002_;
v___y_2990_ = v___y_3005_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3003_;
goto v___jp_2987_;
}
else
{
lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3011_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3012_ = lean_nat_dec_lt(v___y_3009_, v___x_3011_);
if (v___x_3012_ == 0)
{
lean_dec(v___y_3009_);
v___y_2988_ = v___y_3001_;
v___y_2989_ = v___y_3002_;
v___y_2990_ = v___y_3005_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3003_;
goto v___jp_2987_;
}
else
{
size_t v___x_3013_; size_t v___x_3014_; size_t v___x_3015_; lean_object* v___x_3016_; 
v___x_3013_ = lean_usize_of_nat(v___y_3003_);
lean_dec(v___y_3003_);
v___x_3014_ = lean_usize_of_nat(v___y_3009_);
lean_dec(v___y_3009_);
lean_inc_ref(v___y_3006_);
v___x_3015_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3006_, v___y_3004_, v___x_3013_, v___x_3014_);
v___x_3016_ = lean_usize_to_nat(v___x_3015_);
v___y_2988_ = v___y_3001_;
v___y_2989_ = v___y_3002_;
v___y_2990_ = v___y_3005_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___x_3016_;
goto v___jp_2987_;
}
}
}
v___jp_3017_:
{
lean_object* v___x_3024_; uint8_t v___x_3025_; 
v___x_3024_ = lean_byte_array_size(v_array_3022_);
v___x_3025_ = lean_nat_dec_lt(v_idx_3023_, v___x_3024_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
lean_dec(v_idx_3023_);
lean_dec_ref(v_array_3022_);
lean_dec_ref(v___y_3019_);
lean_dec_ref(v_mk_2804_);
v___x_3026_ = lean_box(0);
v___x_3027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3027_, 0, v___y_3021_);
lean_ctor_set(v___x_3027_, 1, v___x_3026_);
return v___x_3027_;
}
else
{
uint8_t v___x_3028_; uint8_t v_got_3029_; uint8_t v___x_3030_; 
v___x_3028_ = 58;
v_got_3029_ = lean_byte_array_fget(v_array_3022_, v_idx_3023_);
v___x_3030_ = lean_uint8_dec_eq(v_got_3029_, v___x_3028_);
if (v___x_3030_ == 0)
{
lean_object* v___x_3031_; lean_object* v___x_3032_; 
lean_dec(v_idx_3023_);
lean_dec_ref(v_array_3022_);
lean_dec_ref(v___y_3019_);
lean_dec_ref(v_mk_2804_);
v___x_3031_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3032_, 0, v___y_3021_);
lean_ctor_set(v___x_3032_, 1, v___x_3031_);
return v___x_3032_;
}
else
{
lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v_stop_3036_; uint8_t v___x_3037_; 
lean_dec_ref(v___y_3021_);
v___x_3033_ = lean_unsigned_to_nat(1u);
v___x_3034_ = lean_nat_add(v_idx_3023_, v___x_3033_);
lean_dec(v_idx_3023_);
v___x_3035_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3036_ = lean_nat_add(v___x_3034_, v___y_3020_);
v___x_3037_ = lean_nat_dec_le(v_stop_3036_, v___x_3024_);
if (v___x_3037_ == 0)
{
v___y_3001_ = v___y_3018_;
v___y_3002_ = v___x_3024_;
v___y_3003_ = v___x_3034_;
v___y_3004_ = v_array_3022_;
v___y_3005_ = v_stop_3036_;
v___y_3006_ = v___x_3035_;
v___y_3007_ = v___y_3019_;
v___y_3008_ = v___y_3020_;
v___y_3009_ = v___x_3024_;
goto v___jp_3000_;
}
else
{
lean_inc(v_stop_3036_);
v___y_3001_ = v___y_3018_;
v___y_3002_ = v___x_3024_;
v___y_3003_ = v___x_3034_;
v___y_3004_ = v_array_3022_;
v___y_3005_ = v_stop_3036_;
v___y_3006_ = v___x_3035_;
v___y_3007_ = v___y_3019_;
v___y_3008_ = v___y_3020_;
v___y_3009_ = v_stop_3036_;
goto v___jp_3000_;
}
}
}
}
v___jp_3038_:
{
uint32_t v___x_3046_; uint8_t v___x_3047_; 
v___x_3046_ = 97;
v___x_3047_ = lean_uint32_dec_le(v___x_3046_, v___y_3041_);
if (v___x_3047_ == 0)
{
v___y_3018_ = v___y_3039_;
v___y_3019_ = v___y_3043_;
v___y_3020_ = v___y_3044_;
v___y_3021_ = v___y_3042_;
v_array_3022_ = v___y_3040_;
v_idx_3023_ = v___y_3045_;
goto v___jp_3017_;
}
else
{
uint32_t v___x_3048_; uint8_t v___x_3049_; 
v___x_3048_ = 122;
v___x_3049_ = lean_uint32_dec_le(v___y_3041_, v___x_3048_);
if (v___x_3049_ == 0)
{
v___y_3018_ = v___y_3039_;
v___y_3019_ = v___y_3043_;
v___y_3020_ = v___y_3044_;
v___y_3021_ = v___y_3042_;
v_array_3022_ = v___y_3040_;
v_idx_3023_ = v___y_3045_;
goto v___jp_3017_;
}
else
{
lean_dec(v___y_3045_);
lean_dec_ref(v___y_3043_);
lean_dec_ref(v___y_3040_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3042_;
goto v___jp_2806_;
}
}
}
v___jp_3050_:
{
uint32_t v___x_3058_; uint8_t v___x_3059_; 
v___x_3058_ = 65;
v___x_3059_ = lean_uint32_dec_le(v___x_3058_, v___y_3053_);
if (v___x_3059_ == 0)
{
v___y_3039_ = v___y_3052_;
v___y_3040_ = v___y_3051_;
v___y_3041_ = v___y_3053_;
v___y_3042_ = v___y_3054_;
v___y_3043_ = v___y_3055_;
v___y_3044_ = v___y_3057_;
v___y_3045_ = v___y_3056_;
goto v___jp_3038_;
}
else
{
uint32_t v___x_3060_; uint8_t v___x_3061_; 
v___x_3060_ = 90;
v___x_3061_ = lean_uint32_dec_le(v___y_3053_, v___x_3060_);
if (v___x_3061_ == 0)
{
v___y_3039_ = v___y_3052_;
v___y_3040_ = v___y_3051_;
v___y_3041_ = v___y_3053_;
v___y_3042_ = v___y_3054_;
v___y_3043_ = v___y_3055_;
v___y_3044_ = v___y_3057_;
v___y_3045_ = v___y_3056_;
goto v___jp_3038_;
}
else
{
lean_dec(v___y_3056_);
lean_dec_ref(v___y_3055_);
lean_dec_ref(v___y_3051_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3054_;
goto v___jp_2806_;
}
}
}
v___jp_3062_:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
lean_inc_ref(v___y_3064_);
v___x_3071_ = l_ByteArray_toByteSlice(v___y_3064_, v_lower_3069_, v_upper_3070_);
v___x_3072_ = l_ByteSlice_size(v___x_3071_);
v___x_3073_ = lean_nat_dec_eq(v___x_3072_, v___y_3066_);
lean_dec(v___x_3072_);
if (v___x_3073_ == 0)
{
v___y_3018_ = v___y_3063_;
v___y_3019_ = v___x_3071_;
v___y_3020_ = v___y_3068_;
v___y_3021_ = v___y_3065_;
v_array_3022_ = v___y_3064_;
v_idx_3023_ = v___y_3067_;
goto v___jp_3017_;
}
else
{
lean_object* v___x_3074_; uint8_t v___x_3075_; 
v___x_3074_ = lean_byte_array_size(v___y_3064_);
v___x_3075_ = lean_nat_dec_lt(v___y_3067_, v___x_3074_);
if (v___x_3075_ == 0)
{
v___y_3018_ = v___y_3063_;
v___y_3019_ = v___x_3071_;
v___y_3020_ = v___y_3068_;
v___y_3021_ = v___y_3065_;
v_array_3022_ = v___y_3064_;
v_idx_3023_ = v___y_3067_;
goto v___jp_3017_;
}
else
{
uint8_t v___x_3076_; uint32_t v___x_3077_; uint32_t v___x_3078_; uint8_t v___x_3079_; 
v___x_3076_ = lean_byte_array_fget(v___y_3064_, v___y_3067_);
v___x_3077_ = lean_uint8_to_uint32(v___x_3076_);
v___x_3078_ = 33;
v___x_3079_ = lean_uint32_dec_eq(v___x_3077_, v___x_3078_);
if (v___x_3079_ == 0)
{
uint32_t v___x_3080_; uint8_t v___x_3081_; 
v___x_3080_ = 35;
v___x_3081_ = lean_uint32_dec_eq(v___x_3077_, v___x_3080_);
if (v___x_3081_ == 0)
{
uint32_t v___x_3082_; uint8_t v___x_3083_; 
v___x_3082_ = 36;
v___x_3083_ = lean_uint32_dec_eq(v___x_3077_, v___x_3082_);
if (v___x_3083_ == 0)
{
uint32_t v___x_3084_; uint8_t v___x_3085_; 
v___x_3084_ = 37;
v___x_3085_ = lean_uint32_dec_eq(v___x_3077_, v___x_3084_);
if (v___x_3085_ == 0)
{
uint32_t v___x_3086_; uint8_t v___x_3087_; 
v___x_3086_ = 38;
v___x_3087_ = lean_uint32_dec_eq(v___x_3077_, v___x_3086_);
if (v___x_3087_ == 0)
{
uint32_t v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = 39;
v___x_3089_ = lean_uint32_dec_eq(v___x_3077_, v___x_3088_);
if (v___x_3089_ == 0)
{
uint32_t v___x_3090_; uint8_t v___x_3091_; 
v___x_3090_ = 42;
v___x_3091_ = lean_uint32_dec_eq(v___x_3077_, v___x_3090_);
if (v___x_3091_ == 0)
{
uint32_t v___x_3092_; uint8_t v___x_3093_; 
v___x_3092_ = 43;
v___x_3093_ = lean_uint32_dec_eq(v___x_3077_, v___x_3092_);
if (v___x_3093_ == 0)
{
uint32_t v___x_3094_; uint8_t v___x_3095_; 
v___x_3094_ = 45;
v___x_3095_ = lean_uint32_dec_eq(v___x_3077_, v___x_3094_);
if (v___x_3095_ == 0)
{
uint32_t v___x_3096_; uint8_t v___x_3097_; 
v___x_3096_ = 46;
v___x_3097_ = lean_uint32_dec_eq(v___x_3077_, v___x_3096_);
if (v___x_3097_ == 0)
{
uint32_t v___x_3098_; uint8_t v___x_3099_; 
v___x_3098_ = 94;
v___x_3099_ = lean_uint32_dec_eq(v___x_3077_, v___x_3098_);
if (v___x_3099_ == 0)
{
uint32_t v___x_3100_; uint8_t v___x_3101_; 
v___x_3100_ = 95;
v___x_3101_ = lean_uint32_dec_eq(v___x_3077_, v___x_3100_);
if (v___x_3101_ == 0)
{
uint32_t v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = 96;
v___x_3103_ = lean_uint32_dec_eq(v___x_3077_, v___x_3102_);
if (v___x_3103_ == 0)
{
uint32_t v___x_3104_; uint8_t v___x_3105_; 
v___x_3104_ = 124;
v___x_3105_ = lean_uint32_dec_eq(v___x_3077_, v___x_3104_);
if (v___x_3105_ == 0)
{
uint32_t v___x_3106_; uint8_t v___x_3107_; 
v___x_3106_ = 126;
v___x_3107_ = lean_uint32_dec_eq(v___x_3077_, v___x_3106_);
if (v___x_3107_ == 0)
{
uint32_t v___x_3108_; uint8_t v___x_3109_; 
v___x_3108_ = 48;
v___x_3109_ = lean_uint32_dec_le(v___x_3108_, v___x_3077_);
if (v___x_3109_ == 0)
{
v___y_3051_ = v___y_3064_;
v___y_3052_ = v___y_3063_;
v___y_3053_ = v___x_3077_;
v___y_3054_ = v___y_3065_;
v___y_3055_ = v___x_3071_;
v___y_3056_ = v___y_3067_;
v___y_3057_ = v___y_3068_;
goto v___jp_3050_;
}
else
{
uint32_t v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = 57;
v___x_3111_ = lean_uint32_dec_le(v___x_3077_, v___x_3110_);
if (v___x_3111_ == 0)
{
v___y_3051_ = v___y_3064_;
v___y_3052_ = v___y_3063_;
v___y_3053_ = v___x_3077_;
v___y_3054_ = v___y_3065_;
v___y_3055_ = v___x_3071_;
v___y_3056_ = v___y_3067_;
v___y_3057_ = v___y_3068_;
goto v___jp_3050_;
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
else
{
lean_dec_ref(v___x_3071_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3064_);
lean_dec_ref(v_mk_2804_);
v_pos_2807_ = v___y_3065_;
goto v___jp_2806_;
}
}
}
}
v___jp_3112_:
{
uint8_t v___x_3121_; 
v___x_3121_ = lean_nat_dec_le(v___y_3119_, v___y_3115_);
if (v___x_3121_ == 0)
{
v___y_3063_ = v___y_3114_;
v___y_3064_ = v___y_3113_;
v___y_3065_ = v___y_3116_;
v___y_3066_ = v___y_3117_;
v___y_3067_ = v___y_3119_;
v___y_3068_ = v___y_3118_;
v_lower_3069_ = v___y_3120_;
v_upper_3070_ = v___y_3115_;
goto v___jp_3062_;
}
else
{
lean_dec(v___y_3115_);
lean_inc(v___y_3119_);
v___y_3063_ = v___y_3114_;
v___y_3064_ = v___y_3113_;
v___y_3065_ = v___y_3116_;
v___y_3066_ = v___y_3117_;
v___y_3067_ = v___y_3119_;
v___y_3068_ = v___y_3118_;
v_lower_3069_ = v___y_3120_;
v_upper_3070_ = v___y_3119_;
goto v___jp_3062_;
}
}
v___jp_3122_:
{
uint8_t v___x_3130_; 
v___x_3130_ = lean_nat_dec_eq(v___y_3129_, v___y_3127_);
if (v___x_3130_ == 0)
{
lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; 
lean_dec_ref(v___y_3125_);
lean_inc(v___y_3129_);
lean_inc_ref(v___y_3124_);
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___y_3124_);
lean_ctor_set(v___x_3131_, 1, v___y_3129_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v___x_3133_ = lean_byte_array_size(v___y_3124_);
v___x_3134_ = lean_nat_dec_le(v___y_3127_, v___x_3132_);
if (v___x_3134_ == 0)
{
v___y_3113_ = v___y_3124_;
v___y_3114_ = v___y_3123_;
v___y_3115_ = v___x_3133_;
v___y_3116_ = v___x_3131_;
v___y_3117_ = v___y_3126_;
v___y_3118_ = v___y_3128_;
v___y_3119_ = v___y_3129_;
v___y_3120_ = v___y_3127_;
goto v___jp_3112_;
}
else
{
lean_dec(v___y_3127_);
v___y_3113_ = v___y_3124_;
v___y_3114_ = v___y_3123_;
v___y_3115_ = v___x_3133_;
v___y_3116_ = v___x_3131_;
v___y_3117_ = v___y_3126_;
v___y_3118_ = v___y_3128_;
v___y_3119_ = v___y_3129_;
v___y_3120_ = v___x_3132_;
goto v___jp_3112_;
}
}
else
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
lean_dec(v___y_3129_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3124_);
lean_dec_ref(v_mk_2804_);
v___x_3135_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___y_3125_);
lean_ctor_set(v___x_3136_, 1, v___x_3135_);
return v___x_3136_;
}
}
v___jp_3137_:
{
lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3146_ = lean_byte_array_size(v___y_3138_);
v___x_3147_ = lean_nat_dec_le(v___x_3146_, v___y_3145_);
if (v___x_3147_ == 0)
{
lean_dec(v___y_3140_);
v___y_3123_ = v___y_3139_;
v___y_3124_ = v___y_3138_;
v___y_3125_ = v___y_3142_;
v___y_3126_ = v___y_3141_;
v___y_3127_ = v___y_3143_;
v___y_3128_ = v___y_3144_;
v___y_3129_ = v___y_3145_;
goto v___jp_3122_;
}
else
{
uint8_t v___x_3148_; 
v___x_3148_ = lean_nat_dec_lt(v___y_3145_, v___y_3140_);
lean_dec(v___y_3140_);
if (v___x_3148_ == 0)
{
v___y_3123_ = v___y_3139_;
v___y_3124_ = v___y_3138_;
v___y_3125_ = v___y_3142_;
v___y_3126_ = v___y_3141_;
v___y_3127_ = v___y_3143_;
v___y_3128_ = v___y_3144_;
v___y_3129_ = v___y_3145_;
goto v___jp_3122_;
}
else
{
lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; 
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec_ref(v_mk_2804_);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v___y_3138_);
lean_ctor_set(v___x_3149_, 1, v___y_3145_);
v___x_3150_ = lean_box(0);
v___x_3151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3151_, 0, v___x_3149_);
lean_ctor_set(v___x_3151_, 1, v___x_3150_);
return v___x_3151_;
}
}
}
v___jp_3152_:
{
uint8_t v___x_3162_; 
v___x_3162_ = lean_nat_dec_le(v___y_3159_, v___y_3161_);
if (v___x_3162_ == 0)
{
lean_dec(v___y_3161_);
lean_inc(v___y_3159_);
v___y_3138_ = v___y_3154_;
v___y_3139_ = v___y_3153_;
v___y_3140_ = v___y_3155_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___y_3159_;
goto v___jp_3137_;
}
else
{
lean_object* v___x_3163_; uint8_t v___x_3164_; 
v___x_3163_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3164_ = lean_nat_dec_lt(v___y_3161_, v___x_3163_);
if (v___x_3164_ == 0)
{
lean_dec(v___y_3161_);
lean_inc(v___y_3159_);
v___y_3138_ = v___y_3154_;
v___y_3139_ = v___y_3153_;
v___y_3140_ = v___y_3155_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___y_3159_;
goto v___jp_3137_;
}
else
{
size_t v___x_3165_; size_t v___x_3166_; size_t v___x_3167_; lean_object* v___x_3168_; 
v___x_3165_ = lean_usize_of_nat(v___y_3159_);
v___x_3166_ = lean_usize_of_nat(v___y_3161_);
lean_dec(v___y_3161_);
lean_inc_ref(v___y_3156_);
v___x_3167_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3156_, v___y_3154_, v___x_3165_, v___x_3166_);
v___x_3168_ = lean_usize_to_nat(v___x_3167_);
v___y_3138_ = v___y_3154_;
v___y_3139_ = v___y_3153_;
v___y_3140_ = v___y_3155_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___x_3168_;
goto v___jp_3137_;
}
}
}
v___jp_3169_:
{
lean_object* v_maxHeaderNameLength_3171_; lean_object* v_maxHeaderValueLength_3172_; lean_object* v_maxSpaceSequence_3173_; lean_object* v_array_3174_; lean_object* v_idx_3175_; lean_object* v___x_3176_; lean_object* v_stop_3177_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v_maxHeaderNameLength_3171_ = lean_ctor_get(v_limits_2803_, 8);
v_maxHeaderValueLength_3172_ = lean_ctor_get(v_limits_2803_, 9);
v_maxSpaceSequence_3173_ = lean_ctor_get(v_limits_2803_, 10);
v_array_3174_ = lean_ctor_get(v_pos_3170_, 0);
lean_inc_ref(v_array_3174_);
v_idx_3175_ = lean_ctor_get(v_pos_3170_, 1);
lean_inc(v_idx_3175_);
v___x_3176_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3177_ = lean_nat_add(v_idx_3175_, v_maxHeaderNameLength_3171_);
v___x_3178_ = lean_byte_array_size(v_array_3174_);
v___x_3179_ = lean_nat_dec_le(v_stop_3177_, v___x_3178_);
if (v___x_3179_ == 0)
{
v___y_3153_ = v_maxHeaderValueLength_3172_;
v___y_3154_ = v_array_3174_;
v___y_3155_ = v_stop_3177_;
v___y_3156_ = v___x_3176_;
v___y_3157_ = v_pos_3170_;
v___y_3158_ = v_maxHeaderNameLength_3171_;
v___y_3159_ = v_idx_3175_;
v___y_3160_ = v_maxSpaceSequence_3173_;
v___y_3161_ = v___x_3178_;
goto v___jp_3152_;
}
else
{
lean_inc(v_stop_3177_);
v___y_3153_ = v_maxHeaderValueLength_3172_;
v___y_3154_ = v_array_3174_;
v___y_3155_ = v_stop_3177_;
v___y_3156_ = v___x_3176_;
v___y_3157_ = v_pos_3170_;
v___y_3158_ = v_maxHeaderNameLength_3171_;
v___y_3159_ = v_idx_3175_;
v___y_3160_ = v_maxSpaceSequence_3173_;
v___y_3161_ = v_stop_3177_;
goto v___jp_3152_;
}
}
v___jp_3180_:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; 
v___x_3182_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3183_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3182_, v_pos_3181_);
if (lean_obj_tag(v___x_3183_) == 0)
{
lean_object* v_pos_3184_; lean_object* v___x_3186_; uint8_t v_isShared_3187_; uint8_t v_isSharedCheck_3192_; 
v_pos_3184_ = lean_ctor_get(v___x_3183_, 0);
v_isSharedCheck_3192_ = !lean_is_exclusive(v___x_3183_);
if (v_isSharedCheck_3192_ == 0)
{
lean_object* v_unused_3193_; 
v_unused_3193_ = lean_ctor_get(v___x_3183_, 1);
lean_dec(v_unused_3193_);
v___x_3186_ = v___x_3183_;
v_isShared_3187_ = v_isSharedCheck_3192_;
goto v_resetjp_3185_;
}
else
{
lean_inc(v_pos_3184_);
lean_dec(v___x_3183_);
v___x_3186_ = lean_box(0);
v_isShared_3187_ = v_isSharedCheck_3192_;
goto v_resetjp_3185_;
}
v_resetjp_3185_:
{
lean_object* v___x_3188_; lean_object* v___x_3190_; 
v___x_3188_ = lean_box(0);
if (v_isShared_3187_ == 0)
{
lean_ctor_set(v___x_3186_, 1, v___x_3188_);
v___x_3190_ = v___x_3186_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v_pos_3184_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
return v___x_3190_;
}
}
}
else
{
lean_object* v_pos_3194_; lean_object* v_err_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3202_; 
v_pos_3194_ = lean_ctor_get(v___x_3183_, 0);
v_err_3195_ = lean_ctor_get(v___x_3183_, 1);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3183_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3197_ = v___x_3183_;
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_err_3195_);
lean_inc(v_pos_3194_);
lean_dec(v___x_3183_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3200_; 
if (v_isShared_3198_ == 0)
{
v___x_3200_ = v___x_3197_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_pos_3194_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_err_3195_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object* v_limits_3212_, lean_object* v_mk_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(v_limits_3212_, v_mk_3213_, v_a_3214_);
lean_dec_ref(v_limits_3212_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object* v_00_u03b2_3216_, lean_object* v_limits_3217_, lean_object* v_mk_3218_, lean_object* v_a_3219_){
_start:
{
lean_object* v_pos_3221_; lean_object* v_pos_3225_; lean_object* v_pos_3229_; lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v_pos_3235_; lean_object* v___y_3279_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3323_; lean_object* v_lower_3324_; lean_object* v_upper_3325_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3349_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v_array_3380_; lean_object* v_idx_3381_; lean_object* v___y_3387_; lean_object* v___y_3388_; lean_object* v___y_3389_; lean_object* v___y_3390_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3408_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v___y_3417_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3420_; lean_object* v___y_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3432_; lean_object* v___y_3433_; lean_object* v___y_3434_; lean_object* v___y_3435_; lean_object* v_array_3436_; lean_object* v_idx_3437_; lean_object* v___y_3453_; lean_object* v___y_3454_; uint32_t v___y_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3465_; lean_object* v___y_3466_; uint32_t v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v___y_3481_; lean_object* v___y_3482_; lean_object* v_lower_3483_; lean_object* v_upper_3484_; lean_object* v___y_3527_; lean_object* v___y_3528_; lean_object* v___y_3529_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3537_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3542_; lean_object* v___y_3543_; lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v_pos_3584_; lean_object* v_pos_3595_; lean_object* v_array_3617_; lean_object* v_idx_3618_; lean_object* v___x_3619_; uint8_t v___x_3620_; 
v_array_3617_ = lean_ctor_get(v_a_3219_, 0);
v_idx_3618_ = lean_ctor_get(v_a_3219_, 1);
v___x_3619_ = lean_byte_array_size(v_array_3617_);
v___x_3620_ = lean_nat_dec_lt(v_idx_3618_, v___x_3619_);
if (v___x_3620_ == 0)
{
v_pos_3584_ = v_a_3219_;
goto v___jp_3583_;
}
else
{
uint8_t v___x_3621_; uint8_t v___x_3622_; uint8_t v___x_3623_; 
v___x_3621_ = lean_byte_array_fget(v_array_3617_, v_idx_3618_);
v___x_3622_ = 13;
v___x_3623_ = lean_uint8_dec_eq(v___x_3621_, v___x_3622_);
if (v___x_3623_ == 0)
{
uint8_t v___x_3624_; uint8_t v___x_3625_; 
v___x_3624_ = 10;
v___x_3625_ = lean_uint8_dec_eq(v___x_3621_, v___x_3624_);
if (v___x_3625_ == 0)
{
v_pos_3584_ = v_a_3219_;
goto v___jp_3583_;
}
else
{
lean_dec_ref(v_mk_3218_);
v_pos_3595_ = v_a_3219_;
goto v___jp_3594_;
}
}
else
{
lean_dec_ref(v_mk_3218_);
v_pos_3595_ = v_a_3219_;
goto v___jp_3594_;
}
}
v___jp_3220_:
{
lean_object* v___x_3222_; lean_object* v___x_3223_; 
v___x_3222_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3223_, 0, v_pos_3221_);
lean_ctor_set(v___x_3223_, 1, v___x_3222_);
return v___x_3223_;
}
v___jp_3224_:
{
lean_object* v___x_3226_; lean_object* v___x_3227_; 
v___x_3226_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3227_, 0, v_pos_3225_);
lean_ctor_set(v___x_3227_, 1, v___x_3226_);
return v___x_3227_;
}
v___jp_3228_:
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___x_3230_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3231_, 0, v_pos_3229_);
lean_ctor_set(v___x_3231_, 1, v___x_3230_);
return v___x_3231_;
}
v___jp_3232_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; 
lean_inc_ref(v___y_3233_);
v___x_3236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3236_, 0, v___y_3233_);
v___x_3237_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3217_, v___x_3236_, v_pos_3235_);
lean_dec_ref_known(v___x_3236_, 1);
if (lean_obj_tag(v___x_3237_) == 0)
{
lean_object* v_pos_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
v_pos_3238_ = lean_ctor_get(v___x_3237_, 0);
lean_inc(v_pos_3238_);
lean_dec_ref_known(v___x_3237_, 2);
v___x_3239_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3240_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3239_, v_pos_3238_);
if (lean_obj_tag(v___x_3240_) == 0)
{
lean_object* v_pos_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3258_; 
v_pos_3241_ = lean_ctor_get(v___x_3240_, 0);
v_isSharedCheck_3258_ = !lean_is_exclusive(v___x_3240_);
if (v_isSharedCheck_3258_ == 0)
{
lean_object* v_unused_3259_; 
v_unused_3259_ = lean_ctor_get(v___x_3240_, 1);
lean_dec(v_unused_3259_);
v___x_3243_ = v___x_3240_;
v_isShared_3244_ = v_isSharedCheck_3258_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_pos_3241_);
lean_dec(v___x_3240_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3258_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v_byteArray_3245_; lean_object* v_start_3246_; lean_object* v_stop_3247_; lean_object* v_start_3248_; lean_object* v_stop_3249_; lean_object* v___x_3250_; 
v_byteArray_3245_ = lean_ctor_get(v___y_3234_, 0);
lean_inc_ref(v_byteArray_3245_);
v_start_3246_ = lean_ctor_get(v___y_3234_, 1);
lean_inc(v_start_3246_);
v_stop_3247_ = lean_ctor_get(v___y_3234_, 2);
lean_inc(v_stop_3247_);
lean_dec_ref(v___y_3234_);
v_start_3248_ = lean_ctor_get(v___y_3233_, 1);
lean_inc(v_start_3248_);
v_stop_3249_ = lean_ctor_get(v___y_3233_, 2);
lean_inc(v_stop_3249_);
lean_dec_ref(v___y_3233_);
v___x_3250_ = lean_apply_5(v_mk_3218_, v_byteArray_3245_, v_start_3246_, v_stop_3247_, v_start_3248_, v_stop_3249_);
if (lean_obj_tag(v___x_3250_) == 0)
{
lean_object* v___x_3251_; lean_object* v___x_3253_; 
v___x_3251_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3244_ == 0)
{
lean_ctor_set_tag(v___x_3243_, 1);
lean_ctor_set(v___x_3243_, 1, v___x_3251_);
v___x_3253_ = v___x_3243_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v_pos_3241_);
lean_ctor_set(v_reuseFailAlloc_3254_, 1, v___x_3251_);
v___x_3253_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
return v___x_3253_;
}
}
else
{
lean_object* v___x_3256_; 
if (v_isShared_3244_ == 0)
{
lean_ctor_set(v___x_3243_, 1, v___x_3250_);
v___x_3256_ = v___x_3243_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_pos_3241_);
lean_ctor_set(v_reuseFailAlloc_3257_, 1, v___x_3250_);
v___x_3256_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
return v___x_3256_;
}
}
}
}
else
{
lean_object* v_pos_3260_; lean_object* v_err_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3268_; 
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v_mk_3218_);
v_pos_3260_ = lean_ctor_get(v___x_3240_, 0);
v_err_3261_ = lean_ctor_get(v___x_3240_, 1);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3240_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3263_ = v___x_3240_;
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_err_3261_);
lean_inc(v_pos_3260_);
lean_dec(v___x_3240_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_pos_3260_);
lean_ctor_set(v_reuseFailAlloc_3267_, 1, v_err_3261_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
}
else
{
lean_object* v_pos_3269_; lean_object* v_err_3270_; lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3277_; 
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v_mk_3218_);
v_pos_3269_ = lean_ctor_get(v___x_3237_, 0);
v_err_3270_ = lean_ctor_get(v___x_3237_, 1);
v_isSharedCheck_3277_ = !lean_is_exclusive(v___x_3237_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3272_ = v___x_3237_;
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
else
{
lean_inc(v_err_3270_);
lean_inc(v_pos_3269_);
lean_dec(v___x_3237_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v___x_3275_; 
if (v_isShared_3273_ == 0)
{
v___x_3275_ = v___x_3272_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_pos_3269_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_err_3270_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
return v___x_3275_;
}
}
}
}
v___jp_3278_:
{
lean_object* v___x_3283_; lean_object* v___x_3284_; uint8_t v___x_3285_; 
lean_inc(v___y_3279_);
lean_inc_ref(v___y_3280_);
v___x_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3283_, 0, v___y_3280_);
lean_ctor_set(v___x_3283_, 1, v___y_3279_);
v___x_3284_ = lean_byte_array_size(v___y_3280_);
v___x_3285_ = lean_nat_dec_lt(v___y_3279_, v___x_3284_);
if (v___x_3285_ == 0)
{
lean_dec_ref(v___y_3280_);
lean_dec(v___y_3279_);
v___y_3233_ = v___y_3281_;
v___y_3234_ = v___y_3282_;
v_pos_3235_ = v___x_3283_;
goto v___jp_3232_;
}
else
{
uint8_t v___x_3286_; uint32_t v___x_3287_; uint32_t v___x_3288_; uint8_t v___x_3289_; 
v___x_3286_ = lean_byte_array_fget(v___y_3280_, v___y_3279_);
lean_dec(v___y_3279_);
lean_dec_ref(v___y_3280_);
v___x_3287_ = lean_uint8_to_uint32(v___x_3286_);
v___x_3288_ = 32;
v___x_3289_ = lean_uint32_dec_eq(v___x_3287_, v___x_3288_);
if (v___x_3289_ == 0)
{
uint32_t v___x_3290_; uint8_t v___x_3291_; 
v___x_3290_ = 9;
v___x_3291_ = lean_uint32_dec_eq(v___x_3287_, v___x_3290_);
if (v___x_3291_ == 0)
{
v___y_3233_ = v___y_3281_;
v___y_3234_ = v___y_3282_;
v_pos_3235_ = v___x_3283_;
goto v___jp_3232_;
}
else
{
lean_dec_ref(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_mk_3218_);
v_pos_3229_ = v___x_3283_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_mk_3218_);
v_pos_3229_ = v___x_3283_;
goto v___jp_3228_;
}
}
}
v___jp_3292_:
{
lean_object* v___x_3298_; uint8_t v___x_3299_; 
v___x_3298_ = lean_byte_array_size(v___y_3294_);
v___x_3299_ = lean_nat_dec_le(v___x_3298_, v___y_3297_);
if (v___x_3299_ == 0)
{
lean_dec(v___y_3293_);
v___y_3279_ = v___y_3297_;
v___y_3280_ = v___y_3294_;
v___y_3281_ = v___y_3295_;
v___y_3282_ = v___y_3296_;
goto v___jp_3278_;
}
else
{
uint8_t v___x_3300_; 
v___x_3300_ = lean_nat_dec_lt(v___y_3297_, v___y_3293_);
lean_dec(v___y_3293_);
if (v___x_3300_ == 0)
{
v___y_3279_ = v___y_3297_;
v___y_3280_ = v___y_3294_;
v___y_3281_ = v___y_3295_;
v___y_3282_ = v___y_3296_;
goto v___jp_3278_;
}
else
{
lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; 
lean_dec_ref(v___y_3296_);
lean_dec_ref(v___y_3295_);
lean_dec_ref(v_mk_3218_);
v___x_3301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3301_, 0, v___y_3294_);
lean_ctor_set(v___x_3301_, 1, v___y_3297_);
v___x_3302_ = lean_box(0);
v___x_3303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3303_, 0, v___x_3301_);
lean_ctor_set(v___x_3303_, 1, v___x_3302_);
return v___x_3303_;
}
}
}
v___jp_3304_:
{
uint8_t v___x_3312_; 
v___x_3312_ = lean_nat_dec_le(v___y_3309_, v___y_3311_);
if (v___x_3312_ == 0)
{
lean_dec(v___y_3311_);
v___y_3293_ = v___y_3306_;
v___y_3294_ = v___y_3307_;
v___y_3295_ = v___y_3308_;
v___y_3296_ = v___y_3310_;
v___y_3297_ = v___y_3309_;
goto v___jp_3292_;
}
else
{
lean_object* v___x_3313_; uint8_t v___x_3314_; 
v___x_3313_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3314_ = lean_nat_dec_lt(v___y_3311_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_dec(v___y_3311_);
v___y_3293_ = v___y_3306_;
v___y_3294_ = v___y_3307_;
v___y_3295_ = v___y_3308_;
v___y_3296_ = v___y_3310_;
v___y_3297_ = v___y_3309_;
goto v___jp_3292_;
}
else
{
size_t v___x_3315_; size_t v___x_3316_; size_t v___x_3317_; lean_object* v___x_3318_; 
v___x_3315_ = lean_usize_of_nat(v___y_3309_);
lean_dec(v___y_3309_);
v___x_3316_ = lean_usize_of_nat(v___y_3311_);
lean_dec(v___y_3311_);
lean_inc_ref(v___y_3305_);
v___x_3317_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3305_, v___y_3307_, v___x_3315_, v___x_3316_);
v___x_3318_ = lean_usize_to_nat(v___x_3317_);
v___y_3293_ = v___y_3306_;
v___y_3294_ = v___y_3307_;
v___y_3295_ = v___y_3308_;
v___y_3296_ = v___y_3310_;
v___y_3297_ = v___x_3318_;
goto v___jp_3292_;
}
}
}
v___jp_3319_:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v_stop_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; 
lean_inc_ref(v___y_3320_);
v___x_3326_ = l_ByteArray_toByteSlice(v___y_3320_, v_lower_3324_, v_upper_3325_);
v___x_3327_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3328_ = lean_nat_add(v___y_3321_, v___y_3323_);
v___x_3329_ = lean_byte_array_size(v___y_3320_);
v___x_3330_ = lean_nat_dec_le(v_stop_3328_, v___x_3329_);
if (v___x_3330_ == 0)
{
v___y_3305_ = v___x_3327_;
v___y_3306_ = v_stop_3328_;
v___y_3307_ = v___y_3320_;
v___y_3308_ = v___x_3326_;
v___y_3309_ = v___y_3321_;
v___y_3310_ = v___y_3322_;
v___y_3311_ = v___x_3329_;
goto v___jp_3304_;
}
else
{
lean_inc(v_stop_3328_);
v___y_3305_ = v___x_3327_;
v___y_3306_ = v_stop_3328_;
v___y_3307_ = v___y_3320_;
v___y_3308_ = v___x_3326_;
v___y_3309_ = v___y_3321_;
v___y_3310_ = v___y_3322_;
v___y_3311_ = v_stop_3328_;
goto v___jp_3304_;
}
}
v___jp_3331_:
{
uint8_t v___x_3338_; 
v___x_3338_ = lean_nat_dec_le(v___y_3333_, v___y_3336_);
if (v___x_3338_ == 0)
{
v___y_3320_ = v___y_3332_;
v___y_3321_ = v___y_3333_;
v___y_3322_ = v___y_3334_;
v___y_3323_ = v___y_3335_;
v_lower_3324_ = v___y_3337_;
v_upper_3325_ = v___y_3336_;
goto v___jp_3319_;
}
else
{
lean_dec(v___y_3336_);
lean_inc(v___y_3333_);
v___y_3320_ = v___y_3332_;
v___y_3321_ = v___y_3333_;
v___y_3322_ = v___y_3334_;
v___y_3323_ = v___y_3335_;
v_lower_3324_ = v___y_3337_;
v_upper_3325_ = v___y_3333_;
goto v___jp_3319_;
}
}
v___jp_3339_:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3345_ = lean_unsigned_to_nat(0u);
v___x_3346_ = lean_byte_array_size(v___y_3341_);
v___x_3347_ = lean_nat_dec_le(v___y_3340_, v___x_3345_);
if (v___x_3347_ == 0)
{
v___y_3332_ = v___y_3341_;
v___y_3333_ = v___y_3342_;
v___y_3334_ = v___y_3343_;
v___y_3335_ = v___y_3344_;
v___y_3336_ = v___x_3346_;
v___y_3337_ = v___y_3340_;
goto v___jp_3331_;
}
else
{
lean_dec(v___y_3340_);
v___y_3332_ = v___y_3341_;
v___y_3333_ = v___y_3342_;
v___y_3334_ = v___y_3343_;
v___y_3335_ = v___y_3344_;
v___y_3336_ = v___x_3346_;
v___y_3337_ = v___x_3345_;
goto v___jp_3331_;
}
}
v___jp_3348_:
{
lean_object* v___x_3355_; uint8_t v___x_3356_; 
v___x_3355_ = lean_byte_array_size(v___y_3351_);
v___x_3356_ = lean_nat_dec_le(v___x_3355_, v___y_3354_);
if (v___x_3356_ == 0)
{
lean_dec(v___y_3350_);
v___y_3340_ = v___y_3349_;
v___y_3341_ = v___y_3351_;
v___y_3342_ = v___y_3354_;
v___y_3343_ = v___y_3352_;
v___y_3344_ = v___y_3353_;
goto v___jp_3339_;
}
else
{
uint8_t v___x_3357_; 
v___x_3357_ = lean_nat_dec_lt(v___y_3354_, v___y_3350_);
lean_dec(v___y_3350_);
if (v___x_3357_ == 0)
{
v___y_3340_ = v___y_3349_;
v___y_3341_ = v___y_3351_;
v___y_3342_ = v___y_3354_;
v___y_3343_ = v___y_3352_;
v___y_3344_ = v___y_3353_;
goto v___jp_3339_;
}
else
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
lean_dec_ref(v___y_3352_);
lean_dec(v___y_3349_);
lean_dec_ref(v_mk_3218_);
v___x_3358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3358_, 0, v___y_3351_);
lean_ctor_set(v___x_3358_, 1, v___y_3354_);
v___x_3359_ = lean_box(0);
v___x_3360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3360_, 0, v___x_3358_);
lean_ctor_set(v___x_3360_, 1, v___x_3359_);
return v___x_3360_;
}
}
}
v___jp_3361_:
{
uint8_t v___x_3369_; 
v___x_3369_ = lean_nat_dec_le(v___y_3362_, v___y_3368_);
if (v___x_3369_ == 0)
{
lean_dec(v___y_3368_);
lean_inc(v___y_3362_);
v___y_3349_ = v___y_3362_;
v___y_3350_ = v___y_3364_;
v___y_3351_ = v___y_3365_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___y_3362_;
goto v___jp_3348_;
}
else
{
lean_object* v___x_3370_; uint8_t v___x_3371_; 
v___x_3370_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3371_ = lean_nat_dec_lt(v___y_3368_, v___x_3370_);
if (v___x_3371_ == 0)
{
lean_dec(v___y_3368_);
lean_inc(v___y_3362_);
v___y_3349_ = v___y_3362_;
v___y_3350_ = v___y_3364_;
v___y_3351_ = v___y_3365_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___y_3362_;
goto v___jp_3348_;
}
else
{
size_t v___x_3372_; size_t v___x_3373_; size_t v___x_3374_; lean_object* v___x_3375_; 
v___x_3372_ = lean_usize_of_nat(v___y_3362_);
v___x_3373_ = lean_usize_of_nat(v___y_3368_);
lean_dec(v___y_3368_);
lean_inc_ref(v___y_3363_);
v___x_3374_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3363_, v___y_3365_, v___x_3372_, v___x_3373_);
v___x_3375_ = lean_usize_to_nat(v___x_3374_);
v___y_3349_ = v___y_3362_;
v___y_3350_ = v___y_3364_;
v___y_3351_ = v___y_3365_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___x_3375_;
goto v___jp_3348_;
}
}
}
v___jp_3376_:
{
lean_object* v___x_3382_; lean_object* v_stop_3383_; lean_object* v___x_3384_; uint8_t v___x_3385_; 
v___x_3382_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3383_ = lean_nat_add(v_idx_3381_, v___y_3377_);
v___x_3384_ = lean_byte_array_size(v_array_3380_);
v___x_3385_ = lean_nat_dec_le(v_stop_3383_, v___x_3384_);
if (v___x_3385_ == 0)
{
v___y_3362_ = v_idx_3381_;
v___y_3363_ = v___x_3382_;
v___y_3364_ = v_stop_3383_;
v___y_3365_ = v_array_3380_;
v___y_3366_ = v___y_3378_;
v___y_3367_ = v___y_3379_;
v___y_3368_ = v___x_3384_;
goto v___jp_3361_;
}
else
{
lean_inc(v_stop_3383_);
v___y_3362_ = v_idx_3381_;
v___y_3363_ = v___x_3382_;
v___y_3364_ = v_stop_3383_;
v___y_3365_ = v_array_3380_;
v___y_3366_ = v___y_3378_;
v___y_3367_ = v___y_3379_;
v___y_3368_ = v_stop_3383_;
goto v___jp_3361_;
}
}
v___jp_3386_:
{
uint8_t v___x_3393_; 
v___x_3393_ = lean_nat_dec_lt(v___y_3390_, v___y_3388_);
lean_dec(v___y_3388_);
if (v___x_3393_ == 0)
{
v___y_3377_ = v___y_3387_;
v___y_3378_ = v___y_3391_;
v___y_3379_ = v___y_3392_;
v_array_3380_ = v___y_3389_;
v_idx_3381_ = v___y_3390_;
goto v___jp_3376_;
}
else
{
lean_object* v___x_3394_; uint8_t v___x_3395_; uint32_t v___x_3396_; uint32_t v___x_3397_; uint8_t v___x_3398_; 
lean_inc(v___y_3390_);
lean_inc_ref(v___y_3389_);
v___x_3394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3394_, 0, v___y_3389_);
lean_ctor_set(v___x_3394_, 1, v___y_3390_);
v___x_3395_ = lean_byte_array_fget(v___y_3389_, v___y_3390_);
v___x_3396_ = lean_uint8_to_uint32(v___x_3395_);
v___x_3397_ = 32;
v___x_3398_ = lean_uint32_dec_eq(v___x_3396_, v___x_3397_);
if (v___x_3398_ == 0)
{
uint32_t v___x_3399_; uint8_t v___x_3400_; 
v___x_3399_ = 9;
v___x_3400_ = lean_uint32_dec_eq(v___x_3396_, v___x_3399_);
if (v___x_3400_ == 0)
{
lean_dec_ref_known(v___x_3394_, 2);
v___y_3377_ = v___y_3387_;
v___y_3378_ = v___y_3391_;
v___y_3379_ = v___y_3392_;
v_array_3380_ = v___y_3389_;
v_idx_3381_ = v___y_3390_;
goto v___jp_3376_;
}
else
{
lean_dec_ref(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec_ref(v___y_3389_);
lean_dec_ref(v_mk_3218_);
v_pos_3225_ = v___x_3394_;
goto v___jp_3224_;
}
}
else
{
lean_dec_ref(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec_ref(v___y_3389_);
lean_dec_ref(v_mk_3218_);
v_pos_3225_ = v___x_3394_;
goto v___jp_3224_;
}
}
}
v___jp_3401_:
{
uint8_t v___x_3409_; 
v___x_3409_ = lean_nat_dec_le(v___y_3403_, v___y_3408_);
if (v___x_3409_ == 0)
{
lean_dec(v___y_3404_);
v___y_3387_ = v___y_3402_;
v___y_3388_ = v___y_3403_;
v___y_3389_ = v___y_3405_;
v___y_3390_ = v___y_3408_;
v___y_3391_ = v___y_3406_;
v___y_3392_ = v___y_3407_;
goto v___jp_3386_;
}
else
{
uint8_t v___x_3410_; 
v___x_3410_ = lean_nat_dec_lt(v___y_3408_, v___y_3404_);
lean_dec(v___y_3404_);
if (v___x_3410_ == 0)
{
v___y_3387_ = v___y_3402_;
v___y_3388_ = v___y_3403_;
v___y_3389_ = v___y_3405_;
v___y_3390_ = v___y_3408_;
v___y_3391_ = v___y_3406_;
v___y_3392_ = v___y_3407_;
goto v___jp_3386_;
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
lean_dec_ref(v___y_3406_);
lean_dec(v___y_3403_);
lean_dec_ref(v_mk_3218_);
v___x_3411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3411_, 0, v___y_3405_);
lean_ctor_set(v___x_3411_, 1, v___y_3408_);
v___x_3412_ = lean_box(0);
v___x_3413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3411_);
lean_ctor_set(v___x_3413_, 1, v___x_3412_);
return v___x_3413_;
}
}
}
v___jp_3414_:
{
uint8_t v___x_3424_; 
v___x_3424_ = lean_nat_dec_le(v___y_3417_, v___y_3423_);
if (v___x_3424_ == 0)
{
lean_dec(v___y_3423_);
v___y_3402_ = v___y_3415_;
v___y_3403_ = v___y_3416_;
v___y_3404_ = v___y_3419_;
v___y_3405_ = v___y_3418_;
v___y_3406_ = v___y_3421_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___y_3417_;
goto v___jp_3401_;
}
else
{
lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3425_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3426_ = lean_nat_dec_lt(v___y_3423_, v___x_3425_);
if (v___x_3426_ == 0)
{
lean_dec(v___y_3423_);
v___y_3402_ = v___y_3415_;
v___y_3403_ = v___y_3416_;
v___y_3404_ = v___y_3419_;
v___y_3405_ = v___y_3418_;
v___y_3406_ = v___y_3421_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___y_3417_;
goto v___jp_3401_;
}
else
{
size_t v___x_3427_; size_t v___x_3428_; size_t v___x_3429_; lean_object* v___x_3430_; 
v___x_3427_ = lean_usize_of_nat(v___y_3417_);
lean_dec(v___y_3417_);
v___x_3428_ = lean_usize_of_nat(v___y_3423_);
lean_dec(v___y_3423_);
lean_inc_ref(v___y_3420_);
v___x_3429_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3420_, v___y_3418_, v___x_3427_, v___x_3428_);
v___x_3430_ = lean_usize_to_nat(v___x_3429_);
v___y_3402_ = v___y_3415_;
v___y_3403_ = v___y_3416_;
v___y_3404_ = v___y_3419_;
v___y_3405_ = v___y_3418_;
v___y_3406_ = v___y_3421_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___x_3430_;
goto v___jp_3401_;
}
}
}
v___jp_3431_:
{
lean_object* v___x_3438_; uint8_t v___x_3439_; 
v___x_3438_ = lean_byte_array_size(v_array_3436_);
v___x_3439_ = lean_nat_dec_lt(v_idx_3437_, v___x_3438_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; lean_object* v___x_3441_; 
lean_dec(v_idx_3437_);
lean_dec_ref(v_array_3436_);
lean_dec_ref(v___y_3433_);
lean_dec_ref(v_mk_3218_);
v___x_3440_ = lean_box(0);
v___x_3441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3441_, 0, v___y_3435_);
lean_ctor_set(v___x_3441_, 1, v___x_3440_);
return v___x_3441_;
}
else
{
uint8_t v___x_3442_; uint8_t v_got_3443_; uint8_t v___x_3444_; 
v___x_3442_ = 58;
v_got_3443_ = lean_byte_array_fget(v_array_3436_, v_idx_3437_);
v___x_3444_ = lean_uint8_dec_eq(v_got_3443_, v___x_3442_);
if (v___x_3444_ == 0)
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
lean_dec(v_idx_3437_);
lean_dec_ref(v_array_3436_);
lean_dec_ref(v___y_3433_);
lean_dec_ref(v_mk_3218_);
v___x_3445_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3446_, 0, v___y_3435_);
lean_ctor_set(v___x_3446_, 1, v___x_3445_);
return v___x_3446_;
}
else
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v_stop_3450_; uint8_t v___x_3451_; 
lean_dec_ref(v___y_3435_);
v___x_3447_ = lean_unsigned_to_nat(1u);
v___x_3448_ = lean_nat_add(v_idx_3437_, v___x_3447_);
lean_dec(v_idx_3437_);
v___x_3449_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3450_ = lean_nat_add(v___x_3448_, v___y_3434_);
v___x_3451_ = lean_nat_dec_le(v_stop_3450_, v___x_3438_);
if (v___x_3451_ == 0)
{
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3438_;
v___y_3417_ = v___x_3448_;
v___y_3418_ = v_array_3436_;
v___y_3419_ = v_stop_3450_;
v___y_3420_ = v___x_3449_;
v___y_3421_ = v___y_3433_;
v___y_3422_ = v___y_3434_;
v___y_3423_ = v___x_3438_;
goto v___jp_3414_;
}
else
{
lean_inc(v_stop_3450_);
v___y_3415_ = v___y_3432_;
v___y_3416_ = v___x_3438_;
v___y_3417_ = v___x_3448_;
v___y_3418_ = v_array_3436_;
v___y_3419_ = v_stop_3450_;
v___y_3420_ = v___x_3449_;
v___y_3421_ = v___y_3433_;
v___y_3422_ = v___y_3434_;
v___y_3423_ = v_stop_3450_;
goto v___jp_3414_;
}
}
}
}
v___jp_3452_:
{
uint32_t v___x_3460_; uint8_t v___x_3461_; 
v___x_3460_ = 97;
v___x_3461_ = lean_uint32_dec_le(v___x_3460_, v___y_3455_);
if (v___x_3461_ == 0)
{
v___y_3432_ = v___y_3453_;
v___y_3433_ = v___y_3457_;
v___y_3434_ = v___y_3458_;
v___y_3435_ = v___y_3456_;
v_array_3436_ = v___y_3454_;
v_idx_3437_ = v___y_3459_;
goto v___jp_3431_;
}
else
{
uint32_t v___x_3462_; uint8_t v___x_3463_; 
v___x_3462_ = 122;
v___x_3463_ = lean_uint32_dec_le(v___y_3455_, v___x_3462_);
if (v___x_3463_ == 0)
{
v___y_3432_ = v___y_3453_;
v___y_3433_ = v___y_3457_;
v___y_3434_ = v___y_3458_;
v___y_3435_ = v___y_3456_;
v_array_3436_ = v___y_3454_;
v_idx_3437_ = v___y_3459_;
goto v___jp_3431_;
}
else
{
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3457_);
lean_dec_ref(v___y_3454_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3456_;
goto v___jp_3220_;
}
}
}
v___jp_3464_:
{
uint32_t v___x_3472_; uint8_t v___x_3473_; 
v___x_3472_ = 65;
v___x_3473_ = lean_uint32_dec_le(v___x_3472_, v___y_3467_);
if (v___x_3473_ == 0)
{
v___y_3453_ = v___y_3466_;
v___y_3454_ = v___y_3465_;
v___y_3455_ = v___y_3467_;
v___y_3456_ = v___y_3468_;
v___y_3457_ = v___y_3469_;
v___y_3458_ = v___y_3471_;
v___y_3459_ = v___y_3470_;
goto v___jp_3452_;
}
else
{
uint32_t v___x_3474_; uint8_t v___x_3475_; 
v___x_3474_ = 90;
v___x_3475_ = lean_uint32_dec_le(v___y_3467_, v___x_3474_);
if (v___x_3475_ == 0)
{
v___y_3453_ = v___y_3466_;
v___y_3454_ = v___y_3465_;
v___y_3455_ = v___y_3467_;
v___y_3456_ = v___y_3468_;
v___y_3457_ = v___y_3469_;
v___y_3458_ = v___y_3471_;
v___y_3459_ = v___y_3470_;
goto v___jp_3452_;
}
else
{
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec_ref(v___y_3465_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3468_;
goto v___jp_3220_;
}
}
}
v___jp_3476_:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; uint8_t v___x_3487_; 
lean_inc_ref(v___y_3478_);
v___x_3485_ = l_ByteArray_toByteSlice(v___y_3478_, v_lower_3483_, v_upper_3484_);
v___x_3486_ = l_ByteSlice_size(v___x_3485_);
v___x_3487_ = lean_nat_dec_eq(v___x_3486_, v___y_3480_);
lean_dec(v___x_3486_);
if (v___x_3487_ == 0)
{
v___y_3432_ = v___y_3477_;
v___y_3433_ = v___x_3485_;
v___y_3434_ = v___y_3482_;
v___y_3435_ = v___y_3479_;
v_array_3436_ = v___y_3478_;
v_idx_3437_ = v___y_3481_;
goto v___jp_3431_;
}
else
{
lean_object* v___x_3488_; uint8_t v___x_3489_; 
v___x_3488_ = lean_byte_array_size(v___y_3478_);
v___x_3489_ = lean_nat_dec_lt(v___y_3481_, v___x_3488_);
if (v___x_3489_ == 0)
{
v___y_3432_ = v___y_3477_;
v___y_3433_ = v___x_3485_;
v___y_3434_ = v___y_3482_;
v___y_3435_ = v___y_3479_;
v_array_3436_ = v___y_3478_;
v_idx_3437_ = v___y_3481_;
goto v___jp_3431_;
}
else
{
uint8_t v___x_3490_; uint32_t v___x_3491_; uint32_t v___x_3492_; uint8_t v___x_3493_; 
v___x_3490_ = lean_byte_array_fget(v___y_3478_, v___y_3481_);
v___x_3491_ = lean_uint8_to_uint32(v___x_3490_);
v___x_3492_ = 33;
v___x_3493_ = lean_uint32_dec_eq(v___x_3491_, v___x_3492_);
if (v___x_3493_ == 0)
{
uint32_t v___x_3494_; uint8_t v___x_3495_; 
v___x_3494_ = 35;
v___x_3495_ = lean_uint32_dec_eq(v___x_3491_, v___x_3494_);
if (v___x_3495_ == 0)
{
uint32_t v___x_3496_; uint8_t v___x_3497_; 
v___x_3496_ = 36;
v___x_3497_ = lean_uint32_dec_eq(v___x_3491_, v___x_3496_);
if (v___x_3497_ == 0)
{
uint32_t v___x_3498_; uint8_t v___x_3499_; 
v___x_3498_ = 37;
v___x_3499_ = lean_uint32_dec_eq(v___x_3491_, v___x_3498_);
if (v___x_3499_ == 0)
{
uint32_t v___x_3500_; uint8_t v___x_3501_; 
v___x_3500_ = 38;
v___x_3501_ = lean_uint32_dec_eq(v___x_3491_, v___x_3500_);
if (v___x_3501_ == 0)
{
uint32_t v___x_3502_; uint8_t v___x_3503_; 
v___x_3502_ = 39;
v___x_3503_ = lean_uint32_dec_eq(v___x_3491_, v___x_3502_);
if (v___x_3503_ == 0)
{
uint32_t v___x_3504_; uint8_t v___x_3505_; 
v___x_3504_ = 42;
v___x_3505_ = lean_uint32_dec_eq(v___x_3491_, v___x_3504_);
if (v___x_3505_ == 0)
{
uint32_t v___x_3506_; uint8_t v___x_3507_; 
v___x_3506_ = 43;
v___x_3507_ = lean_uint32_dec_eq(v___x_3491_, v___x_3506_);
if (v___x_3507_ == 0)
{
uint32_t v___x_3508_; uint8_t v___x_3509_; 
v___x_3508_ = 45;
v___x_3509_ = lean_uint32_dec_eq(v___x_3491_, v___x_3508_);
if (v___x_3509_ == 0)
{
uint32_t v___x_3510_; uint8_t v___x_3511_; 
v___x_3510_ = 46;
v___x_3511_ = lean_uint32_dec_eq(v___x_3491_, v___x_3510_);
if (v___x_3511_ == 0)
{
uint32_t v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = 94;
v___x_3513_ = lean_uint32_dec_eq(v___x_3491_, v___x_3512_);
if (v___x_3513_ == 0)
{
uint32_t v___x_3514_; uint8_t v___x_3515_; 
v___x_3514_ = 95;
v___x_3515_ = lean_uint32_dec_eq(v___x_3491_, v___x_3514_);
if (v___x_3515_ == 0)
{
uint32_t v___x_3516_; uint8_t v___x_3517_; 
v___x_3516_ = 96;
v___x_3517_ = lean_uint32_dec_eq(v___x_3491_, v___x_3516_);
if (v___x_3517_ == 0)
{
uint32_t v___x_3518_; uint8_t v___x_3519_; 
v___x_3518_ = 124;
v___x_3519_ = lean_uint32_dec_eq(v___x_3491_, v___x_3518_);
if (v___x_3519_ == 0)
{
uint32_t v___x_3520_; uint8_t v___x_3521_; 
v___x_3520_ = 126;
v___x_3521_ = lean_uint32_dec_eq(v___x_3491_, v___x_3520_);
if (v___x_3521_ == 0)
{
uint32_t v___x_3522_; uint8_t v___x_3523_; 
v___x_3522_ = 48;
v___x_3523_ = lean_uint32_dec_le(v___x_3522_, v___x_3491_);
if (v___x_3523_ == 0)
{
v___y_3465_ = v___y_3478_;
v___y_3466_ = v___y_3477_;
v___y_3467_ = v___x_3491_;
v___y_3468_ = v___y_3479_;
v___y_3469_ = v___x_3485_;
v___y_3470_ = v___y_3481_;
v___y_3471_ = v___y_3482_;
goto v___jp_3464_;
}
else
{
uint32_t v___x_3524_; uint8_t v___x_3525_; 
v___x_3524_ = 57;
v___x_3525_ = lean_uint32_dec_le(v___x_3491_, v___x_3524_);
if (v___x_3525_ == 0)
{
v___y_3465_ = v___y_3478_;
v___y_3466_ = v___y_3477_;
v___y_3467_ = v___x_3491_;
v___y_3468_ = v___y_3479_;
v___y_3469_ = v___x_3485_;
v___y_3470_ = v___y_3481_;
v___y_3471_ = v___y_3482_;
goto v___jp_3464_;
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
else
{
lean_dec_ref(v___x_3485_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3478_);
lean_dec_ref(v_mk_3218_);
v_pos_3221_ = v___y_3479_;
goto v___jp_3220_;
}
}
}
}
v___jp_3526_:
{
uint8_t v___x_3535_; 
v___x_3535_ = lean_nat_dec_le(v___y_3533_, v___y_3529_);
if (v___x_3535_ == 0)
{
v___y_3477_ = v___y_3528_;
v___y_3478_ = v___y_3527_;
v___y_3479_ = v___y_3530_;
v___y_3480_ = v___y_3531_;
v___y_3481_ = v___y_3533_;
v___y_3482_ = v___y_3532_;
v_lower_3483_ = v___y_3534_;
v_upper_3484_ = v___y_3529_;
goto v___jp_3476_;
}
else
{
lean_dec(v___y_3529_);
lean_inc(v___y_3533_);
v___y_3477_ = v___y_3528_;
v___y_3478_ = v___y_3527_;
v___y_3479_ = v___y_3530_;
v___y_3480_ = v___y_3531_;
v___y_3481_ = v___y_3533_;
v___y_3482_ = v___y_3532_;
v_lower_3483_ = v___y_3534_;
v_upper_3484_ = v___y_3533_;
goto v___jp_3476_;
}
}
v___jp_3536_:
{
uint8_t v___x_3544_; 
v___x_3544_ = lean_nat_dec_eq(v___y_3543_, v___y_3541_);
if (v___x_3544_ == 0)
{
lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; uint8_t v___x_3548_; 
lean_dec_ref(v___y_3539_);
lean_inc(v___y_3543_);
lean_inc_ref(v___y_3538_);
v___x_3545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3545_, 0, v___y_3538_);
lean_ctor_set(v___x_3545_, 1, v___y_3543_);
v___x_3546_ = lean_unsigned_to_nat(0u);
v___x_3547_ = lean_byte_array_size(v___y_3538_);
v___x_3548_ = lean_nat_dec_le(v___y_3541_, v___x_3546_);
if (v___x_3548_ == 0)
{
v___y_3527_ = v___y_3538_;
v___y_3528_ = v___y_3537_;
v___y_3529_ = v___x_3547_;
v___y_3530_ = v___x_3545_;
v___y_3531_ = v___y_3540_;
v___y_3532_ = v___y_3542_;
v___y_3533_ = v___y_3543_;
v___y_3534_ = v___y_3541_;
goto v___jp_3526_;
}
else
{
lean_dec(v___y_3541_);
v___y_3527_ = v___y_3538_;
v___y_3528_ = v___y_3537_;
v___y_3529_ = v___x_3547_;
v___y_3530_ = v___x_3545_;
v___y_3531_ = v___y_3540_;
v___y_3532_ = v___y_3542_;
v___y_3533_ = v___y_3543_;
v___y_3534_ = v___x_3546_;
goto v___jp_3526_;
}
}
else
{
lean_object* v___x_3549_; lean_object* v___x_3550_; 
lean_dec(v___y_3543_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3538_);
lean_dec_ref(v_mk_3218_);
v___x_3549_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3550_, 0, v___y_3539_);
lean_ctor_set(v___x_3550_, 1, v___x_3549_);
return v___x_3550_;
}
}
v___jp_3551_:
{
lean_object* v___x_3560_; uint8_t v___x_3561_; 
v___x_3560_ = lean_byte_array_size(v___y_3552_);
v___x_3561_ = lean_nat_dec_le(v___x_3560_, v___y_3559_);
if (v___x_3561_ == 0)
{
lean_dec(v___y_3554_);
v___y_3537_ = v___y_3553_;
v___y_3538_ = v___y_3552_;
v___y_3539_ = v___y_3556_;
v___y_3540_ = v___y_3555_;
v___y_3541_ = v___y_3557_;
v___y_3542_ = v___y_3558_;
v___y_3543_ = v___y_3559_;
goto v___jp_3536_;
}
else
{
uint8_t v___x_3562_; 
v___x_3562_ = lean_nat_dec_lt(v___y_3559_, v___y_3554_);
lean_dec(v___y_3554_);
if (v___x_3562_ == 0)
{
v___y_3537_ = v___y_3553_;
v___y_3538_ = v___y_3552_;
v___y_3539_ = v___y_3556_;
v___y_3540_ = v___y_3555_;
v___y_3541_ = v___y_3557_;
v___y_3542_ = v___y_3558_;
v___y_3543_ = v___y_3559_;
goto v___jp_3536_;
}
else
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; 
lean_dec(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec_ref(v_mk_3218_);
v___x_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3563_, 0, v___y_3552_);
lean_ctor_set(v___x_3563_, 1, v___y_3559_);
v___x_3564_ = lean_box(0);
v___x_3565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3565_, 0, v___x_3563_);
lean_ctor_set(v___x_3565_, 1, v___x_3564_);
return v___x_3565_;
}
}
}
v___jp_3566_:
{
uint8_t v___x_3576_; 
v___x_3576_ = lean_nat_dec_le(v___y_3573_, v___y_3575_);
if (v___x_3576_ == 0)
{
lean_dec(v___y_3575_);
lean_inc(v___y_3573_);
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3567_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___y_3572_;
v___y_3556_ = v___y_3571_;
v___y_3557_ = v___y_3573_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___y_3573_;
goto v___jp_3551_;
}
else
{
lean_object* v___x_3577_; uint8_t v___x_3578_; 
v___x_3577_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3578_ = lean_nat_dec_lt(v___y_3575_, v___x_3577_);
if (v___x_3578_ == 0)
{
lean_dec(v___y_3575_);
lean_inc(v___y_3573_);
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3567_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___y_3572_;
v___y_3556_ = v___y_3571_;
v___y_3557_ = v___y_3573_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___y_3573_;
goto v___jp_3551_;
}
else
{
size_t v___x_3579_; size_t v___x_3580_; size_t v___x_3581_; lean_object* v___x_3582_; 
v___x_3579_ = lean_usize_of_nat(v___y_3573_);
v___x_3580_ = lean_usize_of_nat(v___y_3575_);
lean_dec(v___y_3575_);
lean_inc_ref(v___y_3570_);
v___x_3581_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3570_, v___y_3568_, v___x_3579_, v___x_3580_);
v___x_3582_ = lean_usize_to_nat(v___x_3581_);
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3567_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___y_3572_;
v___y_3556_ = v___y_3571_;
v___y_3557_ = v___y_3573_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___x_3582_;
goto v___jp_3551_;
}
}
}
v___jp_3583_:
{
lean_object* v_maxHeaderNameLength_3585_; lean_object* v_maxHeaderValueLength_3586_; lean_object* v_maxSpaceSequence_3587_; lean_object* v_array_3588_; lean_object* v_idx_3589_; lean_object* v___x_3590_; lean_object* v_stop_3591_; lean_object* v___x_3592_; uint8_t v___x_3593_; 
v_maxHeaderNameLength_3585_ = lean_ctor_get(v_limits_3217_, 8);
v_maxHeaderValueLength_3586_ = lean_ctor_get(v_limits_3217_, 9);
v_maxSpaceSequence_3587_ = lean_ctor_get(v_limits_3217_, 10);
v_array_3588_ = lean_ctor_get(v_pos_3584_, 0);
lean_inc_ref(v_array_3588_);
v_idx_3589_ = lean_ctor_get(v_pos_3584_, 1);
lean_inc(v_idx_3589_);
v___x_3590_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3591_ = lean_nat_add(v_idx_3589_, v_maxHeaderNameLength_3585_);
v___x_3592_ = lean_byte_array_size(v_array_3588_);
v___x_3593_ = lean_nat_dec_le(v_stop_3591_, v___x_3592_);
if (v___x_3593_ == 0)
{
v___y_3567_ = v_maxHeaderValueLength_3586_;
v___y_3568_ = v_array_3588_;
v___y_3569_ = v_stop_3591_;
v___y_3570_ = v___x_3590_;
v___y_3571_ = v_pos_3584_;
v___y_3572_ = v_maxHeaderNameLength_3585_;
v___y_3573_ = v_idx_3589_;
v___y_3574_ = v_maxSpaceSequence_3587_;
v___y_3575_ = v___x_3592_;
goto v___jp_3566_;
}
else
{
lean_inc(v_stop_3591_);
v___y_3567_ = v_maxHeaderValueLength_3586_;
v___y_3568_ = v_array_3588_;
v___y_3569_ = v_stop_3591_;
v___y_3570_ = v___x_3590_;
v___y_3571_ = v_pos_3584_;
v___y_3572_ = v_maxHeaderNameLength_3585_;
v___y_3573_ = v_idx_3589_;
v___y_3574_ = v_maxSpaceSequence_3587_;
v___y_3575_ = v_stop_3591_;
goto v___jp_3566_;
}
}
v___jp_3594_:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
v___x_3596_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3597_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3596_, v_pos_3595_);
if (lean_obj_tag(v___x_3597_) == 0)
{
lean_object* v_pos_3598_; lean_object* v___x_3600_; uint8_t v_isShared_3601_; uint8_t v_isSharedCheck_3606_; 
v_pos_3598_ = lean_ctor_get(v___x_3597_, 0);
v_isSharedCheck_3606_ = !lean_is_exclusive(v___x_3597_);
if (v_isSharedCheck_3606_ == 0)
{
lean_object* v_unused_3607_; 
v_unused_3607_ = lean_ctor_get(v___x_3597_, 1);
lean_dec(v_unused_3607_);
v___x_3600_ = v___x_3597_;
v_isShared_3601_ = v_isSharedCheck_3606_;
goto v_resetjp_3599_;
}
else
{
lean_inc(v_pos_3598_);
lean_dec(v___x_3597_);
v___x_3600_ = lean_box(0);
v_isShared_3601_ = v_isSharedCheck_3606_;
goto v_resetjp_3599_;
}
v_resetjp_3599_:
{
lean_object* v___x_3602_; lean_object* v___x_3604_; 
v___x_3602_ = lean_box(0);
if (v_isShared_3601_ == 0)
{
lean_ctor_set(v___x_3600_, 1, v___x_3602_);
v___x_3604_ = v___x_3600_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v_pos_3598_);
lean_ctor_set(v_reuseFailAlloc_3605_, 1, v___x_3602_);
v___x_3604_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
return v___x_3604_;
}
}
}
else
{
lean_object* v_pos_3608_; lean_object* v_err_3609_; lean_object* v___x_3611_; uint8_t v_isShared_3612_; uint8_t v_isSharedCheck_3616_; 
v_pos_3608_ = lean_ctor_get(v___x_3597_, 0);
v_err_3609_ = lean_ctor_get(v___x_3597_, 1);
v_isSharedCheck_3616_ = !lean_is_exclusive(v___x_3597_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3611_ = v___x_3597_;
v_isShared_3612_ = v_isSharedCheck_3616_;
goto v_resetjp_3610_;
}
else
{
lean_inc(v_err_3609_);
lean_inc(v_pos_3608_);
lean_dec(v___x_3597_);
v___x_3611_ = lean_box(0);
v_isShared_3612_ = v_isSharedCheck_3616_;
goto v_resetjp_3610_;
}
v_resetjp_3610_:
{
lean_object* v___x_3614_; 
if (v_isShared_3612_ == 0)
{
v___x_3614_ = v___x_3611_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v_pos_3608_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v_err_3609_);
v___x_3614_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
return v___x_3614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object* v_00_u03b2_3626_, lean_object* v_limits_3627_, lean_object* v_mk_3628_, lean_object* v_a_3629_){
_start:
{
lean_object* v_res_3630_; 
v_res_3630_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(v_00_u03b2_3626_, v_limits_3627_, v_mk_3628_, v_a_3629_);
lean_dec_ref(v_limits_3627_);
return v_res_3630_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object* v_a_3631_, size_t v_i_3632_, size_t v_stop_3633_){
_start:
{
uint8_t v___x_3638_; 
v___x_3638_ = lean_usize_dec_lt(v_i_3632_, v_stop_3633_);
if (v___x_3638_ == 0)
{
return v_i_3632_;
}
else
{
uint8_t v___x_3639_; uint32_t v___x_3640_; uint32_t v___x_3641_; uint8_t v___x_3642_; 
v___x_3639_ = lean_byte_array_uget(v_a_3631_, v_i_3632_);
v___x_3640_ = lean_uint8_to_uint32(v___x_3639_);
v___x_3641_ = 32;
v___x_3642_ = lean_uint32_dec_eq(v___x_3640_, v___x_3641_);
if (v___x_3642_ == 0)
{
uint32_t v___x_3643_; uint8_t v___x_3644_; 
v___x_3643_ = 9;
v___x_3644_ = lean_uint32_dec_eq(v___x_3640_, v___x_3643_);
if (v___x_3644_ == 0)
{
return v_i_3632_;
}
else
{
goto v___jp_3634_;
}
}
else
{
goto v___jp_3634_;
}
}
v___jp_3634_:
{
size_t v___x_3635_; size_t v___x_3636_; 
v___x_3635_ = ((size_t)1ULL);
v___x_3636_ = lean_usize_add(v_i_3632_, v___x_3635_);
v_i_3632_ = v___x_3636_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object* v_a_3645_, lean_object* v_i_3646_, lean_object* v_stop_3647_){
_start:
{
size_t v_i_boxed_3648_; size_t v_stop_boxed_3649_; size_t v_res_3650_; lean_object* v_r_3651_; 
v_i_boxed_3648_ = lean_unbox_usize(v_i_3646_);
lean_dec(v_i_3646_);
v_stop_boxed_3649_ = lean_unbox_usize(v_stop_3647_);
lean_dec(v_stop_3647_);
v_res_3650_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_3645_, v_i_boxed_3648_, v_stop_boxed_3649_);
lean_dec_ref(v_a_3645_);
v_r_3651_ = lean_box_usize(v_res_3650_);
return v_r_3651_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object* v_s_3652_, lean_object* v_pos_3653_){
_start:
{
lean_object* v_str_3654_; lean_object* v_startInclusive_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; uint8_t v_decide_3659_; 
v_str_3654_ = lean_ctor_get(v_s_3652_, 0);
v_startInclusive_3655_ = lean_ctor_get(v_s_3652_, 1);
v___x_3656_ = lean_nat_add(v_startInclusive_3655_, v_pos_3653_);
v___x_3657_ = lean_nat_sub(v___x_3656_, v_startInclusive_3655_);
v___x_3658_ = lean_unsigned_to_nat(0u);
v_decide_3659_ = lean_nat_dec_eq(v___x_3657_, v___x_3658_);
if (v_decide_3659_ == 0)
{
lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3668_; uint32_t v___x_3669_; uint32_t v___x_3670_; uint8_t v___x_3671_; 
lean_inc(v_startInclusive_3655_);
lean_inc_ref(v_str_3654_);
v___x_3660_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3660_, 0, v_str_3654_);
lean_ctor_set(v___x_3660_, 1, v_startInclusive_3655_);
lean_ctor_set(v___x_3660_, 2, v___x_3656_);
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = lean_nat_sub(v___x_3657_, v___x_3661_);
lean_dec(v___x_3657_);
v___x_3663_ = l_String_Slice_posLE(v___x_3660_, v___x_3662_);
lean_dec_ref_known(v___x_3660_, 3);
v___x_3668_ = lean_nat_add(v_startInclusive_3655_, v___x_3663_);
v___x_3669_ = lean_string_utf8_get_fast(v_str_3654_, v___x_3668_);
lean_dec(v___x_3668_);
v___x_3670_ = 32;
v___x_3671_ = lean_uint32_dec_eq(v___x_3669_, v___x_3670_);
if (v___x_3671_ == 0)
{
uint32_t v___x_3672_; uint8_t v___x_3673_; 
v___x_3672_ = 9;
v___x_3673_ = lean_uint32_dec_eq(v___x_3669_, v___x_3672_);
if (v___x_3673_ == 0)
{
uint32_t v___x_3674_; uint8_t v___x_3675_; 
v___x_3674_ = 13;
v___x_3675_ = lean_uint32_dec_eq(v___x_3669_, v___x_3674_);
if (v___x_3675_ == 0)
{
uint32_t v___x_3676_; uint8_t v___x_3677_; 
v___x_3676_ = 10;
v___x_3677_ = lean_uint32_dec_eq(v___x_3669_, v___x_3676_);
if (v___x_3677_ == 0)
{
lean_dec(v___x_3663_);
return v_pos_3653_;
}
else
{
goto v___jp_3664_;
}
}
else
{
goto v___jp_3664_;
}
}
else
{
goto v___jp_3664_;
}
}
else
{
goto v___jp_3664_;
}
v___jp_3664_:
{
lean_object* v___x_3665_; uint8_t v___x_3666_; 
v___x_3665_ = lean_nat_add(v___x_3663_, v___x_3661_);
v___x_3666_ = lean_nat_dec_le(v___x_3665_, v_pos_3653_);
lean_dec(v___x_3665_);
if (v___x_3666_ == 0)
{
lean_dec(v___x_3663_);
return v_pos_3653_;
}
else
{
lean_dec(v_pos_3653_);
v_pos_3653_ = v___x_3663_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3657_);
lean_dec(v___x_3656_);
return v_pos_3653_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object* v_s_3678_, lean_object* v_pos_3679_){
_start:
{
lean_object* v_res_3680_; 
v_res_3680_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v_s_3678_, v_pos_3679_);
lean_dec_ref(v_s_3678_);
return v_res_3680_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object* v_a_3681_, size_t v_i_3682_, size_t v_stop_3683_){
_start:
{
uint8_t v___x_3688_; 
v___x_3688_ = lean_usize_dec_lt(v_i_3682_, v_stop_3683_);
if (v___x_3688_ == 0)
{
return v_i_3682_;
}
else
{
uint8_t v___x_3689_; uint32_t v___x_3690_; uint32_t v___x_3698_; uint8_t v___x_3699_; 
v___x_3689_ = lean_byte_array_uget(v_a_3681_, v_i_3682_);
v___x_3690_ = lean_uint8_to_uint32(v___x_3689_);
v___x_3698_ = 33;
v___x_3699_ = lean_uint32_dec_le(v___x_3698_, v___x_3690_);
if (v___x_3699_ == 0)
{
goto v___jp_3691_;
}
else
{
uint32_t v___x_3700_; uint8_t v___x_3701_; 
v___x_3700_ = 126;
v___x_3701_ = lean_uint32_dec_le(v___x_3690_, v___x_3700_);
if (v___x_3701_ == 0)
{
goto v___jp_3691_;
}
else
{
goto v___jp_3684_;
}
}
v___jp_3691_:
{
uint32_t v___x_3692_; uint8_t v___x_3693_; 
v___x_3692_ = 128;
v___x_3693_ = lean_uint32_dec_le(v___x_3692_, v___x_3690_);
if (v___x_3693_ == 0)
{
uint32_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3694_ = 32;
v___x_3695_ = lean_uint32_dec_eq(v___x_3690_, v___x_3694_);
if (v___x_3695_ == 0)
{
uint32_t v___x_3696_; uint8_t v___x_3697_; 
v___x_3696_ = 9;
v___x_3697_ = lean_uint32_dec_eq(v___x_3690_, v___x_3696_);
if (v___x_3697_ == 0)
{
return v_i_3682_;
}
else
{
goto v___jp_3684_;
}
}
else
{
goto v___jp_3684_;
}
}
else
{
goto v___jp_3684_;
}
}
}
v___jp_3684_:
{
size_t v___x_3685_; size_t v___x_3686_; 
v___x_3685_ = ((size_t)1ULL);
v___x_3686_ = lean_usize_add(v_i_3682_, v___x_3685_);
v_i_3682_ = v___x_3686_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object* v_a_3702_, lean_object* v_i_3703_, lean_object* v_stop_3704_){
_start:
{
size_t v_i_boxed_3705_; size_t v_stop_boxed_3706_; size_t v_res_3707_; lean_object* v_r_3708_; 
v_i_boxed_3705_ = lean_unbox_usize(v_i_3703_);
lean_dec(v_i_3703_);
v_stop_boxed_3706_ = lean_unbox_usize(v_stop_3704_);
lean_dec(v_stop_3704_);
v_res_3707_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_3702_, v_i_boxed_3705_, v_stop_boxed_3706_);
lean_dec_ref(v_a_3702_);
v_r_3708_ = lean_box_usize(v_res_3707_);
return v_r_3708_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object* v_limits_3710_, lean_object* v_a_3711_){
_start:
{
lean_object* v_pos_3713_; lean_object* v_pos_3717_; lean_object* v_pos_3721_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v_pos_3727_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3811_; lean_object* v___y_3812_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v_lower_3841_; lean_object* v_upper_3842_; lean_object* v___y_3848_; lean_object* v___y_3849_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3892_; lean_object* v___y_3893_; lean_object* v___y_3894_; lean_object* v_array_3895_; lean_object* v_idx_3896_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3916_; lean_object* v___y_3917_; lean_object* v___y_3918_; lean_object* v___y_3919_; lean_object* v___y_3920_; lean_object* v___y_3921_; lean_object* v___y_3922_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v___y_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3945_; lean_object* v___y_3946_; lean_object* v___y_3947_; lean_object* v___y_3948_; lean_object* v_array_3949_; lean_object* v_idx_3950_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; uint32_t v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3971_; lean_object* v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v___y_3980_; uint32_t v___y_3981_; lean_object* v___y_3982_; lean_object* v___y_3983_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v___y_3991_; lean_object* v___y_3992_; lean_object* v___y_3993_; lean_object* v___y_3994_; lean_object* v_lower_3995_; lean_object* v_upper_3996_; lean_object* v___y_4039_; lean_object* v___y_4040_; lean_object* v___y_4041_; lean_object* v___y_4042_; lean_object* v___y_4043_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4049_; lean_object* v___y_4050_; lean_object* v___y_4051_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4055_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___y_4071_; lean_object* v___y_4079_; lean_object* v___y_4080_; lean_object* v___y_4081_; lean_object* v___y_4082_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v_pos_4095_; lean_object* v_pos_4105_; lean_object* v_array_4127_; lean_object* v_idx_4128_; lean_object* v___x_4129_; uint8_t v___x_4130_; 
v_array_4127_ = lean_ctor_get(v_a_3711_, 0);
v_idx_4128_ = lean_ctor_get(v_a_3711_, 1);
v___x_4129_ = lean_byte_array_size(v_array_4127_);
v___x_4130_ = lean_nat_dec_lt(v_idx_4128_, v___x_4129_);
if (v___x_4130_ == 0)
{
v_pos_4095_ = v_a_3711_;
goto v___jp_4094_;
}
else
{
uint8_t v___x_4131_; uint8_t v___x_4132_; uint8_t v___x_4133_; 
v___x_4131_ = lean_byte_array_fget(v_array_4127_, v_idx_4128_);
v___x_4132_ = 13;
v___x_4133_ = lean_uint8_dec_eq(v___x_4131_, v___x_4132_);
if (v___x_4133_ == 0)
{
uint8_t v___x_4134_; uint8_t v___x_4135_; 
v___x_4134_ = 10;
v___x_4135_ = lean_uint8_dec_eq(v___x_4131_, v___x_4134_);
if (v___x_4135_ == 0)
{
v_pos_4095_ = v_a_3711_;
goto v___jp_4094_;
}
else
{
v_pos_4105_ = v_a_3711_;
goto v___jp_4104_;
}
}
else
{
v_pos_4105_ = v_a_3711_;
goto v___jp_4104_;
}
}
v___jp_3712_:
{
lean_object* v___x_3714_; lean_object* v___x_3715_; 
v___x_3714_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3715_, 0, v_pos_3713_);
lean_ctor_set(v___x_3715_, 1, v___x_3714_);
return v___x_3715_;
}
v___jp_3716_:
{
lean_object* v___x_3718_; lean_object* v___x_3719_; 
v___x_3718_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3719_, 0, v_pos_3717_);
lean_ctor_set(v___x_3719_, 1, v___x_3718_);
return v___x_3719_;
}
v___jp_3720_:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3723_, 0, v_pos_3721_);
lean_ctor_set(v___x_3723_, 1, v___x_3722_);
return v___x_3723_;
}
v___jp_3724_:
{
lean_object* v___x_3728_; lean_object* v___x_3729_; 
lean_inc_ref(v___y_3725_);
v___x_3728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3728_, 0, v___y_3725_);
v___x_3729_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3710_, v___x_3728_, v_pos_3727_);
lean_dec_ref_known(v___x_3728_, 1);
if (lean_obj_tag(v___x_3729_) == 0)
{
lean_object* v_pos_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; 
v_pos_3730_ = lean_ctor_get(v___x_3729_, 0);
lean_inc(v_pos_3730_);
lean_dec_ref_known(v___x_3729_, 2);
v___x_3731_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3732_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3731_, v_pos_3730_);
if (lean_obj_tag(v___x_3732_) == 0)
{
lean_object* v_pos_3733_; lean_object* v___x_3735_; uint8_t v_isShared_3736_; uint8_t v_isSharedCheck_3776_; 
v_pos_3733_ = lean_ctor_get(v___x_3732_, 0);
v_isSharedCheck_3776_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3776_ == 0)
{
lean_object* v_unused_3777_; 
v_unused_3777_ = lean_ctor_get(v___x_3732_, 1);
lean_dec(v_unused_3777_);
v___x_3735_ = v___x_3732_;
v_isShared_3736_ = v_isSharedCheck_3776_;
goto v_resetjp_3734_;
}
else
{
lean_inc(v_pos_3733_);
lean_dec(v___x_3732_);
v___x_3735_ = lean_box(0);
v_isShared_3736_ = v_isSharedCheck_3776_;
goto v_resetjp_3734_;
}
v_resetjp_3734_:
{
lean_object* v_byteArray_3737_; lean_object* v_start_3738_; lean_object* v_stop_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3775_; 
v_byteArray_3737_ = lean_ctor_get(v___y_3726_, 0);
v_start_3738_ = lean_ctor_get(v___y_3726_, 1);
v_stop_3739_ = lean_ctor_get(v___y_3726_, 2);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___y_3726_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3741_ = v___y_3726_;
v_isShared_3742_ = v_isSharedCheck_3775_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_stop_3739_);
lean_inc(v_start_3738_);
lean_inc(v_byteArray_3737_);
lean_dec(v___y_3726_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3775_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
lean_object* v___x_3743_; uint8_t v___x_3744_; 
v___x_3743_ = l_ByteArray_extract(v_byteArray_3737_, v_start_3738_, v_stop_3739_);
lean_dec(v_stop_3739_);
lean_dec(v_start_3738_);
v___x_3744_ = lean_string_validate_utf8(v___x_3743_);
if (v___x_3744_ == 0)
{
lean_object* v___x_3745_; lean_object* v___x_3747_; 
lean_dec_ref(v___x_3743_);
lean_del_object(v___x_3741_);
lean_dec_ref(v_byteArray_3737_);
lean_dec_ref(v___y_3725_);
v___x_3745_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3736_ == 0)
{
lean_ctor_set_tag(v___x_3735_, 1);
lean_ctor_set(v___x_3735_, 1, v___x_3745_);
v___x_3747_ = v___x_3735_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v_pos_3733_);
lean_ctor_set(v_reuseFailAlloc_3748_, 1, v___x_3745_);
v___x_3747_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
return v___x_3747_;
}
}
else
{
lean_object* v_start_3749_; lean_object* v_stop_3750_; lean_object* v___x_3752_; uint8_t v_isShared_3753_; uint8_t v_isSharedCheck_3773_; 
v_start_3749_ = lean_ctor_get(v___y_3725_, 1);
v_stop_3750_ = lean_ctor_get(v___y_3725_, 2);
v_isSharedCheck_3773_ = !lean_is_exclusive(v___y_3725_);
if (v_isSharedCheck_3773_ == 0)
{
lean_object* v_unused_3774_; 
v_unused_3774_ = lean_ctor_get(v___y_3725_, 0);
lean_dec(v_unused_3774_);
v___x_3752_ = v___y_3725_;
v_isShared_3753_ = v_isSharedCheck_3773_;
goto v_resetjp_3751_;
}
else
{
lean_inc(v_stop_3750_);
lean_inc(v_start_3749_);
lean_dec(v___y_3725_);
v___x_3752_ = lean_box(0);
v_isShared_3753_ = v_isSharedCheck_3773_;
goto v_resetjp_3751_;
}
v_resetjp_3751_:
{
lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3761_; 
v___x_3754_ = lean_string_from_utf8_unchecked(v___x_3743_);
v___x_3755_ = l_ByteArray_extract(v_byteArray_3737_, v_start_3749_, v_stop_3750_);
lean_dec(v_stop_3750_);
lean_dec(v_start_3749_);
lean_dec_ref(v_byteArray_3737_);
v___x_3756_ = lean_unsigned_to_nat(0u);
v___x_3757_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_3758_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_3755_, v___x_3756_, v___x_3757_);
lean_dec_ref(v___x_3755_);
v___x_3759_ = lean_string_utf8_byte_size(v___x_3758_);
lean_inc_ref(v___x_3758_);
if (v_isShared_3753_ == 0)
{
lean_ctor_set(v___x_3752_, 2, v___x_3759_);
lean_ctor_set(v___x_3752_, 1, v___x_3756_);
lean_ctor_set(v___x_3752_, 0, v___x_3758_);
v___x_3761_ = v___x_3752_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v___x_3758_);
lean_ctor_set(v_reuseFailAlloc_3772_, 1, v___x_3756_);
lean_ctor_set(v_reuseFailAlloc_3772_, 2, v___x_3759_);
v___x_3761_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3760_;
}
v_reusejp_3760_:
{
lean_object* v___x_3762_; lean_object* v___x_3764_; 
v___x_3762_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_3761_, v___x_3759_);
lean_dec_ref(v___x_3761_);
if (v_isShared_3742_ == 0)
{
lean_ctor_set(v___x_3741_, 2, v___x_3762_);
lean_ctor_set(v___x_3741_, 1, v___x_3756_);
lean_ctor_set(v___x_3741_, 0, v___x_3758_);
v___x_3764_ = v___x_3741_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v___x_3758_);
lean_ctor_set(v_reuseFailAlloc_3771_, 1, v___x_3756_);
lean_ctor_set(v_reuseFailAlloc_3771_, 2, v___x_3762_);
v___x_3764_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3769_; 
v___x_3765_ = l_String_Slice_toString(v___x_3764_);
lean_dec_ref(v___x_3764_);
v___x_3766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3754_);
lean_ctor_set(v___x_3766_, 1, v___x_3765_);
v___x_3767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3766_);
if (v_isShared_3736_ == 0)
{
lean_ctor_set(v___x_3735_, 1, v___x_3767_);
v___x_3769_ = v___x_3735_;
goto v_reusejp_3768_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v_pos_3733_);
lean_ctor_set(v_reuseFailAlloc_3770_, 1, v___x_3767_);
v___x_3769_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3768_;
}
v_reusejp_3768_:
{
return v___x_3769_;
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
lean_object* v_pos_3778_; lean_object* v_err_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3786_; 
lean_dec_ref(v___y_3726_);
lean_dec_ref(v___y_3725_);
v_pos_3778_ = lean_ctor_get(v___x_3732_, 0);
v_err_3779_ = lean_ctor_get(v___x_3732_, 1);
v_isSharedCheck_3786_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3786_ == 0)
{
v___x_3781_ = v___x_3732_;
v_isShared_3782_ = v_isSharedCheck_3786_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_err_3779_);
lean_inc(v_pos_3778_);
lean_dec(v___x_3732_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3786_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
lean_object* v___x_3784_; 
if (v_isShared_3782_ == 0)
{
v___x_3784_ = v___x_3781_;
goto v_reusejp_3783_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v_pos_3778_);
lean_ctor_set(v_reuseFailAlloc_3785_, 1, v_err_3779_);
v___x_3784_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3783_;
}
v_reusejp_3783_:
{
return v___x_3784_;
}
}
}
}
else
{
lean_object* v_pos_3787_; lean_object* v_err_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3795_; 
lean_dec_ref(v___y_3726_);
lean_dec_ref(v___y_3725_);
v_pos_3787_ = lean_ctor_get(v___x_3729_, 0);
v_err_3788_ = lean_ctor_get(v___x_3729_, 1);
v_isSharedCheck_3795_ = !lean_is_exclusive(v___x_3729_);
if (v_isSharedCheck_3795_ == 0)
{
v___x_3790_ = v___x_3729_;
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_err_3788_);
lean_inc(v_pos_3787_);
lean_dec(v___x_3729_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3793_; 
if (v_isShared_3791_ == 0)
{
v___x_3793_ = v___x_3790_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_pos_3787_);
lean_ctor_set(v_reuseFailAlloc_3794_, 1, v_err_3788_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
}
}
v___jp_3796_:
{
lean_object* v___x_3801_; lean_object* v___x_3802_; uint8_t v___x_3803_; 
lean_inc(v___y_3797_);
lean_inc_ref(v___y_3798_);
v___x_3801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3801_, 0, v___y_3798_);
lean_ctor_set(v___x_3801_, 1, v___y_3797_);
v___x_3802_ = lean_byte_array_size(v___y_3798_);
v___x_3803_ = lean_nat_dec_lt(v___y_3797_, v___x_3802_);
if (v___x_3803_ == 0)
{
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
v___y_3725_ = v___y_3799_;
v___y_3726_ = v___y_3800_;
v_pos_3727_ = v___x_3801_;
goto v___jp_3724_;
}
else
{
uint8_t v___x_3804_; uint32_t v___x_3805_; uint32_t v___x_3806_; uint8_t v___x_3807_; 
v___x_3804_ = lean_byte_array_fget(v___y_3798_, v___y_3797_);
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3798_);
v___x_3805_ = lean_uint8_to_uint32(v___x_3804_);
v___x_3806_ = 32;
v___x_3807_ = lean_uint32_dec_eq(v___x_3805_, v___x_3806_);
if (v___x_3807_ == 0)
{
uint32_t v___x_3808_; uint8_t v___x_3809_; 
v___x_3808_ = 9;
v___x_3809_ = lean_uint32_dec_eq(v___x_3805_, v___x_3808_);
if (v___x_3809_ == 0)
{
v___y_3725_ = v___y_3799_;
v___y_3726_ = v___y_3800_;
v_pos_3727_ = v___x_3801_;
goto v___jp_3724_;
}
else
{
lean_dec_ref(v___y_3800_);
lean_dec_ref(v___y_3799_);
v_pos_3721_ = v___x_3801_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___y_3800_);
lean_dec_ref(v___y_3799_);
v_pos_3721_ = v___x_3801_;
goto v___jp_3720_;
}
}
}
v___jp_3810_:
{
lean_object* v___x_3816_; uint8_t v___x_3817_; 
v___x_3816_ = lean_byte_array_size(v___y_3812_);
v___x_3817_ = lean_nat_dec_le(v___x_3816_, v___y_3815_);
if (v___x_3817_ == 0)
{
lean_dec(v___y_3811_);
v___y_3797_ = v___y_3815_;
v___y_3798_ = v___y_3812_;
v___y_3799_ = v___y_3813_;
v___y_3800_ = v___y_3814_;
goto v___jp_3796_;
}
else
{
uint8_t v___x_3818_; 
v___x_3818_ = lean_nat_dec_lt(v___y_3815_, v___y_3811_);
lean_dec(v___y_3811_);
if (v___x_3818_ == 0)
{
v___y_3797_ = v___y_3815_;
v___y_3798_ = v___y_3812_;
v___y_3799_ = v___y_3813_;
v___y_3800_ = v___y_3814_;
goto v___jp_3796_;
}
else
{
lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
lean_dec_ref(v___y_3814_);
lean_dec_ref(v___y_3813_);
v___x_3819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3819_, 0, v___y_3812_);
lean_ctor_set(v___x_3819_, 1, v___y_3815_);
v___x_3820_ = lean_box(0);
v___x_3821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3821_, 0, v___x_3819_);
lean_ctor_set(v___x_3821_, 1, v___x_3820_);
return v___x_3821_;
}
}
}
v___jp_3822_:
{
uint8_t v___x_3829_; 
v___x_3829_ = lean_nat_dec_le(v___y_3825_, v___y_3828_);
if (v___x_3829_ == 0)
{
lean_dec(v___y_3828_);
v___y_3811_ = v___y_3823_;
v___y_3812_ = v___y_3824_;
v___y_3813_ = v___y_3826_;
v___y_3814_ = v___y_3827_;
v___y_3815_ = v___y_3825_;
goto v___jp_3810_;
}
else
{
lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3830_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3831_ = lean_nat_dec_lt(v___y_3828_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_dec(v___y_3828_);
v___y_3811_ = v___y_3823_;
v___y_3812_ = v___y_3824_;
v___y_3813_ = v___y_3826_;
v___y_3814_ = v___y_3827_;
v___y_3815_ = v___y_3825_;
goto v___jp_3810_;
}
else
{
size_t v___x_3832_; size_t v___x_3833_; size_t v___x_3834_; lean_object* v___x_3835_; 
v___x_3832_ = lean_usize_of_nat(v___y_3825_);
lean_dec(v___y_3825_);
v___x_3833_ = lean_usize_of_nat(v___y_3828_);
lean_dec(v___y_3828_);
v___x_3834_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3824_, v___x_3832_, v___x_3833_);
v___x_3835_ = lean_usize_to_nat(v___x_3834_);
v___y_3811_ = v___y_3823_;
v___y_3812_ = v___y_3824_;
v___y_3813_ = v___y_3826_;
v___y_3814_ = v___y_3827_;
v___y_3815_ = v___x_3835_;
goto v___jp_3810_;
}
}
}
v___jp_3836_:
{
lean_object* v___x_3843_; lean_object* v_stop_3844_; lean_object* v___x_3845_; uint8_t v___x_3846_; 
lean_inc_ref(v___y_3838_);
v___x_3843_ = l_ByteArray_toByteSlice(v___y_3838_, v_lower_3841_, v_upper_3842_);
v_stop_3844_ = lean_nat_add(v___y_3839_, v___y_3837_);
v___x_3845_ = lean_byte_array_size(v___y_3838_);
v___x_3846_ = lean_nat_dec_le(v_stop_3844_, v___x_3845_);
if (v___x_3846_ == 0)
{
v___y_3823_ = v_stop_3844_;
v___y_3824_ = v___y_3838_;
v___y_3825_ = v___y_3839_;
v___y_3826_ = v___x_3843_;
v___y_3827_ = v___y_3840_;
v___y_3828_ = v___x_3845_;
goto v___jp_3822_;
}
else
{
lean_inc(v_stop_3844_);
v___y_3823_ = v_stop_3844_;
v___y_3824_ = v___y_3838_;
v___y_3825_ = v___y_3839_;
v___y_3826_ = v___x_3843_;
v___y_3827_ = v___y_3840_;
v___y_3828_ = v_stop_3844_;
goto v___jp_3822_;
}
}
v___jp_3847_:
{
uint8_t v___x_3854_; 
v___x_3854_ = lean_nat_dec_le(v___y_3851_, v___y_3848_);
if (v___x_3854_ == 0)
{
v___y_3837_ = v___y_3849_;
v___y_3838_ = v___y_3850_;
v___y_3839_ = v___y_3851_;
v___y_3840_ = v___y_3852_;
v_lower_3841_ = v___y_3853_;
v_upper_3842_ = v___y_3848_;
goto v___jp_3836_;
}
else
{
lean_dec(v___y_3848_);
lean_inc(v___y_3851_);
v___y_3837_ = v___y_3849_;
v___y_3838_ = v___y_3850_;
v___y_3839_ = v___y_3851_;
v___y_3840_ = v___y_3852_;
v_lower_3841_ = v___y_3853_;
v_upper_3842_ = v___y_3851_;
goto v___jp_3836_;
}
}
v___jp_3855_:
{
lean_object* v___x_3861_; lean_object* v___x_3862_; uint8_t v___x_3863_; 
v___x_3861_ = lean_unsigned_to_nat(0u);
v___x_3862_ = lean_byte_array_size(v___y_3858_);
v___x_3863_ = lean_nat_dec_le(v___y_3856_, v___x_3861_);
if (v___x_3863_ == 0)
{
v___y_3848_ = v___x_3862_;
v___y_3849_ = v___y_3857_;
v___y_3850_ = v___y_3858_;
v___y_3851_ = v___y_3859_;
v___y_3852_ = v___y_3860_;
v___y_3853_ = v___y_3856_;
goto v___jp_3847_;
}
else
{
lean_dec(v___y_3856_);
v___y_3848_ = v___x_3862_;
v___y_3849_ = v___y_3857_;
v___y_3850_ = v___y_3858_;
v___y_3851_ = v___y_3859_;
v___y_3852_ = v___y_3860_;
v___y_3853_ = v___x_3861_;
goto v___jp_3847_;
}
}
v___jp_3864_:
{
lean_object* v___x_3871_; uint8_t v___x_3872_; 
v___x_3871_ = lean_byte_array_size(v___y_3867_);
v___x_3872_ = lean_nat_dec_le(v___x_3871_, v___y_3870_);
if (v___x_3872_ == 0)
{
lean_dec(v___y_3868_);
v___y_3856_ = v___y_3865_;
v___y_3857_ = v___y_3866_;
v___y_3858_ = v___y_3867_;
v___y_3859_ = v___y_3870_;
v___y_3860_ = v___y_3869_;
goto v___jp_3855_;
}
else
{
uint8_t v___x_3873_; 
v___x_3873_ = lean_nat_dec_lt(v___y_3870_, v___y_3868_);
lean_dec(v___y_3868_);
if (v___x_3873_ == 0)
{
v___y_3856_ = v___y_3865_;
v___y_3857_ = v___y_3866_;
v___y_3858_ = v___y_3867_;
v___y_3859_ = v___y_3870_;
v___y_3860_ = v___y_3869_;
goto v___jp_3855_;
}
else
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; 
lean_dec_ref(v___y_3869_);
lean_dec(v___y_3865_);
v___x_3874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3874_, 0, v___y_3867_);
lean_ctor_set(v___x_3874_, 1, v___y_3870_);
v___x_3875_ = lean_box(0);
v___x_3876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3874_);
lean_ctor_set(v___x_3876_, 1, v___x_3875_);
return v___x_3876_;
}
}
}
v___jp_3877_:
{
uint8_t v___x_3884_; 
v___x_3884_ = lean_nat_dec_le(v___y_3878_, v___y_3883_);
if (v___x_3884_ == 0)
{
lean_dec(v___y_3883_);
lean_inc(v___y_3878_);
v___y_3865_ = v___y_3878_;
v___y_3866_ = v___y_3879_;
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___y_3878_;
goto v___jp_3864_;
}
else
{
lean_object* v___x_3885_; uint8_t v___x_3886_; 
v___x_3885_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3886_ = lean_nat_dec_lt(v___y_3883_, v___x_3885_);
if (v___x_3886_ == 0)
{
lean_dec(v___y_3883_);
lean_inc(v___y_3878_);
v___y_3865_ = v___y_3878_;
v___y_3866_ = v___y_3879_;
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___y_3878_;
goto v___jp_3864_;
}
else
{
size_t v___x_3887_; size_t v___x_3888_; size_t v___x_3889_; lean_object* v___x_3890_; 
v___x_3887_ = lean_usize_of_nat(v___y_3878_);
v___x_3888_ = lean_usize_of_nat(v___y_3883_);
lean_dec(v___y_3883_);
v___x_3889_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_3880_, v___x_3887_, v___x_3888_);
v___x_3890_ = lean_usize_to_nat(v___x_3889_);
v___y_3865_ = v___y_3878_;
v___y_3866_ = v___y_3879_;
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___x_3890_;
goto v___jp_3864_;
}
}
}
v___jp_3891_:
{
lean_object* v_stop_3897_; lean_object* v___x_3898_; uint8_t v___x_3899_; 
v_stop_3897_ = lean_nat_add(v_idx_3896_, v___y_3892_);
v___x_3898_ = lean_byte_array_size(v_array_3895_);
v___x_3899_ = lean_nat_dec_le(v_stop_3897_, v___x_3898_);
if (v___x_3899_ == 0)
{
v___y_3878_ = v_idx_3896_;
v___y_3879_ = v___y_3893_;
v___y_3880_ = v_array_3895_;
v___y_3881_ = v_stop_3897_;
v___y_3882_ = v___y_3894_;
v___y_3883_ = v___x_3898_;
goto v___jp_3877_;
}
else
{
lean_inc(v_stop_3897_);
v___y_3878_ = v_idx_3896_;
v___y_3879_ = v___y_3893_;
v___y_3880_ = v_array_3895_;
v___y_3881_ = v_stop_3897_;
v___y_3882_ = v___y_3894_;
v___y_3883_ = v_stop_3897_;
goto v___jp_3877_;
}
}
v___jp_3900_:
{
uint8_t v___x_3907_; 
v___x_3907_ = lean_nat_dec_lt(v___y_3904_, v___y_3903_);
lean_dec(v___y_3903_);
if (v___x_3907_ == 0)
{
v___y_3892_ = v___y_3901_;
v___y_3893_ = v___y_3902_;
v___y_3894_ = v___y_3905_;
v_array_3895_ = v___y_3906_;
v_idx_3896_ = v___y_3904_;
goto v___jp_3891_;
}
else
{
lean_object* v___x_3908_; uint8_t v___x_3909_; uint32_t v___x_3910_; uint32_t v___x_3911_; uint8_t v___x_3912_; 
lean_inc(v___y_3904_);
lean_inc_ref(v___y_3906_);
v___x_3908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3908_, 0, v___y_3906_);
lean_ctor_set(v___x_3908_, 1, v___y_3904_);
v___x_3909_ = lean_byte_array_fget(v___y_3906_, v___y_3904_);
v___x_3910_ = lean_uint8_to_uint32(v___x_3909_);
v___x_3911_ = 32;
v___x_3912_ = lean_uint32_dec_eq(v___x_3910_, v___x_3911_);
if (v___x_3912_ == 0)
{
uint32_t v___x_3913_; uint8_t v___x_3914_; 
v___x_3913_ = 9;
v___x_3914_ = lean_uint32_dec_eq(v___x_3910_, v___x_3913_);
if (v___x_3914_ == 0)
{
lean_dec_ref_known(v___x_3908_, 2);
v___y_3892_ = v___y_3901_;
v___y_3893_ = v___y_3902_;
v___y_3894_ = v___y_3905_;
v_array_3895_ = v___y_3906_;
v_idx_3896_ = v___y_3904_;
goto v___jp_3891_;
}
else
{
lean_dec_ref(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
v_pos_3717_ = v___x_3908_;
goto v___jp_3716_;
}
}
else
{
lean_dec_ref(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
v_pos_3717_ = v___x_3908_;
goto v___jp_3716_;
}
}
}
v___jp_3915_:
{
uint8_t v___x_3923_; 
v___x_3923_ = lean_nat_dec_le(v___y_3918_, v___y_3922_);
if (v___x_3923_ == 0)
{
lean_dec(v___y_3919_);
v___y_3901_ = v___y_3916_;
v___y_3902_ = v___y_3917_;
v___y_3903_ = v___y_3918_;
v___y_3904_ = v___y_3922_;
v___y_3905_ = v___y_3920_;
v___y_3906_ = v___y_3921_;
goto v___jp_3900_;
}
else
{
uint8_t v___x_3924_; 
v___x_3924_ = lean_nat_dec_lt(v___y_3922_, v___y_3919_);
lean_dec(v___y_3919_);
if (v___x_3924_ == 0)
{
v___y_3901_ = v___y_3916_;
v___y_3902_ = v___y_3917_;
v___y_3903_ = v___y_3918_;
v___y_3904_ = v___y_3922_;
v___y_3905_ = v___y_3920_;
v___y_3906_ = v___y_3921_;
goto v___jp_3900_;
}
else
{
lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; 
lean_dec_ref(v___y_3920_);
lean_dec(v___y_3918_);
v___x_3925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3925_, 0, v___y_3921_);
lean_ctor_set(v___x_3925_, 1, v___y_3922_);
v___x_3926_ = lean_box(0);
v___x_3927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3925_);
lean_ctor_set(v___x_3927_, 1, v___x_3926_);
return v___x_3927_;
}
}
}
v___jp_3928_:
{
uint8_t v___x_3937_; 
v___x_3937_ = lean_nat_dec_le(v___y_3932_, v___y_3936_);
if (v___x_3937_ == 0)
{
lean_dec(v___y_3936_);
v___y_3916_ = v___y_3929_;
v___y_3917_ = v___y_3930_;
v___y_3918_ = v___y_3931_;
v___y_3919_ = v___y_3933_;
v___y_3920_ = v___y_3934_;
v___y_3921_ = v___y_3935_;
v___y_3922_ = v___y_3932_;
goto v___jp_3915_;
}
else
{
lean_object* v___x_3938_; uint8_t v___x_3939_; 
v___x_3938_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3939_ = lean_nat_dec_lt(v___y_3936_, v___x_3938_);
if (v___x_3939_ == 0)
{
lean_dec(v___y_3936_);
v___y_3916_ = v___y_3929_;
v___y_3917_ = v___y_3930_;
v___y_3918_ = v___y_3931_;
v___y_3919_ = v___y_3933_;
v___y_3920_ = v___y_3934_;
v___y_3921_ = v___y_3935_;
v___y_3922_ = v___y_3932_;
goto v___jp_3915_;
}
else
{
size_t v___x_3940_; size_t v___x_3941_; size_t v___x_3942_; lean_object* v___x_3943_; 
v___x_3940_ = lean_usize_of_nat(v___y_3932_);
lean_dec(v___y_3932_);
v___x_3941_ = lean_usize_of_nat(v___y_3936_);
lean_dec(v___y_3936_);
v___x_3942_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3935_, v___x_3940_, v___x_3941_);
v___x_3943_ = lean_usize_to_nat(v___x_3942_);
v___y_3916_ = v___y_3929_;
v___y_3917_ = v___y_3930_;
v___y_3918_ = v___y_3931_;
v___y_3919_ = v___y_3933_;
v___y_3920_ = v___y_3934_;
v___y_3921_ = v___y_3935_;
v___y_3922_ = v___x_3943_;
goto v___jp_3915_;
}
}
}
v___jp_3944_:
{
lean_object* v___x_3951_; uint8_t v___x_3952_; 
v___x_3951_ = lean_byte_array_size(v_array_3949_);
v___x_3952_ = lean_nat_dec_lt(v_idx_3950_, v___x_3951_);
if (v___x_3952_ == 0)
{
lean_object* v___x_3953_; lean_object* v___x_3954_; 
lean_dec(v_idx_3950_);
lean_dec_ref(v_array_3949_);
lean_dec_ref(v___y_3947_);
v___x_3953_ = lean_box(0);
v___x_3954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3954_, 0, v___y_3948_);
lean_ctor_set(v___x_3954_, 1, v___x_3953_);
return v___x_3954_;
}
else
{
uint8_t v___x_3955_; uint8_t v_got_3956_; uint8_t v___x_3957_; 
v___x_3955_ = 58;
v_got_3956_ = lean_byte_array_fget(v_array_3949_, v_idx_3950_);
v___x_3957_ = lean_uint8_dec_eq(v_got_3956_, v___x_3955_);
if (v___x_3957_ == 0)
{
lean_object* v___x_3958_; lean_object* v___x_3959_; 
lean_dec(v_idx_3950_);
lean_dec_ref(v_array_3949_);
lean_dec_ref(v___y_3947_);
v___x_3958_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3959_, 0, v___y_3948_);
lean_ctor_set(v___x_3959_, 1, v___x_3958_);
return v___x_3959_;
}
else
{
lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v_stop_3962_; uint8_t v___x_3963_; 
lean_dec_ref(v___y_3948_);
v___x_3960_ = lean_unsigned_to_nat(1u);
v___x_3961_ = lean_nat_add(v_idx_3950_, v___x_3960_);
lean_dec(v_idx_3950_);
v_stop_3962_ = lean_nat_add(v___x_3961_, v___y_3946_);
v___x_3963_ = lean_nat_dec_le(v_stop_3962_, v___x_3951_);
if (v___x_3963_ == 0)
{
v___y_3929_ = v___y_3945_;
v___y_3930_ = v___y_3946_;
v___y_3931_ = v___x_3951_;
v___y_3932_ = v___x_3961_;
v___y_3933_ = v_stop_3962_;
v___y_3934_ = v___y_3947_;
v___y_3935_ = v_array_3949_;
v___y_3936_ = v___x_3951_;
goto v___jp_3928_;
}
else
{
lean_inc(v_stop_3962_);
v___y_3929_ = v___y_3945_;
v___y_3930_ = v___y_3946_;
v___y_3931_ = v___x_3951_;
v___y_3932_ = v___x_3961_;
v___y_3933_ = v_stop_3962_;
v___y_3934_ = v___y_3947_;
v___y_3935_ = v_array_3949_;
v___y_3936_ = v_stop_3962_;
goto v___jp_3928_;
}
}
}
}
v___jp_3964_:
{
uint32_t v___x_3972_; uint8_t v___x_3973_; 
v___x_3972_ = 97;
v___x_3973_ = lean_uint32_dec_le(v___x_3972_, v___y_3969_);
if (v___x_3973_ == 0)
{
v___y_3945_ = v___y_3965_;
v___y_3946_ = v___y_3967_;
v___y_3947_ = v___y_3971_;
v___y_3948_ = v___y_3968_;
v_array_3949_ = v___y_3970_;
v_idx_3950_ = v___y_3966_;
goto v___jp_3944_;
}
else
{
uint32_t v___x_3974_; uint8_t v___x_3975_; 
v___x_3974_ = 122;
v___x_3975_ = lean_uint32_dec_le(v___y_3969_, v___x_3974_);
if (v___x_3975_ == 0)
{
v___y_3945_ = v___y_3965_;
v___y_3946_ = v___y_3967_;
v___y_3947_ = v___y_3971_;
v___y_3948_ = v___y_3968_;
v_array_3949_ = v___y_3970_;
v_idx_3950_ = v___y_3966_;
goto v___jp_3944_;
}
else
{
lean_dec_ref(v___y_3971_);
lean_dec_ref(v___y_3970_);
lean_dec(v___y_3966_);
v_pos_3713_ = v___y_3968_;
goto v___jp_3712_;
}
}
}
v___jp_3976_:
{
uint32_t v___x_3984_; uint8_t v___x_3985_; 
v___x_3984_ = 65;
v___x_3985_ = lean_uint32_dec_le(v___x_3984_, v___y_3981_);
if (v___x_3985_ == 0)
{
v___y_3965_ = v___y_3978_;
v___y_3966_ = v___y_3977_;
v___y_3967_ = v___y_3979_;
v___y_3968_ = v___y_3980_;
v___y_3969_ = v___y_3981_;
v___y_3970_ = v___y_3982_;
v___y_3971_ = v___y_3983_;
goto v___jp_3964_;
}
else
{
uint32_t v___x_3986_; uint8_t v___x_3987_; 
v___x_3986_ = 90;
v___x_3987_ = lean_uint32_dec_le(v___y_3981_, v___x_3986_);
if (v___x_3987_ == 0)
{
v___y_3965_ = v___y_3978_;
v___y_3966_ = v___y_3977_;
v___y_3967_ = v___y_3979_;
v___y_3968_ = v___y_3980_;
v___y_3969_ = v___y_3981_;
v___y_3970_ = v___y_3982_;
v___y_3971_ = v___y_3983_;
goto v___jp_3964_;
}
else
{
lean_dec_ref(v___y_3983_);
lean_dec_ref(v___y_3982_);
lean_dec(v___y_3977_);
v_pos_3713_ = v___y_3980_;
goto v___jp_3712_;
}
}
}
v___jp_3988_:
{
lean_object* v___x_3997_; lean_object* v___x_3998_; uint8_t v___x_3999_; 
lean_inc_ref(v___y_3994_);
v___x_3997_ = l_ByteArray_toByteSlice(v___y_3994_, v_lower_3995_, v_upper_3996_);
v___x_3998_ = l_ByteSlice_size(v___x_3997_);
v___x_3999_ = lean_nat_dec_eq(v___x_3998_, v___y_3993_);
lean_dec(v___x_3998_);
if (v___x_3999_ == 0)
{
v___y_3945_ = v___y_3990_;
v___y_3946_ = v___y_3991_;
v___y_3947_ = v___x_3997_;
v___y_3948_ = v___y_3992_;
v_array_3949_ = v___y_3994_;
v_idx_3950_ = v___y_3989_;
goto v___jp_3944_;
}
else
{
lean_object* v___x_4000_; uint8_t v___x_4001_; 
v___x_4000_ = lean_byte_array_size(v___y_3994_);
v___x_4001_ = lean_nat_dec_lt(v___y_3989_, v___x_4000_);
if (v___x_4001_ == 0)
{
v___y_3945_ = v___y_3990_;
v___y_3946_ = v___y_3991_;
v___y_3947_ = v___x_3997_;
v___y_3948_ = v___y_3992_;
v_array_3949_ = v___y_3994_;
v_idx_3950_ = v___y_3989_;
goto v___jp_3944_;
}
else
{
uint8_t v___x_4002_; uint32_t v___x_4003_; uint32_t v___x_4004_; uint8_t v___x_4005_; 
v___x_4002_ = lean_byte_array_fget(v___y_3994_, v___y_3989_);
v___x_4003_ = lean_uint8_to_uint32(v___x_4002_);
v___x_4004_ = 33;
v___x_4005_ = lean_uint32_dec_eq(v___x_4003_, v___x_4004_);
if (v___x_4005_ == 0)
{
uint32_t v___x_4006_; uint8_t v___x_4007_; 
v___x_4006_ = 35;
v___x_4007_ = lean_uint32_dec_eq(v___x_4003_, v___x_4006_);
if (v___x_4007_ == 0)
{
uint32_t v___x_4008_; uint8_t v___x_4009_; 
v___x_4008_ = 36;
v___x_4009_ = lean_uint32_dec_eq(v___x_4003_, v___x_4008_);
if (v___x_4009_ == 0)
{
uint32_t v___x_4010_; uint8_t v___x_4011_; 
v___x_4010_ = 37;
v___x_4011_ = lean_uint32_dec_eq(v___x_4003_, v___x_4010_);
if (v___x_4011_ == 0)
{
uint32_t v___x_4012_; uint8_t v___x_4013_; 
v___x_4012_ = 38;
v___x_4013_ = lean_uint32_dec_eq(v___x_4003_, v___x_4012_);
if (v___x_4013_ == 0)
{
uint32_t v___x_4014_; uint8_t v___x_4015_; 
v___x_4014_ = 39;
v___x_4015_ = lean_uint32_dec_eq(v___x_4003_, v___x_4014_);
if (v___x_4015_ == 0)
{
uint32_t v___x_4016_; uint8_t v___x_4017_; 
v___x_4016_ = 42;
v___x_4017_ = lean_uint32_dec_eq(v___x_4003_, v___x_4016_);
if (v___x_4017_ == 0)
{
uint32_t v___x_4018_; uint8_t v___x_4019_; 
v___x_4018_ = 43;
v___x_4019_ = lean_uint32_dec_eq(v___x_4003_, v___x_4018_);
if (v___x_4019_ == 0)
{
uint32_t v___x_4020_; uint8_t v___x_4021_; 
v___x_4020_ = 45;
v___x_4021_ = lean_uint32_dec_eq(v___x_4003_, v___x_4020_);
if (v___x_4021_ == 0)
{
uint32_t v___x_4022_; uint8_t v___x_4023_; 
v___x_4022_ = 46;
v___x_4023_ = lean_uint32_dec_eq(v___x_4003_, v___x_4022_);
if (v___x_4023_ == 0)
{
uint32_t v___x_4024_; uint8_t v___x_4025_; 
v___x_4024_ = 94;
v___x_4025_ = lean_uint32_dec_eq(v___x_4003_, v___x_4024_);
if (v___x_4025_ == 0)
{
uint32_t v___x_4026_; uint8_t v___x_4027_; 
v___x_4026_ = 95;
v___x_4027_ = lean_uint32_dec_eq(v___x_4003_, v___x_4026_);
if (v___x_4027_ == 0)
{
uint32_t v___x_4028_; uint8_t v___x_4029_; 
v___x_4028_ = 96;
v___x_4029_ = lean_uint32_dec_eq(v___x_4003_, v___x_4028_);
if (v___x_4029_ == 0)
{
uint32_t v___x_4030_; uint8_t v___x_4031_; 
v___x_4030_ = 124;
v___x_4031_ = lean_uint32_dec_eq(v___x_4003_, v___x_4030_);
if (v___x_4031_ == 0)
{
uint32_t v___x_4032_; uint8_t v___x_4033_; 
v___x_4032_ = 126;
v___x_4033_ = lean_uint32_dec_eq(v___x_4003_, v___x_4032_);
if (v___x_4033_ == 0)
{
uint32_t v___x_4034_; uint8_t v___x_4035_; 
v___x_4034_ = 48;
v___x_4035_ = lean_uint32_dec_le(v___x_4034_, v___x_4003_);
if (v___x_4035_ == 0)
{
v___y_3977_ = v___y_3989_;
v___y_3978_ = v___y_3990_;
v___y_3979_ = v___y_3991_;
v___y_3980_ = v___y_3992_;
v___y_3981_ = v___x_4003_;
v___y_3982_ = v___y_3994_;
v___y_3983_ = v___x_3997_;
goto v___jp_3976_;
}
else
{
uint32_t v___x_4036_; uint8_t v___x_4037_; 
v___x_4036_ = 57;
v___x_4037_ = lean_uint32_dec_le(v___x_4003_, v___x_4036_);
if (v___x_4037_ == 0)
{
v___y_3977_ = v___y_3989_;
v___y_3978_ = v___y_3990_;
v___y_3979_ = v___y_3991_;
v___y_3980_ = v___y_3992_;
v___y_3981_ = v___x_4003_;
v___y_3982_ = v___y_3994_;
v___y_3983_ = v___x_3997_;
goto v___jp_3976_;
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
else
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___y_3994_);
lean_dec(v___y_3989_);
v_pos_3713_ = v___y_3992_;
goto v___jp_3712_;
}
}
}
}
v___jp_4038_:
{
uint8_t v___x_4047_; 
v___x_4047_ = lean_nat_dec_le(v___y_4040_, v___y_4043_);
if (v___x_4047_ == 0)
{
v___y_3989_ = v___y_4040_;
v___y_3990_ = v___y_4039_;
v___y_3991_ = v___y_4041_;
v___y_3992_ = v___y_4042_;
v___y_3993_ = v___y_4044_;
v___y_3994_ = v___y_4045_;
v_lower_3995_ = v___y_4046_;
v_upper_3996_ = v___y_4043_;
goto v___jp_3988_;
}
else
{
lean_dec(v___y_4043_);
lean_inc(v___y_4040_);
v___y_3989_ = v___y_4040_;
v___y_3990_ = v___y_4039_;
v___y_3991_ = v___y_4041_;
v___y_3992_ = v___y_4042_;
v___y_3993_ = v___y_4044_;
v___y_3994_ = v___y_4045_;
v_lower_3995_ = v___y_4046_;
v_upper_3996_ = v___y_4040_;
goto v___jp_3988_;
}
}
v___jp_4048_:
{
uint8_t v___x_4056_; 
v___x_4056_ = lean_nat_dec_eq(v___y_4050_, v___y_4052_);
if (v___x_4056_ == 0)
{
lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; uint8_t v___x_4060_; 
lean_dec_ref(v___y_4055_);
lean_inc(v___y_4050_);
lean_inc_ref(v___y_4054_);
v___x_4057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4057_, 0, v___y_4054_);
lean_ctor_set(v___x_4057_, 1, v___y_4050_);
v___x_4058_ = lean_unsigned_to_nat(0u);
v___x_4059_ = lean_byte_array_size(v___y_4054_);
v___x_4060_ = lean_nat_dec_le(v___y_4052_, v___x_4058_);
if (v___x_4060_ == 0)
{
v___y_4039_ = v___y_4049_;
v___y_4040_ = v___y_4050_;
v___y_4041_ = v___y_4051_;
v___y_4042_ = v___x_4057_;
v___y_4043_ = v___x_4059_;
v___y_4044_ = v___y_4053_;
v___y_4045_ = v___y_4054_;
v___y_4046_ = v___y_4052_;
goto v___jp_4038_;
}
else
{
lean_dec(v___y_4052_);
v___y_4039_ = v___y_4049_;
v___y_4040_ = v___y_4050_;
v___y_4041_ = v___y_4051_;
v___y_4042_ = v___x_4057_;
v___y_4043_ = v___x_4059_;
v___y_4044_ = v___y_4053_;
v___y_4045_ = v___y_4054_;
v___y_4046_ = v___x_4058_;
goto v___jp_4038_;
}
}
else
{
lean_object* v___x_4061_; lean_object* v___x_4062_; 
lean_dec_ref(v___y_4054_);
lean_dec(v___y_4052_);
lean_dec(v___y_4050_);
v___x_4061_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4062_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4062_, 0, v___y_4055_);
lean_ctor_set(v___x_4062_, 1, v___x_4061_);
return v___x_4062_;
}
}
v___jp_4063_:
{
lean_object* v___x_4072_; uint8_t v___x_4073_; 
v___x_4072_ = lean_byte_array_size(v___y_4069_);
v___x_4073_ = lean_nat_dec_le(v___x_4072_, v___y_4071_);
if (v___x_4073_ == 0)
{
lean_dec(v___y_4064_);
v___y_4049_ = v___y_4065_;
v___y_4050_ = v___y_4071_;
v___y_4051_ = v___y_4066_;
v___y_4052_ = v___y_4067_;
v___y_4053_ = v___y_4068_;
v___y_4054_ = v___y_4069_;
v___y_4055_ = v___y_4070_;
goto v___jp_4048_;
}
else
{
uint8_t v___x_4074_; 
v___x_4074_ = lean_nat_dec_lt(v___y_4071_, v___y_4064_);
lean_dec(v___y_4064_);
if (v___x_4074_ == 0)
{
v___y_4049_ = v___y_4065_;
v___y_4050_ = v___y_4071_;
v___y_4051_ = v___y_4066_;
v___y_4052_ = v___y_4067_;
v___y_4053_ = v___y_4068_;
v___y_4054_ = v___y_4069_;
v___y_4055_ = v___y_4070_;
goto v___jp_4048_;
}
else
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; 
lean_dec_ref(v___y_4070_);
lean_dec(v___y_4067_);
v___x_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4075_, 0, v___y_4069_);
lean_ctor_set(v___x_4075_, 1, v___y_4071_);
v___x_4076_ = lean_box(0);
v___x_4077_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4075_);
lean_ctor_set(v___x_4077_, 1, v___x_4076_);
return v___x_4077_;
}
}
}
v___jp_4078_:
{
uint8_t v___x_4087_; 
v___x_4087_ = lean_nat_dec_le(v___y_4082_, v___y_4086_);
if (v___x_4087_ == 0)
{
lean_dec(v___y_4086_);
lean_inc(v___y_4082_);
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___y_4082_;
goto v___jp_4063_;
}
else
{
lean_object* v___x_4088_; uint8_t v___x_4089_; 
v___x_4088_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4089_ = lean_nat_dec_lt(v___y_4086_, v___x_4088_);
if (v___x_4089_ == 0)
{
lean_dec(v___y_4086_);
lean_inc(v___y_4082_);
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___y_4082_;
goto v___jp_4063_;
}
else
{
size_t v___x_4090_; size_t v___x_4091_; size_t v___x_4092_; lean_object* v___x_4093_; 
v___x_4090_ = lean_usize_of_nat(v___y_4082_);
v___x_4091_ = lean_usize_of_nat(v___y_4086_);
lean_dec(v___y_4086_);
v___x_4092_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4084_, v___x_4090_, v___x_4091_);
v___x_4093_ = lean_usize_to_nat(v___x_4092_);
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___x_4093_;
goto v___jp_4063_;
}
}
}
v___jp_4094_:
{
lean_object* v_maxHeaderNameLength_4096_; lean_object* v_maxHeaderValueLength_4097_; lean_object* v_maxSpaceSequence_4098_; lean_object* v_array_4099_; lean_object* v_idx_4100_; lean_object* v_stop_4101_; lean_object* v___x_4102_; uint8_t v___x_4103_; 
v_maxHeaderNameLength_4096_ = lean_ctor_get(v_limits_3710_, 8);
v_maxHeaderValueLength_4097_ = lean_ctor_get(v_limits_3710_, 9);
v_maxSpaceSequence_4098_ = lean_ctor_get(v_limits_3710_, 10);
v_array_4099_ = lean_ctor_get(v_pos_4095_, 0);
lean_inc_ref(v_array_4099_);
v_idx_4100_ = lean_ctor_get(v_pos_4095_, 1);
lean_inc(v_idx_4100_);
v_stop_4101_ = lean_nat_add(v_idx_4100_, v_maxHeaderNameLength_4096_);
v___x_4102_ = lean_byte_array_size(v_array_4099_);
v___x_4103_ = lean_nat_dec_le(v_stop_4101_, v___x_4102_);
if (v___x_4103_ == 0)
{
v___y_4079_ = v_stop_4101_;
v___y_4080_ = v_maxHeaderValueLength_4097_;
v___y_4081_ = v_maxSpaceSequence_4098_;
v___y_4082_ = v_idx_4100_;
v___y_4083_ = v_maxHeaderNameLength_4096_;
v___y_4084_ = v_array_4099_;
v___y_4085_ = v_pos_4095_;
v___y_4086_ = v___x_4102_;
goto v___jp_4078_;
}
else
{
lean_inc(v_stop_4101_);
v___y_4079_ = v_stop_4101_;
v___y_4080_ = v_maxHeaderValueLength_4097_;
v___y_4081_ = v_maxSpaceSequence_4098_;
v___y_4082_ = v_idx_4100_;
v___y_4083_ = v_maxHeaderNameLength_4096_;
v___y_4084_ = v_array_4099_;
v___y_4085_ = v_pos_4095_;
v___y_4086_ = v_stop_4101_;
goto v___jp_4078_;
}
}
v___jp_4104_:
{
lean_object* v___x_4106_; lean_object* v___x_4107_; 
v___x_4106_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4107_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4106_, v_pos_4105_);
if (lean_obj_tag(v___x_4107_) == 0)
{
lean_object* v_pos_4108_; lean_object* v___x_4110_; uint8_t v_isShared_4111_; uint8_t v_isSharedCheck_4116_; 
v_pos_4108_ = lean_ctor_get(v___x_4107_, 0);
v_isSharedCheck_4116_ = !lean_is_exclusive(v___x_4107_);
if (v_isSharedCheck_4116_ == 0)
{
lean_object* v_unused_4117_; 
v_unused_4117_ = lean_ctor_get(v___x_4107_, 1);
lean_dec(v_unused_4117_);
v___x_4110_ = v___x_4107_;
v_isShared_4111_ = v_isSharedCheck_4116_;
goto v_resetjp_4109_;
}
else
{
lean_inc(v_pos_4108_);
lean_dec(v___x_4107_);
v___x_4110_ = lean_box(0);
v_isShared_4111_ = v_isSharedCheck_4116_;
goto v_resetjp_4109_;
}
v_resetjp_4109_:
{
lean_object* v___x_4112_; lean_object* v___x_4114_; 
v___x_4112_ = lean_box(0);
if (v_isShared_4111_ == 0)
{
lean_ctor_set(v___x_4110_, 1, v___x_4112_);
v___x_4114_ = v___x_4110_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4115_; 
v_reuseFailAlloc_4115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4115_, 0, v_pos_4108_);
lean_ctor_set(v_reuseFailAlloc_4115_, 1, v___x_4112_);
v___x_4114_ = v_reuseFailAlloc_4115_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
return v___x_4114_;
}
}
}
else
{
lean_object* v_pos_4118_; lean_object* v_err_4119_; lean_object* v___x_4121_; uint8_t v_isShared_4122_; uint8_t v_isSharedCheck_4126_; 
v_pos_4118_ = lean_ctor_get(v___x_4107_, 0);
v_err_4119_ = lean_ctor_get(v___x_4107_, 1);
v_isSharedCheck_4126_ = !lean_is_exclusive(v___x_4107_);
if (v_isSharedCheck_4126_ == 0)
{
v___x_4121_ = v___x_4107_;
v_isShared_4122_ = v_isSharedCheck_4126_;
goto v_resetjp_4120_;
}
else
{
lean_inc(v_err_4119_);
lean_inc(v_pos_4118_);
lean_dec(v___x_4107_);
v___x_4121_ = lean_box(0);
v_isShared_4122_ = v_isSharedCheck_4126_;
goto v_resetjp_4120_;
}
v_resetjp_4120_:
{
lean_object* v___x_4124_; 
if (v_isShared_4122_ == 0)
{
v___x_4124_ = v___x_4121_;
goto v_reusejp_4123_;
}
else
{
lean_object* v_reuseFailAlloc_4125_; 
v_reuseFailAlloc_4125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4125_, 0, v_pos_4118_);
lean_ctor_set(v_reuseFailAlloc_4125_, 1, v_err_4119_);
v___x_4124_ = v_reuseFailAlloc_4125_;
goto v_reusejp_4123_;
}
v_reusejp_4123_:
{
return v___x_4124_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object* v_limits_4136_, lean_object* v_a_4137_){
_start:
{
lean_object* v_res_4138_; 
v_res_4138_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_4136_, v_a_4137_);
lean_dec_ref(v_limits_4136_);
return v_res_4138_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object* v_a_4139_, size_t v_i_4140_, size_t v_stop_4141_, lean_object* v_hs_4142_){
_start:
{
size_t v___x_4143_; 
v___x_4143_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_4139_, v_i_4140_, v_stop_4141_);
return v___x_4143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object* v_a_4144_, lean_object* v_i_4145_, lean_object* v_stop_4146_, lean_object* v_hs_4147_){
_start:
{
size_t v_i_boxed_4148_; size_t v_stop_boxed_4149_; size_t v_res_4150_; lean_object* v_r_4151_; 
v_i_boxed_4148_ = lean_unbox_usize(v_i_4145_);
lean_dec(v_i_4145_);
v_stop_boxed_4149_ = lean_unbox_usize(v_stop_4146_);
lean_dec(v_stop_4146_);
v_res_4150_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(v_a_4144_, v_i_boxed_4148_, v_stop_boxed_4149_, v_hs_4147_);
lean_dec_ref(v_a_4144_);
v_r_4151_ = lean_box_usize(v_res_4150_);
return v_r_4151_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object* v_a_4152_, size_t v_i_4153_, size_t v_stop_4154_, lean_object* v_hs_4155_){
_start:
{
size_t v___x_4156_; 
v___x_4156_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_4152_, v_i_4153_, v_stop_4154_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object* v_a_4157_, lean_object* v_i_4158_, lean_object* v_stop_4159_, lean_object* v_hs_4160_){
_start:
{
size_t v_i_boxed_4161_; size_t v_stop_boxed_4162_; size_t v_res_4163_; lean_object* v_r_4164_; 
v_i_boxed_4161_ = lean_unbox_usize(v_i_4158_);
lean_dec(v_i_4158_);
v_stop_boxed_4162_ = lean_unbox_usize(v_stop_4159_);
lean_dec(v_stop_4159_);
v_res_4163_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(v_a_4157_, v_i_boxed_4161_, v_stop_boxed_4162_, v_hs_4160_);
lean_dec_ref(v_a_4157_);
v_r_4164_ = lean_box_usize(v_res_4163_);
return v_r_4164_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object* v_a_4165_, lean_object* v_start_4166_, lean_object* v_lower_4167_, lean_object* v_i_4168_){
_start:
{
uint8_t v___y_4170_; lean_object* v___x_4176_; uint8_t v___x_4177_; 
v___x_4176_ = lean_string_utf8_byte_size(v_lower_4167_);
v___x_4177_ = lean_nat_dec_lt(v_i_4168_, v___x_4176_);
if (v___x_4177_ == 0)
{
uint8_t v___x_4178_; 
lean_dec(v_i_4168_);
v___x_4178_ = 1;
return v___x_4178_;
}
else
{
lean_object* v___x_4179_; lean_object* v___x_4180_; uint8_t v___x_4181_; 
v___x_4179_ = lean_nat_add(v_start_4166_, v_i_4168_);
v___x_4180_ = lean_byte_array_size(v_a_4165_);
v___x_4181_ = lean_nat_dec_lt(v___x_4179_, v___x_4180_);
if (v___x_4181_ == 0)
{
lean_dec(v___x_4179_);
lean_dec(v_i_4168_);
return v___x_4181_;
}
else
{
uint8_t v_b_4182_; uint8_t v___x_4183_; uint8_t v___x_4184_; 
v_b_4182_ = lean_byte_array_fget(v_a_4165_, v___x_4179_);
lean_dec(v___x_4179_);
v___x_4183_ = 65;
v___x_4184_ = lean_uint8_dec_le(v___x_4183_, v_b_4182_);
if (v___x_4184_ == 0)
{
v___y_4170_ = v_b_4182_;
goto v___jp_4169_;
}
else
{
uint8_t v___x_4185_; uint8_t v___x_4186_; 
v___x_4185_ = 90;
v___x_4186_ = lean_uint8_dec_le(v_b_4182_, v___x_4185_);
if (v___x_4186_ == 0)
{
v___y_4170_ = v_b_4182_;
goto v___jp_4169_;
}
else
{
uint8_t v___x_4187_; uint8_t v___x_4188_; 
v___x_4187_ = 32;
v___x_4188_ = lean_uint8_add(v_b_4182_, v___x_4187_);
v___y_4170_ = v___x_4188_;
goto v___jp_4169_;
}
}
}
}
v___jp_4169_:
{
uint8_t v___x_4171_; uint8_t v___x_4172_; 
lean_inc(v_i_4168_);
v___x_4171_ = lean_string_get_byte_fast(v_lower_4167_, v_i_4168_);
v___x_4172_ = lean_uint8_dec_eq(v___y_4170_, v___x_4171_);
if (v___x_4172_ == 0)
{
lean_dec(v_i_4168_);
return v___x_4172_;
}
else
{
lean_object* v___x_4173_; lean_object* v___x_4174_; 
v___x_4173_ = lean_unsigned_to_nat(1u);
v___x_4174_ = lean_nat_add(v_i_4168_, v___x_4173_);
lean_dec(v_i_4168_);
v_i_4168_ = v___x_4174_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object* v_a_4189_, lean_object* v_start_4190_, lean_object* v_lower_4191_, lean_object* v_i_4192_){
_start:
{
uint8_t v_res_4193_; lean_object* v_r_4194_; 
v_res_4193_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4189_, v_start_4190_, v_lower_4191_, v_i_4192_);
lean_dec_ref(v_lower_4191_);
lean_dec(v_start_4190_);
lean_dec_ref(v_a_4189_);
v_r_4194_ = lean_box(v_res_4193_);
return v_r_4194_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object* v_a_4237_, lean_object* v_start_4238_, lean_object* v_name_4239_){
_start:
{
lean_object* v___x_4240_; uint8_t v___x_4241_; 
v___x_4240_ = lean_unsigned_to_nat(0u);
v___x_4241_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4237_, v_start_4238_, v_name_4239_, v___x_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object* v_a_4242_, lean_object* v_start_4243_, lean_object* v_name_4244_){
_start:
{
uint8_t v_res_4245_; lean_object* v_r_4246_; 
v_res_4245_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4242_, v_start_4243_, v_name_4244_);
lean_dec_ref(v_name_4244_);
lean_dec(v_start_4243_);
lean_dec_ref(v_a_4242_);
v_r_4246_ = lean_box(v_res_4245_);
return v_r_4246_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2(void){
_start:
{
lean_object* v___x_4251_; lean_object* v___x_4252_; 
v___x_4251_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4251_);
return v___x_4252_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3(void){
_start:
{
lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4253_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4253_);
return v___x_4254_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4(void){
_start:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; 
v___x_4255_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4255_);
return v___x_4256_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4257_ = l_Std_Http_Header_Name_contentLocation;
v___x_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4257_);
return v___x_4258_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6(void){
_start:
{
lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___x_4259_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4259_);
return v___x_4260_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7(void){
_start:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; 
v___x_4261_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4262_, 0, v___x_4261_);
return v___x_4262_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15(void){
_start:
{
lean_object* v___x_4277_; lean_object* v___x_4278_; 
v___x_4277_ = l_Std_Http_Header_Name_contentLength;
v___x_4278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4277_);
return v___x_4278_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18(void){
_start:
{
lean_object* v___x_4283_; lean_object* v___x_4284_; 
v___x_4283_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4284_, 0, v___x_4283_);
return v___x_4284_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19(void){
_start:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; 
v___x_4285_ = l_Std_Http_Header_Name_lastModified;
v___x_4286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4285_);
return v___x_4286_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20(void){
_start:
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
v___x_4287_ = l_Std_Http_Header_Name_authorization;
v___x_4288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4287_);
return v___x_4288_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21(void){
_start:
{
lean_object* v___x_4289_; lean_object* v___x_4290_; 
v___x_4289_ = l_Std_Http_Header_Name_contentType;
v___x_4290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4290_, 0, v___x_4289_);
return v___x_4290_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22(void){
_start:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4291_ = l_Std_Http_Header_Name_keepAlive;
v___x_4292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
return v___x_4292_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23(void){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = l_Std_Http_Header_Name_setCookie;
v___x_4294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4294_, 0, v___x_4293_);
return v___x_4294_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24(void){
_start:
{
lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4295_ = l_Std_Http_Header_Name_connection;
v___x_4296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4296_, 0, v___x_4295_);
return v___x_4296_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25(void){
_start:
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4297_ = l_Std_Http_Header_Name_userAgent;
v___x_4298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27(void){
_start:
{
lean_object* v___x_4301_; lean_object* v___x_4302_; 
v___x_4301_ = l_Std_Http_Header_Name_location;
v___x_4302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
return v___x_4302_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31(void){
_start:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = l_Std_Http_Header_Name_referer;
v___x_4310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4310_, 0, v___x_4309_);
return v___x_4310_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33(void){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
v___x_4313_ = l_Std_Http_Header_Name_expect;
v___x_4314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4313_);
return v___x_4314_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34(void){
_start:
{
lean_object* v___x_4315_; lean_object* v___x_4316_; 
v___x_4315_ = l_Std_Http_Header_Name_server;
v___x_4316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
return v___x_4316_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35(void){
_start:
{
lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4317_ = l_Std_Http_Header_Name_origin;
v___x_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
return v___x_4318_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36(void){
_start:
{
lean_object* v___x_4319_; lean_object* v___x_4320_; 
v___x_4319_ = l_Std_Http_Header_Name_cookie;
v___x_4320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4320_, 0, v___x_4319_);
return v___x_4320_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37(void){
_start:
{
lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4321_ = l_Std_Http_Header_Name_accept;
v___x_4322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
return v___x_4322_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41(void){
_start:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4329_ = l_Std_Http_Header_Name_date;
v___x_4330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
return v___x_4330_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42(void){
_start:
{
lean_object* v___x_4331_; lean_object* v___x_4332_; 
v___x_4331_ = l_Std_Http_Header_Name_host;
v___x_4332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4332_, 0, v___x_4331_);
return v___x_4332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object* v_a_4337_, lean_object* v_start_4338_, lean_object* v_n_4339_){
_start:
{
lean_object* v___x_4340_; uint8_t v___x_4341_; 
v___x_4340_ = lean_unsigned_to_nat(2u);
v___x_4341_ = lean_nat_dec_eq(v_n_4339_, v___x_4340_);
if (v___x_4341_ == 0)
{
lean_object* v___x_4342_; uint8_t v___x_4343_; 
v___x_4342_ = lean_unsigned_to_nat(3u);
v___x_4343_ = lean_nat_dec_eq(v_n_4339_, v___x_4342_);
if (v___x_4343_ == 0)
{
lean_object* v___x_4344_; uint8_t v___x_4345_; 
v___x_4344_ = lean_unsigned_to_nat(4u);
v___x_4345_ = lean_nat_dec_eq(v_n_4339_, v___x_4344_);
if (v___x_4345_ == 0)
{
lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4346_ = lean_unsigned_to_nat(5u);
v___x_4347_ = lean_nat_dec_eq(v_n_4339_, v___x_4346_);
if (v___x_4347_ == 0)
{
lean_object* v___x_4348_; uint8_t v___x_4349_; 
v___x_4348_ = lean_unsigned_to_nat(6u);
v___x_4349_ = lean_nat_dec_eq(v_n_4339_, v___x_4348_);
if (v___x_4349_ == 0)
{
lean_object* v___x_4350_; uint8_t v___x_4351_; 
v___x_4350_ = lean_unsigned_to_nat(7u);
v___x_4351_ = lean_nat_dec_eq(v_n_4339_, v___x_4350_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4352_; uint8_t v___x_4353_; 
v___x_4352_ = lean_unsigned_to_nat(8u);
v___x_4353_ = lean_nat_dec_eq(v_n_4339_, v___x_4352_);
if (v___x_4353_ == 0)
{
lean_object* v___x_4354_; uint8_t v___x_4355_; 
v___x_4354_ = lean_unsigned_to_nat(10u);
v___x_4355_ = lean_nat_dec_eq(v_n_4339_, v___x_4354_);
if (v___x_4355_ == 0)
{
lean_object* v___x_4356_; uint8_t v___x_4357_; 
v___x_4356_ = lean_unsigned_to_nat(12u);
v___x_4357_ = lean_nat_dec_eq(v_n_4339_, v___x_4356_);
if (v___x_4357_ == 0)
{
lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4358_ = lean_unsigned_to_nat(13u);
v___x_4359_ = lean_nat_dec_eq(v_n_4339_, v___x_4358_);
if (v___x_4359_ == 0)
{
lean_object* v___x_4360_; uint8_t v___x_4361_; 
v___x_4360_ = lean_unsigned_to_nat(14u);
v___x_4361_ = lean_nat_dec_eq(v_n_4339_, v___x_4360_);
if (v___x_4361_ == 0)
{
lean_object* v___x_4362_; uint8_t v___x_4363_; 
v___x_4362_ = lean_unsigned_to_nat(15u);
v___x_4363_ = lean_nat_dec_eq(v_n_4339_, v___x_4362_);
if (v___x_4363_ == 0)
{
lean_object* v___x_4364_; uint8_t v___x_4365_; 
v___x_4364_ = lean_unsigned_to_nat(16u);
v___x_4365_ = lean_nat_dec_eq(v_n_4339_, v___x_4364_);
if (v___x_4365_ == 0)
{
lean_object* v___x_4366_; uint8_t v___x_4367_; 
v___x_4366_ = lean_unsigned_to_nat(17u);
v___x_4367_ = lean_nat_dec_eq(v_n_4339_, v___x_4366_);
if (v___x_4367_ == 0)
{
lean_object* v___x_4368_; uint8_t v___x_4369_; 
v___x_4368_ = lean_unsigned_to_nat(19u);
v___x_4369_ = lean_nat_dec_eq(v_n_4339_, v___x_4368_);
if (v___x_4369_ == 0)
{
lean_object* v___x_4370_; uint8_t v___x_4371_; 
v___x_4370_ = lean_unsigned_to_nat(25u);
v___x_4371_ = lean_nat_dec_eq(v_n_4339_, v___x_4370_);
if (v___x_4371_ == 0)
{
lean_object* v___x_4372_; 
v___x_4372_ = lean_box(0);
return v___x_4372_;
}
else
{
lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4373_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0));
v___x_4374_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; 
v___x_4375_ = lean_box(0);
return v___x_4375_;
}
else
{
lean_object* v___x_4376_; 
v___x_4376_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0));
return v___x_4376_;
}
}
}
else
{
lean_object* v___x_4377_; uint8_t v___x_4378_; 
v___x_4377_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4378_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4377_);
if (v___x_4378_ == 0)
{
lean_object* v___x_4379_; uint8_t v___x_4380_; 
v___x_4379_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0));
v___x_4380_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4379_);
if (v___x_4380_ == 0)
{
lean_object* v___x_4381_; 
v___x_4381_ = lean_box(0);
return v___x_4381_;
}
else
{
lean_object* v___x_4382_; 
v___x_4382_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1));
return v___x_4382_;
}
}
else
{
lean_object* v___x_4383_; 
v___x_4383_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2);
return v___x_4383_;
}
}
}
else
{
lean_object* v___x_4384_; uint8_t v___x_4385_; 
v___x_4384_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4385_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4384_);
if (v___x_4385_ == 0)
{
lean_object* v___x_4386_; uint8_t v___x_4387_; 
v___x_4386_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4387_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4386_);
if (v___x_4387_ == 0)
{
lean_object* v___x_4388_; 
v___x_4388_ = lean_box(0);
return v___x_4388_;
}
else
{
lean_object* v___x_4389_; 
v___x_4389_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3);
return v___x_4389_;
}
}
else
{
lean_object* v___x_4390_; 
v___x_4390_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4);
return v___x_4390_;
}
}
}
else
{
lean_object* v___x_4391_; uint8_t v___x_4392_; 
v___x_4391_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4392_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4391_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4393_; uint8_t v___x_4394_; 
v___x_4393_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4394_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4393_);
if (v___x_4394_ == 0)
{
lean_object* v___x_4395_; uint8_t v___x_4396_; 
v___x_4395_ = l_Std_Http_Header_Name_contentLocation;
v___x_4396_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4395_);
if (v___x_4396_ == 0)
{
lean_object* v___x_4397_; 
v___x_4397_ = lean_box(0);
return v___x_4397_;
}
else
{
lean_object* v___x_4398_; 
v___x_4398_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5);
return v___x_4398_;
}
}
else
{
lean_object* v___x_4399_; 
v___x_4399_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6);
return v___x_4399_;
}
}
else
{
lean_object* v___x_4400_; 
v___x_4400_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7);
return v___x_4400_;
}
}
}
else
{
lean_object* v___x_4401_; uint8_t v___x_4402_; 
v___x_4401_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0));
v___x_4402_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; uint8_t v___x_4404_; 
v___x_4403_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0));
v___x_4404_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4403_);
if (v___x_4404_ == 0)
{
lean_object* v___x_4405_; uint8_t v___x_4406_; 
v___x_4405_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0));
v___x_4406_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4405_);
if (v___x_4406_ == 0)
{
lean_object* v___x_4407_; 
v___x_4407_ = lean_box(0);
return v___x_4407_;
}
else
{
lean_object* v___x_4408_; 
v___x_4408_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8));
return v___x_4408_;
}
}
else
{
lean_object* v___x_4409_; 
v___x_4409_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9));
return v___x_4409_;
}
}
else
{
lean_object* v___x_4410_; 
v___x_4410_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10));
return v___x_4410_;
}
}
}
else
{
lean_object* v___x_4411_; uint8_t v___x_4412_; 
v___x_4411_ = l_Std_Http_Header_Name_contentLength;
v___x_4412_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4411_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; uint8_t v___x_4414_; 
v___x_4413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0));
v___x_4414_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4413_);
if (v___x_4414_ == 0)
{
lean_object* v___x_4415_; uint8_t v___x_4416_; 
v___x_4415_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0));
v___x_4416_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; uint8_t v___x_4418_; 
v___x_4417_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0));
v___x_4418_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4417_);
if (v___x_4418_ == 0)
{
lean_object* v___x_4419_; uint8_t v___x_4420_; 
v___x_4419_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0));
v___x_4420_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4419_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; 
v___x_4421_ = lean_box(0);
return v___x_4421_;
}
else
{
lean_object* v___x_4422_; 
v___x_4422_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11));
return v___x_4422_;
}
}
else
{
lean_object* v___x_4423_; 
v___x_4423_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12));
return v___x_4423_;
}
}
else
{
lean_object* v___x_4424_; 
v___x_4424_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13));
return v___x_4424_;
}
}
else
{
lean_object* v___x_4425_; 
v___x_4425_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14));
return v___x_4425_;
}
}
else
{
lean_object* v___x_4426_; 
v___x_4426_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15);
return v___x_4426_;
}
}
}
else
{
lean_object* v___x_4427_; uint8_t v___x_4428_; 
v___x_4427_ = l_Std_Http_Header_Name_authorization;
v___x_4428_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4427_);
if (v___x_4428_ == 0)
{
lean_object* v___x_4429_; uint8_t v___x_4430_; 
v___x_4429_ = l_Std_Http_Header_Name_lastModified;
v___x_4430_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4429_);
if (v___x_4430_ == 0)
{
lean_object* v___x_4431_; uint8_t v___x_4432_; 
v___x_4431_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4432_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; uint8_t v___x_4434_; 
v___x_4433_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_4434_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4433_);
if (v___x_4434_ == 0)
{
lean_object* v___x_4435_; uint8_t v___x_4436_; 
v___x_4435_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0));
v___x_4436_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4435_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4437_; 
v___x_4437_ = lean_box(0);
return v___x_4437_;
}
else
{
lean_object* v___x_4438_; 
v___x_4438_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16));
return v___x_4438_;
}
}
else
{
lean_object* v___x_4439_; 
v___x_4439_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17));
return v___x_4439_;
}
}
else
{
lean_object* v___x_4440_; 
v___x_4440_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18);
return v___x_4440_;
}
}
else
{
lean_object* v___x_4441_; 
v___x_4441_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19);
return v___x_4441_;
}
}
else
{
lean_object* v___x_4442_; 
v___x_4442_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20);
return v___x_4442_;
}
}
}
else
{
lean_object* v___x_4443_; uint8_t v___x_4444_; 
v___x_4443_ = l_Std_Http_Header_Name_contentType;
v___x_4444_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; 
v___x_4445_ = lean_box(0);
return v___x_4445_;
}
else
{
lean_object* v___x_4446_; 
v___x_4446_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21);
return v___x_4446_;
}
}
}
else
{
lean_object* v___x_4447_; uint8_t v___x_4448_; 
v___x_4447_ = l_Std_Http_Header_Name_userAgent;
v___x_4448_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4447_);
if (v___x_4448_ == 0)
{
lean_object* v___x_4449_; uint8_t v___x_4450_; 
v___x_4449_ = l_Std_Http_Header_Name_connection;
v___x_4450_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4449_);
if (v___x_4450_ == 0)
{
lean_object* v___x_4451_; uint8_t v___x_4452_; 
v___x_4451_ = l_Std_Http_Header_Name_setCookie;
v___x_4452_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4451_);
if (v___x_4452_ == 0)
{
lean_object* v___x_4453_; uint8_t v___x_4454_; 
v___x_4453_ = l_Std_Http_Header_Name_keepAlive;
v___x_4454_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4453_);
if (v___x_4454_ == 0)
{
lean_object* v___x_4455_; 
v___x_4455_ = lean_box(0);
return v___x_4455_;
}
else
{
lean_object* v___x_4456_; 
v___x_4456_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22);
return v___x_4456_;
}
}
else
{
lean_object* v___x_4457_; 
v___x_4457_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23);
return v___x_4457_;
}
}
else
{
lean_object* v___x_4458_; 
v___x_4458_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24);
return v___x_4458_;
}
}
else
{
lean_object* v___x_4459_; 
v___x_4459_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25);
return v___x_4459_;
}
}
}
else
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = l_Std_Http_Header_Name_location;
v___x_4461_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; uint8_t v___x_4463_; 
v___x_4462_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0));
v___x_4463_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4462_);
if (v___x_4463_ == 0)
{
lean_object* v___x_4464_; 
v___x_4464_ = lean_box(0);
return v___x_4464_;
}
else
{
lean_object* v___x_4465_; 
v___x_4465_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26));
return v___x_4465_;
}
}
else
{
lean_object* v___x_4466_; 
v___x_4466_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27);
return v___x_4466_;
}
}
}
else
{
lean_object* v___x_4467_; uint8_t v___x_4468_; 
v___x_4467_ = l_Std_Http_Header_Name_referer;
v___x_4468_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4467_);
if (v___x_4468_ == 0)
{
lean_object* v___x_4469_; uint8_t v___x_4470_; 
v___x_4469_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_4470_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4471_; uint8_t v___x_4472_; 
v___x_4471_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_4472_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4471_);
if (v___x_4472_ == 0)
{
lean_object* v___x_4473_; uint8_t v___x_4474_; 
v___x_4473_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0));
v___x_4474_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4473_);
if (v___x_4474_ == 0)
{
lean_object* v___x_4475_; 
v___x_4475_ = lean_box(0);
return v___x_4475_;
}
else
{
lean_object* v___x_4476_; 
v___x_4476_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28));
return v___x_4476_;
}
}
else
{
lean_object* v___x_4477_; 
v___x_4477_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29));
return v___x_4477_;
}
}
else
{
lean_object* v___x_4478_; 
v___x_4478_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30));
return v___x_4478_;
}
}
else
{
lean_object* v___x_4479_; 
v___x_4479_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31);
return v___x_4479_;
}
}
}
else
{
lean_object* v___x_4480_; uint8_t v___x_4481_; 
v___x_4480_ = l_Std_Http_Header_Name_accept;
v___x_4481_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4480_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = l_Std_Http_Header_Name_cookie;
v___x_4483_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; uint8_t v___x_4485_; 
v___x_4484_ = l_Std_Http_Header_Name_origin;
v___x_4485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4486_; uint8_t v___x_4487_; 
v___x_4486_ = l_Std_Http_Header_Name_server;
v___x_4487_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4486_);
if (v___x_4487_ == 0)
{
lean_object* v___x_4488_; uint8_t v___x_4489_; 
v___x_4488_ = l_Std_Http_Header_Name_expect;
v___x_4489_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4488_);
if (v___x_4489_ == 0)
{
lean_object* v___x_4490_; uint8_t v___x_4491_; 
v___x_4490_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0));
v___x_4491_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4490_);
if (v___x_4491_ == 0)
{
lean_object* v___x_4492_; 
v___x_4492_ = lean_box(0);
return v___x_4492_;
}
else
{
lean_object* v___x_4493_; 
v___x_4493_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32));
return v___x_4493_;
}
}
else
{
lean_object* v___x_4494_; 
v___x_4494_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33);
return v___x_4494_;
}
}
else
{
lean_object* v___x_4495_; 
v___x_4495_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34);
return v___x_4495_;
}
}
else
{
lean_object* v___x_4496_; 
v___x_4496_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35);
return v___x_4496_;
}
}
else
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36);
return v___x_4497_;
}
}
else
{
lean_object* v___x_4498_; 
v___x_4498_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37);
return v___x_4498_;
}
}
}
else
{
lean_object* v___x_4499_; uint8_t v___x_4500_; 
v___x_4499_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0));
v___x_4500_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4499_);
if (v___x_4500_ == 0)
{
lean_object* v___x_4501_; 
v___x_4501_ = lean_box(0);
return v___x_4501_;
}
else
{
lean_object* v___x_4502_; 
v___x_4502_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38));
return v___x_4502_;
}
}
}
else
{
lean_object* v___x_4503_; uint8_t v___x_4504_; 
v___x_4503_ = l_Std_Http_Header_Name_host;
v___x_4504_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4503_);
if (v___x_4504_ == 0)
{
lean_object* v___x_4505_; uint8_t v___x_4506_; 
v___x_4505_ = l_Std_Http_Header_Name_date;
v___x_4506_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4505_);
if (v___x_4506_ == 0)
{
lean_object* v___x_4507_; uint8_t v___x_4508_; 
v___x_4507_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0));
v___x_4508_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4507_);
if (v___x_4508_ == 0)
{
lean_object* v___x_4509_; uint8_t v___x_4510_; 
v___x_4509_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0));
v___x_4510_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4509_);
if (v___x_4510_ == 0)
{
lean_object* v___x_4511_; 
v___x_4511_ = lean_box(0);
return v___x_4511_;
}
else
{
lean_object* v___x_4512_; 
v___x_4512_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39));
return v___x_4512_;
}
}
else
{
lean_object* v___x_4513_; 
v___x_4513_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40));
return v___x_4513_;
}
}
else
{
lean_object* v___x_4514_; 
v___x_4514_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41);
return v___x_4514_;
}
}
else
{
lean_object* v___x_4515_; 
v___x_4515_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42);
return v___x_4515_;
}
}
}
else
{
lean_object* v___x_4516_; uint8_t v___x_4517_; 
v___x_4516_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0));
v___x_4517_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4516_);
if (v___x_4517_ == 0)
{
lean_object* v___x_4518_; 
v___x_4518_ = lean_box(0);
return v___x_4518_;
}
else
{
lean_object* v___x_4519_; 
v___x_4519_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43));
return v___x_4519_;
}
}
}
else
{
lean_object* v___x_4520_; uint8_t v___x_4521_; 
v___x_4520_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_4521_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4337_, v_start_4338_, v___x_4520_);
if (v___x_4521_ == 0)
{
lean_object* v___x_4522_; 
v___x_4522_ = lean_box(0);
return v___x_4522_;
}
else
{
lean_object* v___x_4523_; 
v___x_4523_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44));
return v___x_4523_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object* v_a_4524_, lean_object* v_start_4525_, lean_object* v_n_4526_){
_start:
{
lean_object* v_res_4527_; 
v_res_4527_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4524_, v_start_4525_, v_n_4526_);
lean_dec(v_n_4526_);
lean_dec(v_start_4525_);
lean_dec_ref(v_a_4524_);
return v_res_4527_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object* v_a_4528_, lean_object* v_start_4529_, lean_object* v_stop_4530_){
_start:
{
lean_object* v_n_4531_; lean_object* v___x_4532_; 
v_n_4531_ = lean_nat_sub(v_stop_4530_, v_start_4529_);
v___x_4532_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4528_, v_start_4529_, v_n_4531_);
lean_dec(v_n_4531_);
if (lean_obj_tag(v___x_4532_) == 0)
{
lean_object* v___x_4533_; lean_object* v___x_4534_; 
v___x_4533_ = l_ByteArray_extract(v_a_4528_, v_start_4529_, v_stop_4530_);
v___x_4534_ = l_Std_Http_Header_Name_ofAsciiBytes_x3f(v___x_4533_);
return v___x_4534_;
}
else
{
return v___x_4532_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object* v_a_4535_, lean_object* v_start_4536_, lean_object* v_stop_4537_){
_start:
{
lean_object* v_res_4538_; 
v_res_4538_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_a_4535_, v_start_4536_, v_stop_4537_);
lean_dec(v_stop_4537_);
lean_dec(v_start_4536_);
lean_dec_ref(v_a_4535_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object* v_a_4541_, lean_object* v_start_4542_, lean_object* v_stop_4543_){
_start:
{
lean_object* v_stop_x27_4544_; uint8_t v___x_4545_; 
lean_inc(v_stop_4543_);
v_stop_x27_4544_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_4541_, v_start_4542_, v_stop_4543_);
v___x_4545_ = lean_nat_dec_eq(v_stop_x27_4544_, v_start_4542_);
if (v___x_4545_ == 0)
{
lean_object* v___x_4546_; lean_object* v___x_4547_; 
v___x_4546_ = l_ByteArray_extract(v_a_4541_, v_start_4542_, v_stop_x27_4544_);
lean_dec(v_stop_x27_4544_);
lean_inc_ref(v___x_4546_);
v___x_4547_ = l_Std_Http_Header_Value_ofAsciiBytes_x3f(v___x_4546_);
if (lean_obj_tag(v___x_4547_) == 0)
{
uint8_t v___x_4548_; 
v___x_4548_ = lean_string_validate_utf8(v___x_4546_);
if (v___x_4548_ == 0)
{
lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; 
lean_dec_ref(v___x_4546_);
v___x_4549_ = l_ByteArray_extract(v_a_4541_, v_start_4542_, v_stop_4543_);
lean_dec(v_stop_4543_);
v___x_4550_ = lean_unsigned_to_nat(0u);
v___x_4551_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4552_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_4549_, v___x_4550_, v___x_4551_);
lean_dec_ref(v___x_4549_);
v___x_4553_ = lean_string_utf8_byte_size(v___x_4552_);
lean_inc_ref(v___x_4552_);
v___x_4554_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4554_, 0, v___x_4552_);
lean_ctor_set(v___x_4554_, 1, v___x_4550_);
lean_ctor_set(v___x_4554_, 2, v___x_4553_);
v___x_4555_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_4554_, v___x_4553_);
lean_dec_ref_known(v___x_4554_, 3);
v___x_4556_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4552_);
lean_ctor_set(v___x_4556_, 1, v___x_4550_);
lean_ctor_set(v___x_4556_, 2, v___x_4555_);
v___x_4557_ = l_String_Slice_toString(v___x_4556_);
lean_dec_ref_known(v___x_4556_, 3);
v___x_4558_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4557_);
return v___x_4558_;
}
else
{
lean_object* v___x_4559_; lean_object* v___x_4560_; 
lean_dec(v_stop_4543_);
v___x_4559_ = lean_string_from_utf8_unchecked(v___x_4546_);
v___x_4560_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4559_);
return v___x_4560_;
}
}
else
{
lean_dec_ref(v___x_4546_);
lean_dec(v_stop_4543_);
return v___x_4547_;
}
}
else
{
lean_object* v___x_4561_; 
lean_dec(v_stop_x27_4544_);
lean_dec(v_stop_4543_);
v___x_4561_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0));
return v___x_4561_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object* v_a_4562_, lean_object* v_start_4563_, lean_object* v_stop_4564_){
_start:
{
lean_object* v_res_4565_; 
v_res_4565_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_a_4562_, v_start_4563_, v_stop_4564_);
lean_dec(v_start_4563_);
lean_dec_ref(v_a_4562_);
return v_res_4565_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object* v_limits_4566_, lean_object* v_a_4567_){
_start:
{
lean_object* v_pos_4569_; lean_object* v_pos_4573_; lean_object* v_pos_4577_; lean_object* v___y_4581_; lean_object* v___y_4585_; lean_object* v___y_4586_; lean_object* v_pos_4587_; lean_object* v___y_4638_; lean_object* v___y_4639_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4652_; lean_object* v___y_4653_; lean_object* v___y_4654_; lean_object* v___y_4655_; lean_object* v___y_4656_; lean_object* v___y_4664_; lean_object* v___y_4665_; lean_object* v___y_4666_; lean_object* v___y_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; lean_object* v___y_4678_; lean_object* v___y_4679_; lean_object* v___y_4680_; lean_object* v___y_4681_; lean_object* v_lower_4682_; lean_object* v_upper_4683_; lean_object* v___y_4689_; lean_object* v___y_4690_; lean_object* v___y_4691_; lean_object* v___y_4692_; lean_object* v___y_4693_; lean_object* v___y_4694_; lean_object* v___y_4697_; lean_object* v___y_4698_; lean_object* v___y_4699_; lean_object* v___y_4700_; lean_object* v___y_4701_; lean_object* v___y_4706_; lean_object* v___y_4707_; lean_object* v___y_4708_; lean_object* v___y_4709_; lean_object* v___y_4710_; lean_object* v___y_4711_; lean_object* v___y_4719_; lean_object* v___y_4720_; lean_object* v___y_4721_; lean_object* v___y_4722_; lean_object* v___y_4723_; lean_object* v___y_4724_; lean_object* v___y_4733_; lean_object* v___y_4734_; lean_object* v___y_4735_; lean_object* v_array_4736_; lean_object* v_idx_4737_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v___y_4744_; lean_object* v___y_4745_; lean_object* v___y_4746_; lean_object* v___y_4747_; lean_object* v___y_4757_; lean_object* v___y_4758_; lean_object* v___y_4759_; lean_object* v___y_4760_; lean_object* v___y_4761_; lean_object* v___y_4762_; lean_object* v___y_4763_; lean_object* v___y_4770_; lean_object* v___y_4771_; lean_object* v___y_4772_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4775_; lean_object* v___y_4776_; lean_object* v___y_4777_; lean_object* v___y_4786_; lean_object* v___y_4787_; lean_object* v___y_4788_; lean_object* v___y_4789_; lean_object* v_array_4790_; lean_object* v_idx_4791_; lean_object* v___y_4806_; uint32_t v___y_4807_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; lean_object* v___y_4818_; uint32_t v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4821_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; lean_object* v___y_4830_; lean_object* v___y_4831_; lean_object* v___y_4832_; lean_object* v___y_4833_; lean_object* v___y_4834_; lean_object* v___y_4835_; lean_object* v_lower_4836_; lean_object* v_upper_4837_; lean_object* v___y_4880_; lean_object* v___y_4881_; lean_object* v___y_4882_; lean_object* v___y_4883_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; lean_object* v___y_4887_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4905_; lean_object* v___y_4906_; lean_object* v___y_4907_; lean_object* v___y_4908_; lean_object* v___y_4909_; lean_object* v___y_4910_; lean_object* v___y_4911_; lean_object* v___y_4912_; lean_object* v___y_4920_; lean_object* v___y_4921_; lean_object* v___y_4922_; lean_object* v___y_4923_; lean_object* v___y_4924_; lean_object* v___y_4925_; lean_object* v___y_4926_; lean_object* v___y_4927_; lean_object* v_pos_4936_; lean_object* v_pos_4946_; lean_object* v_array_4968_; lean_object* v_idx_4969_; lean_object* v___x_4970_; uint8_t v___x_4971_; 
v_array_4968_ = lean_ctor_get(v_a_4567_, 0);
v_idx_4969_ = lean_ctor_get(v_a_4567_, 1);
v___x_4970_ = lean_byte_array_size(v_array_4968_);
v___x_4971_ = lean_nat_dec_lt(v_idx_4969_, v___x_4970_);
if (v___x_4971_ == 0)
{
v_pos_4936_ = v_a_4567_;
goto v___jp_4935_;
}
else
{
uint8_t v___x_4972_; uint8_t v___x_4973_; uint8_t v___x_4974_; 
v___x_4972_ = lean_byte_array_fget(v_array_4968_, v_idx_4969_);
v___x_4973_ = 13;
v___x_4974_ = lean_uint8_dec_eq(v___x_4972_, v___x_4973_);
if (v___x_4974_ == 0)
{
uint8_t v___x_4975_; uint8_t v___x_4976_; 
v___x_4975_ = 10;
v___x_4976_ = lean_uint8_dec_eq(v___x_4972_, v___x_4975_);
if (v___x_4976_ == 0)
{
v_pos_4936_ = v_a_4567_;
goto v___jp_4935_;
}
else
{
v_pos_4946_ = v_a_4567_;
goto v___jp_4945_;
}
}
else
{
v_pos_4946_ = v_a_4567_;
goto v___jp_4945_;
}
}
v___jp_4568_:
{
lean_object* v___x_4570_; lean_object* v___x_4571_; 
v___x_4570_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_4571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4571_, 0, v_pos_4569_);
lean_ctor_set(v___x_4571_, 1, v___x_4570_);
return v___x_4571_;
}
v___jp_4572_:
{
lean_object* v___x_4574_; lean_object* v___x_4575_; 
v___x_4574_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4575_, 0, v_pos_4573_);
lean_ctor_set(v___x_4575_, 1, v___x_4574_);
return v___x_4575_;
}
v___jp_4576_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; 
v___x_4578_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4579_, 0, v_pos_4577_);
lean_ctor_set(v___x_4579_, 1, v___x_4578_);
return v___x_4579_;
}
v___jp_4580_:
{
lean_object* v___x_4582_; lean_object* v___x_4583_; 
v___x_4582_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
v___x_4583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4583_, 0, v___y_4581_);
lean_ctor_set(v___x_4583_, 1, v___x_4582_);
return v___x_4583_;
}
v___jp_4584_:
{
lean_object* v___x_4588_; lean_object* v___x_4589_; 
lean_inc_ref(v___y_4586_);
v___x_4588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4588_, 0, v___y_4586_);
v___x_4589_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4566_, v___x_4588_, v_pos_4587_);
lean_dec_ref_known(v___x_4588_, 1);
if (lean_obj_tag(v___x_4589_) == 0)
{
lean_object* v_pos_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; 
v_pos_4590_ = lean_ctor_get(v___x_4589_, 0);
lean_inc(v_pos_4590_);
lean_dec_ref_known(v___x_4589_, 2);
v___x_4591_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4592_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4591_, v_pos_4590_);
if (lean_obj_tag(v___x_4592_) == 0)
{
lean_object* v_pos_4593_; lean_object* v___x_4595_; uint8_t v_isShared_4596_; uint8_t v_isSharedCheck_4617_; 
v_pos_4593_ = lean_ctor_get(v___x_4592_, 0);
v_isSharedCheck_4617_ = !lean_is_exclusive(v___x_4592_);
if (v_isSharedCheck_4617_ == 0)
{
lean_object* v_unused_4618_; 
v_unused_4618_ = lean_ctor_get(v___x_4592_, 1);
lean_dec(v_unused_4618_);
v___x_4595_ = v___x_4592_;
v_isShared_4596_ = v_isSharedCheck_4617_;
goto v_resetjp_4594_;
}
else
{
lean_inc(v_pos_4593_);
lean_dec(v___x_4592_);
v___x_4595_ = lean_box(0);
v_isShared_4596_ = v_isSharedCheck_4617_;
goto v_resetjp_4594_;
}
v_resetjp_4594_:
{
lean_object* v_byteArray_4597_; lean_object* v_start_4598_; lean_object* v_stop_4599_; lean_object* v___x_4600_; 
v_byteArray_4597_ = lean_ctor_get(v___y_4585_, 0);
lean_inc_ref(v_byteArray_4597_);
v_start_4598_ = lean_ctor_get(v___y_4585_, 1);
lean_inc(v_start_4598_);
v_stop_4599_ = lean_ctor_get(v___y_4585_, 2);
lean_inc(v_stop_4599_);
lean_dec_ref(v___y_4585_);
v___x_4600_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_byteArray_4597_, v_start_4598_, v_stop_4599_);
lean_dec(v_stop_4599_);
lean_dec(v_start_4598_);
if (lean_obj_tag(v___x_4600_) == 0)
{
lean_dec_ref(v_byteArray_4597_);
lean_del_object(v___x_4595_);
lean_dec_ref(v___y_4586_);
v___y_4581_ = v_pos_4593_;
goto v___jp_4580_;
}
else
{
lean_object* v_val_4601_; lean_object* v_start_4602_; lean_object* v_stop_4603_; lean_object* v___x_4604_; 
v_val_4601_ = lean_ctor_get(v___x_4600_, 0);
lean_inc(v_val_4601_);
lean_dec_ref_known(v___x_4600_, 1);
v_start_4602_ = lean_ctor_get(v___y_4586_, 1);
lean_inc(v_start_4602_);
v_stop_4603_ = lean_ctor_get(v___y_4586_, 2);
lean_inc(v_stop_4603_);
lean_dec_ref(v___y_4586_);
v___x_4604_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_byteArray_4597_, v_start_4602_, v_stop_4603_);
lean_dec(v_start_4602_);
lean_dec_ref(v_byteArray_4597_);
if (lean_obj_tag(v___x_4604_) == 0)
{
lean_dec(v_val_4601_);
lean_del_object(v___x_4595_);
v___y_4581_ = v_pos_4593_;
goto v___jp_4580_;
}
else
{
lean_object* v_val_4605_; lean_object* v___x_4607_; uint8_t v_isShared_4608_; uint8_t v_isSharedCheck_4616_; 
v_val_4605_ = lean_ctor_get(v___x_4604_, 0);
v_isSharedCheck_4616_ = !lean_is_exclusive(v___x_4604_);
if (v_isSharedCheck_4616_ == 0)
{
v___x_4607_ = v___x_4604_;
v_isShared_4608_ = v_isSharedCheck_4616_;
goto v_resetjp_4606_;
}
else
{
lean_inc(v_val_4605_);
lean_dec(v___x_4604_);
v___x_4607_ = lean_box(0);
v_isShared_4608_ = v_isSharedCheck_4616_;
goto v_resetjp_4606_;
}
v_resetjp_4606_:
{
lean_object* v___x_4609_; lean_object* v___x_4611_; 
v___x_4609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4609_, 0, v_val_4601_);
lean_ctor_set(v___x_4609_, 1, v_val_4605_);
if (v_isShared_4608_ == 0)
{
lean_ctor_set(v___x_4607_, 0, v___x_4609_);
v___x_4611_ = v___x_4607_;
goto v_reusejp_4610_;
}
else
{
lean_object* v_reuseFailAlloc_4615_; 
v_reuseFailAlloc_4615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4615_, 0, v___x_4609_);
v___x_4611_ = v_reuseFailAlloc_4615_;
goto v_reusejp_4610_;
}
v_reusejp_4610_:
{
lean_object* v___x_4613_; 
if (v_isShared_4596_ == 0)
{
lean_ctor_set(v___x_4595_, 1, v___x_4611_);
v___x_4613_ = v___x_4595_;
goto v_reusejp_4612_;
}
else
{
lean_object* v_reuseFailAlloc_4614_; 
v_reuseFailAlloc_4614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4614_, 0, v_pos_4593_);
lean_ctor_set(v_reuseFailAlloc_4614_, 1, v___x_4611_);
v___x_4613_ = v_reuseFailAlloc_4614_;
goto v_reusejp_4612_;
}
v_reusejp_4612_:
{
return v___x_4613_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_4619_; lean_object* v_err_4620_; lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4627_; 
lean_dec_ref(v___y_4586_);
lean_dec_ref(v___y_4585_);
v_pos_4619_ = lean_ctor_get(v___x_4592_, 0);
v_err_4620_ = lean_ctor_get(v___x_4592_, 1);
v_isSharedCheck_4627_ = !lean_is_exclusive(v___x_4592_);
if (v_isSharedCheck_4627_ == 0)
{
v___x_4622_ = v___x_4592_;
v_isShared_4623_ = v_isSharedCheck_4627_;
goto v_resetjp_4621_;
}
else
{
lean_inc(v_err_4620_);
lean_inc(v_pos_4619_);
lean_dec(v___x_4592_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4627_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4625_; 
if (v_isShared_4623_ == 0)
{
v___x_4625_ = v___x_4622_;
goto v_reusejp_4624_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v_pos_4619_);
lean_ctor_set(v_reuseFailAlloc_4626_, 1, v_err_4620_);
v___x_4625_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4624_;
}
v_reusejp_4624_:
{
return v___x_4625_;
}
}
}
}
else
{
lean_object* v_pos_4628_; lean_object* v_err_4629_; lean_object* v___x_4631_; uint8_t v_isShared_4632_; uint8_t v_isSharedCheck_4636_; 
lean_dec_ref(v___y_4586_);
lean_dec_ref(v___y_4585_);
v_pos_4628_ = lean_ctor_get(v___x_4589_, 0);
v_err_4629_ = lean_ctor_get(v___x_4589_, 1);
v_isSharedCheck_4636_ = !lean_is_exclusive(v___x_4589_);
if (v_isSharedCheck_4636_ == 0)
{
v___x_4631_ = v___x_4589_;
v_isShared_4632_ = v_isSharedCheck_4636_;
goto v_resetjp_4630_;
}
else
{
lean_inc(v_err_4629_);
lean_inc(v_pos_4628_);
lean_dec(v___x_4589_);
v___x_4631_ = lean_box(0);
v_isShared_4632_ = v_isSharedCheck_4636_;
goto v_resetjp_4630_;
}
v_resetjp_4630_:
{
lean_object* v___x_4634_; 
if (v_isShared_4632_ == 0)
{
v___x_4634_ = v___x_4631_;
goto v_reusejp_4633_;
}
else
{
lean_object* v_reuseFailAlloc_4635_; 
v_reuseFailAlloc_4635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4635_, 0, v_pos_4628_);
lean_ctor_set(v_reuseFailAlloc_4635_, 1, v_err_4629_);
v___x_4634_ = v_reuseFailAlloc_4635_;
goto v_reusejp_4633_;
}
v_reusejp_4633_:
{
return v___x_4634_;
}
}
}
}
v___jp_4637_:
{
lean_object* v___x_4642_; lean_object* v___x_4643_; uint8_t v___x_4644_; 
lean_inc(v___y_4641_);
lean_inc_ref(v___y_4638_);
v___x_4642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4642_, 0, v___y_4638_);
lean_ctor_set(v___x_4642_, 1, v___y_4641_);
v___x_4643_ = lean_byte_array_size(v___y_4638_);
v___x_4644_ = lean_nat_dec_lt(v___y_4641_, v___x_4643_);
if (v___x_4644_ == 0)
{
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4638_);
v___y_4585_ = v___y_4640_;
v___y_4586_ = v___y_4639_;
v_pos_4587_ = v___x_4642_;
goto v___jp_4584_;
}
else
{
uint8_t v___x_4645_; uint32_t v___x_4646_; uint32_t v___x_4647_; uint8_t v___x_4648_; 
v___x_4645_ = lean_byte_array_fget(v___y_4638_, v___y_4641_);
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4638_);
v___x_4646_ = lean_uint8_to_uint32(v___x_4645_);
v___x_4647_ = 32;
v___x_4648_ = lean_uint32_dec_eq(v___x_4646_, v___x_4647_);
if (v___x_4648_ == 0)
{
uint32_t v___x_4649_; uint8_t v___x_4650_; 
v___x_4649_ = 9;
v___x_4650_ = lean_uint32_dec_eq(v___x_4646_, v___x_4649_);
if (v___x_4650_ == 0)
{
v___y_4585_ = v___y_4640_;
v___y_4586_ = v___y_4639_;
v_pos_4587_ = v___x_4642_;
goto v___jp_4584_;
}
else
{
lean_dec_ref(v___y_4640_);
lean_dec_ref(v___y_4639_);
v_pos_4577_ = v___x_4642_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___y_4640_);
lean_dec_ref(v___y_4639_);
v_pos_4577_ = v___x_4642_;
goto v___jp_4576_;
}
}
}
v___jp_4651_:
{
lean_object* v___x_4657_; uint8_t v___x_4658_; 
v___x_4657_ = lean_byte_array_size(v___y_4652_);
v___x_4658_ = lean_nat_dec_le(v___x_4657_, v___y_4656_);
if (v___x_4658_ == 0)
{
lean_dec(v___y_4653_);
v___y_4638_ = v___y_4652_;
v___y_4639_ = v___y_4655_;
v___y_4640_ = v___y_4654_;
v___y_4641_ = v___y_4656_;
goto v___jp_4637_;
}
else
{
uint8_t v___x_4659_; 
v___x_4659_ = lean_nat_dec_lt(v___y_4656_, v___y_4653_);
lean_dec(v___y_4653_);
if (v___x_4659_ == 0)
{
v___y_4638_ = v___y_4652_;
v___y_4639_ = v___y_4655_;
v___y_4640_ = v___y_4654_;
v___y_4641_ = v___y_4656_;
goto v___jp_4637_;
}
else
{
lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; 
lean_dec_ref(v___y_4655_);
lean_dec_ref(v___y_4654_);
v___x_4660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4660_, 0, v___y_4652_);
lean_ctor_set(v___x_4660_, 1, v___y_4656_);
v___x_4661_ = lean_box(0);
v___x_4662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4662_, 0, v___x_4660_);
lean_ctor_set(v___x_4662_, 1, v___x_4661_);
return v___x_4662_;
}
}
}
v___jp_4663_:
{
uint8_t v___x_4670_; 
v___x_4670_ = lean_nat_dec_le(v___y_4666_, v___y_4669_);
if (v___x_4670_ == 0)
{
lean_dec(v___y_4669_);
v___y_4652_ = v___y_4664_;
v___y_4653_ = v___y_4665_;
v___y_4654_ = v___y_4668_;
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___y_4666_;
goto v___jp_4651_;
}
else
{
lean_object* v___x_4671_; uint8_t v___x_4672_; 
v___x_4671_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4672_ = lean_nat_dec_lt(v___y_4669_, v___x_4671_);
if (v___x_4672_ == 0)
{
lean_dec(v___y_4669_);
v___y_4652_ = v___y_4664_;
v___y_4653_ = v___y_4665_;
v___y_4654_ = v___y_4668_;
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___y_4666_;
goto v___jp_4651_;
}
else
{
size_t v___x_4673_; size_t v___x_4674_; size_t v___x_4675_; lean_object* v___x_4676_; 
v___x_4673_ = lean_usize_of_nat(v___y_4666_);
lean_dec(v___y_4666_);
v___x_4674_ = lean_usize_of_nat(v___y_4669_);
lean_dec(v___y_4669_);
v___x_4675_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4664_, v___x_4673_, v___x_4674_);
v___x_4676_ = lean_usize_to_nat(v___x_4675_);
v___y_4652_ = v___y_4664_;
v___y_4653_ = v___y_4665_;
v___y_4654_ = v___y_4668_;
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___x_4676_;
goto v___jp_4651_;
}
}
}
v___jp_4677_:
{
lean_object* v___x_4684_; lean_object* v_stop_4685_; lean_object* v___x_4686_; uint8_t v___x_4687_; 
lean_inc_ref(v___y_4678_);
v___x_4684_ = l_ByteArray_toByteSlice(v___y_4678_, v_lower_4682_, v_upper_4683_);
v_stop_4685_ = lean_nat_add(v___y_4680_, v___y_4679_);
v___x_4686_ = lean_byte_array_size(v___y_4678_);
v___x_4687_ = lean_nat_dec_le(v_stop_4685_, v___x_4686_);
if (v___x_4687_ == 0)
{
v___y_4664_ = v___y_4678_;
v___y_4665_ = v_stop_4685_;
v___y_4666_ = v___y_4680_;
v___y_4667_ = v___x_4684_;
v___y_4668_ = v___y_4681_;
v___y_4669_ = v___x_4686_;
goto v___jp_4663_;
}
else
{
lean_inc(v_stop_4685_);
v___y_4664_ = v___y_4678_;
v___y_4665_ = v_stop_4685_;
v___y_4666_ = v___y_4680_;
v___y_4667_ = v___x_4684_;
v___y_4668_ = v___y_4681_;
v___y_4669_ = v_stop_4685_;
goto v___jp_4663_;
}
}
v___jp_4688_:
{
uint8_t v___x_4695_; 
v___x_4695_ = lean_nat_dec_le(v___y_4691_, v___y_4693_);
if (v___x_4695_ == 0)
{
v___y_4678_ = v___y_4689_;
v___y_4679_ = v___y_4690_;
v___y_4680_ = v___y_4691_;
v___y_4681_ = v___y_4692_;
v_lower_4682_ = v___y_4694_;
v_upper_4683_ = v___y_4693_;
goto v___jp_4677_;
}
else
{
lean_dec(v___y_4693_);
lean_inc(v___y_4691_);
v___y_4678_ = v___y_4689_;
v___y_4679_ = v___y_4690_;
v___y_4680_ = v___y_4691_;
v___y_4681_ = v___y_4692_;
v_lower_4682_ = v___y_4694_;
v_upper_4683_ = v___y_4691_;
goto v___jp_4677_;
}
}
v___jp_4696_:
{
lean_object* v___x_4702_; lean_object* v___x_4703_; uint8_t v___x_4704_; 
v___x_4702_ = lean_unsigned_to_nat(0u);
v___x_4703_ = lean_byte_array_size(v___y_4697_);
v___x_4704_ = lean_nat_dec_le(v___y_4700_, v___x_4702_);
if (v___x_4704_ == 0)
{
v___y_4689_ = v___y_4697_;
v___y_4690_ = v___y_4699_;
v___y_4691_ = v___y_4698_;
v___y_4692_ = v___y_4701_;
v___y_4693_ = v___x_4703_;
v___y_4694_ = v___y_4700_;
goto v___jp_4688_;
}
else
{
lean_dec(v___y_4700_);
v___y_4689_ = v___y_4697_;
v___y_4690_ = v___y_4699_;
v___y_4691_ = v___y_4698_;
v___y_4692_ = v___y_4701_;
v___y_4693_ = v___x_4703_;
v___y_4694_ = v___x_4702_;
goto v___jp_4688_;
}
}
v___jp_4705_:
{
lean_object* v___x_4712_; uint8_t v___x_4713_; 
v___x_4712_ = lean_byte_array_size(v___y_4706_);
v___x_4713_ = lean_nat_dec_le(v___x_4712_, v___y_4711_);
if (v___x_4713_ == 0)
{
lean_dec(v___y_4707_);
v___y_4697_ = v___y_4706_;
v___y_4698_ = v___y_4711_;
v___y_4699_ = v___y_4708_;
v___y_4700_ = v___y_4709_;
v___y_4701_ = v___y_4710_;
goto v___jp_4696_;
}
else
{
uint8_t v___x_4714_; 
v___x_4714_ = lean_nat_dec_lt(v___y_4711_, v___y_4707_);
lean_dec(v___y_4707_);
if (v___x_4714_ == 0)
{
v___y_4697_ = v___y_4706_;
v___y_4698_ = v___y_4711_;
v___y_4699_ = v___y_4708_;
v___y_4700_ = v___y_4709_;
v___y_4701_ = v___y_4710_;
goto v___jp_4696_;
}
else
{
lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___x_4717_; 
lean_dec_ref(v___y_4710_);
lean_dec(v___y_4709_);
v___x_4715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4715_, 0, v___y_4706_);
lean_ctor_set(v___x_4715_, 1, v___y_4711_);
v___x_4716_ = lean_box(0);
v___x_4717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4717_, 0, v___x_4715_);
lean_ctor_set(v___x_4717_, 1, v___x_4716_);
return v___x_4717_;
}
}
}
v___jp_4718_:
{
uint8_t v___x_4725_; 
v___x_4725_ = lean_nat_dec_le(v___y_4723_, v___y_4724_);
if (v___x_4725_ == 0)
{
lean_dec(v___y_4724_);
lean_inc(v___y_4723_);
v___y_4706_ = v___y_4719_;
v___y_4707_ = v___y_4720_;
v___y_4708_ = v___y_4721_;
v___y_4709_ = v___y_4723_;
v___y_4710_ = v___y_4722_;
v___y_4711_ = v___y_4723_;
goto v___jp_4705_;
}
else
{
lean_object* v___x_4726_; uint8_t v___x_4727_; 
v___x_4726_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4727_ = lean_nat_dec_lt(v___y_4724_, v___x_4726_);
if (v___x_4727_ == 0)
{
lean_dec(v___y_4724_);
lean_inc(v___y_4723_);
v___y_4706_ = v___y_4719_;
v___y_4707_ = v___y_4720_;
v___y_4708_ = v___y_4721_;
v___y_4709_ = v___y_4723_;
v___y_4710_ = v___y_4722_;
v___y_4711_ = v___y_4723_;
goto v___jp_4705_;
}
else
{
size_t v___x_4728_; size_t v___x_4729_; size_t v___x_4730_; lean_object* v___x_4731_; 
v___x_4728_ = lean_usize_of_nat(v___y_4723_);
v___x_4729_ = lean_usize_of_nat(v___y_4724_);
lean_dec(v___y_4724_);
v___x_4730_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_4719_, v___x_4728_, v___x_4729_);
v___x_4731_ = lean_usize_to_nat(v___x_4730_);
v___y_4706_ = v___y_4719_;
v___y_4707_ = v___y_4720_;
v___y_4708_ = v___y_4721_;
v___y_4709_ = v___y_4723_;
v___y_4710_ = v___y_4722_;
v___y_4711_ = v___x_4731_;
goto v___jp_4705_;
}
}
}
v___jp_4732_:
{
lean_object* v_stop_4738_; lean_object* v___x_4739_; uint8_t v___x_4740_; 
v_stop_4738_ = lean_nat_add(v_idx_4737_, v___y_4735_);
v___x_4739_ = lean_byte_array_size(v_array_4736_);
v___x_4740_ = lean_nat_dec_le(v_stop_4738_, v___x_4739_);
if (v___x_4740_ == 0)
{
v___y_4719_ = v_array_4736_;
v___y_4720_ = v_stop_4738_;
v___y_4721_ = v___y_4733_;
v___y_4722_ = v___y_4734_;
v___y_4723_ = v_idx_4737_;
v___y_4724_ = v___x_4739_;
goto v___jp_4718_;
}
else
{
lean_inc(v_stop_4738_);
v___y_4719_ = v_array_4736_;
v___y_4720_ = v_stop_4738_;
v___y_4721_ = v___y_4733_;
v___y_4722_ = v___y_4734_;
v___y_4723_ = v_idx_4737_;
v___y_4724_ = v_stop_4738_;
goto v___jp_4718_;
}
}
v___jp_4741_:
{
uint8_t v___x_4748_; 
v___x_4748_ = lean_nat_dec_lt(v___y_4742_, v___y_4743_);
lean_dec(v___y_4743_);
if (v___x_4748_ == 0)
{
v___y_4733_ = v___y_4744_;
v___y_4734_ = v___y_4745_;
v___y_4735_ = v___y_4747_;
v_array_4736_ = v___y_4746_;
v_idx_4737_ = v___y_4742_;
goto v___jp_4732_;
}
else
{
lean_object* v___x_4749_; uint8_t v___x_4750_; uint32_t v___x_4751_; uint32_t v___x_4752_; uint8_t v___x_4753_; 
lean_inc(v___y_4742_);
lean_inc_ref(v___y_4746_);
v___x_4749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4749_, 0, v___y_4746_);
lean_ctor_set(v___x_4749_, 1, v___y_4742_);
v___x_4750_ = lean_byte_array_fget(v___y_4746_, v___y_4742_);
v___x_4751_ = lean_uint8_to_uint32(v___x_4750_);
v___x_4752_ = 32;
v___x_4753_ = lean_uint32_dec_eq(v___x_4751_, v___x_4752_);
if (v___x_4753_ == 0)
{
uint32_t v___x_4754_; uint8_t v___x_4755_; 
v___x_4754_ = 9;
v___x_4755_ = lean_uint32_dec_eq(v___x_4751_, v___x_4754_);
if (v___x_4755_ == 0)
{
lean_dec_ref_known(v___x_4749_, 2);
v___y_4733_ = v___y_4744_;
v___y_4734_ = v___y_4745_;
v___y_4735_ = v___y_4747_;
v_array_4736_ = v___y_4746_;
v_idx_4737_ = v___y_4742_;
goto v___jp_4732_;
}
else
{
lean_dec_ref(v___y_4746_);
lean_dec_ref(v___y_4745_);
lean_dec(v___y_4742_);
v_pos_4573_ = v___x_4749_;
goto v___jp_4572_;
}
}
else
{
lean_dec_ref(v___y_4746_);
lean_dec_ref(v___y_4745_);
lean_dec(v___y_4742_);
v_pos_4573_ = v___x_4749_;
goto v___jp_4572_;
}
}
}
v___jp_4756_:
{
uint8_t v___x_4764_; 
v___x_4764_ = lean_nat_dec_le(v___y_4758_, v___y_4763_);
if (v___x_4764_ == 0)
{
lean_dec(v___y_4757_);
v___y_4742_ = v___y_4763_;
v___y_4743_ = v___y_4758_;
v___y_4744_ = v___y_4759_;
v___y_4745_ = v___y_4760_;
v___y_4746_ = v___y_4761_;
v___y_4747_ = v___y_4762_;
goto v___jp_4741_;
}
else
{
uint8_t v___x_4765_; 
v___x_4765_ = lean_nat_dec_lt(v___y_4763_, v___y_4757_);
lean_dec(v___y_4757_);
if (v___x_4765_ == 0)
{
v___y_4742_ = v___y_4763_;
v___y_4743_ = v___y_4758_;
v___y_4744_ = v___y_4759_;
v___y_4745_ = v___y_4760_;
v___y_4746_ = v___y_4761_;
v___y_4747_ = v___y_4762_;
goto v___jp_4741_;
}
else
{
lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; 
lean_dec_ref(v___y_4760_);
lean_dec(v___y_4758_);
v___x_4766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4766_, 0, v___y_4761_);
lean_ctor_set(v___x_4766_, 1, v___y_4763_);
v___x_4767_ = lean_box(0);
v___x_4768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4768_, 0, v___x_4766_);
lean_ctor_set(v___x_4768_, 1, v___x_4767_);
return v___x_4768_;
}
}
}
v___jp_4769_:
{
uint8_t v___x_4778_; 
v___x_4778_ = lean_nat_dec_le(v___y_4770_, v___y_4777_);
if (v___x_4778_ == 0)
{
lean_dec(v___y_4777_);
v___y_4757_ = v___y_4771_;
v___y_4758_ = v___y_4772_;
v___y_4759_ = v___y_4773_;
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4776_;
v___y_4763_ = v___y_4770_;
goto v___jp_4756_;
}
else
{
lean_object* v___x_4779_; uint8_t v___x_4780_; 
v___x_4779_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4780_ = lean_nat_dec_lt(v___y_4777_, v___x_4779_);
if (v___x_4780_ == 0)
{
lean_dec(v___y_4777_);
v___y_4757_ = v___y_4771_;
v___y_4758_ = v___y_4772_;
v___y_4759_ = v___y_4773_;
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4776_;
v___y_4763_ = v___y_4770_;
goto v___jp_4756_;
}
else
{
size_t v___x_4781_; size_t v___x_4782_; size_t v___x_4783_; lean_object* v___x_4784_; 
v___x_4781_ = lean_usize_of_nat(v___y_4770_);
lean_dec(v___y_4770_);
v___x_4782_ = lean_usize_of_nat(v___y_4777_);
lean_dec(v___y_4777_);
v___x_4783_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4775_, v___x_4781_, v___x_4782_);
v___x_4784_ = lean_usize_to_nat(v___x_4783_);
v___y_4757_ = v___y_4771_;
v___y_4758_ = v___y_4772_;
v___y_4759_ = v___y_4773_;
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4776_;
v___y_4763_ = v___x_4784_;
goto v___jp_4756_;
}
}
}
v___jp_4785_:
{
lean_object* v___x_4792_; uint8_t v___x_4793_; 
v___x_4792_ = lean_byte_array_size(v_array_4790_);
v___x_4793_ = lean_nat_dec_lt(v_idx_4791_, v___x_4792_);
if (v___x_4793_ == 0)
{
lean_object* v___x_4794_; lean_object* v___x_4795_; 
lean_dec(v_idx_4791_);
lean_dec_ref(v_array_4790_);
lean_dec_ref(v___y_4787_);
v___x_4794_ = lean_box(0);
v___x_4795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4795_, 0, v___y_4789_);
lean_ctor_set(v___x_4795_, 1, v___x_4794_);
return v___x_4795_;
}
else
{
uint8_t v___x_4796_; uint8_t v_got_4797_; uint8_t v___x_4798_; 
v___x_4796_ = 58;
v_got_4797_ = lean_byte_array_fget(v_array_4790_, v_idx_4791_);
v___x_4798_ = lean_uint8_dec_eq(v_got_4797_, v___x_4796_);
if (v___x_4798_ == 0)
{
lean_object* v___x_4799_; lean_object* v___x_4800_; 
lean_dec(v_idx_4791_);
lean_dec_ref(v_array_4790_);
lean_dec_ref(v___y_4787_);
v___x_4799_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_4800_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4800_, 0, v___y_4789_);
lean_ctor_set(v___x_4800_, 1, v___x_4799_);
return v___x_4800_;
}
else
{
lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v_stop_4803_; uint8_t v___x_4804_; 
lean_dec_ref(v___y_4789_);
v___x_4801_ = lean_unsigned_to_nat(1u);
v___x_4802_ = lean_nat_add(v_idx_4791_, v___x_4801_);
lean_dec(v_idx_4791_);
v_stop_4803_ = lean_nat_add(v___x_4802_, v___y_4786_);
v___x_4804_ = lean_nat_dec_le(v_stop_4803_, v___x_4792_);
if (v___x_4804_ == 0)
{
v___y_4770_ = v___x_4802_;
v___y_4771_ = v_stop_4803_;
v___y_4772_ = v___x_4792_;
v___y_4773_ = v___y_4786_;
v___y_4774_ = v___y_4787_;
v___y_4775_ = v_array_4790_;
v___y_4776_ = v___y_4788_;
v___y_4777_ = v___x_4792_;
goto v___jp_4769_;
}
else
{
lean_inc(v_stop_4803_);
v___y_4770_ = v___x_4802_;
v___y_4771_ = v_stop_4803_;
v___y_4772_ = v___x_4792_;
v___y_4773_ = v___y_4786_;
v___y_4774_ = v___y_4787_;
v___y_4775_ = v_array_4790_;
v___y_4776_ = v___y_4788_;
v___y_4777_ = v_stop_4803_;
goto v___jp_4769_;
}
}
}
}
v___jp_4805_:
{
uint32_t v___x_4813_; uint8_t v___x_4814_; 
v___x_4813_ = 97;
v___x_4814_ = lean_uint32_dec_le(v___x_4813_, v___y_4807_);
if (v___x_4814_ == 0)
{
v___y_4786_ = v___y_4809_;
v___y_4787_ = v___y_4810_;
v___y_4788_ = v___y_4812_;
v___y_4789_ = v___y_4806_;
v_array_4790_ = v___y_4808_;
v_idx_4791_ = v___y_4811_;
goto v___jp_4785_;
}
else
{
uint32_t v___x_4815_; uint8_t v___x_4816_; 
v___x_4815_ = 122;
v___x_4816_ = lean_uint32_dec_le(v___y_4807_, v___x_4815_);
if (v___x_4816_ == 0)
{
v___y_4786_ = v___y_4809_;
v___y_4787_ = v___y_4810_;
v___y_4788_ = v___y_4812_;
v___y_4789_ = v___y_4806_;
v_array_4790_ = v___y_4808_;
v_idx_4791_ = v___y_4811_;
goto v___jp_4785_;
}
else
{
lean_dec(v___y_4811_);
lean_dec_ref(v___y_4810_);
lean_dec_ref(v___y_4808_);
v_pos_4569_ = v___y_4806_;
goto v___jp_4568_;
}
}
}
v___jp_4817_:
{
uint32_t v___x_4825_; uint8_t v___x_4826_; 
v___x_4825_ = 65;
v___x_4826_ = lean_uint32_dec_le(v___x_4825_, v___y_4819_);
if (v___x_4826_ == 0)
{
v___y_4806_ = v___y_4818_;
v___y_4807_ = v___y_4819_;
v___y_4808_ = v___y_4820_;
v___y_4809_ = v___y_4821_;
v___y_4810_ = v___y_4822_;
v___y_4811_ = v___y_4823_;
v___y_4812_ = v___y_4824_;
goto v___jp_4805_;
}
else
{
uint32_t v___x_4827_; uint8_t v___x_4828_; 
v___x_4827_ = 90;
v___x_4828_ = lean_uint32_dec_le(v___y_4819_, v___x_4827_);
if (v___x_4828_ == 0)
{
v___y_4806_ = v___y_4818_;
v___y_4807_ = v___y_4819_;
v___y_4808_ = v___y_4820_;
v___y_4809_ = v___y_4821_;
v___y_4810_ = v___y_4822_;
v___y_4811_ = v___y_4823_;
v___y_4812_ = v___y_4824_;
goto v___jp_4805_;
}
else
{
lean_dec(v___y_4823_);
lean_dec_ref(v___y_4822_);
lean_dec_ref(v___y_4820_);
v_pos_4569_ = v___y_4818_;
goto v___jp_4568_;
}
}
}
v___jp_4829_:
{
lean_object* v___x_4838_; lean_object* v___x_4839_; uint8_t v___x_4840_; 
lean_inc_ref(v___y_4831_);
v___x_4838_ = l_ByteArray_toByteSlice(v___y_4831_, v_lower_4836_, v_upper_4837_);
v___x_4839_ = l_ByteSlice_size(v___x_4838_);
v___x_4840_ = lean_nat_dec_eq(v___x_4839_, v___y_4833_);
lean_dec(v___x_4839_);
if (v___x_4840_ == 0)
{
v___y_4786_ = v___y_4832_;
v___y_4787_ = v___x_4838_;
v___y_4788_ = v___y_4835_;
v___y_4789_ = v___y_4830_;
v_array_4790_ = v___y_4831_;
v_idx_4791_ = v___y_4834_;
goto v___jp_4785_;
}
else
{
lean_object* v___x_4841_; uint8_t v___x_4842_; 
v___x_4841_ = lean_byte_array_size(v___y_4831_);
v___x_4842_ = lean_nat_dec_lt(v___y_4834_, v___x_4841_);
if (v___x_4842_ == 0)
{
v___y_4786_ = v___y_4832_;
v___y_4787_ = v___x_4838_;
v___y_4788_ = v___y_4835_;
v___y_4789_ = v___y_4830_;
v_array_4790_ = v___y_4831_;
v_idx_4791_ = v___y_4834_;
goto v___jp_4785_;
}
else
{
uint8_t v___x_4843_; uint32_t v___x_4844_; uint32_t v___x_4845_; uint8_t v___x_4846_; 
v___x_4843_ = lean_byte_array_fget(v___y_4831_, v___y_4834_);
v___x_4844_ = lean_uint8_to_uint32(v___x_4843_);
v___x_4845_ = 33;
v___x_4846_ = lean_uint32_dec_eq(v___x_4844_, v___x_4845_);
if (v___x_4846_ == 0)
{
uint32_t v___x_4847_; uint8_t v___x_4848_; 
v___x_4847_ = 35;
v___x_4848_ = lean_uint32_dec_eq(v___x_4844_, v___x_4847_);
if (v___x_4848_ == 0)
{
uint32_t v___x_4849_; uint8_t v___x_4850_; 
v___x_4849_ = 36;
v___x_4850_ = lean_uint32_dec_eq(v___x_4844_, v___x_4849_);
if (v___x_4850_ == 0)
{
uint32_t v___x_4851_; uint8_t v___x_4852_; 
v___x_4851_ = 37;
v___x_4852_ = lean_uint32_dec_eq(v___x_4844_, v___x_4851_);
if (v___x_4852_ == 0)
{
uint32_t v___x_4853_; uint8_t v___x_4854_; 
v___x_4853_ = 38;
v___x_4854_ = lean_uint32_dec_eq(v___x_4844_, v___x_4853_);
if (v___x_4854_ == 0)
{
uint32_t v___x_4855_; uint8_t v___x_4856_; 
v___x_4855_ = 39;
v___x_4856_ = lean_uint32_dec_eq(v___x_4844_, v___x_4855_);
if (v___x_4856_ == 0)
{
uint32_t v___x_4857_; uint8_t v___x_4858_; 
v___x_4857_ = 42;
v___x_4858_ = lean_uint32_dec_eq(v___x_4844_, v___x_4857_);
if (v___x_4858_ == 0)
{
uint32_t v___x_4859_; uint8_t v___x_4860_; 
v___x_4859_ = 43;
v___x_4860_ = lean_uint32_dec_eq(v___x_4844_, v___x_4859_);
if (v___x_4860_ == 0)
{
uint32_t v___x_4861_; uint8_t v___x_4862_; 
v___x_4861_ = 45;
v___x_4862_ = lean_uint32_dec_eq(v___x_4844_, v___x_4861_);
if (v___x_4862_ == 0)
{
uint32_t v___x_4863_; uint8_t v___x_4864_; 
v___x_4863_ = 46;
v___x_4864_ = lean_uint32_dec_eq(v___x_4844_, v___x_4863_);
if (v___x_4864_ == 0)
{
uint32_t v___x_4865_; uint8_t v___x_4866_; 
v___x_4865_ = 94;
v___x_4866_ = lean_uint32_dec_eq(v___x_4844_, v___x_4865_);
if (v___x_4866_ == 0)
{
uint32_t v___x_4867_; uint8_t v___x_4868_; 
v___x_4867_ = 95;
v___x_4868_ = lean_uint32_dec_eq(v___x_4844_, v___x_4867_);
if (v___x_4868_ == 0)
{
uint32_t v___x_4869_; uint8_t v___x_4870_; 
v___x_4869_ = 96;
v___x_4870_ = lean_uint32_dec_eq(v___x_4844_, v___x_4869_);
if (v___x_4870_ == 0)
{
uint32_t v___x_4871_; uint8_t v___x_4872_; 
v___x_4871_ = 124;
v___x_4872_ = lean_uint32_dec_eq(v___x_4844_, v___x_4871_);
if (v___x_4872_ == 0)
{
uint32_t v___x_4873_; uint8_t v___x_4874_; 
v___x_4873_ = 126;
v___x_4874_ = lean_uint32_dec_eq(v___x_4844_, v___x_4873_);
if (v___x_4874_ == 0)
{
uint32_t v___x_4875_; uint8_t v___x_4876_; 
v___x_4875_ = 48;
v___x_4876_ = lean_uint32_dec_le(v___x_4875_, v___x_4844_);
if (v___x_4876_ == 0)
{
v___y_4818_ = v___y_4830_;
v___y_4819_ = v___x_4844_;
v___y_4820_ = v___y_4831_;
v___y_4821_ = v___y_4832_;
v___y_4822_ = v___x_4838_;
v___y_4823_ = v___y_4834_;
v___y_4824_ = v___y_4835_;
goto v___jp_4817_;
}
else
{
uint32_t v___x_4877_; uint8_t v___x_4878_; 
v___x_4877_ = 57;
v___x_4878_ = lean_uint32_dec_le(v___x_4844_, v___x_4877_);
if (v___x_4878_ == 0)
{
v___y_4818_ = v___y_4830_;
v___y_4819_ = v___x_4844_;
v___y_4820_ = v___y_4831_;
v___y_4821_ = v___y_4832_;
v___y_4822_ = v___x_4838_;
v___y_4823_ = v___y_4834_;
v___y_4824_ = v___y_4835_;
goto v___jp_4817_;
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___x_4838_);
lean_dec(v___y_4834_);
lean_dec_ref(v___y_4831_);
v_pos_4569_ = v___y_4830_;
goto v___jp_4568_;
}
}
}
}
v___jp_4879_:
{
uint8_t v___x_4888_; 
v___x_4888_ = lean_nat_dec_le(v___y_4885_, v___y_4882_);
if (v___x_4888_ == 0)
{
v___y_4830_ = v___y_4880_;
v___y_4831_ = v___y_4881_;
v___y_4832_ = v___y_4883_;
v___y_4833_ = v___y_4884_;
v___y_4834_ = v___y_4885_;
v___y_4835_ = v___y_4886_;
v_lower_4836_ = v___y_4887_;
v_upper_4837_ = v___y_4882_;
goto v___jp_4829_;
}
else
{
lean_dec(v___y_4882_);
lean_inc(v___y_4885_);
v___y_4830_ = v___y_4880_;
v___y_4831_ = v___y_4881_;
v___y_4832_ = v___y_4883_;
v___y_4833_ = v___y_4884_;
v___y_4834_ = v___y_4885_;
v___y_4835_ = v___y_4886_;
v_lower_4836_ = v___y_4887_;
v_upper_4837_ = v___y_4885_;
goto v___jp_4829_;
}
}
v___jp_4889_:
{
uint8_t v___x_4897_; 
v___x_4897_ = lean_nat_dec_eq(v___y_4895_, v___y_4891_);
if (v___x_4897_ == 0)
{
lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; uint8_t v___x_4901_; 
lean_dec_ref(v___y_4894_);
lean_inc(v___y_4895_);
lean_inc_ref(v___y_4890_);
v___x_4898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4898_, 0, v___y_4890_);
lean_ctor_set(v___x_4898_, 1, v___y_4895_);
v___x_4899_ = lean_unsigned_to_nat(0u);
v___x_4900_ = lean_byte_array_size(v___y_4890_);
v___x_4901_ = lean_nat_dec_le(v___y_4891_, v___x_4899_);
if (v___x_4901_ == 0)
{
v___y_4880_ = v___x_4898_;
v___y_4881_ = v___y_4890_;
v___y_4882_ = v___x_4900_;
v___y_4883_ = v___y_4892_;
v___y_4884_ = v___y_4893_;
v___y_4885_ = v___y_4895_;
v___y_4886_ = v___y_4896_;
v___y_4887_ = v___y_4891_;
goto v___jp_4879_;
}
else
{
lean_dec(v___y_4891_);
v___y_4880_ = v___x_4898_;
v___y_4881_ = v___y_4890_;
v___y_4882_ = v___x_4900_;
v___y_4883_ = v___y_4892_;
v___y_4884_ = v___y_4893_;
v___y_4885_ = v___y_4895_;
v___y_4886_ = v___y_4896_;
v___y_4887_ = v___x_4899_;
goto v___jp_4879_;
}
}
else
{
lean_object* v___x_4902_; lean_object* v___x_4903_; 
lean_dec(v___y_4895_);
lean_dec(v___y_4891_);
lean_dec_ref(v___y_4890_);
v___x_4902_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4903_, 0, v___y_4894_);
lean_ctor_set(v___x_4903_, 1, v___x_4902_);
return v___x_4903_;
}
}
v___jp_4904_:
{
lean_object* v___x_4913_; uint8_t v___x_4914_; 
v___x_4913_ = lean_byte_array_size(v___y_4906_);
v___x_4914_ = lean_nat_dec_le(v___x_4913_, v___y_4912_);
if (v___x_4914_ == 0)
{
lean_dec(v___y_4907_);
v___y_4890_ = v___y_4906_;
v___y_4891_ = v___y_4905_;
v___y_4892_ = v___y_4908_;
v___y_4893_ = v___y_4909_;
v___y_4894_ = v___y_4910_;
v___y_4895_ = v___y_4912_;
v___y_4896_ = v___y_4911_;
goto v___jp_4889_;
}
else
{
uint8_t v___x_4915_; 
v___x_4915_ = lean_nat_dec_lt(v___y_4912_, v___y_4907_);
lean_dec(v___y_4907_);
if (v___x_4915_ == 0)
{
v___y_4890_ = v___y_4906_;
v___y_4891_ = v___y_4905_;
v___y_4892_ = v___y_4908_;
v___y_4893_ = v___y_4909_;
v___y_4894_ = v___y_4910_;
v___y_4895_ = v___y_4912_;
v___y_4896_ = v___y_4911_;
goto v___jp_4889_;
}
else
{
lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; 
lean_dec_ref(v___y_4910_);
lean_dec(v___y_4905_);
v___x_4916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4916_, 0, v___y_4906_);
lean_ctor_set(v___x_4916_, 1, v___y_4912_);
v___x_4917_ = lean_box(0);
v___x_4918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4918_, 0, v___x_4916_);
lean_ctor_set(v___x_4918_, 1, v___x_4917_);
return v___x_4918_;
}
}
}
v___jp_4919_:
{
uint8_t v___x_4928_; 
v___x_4928_ = lean_nat_dec_le(v___y_4921_, v___y_4927_);
if (v___x_4928_ == 0)
{
lean_dec(v___y_4927_);
lean_inc(v___y_4921_);
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___y_4921_;
goto v___jp_4904_;
}
else
{
lean_object* v___x_4929_; uint8_t v___x_4930_; 
v___x_4929_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4930_ = lean_nat_dec_lt(v___y_4927_, v___x_4929_);
if (v___x_4930_ == 0)
{
lean_dec(v___y_4927_);
lean_inc(v___y_4921_);
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___y_4921_;
goto v___jp_4904_;
}
else
{
size_t v___x_4931_; size_t v___x_4932_; size_t v___x_4933_; lean_object* v___x_4934_; 
v___x_4931_ = lean_usize_of_nat(v___y_4921_);
v___x_4932_ = lean_usize_of_nat(v___y_4927_);
lean_dec(v___y_4927_);
v___x_4933_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4920_, v___x_4931_, v___x_4932_);
v___x_4934_ = lean_usize_to_nat(v___x_4933_);
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___x_4934_;
goto v___jp_4904_;
}
}
}
v___jp_4935_:
{
lean_object* v_maxHeaderNameLength_4937_; lean_object* v_maxHeaderValueLength_4938_; lean_object* v_maxSpaceSequence_4939_; lean_object* v_array_4940_; lean_object* v_idx_4941_; lean_object* v_stop_4942_; lean_object* v___x_4943_; uint8_t v___x_4944_; 
v_maxHeaderNameLength_4937_ = lean_ctor_get(v_limits_4566_, 8);
v_maxHeaderValueLength_4938_ = lean_ctor_get(v_limits_4566_, 9);
v_maxSpaceSequence_4939_ = lean_ctor_get(v_limits_4566_, 10);
v_array_4940_ = lean_ctor_get(v_pos_4936_, 0);
lean_inc_ref(v_array_4940_);
v_idx_4941_ = lean_ctor_get(v_pos_4936_, 1);
lean_inc(v_idx_4941_);
v_stop_4942_ = lean_nat_add(v_idx_4941_, v_maxHeaderNameLength_4937_);
v___x_4943_ = lean_byte_array_size(v_array_4940_);
v___x_4944_ = lean_nat_dec_le(v_stop_4942_, v___x_4943_);
if (v___x_4944_ == 0)
{
v___y_4920_ = v_array_4940_;
v___y_4921_ = v_idx_4941_;
v___y_4922_ = v_stop_4942_;
v___y_4923_ = v_maxSpaceSequence_4939_;
v___y_4924_ = v_maxHeaderNameLength_4937_;
v___y_4925_ = v_pos_4936_;
v___y_4926_ = v_maxHeaderValueLength_4938_;
v___y_4927_ = v___x_4943_;
goto v___jp_4919_;
}
else
{
lean_inc(v_stop_4942_);
v___y_4920_ = v_array_4940_;
v___y_4921_ = v_idx_4941_;
v___y_4922_ = v_stop_4942_;
v___y_4923_ = v_maxSpaceSequence_4939_;
v___y_4924_ = v_maxHeaderNameLength_4937_;
v___y_4925_ = v_pos_4936_;
v___y_4926_ = v_maxHeaderValueLength_4938_;
v___y_4927_ = v_stop_4942_;
goto v___jp_4919_;
}
}
v___jp_4945_:
{
lean_object* v___x_4947_; lean_object* v___x_4948_; 
v___x_4947_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4948_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4947_, v_pos_4946_);
if (lean_obj_tag(v___x_4948_) == 0)
{
lean_object* v_pos_4949_; lean_object* v___x_4951_; uint8_t v_isShared_4952_; uint8_t v_isSharedCheck_4957_; 
v_pos_4949_ = lean_ctor_get(v___x_4948_, 0);
v_isSharedCheck_4957_ = !lean_is_exclusive(v___x_4948_);
if (v_isSharedCheck_4957_ == 0)
{
lean_object* v_unused_4958_; 
v_unused_4958_ = lean_ctor_get(v___x_4948_, 1);
lean_dec(v_unused_4958_);
v___x_4951_ = v___x_4948_;
v_isShared_4952_ = v_isSharedCheck_4957_;
goto v_resetjp_4950_;
}
else
{
lean_inc(v_pos_4949_);
lean_dec(v___x_4948_);
v___x_4951_ = lean_box(0);
v_isShared_4952_ = v_isSharedCheck_4957_;
goto v_resetjp_4950_;
}
v_resetjp_4950_:
{
lean_object* v___x_4953_; lean_object* v___x_4955_; 
v___x_4953_ = lean_box(0);
if (v_isShared_4952_ == 0)
{
lean_ctor_set(v___x_4951_, 1, v___x_4953_);
v___x_4955_ = v___x_4951_;
goto v_reusejp_4954_;
}
else
{
lean_object* v_reuseFailAlloc_4956_; 
v_reuseFailAlloc_4956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4956_, 0, v_pos_4949_);
lean_ctor_set(v_reuseFailAlloc_4956_, 1, v___x_4953_);
v___x_4955_ = v_reuseFailAlloc_4956_;
goto v_reusejp_4954_;
}
v_reusejp_4954_:
{
return v___x_4955_;
}
}
}
else
{
lean_object* v_pos_4959_; lean_object* v_err_4960_; lean_object* v___x_4962_; uint8_t v_isShared_4963_; uint8_t v_isSharedCheck_4967_; 
v_pos_4959_ = lean_ctor_get(v___x_4948_, 0);
v_err_4960_ = lean_ctor_get(v___x_4948_, 1);
v_isSharedCheck_4967_ = !lean_is_exclusive(v___x_4948_);
if (v_isSharedCheck_4967_ == 0)
{
v___x_4962_ = v___x_4948_;
v_isShared_4963_ = v_isSharedCheck_4967_;
goto v_resetjp_4961_;
}
else
{
lean_inc(v_err_4960_);
lean_inc(v_pos_4959_);
lean_dec(v___x_4948_);
v___x_4962_ = lean_box(0);
v_isShared_4963_ = v_isSharedCheck_4967_;
goto v_resetjp_4961_;
}
v_resetjp_4961_:
{
lean_object* v___x_4965_; 
if (v_isShared_4963_ == 0)
{
v___x_4965_ = v___x_4962_;
goto v_reusejp_4964_;
}
else
{
lean_object* v_reuseFailAlloc_4966_; 
v_reuseFailAlloc_4966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4966_, 0, v_pos_4959_);
lean_ctor_set(v_reuseFailAlloc_4966_, 1, v_err_4960_);
v___x_4965_ = v_reuseFailAlloc_4966_;
goto v_reusejp_4964_;
}
v_reusejp_4964_:
{
return v___x_4965_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object* v_limits_4977_, lean_object* v_a_4978_){
_start:
{
lean_object* v_res_4979_; 
v_res_4979_ = l_Std_Http_Protocol_H1_parseHeaderField(v_limits_4977_, v_a_4978_);
lean_dec_ref(v_limits_4977_);
return v_res_4979_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object* v_limits_4980_, lean_object* v_a_4981_){
_start:
{
lean_object* v___y_4983_; lean_object* v___y_4984_; lean_object* v_pos_4994_; lean_object* v_res_4995_; lean_object* v_pos_5024_; lean_object* v___y_5028_; lean_object* v___y_5029_; lean_object* v___y_5030_; lean_object* v___y_5041_; lean_object* v___y_5042_; lean_object* v___y_5043_; lean_object* v___y_5044_; lean_object* v___y_5052_; lean_object* v___y_5053_; lean_object* v___y_5054_; lean_object* v___y_5055_; lean_object* v___y_5056_; lean_object* v_pos_5065_; lean_object* v_maxHeaderValueLength_5068_; lean_object* v_maxSpaceSequence_5069_; lean_object* v_array_5071_; lean_object* v_idx_5072_; lean_object* v_res_5073_; lean_object* v___y_5078_; lean_object* v___y_5079_; lean_object* v_lower_5080_; lean_object* v_upper_5081_; lean_object* v___y_5087_; lean_object* v___y_5088_; lean_object* v___y_5089_; lean_object* v___y_5090_; lean_object* v___y_5091_; lean_object* v___y_5094_; lean_object* v___y_5095_; lean_object* v___y_5096_; lean_object* v___y_5102_; lean_object* v___y_5103_; lean_object* v___y_5104_; lean_object* v___y_5105_; lean_object* v___y_5115_; lean_object* v___y_5116_; lean_object* v___y_5117_; lean_object* v___y_5118_; lean_object* v_array_5127_; lean_object* v_idx_5128_; lean_object* v_array_5132_; lean_object* v_idx_5133_; lean_object* v___x_5135_; uint8_t v_isShared_5136_; uint8_t v_isSharedCheck_5170_; 
v_maxHeaderValueLength_5068_ = lean_ctor_get(v_limits_4980_, 9);
v_maxSpaceSequence_5069_ = lean_ctor_get(v_limits_4980_, 10);
v_array_5132_ = lean_ctor_get(v_a_4981_, 0);
v_idx_5133_ = lean_ctor_get(v_a_4981_, 1);
v_isSharedCheck_5170_ = !lean_is_exclusive(v_a_4981_);
if (v_isSharedCheck_5170_ == 0)
{
v___x_5135_ = v_a_4981_;
v_isShared_5136_ = v_isSharedCheck_5170_;
goto v_resetjp_5134_;
}
else
{
lean_inc(v_idx_5133_);
lean_inc(v_array_5132_);
lean_dec(v_a_4981_);
v___x_5135_ = lean_box(0);
v_isShared_5136_ = v_isSharedCheck_5170_;
goto v_resetjp_5134_;
}
v___jp_4982_:
{
lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; 
v___x_4985_ = lean_unsigned_to_nat(0u);
v___x_4986_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4987_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___y_4984_, v___x_4985_, v___x_4986_);
lean_dec_ref(v___y_4984_);
v___x_4988_ = lean_string_utf8_byte_size(v___x_4987_);
v___x_4989_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4989_, 0, v___x_4987_);
lean_ctor_set(v___x_4989_, 1, v___x_4985_);
lean_ctor_set(v___x_4989_, 2, v___x_4988_);
v___x_4990_ = l_String_Slice_trimAscii(v___x_4989_);
v___x_4991_ = l_String_Slice_toString(v___x_4990_);
lean_dec_ref(v___x_4990_);
v___x_4992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4992_, 0, v___y_4983_);
lean_ctor_set(v___x_4992_, 1, v___x_4991_);
return v___x_4992_;
}
v___jp_4993_:
{
lean_object* v___x_4996_; 
v___x_4996_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4980_, v_res_4995_, v_pos_4994_);
if (lean_obj_tag(v___x_4996_) == 0)
{
lean_object* v_pos_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
v_pos_4997_ = lean_ctor_get(v___x_4996_, 0);
lean_inc(v_pos_4997_);
lean_dec_ref_known(v___x_4996_, 2);
v___x_4998_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4999_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4998_, v_pos_4997_);
if (lean_obj_tag(v___x_4999_) == 0)
{
if (lean_obj_tag(v_res_4995_) == 0)
{
lean_object* v_pos_5000_; lean_object* v___x_5001_; 
v_pos_5000_ = lean_ctor_get(v___x_4999_, 0);
lean_inc(v_pos_5000_);
lean_dec_ref_known(v___x_4999_, 2);
v___x_5001_ = l_ByteArray_empty;
v___y_4983_ = v_pos_5000_;
v___y_4984_ = v___x_5001_;
goto v___jp_4982_;
}
else
{
lean_object* v_pos_5002_; lean_object* v_val_5003_; lean_object* v___x_5004_; 
v_pos_5002_ = lean_ctor_get(v___x_4999_, 0);
lean_inc(v_pos_5002_);
lean_dec_ref_known(v___x_4999_, 2);
v_val_5003_ = lean_ctor_get(v_res_4995_, 0);
lean_inc(v_val_5003_);
lean_dec_ref_known(v_res_4995_, 1);
v___x_5004_ = l_ByteSlice_toByteArray(v_val_5003_);
lean_dec(v_val_5003_);
v___y_4983_ = v_pos_5002_;
v___y_4984_ = v___x_5004_;
goto v___jp_4982_;
}
}
else
{
lean_object* v_pos_5005_; lean_object* v_err_5006_; lean_object* v___x_5008_; uint8_t v_isShared_5009_; uint8_t v_isSharedCheck_5013_; 
lean_dec(v_res_4995_);
v_pos_5005_ = lean_ctor_get(v___x_4999_, 0);
v_err_5006_ = lean_ctor_get(v___x_4999_, 1);
v_isSharedCheck_5013_ = !lean_is_exclusive(v___x_4999_);
if (v_isSharedCheck_5013_ == 0)
{
v___x_5008_ = v___x_4999_;
v_isShared_5009_ = v_isSharedCheck_5013_;
goto v_resetjp_5007_;
}
else
{
lean_inc(v_err_5006_);
lean_inc(v_pos_5005_);
lean_dec(v___x_4999_);
v___x_5008_ = lean_box(0);
v_isShared_5009_ = v_isSharedCheck_5013_;
goto v_resetjp_5007_;
}
v_resetjp_5007_:
{
lean_object* v___x_5011_; 
if (v_isShared_5009_ == 0)
{
v___x_5011_ = v___x_5008_;
goto v_reusejp_5010_;
}
else
{
lean_object* v_reuseFailAlloc_5012_; 
v_reuseFailAlloc_5012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5012_, 0, v_pos_5005_);
lean_ctor_set(v_reuseFailAlloc_5012_, 1, v_err_5006_);
v___x_5011_ = v_reuseFailAlloc_5012_;
goto v_reusejp_5010_;
}
v_reusejp_5010_:
{
return v___x_5011_;
}
}
}
}
else
{
lean_object* v_pos_5014_; lean_object* v_err_5015_; lean_object* v___x_5017_; uint8_t v_isShared_5018_; uint8_t v_isSharedCheck_5022_; 
lean_dec(v_res_4995_);
v_pos_5014_ = lean_ctor_get(v___x_4996_, 0);
v_err_5015_ = lean_ctor_get(v___x_4996_, 1);
v_isSharedCheck_5022_ = !lean_is_exclusive(v___x_4996_);
if (v_isSharedCheck_5022_ == 0)
{
v___x_5017_ = v___x_4996_;
v_isShared_5018_ = v_isSharedCheck_5022_;
goto v_resetjp_5016_;
}
else
{
lean_inc(v_err_5015_);
lean_inc(v_pos_5014_);
lean_dec(v___x_4996_);
v___x_5017_ = lean_box(0);
v_isShared_5018_ = v_isSharedCheck_5022_;
goto v_resetjp_5016_;
}
v_resetjp_5016_:
{
lean_object* v___x_5020_; 
if (v_isShared_5018_ == 0)
{
v___x_5020_ = v___x_5017_;
goto v_reusejp_5019_;
}
else
{
lean_object* v_reuseFailAlloc_5021_; 
v_reuseFailAlloc_5021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5021_, 0, v_pos_5014_);
lean_ctor_set(v_reuseFailAlloc_5021_, 1, v_err_5015_);
v___x_5020_ = v_reuseFailAlloc_5021_;
goto v_reusejp_5019_;
}
v_reusejp_5019_:
{
return v___x_5020_;
}
}
}
}
v___jp_5023_:
{
lean_object* v___x_5025_; lean_object* v___x_5026_; 
v___x_5025_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5026_, 0, v_pos_5024_);
lean_ctor_set(v___x_5026_, 1, v___x_5025_);
return v___x_5026_;
}
v___jp_5027_:
{
lean_object* v___x_5031_; lean_object* v___x_5032_; uint8_t v___x_5033_; 
lean_inc(v___y_5028_);
lean_inc_ref(v___y_5030_);
v___x_5031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5031_, 0, v___y_5030_);
lean_ctor_set(v___x_5031_, 1, v___y_5028_);
v___x_5032_ = lean_byte_array_size(v___y_5030_);
v___x_5033_ = lean_nat_dec_lt(v___y_5028_, v___x_5032_);
if (v___x_5033_ == 0)
{
lean_dec_ref(v___y_5030_);
lean_dec(v___y_5028_);
v_pos_4994_ = v___x_5031_;
v_res_4995_ = v___y_5029_;
goto v___jp_4993_;
}
else
{
uint8_t v___x_5034_; uint32_t v___x_5035_; uint32_t v___x_5036_; uint8_t v___x_5037_; 
v___x_5034_ = lean_byte_array_fget(v___y_5030_, v___y_5028_);
lean_dec(v___y_5028_);
lean_dec_ref(v___y_5030_);
v___x_5035_ = lean_uint8_to_uint32(v___x_5034_);
v___x_5036_ = 32;
v___x_5037_ = lean_uint32_dec_eq(v___x_5035_, v___x_5036_);
if (v___x_5037_ == 0)
{
uint32_t v___x_5038_; uint8_t v___x_5039_; 
v___x_5038_ = 9;
v___x_5039_ = lean_uint32_dec_eq(v___x_5035_, v___x_5038_);
if (v___x_5039_ == 0)
{
v_pos_4994_ = v___x_5031_;
v_res_4995_ = v___y_5029_;
goto v___jp_4993_;
}
else
{
lean_dec(v___y_5029_);
v_pos_5024_ = v___x_5031_;
goto v___jp_5023_;
}
}
else
{
lean_dec(v___y_5029_);
v_pos_5024_ = v___x_5031_;
goto v___jp_5023_;
}
}
}
v___jp_5040_:
{
lean_object* v___x_5045_; uint8_t v___x_5046_; 
v___x_5045_ = lean_byte_array_size(v___y_5042_);
v___x_5046_ = lean_nat_dec_le(v___x_5045_, v___y_5044_);
if (v___x_5046_ == 0)
{
lean_dec(v___y_5041_);
v___y_5028_ = v___y_5044_;
v___y_5029_ = v___y_5043_;
v___y_5030_ = v___y_5042_;
goto v___jp_5027_;
}
else
{
uint8_t v___x_5047_; 
v___x_5047_ = lean_nat_dec_lt(v___y_5044_, v___y_5041_);
lean_dec(v___y_5041_);
if (v___x_5047_ == 0)
{
v___y_5028_ = v___y_5044_;
v___y_5029_ = v___y_5043_;
v___y_5030_ = v___y_5042_;
goto v___jp_5027_;
}
else
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
lean_dec(v___y_5043_);
v___x_5048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5048_, 0, v___y_5042_);
lean_ctor_set(v___x_5048_, 1, v___y_5044_);
v___x_5049_ = lean_box(0);
v___x_5050_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5050_, 0, v___x_5048_);
lean_ctor_set(v___x_5050_, 1, v___x_5049_);
return v___x_5050_;
}
}
}
v___jp_5051_:
{
uint8_t v___x_5057_; 
v___x_5057_ = lean_nat_dec_le(v___y_5053_, v___y_5056_);
if (v___x_5057_ == 0)
{
lean_dec(v___y_5056_);
v___y_5041_ = v___y_5052_;
v___y_5042_ = v___y_5055_;
v___y_5043_ = v___y_5054_;
v___y_5044_ = v___y_5053_;
goto v___jp_5040_;
}
else
{
lean_object* v___x_5058_; uint8_t v___x_5059_; 
v___x_5058_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5059_ = lean_nat_dec_lt(v___y_5056_, v___x_5058_);
if (v___x_5059_ == 0)
{
lean_dec(v___y_5056_);
v___y_5041_ = v___y_5052_;
v___y_5042_ = v___y_5055_;
v___y_5043_ = v___y_5054_;
v___y_5044_ = v___y_5053_;
goto v___jp_5040_;
}
else
{
size_t v___x_5060_; size_t v___x_5061_; size_t v___x_5062_; lean_object* v___x_5063_; 
v___x_5060_ = lean_usize_of_nat(v___y_5053_);
lean_dec(v___y_5053_);
v___x_5061_ = lean_usize_of_nat(v___y_5056_);
lean_dec(v___y_5056_);
v___x_5062_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5055_, v___x_5060_, v___x_5061_);
v___x_5063_ = lean_usize_to_nat(v___x_5062_);
v___y_5041_ = v___y_5052_;
v___y_5042_ = v___y_5055_;
v___y_5043_ = v___y_5054_;
v___y_5044_ = v___x_5063_;
goto v___jp_5040_;
}
}
}
v___jp_5064_:
{
lean_object* v___x_5066_; lean_object* v___x_5067_; 
v___x_5066_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5067_, 0, v_pos_5065_);
lean_ctor_set(v___x_5067_, 1, v___x_5066_);
return v___x_5067_;
}
v___jp_5070_:
{
lean_object* v_stop_5074_; lean_object* v___x_5075_; uint8_t v___x_5076_; 
v_stop_5074_ = lean_nat_add(v_idx_5072_, v_maxSpaceSequence_5069_);
v___x_5075_ = lean_byte_array_size(v_array_5071_);
v___x_5076_ = lean_nat_dec_le(v_stop_5074_, v___x_5075_);
if (v___x_5076_ == 0)
{
v___y_5052_ = v_stop_5074_;
v___y_5053_ = v_idx_5072_;
v___y_5054_ = v_res_5073_;
v___y_5055_ = v_array_5071_;
v___y_5056_ = v___x_5075_;
goto v___jp_5051_;
}
else
{
lean_inc(v_stop_5074_);
v___y_5052_ = v_stop_5074_;
v___y_5053_ = v_idx_5072_;
v___y_5054_ = v_res_5073_;
v___y_5055_ = v_array_5071_;
v___y_5056_ = v_stop_5074_;
goto v___jp_5051_;
}
}
v___jp_5077_:
{
lean_object* v_array_5082_; lean_object* v_idx_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; 
v_array_5082_ = lean_ctor_get(v___y_5078_, 0);
lean_inc_ref(v_array_5082_);
v_idx_5083_ = lean_ctor_get(v___y_5078_, 1);
lean_inc(v_idx_5083_);
lean_dec_ref(v___y_5078_);
v___x_5084_ = l_ByteArray_toByteSlice(v___y_5079_, v_lower_5080_, v_upper_5081_);
v___x_5085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5085_, 0, v___x_5084_);
v_array_5071_ = v_array_5082_;
v_idx_5072_ = v_idx_5083_;
v_res_5073_ = v___x_5085_;
goto v___jp_5070_;
}
v___jp_5086_:
{
uint8_t v___x_5092_; 
v___x_5092_ = lean_nat_dec_le(v___y_5088_, v___y_5089_);
if (v___x_5092_ == 0)
{
lean_dec(v___y_5088_);
v___y_5078_ = v___y_5087_;
v___y_5079_ = v___y_5090_;
v_lower_5080_ = v___y_5091_;
v_upper_5081_ = v___y_5089_;
goto v___jp_5077_;
}
else
{
lean_dec(v___y_5089_);
v___y_5078_ = v___y_5087_;
v___y_5079_ = v___y_5090_;
v_lower_5080_ = v___y_5091_;
v_upper_5081_ = v___y_5088_;
goto v___jp_5077_;
}
}
v___jp_5093_:
{
lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; uint8_t v___x_5100_; 
lean_inc(v___y_5095_);
lean_inc_ref(v___y_5096_);
v___x_5097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5097_, 0, v___y_5096_);
lean_ctor_set(v___x_5097_, 1, v___y_5095_);
v___x_5098_ = lean_unsigned_to_nat(0u);
v___x_5099_ = lean_byte_array_size(v___y_5096_);
v___x_5100_ = lean_nat_dec_le(v___y_5094_, v___x_5098_);
if (v___x_5100_ == 0)
{
v___y_5087_ = v___x_5097_;
v___y_5088_ = v___y_5095_;
v___y_5089_ = v___x_5099_;
v___y_5090_ = v___y_5096_;
v___y_5091_ = v___y_5094_;
goto v___jp_5086_;
}
else
{
lean_dec(v___y_5094_);
v___y_5087_ = v___x_5097_;
v___y_5088_ = v___y_5095_;
v___y_5089_ = v___x_5099_;
v___y_5090_ = v___y_5096_;
v___y_5091_ = v___x_5098_;
goto v___jp_5086_;
}
}
v___jp_5101_:
{
lean_object* v___x_5106_; uint8_t v___x_5107_; 
v___x_5106_ = lean_byte_array_size(v___y_5104_);
v___x_5107_ = lean_nat_dec_le(v___x_5106_, v___y_5105_);
if (v___x_5107_ == 0)
{
lean_dec(v___y_5103_);
v___y_5094_ = v___y_5102_;
v___y_5095_ = v___y_5105_;
v___y_5096_ = v___y_5104_;
goto v___jp_5093_;
}
else
{
uint8_t v___x_5108_; 
v___x_5108_ = lean_nat_dec_lt(v___y_5105_, v___y_5103_);
lean_dec(v___y_5103_);
if (v___x_5108_ == 0)
{
v___y_5094_ = v___y_5102_;
v___y_5095_ = v___y_5105_;
v___y_5096_ = v___y_5104_;
goto v___jp_5093_;
}
else
{
uint8_t v___x_5109_; 
v___x_5109_ = lean_nat_dec_eq(v___y_5102_, v___y_5105_);
lean_dec(v___y_5102_);
if (v___x_5109_ == 0)
{
lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; 
v___x_5110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5110_, 0, v___y_5104_);
lean_ctor_set(v___x_5110_, 1, v___y_5105_);
v___x_5111_ = lean_box(0);
v___x_5112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5112_, 0, v___x_5110_);
lean_ctor_set(v___x_5112_, 1, v___x_5111_);
return v___x_5112_;
}
else
{
lean_object* v___x_5113_; 
v___x_5113_ = lean_box(0);
v_array_5071_ = v___y_5104_;
v_idx_5072_ = v___y_5105_;
v_res_5073_ = v___x_5113_;
goto v___jp_5070_;
}
}
}
}
v___jp_5114_:
{
uint8_t v___x_5119_; 
v___x_5119_ = lean_nat_dec_le(v___y_5115_, v___y_5118_);
if (v___x_5119_ == 0)
{
lean_dec(v___y_5118_);
lean_inc(v___y_5115_);
v___y_5102_ = v___y_5115_;
v___y_5103_ = v___y_5116_;
v___y_5104_ = v___y_5117_;
v___y_5105_ = v___y_5115_;
goto v___jp_5101_;
}
else
{
lean_object* v___x_5120_; uint8_t v___x_5121_; 
v___x_5120_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5121_ = lean_nat_dec_lt(v___y_5118_, v___x_5120_);
if (v___x_5121_ == 0)
{
lean_dec(v___y_5118_);
lean_inc(v___y_5115_);
v___y_5102_ = v___y_5115_;
v___y_5103_ = v___y_5116_;
v___y_5104_ = v___y_5117_;
v___y_5105_ = v___y_5115_;
goto v___jp_5101_;
}
else
{
size_t v___x_5122_; size_t v___x_5123_; size_t v___x_5124_; lean_object* v___x_5125_; 
v___x_5122_ = lean_usize_of_nat(v___y_5115_);
v___x_5123_ = lean_usize_of_nat(v___y_5118_);
lean_dec(v___y_5118_);
v___x_5124_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_5117_, v___x_5122_, v___x_5123_);
v___x_5125_ = lean_usize_to_nat(v___x_5124_);
v___y_5102_ = v___y_5115_;
v___y_5103_ = v___y_5116_;
v___y_5104_ = v___y_5117_;
v___y_5105_ = v___x_5125_;
goto v___jp_5101_;
}
}
}
v___jp_5126_:
{
lean_object* v_stop_5129_; lean_object* v___x_5130_; uint8_t v___x_5131_; 
v_stop_5129_ = lean_nat_add(v_idx_5128_, v_maxHeaderValueLength_5068_);
v___x_5130_ = lean_byte_array_size(v_array_5127_);
v___x_5131_ = lean_nat_dec_le(v_stop_5129_, v___x_5130_);
if (v___x_5131_ == 0)
{
v___y_5115_ = v_idx_5128_;
v___y_5116_ = v_stop_5129_;
v___y_5117_ = v_array_5127_;
v___y_5118_ = v___x_5130_;
goto v___jp_5114_;
}
else
{
lean_inc(v_stop_5129_);
v___y_5115_ = v_idx_5128_;
v___y_5116_ = v_stop_5129_;
v___y_5117_ = v_array_5127_;
v___y_5118_ = v_stop_5129_;
goto v___jp_5114_;
}
}
v_resetjp_5134_:
{
lean_object* v___y_5138_; lean_object* v_stop_5150_; lean_object* v___y_5152_; lean_object* v___y_5160_; lean_object* v___x_5168_; uint8_t v___x_5169_; 
v_stop_5150_ = lean_nat_add(v_idx_5133_, v_maxSpaceSequence_5069_);
v___x_5168_ = lean_byte_array_size(v_array_5132_);
v___x_5169_ = lean_nat_dec_le(v_stop_5150_, v___x_5168_);
if (v___x_5169_ == 0)
{
v___y_5160_ = v___x_5168_;
goto v___jp_5159_;
}
else
{
lean_inc(v_stop_5150_);
v___y_5160_ = v_stop_5150_;
goto v___jp_5159_;
}
v___jp_5137_:
{
lean_object* v___x_5139_; uint8_t v___x_5140_; 
v___x_5139_ = lean_byte_array_size(v_array_5132_);
v___x_5140_ = lean_nat_dec_lt(v___y_5138_, v___x_5139_);
if (v___x_5140_ == 0)
{
lean_del_object(v___x_5135_);
v_array_5127_ = v_array_5132_;
v_idx_5128_ = v___y_5138_;
goto v___jp_5126_;
}
else
{
lean_object* v___x_5142_; 
lean_inc(v___y_5138_);
lean_inc_ref(v_array_5132_);
if (v_isShared_5136_ == 0)
{
lean_ctor_set(v___x_5135_, 1, v___y_5138_);
v___x_5142_ = v___x_5135_;
goto v_reusejp_5141_;
}
else
{
lean_object* v_reuseFailAlloc_5149_; 
v_reuseFailAlloc_5149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5149_, 0, v_array_5132_);
lean_ctor_set(v_reuseFailAlloc_5149_, 1, v___y_5138_);
v___x_5142_ = v_reuseFailAlloc_5149_;
goto v_reusejp_5141_;
}
v_reusejp_5141_:
{
uint8_t v___x_5143_; uint32_t v___x_5144_; uint32_t v___x_5145_; uint8_t v___x_5146_; 
v___x_5143_ = lean_byte_array_fget(v_array_5132_, v___y_5138_);
v___x_5144_ = lean_uint8_to_uint32(v___x_5143_);
v___x_5145_ = 32;
v___x_5146_ = lean_uint32_dec_eq(v___x_5144_, v___x_5145_);
if (v___x_5146_ == 0)
{
uint32_t v___x_5147_; uint8_t v___x_5148_; 
v___x_5147_ = 9;
v___x_5148_ = lean_uint32_dec_eq(v___x_5144_, v___x_5147_);
if (v___x_5148_ == 0)
{
lean_dec_ref(v___x_5142_);
v_array_5127_ = v_array_5132_;
v_idx_5128_ = v___y_5138_;
goto v___jp_5126_;
}
else
{
lean_dec(v___y_5138_);
lean_dec_ref(v_array_5132_);
v_pos_5065_ = v___x_5142_;
goto v___jp_5064_;
}
}
else
{
lean_dec(v___y_5138_);
lean_dec_ref(v_array_5132_);
v_pos_5065_ = v___x_5142_;
goto v___jp_5064_;
}
}
}
}
v___jp_5151_:
{
lean_object* v___x_5153_; uint8_t v___x_5154_; 
v___x_5153_ = lean_byte_array_size(v_array_5132_);
v___x_5154_ = lean_nat_dec_le(v___x_5153_, v___y_5152_);
if (v___x_5154_ == 0)
{
lean_dec(v_stop_5150_);
v___y_5138_ = v___y_5152_;
goto v___jp_5137_;
}
else
{
uint8_t v___x_5155_; 
v___x_5155_ = lean_nat_dec_lt(v___y_5152_, v_stop_5150_);
lean_dec(v_stop_5150_);
if (v___x_5155_ == 0)
{
v___y_5138_ = v___y_5152_;
goto v___jp_5137_;
}
else
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; 
lean_del_object(v___x_5135_);
v___x_5156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5156_, 0, v_array_5132_);
lean_ctor_set(v___x_5156_, 1, v___y_5152_);
v___x_5157_ = lean_box(0);
v___x_5158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5158_, 0, v___x_5156_);
lean_ctor_set(v___x_5158_, 1, v___x_5157_);
return v___x_5158_;
}
}
}
v___jp_5159_:
{
uint8_t v___x_5161_; 
v___x_5161_ = lean_nat_dec_le(v_idx_5133_, v___y_5160_);
if (v___x_5161_ == 0)
{
lean_dec(v___y_5160_);
v___y_5152_ = v_idx_5133_;
goto v___jp_5151_;
}
else
{
lean_object* v___x_5162_; uint8_t v___x_5163_; 
v___x_5162_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5163_ = lean_nat_dec_lt(v___y_5160_, v___x_5162_);
if (v___x_5163_ == 0)
{
lean_dec(v___y_5160_);
v___y_5152_ = v_idx_5133_;
goto v___jp_5151_;
}
else
{
size_t v___x_5164_; size_t v___x_5165_; size_t v___x_5166_; lean_object* v___x_5167_; 
v___x_5164_ = lean_usize_of_nat(v_idx_5133_);
lean_dec(v_idx_5133_);
v___x_5165_ = lean_usize_of_nat(v___y_5160_);
lean_dec(v___y_5160_);
v___x_5166_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5132_, v___x_5164_, v___x_5165_);
v___x_5167_ = lean_usize_to_nat(v___x_5166_);
v___y_5152_ = v___x_5167_;
goto v___jp_5151_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object* v_limits_5171_, lean_object* v_a_5172_){
_start:
{
lean_object* v_res_5173_; 
v_res_5173_ = l_Std_Http_Protocol_H1_parseObsFoldContinuation(v_limits_5171_, v_a_5172_);
lean_dec_ref(v_limits_5171_);
return v_res_5173_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object* v_a_5178_){
_start:
{
lean_object* v_array_5179_; lean_object* v_idx_5180_; lean_object* v___x_5181_; uint8_t v___x_5182_; 
v_array_5179_ = lean_ctor_get(v_a_5178_, 0);
v_idx_5180_ = lean_ctor_get(v_a_5178_, 1);
v___x_5181_ = lean_byte_array_size(v_array_5179_);
v___x_5182_ = lean_nat_dec_lt(v_idx_5180_, v___x_5181_);
if (v___x_5182_ == 0)
{
lean_object* v___x_5183_; lean_object* v___x_5184_; 
v___x_5183_ = lean_box(0);
v___x_5184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5184_, 0, v_a_5178_);
lean_ctor_set(v___x_5184_, 1, v___x_5183_);
return v___x_5184_;
}
else
{
uint8_t v___x_5185_; uint8_t v_got_5186_; uint8_t v___x_5187_; 
v___x_5185_ = 92;
v_got_5186_ = lean_byte_array_fget(v_array_5179_, v_idx_5180_);
v___x_5187_ = lean_uint8_dec_eq(v_got_5186_, v___x_5185_);
if (v___x_5187_ == 0)
{
lean_object* v___x_5188_; lean_object* v___x_5189_; 
v___x_5188_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1));
v___x_5189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5189_, 0, v_a_5178_);
lean_ctor_set(v___x_5189_, 1, v___x_5188_);
return v___x_5189_;
}
else
{
lean_object* v___x_5191_; uint8_t v_isShared_5192_; uint8_t v_isSharedCheck_5223_; 
lean_inc(v_idx_5180_);
lean_inc_ref(v_array_5179_);
v_isSharedCheck_5223_ = !lean_is_exclusive(v_a_5178_);
if (v_isSharedCheck_5223_ == 0)
{
lean_object* v_unused_5224_; lean_object* v_unused_5225_; 
v_unused_5224_ = lean_ctor_get(v_a_5178_, 1);
lean_dec(v_unused_5224_);
v_unused_5225_ = lean_ctor_get(v_a_5178_, 0);
lean_dec(v_unused_5225_);
v___x_5191_ = v_a_5178_;
v_isShared_5192_ = v_isSharedCheck_5223_;
goto v_resetjp_5190_;
}
else
{
lean_dec(v_a_5178_);
v___x_5191_ = lean_box(0);
v_isShared_5192_ = v_isSharedCheck_5223_;
goto v_resetjp_5190_;
}
v_resetjp_5190_:
{
lean_object* v___x_5193_; lean_object* v___x_5194_; uint8_t v___x_5195_; 
v___x_5193_ = lean_unsigned_to_nat(1u);
v___x_5194_ = lean_nat_add(v_idx_5180_, v___x_5193_);
lean_dec(v_idx_5180_);
v___x_5195_ = lean_nat_dec_lt(v___x_5194_, v___x_5181_);
if (v___x_5195_ == 0)
{
lean_object* v___x_5197_; 
if (v_isShared_5192_ == 0)
{
lean_ctor_set(v___x_5191_, 1, v___x_5194_);
v___x_5197_ = v___x_5191_;
goto v_reusejp_5196_;
}
else
{
lean_object* v_reuseFailAlloc_5200_; 
v_reuseFailAlloc_5200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5200_, 0, v_array_5179_);
lean_ctor_set(v_reuseFailAlloc_5200_, 1, v___x_5194_);
v___x_5197_ = v_reuseFailAlloc_5200_;
goto v_reusejp_5196_;
}
v_reusejp_5196_:
{
lean_object* v___x_5198_; lean_object* v___x_5199_; 
v___x_5198_ = lean_box(0);
v___x_5199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5199_, 0, v___x_5197_);
lean_ctor_set(v___x_5199_, 1, v___x_5198_);
return v___x_5199_;
}
}
else
{
uint8_t v___x_5201_; lean_object* v___x_5202_; lean_object* v___x_5204_; 
v___x_5201_ = lean_byte_array_fget(v_array_5179_, v___x_5194_);
v___x_5202_ = lean_nat_add(v___x_5194_, v___x_5193_);
lean_dec(v___x_5194_);
if (v_isShared_5192_ == 0)
{
lean_ctor_set(v___x_5191_, 1, v___x_5202_);
v___x_5204_ = v___x_5191_;
goto v_reusejp_5203_;
}
else
{
lean_object* v_reuseFailAlloc_5222_; 
v_reuseFailAlloc_5222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5222_, 0, v_array_5179_);
lean_ctor_set(v_reuseFailAlloc_5222_, 1, v___x_5202_);
v___x_5204_ = v_reuseFailAlloc_5222_;
goto v_reusejp_5203_;
}
v_reusejp_5203_:
{
lean_object* v___x_5205_; lean_object* v___x_5206_; uint32_t v___x_5207_; uint32_t v___x_5214_; uint8_t v___x_5215_; 
v___x_5205_ = lean_box(v___x_5201_);
lean_inc_ref(v___x_5204_);
v___x_5206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5206_, 0, v___x_5204_);
lean_ctor_set(v___x_5206_, 1, v___x_5205_);
v___x_5207_ = lean_uint8_to_uint32(v___x_5201_);
v___x_5214_ = 9;
v___x_5215_ = lean_uint32_dec_eq(v___x_5207_, v___x_5214_);
if (v___x_5215_ == 0)
{
uint32_t v___x_5216_; uint8_t v___x_5217_; 
v___x_5216_ = 32;
v___x_5217_ = lean_uint32_dec_eq(v___x_5207_, v___x_5216_);
if (v___x_5217_ == 0)
{
uint32_t v___x_5218_; uint8_t v___x_5219_; 
v___x_5218_ = 33;
v___x_5219_ = lean_uint32_dec_le(v___x_5218_, v___x_5207_);
if (v___x_5219_ == 0)
{
lean_dec_ref_known(v___x_5206_, 2);
goto v___jp_5208_;
}
else
{
uint32_t v___x_5220_; uint8_t v___x_5221_; 
v___x_5220_ = 126;
v___x_5221_ = lean_uint32_dec_le(v___x_5207_, v___x_5220_);
if (v___x_5221_ == 0)
{
lean_dec_ref_known(v___x_5206_, 2);
goto v___jp_5208_;
}
else
{
lean_dec_ref(v___x_5204_);
return v___x_5206_;
}
}
}
else
{
lean_dec_ref(v___x_5204_);
return v___x_5206_;
}
}
else
{
lean_dec_ref(v___x_5204_);
return v___x_5206_;
}
v___jp_5208_:
{
lean_object* v___x_5209_; lean_object* v___x_5210_; lean_object* v___x_5211_; lean_object* v___x_5212_; lean_object* v___x_5213_; 
v___x_5209_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5210_ = l_Char_quote(v___x_5207_);
v___x_5211_ = lean_string_append(v___x_5209_, v___x_5210_);
lean_dec_ref(v___x_5210_);
v___x_5212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5212_, 0, v___x_5211_);
v___x_5213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5213_, 0, v___x_5204_);
lean_ctor_set(v___x_5213_, 1, v___x_5212_);
return v___x_5213_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object* v_maxLength_5230_, lean_object* v_buf_5231_, lean_object* v_length_5232_, lean_object* v_a_5233_){
_start:
{
lean_object* v_array_5234_; lean_object* v_idx_5235_; lean_object* v___x_5236_; uint8_t v___x_5237_; 
v_array_5234_ = lean_ctor_get(v_a_5233_, 0);
v_idx_5235_ = lean_ctor_get(v_a_5233_, 1);
v___x_5236_ = lean_byte_array_size(v_array_5234_);
v___x_5237_ = lean_nat_dec_lt(v_idx_5235_, v___x_5236_);
if (v___x_5237_ == 0)
{
lean_object* v___x_5238_; lean_object* v___x_5239_; 
lean_dec(v_length_5232_);
lean_dec_ref(v_buf_5231_);
v___x_5238_ = lean_box(0);
v___x_5239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5239_, 0, v_a_5233_);
lean_ctor_set(v___x_5239_, 1, v___x_5238_);
return v___x_5239_;
}
else
{
lean_object* v___x_5241_; uint8_t v_isShared_5242_; uint8_t v_isSharedCheck_5316_; 
lean_inc(v_idx_5235_);
lean_inc_ref(v_array_5234_);
v_isSharedCheck_5316_ = !lean_is_exclusive(v_a_5233_);
if (v_isSharedCheck_5316_ == 0)
{
lean_object* v_unused_5317_; lean_object* v_unused_5318_; 
v_unused_5317_ = lean_ctor_get(v_a_5233_, 1);
lean_dec(v_unused_5317_);
v_unused_5318_ = lean_ctor_get(v_a_5233_, 0);
lean_dec(v_unused_5318_);
v___x_5241_ = v_a_5233_;
v_isShared_5242_ = v_isSharedCheck_5316_;
goto v_resetjp_5240_;
}
else
{
lean_dec(v_a_5233_);
v___x_5241_ = lean_box(0);
v_isShared_5242_ = v_isSharedCheck_5316_;
goto v_resetjp_5240_;
}
v_resetjp_5240_:
{
uint8_t v_c_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v_it_x27_5247_; 
v_c_5243_ = lean_byte_array_fget(v_array_5234_, v_idx_5235_);
v___x_5244_ = lean_unsigned_to_nat(1u);
v___x_5245_ = lean_nat_add(v_idx_5235_, v___x_5244_);
lean_dec(v_idx_5235_);
lean_inc(v___x_5245_);
lean_inc_ref(v_array_5234_);
if (v_isShared_5242_ == 0)
{
lean_ctor_set(v___x_5241_, 1, v___x_5245_);
v_it_x27_5247_ = v___x_5241_;
goto v_reusejp_5246_;
}
else
{
lean_object* v_reuseFailAlloc_5315_; 
v_reuseFailAlloc_5315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5315_, 0, v_array_5234_);
lean_ctor_set(v_reuseFailAlloc_5315_, 1, v___x_5245_);
v_it_x27_5247_ = v_reuseFailAlloc_5315_;
goto v_reusejp_5246_;
}
v_reusejp_5246_:
{
uint8_t v___x_5264_; uint8_t v___x_5265_; 
v___x_5264_ = 34;
v___x_5265_ = lean_uint8_dec_eq(v_c_5243_, v___x_5264_);
if (v___x_5265_ == 0)
{
uint8_t v___x_5266_; uint8_t v___x_5267_; 
v___x_5266_ = 92;
v___x_5267_ = lean_uint8_dec_eq(v_c_5243_, v___x_5266_);
if (v___x_5267_ == 0)
{
uint32_t v___x_5268_; uint32_t v___x_5274_; uint8_t v___x_5275_; 
lean_dec(v___x_5245_);
lean_dec_ref(v_array_5234_);
v___x_5268_ = lean_uint8_to_uint32(v_c_5243_);
v___x_5274_ = 9;
v___x_5275_ = lean_uint32_dec_eq(v___x_5268_, v___x_5274_);
if (v___x_5275_ == 0)
{
uint32_t v___x_5276_; uint8_t v___x_5277_; 
v___x_5276_ = 32;
v___x_5277_ = lean_uint32_dec_eq(v___x_5268_, v___x_5276_);
if (v___x_5277_ == 0)
{
uint32_t v___x_5278_; uint8_t v___x_5279_; 
v___x_5278_ = 33;
v___x_5279_ = lean_uint32_dec_eq(v___x_5268_, v___x_5278_);
if (v___x_5279_ == 0)
{
uint32_t v___x_5280_; uint8_t v___x_5281_; 
v___x_5280_ = 35;
v___x_5281_ = lean_uint32_dec_le(v___x_5280_, v___x_5268_);
if (v___x_5281_ == 0)
{
goto v___jp_5269_;
}
else
{
uint32_t v___x_5282_; uint8_t v___x_5283_; 
v___x_5282_ = 91;
v___x_5283_ = lean_uint32_dec_le(v___x_5268_, v___x_5282_);
if (v___x_5283_ == 0)
{
goto v___jp_5269_;
}
else
{
goto v___jp_5248_;
}
}
}
else
{
goto v___jp_5248_;
}
}
else
{
goto v___jp_5248_;
}
}
else
{
goto v___jp_5248_;
}
v___jp_5269_:
{
uint32_t v___x_5270_; uint8_t v___x_5271_; 
v___x_5270_ = 93;
v___x_5271_ = lean_uint32_dec_le(v___x_5270_, v___x_5268_);
if (v___x_5271_ == 0)
{
goto v___jp_5255_;
}
else
{
uint32_t v___x_5272_; uint8_t v___x_5273_; 
v___x_5272_ = 126;
v___x_5273_ = lean_uint32_dec_le(v___x_5268_, v___x_5272_);
if (v___x_5273_ == 0)
{
goto v___jp_5255_;
}
else
{
goto v___jp_5248_;
}
}
}
}
else
{
uint8_t v___x_5284_; 
v___x_5284_ = lean_nat_dec_lt(v___x_5245_, v___x_5236_);
if (v___x_5284_ == 0)
{
lean_object* v___x_5285_; lean_object* v___x_5286_; 
lean_dec(v___x_5245_);
lean_dec_ref(v_array_5234_);
lean_dec(v_length_5232_);
lean_dec_ref(v_buf_5231_);
v___x_5285_ = lean_box(0);
v___x_5286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5286_, 0, v_it_x27_5247_);
lean_ctor_set(v___x_5286_, 1, v___x_5285_);
return v___x_5286_;
}
else
{
uint8_t v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; uint32_t v___x_5297_; uint32_t v___x_5306_; uint8_t v___x_5307_; 
lean_dec_ref(v_it_x27_5247_);
v___x_5287_ = lean_byte_array_fget(v_array_5234_, v___x_5245_);
v___x_5288_ = lean_nat_add(v___x_5245_, v___x_5244_);
lean_dec(v___x_5245_);
v___x_5289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5289_, 0, v_array_5234_);
lean_ctor_set(v___x_5289_, 1, v___x_5288_);
v___x_5297_ = lean_uint8_to_uint32(v___x_5287_);
v___x_5306_ = 9;
v___x_5307_ = lean_uint32_dec_eq(v___x_5297_, v___x_5306_);
if (v___x_5307_ == 0)
{
uint32_t v___x_5308_; uint8_t v___x_5309_; 
v___x_5308_ = 32;
v___x_5309_ = lean_uint32_dec_eq(v___x_5297_, v___x_5308_);
if (v___x_5309_ == 0)
{
uint32_t v___x_5310_; uint8_t v___x_5311_; 
v___x_5310_ = 33;
v___x_5311_ = lean_uint32_dec_le(v___x_5310_, v___x_5297_);
if (v___x_5311_ == 0)
{
goto v___jp_5298_;
}
else
{
uint32_t v___x_5312_; uint8_t v___x_5313_; 
v___x_5312_ = 126;
v___x_5313_ = lean_uint32_dec_le(v___x_5297_, v___x_5312_);
if (v___x_5313_ == 0)
{
goto v___jp_5298_;
}
else
{
goto v___jp_5290_;
}
}
}
else
{
goto v___jp_5290_;
}
}
else
{
goto v___jp_5290_;
}
v___jp_5290_:
{
lean_object* v___x_5291_; uint8_t v___x_5292_; 
v___x_5291_ = lean_nat_add(v_length_5232_, v___x_5244_);
lean_dec(v_length_5232_);
v___x_5292_ = lean_nat_dec_lt(v_maxLength_5230_, v___x_5291_);
if (v___x_5292_ == 0)
{
lean_object* v___x_5293_; 
v___x_5293_ = lean_byte_array_push(v_buf_5231_, v___x_5287_);
v_buf_5231_ = v___x_5293_;
v_length_5232_ = v___x_5291_;
v_a_5233_ = v___x_5289_;
goto _start;
}
else
{
lean_object* v___x_5295_; lean_object* v___x_5296_; 
lean_dec(v___x_5291_);
lean_dec_ref(v_buf_5231_);
v___x_5295_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5296_, 0, v___x_5289_);
lean_ctor_set(v___x_5296_, 1, v___x_5295_);
return v___x_5296_;
}
}
v___jp_5298_:
{
uint8_t v___x_5299_; uint8_t v___x_5300_; 
v___x_5299_ = 128;
v___x_5300_ = lean_uint8_dec_le(v___x_5299_, v___x_5287_);
if (v___x_5300_ == 0)
{
lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; 
lean_dec(v_length_5232_);
lean_dec_ref(v_buf_5231_);
v___x_5301_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5302_ = l_Char_quote(v___x_5297_);
v___x_5303_ = lean_string_append(v___x_5301_, v___x_5302_);
lean_dec_ref(v___x_5302_);
v___x_5304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5304_, 0, v___x_5303_);
v___x_5305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5305_, 0, v___x_5289_);
lean_ctor_set(v___x_5305_, 1, v___x_5304_);
return v___x_5305_;
}
else
{
goto v___jp_5290_;
}
}
}
}
}
else
{
lean_object* v___x_5314_; 
lean_dec(v___x_5245_);
lean_dec_ref(v_array_5234_);
lean_dec(v_length_5232_);
v___x_5314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5314_, 0, v_it_x27_5247_);
lean_ctor_set(v___x_5314_, 1, v_buf_5231_);
return v___x_5314_;
}
v___jp_5248_:
{
lean_object* v___x_5249_; uint8_t v___x_5250_; 
v___x_5249_ = lean_nat_add(v_length_5232_, v___x_5244_);
lean_dec(v_length_5232_);
v___x_5250_ = lean_nat_dec_lt(v_maxLength_5230_, v___x_5249_);
if (v___x_5250_ == 0)
{
lean_object* v___x_5251_; 
v___x_5251_ = lean_byte_array_push(v_buf_5231_, v_c_5243_);
v_buf_5231_ = v___x_5251_;
v_length_5232_ = v___x_5249_;
v_a_5233_ = v_it_x27_5247_;
goto _start;
}
else
{
lean_object* v___x_5253_; lean_object* v___x_5254_; 
lean_dec(v___x_5249_);
lean_dec_ref(v_buf_5231_);
v___x_5253_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5254_, 0, v_it_x27_5247_);
lean_ctor_set(v___x_5254_, 1, v___x_5253_);
return v___x_5254_;
}
}
v___jp_5255_:
{
uint8_t v___x_5256_; uint8_t v___x_5257_; 
v___x_5256_ = 128;
v___x_5257_ = lean_uint8_dec_le(v___x_5256_, v_c_5243_);
if (v___x_5257_ == 0)
{
lean_object* v___x_5258_; uint32_t v___x_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; lean_object* v___x_5262_; lean_object* v___x_5263_; 
lean_dec(v_length_5232_);
lean_dec_ref(v_buf_5231_);
v___x_5258_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2));
v___x_5259_ = lean_uint8_to_uint32(v_c_5243_);
v___x_5260_ = l_Char_quote(v___x_5259_);
v___x_5261_ = lean_string_append(v___x_5258_, v___x_5260_);
lean_dec_ref(v___x_5260_);
v___x_5262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5262_, 0, v___x_5261_);
v___x_5263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5263_, 0, v_it_x27_5247_);
lean_ctor_set(v___x_5263_, 1, v___x_5262_);
return v___x_5263_;
}
else
{
goto v___jp_5248_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object* v_maxLength_5319_, lean_object* v_buf_5320_, lean_object* v_length_5321_, lean_object* v_a_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5319_, v_buf_5320_, v_length_5321_, v_a_5322_);
lean_dec(v_maxLength_5319_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object* v_maxLength_5327_, lean_object* v_a_5328_){
_start:
{
lean_object* v_array_5329_; lean_object* v_idx_5330_; lean_object* v___x_5331_; uint8_t v___x_5332_; 
v_array_5329_ = lean_ctor_get(v_a_5328_, 0);
v_idx_5330_ = lean_ctor_get(v_a_5328_, 1);
v___x_5331_ = lean_byte_array_size(v_array_5329_);
v___x_5332_ = lean_nat_dec_lt(v_idx_5330_, v___x_5331_);
if (v___x_5332_ == 0)
{
lean_object* v___x_5333_; lean_object* v___x_5334_; 
v___x_5333_ = lean_box(0);
v___x_5334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5334_, 0, v_a_5328_);
lean_ctor_set(v___x_5334_, 1, v___x_5333_);
return v___x_5334_;
}
else
{
uint8_t v___x_5335_; uint8_t v_got_5336_; uint8_t v___x_5337_; 
v___x_5335_ = 34;
v_got_5336_ = lean_byte_array_fget(v_array_5329_, v_idx_5330_);
v___x_5337_ = lean_uint8_dec_eq(v_got_5336_, v___x_5335_);
if (v___x_5337_ == 0)
{
lean_object* v___x_5338_; lean_object* v___x_5339_; 
v___x_5338_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1));
v___x_5339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5339_, 0, v_a_5328_);
lean_ctor_set(v___x_5339_, 1, v___x_5338_);
return v___x_5339_;
}
else
{
lean_object* v___x_5341_; uint8_t v_isShared_5342_; uint8_t v_isSharedCheck_5351_; 
lean_inc(v_idx_5330_);
lean_inc_ref(v_array_5329_);
v_isSharedCheck_5351_ = !lean_is_exclusive(v_a_5328_);
if (v_isSharedCheck_5351_ == 0)
{
lean_object* v_unused_5352_; lean_object* v_unused_5353_; 
v_unused_5352_ = lean_ctor_get(v_a_5328_, 1);
lean_dec(v_unused_5352_);
v_unused_5353_ = lean_ctor_get(v_a_5328_, 0);
lean_dec(v_unused_5353_);
v___x_5341_ = v_a_5328_;
v_isShared_5342_ = v_isSharedCheck_5351_;
goto v_resetjp_5340_;
}
else
{
lean_dec(v_a_5328_);
v___x_5341_ = lean_box(0);
v_isShared_5342_ = v_isSharedCheck_5351_;
goto v_resetjp_5340_;
}
v_resetjp_5340_:
{
lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5346_; 
v___x_5343_ = lean_unsigned_to_nat(1u);
v___x_5344_ = lean_nat_add(v_idx_5330_, v___x_5343_);
lean_dec(v_idx_5330_);
if (v_isShared_5342_ == 0)
{
lean_ctor_set(v___x_5341_, 1, v___x_5344_);
v___x_5346_ = v___x_5341_;
goto v_reusejp_5345_;
}
else
{
lean_object* v_reuseFailAlloc_5350_; 
v_reuseFailAlloc_5350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5350_, 0, v_array_5329_);
lean_ctor_set(v_reuseFailAlloc_5350_, 1, v___x_5344_);
v___x_5346_ = v_reuseFailAlloc_5350_;
goto v_reusejp_5345_;
}
v_reusejp_5345_:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5347_ = l_ByteArray_empty;
v___x_5348_ = lean_unsigned_to_nat(0u);
v___x_5349_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5327_, v___x_5347_, v___x_5348_, v___x_5346_);
return v___x_5349_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object* v_maxLength_5354_, lean_object* v_a_5355_){
_start:
{
lean_object* v_res_5356_; 
v_res_5356_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxLength_5354_, v_a_5355_);
lean_dec(v_maxLength_5354_);
return v_res_5356_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object* v_limits_5366_, lean_object* v_a_5367_){
_start:
{
lean_object* v_pos_5369_; lean_object* v_pos_5373_; lean_object* v___y_5377_; lean_object* v_pos_5378_; lean_object* v___y_5384_; lean_object* v___y_5388_; lean_object* v_pos_5389_; lean_object* v_res_5390_; lean_object* v___y_5418_; lean_object* v___y_5419_; lean_object* v___y_5420_; lean_object* v_lower_5421_; lean_object* v_upper_5422_; lean_object* v___y_5430_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___y_5433_; lean_object* v___y_5434_; lean_object* v___y_5435_; lean_object* v___y_5438_; lean_object* v___y_5439_; lean_object* v___y_5440_; lean_object* v___y_5441_; lean_object* v___y_5442_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5464_; lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v___y_5467_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v_pos_5478_; lean_object* v_maxSpaceSequence_5481_; lean_object* v_maxChunkExtNameLength_5482_; lean_object* v_maxChunkExtValueLength_5483_; lean_object* v___y_5485_; lean_object* v_pos_5486_; lean_object* v___y_5493_; lean_object* v_pos_5494_; lean_object* v_array_5495_; lean_object* v_idx_5496_; lean_object* v___y_5527_; lean_object* v___y_5528_; lean_object* v___y_5529_; lean_object* v___y_5530_; lean_object* v___y_5540_; lean_object* v___y_5541_; lean_object* v___y_5542_; lean_object* v___y_5543_; lean_object* v___y_5544_; lean_object* v___y_5551_; lean_object* v___y_5552_; lean_object* v___y_5553_; lean_object* v___y_5554_; lean_object* v___y_5555_; lean_object* v___y_5556_; lean_object* v___y_5565_; lean_object* v___y_5566_; lean_object* v_pos_5567_; lean_object* v_array_5568_; lean_object* v_idx_5569_; lean_object* v___y_5582_; lean_object* v___y_5583_; lean_object* v___y_5584_; lean_object* v___y_5585_; lean_object* v___y_5596_; lean_object* v___y_5597_; lean_object* v___y_5598_; lean_object* v___y_5599_; lean_object* v___y_5600_; lean_object* v___y_5608_; lean_object* v___y_5609_; lean_object* v___y_5610_; lean_object* v___y_5611_; lean_object* v___y_5612_; lean_object* v___y_5613_; lean_object* v_pos_5622_; lean_object* v_res_5623_; lean_object* v___y_5652_; lean_object* v___y_5653_; lean_object* v_lower_5654_; lean_object* v_upper_5655_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5682_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v___y_5685_; lean_object* v___y_5686_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; lean_object* v___y_5697_; lean_object* v___y_5698_; lean_object* v_pos_5707_; lean_object* v_array_5708_; lean_object* v_idx_5709_; lean_object* v___y_5714_; lean_object* v___y_5715_; lean_object* v___y_5716_; lean_object* v___y_5726_; lean_object* v___y_5727_; lean_object* v___y_5728_; lean_object* v___y_5729_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v_array_5748_; lean_object* v_idx_5749_; lean_object* v___x_5751_; uint8_t v_isShared_5752_; uint8_t v_isSharedCheck_5802_; 
v_maxSpaceSequence_5481_ = lean_ctor_get(v_limits_5366_, 10);
v_maxChunkExtNameLength_5482_ = lean_ctor_get(v_limits_5366_, 13);
v_maxChunkExtValueLength_5483_ = lean_ctor_get(v_limits_5366_, 14);
v_array_5748_ = lean_ctor_get(v_a_5367_, 0);
v_idx_5749_ = lean_ctor_get(v_a_5367_, 1);
v_isSharedCheck_5802_ = !lean_is_exclusive(v_a_5367_);
if (v_isSharedCheck_5802_ == 0)
{
v___x_5751_ = v_a_5367_;
v_isShared_5752_ = v_isSharedCheck_5802_;
goto v_resetjp_5750_;
}
else
{
lean_inc(v_idx_5749_);
lean_inc(v_array_5748_);
lean_dec(v_a_5367_);
v___x_5751_ = lean_box(0);
v_isShared_5752_ = v_isSharedCheck_5802_;
goto v_resetjp_5750_;
}
v___jp_5368_:
{
lean_object* v___x_5370_; lean_object* v___x_5371_; 
v___x_5370_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5371_, 0, v_pos_5369_);
lean_ctor_set(v___x_5371_, 1, v___x_5370_);
return v___x_5371_;
}
v___jp_5372_:
{
lean_object* v___x_5374_; lean_object* v___x_5375_; 
v___x_5374_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5375_, 0, v_pos_5373_);
lean_ctor_set(v___x_5375_, 1, v___x_5374_);
return v___x_5375_;
}
v___jp_5376_:
{
lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; 
v___x_5379_ = lean_box(0);
v___x_5380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5380_, 0, v___y_5377_);
lean_ctor_set(v___x_5380_, 1, v___x_5379_);
v___x_5381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5380_);
v___x_5382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5382_, 0, v_pos_5378_);
lean_ctor_set(v___x_5382_, 1, v___x_5381_);
return v___x_5382_;
}
v___jp_5383_:
{
lean_object* v___x_5385_; lean_object* v___x_5386_; 
v___x_5385_ = lean_box(0);
v___x_5386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5386_, 0, v___y_5384_);
lean_ctor_set(v___x_5386_, 1, v___x_5385_);
return v___x_5386_;
}
v___jp_5387_:
{
lean_object* v___x_5391_; 
v___x_5391_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5390_, v_pos_5389_);
lean_dec(v_res_5390_);
if (lean_obj_tag(v___x_5391_) == 0)
{
lean_object* v_pos_5392_; lean_object* v_res_5393_; lean_object* v___x_5395_; uint8_t v_isShared_5396_; uint8_t v_isSharedCheck_5407_; 
v_pos_5392_ = lean_ctor_get(v___x_5391_, 0);
v_res_5393_ = lean_ctor_get(v___x_5391_, 1);
v_isSharedCheck_5407_ = !lean_is_exclusive(v___x_5391_);
if (v_isSharedCheck_5407_ == 0)
{
v___x_5395_ = v___x_5391_;
v_isShared_5396_ = v_isSharedCheck_5407_;
goto v_resetjp_5394_;
}
else
{
lean_inc(v_res_5393_);
lean_inc(v_pos_5392_);
lean_dec(v___x_5391_);
v___x_5395_ = lean_box(0);
v_isShared_5396_ = v_isSharedCheck_5407_;
goto v_resetjp_5394_;
}
v_resetjp_5394_:
{
lean_object* v___x_5397_; 
v___x_5397_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v_res_5393_);
if (lean_obj_tag(v___x_5397_) == 1)
{
lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5401_; 
v___x_5398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5398_, 0, v___y_5388_);
lean_ctor_set(v___x_5398_, 1, v___x_5397_);
v___x_5399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5399_, 0, v___x_5398_);
if (v_isShared_5396_ == 0)
{
lean_ctor_set(v___x_5395_, 1, v___x_5399_);
v___x_5401_ = v___x_5395_;
goto v_reusejp_5400_;
}
else
{
lean_object* v_reuseFailAlloc_5402_; 
v_reuseFailAlloc_5402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5402_, 0, v_pos_5392_);
lean_ctor_set(v_reuseFailAlloc_5402_, 1, v___x_5399_);
v___x_5401_ = v_reuseFailAlloc_5402_;
goto v_reusejp_5400_;
}
v_reusejp_5400_:
{
return v___x_5401_;
}
}
else
{
lean_object* v___x_5403_; lean_object* v___x_5405_; 
lean_dec(v___x_5397_);
lean_dec_ref(v___y_5388_);
v___x_5403_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1));
if (v_isShared_5396_ == 0)
{
lean_ctor_set_tag(v___x_5395_, 1);
lean_ctor_set(v___x_5395_, 1, v___x_5403_);
v___x_5405_ = v___x_5395_;
goto v_reusejp_5404_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v_pos_5392_);
lean_ctor_set(v_reuseFailAlloc_5406_, 1, v___x_5403_);
v___x_5405_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5404_;
}
v_reusejp_5404_:
{
return v___x_5405_;
}
}
}
}
else
{
lean_object* v_pos_5408_; lean_object* v_err_5409_; lean_object* v___x_5411_; uint8_t v_isShared_5412_; uint8_t v_isSharedCheck_5416_; 
lean_dec_ref(v___y_5388_);
v_pos_5408_ = lean_ctor_get(v___x_5391_, 0);
v_err_5409_ = lean_ctor_get(v___x_5391_, 1);
v_isSharedCheck_5416_ = !lean_is_exclusive(v___x_5391_);
if (v_isSharedCheck_5416_ == 0)
{
v___x_5411_ = v___x_5391_;
v_isShared_5412_ = v_isSharedCheck_5416_;
goto v_resetjp_5410_;
}
else
{
lean_inc(v_err_5409_);
lean_inc(v_pos_5408_);
lean_dec(v___x_5391_);
v___x_5411_ = lean_box(0);
v_isShared_5412_ = v_isSharedCheck_5416_;
goto v_resetjp_5410_;
}
v_resetjp_5410_:
{
lean_object* v___x_5414_; 
if (v_isShared_5412_ == 0)
{
v___x_5414_ = v___x_5411_;
goto v_reusejp_5413_;
}
else
{
lean_object* v_reuseFailAlloc_5415_; 
v_reuseFailAlloc_5415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5415_, 0, v_pos_5408_);
lean_ctor_set(v_reuseFailAlloc_5415_, 1, v_err_5409_);
v___x_5414_ = v_reuseFailAlloc_5415_;
goto v_reusejp_5413_;
}
v_reusejp_5413_:
{
return v___x_5414_;
}
}
}
}
v___jp_5417_:
{
lean_object* v___x_5423_; lean_object* v___x_5424_; uint8_t v___x_5425_; 
v___x_5423_ = l_ByteArray_toByteSlice(v___y_5419_, v_lower_5421_, v_upper_5422_);
v___x_5424_ = l_ByteSlice_toByteArray(v___x_5423_);
lean_dec_ref(v___x_5423_);
v___x_5425_ = lean_string_validate_utf8(v___x_5424_);
if (v___x_5425_ == 0)
{
lean_object* v___x_5426_; 
lean_dec_ref(v___x_5424_);
v___x_5426_ = lean_box(0);
v___y_5388_ = v___y_5420_;
v_pos_5389_ = v___y_5418_;
v_res_5390_ = v___x_5426_;
goto v___jp_5387_;
}
else
{
lean_object* v___x_5427_; lean_object* v___x_5428_; 
v___x_5427_ = lean_string_from_utf8_unchecked(v___x_5424_);
v___x_5428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5428_, 0, v___x_5427_);
v___y_5388_ = v___y_5420_;
v_pos_5389_ = v___y_5418_;
v_res_5390_ = v___x_5428_;
goto v___jp_5387_;
}
}
v___jp_5429_:
{
uint8_t v___x_5436_; 
v___x_5436_ = lean_nat_dec_le(v___y_5434_, v___y_5432_);
if (v___x_5436_ == 0)
{
lean_dec(v___y_5434_);
v___y_5418_ = v___y_5430_;
v___y_5419_ = v___y_5431_;
v___y_5420_ = v___y_5433_;
v_lower_5421_ = v___y_5435_;
v_upper_5422_ = v___y_5432_;
goto v___jp_5417_;
}
else
{
lean_dec(v___y_5432_);
v___y_5418_ = v___y_5430_;
v___y_5419_ = v___y_5431_;
v___y_5420_ = v___y_5433_;
v_lower_5421_ = v___y_5435_;
v_upper_5422_ = v___y_5434_;
goto v___jp_5417_;
}
}
v___jp_5437_:
{
uint8_t v___x_5443_; 
v___x_5443_ = lean_nat_dec_eq(v___y_5442_, v___y_5439_);
if (v___x_5443_ == 0)
{
lean_object* v___x_5444_; lean_object* v___x_5445_; lean_object* v___x_5446_; uint8_t v___x_5447_; 
lean_dec_ref(v___y_5441_);
lean_inc(v___y_5442_);
lean_inc_ref(v___y_5438_);
v___x_5444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5444_, 0, v___y_5438_);
lean_ctor_set(v___x_5444_, 1, v___y_5442_);
v___x_5445_ = lean_unsigned_to_nat(0u);
v___x_5446_ = lean_byte_array_size(v___y_5438_);
v___x_5447_ = lean_nat_dec_le(v___y_5439_, v___x_5445_);
if (v___x_5447_ == 0)
{
v___y_5430_ = v___x_5444_;
v___y_5431_ = v___y_5438_;
v___y_5432_ = v___x_5446_;
v___y_5433_ = v___y_5440_;
v___y_5434_ = v___y_5442_;
v___y_5435_ = v___y_5439_;
goto v___jp_5429_;
}
else
{
lean_dec(v___y_5439_);
v___y_5430_ = v___x_5444_;
v___y_5431_ = v___y_5438_;
v___y_5432_ = v___x_5446_;
v___y_5433_ = v___y_5440_;
v___y_5434_ = v___y_5442_;
v___y_5435_ = v___x_5445_;
goto v___jp_5429_;
}
}
else
{
lean_object* v___x_5448_; lean_object* v___x_5449_; 
lean_dec(v___y_5442_);
lean_dec_ref(v___y_5440_);
lean_dec(v___y_5439_);
lean_dec_ref(v___y_5438_);
v___x_5448_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5449_, 0, v___y_5441_);
lean_ctor_set(v___x_5449_, 1, v___x_5448_);
return v___x_5449_;
}
}
v___jp_5450_:
{
lean_object* v___x_5457_; uint8_t v___x_5458_; 
v___x_5457_ = lean_byte_array_size(v___y_5451_);
v___x_5458_ = lean_nat_dec_le(v___x_5457_, v___y_5456_);
if (v___x_5458_ == 0)
{
lean_dec(v___y_5453_);
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5452_;
v___y_5440_ = v___y_5454_;
v___y_5441_ = v___y_5455_;
v___y_5442_ = v___y_5456_;
goto v___jp_5437_;
}
else
{
uint8_t v___x_5459_; 
v___x_5459_ = lean_nat_dec_lt(v___y_5456_, v___y_5453_);
lean_dec(v___y_5453_);
if (v___x_5459_ == 0)
{
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5452_;
v___y_5440_ = v___y_5454_;
v___y_5441_ = v___y_5455_;
v___y_5442_ = v___y_5456_;
goto v___jp_5437_;
}
else
{
lean_object* v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5462_; 
lean_dec_ref(v___y_5455_);
lean_dec_ref(v___y_5454_);
lean_dec(v___y_5452_);
v___x_5460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5460_, 0, v___y_5451_);
lean_ctor_set(v___x_5460_, 1, v___y_5456_);
v___x_5461_ = lean_box(0);
v___x_5462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5462_, 0, v___x_5460_);
lean_ctor_set(v___x_5462_, 1, v___x_5461_);
return v___x_5462_;
}
}
}
v___jp_5463_:
{
uint8_t v___x_5470_; 
v___x_5470_ = lean_nat_dec_le(v___y_5465_, v___y_5469_);
if (v___x_5470_ == 0)
{
lean_dec(v___y_5469_);
lean_inc(v___y_5465_);
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___y_5466_;
v___y_5454_ = v___y_5467_;
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5465_;
goto v___jp_5450_;
}
else
{
lean_object* v___x_5471_; uint8_t v___x_5472_; 
v___x_5471_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5472_ = lean_nat_dec_lt(v___y_5469_, v___x_5471_);
if (v___x_5472_ == 0)
{
lean_dec(v___y_5469_);
lean_inc(v___y_5465_);
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___y_5466_;
v___y_5454_ = v___y_5467_;
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5465_;
goto v___jp_5450_;
}
else
{
size_t v___x_5473_; size_t v___x_5474_; size_t v___x_5475_; lean_object* v___x_5476_; 
v___x_5473_ = lean_usize_of_nat(v___y_5465_);
v___x_5474_ = lean_usize_of_nat(v___y_5469_);
lean_dec(v___y_5469_);
v___x_5475_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5464_, v___x_5473_, v___x_5474_);
v___x_5476_ = lean_usize_to_nat(v___x_5475_);
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___y_5466_;
v___y_5454_ = v___y_5467_;
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___x_5476_;
goto v___jp_5450_;
}
}
}
v___jp_5477_:
{
lean_object* v___x_5479_; lean_object* v___x_5480_; 
v___x_5479_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5480_, 0, v_pos_5478_);
lean_ctor_set(v___x_5480_, 1, v___x_5479_);
return v___x_5480_;
}
v___jp_5484_:
{
lean_object* v_array_5487_; lean_object* v_idx_5488_; lean_object* v_stop_5489_; lean_object* v___x_5490_; uint8_t v___x_5491_; 
v_array_5487_ = lean_ctor_get(v_pos_5486_, 0);
lean_inc_ref(v_array_5487_);
v_idx_5488_ = lean_ctor_get(v_pos_5486_, 1);
lean_inc(v_idx_5488_);
v_stop_5489_ = lean_nat_add(v_idx_5488_, v_maxChunkExtValueLength_5483_);
v___x_5490_ = lean_byte_array_size(v_array_5487_);
v___x_5491_ = lean_nat_dec_le(v_stop_5489_, v___x_5490_);
if (v___x_5491_ == 0)
{
v___y_5464_ = v_array_5487_;
v___y_5465_ = v_idx_5488_;
v___y_5466_ = v_stop_5489_;
v___y_5467_ = v___y_5485_;
v___y_5468_ = v_pos_5486_;
v___y_5469_ = v___x_5490_;
goto v___jp_5463_;
}
else
{
lean_inc(v_stop_5489_);
v___y_5464_ = v_array_5487_;
v___y_5465_ = v_idx_5488_;
v___y_5466_ = v_stop_5489_;
v___y_5467_ = v___y_5485_;
v___y_5468_ = v_pos_5486_;
v___y_5469_ = v_stop_5489_;
goto v___jp_5463_;
}
}
v___jp_5492_:
{
lean_object* v___x_5497_; uint8_t v___x_5498_; 
v___x_5497_ = lean_byte_array_size(v_array_5495_);
v___x_5498_ = lean_nat_dec_lt(v_idx_5496_, v___x_5497_);
if (v___x_5498_ == 0)
{
lean_dec(v_idx_5496_);
lean_dec_ref(v_array_5495_);
v___y_5485_ = v___y_5493_;
v_pos_5486_ = v_pos_5494_;
goto v___jp_5484_;
}
else
{
uint8_t v___x_5499_; uint8_t v___x_5500_; uint8_t v___x_5501_; 
v___x_5499_ = lean_byte_array_fget(v_array_5495_, v_idx_5496_);
lean_dec(v_idx_5496_);
lean_dec_ref(v_array_5495_);
v___x_5500_ = 34;
v___x_5501_ = lean_uint8_dec_eq(v___x_5499_, v___x_5500_);
if (v___x_5501_ == 0)
{
v___y_5485_ = v___y_5493_;
v_pos_5486_ = v_pos_5494_;
goto v___jp_5484_;
}
else
{
lean_object* v___x_5502_; 
v___x_5502_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxChunkExtValueLength_5483_, v_pos_5494_);
if (lean_obj_tag(v___x_5502_) == 0)
{
lean_object* v_pos_5503_; lean_object* v_res_5504_; lean_object* v___x_5506_; uint8_t v_isShared_5507_; uint8_t v_isSharedCheck_5516_; 
v_pos_5503_ = lean_ctor_get(v___x_5502_, 0);
v_res_5504_ = lean_ctor_get(v___x_5502_, 1);
v_isSharedCheck_5516_ = !lean_is_exclusive(v___x_5502_);
if (v_isSharedCheck_5516_ == 0)
{
v___x_5506_ = v___x_5502_;
v_isShared_5507_ = v_isSharedCheck_5516_;
goto v_resetjp_5505_;
}
else
{
lean_inc(v_res_5504_);
lean_inc(v_pos_5503_);
lean_dec(v___x_5502_);
v___x_5506_ = lean_box(0);
v_isShared_5507_ = v_isSharedCheck_5516_;
goto v_resetjp_5505_;
}
v_resetjp_5505_:
{
uint8_t v___x_5508_; 
v___x_5508_ = lean_string_validate_utf8(v_res_5504_);
if (v___x_5508_ == 0)
{
lean_del_object(v___x_5506_);
lean_dec(v_res_5504_);
lean_dec_ref(v___y_5493_);
v___y_5384_ = v_pos_5503_;
goto v___jp_5383_;
}
else
{
lean_object* v___x_5509_; lean_object* v___x_5510_; 
v___x_5509_ = lean_string_from_utf8_unchecked(v_res_5504_);
v___x_5510_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v___x_5509_);
if (lean_obj_tag(v___x_5510_) == 0)
{
lean_del_object(v___x_5506_);
lean_dec_ref(v___y_5493_);
v___y_5384_ = v_pos_5503_;
goto v___jp_5383_;
}
else
{
lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5514_; 
v___x_5511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5511_, 0, v___y_5493_);
lean_ctor_set(v___x_5511_, 1, v___x_5510_);
v___x_5512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5512_, 0, v___x_5511_);
if (v_isShared_5507_ == 0)
{
lean_ctor_set(v___x_5506_, 1, v___x_5512_);
v___x_5514_ = v___x_5506_;
goto v_reusejp_5513_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v_pos_5503_);
lean_ctor_set(v_reuseFailAlloc_5515_, 1, v___x_5512_);
v___x_5514_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5513_;
}
v_reusejp_5513_:
{
return v___x_5514_;
}
}
}
}
}
else
{
lean_object* v_pos_5517_; lean_object* v_err_5518_; lean_object* v___x_5520_; uint8_t v_isShared_5521_; uint8_t v_isSharedCheck_5525_; 
lean_dec_ref(v___y_5493_);
v_pos_5517_ = lean_ctor_get(v___x_5502_, 0);
v_err_5518_ = lean_ctor_get(v___x_5502_, 1);
v_isSharedCheck_5525_ = !lean_is_exclusive(v___x_5502_);
if (v_isSharedCheck_5525_ == 0)
{
v___x_5520_ = v___x_5502_;
v_isShared_5521_ = v_isSharedCheck_5525_;
goto v_resetjp_5519_;
}
else
{
lean_inc(v_err_5518_);
lean_inc(v_pos_5517_);
lean_dec(v___x_5502_);
v___x_5520_ = lean_box(0);
v_isShared_5521_ = v_isSharedCheck_5525_;
goto v_resetjp_5519_;
}
v_resetjp_5519_:
{
lean_object* v___x_5523_; 
if (v_isShared_5521_ == 0)
{
v___x_5523_ = v___x_5520_;
goto v_reusejp_5522_;
}
else
{
lean_object* v_reuseFailAlloc_5524_; 
v_reuseFailAlloc_5524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5524_, 0, v_pos_5517_);
lean_ctor_set(v_reuseFailAlloc_5524_, 1, v_err_5518_);
v___x_5523_ = v_reuseFailAlloc_5524_;
goto v_reusejp_5522_;
}
v_reusejp_5522_:
{
return v___x_5523_;
}
}
}
}
}
}
v___jp_5526_:
{
lean_object* v___x_5531_; uint8_t v___x_5532_; 
lean_inc(v___y_5530_);
lean_inc_ref(v___y_5528_);
v___x_5531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5531_, 0, v___y_5528_);
lean_ctor_set(v___x_5531_, 1, v___y_5530_);
v___x_5532_ = lean_nat_dec_lt(v___y_5530_, v___y_5527_);
lean_dec(v___y_5527_);
if (v___x_5532_ == 0)
{
v___y_5493_ = v___y_5529_;
v_pos_5494_ = v___x_5531_;
v_array_5495_ = v___y_5528_;
v_idx_5496_ = v___y_5530_;
goto v___jp_5492_;
}
else
{
uint8_t v___x_5533_; uint32_t v___x_5534_; uint32_t v___x_5535_; uint8_t v___x_5536_; 
v___x_5533_ = lean_byte_array_fget(v___y_5528_, v___y_5530_);
v___x_5534_ = lean_uint8_to_uint32(v___x_5533_);
v___x_5535_ = 32;
v___x_5536_ = lean_uint32_dec_eq(v___x_5534_, v___x_5535_);
if (v___x_5536_ == 0)
{
uint32_t v___x_5537_; uint8_t v___x_5538_; 
v___x_5537_ = 9;
v___x_5538_ = lean_uint32_dec_eq(v___x_5534_, v___x_5537_);
if (v___x_5538_ == 0)
{
v___y_5493_ = v___y_5529_;
v_pos_5494_ = v___x_5531_;
v_array_5495_ = v___y_5528_;
v_idx_5496_ = v___y_5530_;
goto v___jp_5492_;
}
else
{
lean_dec(v___y_5530_);
lean_dec_ref(v___y_5529_);
lean_dec_ref(v___y_5528_);
v_pos_5478_ = v___x_5531_;
goto v___jp_5477_;
}
}
else
{
lean_dec(v___y_5530_);
lean_dec_ref(v___y_5529_);
lean_dec_ref(v___y_5528_);
v_pos_5478_ = v___x_5531_;
goto v___jp_5477_;
}
}
}
v___jp_5539_:
{
uint8_t v___x_5545_; 
v___x_5545_ = lean_nat_dec_le(v___y_5540_, v___y_5544_);
if (v___x_5545_ == 0)
{
lean_dec(v___y_5541_);
v___y_5527_ = v___y_5540_;
v___y_5528_ = v___y_5542_;
v___y_5529_ = v___y_5543_;
v___y_5530_ = v___y_5544_;
goto v___jp_5526_;
}
else
{
uint8_t v___x_5546_; 
v___x_5546_ = lean_nat_dec_lt(v___y_5544_, v___y_5541_);
lean_dec(v___y_5541_);
if (v___x_5546_ == 0)
{
v___y_5527_ = v___y_5540_;
v___y_5528_ = v___y_5542_;
v___y_5529_ = v___y_5543_;
v___y_5530_ = v___y_5544_;
goto v___jp_5526_;
}
else
{
lean_object* v___x_5547_; lean_object* v___x_5548_; lean_object* v___x_5549_; 
lean_dec_ref(v___y_5543_);
lean_dec(v___y_5540_);
v___x_5547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5547_, 0, v___y_5542_);
lean_ctor_set(v___x_5547_, 1, v___y_5544_);
v___x_5548_ = lean_box(0);
v___x_5549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5549_, 0, v___x_5547_);
lean_ctor_set(v___x_5549_, 1, v___x_5548_);
return v___x_5549_;
}
}
}
v___jp_5550_:
{
uint8_t v___x_5557_; 
v___x_5557_ = lean_nat_dec_le(v___y_5554_, v___y_5556_);
if (v___x_5557_ == 0)
{
lean_dec(v___y_5556_);
v___y_5540_ = v___y_5551_;
v___y_5541_ = v___y_5552_;
v___y_5542_ = v___y_5553_;
v___y_5543_ = v___y_5555_;
v___y_5544_ = v___y_5554_;
goto v___jp_5539_;
}
else
{
lean_object* v___x_5558_; uint8_t v___x_5559_; 
v___x_5558_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5559_ = lean_nat_dec_lt(v___y_5556_, v___x_5558_);
if (v___x_5559_ == 0)
{
lean_dec(v___y_5556_);
v___y_5540_ = v___y_5551_;
v___y_5541_ = v___y_5552_;
v___y_5542_ = v___y_5553_;
v___y_5543_ = v___y_5555_;
v___y_5544_ = v___y_5554_;
goto v___jp_5539_;
}
else
{
size_t v___x_5560_; size_t v___x_5561_; size_t v___x_5562_; lean_object* v___x_5563_; 
v___x_5560_ = lean_usize_of_nat(v___y_5554_);
lean_dec(v___y_5554_);
v___x_5561_ = lean_usize_of_nat(v___y_5556_);
lean_dec(v___y_5556_);
v___x_5562_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5553_, v___x_5560_, v___x_5561_);
v___x_5563_ = lean_usize_to_nat(v___x_5562_);
v___y_5540_ = v___y_5551_;
v___y_5541_ = v___y_5552_;
v___y_5542_ = v___y_5553_;
v___y_5543_ = v___y_5555_;
v___y_5544_ = v___x_5563_;
goto v___jp_5539_;
}
}
}
v___jp_5564_:
{
lean_object* v___x_5570_; uint8_t v___x_5571_; 
v___x_5570_ = lean_byte_array_size(v_array_5568_);
v___x_5571_ = lean_nat_dec_lt(v_idx_5569_, v___x_5570_);
if (v___x_5571_ == 0)
{
lean_object* v___x_5572_; lean_object* v___x_5573_; 
lean_dec(v_idx_5569_);
lean_dec_ref(v_array_5568_);
lean_dec_ref(v___y_5566_);
lean_dec_ref(v___y_5565_);
v___x_5572_ = lean_box(0);
v___x_5573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5573_, 0, v_pos_5567_);
lean_ctor_set(v___x_5573_, 1, v___x_5572_);
return v___x_5573_;
}
else
{
uint8_t v___x_5574_; uint8_t v_got_5575_; uint8_t v___x_5576_; 
lean_dec_ref(v_pos_5567_);
v___x_5574_ = 61;
v_got_5575_ = lean_byte_array_fget(v_array_5568_, v_idx_5569_);
v___x_5576_ = lean_uint8_dec_eq(v_got_5575_, v___x_5574_);
if (v___x_5576_ == 0)
{
lean_dec(v_idx_5569_);
lean_dec_ref(v_array_5568_);
v___y_5377_ = v___y_5566_;
v_pos_5378_ = v___y_5565_;
goto v___jp_5376_;
}
else
{
lean_object* v___x_5577_; lean_object* v___x_5578_; lean_object* v_stop_5579_; uint8_t v___x_5580_; 
lean_dec_ref(v___y_5565_);
v___x_5577_ = lean_unsigned_to_nat(1u);
v___x_5578_ = lean_nat_add(v_idx_5569_, v___x_5577_);
lean_dec(v_idx_5569_);
v_stop_5579_ = lean_nat_add(v___x_5578_, v_maxSpaceSequence_5481_);
v___x_5580_ = lean_nat_dec_le(v_stop_5579_, v___x_5570_);
if (v___x_5580_ == 0)
{
v___y_5551_ = v___x_5570_;
v___y_5552_ = v_stop_5579_;
v___y_5553_ = v_array_5568_;
v___y_5554_ = v___x_5578_;
v___y_5555_ = v___y_5566_;
v___y_5556_ = v___x_5570_;
goto v___jp_5550_;
}
else
{
lean_inc(v_stop_5579_);
v___y_5551_ = v___x_5570_;
v___y_5552_ = v_stop_5579_;
v___y_5553_ = v_array_5568_;
v___y_5554_ = v___x_5578_;
v___y_5555_ = v___y_5566_;
v___y_5556_ = v_stop_5579_;
goto v___jp_5550_;
}
}
}
}
v___jp_5581_:
{
lean_object* v___x_5586_; lean_object* v___x_5587_; uint8_t v___x_5588_; 
lean_inc(v___y_5582_);
lean_inc_ref(v___y_5585_);
v___x_5586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5586_, 0, v___y_5585_);
lean_ctor_set(v___x_5586_, 1, v___y_5582_);
v___x_5587_ = lean_byte_array_size(v___y_5585_);
v___x_5588_ = lean_nat_dec_lt(v___y_5582_, v___x_5587_);
if (v___x_5588_ == 0)
{
v___y_5565_ = v___y_5583_;
v___y_5566_ = v___y_5584_;
v_pos_5567_ = v___x_5586_;
v_array_5568_ = v___y_5585_;
v_idx_5569_ = v___y_5582_;
goto v___jp_5564_;
}
else
{
uint8_t v___x_5589_; uint32_t v___x_5590_; uint32_t v___x_5591_; uint8_t v___x_5592_; 
v___x_5589_ = lean_byte_array_fget(v___y_5585_, v___y_5582_);
v___x_5590_ = lean_uint8_to_uint32(v___x_5589_);
v___x_5591_ = 32;
v___x_5592_ = lean_uint32_dec_eq(v___x_5590_, v___x_5591_);
if (v___x_5592_ == 0)
{
uint32_t v___x_5593_; uint8_t v___x_5594_; 
v___x_5593_ = 9;
v___x_5594_ = lean_uint32_dec_eq(v___x_5590_, v___x_5593_);
if (v___x_5594_ == 0)
{
v___y_5565_ = v___y_5583_;
v___y_5566_ = v___y_5584_;
v_pos_5567_ = v___x_5586_;
v_array_5568_ = v___y_5585_;
v_idx_5569_ = v___y_5582_;
goto v___jp_5564_;
}
else
{
lean_dec_ref_known(v___x_5586_, 2);
lean_dec_ref(v___y_5585_);
lean_dec(v___y_5582_);
v___y_5377_ = v___y_5584_;
v_pos_5378_ = v___y_5583_;
goto v___jp_5376_;
}
}
else
{
lean_dec_ref_known(v___x_5586_, 2);
lean_dec_ref(v___y_5585_);
lean_dec(v___y_5582_);
v___y_5377_ = v___y_5584_;
v_pos_5378_ = v___y_5583_;
goto v___jp_5376_;
}
}
}
v___jp_5595_:
{
lean_object* v___x_5601_; uint8_t v___x_5602_; 
v___x_5601_ = lean_byte_array_size(v___y_5598_);
v___x_5602_ = lean_nat_dec_le(v___x_5601_, v___y_5600_);
if (v___x_5602_ == 0)
{
lean_dec(v___y_5597_);
v___y_5582_ = v___y_5600_;
v___y_5583_ = v___y_5596_;
v___y_5584_ = v___y_5599_;
v___y_5585_ = v___y_5598_;
goto v___jp_5581_;
}
else
{
uint8_t v___x_5603_; 
v___x_5603_ = lean_nat_dec_lt(v___y_5600_, v___y_5597_);
lean_dec(v___y_5597_);
if (v___x_5603_ == 0)
{
v___y_5582_ = v___y_5600_;
v___y_5583_ = v___y_5596_;
v___y_5584_ = v___y_5599_;
v___y_5585_ = v___y_5598_;
goto v___jp_5581_;
}
else
{
lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; 
lean_dec_ref(v___y_5599_);
lean_dec_ref(v___y_5596_);
v___x_5604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5604_, 0, v___y_5598_);
lean_ctor_set(v___x_5604_, 1, v___y_5600_);
v___x_5605_ = lean_box(0);
v___x_5606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5606_, 0, v___x_5604_);
lean_ctor_set(v___x_5606_, 1, v___x_5605_);
return v___x_5606_;
}
}
}
v___jp_5607_:
{
uint8_t v___x_5614_; 
v___x_5614_ = lean_nat_dec_le(v___y_5608_, v___y_5613_);
if (v___x_5614_ == 0)
{
lean_dec(v___y_5613_);
v___y_5596_ = v___y_5609_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___y_5612_;
v___y_5599_ = v___y_5611_;
v___y_5600_ = v___y_5608_;
goto v___jp_5595_;
}
else
{
lean_object* v___x_5615_; uint8_t v___x_5616_; 
v___x_5615_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5616_ = lean_nat_dec_lt(v___y_5613_, v___x_5615_);
if (v___x_5616_ == 0)
{
lean_dec(v___y_5613_);
v___y_5596_ = v___y_5609_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___y_5612_;
v___y_5599_ = v___y_5611_;
v___y_5600_ = v___y_5608_;
goto v___jp_5595_;
}
else
{
size_t v___x_5617_; size_t v___x_5618_; size_t v___x_5619_; lean_object* v___x_5620_; 
v___x_5617_ = lean_usize_of_nat(v___y_5608_);
lean_dec(v___y_5608_);
v___x_5618_ = lean_usize_of_nat(v___y_5613_);
lean_dec(v___y_5613_);
v___x_5619_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5612_, v___x_5617_, v___x_5618_);
v___x_5620_ = lean_usize_to_nat(v___x_5619_);
v___y_5596_ = v___y_5609_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___y_5612_;
v___y_5599_ = v___y_5611_;
v___y_5600_ = v___x_5620_;
goto v___jp_5595_;
}
}
}
v___jp_5621_:
{
lean_object* v___x_5624_; 
v___x_5624_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5623_, v_pos_5622_);
lean_dec(v_res_5623_);
if (lean_obj_tag(v___x_5624_) == 0)
{
lean_object* v_pos_5625_; lean_object* v_res_5626_; lean_object* v___x_5628_; uint8_t v_isShared_5629_; uint8_t v_isSharedCheck_5641_; 
v_pos_5625_ = lean_ctor_get(v___x_5624_, 0);
v_res_5626_ = lean_ctor_get(v___x_5624_, 1);
v_isSharedCheck_5641_ = !lean_is_exclusive(v___x_5624_);
if (v_isSharedCheck_5641_ == 0)
{
v___x_5628_ = v___x_5624_;
v_isShared_5629_ = v_isSharedCheck_5641_;
goto v_resetjp_5627_;
}
else
{
lean_inc(v_res_5626_);
lean_inc(v_pos_5625_);
lean_dec(v___x_5624_);
v___x_5628_ = lean_box(0);
v_isShared_5629_ = v_isSharedCheck_5641_;
goto v_resetjp_5627_;
}
v_resetjp_5627_:
{
lean_object* v___x_5630_; 
v___x_5630_ = l_Std_Http_Chunk_ExtensionName_ofString_x3f(v_res_5626_);
if (lean_obj_tag(v___x_5630_) == 1)
{
lean_object* v_val_5631_; lean_object* v_array_5632_; lean_object* v_idx_5633_; lean_object* v_stop_5634_; lean_object* v___x_5635_; uint8_t v___x_5636_; 
lean_del_object(v___x_5628_);
v_val_5631_ = lean_ctor_get(v___x_5630_, 0);
lean_inc(v_val_5631_);
lean_dec_ref_known(v___x_5630_, 1);
v_array_5632_ = lean_ctor_get(v_pos_5625_, 0);
lean_inc_ref(v_array_5632_);
v_idx_5633_ = lean_ctor_get(v_pos_5625_, 1);
lean_inc(v_idx_5633_);
v_stop_5634_ = lean_nat_add(v_idx_5633_, v_maxSpaceSequence_5481_);
v___x_5635_ = lean_byte_array_size(v_array_5632_);
v___x_5636_ = lean_nat_dec_le(v_stop_5634_, v___x_5635_);
if (v___x_5636_ == 0)
{
v___y_5608_ = v_idx_5633_;
v___y_5609_ = v_pos_5625_;
v___y_5610_ = v_stop_5634_;
v___y_5611_ = v_val_5631_;
v___y_5612_ = v_array_5632_;
v___y_5613_ = v___x_5635_;
goto v___jp_5607_;
}
else
{
lean_inc(v_stop_5634_);
v___y_5608_ = v_idx_5633_;
v___y_5609_ = v_pos_5625_;
v___y_5610_ = v_stop_5634_;
v___y_5611_ = v_val_5631_;
v___y_5612_ = v_array_5632_;
v___y_5613_ = v_stop_5634_;
goto v___jp_5607_;
}
}
else
{
lean_object* v___x_5637_; lean_object* v___x_5639_; 
lean_dec(v___x_5630_);
v___x_5637_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3));
if (v_isShared_5629_ == 0)
{
lean_ctor_set_tag(v___x_5628_, 1);
lean_ctor_set(v___x_5628_, 1, v___x_5637_);
v___x_5639_ = v___x_5628_;
goto v_reusejp_5638_;
}
else
{
lean_object* v_reuseFailAlloc_5640_; 
v_reuseFailAlloc_5640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5640_, 0, v_pos_5625_);
lean_ctor_set(v_reuseFailAlloc_5640_, 1, v___x_5637_);
v___x_5639_ = v_reuseFailAlloc_5640_;
goto v_reusejp_5638_;
}
v_reusejp_5638_:
{
return v___x_5639_;
}
}
}
}
else
{
lean_object* v_pos_5642_; lean_object* v_err_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5650_; 
v_pos_5642_ = lean_ctor_get(v___x_5624_, 0);
v_err_5643_ = lean_ctor_get(v___x_5624_, 1);
v_isSharedCheck_5650_ = !lean_is_exclusive(v___x_5624_);
if (v_isSharedCheck_5650_ == 0)
{
v___x_5645_ = v___x_5624_;
v_isShared_5646_ = v_isSharedCheck_5650_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_err_5643_);
lean_inc(v_pos_5642_);
lean_dec(v___x_5624_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5650_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v___x_5648_; 
if (v_isShared_5646_ == 0)
{
v___x_5648_ = v___x_5645_;
goto v_reusejp_5647_;
}
else
{
lean_object* v_reuseFailAlloc_5649_; 
v_reuseFailAlloc_5649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5649_, 0, v_pos_5642_);
lean_ctor_set(v_reuseFailAlloc_5649_, 1, v_err_5643_);
v___x_5648_ = v_reuseFailAlloc_5649_;
goto v_reusejp_5647_;
}
v_reusejp_5647_:
{
return v___x_5648_;
}
}
}
}
v___jp_5651_:
{
lean_object* v___x_5656_; lean_object* v___x_5657_; uint8_t v___x_5658_; 
v___x_5656_ = l_ByteArray_toByteSlice(v___y_5653_, v_lower_5654_, v_upper_5655_);
v___x_5657_ = l_ByteSlice_toByteArray(v___x_5656_);
lean_dec_ref(v___x_5656_);
v___x_5658_ = lean_string_validate_utf8(v___x_5657_);
if (v___x_5658_ == 0)
{
lean_object* v___x_5659_; 
lean_dec_ref(v___x_5657_);
v___x_5659_ = lean_box(0);
v_pos_5622_ = v___y_5652_;
v_res_5623_ = v___x_5659_;
goto v___jp_5621_;
}
else
{
lean_object* v___x_5660_; lean_object* v___x_5661_; 
v___x_5660_ = lean_string_from_utf8_unchecked(v___x_5657_);
v___x_5661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5661_, 0, v___x_5660_);
v_pos_5622_ = v___y_5652_;
v_res_5623_ = v___x_5661_;
goto v___jp_5621_;
}
}
v___jp_5662_:
{
uint8_t v___x_5668_; 
v___x_5668_ = lean_nat_dec_le(v___y_5663_, v___y_5666_);
if (v___x_5668_ == 0)
{
lean_dec(v___y_5663_);
v___y_5652_ = v___y_5664_;
v___y_5653_ = v___y_5665_;
v_lower_5654_ = v___y_5667_;
v_upper_5655_ = v___y_5666_;
goto v___jp_5651_;
}
else
{
lean_dec(v___y_5666_);
v___y_5652_ = v___y_5664_;
v___y_5653_ = v___y_5665_;
v_lower_5654_ = v___y_5667_;
v_upper_5655_ = v___y_5663_;
goto v___jp_5651_;
}
}
v___jp_5669_:
{
uint8_t v___x_5674_; 
v___x_5674_ = lean_nat_dec_eq(v___y_5672_, v___y_5671_);
if (v___x_5674_ == 0)
{
lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; uint8_t v___x_5678_; 
lean_dec_ref(v___y_5670_);
lean_inc(v___y_5672_);
lean_inc_ref(v___y_5673_);
v___x_5675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5675_, 0, v___y_5673_);
lean_ctor_set(v___x_5675_, 1, v___y_5672_);
v___x_5676_ = lean_unsigned_to_nat(0u);
v___x_5677_ = lean_byte_array_size(v___y_5673_);
v___x_5678_ = lean_nat_dec_le(v___y_5671_, v___x_5676_);
if (v___x_5678_ == 0)
{
v___y_5663_ = v___y_5672_;
v___y_5664_ = v___x_5675_;
v___y_5665_ = v___y_5673_;
v___y_5666_ = v___x_5677_;
v___y_5667_ = v___y_5671_;
goto v___jp_5662_;
}
else
{
lean_dec(v___y_5671_);
v___y_5663_ = v___y_5672_;
v___y_5664_ = v___x_5675_;
v___y_5665_ = v___y_5673_;
v___y_5666_ = v___x_5677_;
v___y_5667_ = v___x_5676_;
goto v___jp_5662_;
}
}
else
{
lean_object* v___x_5679_; lean_object* v___x_5680_; 
lean_dec_ref(v___y_5673_);
lean_dec(v___y_5672_);
lean_dec(v___y_5671_);
v___x_5679_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5680_, 0, v___y_5670_);
lean_ctor_set(v___x_5680_, 1, v___x_5679_);
return v___x_5680_;
}
}
v___jp_5681_:
{
lean_object* v___x_5687_; uint8_t v___x_5688_; 
v___x_5687_ = lean_byte_array_size(v___y_5685_);
v___x_5688_ = lean_nat_dec_le(v___x_5687_, v___y_5686_);
if (v___x_5688_ == 0)
{
lean_dec(v___y_5684_);
v___y_5670_ = v___y_5683_;
v___y_5671_ = v___y_5682_;
v___y_5672_ = v___y_5686_;
v___y_5673_ = v___y_5685_;
goto v___jp_5669_;
}
else
{
uint8_t v___x_5689_; 
v___x_5689_ = lean_nat_dec_lt(v___y_5686_, v___y_5684_);
lean_dec(v___y_5684_);
if (v___x_5689_ == 0)
{
v___y_5670_ = v___y_5683_;
v___y_5671_ = v___y_5682_;
v___y_5672_ = v___y_5686_;
v___y_5673_ = v___y_5685_;
goto v___jp_5669_;
}
else
{
lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; 
lean_dec_ref(v___y_5683_);
lean_dec(v___y_5682_);
v___x_5690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5690_, 0, v___y_5685_);
lean_ctor_set(v___x_5690_, 1, v___y_5686_);
v___x_5691_ = lean_box(0);
v___x_5692_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5692_, 0, v___x_5690_);
lean_ctor_set(v___x_5692_, 1, v___x_5691_);
return v___x_5692_;
}
}
}
v___jp_5693_:
{
uint8_t v___x_5699_; 
v___x_5699_ = lean_nat_dec_le(v___y_5695_, v___y_5698_);
if (v___x_5699_ == 0)
{
lean_dec(v___y_5698_);
lean_inc(v___y_5695_);
v___y_5682_ = v___y_5695_;
v___y_5683_ = v___y_5694_;
v___y_5684_ = v___y_5696_;
v___y_5685_ = v___y_5697_;
v___y_5686_ = v___y_5695_;
goto v___jp_5681_;
}
else
{
lean_object* v___x_5700_; uint8_t v___x_5701_; 
v___x_5700_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5701_ = lean_nat_dec_lt(v___y_5698_, v___x_5700_);
if (v___x_5701_ == 0)
{
lean_dec(v___y_5698_);
lean_inc(v___y_5695_);
v___y_5682_ = v___y_5695_;
v___y_5683_ = v___y_5694_;
v___y_5684_ = v___y_5696_;
v___y_5685_ = v___y_5697_;
v___y_5686_ = v___y_5695_;
goto v___jp_5681_;
}
else
{
size_t v___x_5702_; size_t v___x_5703_; size_t v___x_5704_; lean_object* v___x_5705_; 
v___x_5702_ = lean_usize_of_nat(v___y_5695_);
v___x_5703_ = lean_usize_of_nat(v___y_5698_);
lean_dec(v___y_5698_);
v___x_5704_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5697_, v___x_5702_, v___x_5703_);
v___x_5705_ = lean_usize_to_nat(v___x_5704_);
v___y_5682_ = v___y_5695_;
v___y_5683_ = v___y_5694_;
v___y_5684_ = v___y_5696_;
v___y_5685_ = v___y_5697_;
v___y_5686_ = v___x_5705_;
goto v___jp_5681_;
}
}
}
v___jp_5706_:
{
lean_object* v_stop_5710_; lean_object* v___x_5711_; uint8_t v___x_5712_; 
v_stop_5710_ = lean_nat_add(v_idx_5709_, v_maxChunkExtNameLength_5482_);
v___x_5711_ = lean_byte_array_size(v_array_5708_);
v___x_5712_ = lean_nat_dec_le(v_stop_5710_, v___x_5711_);
if (v___x_5712_ == 0)
{
v___y_5694_ = v_pos_5707_;
v___y_5695_ = v_idx_5709_;
v___y_5696_ = v_stop_5710_;
v___y_5697_ = v_array_5708_;
v___y_5698_ = v___x_5711_;
goto v___jp_5693_;
}
else
{
lean_inc(v_stop_5710_);
v___y_5694_ = v_pos_5707_;
v___y_5695_ = v_idx_5709_;
v___y_5696_ = v_stop_5710_;
v___y_5697_ = v_array_5708_;
v___y_5698_ = v_stop_5710_;
goto v___jp_5693_;
}
}
v___jp_5713_:
{
lean_object* v___x_5717_; uint8_t v___x_5718_; 
lean_inc(v___y_5716_);
lean_inc_ref(v___y_5715_);
v___x_5717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5717_, 0, v___y_5715_);
lean_ctor_set(v___x_5717_, 1, v___y_5716_);
v___x_5718_ = lean_nat_dec_lt(v___y_5716_, v___y_5714_);
lean_dec(v___y_5714_);
if (v___x_5718_ == 0)
{
v_pos_5707_ = v___x_5717_;
v_array_5708_ = v___y_5715_;
v_idx_5709_ = v___y_5716_;
goto v___jp_5706_;
}
else
{
uint8_t v___x_5719_; uint32_t v___x_5720_; uint32_t v___x_5721_; uint8_t v___x_5722_; 
v___x_5719_ = lean_byte_array_fget(v___y_5715_, v___y_5716_);
v___x_5720_ = lean_uint8_to_uint32(v___x_5719_);
v___x_5721_ = 32;
v___x_5722_ = lean_uint32_dec_eq(v___x_5720_, v___x_5721_);
if (v___x_5722_ == 0)
{
uint32_t v___x_5723_; uint8_t v___x_5724_; 
v___x_5723_ = 9;
v___x_5724_ = lean_uint32_dec_eq(v___x_5720_, v___x_5723_);
if (v___x_5724_ == 0)
{
v_pos_5707_ = v___x_5717_;
v_array_5708_ = v___y_5715_;
v_idx_5709_ = v___y_5716_;
goto v___jp_5706_;
}
else
{
lean_dec(v___y_5716_);
lean_dec_ref(v___y_5715_);
v_pos_5373_ = v___x_5717_;
goto v___jp_5372_;
}
}
else
{
lean_dec(v___y_5716_);
lean_dec_ref(v___y_5715_);
v_pos_5373_ = v___x_5717_;
goto v___jp_5372_;
}
}
}
v___jp_5725_:
{
uint8_t v___x_5730_; 
v___x_5730_ = lean_nat_dec_le(v___y_5727_, v___y_5729_);
if (v___x_5730_ == 0)
{
lean_dec(v___y_5728_);
v___y_5714_ = v___y_5727_;
v___y_5715_ = v___y_5726_;
v___y_5716_ = v___y_5729_;
goto v___jp_5713_;
}
else
{
uint8_t v___x_5731_; 
v___x_5731_ = lean_nat_dec_lt(v___y_5729_, v___y_5728_);
lean_dec(v___y_5728_);
if (v___x_5731_ == 0)
{
v___y_5714_ = v___y_5727_;
v___y_5715_ = v___y_5726_;
v___y_5716_ = v___y_5729_;
goto v___jp_5713_;
}
else
{
lean_object* v___x_5732_; lean_object* v___x_5733_; lean_object* v___x_5734_; 
lean_dec(v___y_5727_);
v___x_5732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5732_, 0, v___y_5726_);
lean_ctor_set(v___x_5732_, 1, v___y_5729_);
v___x_5733_ = lean_box(0);
v___x_5734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5734_, 0, v___x_5732_);
lean_ctor_set(v___x_5734_, 1, v___x_5733_);
return v___x_5734_;
}
}
}
v___jp_5735_:
{
uint8_t v___x_5741_; 
v___x_5741_ = lean_nat_dec_le(v___y_5738_, v___y_5740_);
if (v___x_5741_ == 0)
{
lean_dec(v___y_5740_);
v___y_5726_ = v___y_5737_;
v___y_5727_ = v___y_5736_;
v___y_5728_ = v___y_5739_;
v___y_5729_ = v___y_5738_;
goto v___jp_5725_;
}
else
{
lean_object* v___x_5742_; uint8_t v___x_5743_; 
v___x_5742_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5743_ = lean_nat_dec_lt(v___y_5740_, v___x_5742_);
if (v___x_5743_ == 0)
{
lean_dec(v___y_5740_);
v___y_5726_ = v___y_5737_;
v___y_5727_ = v___y_5736_;
v___y_5728_ = v___y_5739_;
v___y_5729_ = v___y_5738_;
goto v___jp_5725_;
}
else
{
size_t v___x_5744_; size_t v___x_5745_; size_t v___x_5746_; lean_object* v___x_5747_; 
v___x_5744_ = lean_usize_of_nat(v___y_5738_);
lean_dec(v___y_5738_);
v___x_5745_ = lean_usize_of_nat(v___y_5740_);
lean_dec(v___y_5740_);
v___x_5746_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5737_, v___x_5744_, v___x_5745_);
v___x_5747_ = lean_usize_to_nat(v___x_5746_);
v___y_5726_ = v___y_5737_;
v___y_5727_ = v___y_5736_;
v___y_5728_ = v___y_5739_;
v___y_5729_ = v___x_5747_;
goto v___jp_5725_;
}
}
}
v_resetjp_5750_:
{
lean_object* v_pos_5754_; lean_object* v_idx_5755_; lean_object* v___y_5770_; lean_object* v_stop_5782_; lean_object* v___y_5784_; lean_object* v___y_5792_; lean_object* v___x_5800_; uint8_t v___x_5801_; 
v_stop_5782_ = lean_nat_add(v_idx_5749_, v_maxSpaceSequence_5481_);
v___x_5800_ = lean_byte_array_size(v_array_5748_);
v___x_5801_ = lean_nat_dec_le(v_stop_5782_, v___x_5800_);
if (v___x_5801_ == 0)
{
v___y_5792_ = v___x_5800_;
goto v___jp_5791_;
}
else
{
lean_inc(v_stop_5782_);
v___y_5792_ = v_stop_5782_;
goto v___jp_5791_;
}
v___jp_5753_:
{
lean_object* v___x_5756_; uint8_t v___x_5757_; 
v___x_5756_ = lean_byte_array_size(v_array_5748_);
v___x_5757_ = lean_nat_dec_lt(v_idx_5755_, v___x_5756_);
if (v___x_5757_ == 0)
{
lean_object* v___x_5758_; lean_object* v___x_5759_; 
lean_dec(v_idx_5755_);
lean_dec_ref(v_array_5748_);
v___x_5758_ = lean_box(0);
v___x_5759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5759_, 0, v_pos_5754_);
lean_ctor_set(v___x_5759_, 1, v___x_5758_);
return v___x_5759_;
}
else
{
uint8_t v___x_5760_; uint8_t v_got_5761_; uint8_t v___x_5762_; 
v___x_5760_ = 59;
v_got_5761_ = lean_byte_array_fget(v_array_5748_, v_idx_5755_);
v___x_5762_ = lean_uint8_dec_eq(v_got_5761_, v___x_5760_);
if (v___x_5762_ == 0)
{
lean_object* v___x_5763_; lean_object* v___x_5764_; 
lean_dec(v_idx_5755_);
lean_dec_ref(v_array_5748_);
v___x_5763_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5));
v___x_5764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5764_, 0, v_pos_5754_);
lean_ctor_set(v___x_5764_, 1, v___x_5763_);
return v___x_5764_;
}
else
{
lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v_stop_5767_; uint8_t v___x_5768_; 
lean_dec_ref(v_pos_5754_);
v___x_5765_ = lean_unsigned_to_nat(1u);
v___x_5766_ = lean_nat_add(v_idx_5755_, v___x_5765_);
lean_dec(v_idx_5755_);
v_stop_5767_ = lean_nat_add(v___x_5766_, v_maxSpaceSequence_5481_);
v___x_5768_ = lean_nat_dec_le(v_stop_5767_, v___x_5756_);
if (v___x_5768_ == 0)
{
v___y_5736_ = v___x_5756_;
v___y_5737_ = v_array_5748_;
v___y_5738_ = v___x_5766_;
v___y_5739_ = v_stop_5767_;
v___y_5740_ = v___x_5756_;
goto v___jp_5735_;
}
else
{
lean_inc(v_stop_5767_);
v___y_5736_ = v___x_5756_;
v___y_5737_ = v_array_5748_;
v___y_5738_ = v___x_5766_;
v___y_5739_ = v_stop_5767_;
v___y_5740_ = v_stop_5767_;
goto v___jp_5735_;
}
}
}
}
v___jp_5769_:
{
lean_object* v___x_5772_; 
lean_inc(v___y_5770_);
lean_inc_ref(v_array_5748_);
if (v_isShared_5752_ == 0)
{
lean_ctor_set(v___x_5751_, 1, v___y_5770_);
v___x_5772_ = v___x_5751_;
goto v_reusejp_5771_;
}
else
{
lean_object* v_reuseFailAlloc_5781_; 
v_reuseFailAlloc_5781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5781_, 0, v_array_5748_);
lean_ctor_set(v_reuseFailAlloc_5781_, 1, v___y_5770_);
v___x_5772_ = v_reuseFailAlloc_5781_;
goto v_reusejp_5771_;
}
v_reusejp_5771_:
{
lean_object* v___x_5773_; uint8_t v___x_5774_; 
v___x_5773_ = lean_byte_array_size(v_array_5748_);
v___x_5774_ = lean_nat_dec_lt(v___y_5770_, v___x_5773_);
if (v___x_5774_ == 0)
{
v_pos_5754_ = v___x_5772_;
v_idx_5755_ = v___y_5770_;
goto v___jp_5753_;
}
else
{
uint8_t v___x_5775_; uint32_t v___x_5776_; uint32_t v___x_5777_; uint8_t v___x_5778_; 
v___x_5775_ = lean_byte_array_fget(v_array_5748_, v___y_5770_);
v___x_5776_ = lean_uint8_to_uint32(v___x_5775_);
v___x_5777_ = 32;
v___x_5778_ = lean_uint32_dec_eq(v___x_5776_, v___x_5777_);
if (v___x_5778_ == 0)
{
uint32_t v___x_5779_; uint8_t v___x_5780_; 
v___x_5779_ = 9;
v___x_5780_ = lean_uint32_dec_eq(v___x_5776_, v___x_5779_);
if (v___x_5780_ == 0)
{
v_pos_5754_ = v___x_5772_;
v_idx_5755_ = v___y_5770_;
goto v___jp_5753_;
}
else
{
lean_dec(v___y_5770_);
lean_dec_ref(v_array_5748_);
v_pos_5369_ = v___x_5772_;
goto v___jp_5368_;
}
}
else
{
lean_dec(v___y_5770_);
lean_dec_ref(v_array_5748_);
v_pos_5369_ = v___x_5772_;
goto v___jp_5368_;
}
}
}
}
v___jp_5783_:
{
lean_object* v___x_5785_; uint8_t v___x_5786_; 
v___x_5785_ = lean_byte_array_size(v_array_5748_);
v___x_5786_ = lean_nat_dec_le(v___x_5785_, v___y_5784_);
if (v___x_5786_ == 0)
{
lean_dec(v_stop_5782_);
v___y_5770_ = v___y_5784_;
goto v___jp_5769_;
}
else
{
uint8_t v___x_5787_; 
v___x_5787_ = lean_nat_dec_lt(v___y_5784_, v_stop_5782_);
lean_dec(v_stop_5782_);
if (v___x_5787_ == 0)
{
v___y_5770_ = v___y_5784_;
goto v___jp_5769_;
}
else
{
lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; 
lean_del_object(v___x_5751_);
v___x_5788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5788_, 0, v_array_5748_);
lean_ctor_set(v___x_5788_, 1, v___y_5784_);
v___x_5789_ = lean_box(0);
v___x_5790_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5790_, 0, v___x_5788_);
lean_ctor_set(v___x_5790_, 1, v___x_5789_);
return v___x_5790_;
}
}
}
v___jp_5791_:
{
uint8_t v___x_5793_; 
v___x_5793_ = lean_nat_dec_le(v_idx_5749_, v___y_5792_);
if (v___x_5793_ == 0)
{
lean_dec(v___y_5792_);
v___y_5784_ = v_idx_5749_;
goto v___jp_5783_;
}
else
{
lean_object* v___x_5794_; uint8_t v___x_5795_; 
v___x_5794_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5795_ = lean_nat_dec_lt(v___y_5792_, v___x_5794_);
if (v___x_5795_ == 0)
{
lean_dec(v___y_5792_);
v___y_5784_ = v_idx_5749_;
goto v___jp_5783_;
}
else
{
size_t v___x_5796_; size_t v___x_5797_; size_t v___x_5798_; lean_object* v___x_5799_; 
v___x_5796_ = lean_usize_of_nat(v_idx_5749_);
lean_dec(v_idx_5749_);
v___x_5797_ = lean_usize_of_nat(v___y_5792_);
lean_dec(v___y_5792_);
v___x_5798_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5748_, v___x_5796_, v___x_5797_);
v___x_5799_ = lean_usize_to_nat(v___x_5798_);
v___y_5784_ = v___x_5799_;
goto v___jp_5783_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object* v_limits_5803_, lean_object* v_a_5804_){
_start:
{
lean_object* v_res_5805_; 
v_res_5805_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5803_, v_a_5804_);
lean_dec_ref(v_limits_5803_);
return v_res_5805_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object* v_limits_5806_, lean_object* v___y_5807_){
_start:
{
lean_object* v___x_5808_; 
v___x_5808_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5806_, v___y_5807_);
if (lean_obj_tag(v___x_5808_) == 0)
{
lean_object* v_pos_5809_; lean_object* v_res_5810_; lean_object* v___x_5812_; uint8_t v_isShared_5813_; uint8_t v_isSharedCheck_5818_; 
v_pos_5809_ = lean_ctor_get(v___x_5808_, 0);
v_res_5810_ = lean_ctor_get(v___x_5808_, 1);
v_isSharedCheck_5818_ = !lean_is_exclusive(v___x_5808_);
if (v_isSharedCheck_5818_ == 0)
{
v___x_5812_ = v___x_5808_;
v_isShared_5813_ = v_isSharedCheck_5818_;
goto v_resetjp_5811_;
}
else
{
lean_inc(v_res_5810_);
lean_inc(v_pos_5809_);
lean_dec(v___x_5808_);
v___x_5812_ = lean_box(0);
v_isShared_5813_ = v_isSharedCheck_5818_;
goto v_resetjp_5811_;
}
v_resetjp_5811_:
{
lean_object* v___x_5814_; lean_object* v___x_5816_; 
v___x_5814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5814_, 0, v_res_5810_);
if (v_isShared_5813_ == 0)
{
lean_ctor_set(v___x_5812_, 1, v___x_5814_);
v___x_5816_ = v___x_5812_;
goto v_reusejp_5815_;
}
else
{
lean_object* v_reuseFailAlloc_5817_; 
v_reuseFailAlloc_5817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5817_, 0, v_pos_5809_);
lean_ctor_set(v_reuseFailAlloc_5817_, 1, v___x_5814_);
v___x_5816_ = v_reuseFailAlloc_5817_;
goto v_reusejp_5815_;
}
v_reusejp_5815_:
{
return v___x_5816_;
}
}
}
else
{
lean_object* v_pos_5819_; lean_object* v_err_5820_; lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5827_; 
v_pos_5819_ = lean_ctor_get(v___x_5808_, 0);
v_err_5820_ = lean_ctor_get(v___x_5808_, 1);
v_isSharedCheck_5827_ = !lean_is_exclusive(v___x_5808_);
if (v_isSharedCheck_5827_ == 0)
{
v___x_5822_ = v___x_5808_;
v_isShared_5823_ = v_isSharedCheck_5827_;
goto v_resetjp_5821_;
}
else
{
lean_inc(v_err_5820_);
lean_inc(v_pos_5819_);
lean_dec(v___x_5808_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5827_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v___x_5825_; 
if (v_isShared_5823_ == 0)
{
v___x_5825_ = v___x_5822_;
goto v_reusejp_5824_;
}
else
{
lean_object* v_reuseFailAlloc_5826_; 
v_reuseFailAlloc_5826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5826_, 0, v_pos_5819_);
lean_ctor_set(v_reuseFailAlloc_5826_, 1, v_err_5820_);
v___x_5825_ = v_reuseFailAlloc_5826_;
goto v_reusejp_5824_;
}
v_reusejp_5824_:
{
return v___x_5825_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object* v_limits_5828_, lean_object* v___y_5829_){
_start:
{
lean_object* v_res_5830_; 
v_res_5830_ = l_Std_Http_Protocol_H1_parseChunkSize___lam__0(v_limits_5828_, v___y_5829_);
lean_dec_ref(v_limits_5828_);
return v_res_5830_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object* v_as_5831_, size_t v_i_5832_, size_t v_stop_5833_, lean_object* v_b_5834_){
_start:
{
lean_object* v___y_5836_; uint8_t v___x_5840_; 
v___x_5840_ = lean_usize_dec_eq(v_i_5832_, v_stop_5833_);
if (v___x_5840_ == 0)
{
lean_object* v___x_5841_; 
v___x_5841_ = lean_array_uget_borrowed(v_as_5831_, v_i_5832_);
if (lean_obj_tag(v___x_5841_) == 0)
{
v___y_5836_ = v_b_5834_;
goto v___jp_5835_;
}
else
{
lean_object* v_val_5842_; lean_object* v___x_5843_; 
v_val_5842_ = lean_ctor_get(v___x_5841_, 0);
lean_inc(v_val_5842_);
v___x_5843_ = lean_array_push(v_b_5834_, v_val_5842_);
v___y_5836_ = v___x_5843_;
goto v___jp_5835_;
}
}
else
{
return v_b_5834_;
}
v___jp_5835_:
{
size_t v___x_5837_; size_t v___x_5838_; 
v___x_5837_ = ((size_t)1ULL);
v___x_5838_ = lean_usize_add(v_i_5832_, v___x_5837_);
v_i_5832_ = v___x_5838_;
v_b_5834_ = v___y_5836_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object* v_as_5844_, lean_object* v_i_5845_, lean_object* v_stop_5846_, lean_object* v_b_5847_){
_start:
{
size_t v_i_boxed_5848_; size_t v_stop_boxed_5849_; lean_object* v_res_5850_; 
v_i_boxed_5848_ = lean_unbox_usize(v_i_5845_);
lean_dec(v_i_5845_);
v_stop_boxed_5849_ = lean_unbox_usize(v_stop_5846_);
lean_dec(v_stop_5846_);
v_res_5850_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5844_, v_i_boxed_5848_, v_stop_boxed_5849_, v_b_5847_);
lean_dec_ref(v_as_5844_);
return v_res_5850_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object* v_as_5853_, lean_object* v_start_5854_, lean_object* v_stop_5855_){
_start:
{
lean_object* v___x_5856_; uint8_t v___x_5857_; 
v___x_5856_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0));
v___x_5857_ = lean_nat_dec_lt(v_start_5854_, v_stop_5855_);
if (v___x_5857_ == 0)
{
return v___x_5856_;
}
else
{
lean_object* v___x_5858_; uint8_t v___x_5859_; 
v___x_5858_ = lean_array_get_size(v_as_5853_);
v___x_5859_ = lean_nat_dec_le(v_stop_5855_, v___x_5858_);
if (v___x_5859_ == 0)
{
uint8_t v___x_5860_; 
v___x_5860_ = lean_nat_dec_lt(v_start_5854_, v___x_5858_);
if (v___x_5860_ == 0)
{
return v___x_5856_;
}
else
{
size_t v___x_5861_; size_t v___x_5862_; lean_object* v___x_5863_; 
v___x_5861_ = lean_usize_of_nat(v_start_5854_);
v___x_5862_ = lean_usize_of_nat(v___x_5858_);
v___x_5863_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5853_, v___x_5861_, v___x_5862_, v___x_5856_);
return v___x_5863_;
}
}
else
{
size_t v___x_5864_; size_t v___x_5865_; lean_object* v___x_5866_; 
v___x_5864_ = lean_usize_of_nat(v_start_5854_);
v___x_5865_ = lean_usize_of_nat(v_stop_5855_);
v___x_5866_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5853_, v___x_5864_, v___x_5865_, v___x_5856_);
return v___x_5866_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object* v_as_5867_, lean_object* v_start_5868_, lean_object* v_stop_5869_){
_start:
{
lean_object* v_res_5870_; 
v_res_5870_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_as_5867_, v_start_5868_, v_stop_5869_);
lean_dec(v_stop_5869_);
lean_dec(v_start_5868_);
lean_dec_ref(v_as_5867_);
return v_res_5870_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object* v_limits_5871_, lean_object* v_a_5872_){
_start:
{
lean_object* v___x_5873_; 
v___x_5873_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(v_a_5872_);
if (lean_obj_tag(v___x_5873_) == 0)
{
lean_object* v_pos_5874_; lean_object* v_res_5875_; lean_object* v_maxChunkExtensions_5876_; lean_object* v___f_5877_; lean_object* v___x_5878_; 
v_pos_5874_ = lean_ctor_get(v___x_5873_, 0);
lean_inc(v_pos_5874_);
v_res_5875_ = lean_ctor_get(v___x_5873_, 1);
lean_inc(v_res_5875_);
lean_dec_ref_known(v___x_5873_, 2);
v_maxChunkExtensions_5876_ = lean_ctor_get(v_limits_5871_, 12);
lean_inc(v_maxChunkExtensions_5876_);
v___f_5877_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5877_, 0, v_limits_5871_);
v___x_5878_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___f_5877_, v_maxChunkExtensions_5876_, v_pos_5874_);
lean_dec(v_maxChunkExtensions_5876_);
if (lean_obj_tag(v___x_5878_) == 0)
{
lean_object* v_pos_5879_; lean_object* v_res_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; 
v_pos_5879_ = lean_ctor_get(v___x_5878_, 0);
lean_inc(v_pos_5879_);
v_res_5880_ = lean_ctor_get(v___x_5878_, 1);
lean_inc(v_res_5880_);
lean_dec_ref_known(v___x_5878_, 2);
v___x_5881_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5882_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5881_, v_pos_5879_);
if (lean_obj_tag(v___x_5882_) == 0)
{
lean_object* v_pos_5883_; lean_object* v___x_5885_; uint8_t v_isShared_5886_; uint8_t v_isSharedCheck_5894_; 
v_pos_5883_ = lean_ctor_get(v___x_5882_, 0);
v_isSharedCheck_5894_ = !lean_is_exclusive(v___x_5882_);
if (v_isSharedCheck_5894_ == 0)
{
lean_object* v_unused_5895_; 
v_unused_5895_ = lean_ctor_get(v___x_5882_, 1);
lean_dec(v_unused_5895_);
v___x_5885_ = v___x_5882_;
v_isShared_5886_ = v_isSharedCheck_5894_;
goto v_resetjp_5884_;
}
else
{
lean_inc(v_pos_5883_);
lean_dec(v___x_5882_);
v___x_5885_ = lean_box(0);
v_isShared_5886_ = v_isSharedCheck_5894_;
goto v_resetjp_5884_;
}
v_resetjp_5884_:
{
lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; lean_object* v___x_5892_; 
v___x_5887_ = lean_unsigned_to_nat(0u);
v___x_5888_ = lean_array_get_size(v_res_5880_);
v___x_5889_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_res_5880_, v___x_5887_, v___x_5888_);
lean_dec(v_res_5880_);
v___x_5890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5890_, 0, v_res_5875_);
lean_ctor_set(v___x_5890_, 1, v___x_5889_);
if (v_isShared_5886_ == 0)
{
lean_ctor_set(v___x_5885_, 1, v___x_5890_);
v___x_5892_ = v___x_5885_;
goto v_reusejp_5891_;
}
else
{
lean_object* v_reuseFailAlloc_5893_; 
v_reuseFailAlloc_5893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5893_, 0, v_pos_5883_);
lean_ctor_set(v_reuseFailAlloc_5893_, 1, v___x_5890_);
v___x_5892_ = v_reuseFailAlloc_5893_;
goto v_reusejp_5891_;
}
v_reusejp_5891_:
{
return v___x_5892_;
}
}
}
else
{
lean_object* v_pos_5896_; lean_object* v_err_5897_; lean_object* v___x_5899_; uint8_t v_isShared_5900_; uint8_t v_isSharedCheck_5904_; 
lean_dec(v_res_5880_);
lean_dec(v_res_5875_);
v_pos_5896_ = lean_ctor_get(v___x_5882_, 0);
v_err_5897_ = lean_ctor_get(v___x_5882_, 1);
v_isSharedCheck_5904_ = !lean_is_exclusive(v___x_5882_);
if (v_isSharedCheck_5904_ == 0)
{
v___x_5899_ = v___x_5882_;
v_isShared_5900_ = v_isSharedCheck_5904_;
goto v_resetjp_5898_;
}
else
{
lean_inc(v_err_5897_);
lean_inc(v_pos_5896_);
lean_dec(v___x_5882_);
v___x_5899_ = lean_box(0);
v_isShared_5900_ = v_isSharedCheck_5904_;
goto v_resetjp_5898_;
}
v_resetjp_5898_:
{
lean_object* v___x_5902_; 
if (v_isShared_5900_ == 0)
{
v___x_5902_ = v___x_5899_;
goto v_reusejp_5901_;
}
else
{
lean_object* v_reuseFailAlloc_5903_; 
v_reuseFailAlloc_5903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5903_, 0, v_pos_5896_);
lean_ctor_set(v_reuseFailAlloc_5903_, 1, v_err_5897_);
v___x_5902_ = v_reuseFailAlloc_5903_;
goto v_reusejp_5901_;
}
v_reusejp_5901_:
{
return v___x_5902_;
}
}
}
}
else
{
lean_object* v_pos_5905_; lean_object* v_err_5906_; lean_object* v___x_5908_; uint8_t v_isShared_5909_; uint8_t v_isSharedCheck_5913_; 
lean_dec(v_res_5875_);
v_pos_5905_ = lean_ctor_get(v___x_5878_, 0);
v_err_5906_ = lean_ctor_get(v___x_5878_, 1);
v_isSharedCheck_5913_ = !lean_is_exclusive(v___x_5878_);
if (v_isSharedCheck_5913_ == 0)
{
v___x_5908_ = v___x_5878_;
v_isShared_5909_ = v_isSharedCheck_5913_;
goto v_resetjp_5907_;
}
else
{
lean_inc(v_err_5906_);
lean_inc(v_pos_5905_);
lean_dec(v___x_5878_);
v___x_5908_ = lean_box(0);
v_isShared_5909_ = v_isSharedCheck_5913_;
goto v_resetjp_5907_;
}
v_resetjp_5907_:
{
lean_object* v___x_5911_; 
if (v_isShared_5909_ == 0)
{
v___x_5911_ = v___x_5908_;
goto v_reusejp_5910_;
}
else
{
lean_object* v_reuseFailAlloc_5912_; 
v_reuseFailAlloc_5912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5912_, 0, v_pos_5905_);
lean_ctor_set(v_reuseFailAlloc_5912_, 1, v_err_5906_);
v___x_5911_ = v_reuseFailAlloc_5912_;
goto v_reusejp_5910_;
}
v_reusejp_5910_:
{
return v___x_5911_;
}
}
}
}
else
{
lean_object* v_pos_5914_; lean_object* v_err_5915_; lean_object* v___x_5917_; uint8_t v_isShared_5918_; uint8_t v_isSharedCheck_5922_; 
lean_dec_ref(v_limits_5871_);
v_pos_5914_ = lean_ctor_get(v___x_5873_, 0);
v_err_5915_ = lean_ctor_get(v___x_5873_, 1);
v_isSharedCheck_5922_ = !lean_is_exclusive(v___x_5873_);
if (v_isSharedCheck_5922_ == 0)
{
v___x_5917_ = v___x_5873_;
v_isShared_5918_ = v_isSharedCheck_5922_;
goto v_resetjp_5916_;
}
else
{
lean_inc(v_err_5915_);
lean_inc(v_pos_5914_);
lean_dec(v___x_5873_);
v___x_5917_ = lean_box(0);
v_isShared_5918_ = v_isSharedCheck_5922_;
goto v_resetjp_5916_;
}
v_resetjp_5916_:
{
lean_object* v___x_5920_; 
if (v_isShared_5918_ == 0)
{
v___x_5920_ = v___x_5917_;
goto v_reusejp_5919_;
}
else
{
lean_object* v_reuseFailAlloc_5921_; 
v_reuseFailAlloc_5921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5921_, 0, v_pos_5914_);
lean_ctor_set(v_reuseFailAlloc_5921_, 1, v_err_5915_);
v___x_5920_ = v_reuseFailAlloc_5921_;
goto v_reusejp_5919_;
}
v_reusejp_5919_:
{
return v___x_5920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object* v_x_5923_){
_start:
{
lean_object* v___x_5924_; 
v___x_5924_ = lean_obj_tag_nat(v_x_5923_);
return v___x_5924_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object* v_x_5925_){
_start:
{
lean_object* v_res_5926_; 
v_res_5926_ = l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(v_x_5925_);
lean_dec_ref(v_x_5925_);
return v_res_5926_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object* v_t_5927_, lean_object* v_k_5928_){
_start:
{
if (lean_obj_tag(v_t_5927_) == 0)
{
lean_object* v_data_5929_; lean_object* v___x_5930_; 
v_data_5929_ = lean_ctor_get(v_t_5927_, 0);
lean_inc_ref(v_data_5929_);
lean_dec_ref_known(v_t_5927_, 1);
v___x_5930_ = lean_apply_1(v_k_5928_, v_data_5929_);
return v___x_5930_;
}
else
{
lean_object* v_data_5931_; lean_object* v_remaining_5932_; lean_object* v___x_5933_; 
v_data_5931_ = lean_ctor_get(v_t_5927_, 0);
lean_inc_ref(v_data_5931_);
v_remaining_5932_ = lean_ctor_get(v_t_5927_, 1);
lean_inc(v_remaining_5932_);
lean_dec_ref_known(v_t_5927_, 2);
v___x_5933_ = lean_apply_2(v_k_5928_, v_data_5931_, v_remaining_5932_);
return v___x_5933_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object* v_motive_5934_, lean_object* v_ctorIdx_5935_, lean_object* v_t_5936_, lean_object* v_h_5937_, lean_object* v_k_5938_){
_start:
{
lean_object* v___x_5939_; 
v___x_5939_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5936_, v_k_5938_);
return v___x_5939_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object* v_motive_5940_, lean_object* v_ctorIdx_5941_, lean_object* v_t_5942_, lean_object* v_h_5943_, lean_object* v_k_5944_){
_start:
{
lean_object* v_res_5945_; 
v_res_5945_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim(v_motive_5940_, v_ctorIdx_5941_, v_t_5942_, v_h_5943_, v_k_5944_);
lean_dec(v_ctorIdx_5941_);
return v_res_5945_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object* v_t_5946_, lean_object* v_complete_5947_){
_start:
{
lean_object* v___x_5948_; 
v___x_5948_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5946_, v_complete_5947_);
return v___x_5948_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object* v_motive_5949_, lean_object* v_t_5950_, lean_object* v_h_5951_, lean_object* v_complete_5952_){
_start:
{
lean_object* v___x_5953_; 
v___x_5953_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5950_, v_complete_5952_);
return v___x_5953_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object* v_t_5954_, lean_object* v_incomplete_5955_){
_start:
{
lean_object* v___x_5956_; 
v___x_5956_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5954_, v_incomplete_5955_);
return v___x_5956_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object* v_motive_5957_, lean_object* v_t_5958_, lean_object* v_h_5959_, lean_object* v_incomplete_5960_){
_start:
{
lean_object* v___x_5961_; 
v___x_5961_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5958_, v_incomplete_5960_);
return v___x_5961_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object* v_limits_5962_, lean_object* v_a_5963_){
_start:
{
lean_object* v___x_5964_; 
v___x_5964_ = l_Std_Http_Protocol_H1_parseChunkSize(v_limits_5962_, v_a_5963_);
if (lean_obj_tag(v___x_5964_) == 0)
{
lean_object* v_res_5965_; lean_object* v_pos_5966_; lean_object* v___x_5968_; uint8_t v_isShared_5969_; uint8_t v_isSharedCheck_6006_; 
v_res_5965_ = lean_ctor_get(v___x_5964_, 1);
v_pos_5966_ = lean_ctor_get(v___x_5964_, 0);
v_isSharedCheck_6006_ = !lean_is_exclusive(v___x_5964_);
if (v_isSharedCheck_6006_ == 0)
{
v___x_5968_ = v___x_5964_;
v_isShared_5969_ = v_isSharedCheck_6006_;
goto v_resetjp_5967_;
}
else
{
lean_inc(v_res_5965_);
lean_inc(v_pos_5966_);
lean_dec(v___x_5964_);
v___x_5968_ = lean_box(0);
v_isShared_5969_ = v_isSharedCheck_6006_;
goto v_resetjp_5967_;
}
v_resetjp_5967_:
{
lean_object* v_fst_5970_; lean_object* v_snd_5971_; lean_object* v___x_5973_; uint8_t v_isShared_5974_; uint8_t v_isSharedCheck_6005_; 
v_fst_5970_ = lean_ctor_get(v_res_5965_, 0);
v_snd_5971_ = lean_ctor_get(v_res_5965_, 1);
v_isSharedCheck_6005_ = !lean_is_exclusive(v_res_5965_);
if (v_isSharedCheck_6005_ == 0)
{
v___x_5973_ = v_res_5965_;
v_isShared_5974_ = v_isSharedCheck_6005_;
goto v_resetjp_5972_;
}
else
{
lean_inc(v_snd_5971_);
lean_inc(v_fst_5970_);
lean_dec(v_res_5965_);
v___x_5973_ = lean_box(0);
v_isShared_5974_ = v_isSharedCheck_6005_;
goto v_resetjp_5972_;
}
v_resetjp_5972_:
{
lean_object* v___x_5975_; uint8_t v___x_5976_; 
v___x_5975_ = lean_unsigned_to_nat(0u);
v___x_5976_ = lean_nat_dec_eq(v_fst_5970_, v___x_5975_);
if (v___x_5976_ == 0)
{
lean_object* v___x_5977_; 
lean_del_object(v___x_5968_);
v___x_5977_ = l_Std_Internal_Parsec_ByteArray_take(v_fst_5970_, v_pos_5966_);
if (lean_obj_tag(v___x_5977_) == 0)
{
lean_object* v_pos_5978_; lean_object* v_res_5979_; lean_object* v___x_5981_; uint8_t v_isShared_5982_; uint8_t v_isSharedCheck_5991_; 
v_pos_5978_ = lean_ctor_get(v___x_5977_, 0);
v_res_5979_ = lean_ctor_get(v___x_5977_, 1);
v_isSharedCheck_5991_ = !lean_is_exclusive(v___x_5977_);
if (v_isSharedCheck_5991_ == 0)
{
v___x_5981_ = v___x_5977_;
v_isShared_5982_ = v_isSharedCheck_5991_;
goto v_resetjp_5980_;
}
else
{
lean_inc(v_res_5979_);
lean_inc(v_pos_5978_);
lean_dec(v___x_5977_);
v___x_5981_ = lean_box(0);
v_isShared_5982_ = v_isSharedCheck_5991_;
goto v_resetjp_5980_;
}
v_resetjp_5980_:
{
lean_object* v___x_5984_; 
if (v_isShared_5974_ == 0)
{
lean_ctor_set(v___x_5973_, 1, v_res_5979_);
lean_ctor_set(v___x_5973_, 0, v_snd_5971_);
v___x_5984_ = v___x_5973_;
goto v_reusejp_5983_;
}
else
{
lean_object* v_reuseFailAlloc_5990_; 
v_reuseFailAlloc_5990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5990_, 0, v_snd_5971_);
lean_ctor_set(v_reuseFailAlloc_5990_, 1, v_res_5979_);
v___x_5984_ = v_reuseFailAlloc_5990_;
goto v_reusejp_5983_;
}
v_reusejp_5983_:
{
lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5988_; 
v___x_5985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5985_, 0, v_fst_5970_);
lean_ctor_set(v___x_5985_, 1, v___x_5984_);
v___x_5986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5985_);
if (v_isShared_5982_ == 0)
{
lean_ctor_set(v___x_5981_, 1, v___x_5986_);
v___x_5988_ = v___x_5981_;
goto v_reusejp_5987_;
}
else
{
lean_object* v_reuseFailAlloc_5989_; 
v_reuseFailAlloc_5989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5989_, 0, v_pos_5978_);
lean_ctor_set(v_reuseFailAlloc_5989_, 1, v___x_5986_);
v___x_5988_ = v_reuseFailAlloc_5989_;
goto v_reusejp_5987_;
}
v_reusejp_5987_:
{
return v___x_5988_;
}
}
}
}
else
{
lean_object* v_pos_5992_; lean_object* v_err_5993_; lean_object* v___x_5995_; uint8_t v_isShared_5996_; uint8_t v_isSharedCheck_6000_; 
lean_del_object(v___x_5973_);
lean_dec(v_snd_5971_);
lean_dec(v_fst_5970_);
v_pos_5992_ = lean_ctor_get(v___x_5977_, 0);
v_err_5993_ = lean_ctor_get(v___x_5977_, 1);
v_isSharedCheck_6000_ = !lean_is_exclusive(v___x_5977_);
if (v_isSharedCheck_6000_ == 0)
{
v___x_5995_ = v___x_5977_;
v_isShared_5996_ = v_isSharedCheck_6000_;
goto v_resetjp_5994_;
}
else
{
lean_inc(v_err_5993_);
lean_inc(v_pos_5992_);
lean_dec(v___x_5977_);
v___x_5995_ = lean_box(0);
v_isShared_5996_ = v_isSharedCheck_6000_;
goto v_resetjp_5994_;
}
v_resetjp_5994_:
{
lean_object* v___x_5998_; 
if (v_isShared_5996_ == 0)
{
v___x_5998_ = v___x_5995_;
goto v_reusejp_5997_;
}
else
{
lean_object* v_reuseFailAlloc_5999_; 
v_reuseFailAlloc_5999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5999_, 0, v_pos_5992_);
lean_ctor_set(v_reuseFailAlloc_5999_, 1, v_err_5993_);
v___x_5998_ = v_reuseFailAlloc_5999_;
goto v_reusejp_5997_;
}
v_reusejp_5997_:
{
return v___x_5998_;
}
}
}
}
else
{
lean_object* v___x_6001_; lean_object* v___x_6003_; 
lean_del_object(v___x_5973_);
lean_dec(v_snd_5971_);
lean_dec(v_fst_5970_);
v___x_6001_ = lean_box(0);
if (v_isShared_5969_ == 0)
{
lean_ctor_set(v___x_5968_, 1, v___x_6001_);
v___x_6003_ = v___x_5968_;
goto v_reusejp_6002_;
}
else
{
lean_object* v_reuseFailAlloc_6004_; 
v_reuseFailAlloc_6004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6004_, 0, v_pos_5966_);
lean_ctor_set(v_reuseFailAlloc_6004_, 1, v___x_6001_);
v___x_6003_ = v_reuseFailAlloc_6004_;
goto v_reusejp_6002_;
}
v_reusejp_6002_:
{
return v___x_6003_;
}
}
}
}
}
else
{
lean_object* v_pos_6007_; lean_object* v_err_6008_; lean_object* v___x_6010_; uint8_t v_isShared_6011_; uint8_t v_isSharedCheck_6015_; 
v_pos_6007_ = lean_ctor_get(v___x_5964_, 0);
v_err_6008_ = lean_ctor_get(v___x_5964_, 1);
v_isSharedCheck_6015_ = !lean_is_exclusive(v___x_5964_);
if (v_isSharedCheck_6015_ == 0)
{
v___x_6010_ = v___x_5964_;
v_isShared_6011_ = v_isSharedCheck_6015_;
goto v_resetjp_6009_;
}
else
{
lean_inc(v_err_6008_);
lean_inc(v_pos_6007_);
lean_dec(v___x_5964_);
v___x_6010_ = lean_box(0);
v_isShared_6011_ = v_isSharedCheck_6015_;
goto v_resetjp_6009_;
}
v_resetjp_6009_:
{
lean_object* v___x_6013_; 
if (v_isShared_6011_ == 0)
{
v___x_6013_ = v___x_6010_;
goto v_reusejp_6012_;
}
else
{
lean_object* v_reuseFailAlloc_6014_; 
v_reuseFailAlloc_6014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6014_, 0, v_pos_6007_);
lean_ctor_set(v_reuseFailAlloc_6014_, 1, v_err_6008_);
v___x_6013_ = v_reuseFailAlloc_6014_;
goto v_reusejp_6012_;
}
v_reusejp_6012_:
{
return v___x_6013_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object* v_size_6016_, lean_object* v_it_6017_){
_start:
{
lean_object* v___x_6018_; lean_object* v___x_6019_; uint8_t v___x_6020_; 
v___x_6018_ = l_ByteArray_Iterator_remainingBytes(v_it_6017_);
v___x_6019_ = lean_unsigned_to_nat(0u);
v___x_6020_ = lean_nat_dec_eq(v___x_6018_, v___x_6019_);
if (v___x_6020_ == 0)
{
uint8_t v___x_6021_; 
v___x_6021_ = lean_nat_dec_lt(v___x_6018_, v_size_6016_);
if (v___x_6021_ == 0)
{
lean_object* v_array_6022_; lean_object* v_idx_6023_; lean_object* v___x_6025_; uint8_t v_isShared_6026_; uint8_t v_isSharedCheck_6042_; 
lean_dec(v___x_6018_);
v_array_6022_ = lean_ctor_get(v_it_6017_, 0);
v_idx_6023_ = lean_ctor_get(v_it_6017_, 1);
v_isSharedCheck_6042_ = !lean_is_exclusive(v_it_6017_);
if (v_isSharedCheck_6042_ == 0)
{
v___x_6025_ = v_it_6017_;
v_isShared_6026_ = v_isSharedCheck_6042_;
goto v_resetjp_6024_;
}
else
{
lean_inc(v_idx_6023_);
lean_inc(v_array_6022_);
lean_dec(v_it_6017_);
v___x_6025_ = lean_box(0);
v_isShared_6026_ = v_isSharedCheck_6042_;
goto v_resetjp_6024_;
}
v_resetjp_6024_:
{
lean_object* v___x_6027_; lean_object* v___x_6029_; 
v___x_6027_ = lean_nat_add(v_idx_6023_, v_size_6016_);
lean_inc(v___x_6027_);
lean_inc_ref(v_array_6022_);
if (v_isShared_6026_ == 0)
{
lean_ctor_set(v___x_6025_, 1, v___x_6027_);
v___x_6029_ = v___x_6025_;
goto v_reusejp_6028_;
}
else
{
lean_object* v_reuseFailAlloc_6041_; 
v_reuseFailAlloc_6041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6041_, 0, v_array_6022_);
lean_ctor_set(v_reuseFailAlloc_6041_, 1, v___x_6027_);
v___x_6029_ = v_reuseFailAlloc_6041_;
goto v_reusejp_6028_;
}
v_reusejp_6028_:
{
lean_object* v_lower_6031_; lean_object* v_upper_6032_; lean_object* v___x_6036_; lean_object* v___y_6038_; uint8_t v___x_6040_; 
v___x_6036_ = lean_byte_array_size(v_array_6022_);
v___x_6040_ = lean_nat_dec_le(v_idx_6023_, v___x_6019_);
if (v___x_6040_ == 0)
{
v___y_6038_ = v_idx_6023_;
goto v___jp_6037_;
}
else
{
lean_dec(v_idx_6023_);
v___y_6038_ = v___x_6019_;
goto v___jp_6037_;
}
v___jp_6030_:
{
lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; 
v___x_6033_ = l_ByteArray_toByteSlice(v_array_6022_, v_lower_6031_, v_upper_6032_);
v___x_6034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6034_, 0, v___x_6033_);
v___x_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6035_, 0, v___x_6029_);
lean_ctor_set(v___x_6035_, 1, v___x_6034_);
return v___x_6035_;
}
v___jp_6037_:
{
uint8_t v___x_6039_; 
v___x_6039_ = lean_nat_dec_le(v___x_6027_, v___x_6036_);
if (v___x_6039_ == 0)
{
lean_dec(v___x_6027_);
v_lower_6031_ = v___y_6038_;
v_upper_6032_ = v___x_6036_;
goto v___jp_6030_;
}
else
{
v_lower_6031_ = v___y_6038_;
v_upper_6032_ = v___x_6027_;
goto v___jp_6030_;
}
}
}
}
}
else
{
lean_object* v_array_6043_; lean_object* v_idx_6044_; lean_object* v___x_6046_; uint8_t v_isShared_6047_; uint8_t v_isSharedCheck_6064_; 
v_array_6043_ = lean_ctor_get(v_it_6017_, 0);
v_idx_6044_ = lean_ctor_get(v_it_6017_, 1);
v_isSharedCheck_6064_ = !lean_is_exclusive(v_it_6017_);
if (v_isSharedCheck_6064_ == 0)
{
v___x_6046_ = v_it_6017_;
v_isShared_6047_ = v_isSharedCheck_6064_;
goto v_resetjp_6045_;
}
else
{
lean_inc(v_idx_6044_);
lean_inc(v_array_6043_);
lean_dec(v_it_6017_);
v___x_6046_ = lean_box(0);
v_isShared_6047_ = v_isSharedCheck_6064_;
goto v_resetjp_6045_;
}
v_resetjp_6045_:
{
lean_object* v___x_6048_; lean_object* v___x_6050_; 
v___x_6048_ = lean_nat_add(v_idx_6044_, v___x_6018_);
lean_inc(v___x_6048_);
lean_inc_ref(v_array_6043_);
if (v_isShared_6047_ == 0)
{
lean_ctor_set(v___x_6046_, 1, v___x_6048_);
v___x_6050_ = v___x_6046_;
goto v_reusejp_6049_;
}
else
{
lean_object* v_reuseFailAlloc_6063_; 
v_reuseFailAlloc_6063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6063_, 0, v_array_6043_);
lean_ctor_set(v_reuseFailAlloc_6063_, 1, v___x_6048_);
v___x_6050_ = v_reuseFailAlloc_6063_;
goto v_reusejp_6049_;
}
v_reusejp_6049_:
{
lean_object* v_lower_6052_; lean_object* v_upper_6053_; lean_object* v___x_6058_; lean_object* v___y_6060_; uint8_t v___x_6062_; 
v___x_6058_ = lean_byte_array_size(v_array_6043_);
v___x_6062_ = lean_nat_dec_le(v_idx_6044_, v___x_6019_);
if (v___x_6062_ == 0)
{
v___y_6060_ = v_idx_6044_;
goto v___jp_6059_;
}
else
{
lean_dec(v_idx_6044_);
v___y_6060_ = v___x_6019_;
goto v___jp_6059_;
}
v___jp_6051_:
{
lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; lean_object* v___x_6057_; 
v___x_6054_ = l_ByteArray_toByteSlice(v_array_6043_, v_lower_6052_, v_upper_6053_);
v___x_6055_ = lean_nat_sub(v_size_6016_, v___x_6018_);
lean_dec(v___x_6018_);
v___x_6056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6056_, 0, v___x_6054_);
lean_ctor_set(v___x_6056_, 1, v___x_6055_);
v___x_6057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6057_, 0, v___x_6050_);
lean_ctor_set(v___x_6057_, 1, v___x_6056_);
return v___x_6057_;
}
v___jp_6059_:
{
uint8_t v___x_6061_; 
v___x_6061_ = lean_nat_dec_le(v___x_6048_, v___x_6058_);
if (v___x_6061_ == 0)
{
lean_dec(v___x_6048_);
v_lower_6052_ = v___y_6060_;
v_upper_6053_ = v___x_6058_;
goto v___jp_6051_;
}
else
{
v_lower_6052_ = v___y_6060_;
v_upper_6053_ = v___x_6048_;
goto v___jp_6051_;
}
}
}
}
}
}
else
{
lean_object* v___x_6065_; lean_object* v___x_6066_; 
lean_dec(v___x_6018_);
v___x_6065_ = lean_box(0);
v___x_6066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6066_, 0, v_it_6017_);
lean_ctor_set(v___x_6066_, 1, v___x_6065_);
return v___x_6066_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object* v_size_6067_, lean_object* v_it_6068_){
_start:
{
lean_object* v_res_6069_; 
v_res_6069_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6067_, v_it_6068_);
lean_dec(v_size_6067_);
return v_res_6069_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object* v_size_6070_, lean_object* v_a_6071_){
_start:
{
lean_object* v___x_6072_; 
v___x_6072_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6070_, v_a_6071_);
if (lean_obj_tag(v___x_6072_) == 0)
{
lean_object* v_res_6073_; 
v_res_6073_ = lean_ctor_get(v___x_6072_, 1);
if (lean_obj_tag(v_res_6073_) == 0)
{
lean_object* v_pos_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; 
lean_inc_ref(v_res_6073_);
v_pos_6074_ = lean_ctor_get(v___x_6072_, 0);
lean_inc(v_pos_6074_);
lean_dec_ref_known(v___x_6072_, 2);
v___x_6075_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6076_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6075_, v_pos_6074_);
if (lean_obj_tag(v___x_6076_) == 0)
{
lean_object* v_pos_6077_; lean_object* v___x_6079_; uint8_t v_isShared_6080_; uint8_t v_isSharedCheck_6084_; 
v_pos_6077_ = lean_ctor_get(v___x_6076_, 0);
v_isSharedCheck_6084_ = !lean_is_exclusive(v___x_6076_);
if (v_isSharedCheck_6084_ == 0)
{
lean_object* v_unused_6085_; 
v_unused_6085_ = lean_ctor_get(v___x_6076_, 1);
lean_dec(v_unused_6085_);
v___x_6079_ = v___x_6076_;
v_isShared_6080_ = v_isSharedCheck_6084_;
goto v_resetjp_6078_;
}
else
{
lean_inc(v_pos_6077_);
lean_dec(v___x_6076_);
v___x_6079_ = lean_box(0);
v_isShared_6080_ = v_isSharedCheck_6084_;
goto v_resetjp_6078_;
}
v_resetjp_6078_:
{
lean_object* v___x_6082_; 
if (v_isShared_6080_ == 0)
{
lean_ctor_set(v___x_6079_, 1, v_res_6073_);
v___x_6082_ = v___x_6079_;
goto v_reusejp_6081_;
}
else
{
lean_object* v_reuseFailAlloc_6083_; 
v_reuseFailAlloc_6083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6083_, 0, v_pos_6077_);
lean_ctor_set(v_reuseFailAlloc_6083_, 1, v_res_6073_);
v___x_6082_ = v_reuseFailAlloc_6083_;
goto v_reusejp_6081_;
}
v_reusejp_6081_:
{
return v___x_6082_;
}
}
}
else
{
lean_object* v_pos_6086_; lean_object* v_err_6087_; lean_object* v___x_6089_; uint8_t v_isShared_6090_; uint8_t v_isSharedCheck_6094_; 
lean_dec_ref_known(v_res_6073_, 1);
v_pos_6086_ = lean_ctor_get(v___x_6076_, 0);
v_err_6087_ = lean_ctor_get(v___x_6076_, 1);
v_isSharedCheck_6094_ = !lean_is_exclusive(v___x_6076_);
if (v_isSharedCheck_6094_ == 0)
{
v___x_6089_ = v___x_6076_;
v_isShared_6090_ = v_isSharedCheck_6094_;
goto v_resetjp_6088_;
}
else
{
lean_inc(v_err_6087_);
lean_inc(v_pos_6086_);
lean_dec(v___x_6076_);
v___x_6089_ = lean_box(0);
v_isShared_6090_ = v_isSharedCheck_6094_;
goto v_resetjp_6088_;
}
v_resetjp_6088_:
{
lean_object* v___x_6092_; 
if (v_isShared_6090_ == 0)
{
v___x_6092_ = v___x_6089_;
goto v_reusejp_6091_;
}
else
{
lean_object* v_reuseFailAlloc_6093_; 
v_reuseFailAlloc_6093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6093_, 0, v_pos_6086_);
lean_ctor_set(v_reuseFailAlloc_6093_, 1, v_err_6087_);
v___x_6092_ = v_reuseFailAlloc_6093_;
goto v_reusejp_6091_;
}
v_reusejp_6091_:
{
return v___x_6092_;
}
}
}
}
else
{
return v___x_6072_;
}
}
else
{
return v___x_6072_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object* v_size_6095_, lean_object* v_a_6096_){
_start:
{
lean_object* v_res_6097_; 
v_res_6097_ = l_Std_Http_Protocol_H1_parseChunkSizedData(v_size_6095_, v_a_6096_);
lean_dec(v_size_6095_);
return v_res_6097_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object* v_s_6098_, lean_object* v_p_6099_){
_start:
{
lean_object* v___y_6101_; lean_object* v___y_6102_; uint32_t v___y_6106_; lean_object* v___x_6118_; uint8_t v_decide_6119_; 
v___x_6118_ = lean_string_utf8_byte_size(v_s_6098_);
v_decide_6119_ = lean_nat_dec_eq(v_p_6099_, v___x_6118_);
if (v_decide_6119_ == 0)
{
uint32_t v___x_6120_; uint32_t v___x_6121_; uint8_t v___x_6122_; 
v___x_6120_ = lean_string_utf8_get_fast(v_s_6098_, v_p_6099_);
v___x_6121_ = 65;
v___x_6122_ = lean_uint32_dec_le(v___x_6121_, v___x_6120_);
if (v___x_6122_ == 0)
{
v___y_6106_ = v___x_6120_;
goto v___jp_6105_;
}
else
{
uint32_t v___x_6123_; uint8_t v___x_6124_; 
v___x_6123_ = 90;
v___x_6124_ = lean_uint32_dec_le(v___x_6120_, v___x_6123_);
if (v___x_6124_ == 0)
{
v___y_6106_ = v___x_6120_;
goto v___jp_6105_;
}
else
{
uint32_t v___x_6125_; uint32_t v___x_6126_; 
v___x_6125_ = 32;
v___x_6126_ = lean_uint32_add(v___x_6120_, v___x_6125_);
v___y_6106_ = v___x_6126_;
goto v___jp_6105_;
}
}
}
else
{
lean_dec(v_p_6099_);
return v_s_6098_;
}
v___jp_6100_:
{
lean_object* v___x_6103_; 
v___x_6103_ = lean_nat_add(v_p_6099_, v___y_6102_);
lean_dec(v_p_6099_);
v_s_6098_ = v___y_6101_;
v_p_6099_ = v___x_6103_;
goto _start;
}
v___jp_6105_:
{
lean_object* v___x_6107_; uint32_t v___x_6108_; uint8_t v___x_6109_; 
lean_inc(v_p_6099_);
v___x_6107_ = lean_string_utf8_set(v_s_6098_, v_p_6099_, v___y_6106_);
v___x_6108_ = 127;
v___x_6109_ = lean_uint32_dec_le(v___y_6106_, v___x_6108_);
if (v___x_6109_ == 0)
{
uint32_t v___x_6110_; uint8_t v___x_6111_; 
v___x_6110_ = 2047;
v___x_6111_ = lean_uint32_dec_le(v___y_6106_, v___x_6110_);
if (v___x_6111_ == 0)
{
uint32_t v___x_6112_; uint8_t v___x_6113_; 
v___x_6112_ = 65535;
v___x_6113_ = lean_uint32_dec_le(v___y_6106_, v___x_6112_);
if (v___x_6113_ == 0)
{
lean_object* v___x_6114_; 
v___x_6114_ = lean_unsigned_to_nat(4u);
v___y_6101_ = v___x_6107_;
v___y_6102_ = v___x_6114_;
goto v___jp_6100_;
}
else
{
lean_object* v___x_6115_; 
v___x_6115_ = lean_unsigned_to_nat(3u);
v___y_6101_ = v___x_6107_;
v___y_6102_ = v___x_6115_;
goto v___jp_6100_;
}
}
else
{
lean_object* v___x_6116_; 
v___x_6116_ = lean_unsigned_to_nat(2u);
v___y_6101_ = v___x_6107_;
v___y_6102_ = v___x_6116_;
goto v___jp_6100_;
}
}
else
{
lean_object* v___x_6117_; 
v___x_6117_ = lean_unsigned_to_nat(1u);
v___y_6101_ = v___x_6107_;
v___y_6102_ = v___x_6117_;
goto v___jp_6100_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(lean_object* v_name_6131_){
_start:
{
lean_object* v___x_6132_; lean_object* v_n_6133_; lean_object* v___x_6134_; uint8_t v___x_6135_; 
v___x_6132_ = lean_unsigned_to_nat(0u);
v_n_6133_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6131_, v___x_6132_);
v___x_6134_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0));
v___x_6135_ = lean_string_dec_eq(v_n_6133_, v___x_6134_);
if (v___x_6135_ == 0)
{
lean_object* v___x_6136_; uint8_t v___x_6137_; 
v___x_6136_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1));
v___x_6137_ = lean_string_dec_eq(v_n_6133_, v___x_6136_);
if (v___x_6137_ == 0)
{
lean_object* v___x_6138_; uint8_t v___x_6139_; 
v___x_6138_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2));
v___x_6139_ = lean_string_dec_eq(v_n_6133_, v___x_6138_);
if (v___x_6139_ == 0)
{
lean_object* v___x_6140_; uint8_t v___x_6141_; 
v___x_6140_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3));
v___x_6141_ = lean_string_dec_eq(v_n_6133_, v___x_6140_);
if (v___x_6141_ == 0)
{
lean_object* v___x_6142_; uint8_t v___x_6143_; 
v___x_6142_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_6143_ = lean_string_dec_eq(v_n_6133_, v___x_6142_);
if (v___x_6143_ == 0)
{
lean_object* v___x_6144_; uint8_t v___x_6145_; 
v___x_6144_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_6145_ = lean_string_dec_eq(v_n_6133_, v___x_6144_);
if (v___x_6145_ == 0)
{
lean_object* v___x_6146_; uint8_t v___x_6147_; 
v___x_6146_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_6147_ = lean_string_dec_eq(v_n_6133_, v___x_6146_);
lean_dec_ref(v_n_6133_);
return v___x_6147_;
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6145_;
}
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6143_;
}
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6141_;
}
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6139_;
}
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6137_;
}
}
else
{
lean_dec_ref(v_n_6133_);
return v___x_6135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object* v_name_6148_){
_start:
{
uint8_t v_res_6149_; lean_object* v_r_6150_; 
v_res_6149_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6148_);
v_r_6150_ = lean_box(v_res_6149_);
return v_r_6150_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object* v_name_6155_){
_start:
{
lean_object* v___x_6156_; lean_object* v_n_6157_; uint8_t v___x_6158_; 
v___x_6156_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_name_6155_);
v_n_6157_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6155_, v___x_6156_);
v___x_6158_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6155_);
if (v___x_6158_ == 0)
{
lean_object* v___x_6159_; uint8_t v___x_6160_; 
v___x_6159_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0));
v___x_6160_ = lean_string_dec_eq(v_n_6157_, v___x_6159_);
if (v___x_6160_ == 0)
{
lean_object* v___x_6161_; uint8_t v___x_6162_; 
v___x_6161_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1));
v___x_6162_ = lean_string_dec_eq(v_n_6157_, v___x_6161_);
if (v___x_6162_ == 0)
{
lean_object* v___x_6163_; uint8_t v___x_6164_; 
v___x_6163_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2));
v___x_6164_ = lean_string_dec_eq(v_n_6157_, v___x_6163_);
if (v___x_6164_ == 0)
{
lean_object* v___x_6165_; uint8_t v___x_6166_; 
v___x_6165_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_6166_ = lean_string_dec_eq(v_n_6157_, v___x_6165_);
if (v___x_6166_ == 0)
{
lean_object* v___x_6167_; uint8_t v___x_6168_; 
v___x_6167_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3));
v___x_6168_ = lean_string_dec_eq(v_n_6157_, v___x_6167_);
lean_dec_ref(v_n_6157_);
return v___x_6168_;
}
else
{
lean_dec_ref(v_n_6157_);
return v___x_6166_;
}
}
else
{
lean_dec_ref(v_n_6157_);
return v___x_6164_;
}
}
else
{
lean_dec_ref(v_n_6157_);
return v___x_6162_;
}
}
else
{
lean_dec_ref(v_n_6157_);
return v___x_6160_;
}
}
else
{
lean_dec_ref(v_n_6157_);
return v___x_6158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object* v_name_6169_){
_start:
{
uint8_t v_res_6170_; lean_object* v_r_6171_; 
v_res_6170_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_name_6169_);
v_r_6171_ = lean_box(v_res_6170_);
return v_r_6171_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object* v_limits_6173_, uint8_t v_strict_6174_, lean_object* v_a_6175_){
_start:
{
lean_object* v___x_6176_; 
v___x_6176_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_6173_, v_a_6175_);
if (lean_obj_tag(v___x_6176_) == 0)
{
lean_object* v_res_6177_; 
v_res_6177_ = lean_ctor_get(v___x_6176_, 1);
lean_inc(v_res_6177_);
if (lean_obj_tag(v_res_6177_) == 1)
{
lean_object* v_val_6178_; lean_object* v___x_6180_; uint8_t v_isShared_6181_; uint8_t v_isSharedCheck_6199_; 
v_val_6178_ = lean_ctor_get(v_res_6177_, 0);
v_isSharedCheck_6199_ = !lean_is_exclusive(v_res_6177_);
if (v_isSharedCheck_6199_ == 0)
{
v___x_6180_ = v_res_6177_;
v_isShared_6181_ = v_isSharedCheck_6199_;
goto v_resetjp_6179_;
}
else
{
lean_inc(v_val_6178_);
lean_dec(v_res_6177_);
v___x_6180_ = lean_box(0);
v_isShared_6181_ = v_isSharedCheck_6199_;
goto v_resetjp_6179_;
}
v_resetjp_6179_:
{
if (v_strict_6174_ == 0)
{
lean_del_object(v___x_6180_);
lean_dec(v_val_6178_);
return v___x_6176_;
}
else
{
lean_object* v_pos_6182_; lean_object* v_fst_6183_; uint8_t v___x_6184_; 
v_pos_6182_ = lean_ctor_get(v___x_6176_, 0);
v_fst_6183_ = lean_ctor_get(v_val_6178_, 0);
lean_inc_n(v_fst_6183_, 2);
lean_dec(v_val_6178_);
v___x_6184_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_fst_6183_);
if (v___x_6184_ == 0)
{
lean_dec(v_fst_6183_);
lean_del_object(v___x_6180_);
return v___x_6176_;
}
else
{
lean_object* v___x_6186_; uint8_t v_isShared_6187_; uint8_t v_isSharedCheck_6196_; 
lean_inc(v_pos_6182_);
v_isSharedCheck_6196_ = !lean_is_exclusive(v___x_6176_);
if (v_isSharedCheck_6196_ == 0)
{
lean_object* v_unused_6197_; lean_object* v_unused_6198_; 
v_unused_6197_ = lean_ctor_get(v___x_6176_, 1);
lean_dec(v_unused_6197_);
v_unused_6198_ = lean_ctor_get(v___x_6176_, 0);
lean_dec(v_unused_6198_);
v___x_6186_ = v___x_6176_;
v_isShared_6187_ = v_isSharedCheck_6196_;
goto v_resetjp_6185_;
}
else
{
lean_dec(v___x_6176_);
v___x_6186_ = lean_box(0);
v_isShared_6187_ = v_isSharedCheck_6196_;
goto v_resetjp_6185_;
}
v_resetjp_6185_:
{
lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6191_; 
v___x_6188_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0));
v___x_6189_ = lean_string_append(v___x_6188_, v_fst_6183_);
lean_dec(v_fst_6183_);
if (v_isShared_6181_ == 0)
{
lean_ctor_set(v___x_6180_, 0, v___x_6189_);
v___x_6191_ = v___x_6180_;
goto v_reusejp_6190_;
}
else
{
lean_object* v_reuseFailAlloc_6195_; 
v_reuseFailAlloc_6195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6195_, 0, v___x_6189_);
v___x_6191_ = v_reuseFailAlloc_6195_;
goto v_reusejp_6190_;
}
v_reusejp_6190_:
{
lean_object* v___x_6193_; 
if (v_isShared_6187_ == 0)
{
lean_ctor_set_tag(v___x_6186_, 1);
lean_ctor_set(v___x_6186_, 1, v___x_6191_);
v___x_6193_ = v___x_6186_;
goto v_reusejp_6192_;
}
else
{
lean_object* v_reuseFailAlloc_6194_; 
v_reuseFailAlloc_6194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6194_, 0, v_pos_6182_);
lean_ctor_set(v_reuseFailAlloc_6194_, 1, v___x_6191_);
v___x_6193_ = v_reuseFailAlloc_6194_;
goto v_reusejp_6192_;
}
v_reusejp_6192_:
{
return v___x_6193_;
}
}
}
}
}
}
}
else
{
lean_dec(v_res_6177_);
return v___x_6176_;
}
}
else
{
return v___x_6176_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object* v_limits_6200_, lean_object* v_strict_6201_, lean_object* v_a_6202_){
_start:
{
uint8_t v_strict_boxed_6203_; lean_object* v_res_6204_; 
v_strict_boxed_6203_ = lean_unbox(v_strict_6201_);
v_res_6204_ = l_Std_Http_Protocol_H1_parseTrailerHeader(v_limits_6200_, v_strict_boxed_6203_, v_a_6202_);
lean_dec_ref(v_limits_6200_);
return v_res_6204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object* v_limits_6205_, lean_object* v_a_6206_){
_start:
{
lean_object* v_maxTrailerHeaders_6207_; uint8_t v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; 
v_maxTrailerHeaders_6207_ = lean_ctor_get(v_limits_6205_, 20);
lean_inc(v_maxTrailerHeaders_6207_);
v___x_6208_ = 1;
v___x_6209_ = lean_box(v___x_6208_);
v___x_6210_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseTrailerHeader___boxed), 3, 2);
lean_closure_set(v___x_6210_, 0, v_limits_6205_);
lean_closure_set(v___x_6210_, 1, v___x_6209_);
v___x_6211_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___x_6210_, v_maxTrailerHeaders_6207_, v_a_6206_);
lean_dec(v_maxTrailerHeaders_6207_);
if (lean_obj_tag(v___x_6211_) == 0)
{
lean_object* v_pos_6212_; lean_object* v_res_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; 
v_pos_6212_ = lean_ctor_get(v___x_6211_, 0);
lean_inc(v_pos_6212_);
v_res_6213_ = lean_ctor_get(v___x_6211_, 1);
lean_inc(v_res_6213_);
lean_dec_ref_known(v___x_6211_, 2);
v___x_6214_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6215_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6214_, v_pos_6212_);
if (lean_obj_tag(v___x_6215_) == 0)
{
lean_object* v_pos_6216_; lean_object* v___x_6218_; uint8_t v_isShared_6219_; uint8_t v_isSharedCheck_6223_; 
v_pos_6216_ = lean_ctor_get(v___x_6215_, 0);
v_isSharedCheck_6223_ = !lean_is_exclusive(v___x_6215_);
if (v_isSharedCheck_6223_ == 0)
{
lean_object* v_unused_6224_; 
v_unused_6224_ = lean_ctor_get(v___x_6215_, 1);
lean_dec(v_unused_6224_);
v___x_6218_ = v___x_6215_;
v_isShared_6219_ = v_isSharedCheck_6223_;
goto v_resetjp_6217_;
}
else
{
lean_inc(v_pos_6216_);
lean_dec(v___x_6215_);
v___x_6218_ = lean_box(0);
v_isShared_6219_ = v_isSharedCheck_6223_;
goto v_resetjp_6217_;
}
v_resetjp_6217_:
{
lean_object* v___x_6221_; 
if (v_isShared_6219_ == 0)
{
lean_ctor_set(v___x_6218_, 1, v_res_6213_);
v___x_6221_ = v___x_6218_;
goto v_reusejp_6220_;
}
else
{
lean_object* v_reuseFailAlloc_6222_; 
v_reuseFailAlloc_6222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6222_, 0, v_pos_6216_);
lean_ctor_set(v_reuseFailAlloc_6222_, 1, v_res_6213_);
v___x_6221_ = v_reuseFailAlloc_6222_;
goto v_reusejp_6220_;
}
v_reusejp_6220_:
{
return v___x_6221_;
}
}
}
else
{
lean_object* v_pos_6225_; lean_object* v_err_6226_; lean_object* v___x_6228_; uint8_t v_isShared_6229_; uint8_t v_isSharedCheck_6233_; 
lean_dec(v_res_6213_);
v_pos_6225_ = lean_ctor_get(v___x_6215_, 0);
v_err_6226_ = lean_ctor_get(v___x_6215_, 1);
v_isSharedCheck_6233_ = !lean_is_exclusive(v___x_6215_);
if (v_isSharedCheck_6233_ == 0)
{
v___x_6228_ = v___x_6215_;
v_isShared_6229_ = v_isSharedCheck_6233_;
goto v_resetjp_6227_;
}
else
{
lean_inc(v_err_6226_);
lean_inc(v_pos_6225_);
lean_dec(v___x_6215_);
v___x_6228_ = lean_box(0);
v_isShared_6229_ = v_isSharedCheck_6233_;
goto v_resetjp_6227_;
}
v_resetjp_6227_:
{
lean_object* v___x_6231_; 
if (v_isShared_6229_ == 0)
{
v___x_6231_ = v___x_6228_;
goto v_reusejp_6230_;
}
else
{
lean_object* v_reuseFailAlloc_6232_; 
v_reuseFailAlloc_6232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6232_, 0, v_pos_6225_);
lean_ctor_set(v_reuseFailAlloc_6232_, 1, v_err_6226_);
v___x_6231_ = v_reuseFailAlloc_6232_;
goto v_reusejp_6230_;
}
v_reusejp_6230_:
{
return v___x_6231_;
}
}
}
}
else
{
return v___x_6211_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t v_c_6234_){
_start:
{
uint32_t v___x_6235_; uint32_t v___x_6243_; uint8_t v___x_6244_; 
v___x_6235_ = lean_uint8_to_uint32(v_c_6234_);
v___x_6243_ = 33;
v___x_6244_ = lean_uint32_dec_le(v___x_6243_, v___x_6235_);
if (v___x_6244_ == 0)
{
goto v___jp_6236_;
}
else
{
uint32_t v___x_6245_; uint8_t v___x_6246_; 
v___x_6245_ = 126;
v___x_6246_ = lean_uint32_dec_le(v___x_6235_, v___x_6245_);
if (v___x_6246_ == 0)
{
goto v___jp_6236_;
}
else
{
return v___x_6246_;
}
}
v___jp_6236_:
{
uint32_t v___x_6237_; uint8_t v___x_6238_; 
v___x_6237_ = 128;
v___x_6238_ = lean_uint32_dec_le(v___x_6237_, v___x_6235_);
if (v___x_6238_ == 0)
{
uint32_t v___x_6239_; uint8_t v___x_6240_; 
v___x_6239_ = 32;
v___x_6240_ = lean_uint32_dec_eq(v___x_6235_, v___x_6239_);
if (v___x_6240_ == 0)
{
uint32_t v___x_6241_; uint8_t v___x_6242_; 
v___x_6241_ = 9;
v___x_6242_ = lean_uint32_dec_eq(v___x_6235_, v___x_6241_);
return v___x_6242_;
}
else
{
return v___x_6240_;
}
}
else
{
return v___x_6238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object* v_c_6247_){
_start:
{
uint8_t v_c_boxed_6248_; uint8_t v_res_6249_; lean_object* v_r_6250_; 
v_c_boxed_6248_ = lean_unbox(v_c_6247_);
v_res_6249_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(v_c_boxed_6248_);
v_r_6250_ = lean_box(v_res_6249_);
return v_r_6250_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t v___y_6251_){
_start:
{
uint32_t v___x_6252_; uint32_t v___x_6260_; uint8_t v___x_6261_; 
v___x_6252_ = lean_uint8_to_uint32(v___y_6251_);
v___x_6260_ = 33;
v___x_6261_ = lean_uint32_dec_le(v___x_6260_, v___x_6252_);
if (v___x_6261_ == 0)
{
goto v___jp_6253_;
}
else
{
uint32_t v___x_6262_; uint8_t v___x_6263_; 
v___x_6262_ = 126;
v___x_6263_ = lean_uint32_dec_le(v___x_6252_, v___x_6262_);
if (v___x_6263_ == 0)
{
goto v___jp_6253_;
}
else
{
return v___x_6263_;
}
}
v___jp_6253_:
{
uint32_t v___x_6254_; uint8_t v___x_6255_; 
v___x_6254_ = 128;
v___x_6255_ = lean_uint32_dec_le(v___x_6254_, v___x_6252_);
if (v___x_6255_ == 0)
{
uint32_t v___x_6256_; uint8_t v___x_6257_; 
v___x_6256_ = 32;
v___x_6257_ = lean_uint32_dec_eq(v___x_6252_, v___x_6256_);
if (v___x_6257_ == 0)
{
uint32_t v___x_6258_; uint8_t v___x_6259_; 
v___x_6258_ = 9;
v___x_6259_ = lean_uint32_dec_eq(v___x_6252_, v___x_6258_);
return v___x_6259_;
}
else
{
return v___x_6257_;
}
}
else
{
return v___x_6255_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object* v___y_6264_){
_start:
{
uint8_t v___y_559__boxed_6265_; uint8_t v_res_6266_; lean_object* v_r_6267_; 
v___y_559__boxed_6265_ = lean_unbox(v___y_6264_);
v_res_6266_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(v___y_559__boxed_6265_);
v_r_6267_ = lean_box(v_res_6266_);
return v_r_6267_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object* v_limits_6269_, lean_object* v_a_6270_){
_start:
{
lean_object* v___y_6272_; lean_object* v___y_6273_; lean_object* v_maxReasonPhraseLength_6279_; lean_object* v_array_6280_; lean_object* v_idx_6281_; lean_object* v___x_6283_; uint8_t v_isShared_6284_; uint8_t v_isSharedCheck_6343_; 
v_maxReasonPhraseLength_6279_ = lean_ctor_get(v_limits_6269_, 19);
v_array_6280_ = lean_ctor_get(v_a_6270_, 0);
v_idx_6281_ = lean_ctor_get(v_a_6270_, 1);
v_isSharedCheck_6343_ = !lean_is_exclusive(v_a_6270_);
if (v_isSharedCheck_6343_ == 0)
{
v___x_6283_ = v_a_6270_;
v_isShared_6284_ = v_isSharedCheck_6343_;
goto v_resetjp_6282_;
}
else
{
lean_inc(v_idx_6281_);
lean_inc(v_array_6280_);
lean_dec(v_a_6270_);
v___x_6283_ = lean_box(0);
v_isShared_6284_ = v_isSharedCheck_6343_;
goto v_resetjp_6282_;
}
v___jp_6271_:
{
lean_object* v___x_6274_; lean_object* v___x_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; lean_object* v___x_6278_; 
v___x_6274_ = l_ByteSlice_toByteArray(v___y_6272_);
lean_dec_ref(v___y_6272_);
v___x_6275_ = lean_unsigned_to_nat(0u);
v___x_6276_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_6277_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_6274_, v___x_6275_, v___x_6276_);
lean_dec_ref(v___x_6274_);
v___x_6278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6278_, 0, v___y_6273_);
lean_ctor_set(v___x_6278_, 1, v___x_6277_);
return v___x_6278_;
}
v_resetjp_6282_:
{
lean_object* v___f_6285_; lean_object* v___y_6287_; lean_object* v_lower_6288_; lean_object* v_upper_6289_; lean_object* v___y_6310_; lean_object* v___y_6311_; lean_object* v___y_6312_; lean_object* v___y_6313_; lean_object* v___y_6316_; lean_object* v_stop_6323_; lean_object* v___y_6325_; lean_object* v___y_6333_; lean_object* v___x_6341_; uint8_t v___x_6342_; 
v___f_6285_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0));
v_stop_6323_ = lean_nat_add(v_idx_6281_, v_maxReasonPhraseLength_6279_);
v___x_6341_ = lean_byte_array_size(v_array_6280_);
v___x_6342_ = lean_nat_dec_le(v_stop_6323_, v___x_6341_);
if (v___x_6342_ == 0)
{
v___y_6333_ = v___x_6341_;
goto v___jp_6332_;
}
else
{
lean_inc(v_stop_6323_);
v___y_6333_ = v_stop_6323_;
goto v___jp_6332_;
}
v___jp_6286_:
{
lean_object* v___x_6290_; lean_object* v___x_6291_; uint8_t v___x_6292_; 
v___x_6290_ = l_ByteArray_toByteSlice(v_array_6280_, v_lower_6288_, v_upper_6289_);
v___x_6291_ = l_ByteSlice_size(v___x_6290_);
v___x_6292_ = lean_nat_dec_eq(v___x_6291_, v_maxReasonPhraseLength_6279_);
lean_dec(v___x_6291_);
if (v___x_6292_ == 0)
{
v___y_6272_ = v___x_6290_;
v___y_6273_ = v___y_6287_;
goto v___jp_6271_;
}
else
{
lean_object* v___x_6293_; lean_object* v___x_6294_; lean_object* v_snd_6295_; lean_object* v_snd_6296_; uint8_t v___x_6297_; 
v___x_6293_ = lean_unsigned_to_nat(0u);
v___x_6294_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_6285_, v___x_6293_, v___y_6287_);
v_snd_6295_ = lean_ctor_get(v___x_6294_, 1);
lean_inc(v_snd_6295_);
lean_dec_ref(v___x_6294_);
v_snd_6296_ = lean_ctor_get(v_snd_6295_, 1);
v___x_6297_ = lean_unbox(v_snd_6296_);
if (v___x_6297_ == 0)
{
lean_object* v_fst_6298_; 
v_fst_6298_ = lean_ctor_get(v_snd_6295_, 0);
lean_inc(v_fst_6298_);
lean_dec(v_snd_6295_);
v___y_6272_ = v___x_6290_;
v___y_6273_ = v_fst_6298_;
goto v___jp_6271_;
}
else
{
lean_object* v_fst_6299_; lean_object* v___x_6301_; uint8_t v_isShared_6302_; uint8_t v_isSharedCheck_6307_; 
lean_dec_ref(v___x_6290_);
v_fst_6299_ = lean_ctor_get(v_snd_6295_, 0);
v_isSharedCheck_6307_ = !lean_is_exclusive(v_snd_6295_);
if (v_isSharedCheck_6307_ == 0)
{
lean_object* v_unused_6308_; 
v_unused_6308_ = lean_ctor_get(v_snd_6295_, 1);
lean_dec(v_unused_6308_);
v___x_6301_ = v_snd_6295_;
v_isShared_6302_ = v_isSharedCheck_6307_;
goto v_resetjp_6300_;
}
else
{
lean_inc(v_fst_6299_);
lean_dec(v_snd_6295_);
v___x_6301_ = lean_box(0);
v_isShared_6302_ = v_isSharedCheck_6307_;
goto v_resetjp_6300_;
}
v_resetjp_6300_:
{
lean_object* v___x_6303_; lean_object* v___x_6305_; 
v___x_6303_ = lean_box(0);
if (v_isShared_6302_ == 0)
{
lean_ctor_set_tag(v___x_6301_, 1);
lean_ctor_set(v___x_6301_, 1, v___x_6303_);
v___x_6305_ = v___x_6301_;
goto v_reusejp_6304_;
}
else
{
lean_object* v_reuseFailAlloc_6306_; 
v_reuseFailAlloc_6306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6306_, 0, v_fst_6299_);
lean_ctor_set(v_reuseFailAlloc_6306_, 1, v___x_6303_);
v___x_6305_ = v_reuseFailAlloc_6306_;
goto v_reusejp_6304_;
}
v_reusejp_6304_:
{
return v___x_6305_;
}
}
}
}
}
v___jp_6309_:
{
uint8_t v___x_6314_; 
v___x_6314_ = lean_nat_dec_le(v___y_6311_, v___y_6312_);
if (v___x_6314_ == 0)
{
lean_dec(v___y_6311_);
v___y_6287_ = v___y_6310_;
v_lower_6288_ = v___y_6313_;
v_upper_6289_ = v___y_6312_;
goto v___jp_6286_;
}
else
{
lean_dec(v___y_6312_);
v___y_6287_ = v___y_6310_;
v_lower_6288_ = v___y_6313_;
v_upper_6289_ = v___y_6311_;
goto v___jp_6286_;
}
}
v___jp_6315_:
{
lean_object* v___x_6318_; 
lean_inc(v___y_6316_);
lean_inc_ref(v_array_6280_);
if (v_isShared_6284_ == 0)
{
lean_ctor_set(v___x_6283_, 1, v___y_6316_);
v___x_6318_ = v___x_6283_;
goto v_reusejp_6317_;
}
else
{
lean_object* v_reuseFailAlloc_6322_; 
v_reuseFailAlloc_6322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6322_, 0, v_array_6280_);
lean_ctor_set(v_reuseFailAlloc_6322_, 1, v___y_6316_);
v___x_6318_ = v_reuseFailAlloc_6322_;
goto v_reusejp_6317_;
}
v_reusejp_6317_:
{
lean_object* v___x_6319_; lean_object* v___x_6320_; uint8_t v___x_6321_; 
v___x_6319_ = lean_unsigned_to_nat(0u);
v___x_6320_ = lean_byte_array_size(v_array_6280_);
v___x_6321_ = lean_nat_dec_le(v_idx_6281_, v___x_6319_);
if (v___x_6321_ == 0)
{
v___y_6310_ = v___x_6318_;
v___y_6311_ = v___y_6316_;
v___y_6312_ = v___x_6320_;
v___y_6313_ = v_idx_6281_;
goto v___jp_6309_;
}
else
{
lean_dec(v_idx_6281_);
v___y_6310_ = v___x_6318_;
v___y_6311_ = v___y_6316_;
v___y_6312_ = v___x_6320_;
v___y_6313_ = v___x_6319_;
goto v___jp_6309_;
}
}
}
v___jp_6324_:
{
lean_object* v___x_6326_; uint8_t v___x_6327_; 
v___x_6326_ = lean_byte_array_size(v_array_6280_);
v___x_6327_ = lean_nat_dec_le(v___x_6326_, v___y_6325_);
if (v___x_6327_ == 0)
{
lean_dec(v_stop_6323_);
v___y_6316_ = v___y_6325_;
goto v___jp_6315_;
}
else
{
uint8_t v___x_6328_; 
v___x_6328_ = lean_nat_dec_lt(v___y_6325_, v_stop_6323_);
lean_dec(v_stop_6323_);
if (v___x_6328_ == 0)
{
v___y_6316_ = v___y_6325_;
goto v___jp_6315_;
}
else
{
lean_object* v___x_6329_; lean_object* v___x_6330_; lean_object* v___x_6331_; 
lean_del_object(v___x_6283_);
lean_dec(v_idx_6281_);
v___x_6329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6329_, 0, v_array_6280_);
lean_ctor_set(v___x_6329_, 1, v___y_6325_);
v___x_6330_ = lean_box(0);
v___x_6331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6331_, 0, v___x_6329_);
lean_ctor_set(v___x_6331_, 1, v___x_6330_);
return v___x_6331_;
}
}
}
v___jp_6332_:
{
uint8_t v___x_6334_; 
v___x_6334_ = lean_nat_dec_le(v_idx_6281_, v___y_6333_);
if (v___x_6334_ == 0)
{
lean_dec(v___y_6333_);
lean_inc(v_idx_6281_);
v___y_6325_ = v_idx_6281_;
goto v___jp_6324_;
}
else
{
lean_object* v___x_6335_; uint8_t v___x_6336_; 
v___x_6335_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_6336_ = lean_nat_dec_lt(v___y_6333_, v___x_6335_);
if (v___x_6336_ == 0)
{
lean_dec(v___y_6333_);
lean_inc(v_idx_6281_);
v___y_6325_ = v_idx_6281_;
goto v___jp_6324_;
}
else
{
size_t v___x_6337_; size_t v___x_6338_; size_t v___x_6339_; lean_object* v___x_6340_; 
v___x_6337_ = lean_usize_of_nat(v_idx_6281_);
v___x_6338_ = lean_usize_of_nat(v___y_6333_);
lean_dec(v___y_6333_);
v___x_6339_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_array_6280_, v___x_6337_, v___x_6338_);
v___x_6340_ = lean_usize_to_nat(v___x_6339_);
v___y_6325_ = v___x_6340_;
goto v___jp_6324_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object* v_limits_6344_, lean_object* v_a_6345_){
_start:
{
lean_object* v_res_6346_; 
v_res_6346_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6344_, v_a_6345_);
lean_dec_ref(v_limits_6344_);
return v_res_6346_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object* v_x_6347_){
_start:
{
if (lean_obj_tag(v_x_6347_) == 0)
{
uint8_t v___x_6348_; 
v___x_6348_ = 1;
return v___x_6348_;
}
else
{
lean_object* v_head_6349_; lean_object* v_tail_6350_; uint32_t v___x_6356_; uint32_t v___x_6357_; uint8_t v___x_6358_; 
v_head_6349_ = lean_ctor_get(v_x_6347_, 0);
v_tail_6350_ = lean_ctor_get(v_x_6347_, 1);
v___x_6356_ = 9;
v___x_6357_ = lean_unbox_uint32(v_head_6349_);
v___x_6358_ = lean_uint32_dec_eq(v___x_6357_, v___x_6356_);
if (v___x_6358_ == 0)
{
uint32_t v___x_6359_; uint32_t v___x_6360_; uint8_t v___x_6361_; 
v___x_6359_ = 32;
v___x_6360_ = lean_unbox_uint32(v_head_6349_);
v___x_6361_ = lean_uint32_dec_eq(v___x_6360_, v___x_6359_);
if (v___x_6361_ == 0)
{
uint32_t v___x_6362_; uint32_t v___x_6363_; uint8_t v___x_6364_; 
v___x_6362_ = 33;
v___x_6363_ = lean_unbox_uint32(v_head_6349_);
v___x_6364_ = lean_uint32_dec_le(v___x_6362_, v___x_6363_);
if (v___x_6364_ == 0)
{
goto v___jp_6351_;
}
else
{
uint32_t v___x_6365_; uint32_t v___x_6366_; uint8_t v___x_6367_; 
v___x_6365_ = 126;
v___x_6366_ = lean_unbox_uint32(v_head_6349_);
v___x_6367_ = lean_uint32_dec_le(v___x_6366_, v___x_6365_);
if (v___x_6367_ == 0)
{
goto v___jp_6351_;
}
else
{
v_x_6347_ = v_tail_6350_;
goto _start;
}
}
}
else
{
v_x_6347_ = v_tail_6350_;
goto _start;
}
}
else
{
v_x_6347_ = v_tail_6350_;
goto _start;
}
v___jp_6351_:
{
uint32_t v___x_6352_; uint32_t v___x_6353_; uint8_t v___x_6354_; 
v___x_6352_ = 128;
v___x_6353_ = lean_unbox_uint32(v_head_6349_);
v___x_6354_ = lean_uint32_dec_le(v___x_6352_, v___x_6353_);
if (v___x_6354_ == 0)
{
return v___x_6354_;
}
else
{
v_x_6347_ = v_tail_6350_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object* v_x_6371_){
_start:
{
uint8_t v_res_6372_; lean_object* v_r_6373_; 
v_res_6372_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v_x_6371_);
lean_dec(v_x_6371_);
v_r_6373_ = lean_box(v_res_6372_);
return v_r_6373_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object* v_limits_6377_, lean_object* v_a_6378_){
_start:
{
lean_object* v___y_6383_; lean_object* v___y_6387_; lean_object* v_array_6390_; lean_object* v_idx_6391_; lean_object* v___x_6392_; uint8_t v___x_6393_; 
v_array_6390_ = lean_ctor_get(v_a_6378_, 0);
v_idx_6391_ = lean_ctor_get(v_a_6378_, 1);
v___x_6392_ = lean_byte_array_size(v_array_6390_);
v___x_6393_ = lean_nat_dec_lt(v_idx_6391_, v___x_6392_);
if (v___x_6393_ == 0)
{
lean_object* v___x_6394_; lean_object* v___x_6395_; 
v___x_6394_ = lean_box(0);
v___x_6395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6395_, 0, v_a_6378_);
lean_ctor_set(v___x_6395_, 1, v___x_6394_);
return v___x_6395_;
}
else
{
uint8_t v_c_6396_; uint8_t v___x_6397_; uint8_t v___x_6398_; 
v_c_6396_ = lean_byte_array_fget(v_array_6390_, v_idx_6391_);
v___x_6397_ = 48;
v___x_6398_ = lean_uint8_dec_le(v___x_6397_, v_c_6396_);
if (v___x_6398_ == 0)
{
goto v___jp_6379_;
}
else
{
uint8_t v___x_6399_; uint8_t v___x_6400_; 
v___x_6399_ = 57;
v___x_6400_ = lean_uint8_dec_le(v_c_6396_, v___x_6399_);
if (v___x_6400_ == 0)
{
goto v___jp_6379_;
}
else
{
lean_object* v___x_6402_; uint8_t v_isShared_6403_; uint8_t v_isSharedCheck_6500_; 
lean_inc(v_idx_6391_);
lean_inc_ref(v_array_6390_);
v_isSharedCheck_6500_ = !lean_is_exclusive(v_a_6378_);
if (v_isSharedCheck_6500_ == 0)
{
lean_object* v_unused_6501_; lean_object* v_unused_6502_; 
v_unused_6501_ = lean_ctor_get(v_a_6378_, 1);
lean_dec(v_unused_6501_);
v_unused_6502_ = lean_ctor_get(v_a_6378_, 0);
lean_dec(v_unused_6502_);
v___x_6402_ = v_a_6378_;
v_isShared_6403_ = v_isSharedCheck_6500_;
goto v_resetjp_6401_;
}
else
{
lean_dec(v_a_6378_);
v___x_6402_ = lean_box(0);
v_isShared_6403_ = v_isSharedCheck_6500_;
goto v_resetjp_6401_;
}
v_resetjp_6401_:
{
lean_object* v___x_6404_; lean_object* v___x_6405_; lean_object* v_it_x27_6407_; 
v___x_6404_ = lean_unsigned_to_nat(1u);
v___x_6405_ = lean_nat_add(v_idx_6391_, v___x_6404_);
lean_dec(v_idx_6391_);
lean_inc(v___x_6405_);
lean_inc_ref(v_array_6390_);
if (v_isShared_6403_ == 0)
{
lean_ctor_set(v___x_6402_, 1, v___x_6405_);
v_it_x27_6407_ = v___x_6402_;
goto v_reusejp_6406_;
}
else
{
lean_object* v_reuseFailAlloc_6499_; 
v_reuseFailAlloc_6499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6499_, 0, v_array_6390_);
lean_ctor_set(v_reuseFailAlloc_6499_, 1, v___x_6405_);
v_it_x27_6407_ = v_reuseFailAlloc_6499_;
goto v_reusejp_6406_;
}
v_reusejp_6406_:
{
uint8_t v___x_6411_; 
v___x_6411_ = lean_nat_dec_lt(v___x_6405_, v___x_6392_);
if (v___x_6411_ == 0)
{
lean_object* v___x_6412_; lean_object* v___x_6413_; 
lean_dec(v___x_6405_);
lean_dec_ref(v_array_6390_);
v___x_6412_ = lean_box(0);
v___x_6413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6413_, 0, v_it_x27_6407_);
lean_ctor_set(v___x_6413_, 1, v___x_6412_);
return v___x_6413_;
}
else
{
uint8_t v_c_6414_; uint8_t v___x_6415_; 
v_c_6414_ = lean_byte_array_fget(v_array_6390_, v___x_6405_);
v___x_6415_ = lean_uint8_dec_le(v___x_6397_, v_c_6414_);
if (v___x_6415_ == 0)
{
lean_dec(v___x_6405_);
lean_dec_ref(v_array_6390_);
goto v___jp_6408_;
}
else
{
uint8_t v___x_6416_; 
v___x_6416_ = lean_uint8_dec_le(v_c_6414_, v___x_6399_);
if (v___x_6416_ == 0)
{
lean_dec(v___x_6405_);
lean_dec_ref(v_array_6390_);
goto v___jp_6408_;
}
else
{
lean_object* v___x_6417_; lean_object* v_it_x27_6418_; uint8_t v___x_6422_; 
lean_dec_ref(v_it_x27_6407_);
v___x_6417_ = lean_nat_add(v___x_6405_, v___x_6404_);
lean_dec(v___x_6405_);
lean_inc(v___x_6417_);
lean_inc_ref(v_array_6390_);
v_it_x27_6418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6418_, 0, v_array_6390_);
lean_ctor_set(v_it_x27_6418_, 1, v___x_6417_);
v___x_6422_ = lean_nat_dec_lt(v___x_6417_, v___x_6392_);
if (v___x_6422_ == 0)
{
lean_object* v___x_6423_; lean_object* v___x_6424_; 
lean_dec(v___x_6417_);
lean_dec_ref(v_array_6390_);
v___x_6423_ = lean_box(0);
v___x_6424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6424_, 0, v_it_x27_6418_);
lean_ctor_set(v___x_6424_, 1, v___x_6423_);
return v___x_6424_;
}
else
{
uint8_t v_c_6425_; uint8_t v___x_6426_; 
v_c_6425_ = lean_byte_array_fget(v_array_6390_, v___x_6417_);
v___x_6426_ = lean_uint8_dec_le(v___x_6397_, v_c_6425_);
if (v___x_6426_ == 0)
{
lean_dec(v___x_6417_);
lean_dec_ref(v_array_6390_);
goto v___jp_6419_;
}
else
{
uint8_t v___x_6427_; 
v___x_6427_ = lean_uint8_dec_le(v_c_6425_, v___x_6399_);
if (v___x_6427_ == 0)
{
lean_dec(v___x_6417_);
lean_dec_ref(v_array_6390_);
goto v___jp_6419_;
}
else
{
lean_object* v___x_6428_; uint32_t v___x_6429_; uint32_t v___x_6430_; lean_object* v___x_6431_; lean_object* v_it_x27_6432_; uint32_t v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; lean_object* v___x_6439_; lean_object* v___x_6440_; lean_object* v___x_6441_; lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; lean_object* v___y_6447_; lean_object* v___y_6448_; lean_object* v_pos_6479_; lean_object* v_idx_6480_; lean_object* v_err_6481_; uint8_t v___x_6485_; 
lean_dec_ref_known(v_it_x27_6418_, 2);
v___x_6428_ = lean_unsigned_to_nat(48u);
v___x_6429_ = lean_uint8_to_uint32(v_c_6396_);
v___x_6430_ = lean_uint8_to_uint32(v_c_6414_);
v___x_6431_ = lean_nat_add(v___x_6417_, v___x_6404_);
lean_dec(v___x_6417_);
lean_inc(v___x_6431_);
lean_inc_ref(v_array_6390_);
v_it_x27_6432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6432_, 0, v_array_6390_);
lean_ctor_set(v_it_x27_6432_, 1, v___x_6431_);
v___x_6433_ = lean_uint8_to_uint32(v_c_6425_);
v___x_6434_ = lean_uint32_to_nat(v___x_6429_);
v___x_6435_ = lean_nat_sub(v___x_6434_, v___x_6428_);
lean_dec(v___x_6434_);
v___x_6436_ = lean_unsigned_to_nat(100u);
v___x_6437_ = lean_nat_mul(v___x_6435_, v___x_6436_);
lean_dec(v___x_6435_);
v___x_6438_ = lean_uint32_to_nat(v___x_6430_);
v___x_6439_ = lean_nat_sub(v___x_6438_, v___x_6428_);
lean_dec(v___x_6438_);
v___x_6440_ = lean_unsigned_to_nat(10u);
v___x_6441_ = lean_nat_mul(v___x_6439_, v___x_6440_);
lean_dec(v___x_6439_);
v___x_6442_ = lean_nat_add(v___x_6437_, v___x_6441_);
lean_dec(v___x_6441_);
lean_dec(v___x_6437_);
v___x_6443_ = lean_uint32_to_nat(v___x_6433_);
v___x_6444_ = lean_nat_sub(v___x_6443_, v___x_6428_);
lean_dec(v___x_6443_);
v___x_6445_ = lean_nat_add(v___x_6442_, v___x_6444_);
lean_dec(v___x_6444_);
lean_dec(v___x_6442_);
v___x_6485_ = lean_nat_dec_lt(v___x_6431_, v___x_6392_);
if (v___x_6485_ == 0)
{
lean_object* v___x_6486_; 
lean_dec_ref(v_array_6390_);
v___x_6486_ = lean_box(0);
lean_inc(v___x_6431_);
v_pos_6479_ = v_it_x27_6432_;
v_idx_6480_ = v___x_6431_;
v_err_6481_ = v___x_6486_;
goto v___jp_6478_;
}
else
{
uint8_t v___x_6487_; uint8_t v_got_6488_; uint8_t v___x_6489_; 
v___x_6487_ = 32;
v_got_6488_ = lean_byte_array_fget(v_array_6390_, v___x_6431_);
v___x_6489_ = lean_uint8_dec_eq(v_got_6488_, v___x_6487_);
if (v___x_6489_ == 0)
{
lean_object* v___x_6490_; 
lean_dec_ref(v_array_6390_);
v___x_6490_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
lean_inc(v___x_6431_);
v_pos_6479_ = v_it_x27_6432_;
v_idx_6480_ = v___x_6431_;
v_err_6481_ = v___x_6490_;
goto v___jp_6478_;
}
else
{
lean_object* v___x_6491_; lean_object* v___x_6492_; lean_object* v___x_6493_; 
lean_dec_ref_known(v_it_x27_6432_, 2);
v___x_6491_ = lean_nat_add(v___x_6431_, v___x_6404_);
v___x_6492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6492_, 0, v_array_6390_);
lean_ctor_set(v___x_6492_, 1, v___x_6491_);
v___x_6493_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6377_, v___x_6492_);
if (lean_obj_tag(v___x_6493_) == 0)
{
lean_object* v_pos_6494_; lean_object* v_res_6495_; 
lean_dec(v___x_6431_);
v_pos_6494_ = lean_ctor_get(v___x_6493_, 0);
lean_inc(v_pos_6494_);
v_res_6495_ = lean_ctor_get(v___x_6493_, 1);
lean_inc(v_res_6495_);
lean_dec_ref_known(v___x_6493_, 2);
v___y_6447_ = v_pos_6494_;
v___y_6448_ = v_res_6495_;
goto v___jp_6446_;
}
else
{
lean_object* v_pos_6496_; lean_object* v___x_6497_; lean_object* v_idx_6498_; 
v_pos_6496_ = lean_ctor_get(v___x_6493_, 0);
lean_inc(v_pos_6496_);
lean_dec_ref_known(v___x_6493_, 2);
v___x_6497_ = lean_box(0);
v_idx_6498_ = lean_ctor_get(v_pos_6496_, 1);
lean_inc(v_idx_6498_);
v_pos_6479_ = v_pos_6496_;
v_idx_6480_ = v_idx_6498_;
v_err_6481_ = v___x_6497_;
goto v___jp_6478_;
}
}
}
v___jp_6446_:
{
lean_object* v___x_6449_; lean_object* v___x_6450_; 
v___x_6449_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6450_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6449_, v___y_6447_);
if (lean_obj_tag(v___x_6450_) == 0)
{
lean_object* v_pos_6451_; lean_object* v___x_6453_; uint8_t v_isShared_6454_; uint8_t v_isSharedCheck_6467_; 
v_pos_6451_ = lean_ctor_get(v___x_6450_, 0);
v_isSharedCheck_6467_ = !lean_is_exclusive(v___x_6450_);
if (v_isSharedCheck_6467_ == 0)
{
lean_object* v_unused_6468_; 
v_unused_6468_ = lean_ctor_get(v___x_6450_, 1);
lean_dec(v_unused_6468_);
v___x_6453_ = v___x_6450_;
v_isShared_6454_ = v_isSharedCheck_6467_;
goto v_resetjp_6452_;
}
else
{
lean_inc(v_pos_6451_);
lean_dec(v___x_6450_);
v___x_6453_ = lean_box(0);
v_isShared_6454_ = v_isSharedCheck_6467_;
goto v_resetjp_6452_;
}
v_resetjp_6452_:
{
uint8_t v___x_6455_; 
v___x_6455_ = lean_nat_dec_lt(v___x_6445_, v___x_6436_);
if (v___x_6455_ == 0)
{
lean_object* v___x_6456_; uint8_t v___x_6457_; 
v___x_6456_ = lean_unsigned_to_nat(600u);
v___x_6457_ = lean_nat_dec_le(v___x_6456_, v___x_6445_);
if (v___x_6457_ == 0)
{
lean_object* v___x_6458_; uint8_t v___x_6459_; 
lean_inc_ref(v___y_6448_);
v___x_6458_ = l_String_toListImpl(v___y_6448_);
v___x_6459_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v___x_6458_);
lean_dec(v___x_6458_);
if (v___x_6459_ == 0)
{
lean_del_object(v___x_6453_);
lean_dec_ref(v___y_6448_);
lean_dec(v___x_6445_);
v___y_6387_ = v_pos_6451_;
goto v___jp_6386_;
}
else
{
lean_object* v___x_6460_; uint16_t v___x_6461_; lean_object* v___x_6462_; 
v___x_6460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6460_, 0, v___y_6448_);
v___x_6461_ = lean_uint16_of_nat(v___x_6445_);
lean_dec(v___x_6445_);
v___x_6462_ = l_Std_Http_Status_ofCode(v___x_6460_, v___x_6461_);
if (lean_obj_tag(v___x_6462_) == 1)
{
lean_object* v_val_6463_; lean_object* v___x_6465_; 
v_val_6463_ = lean_ctor_get(v___x_6462_, 0);
lean_inc(v_val_6463_);
lean_dec_ref_known(v___x_6462_, 1);
if (v_isShared_6454_ == 0)
{
lean_ctor_set(v___x_6453_, 1, v_val_6463_);
v___x_6465_ = v___x_6453_;
goto v_reusejp_6464_;
}
else
{
lean_object* v_reuseFailAlloc_6466_; 
v_reuseFailAlloc_6466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6466_, 0, v_pos_6451_);
lean_ctor_set(v_reuseFailAlloc_6466_, 1, v_val_6463_);
v___x_6465_ = v_reuseFailAlloc_6466_;
goto v_reusejp_6464_;
}
v_reusejp_6464_:
{
return v___x_6465_;
}
}
else
{
lean_dec(v___x_6462_);
lean_del_object(v___x_6453_);
v___y_6387_ = v_pos_6451_;
goto v___jp_6386_;
}
}
}
else
{
lean_del_object(v___x_6453_);
lean_dec_ref(v___y_6448_);
lean_dec(v___x_6445_);
v___y_6383_ = v_pos_6451_;
goto v___jp_6382_;
}
}
else
{
lean_del_object(v___x_6453_);
lean_dec_ref(v___y_6448_);
lean_dec(v___x_6445_);
v___y_6383_ = v_pos_6451_;
goto v___jp_6382_;
}
}
}
else
{
lean_object* v_pos_6469_; lean_object* v_err_6470_; lean_object* v___x_6472_; uint8_t v_isShared_6473_; uint8_t v_isSharedCheck_6477_; 
lean_dec_ref(v___y_6448_);
lean_dec(v___x_6445_);
v_pos_6469_ = lean_ctor_get(v___x_6450_, 0);
v_err_6470_ = lean_ctor_get(v___x_6450_, 1);
v_isSharedCheck_6477_ = !lean_is_exclusive(v___x_6450_);
if (v_isSharedCheck_6477_ == 0)
{
v___x_6472_ = v___x_6450_;
v_isShared_6473_ = v_isSharedCheck_6477_;
goto v_resetjp_6471_;
}
else
{
lean_inc(v_err_6470_);
lean_inc(v_pos_6469_);
lean_dec(v___x_6450_);
v___x_6472_ = lean_box(0);
v_isShared_6473_ = v_isSharedCheck_6477_;
goto v_resetjp_6471_;
}
v_resetjp_6471_:
{
lean_object* v___x_6475_; 
if (v_isShared_6473_ == 0)
{
v___x_6475_ = v___x_6472_;
goto v_reusejp_6474_;
}
else
{
lean_object* v_reuseFailAlloc_6476_; 
v_reuseFailAlloc_6476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6476_, 0, v_pos_6469_);
lean_ctor_set(v_reuseFailAlloc_6476_, 1, v_err_6470_);
v___x_6475_ = v_reuseFailAlloc_6476_;
goto v_reusejp_6474_;
}
v_reusejp_6474_:
{
return v___x_6475_;
}
}
}
}
v___jp_6478_:
{
uint8_t v___x_6482_; 
v___x_6482_ = lean_nat_dec_eq(v___x_6431_, v_idx_6480_);
lean_dec(v_idx_6480_);
lean_dec(v___x_6431_);
if (v___x_6482_ == 0)
{
lean_object* v___x_6483_; 
lean_dec(v___x_6445_);
lean_inc(v_err_6481_);
v___x_6483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6483_, 0, v_pos_6479_);
lean_ctor_set(v___x_6483_, 1, v_err_6481_);
return v___x_6483_;
}
else
{
lean_object* v___x_6484_; 
v___x_6484_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___y_6447_ = v_pos_6479_;
v___y_6448_ = v___x_6484_;
goto v___jp_6446_;
}
}
}
}
}
v___jp_6419_:
{
lean_object* v___x_6420_; lean_object* v___x_6421_; 
v___x_6420_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6421_, 0, v_it_x27_6418_);
lean_ctor_set(v___x_6421_, 1, v___x_6420_);
return v___x_6421_;
}
}
}
}
v___jp_6408_:
{
lean_object* v___x_6409_; lean_object* v___x_6410_; 
v___x_6409_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6410_, 0, v_it_x27_6407_);
lean_ctor_set(v___x_6410_, 1, v___x_6409_);
return v___x_6410_;
}
}
}
}
}
}
v___jp_6379_:
{
lean_object* v___x_6380_; lean_object* v___x_6381_; 
v___x_6380_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6381_, 0, v_a_6378_);
lean_ctor_set(v___x_6381_, 1, v___x_6380_);
return v___x_6381_;
}
v___jp_6382_:
{
lean_object* v___x_6384_; lean_object* v___x_6385_; 
v___x_6384_ = lean_box(52);
v___x_6385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6385_, 0, v___y_6383_);
lean_ctor_set(v___x_6385_, 1, v___x_6384_);
return v___x_6385_;
}
v___jp_6386_:
{
lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___x_6388_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1));
v___x_6389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6389_, 0, v___y_6387_);
lean_ctor_set(v___x_6389_, 1, v___x_6388_);
return v___x_6389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object* v_limits_6503_, lean_object* v_a_6504_){
_start:
{
lean_object* v_res_6505_; 
v_res_6505_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6503_, v_a_6504_);
lean_dec_ref(v_limits_6503_);
return v_res_6505_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object* v_limits_6506_, lean_object* v_a_6507_){
_start:
{
lean_object* v___x_6508_; 
v___x_6508_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6507_);
if (lean_obj_tag(v___x_6508_) == 0)
{
lean_object* v_pos_6509_; lean_object* v_res_6510_; lean_object* v___x_6512_; uint8_t v_isShared_6513_; uint8_t v_isSharedCheck_6584_; 
v_pos_6509_ = lean_ctor_get(v___x_6508_, 0);
v_res_6510_ = lean_ctor_get(v___x_6508_, 1);
v_isSharedCheck_6584_ = !lean_is_exclusive(v___x_6508_);
if (v_isSharedCheck_6584_ == 0)
{
v___x_6512_ = v___x_6508_;
v_isShared_6513_ = v_isSharedCheck_6584_;
goto v_resetjp_6511_;
}
else
{
lean_inc(v_res_6510_);
lean_inc(v_pos_6509_);
lean_dec(v___x_6508_);
v___x_6512_ = lean_box(0);
v_isShared_6513_ = v_isSharedCheck_6584_;
goto v_resetjp_6511_;
}
v_resetjp_6511_:
{
lean_object* v_array_6514_; lean_object* v_idx_6515_; lean_object* v___x_6516_; uint8_t v___x_6517_; 
v_array_6514_ = lean_ctor_get(v_pos_6509_, 0);
v_idx_6515_ = lean_ctor_get(v_pos_6509_, 1);
v___x_6516_ = lean_byte_array_size(v_array_6514_);
v___x_6517_ = lean_nat_dec_lt(v_idx_6515_, v___x_6516_);
if (v___x_6517_ == 0)
{
lean_object* v___x_6518_; lean_object* v___x_6520_; 
lean_dec(v_res_6510_);
v___x_6518_ = lean_box(0);
if (v_isShared_6513_ == 0)
{
lean_ctor_set_tag(v___x_6512_, 1);
lean_ctor_set(v___x_6512_, 1, v___x_6518_);
v___x_6520_ = v___x_6512_;
goto v_reusejp_6519_;
}
else
{
lean_object* v_reuseFailAlloc_6521_; 
v_reuseFailAlloc_6521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6521_, 0, v_pos_6509_);
lean_ctor_set(v_reuseFailAlloc_6521_, 1, v___x_6518_);
v___x_6520_ = v_reuseFailAlloc_6521_;
goto v_reusejp_6519_;
}
v_reusejp_6519_:
{
return v___x_6520_;
}
}
else
{
uint8_t v___x_6522_; uint8_t v_got_6523_; uint8_t v___x_6524_; 
v___x_6522_ = 32;
v_got_6523_ = lean_byte_array_fget(v_array_6514_, v_idx_6515_);
v___x_6524_ = lean_uint8_dec_eq(v_got_6523_, v___x_6522_);
if (v___x_6524_ == 0)
{
lean_object* v___x_6525_; lean_object* v___x_6527_; 
lean_dec(v_res_6510_);
v___x_6525_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6513_ == 0)
{
lean_ctor_set_tag(v___x_6512_, 1);
lean_ctor_set(v___x_6512_, 1, v___x_6525_);
v___x_6527_ = v___x_6512_;
goto v_reusejp_6526_;
}
else
{
lean_object* v_reuseFailAlloc_6528_; 
v_reuseFailAlloc_6528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6528_, 0, v_pos_6509_);
lean_ctor_set(v_reuseFailAlloc_6528_, 1, v___x_6525_);
v___x_6527_ = v_reuseFailAlloc_6528_;
goto v_reusejp_6526_;
}
v_reusejp_6526_:
{
return v___x_6527_;
}
}
else
{
lean_object* v___x_6530_; uint8_t v_isShared_6531_; uint8_t v_isSharedCheck_6581_; 
lean_inc(v_idx_6515_);
lean_inc_ref(v_array_6514_);
v_isSharedCheck_6581_ = !lean_is_exclusive(v_pos_6509_);
if (v_isSharedCheck_6581_ == 0)
{
lean_object* v_unused_6582_; lean_object* v_unused_6583_; 
v_unused_6582_ = lean_ctor_get(v_pos_6509_, 1);
lean_dec(v_unused_6582_);
v_unused_6583_ = lean_ctor_get(v_pos_6509_, 0);
lean_dec(v_unused_6583_);
v___x_6530_ = v_pos_6509_;
v_isShared_6531_ = v_isSharedCheck_6581_;
goto v_resetjp_6529_;
}
else
{
lean_dec(v_pos_6509_);
v___x_6530_ = lean_box(0);
v_isShared_6531_ = v_isSharedCheck_6581_;
goto v_resetjp_6529_;
}
v_resetjp_6529_:
{
lean_object* v_fst_6532_; lean_object* v_snd_6533_; lean_object* v___x_6535_; uint8_t v_isShared_6536_; uint8_t v_isSharedCheck_6580_; 
v_fst_6532_ = lean_ctor_get(v_res_6510_, 0);
v_snd_6533_ = lean_ctor_get(v_res_6510_, 1);
v_isSharedCheck_6580_ = !lean_is_exclusive(v_res_6510_);
if (v_isSharedCheck_6580_ == 0)
{
v___x_6535_ = v_res_6510_;
v_isShared_6536_ = v_isSharedCheck_6580_;
goto v_resetjp_6534_;
}
else
{
lean_inc(v_snd_6533_);
lean_inc(v_fst_6532_);
lean_dec(v_res_6510_);
v___x_6535_ = lean_box(0);
v_isShared_6536_ = v_isSharedCheck_6580_;
goto v_resetjp_6534_;
}
v_resetjp_6534_:
{
lean_object* v___x_6537_; lean_object* v___x_6538_; lean_object* v___x_6540_; 
v___x_6537_ = lean_unsigned_to_nat(1u);
v___x_6538_ = lean_nat_add(v_idx_6515_, v___x_6537_);
lean_dec(v_idx_6515_);
if (v_isShared_6531_ == 0)
{
lean_ctor_set(v___x_6530_, 1, v___x_6538_);
v___x_6540_ = v___x_6530_;
goto v_reusejp_6539_;
}
else
{
lean_object* v_reuseFailAlloc_6579_; 
v_reuseFailAlloc_6579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6579_, 0, v_array_6514_);
lean_ctor_set(v_reuseFailAlloc_6579_, 1, v___x_6538_);
v___x_6540_ = v_reuseFailAlloc_6579_;
goto v_reusejp_6539_;
}
v_reusejp_6539_:
{
lean_object* v___x_6541_; 
v___x_6541_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6506_, v___x_6540_);
if (lean_obj_tag(v___x_6541_) == 0)
{
lean_object* v_pos_6542_; lean_object* v_res_6543_; lean_object* v___x_6545_; uint8_t v_isShared_6546_; uint8_t v_isSharedCheck_6569_; 
v_pos_6542_ = lean_ctor_get(v___x_6541_, 0);
v_res_6543_ = lean_ctor_get(v___x_6541_, 1);
v_isSharedCheck_6569_ = !lean_is_exclusive(v___x_6541_);
if (v_isSharedCheck_6569_ == 0)
{
v___x_6545_ = v___x_6541_;
v_isShared_6546_ = v_isSharedCheck_6569_;
goto v_resetjp_6544_;
}
else
{
lean_inc(v_res_6543_);
lean_inc(v_pos_6542_);
lean_dec(v___x_6541_);
v___x_6545_ = lean_box(0);
v_isShared_6546_ = v_isSharedCheck_6569_;
goto v_resetjp_6544_;
}
v_resetjp_6544_:
{
uint8_t v___x_6552_; 
v___x_6552_ = lean_nat_dec_eq(v_fst_6532_, v___x_6537_);
lean_dec(v_fst_6532_);
if (v___x_6552_ == 0)
{
lean_del_object(v___x_6535_);
goto v___jp_6553_;
}
else
{
uint8_t v___x_6562_; 
v___x_6562_ = lean_nat_dec_le(v___x_6537_, v_snd_6533_);
if (v___x_6562_ == 0)
{
lean_del_object(v___x_6535_);
goto v___jp_6553_;
}
else
{
uint8_t v___x_6563_; lean_object* v___x_6564_; lean_object* v___x_6565_; lean_object* v___x_6567_; 
lean_del_object(v___x_6545_);
lean_dec(v_snd_6533_);
lean_del_object(v___x_6512_);
v___x_6563_ = 1;
v___x_6564_ = l_Std_Http_Headers_empty;
v___x_6565_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6565_, 0, v_res_6543_);
lean_ctor_set(v___x_6565_, 1, v___x_6564_);
lean_ctor_set_uint8(v___x_6565_, sizeof(void*)*2, v___x_6563_);
if (v_isShared_6536_ == 0)
{
lean_ctor_set(v___x_6535_, 1, v___x_6565_);
lean_ctor_set(v___x_6535_, 0, v_pos_6542_);
v___x_6567_ = v___x_6535_;
goto v_reusejp_6566_;
}
else
{
lean_object* v_reuseFailAlloc_6568_; 
v_reuseFailAlloc_6568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6568_, 0, v_pos_6542_);
lean_ctor_set(v_reuseFailAlloc_6568_, 1, v___x_6565_);
v___x_6567_ = v_reuseFailAlloc_6568_;
goto v_reusejp_6566_;
}
v_reusejp_6566_:
{
return v___x_6567_;
}
}
}
v___jp_6547_:
{
lean_object* v___x_6548_; lean_object* v___x_6550_; 
v___x_6548_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_6546_ == 0)
{
lean_ctor_set_tag(v___x_6545_, 1);
lean_ctor_set(v___x_6545_, 1, v___x_6548_);
v___x_6550_ = v___x_6545_;
goto v_reusejp_6549_;
}
else
{
lean_object* v_reuseFailAlloc_6551_; 
v_reuseFailAlloc_6551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6551_, 0, v_pos_6542_);
lean_ctor_set(v_reuseFailAlloc_6551_, 1, v___x_6548_);
v___x_6550_ = v_reuseFailAlloc_6551_;
goto v_reusejp_6549_;
}
v_reusejp_6549_:
{
return v___x_6550_;
}
}
v___jp_6553_:
{
if (v___x_6552_ == 0)
{
lean_dec(v_res_6543_);
lean_dec(v_snd_6533_);
lean_del_object(v___x_6512_);
goto v___jp_6547_;
}
else
{
lean_object* v___x_6554_; uint8_t v___x_6555_; 
v___x_6554_ = lean_unsigned_to_nat(0u);
v___x_6555_ = lean_nat_dec_eq(v_snd_6533_, v___x_6554_);
lean_dec(v_snd_6533_);
if (v___x_6555_ == 0)
{
lean_dec(v_res_6543_);
lean_del_object(v___x_6512_);
goto v___jp_6547_;
}
else
{
uint8_t v___x_6556_; lean_object* v___x_6557_; lean_object* v___x_6558_; lean_object* v___x_6560_; 
lean_del_object(v___x_6545_);
v___x_6556_ = 0;
v___x_6557_ = l_Std_Http_Headers_empty;
v___x_6558_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6558_, 0, v_res_6543_);
lean_ctor_set(v___x_6558_, 1, v___x_6557_);
lean_ctor_set_uint8(v___x_6558_, sizeof(void*)*2, v___x_6556_);
if (v_isShared_6513_ == 0)
{
lean_ctor_set(v___x_6512_, 1, v___x_6558_);
lean_ctor_set(v___x_6512_, 0, v_pos_6542_);
v___x_6560_ = v___x_6512_;
goto v_reusejp_6559_;
}
else
{
lean_object* v_reuseFailAlloc_6561_; 
v_reuseFailAlloc_6561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6561_, 0, v_pos_6542_);
lean_ctor_set(v_reuseFailAlloc_6561_, 1, v___x_6558_);
v___x_6560_ = v_reuseFailAlloc_6561_;
goto v_reusejp_6559_;
}
v_reusejp_6559_:
{
return v___x_6560_;
}
}
}
}
}
}
else
{
lean_object* v_pos_6570_; lean_object* v_err_6571_; lean_object* v___x_6573_; uint8_t v_isShared_6574_; uint8_t v_isSharedCheck_6578_; 
lean_del_object(v___x_6535_);
lean_dec(v_snd_6533_);
lean_dec(v_fst_6532_);
lean_del_object(v___x_6512_);
v_pos_6570_ = lean_ctor_get(v___x_6541_, 0);
v_err_6571_ = lean_ctor_get(v___x_6541_, 1);
v_isSharedCheck_6578_ = !lean_is_exclusive(v___x_6541_);
if (v_isSharedCheck_6578_ == 0)
{
v___x_6573_ = v___x_6541_;
v_isShared_6574_ = v_isSharedCheck_6578_;
goto v_resetjp_6572_;
}
else
{
lean_inc(v_err_6571_);
lean_inc(v_pos_6570_);
lean_dec(v___x_6541_);
v___x_6573_ = lean_box(0);
v_isShared_6574_ = v_isSharedCheck_6578_;
goto v_resetjp_6572_;
}
v_resetjp_6572_:
{
lean_object* v___x_6576_; 
if (v_isShared_6574_ == 0)
{
v___x_6576_ = v___x_6573_;
goto v_reusejp_6575_;
}
else
{
lean_object* v_reuseFailAlloc_6577_; 
v_reuseFailAlloc_6577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6577_, 0, v_pos_6570_);
lean_ctor_set(v_reuseFailAlloc_6577_, 1, v_err_6571_);
v___x_6576_ = v_reuseFailAlloc_6577_;
goto v_reusejp_6575_;
}
v_reusejp_6575_:
{
return v___x_6576_;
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
lean_object* v_pos_6585_; lean_object* v_err_6586_; lean_object* v___x_6588_; uint8_t v_isShared_6589_; uint8_t v_isSharedCheck_6593_; 
v_pos_6585_ = lean_ctor_get(v___x_6508_, 0);
v_err_6586_ = lean_ctor_get(v___x_6508_, 1);
v_isSharedCheck_6593_ = !lean_is_exclusive(v___x_6508_);
if (v_isSharedCheck_6593_ == 0)
{
v___x_6588_ = v___x_6508_;
v_isShared_6589_ = v_isSharedCheck_6593_;
goto v_resetjp_6587_;
}
else
{
lean_inc(v_err_6586_);
lean_inc(v_pos_6585_);
lean_dec(v___x_6508_);
v___x_6588_ = lean_box(0);
v_isShared_6589_ = v_isSharedCheck_6593_;
goto v_resetjp_6587_;
}
v_resetjp_6587_:
{
lean_object* v___x_6591_; 
if (v_isShared_6589_ == 0)
{
v___x_6591_ = v___x_6588_;
goto v_reusejp_6590_;
}
else
{
lean_object* v_reuseFailAlloc_6592_; 
v_reuseFailAlloc_6592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6592_, 0, v_pos_6585_);
lean_ctor_set(v_reuseFailAlloc_6592_, 1, v_err_6586_);
v___x_6591_ = v_reuseFailAlloc_6592_;
goto v_reusejp_6590_;
}
v_reusejp_6590_:
{
return v___x_6591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object* v_limits_6594_, lean_object* v_a_6595_){
_start:
{
lean_object* v_res_6596_; 
v_res_6596_ = l_Std_Http_Protocol_H1_parseStatusLine(v_limits_6594_, v_a_6595_);
lean_dec_ref(v_limits_6594_);
return v_res_6596_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object* v_limits_6597_, lean_object* v_a_6598_){
_start:
{
lean_object* v___x_6599_; 
v___x_6599_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6598_);
if (lean_obj_tag(v___x_6599_) == 0)
{
lean_object* v_pos_6600_; lean_object* v_res_6601_; lean_object* v___x_6603_; uint8_t v_isShared_6604_; uint8_t v_isSharedCheck_6664_; 
v_pos_6600_ = lean_ctor_get(v___x_6599_, 0);
v_res_6601_ = lean_ctor_get(v___x_6599_, 1);
v_isSharedCheck_6664_ = !lean_is_exclusive(v___x_6599_);
if (v_isSharedCheck_6664_ == 0)
{
v___x_6603_ = v___x_6599_;
v_isShared_6604_ = v_isSharedCheck_6664_;
goto v_resetjp_6602_;
}
else
{
lean_inc(v_res_6601_);
lean_inc(v_pos_6600_);
lean_dec(v___x_6599_);
v___x_6603_ = lean_box(0);
v_isShared_6604_ = v_isSharedCheck_6664_;
goto v_resetjp_6602_;
}
v_resetjp_6602_:
{
lean_object* v_array_6605_; lean_object* v_idx_6606_; lean_object* v___x_6607_; uint8_t v___x_6608_; 
v_array_6605_ = lean_ctor_get(v_pos_6600_, 0);
v_idx_6606_ = lean_ctor_get(v_pos_6600_, 1);
v___x_6607_ = lean_byte_array_size(v_array_6605_);
v___x_6608_ = lean_nat_dec_lt(v_idx_6606_, v___x_6607_);
if (v___x_6608_ == 0)
{
lean_object* v___x_6609_; lean_object* v___x_6611_; 
lean_dec(v_res_6601_);
v___x_6609_ = lean_box(0);
if (v_isShared_6604_ == 0)
{
lean_ctor_set_tag(v___x_6603_, 1);
lean_ctor_set(v___x_6603_, 1, v___x_6609_);
v___x_6611_ = v___x_6603_;
goto v_reusejp_6610_;
}
else
{
lean_object* v_reuseFailAlloc_6612_; 
v_reuseFailAlloc_6612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6612_, 0, v_pos_6600_);
lean_ctor_set(v_reuseFailAlloc_6612_, 1, v___x_6609_);
v___x_6611_ = v_reuseFailAlloc_6612_;
goto v_reusejp_6610_;
}
v_reusejp_6610_:
{
return v___x_6611_;
}
}
else
{
uint8_t v___x_6613_; uint8_t v_got_6614_; uint8_t v___x_6615_; 
v___x_6613_ = 32;
v_got_6614_ = lean_byte_array_fget(v_array_6605_, v_idx_6606_);
v___x_6615_ = lean_uint8_dec_eq(v_got_6614_, v___x_6613_);
if (v___x_6615_ == 0)
{
lean_object* v___x_6616_; lean_object* v___x_6618_; 
lean_dec(v_res_6601_);
v___x_6616_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6604_ == 0)
{
lean_ctor_set_tag(v___x_6603_, 1);
lean_ctor_set(v___x_6603_, 1, v___x_6616_);
v___x_6618_ = v___x_6603_;
goto v_reusejp_6617_;
}
else
{
lean_object* v_reuseFailAlloc_6619_; 
v_reuseFailAlloc_6619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6619_, 0, v_pos_6600_);
lean_ctor_set(v_reuseFailAlloc_6619_, 1, v___x_6616_);
v___x_6618_ = v_reuseFailAlloc_6619_;
goto v_reusejp_6617_;
}
v_reusejp_6617_:
{
return v___x_6618_;
}
}
else
{
lean_object* v___x_6621_; uint8_t v_isShared_6622_; uint8_t v_isSharedCheck_6661_; 
lean_inc(v_idx_6606_);
lean_inc_ref(v_array_6605_);
lean_del_object(v___x_6603_);
v_isSharedCheck_6661_ = !lean_is_exclusive(v_pos_6600_);
if (v_isSharedCheck_6661_ == 0)
{
lean_object* v_unused_6662_; lean_object* v_unused_6663_; 
v_unused_6662_ = lean_ctor_get(v_pos_6600_, 1);
lean_dec(v_unused_6662_);
v_unused_6663_ = lean_ctor_get(v_pos_6600_, 0);
lean_dec(v_unused_6663_);
v___x_6621_ = v_pos_6600_;
v_isShared_6622_ = v_isSharedCheck_6661_;
goto v_resetjp_6620_;
}
else
{
lean_dec(v_pos_6600_);
v___x_6621_ = lean_box(0);
v_isShared_6622_ = v_isSharedCheck_6661_;
goto v_resetjp_6620_;
}
v_resetjp_6620_:
{
lean_object* v_fst_6623_; lean_object* v_snd_6624_; lean_object* v___x_6626_; uint8_t v_isShared_6627_; uint8_t v_isSharedCheck_6660_; 
v_fst_6623_ = lean_ctor_get(v_res_6601_, 0);
v_snd_6624_ = lean_ctor_get(v_res_6601_, 1);
v_isSharedCheck_6660_ = !lean_is_exclusive(v_res_6601_);
if (v_isSharedCheck_6660_ == 0)
{
v___x_6626_ = v_res_6601_;
v_isShared_6627_ = v_isSharedCheck_6660_;
goto v_resetjp_6625_;
}
else
{
lean_inc(v_snd_6624_);
lean_inc(v_fst_6623_);
lean_dec(v_res_6601_);
v___x_6626_ = lean_box(0);
v_isShared_6627_ = v_isSharedCheck_6660_;
goto v_resetjp_6625_;
}
v_resetjp_6625_:
{
lean_object* v___x_6628_; lean_object* v___x_6629_; lean_object* v___x_6631_; 
v___x_6628_ = lean_unsigned_to_nat(1u);
v___x_6629_ = lean_nat_add(v_idx_6606_, v___x_6628_);
lean_dec(v_idx_6606_);
if (v_isShared_6622_ == 0)
{
lean_ctor_set(v___x_6621_, 1, v___x_6629_);
v___x_6631_ = v___x_6621_;
goto v_reusejp_6630_;
}
else
{
lean_object* v_reuseFailAlloc_6659_; 
v_reuseFailAlloc_6659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6659_, 0, v_array_6605_);
lean_ctor_set(v_reuseFailAlloc_6659_, 1, v___x_6629_);
v___x_6631_ = v_reuseFailAlloc_6659_;
goto v_reusejp_6630_;
}
v_reusejp_6630_:
{
lean_object* v___x_6632_; 
v___x_6632_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6597_, v___x_6631_);
if (lean_obj_tag(v___x_6632_) == 0)
{
lean_object* v_pos_6633_; lean_object* v_res_6634_; lean_object* v___x_6636_; uint8_t v_isShared_6637_; uint8_t v_isSharedCheck_6649_; 
v_pos_6633_ = lean_ctor_get(v___x_6632_, 0);
v_res_6634_ = lean_ctor_get(v___x_6632_, 1);
v_isSharedCheck_6649_ = !lean_is_exclusive(v___x_6632_);
if (v_isSharedCheck_6649_ == 0)
{
v___x_6636_ = v___x_6632_;
v_isShared_6637_ = v_isSharedCheck_6649_;
goto v_resetjp_6635_;
}
else
{
lean_inc(v_res_6634_);
lean_inc(v_pos_6633_);
lean_dec(v___x_6632_);
v___x_6636_ = lean_box(0);
v_isShared_6637_ = v_isSharedCheck_6649_;
goto v_resetjp_6635_;
}
v_resetjp_6635_:
{
lean_object* v___y_6639_; uint8_t v___x_6647_; 
v___x_6647_ = lean_nat_dec_eq(v_fst_6623_, v___x_6628_);
if (v___x_6647_ == 0)
{
v___y_6639_ = v_snd_6624_;
goto v___jp_6638_;
}
else
{
uint8_t v___x_6648_; 
v___x_6648_ = lean_nat_dec_le(v_snd_6624_, v___x_6628_);
if (v___x_6648_ == 0)
{
lean_dec(v_snd_6624_);
v___y_6639_ = v___x_6628_;
goto v___jp_6638_;
}
else
{
v___y_6639_ = v_snd_6624_;
goto v___jp_6638_;
}
}
v___jp_6638_:
{
lean_object* v___x_6640_; lean_object* v___x_6642_; 
v___x_6640_ = l_Std_Http_Version_ofNumber_x3f(v_fst_6623_, v___y_6639_);
lean_dec(v___y_6639_);
lean_dec(v_fst_6623_);
if (v_isShared_6627_ == 0)
{
lean_ctor_set(v___x_6626_, 1, v___x_6640_);
lean_ctor_set(v___x_6626_, 0, v_res_6634_);
v___x_6642_ = v___x_6626_;
goto v_reusejp_6641_;
}
else
{
lean_object* v_reuseFailAlloc_6646_; 
v_reuseFailAlloc_6646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6646_, 0, v_res_6634_);
lean_ctor_set(v_reuseFailAlloc_6646_, 1, v___x_6640_);
v___x_6642_ = v_reuseFailAlloc_6646_;
goto v_reusejp_6641_;
}
v_reusejp_6641_:
{
lean_object* v___x_6644_; 
if (v_isShared_6637_ == 0)
{
lean_ctor_set(v___x_6636_, 1, v___x_6642_);
v___x_6644_ = v___x_6636_;
goto v_reusejp_6643_;
}
else
{
lean_object* v_reuseFailAlloc_6645_; 
v_reuseFailAlloc_6645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6645_, 0, v_pos_6633_);
lean_ctor_set(v_reuseFailAlloc_6645_, 1, v___x_6642_);
v___x_6644_ = v_reuseFailAlloc_6645_;
goto v_reusejp_6643_;
}
v_reusejp_6643_:
{
return v___x_6644_;
}
}
}
}
}
else
{
lean_object* v_pos_6650_; lean_object* v_err_6651_; lean_object* v___x_6653_; uint8_t v_isShared_6654_; uint8_t v_isSharedCheck_6658_; 
lean_del_object(v___x_6626_);
lean_dec(v_snd_6624_);
lean_dec(v_fst_6623_);
v_pos_6650_ = lean_ctor_get(v___x_6632_, 0);
v_err_6651_ = lean_ctor_get(v___x_6632_, 1);
v_isSharedCheck_6658_ = !lean_is_exclusive(v___x_6632_);
if (v_isSharedCheck_6658_ == 0)
{
v___x_6653_ = v___x_6632_;
v_isShared_6654_ = v_isSharedCheck_6658_;
goto v_resetjp_6652_;
}
else
{
lean_inc(v_err_6651_);
lean_inc(v_pos_6650_);
lean_dec(v___x_6632_);
v___x_6653_ = lean_box(0);
v_isShared_6654_ = v_isSharedCheck_6658_;
goto v_resetjp_6652_;
}
v_resetjp_6652_:
{
lean_object* v___x_6656_; 
if (v_isShared_6654_ == 0)
{
v___x_6656_ = v___x_6653_;
goto v_reusejp_6655_;
}
else
{
lean_object* v_reuseFailAlloc_6657_; 
v_reuseFailAlloc_6657_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6657_, 0, v_pos_6650_);
lean_ctor_set(v_reuseFailAlloc_6657_, 1, v_err_6651_);
v___x_6656_ = v_reuseFailAlloc_6657_;
goto v_reusejp_6655_;
}
v_reusejp_6655_:
{
return v___x_6656_;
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
lean_object* v_pos_6665_; lean_object* v_err_6666_; lean_object* v___x_6668_; uint8_t v_isShared_6669_; uint8_t v_isSharedCheck_6673_; 
v_pos_6665_ = lean_ctor_get(v___x_6599_, 0);
v_err_6666_ = lean_ctor_get(v___x_6599_, 1);
v_isSharedCheck_6673_ = !lean_is_exclusive(v___x_6599_);
if (v_isSharedCheck_6673_ == 0)
{
v___x_6668_ = v___x_6599_;
v_isShared_6669_ = v_isSharedCheck_6673_;
goto v_resetjp_6667_;
}
else
{
lean_inc(v_err_6666_);
lean_inc(v_pos_6665_);
lean_dec(v___x_6599_);
v___x_6668_ = lean_box(0);
v_isShared_6669_ = v_isSharedCheck_6673_;
goto v_resetjp_6667_;
}
v_resetjp_6667_:
{
lean_object* v___x_6671_; 
if (v_isShared_6669_ == 0)
{
v___x_6671_ = v___x_6668_;
goto v_reusejp_6670_;
}
else
{
lean_object* v_reuseFailAlloc_6672_; 
v_reuseFailAlloc_6672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6672_, 0, v_pos_6665_);
lean_ctor_set(v_reuseFailAlloc_6672_, 1, v_err_6666_);
v___x_6671_ = v_reuseFailAlloc_6672_;
goto v_reusejp_6670_;
}
v_reusejp_6670_:
{
return v___x_6671_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object* v_limits_6674_, lean_object* v_a_6675_){
_start:
{
lean_object* v_res_6676_; 
v_res_6676_ = l_Std_Http_Protocol_H1_parseStatusLineRawVersion(v_limits_6674_, v_a_6675_);
lean_dec_ref(v_limits_6674_);
return v_res_6676_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object* v_a_6677_, lean_object* v_i_6678_){
_start:
{
lean_object* v___x_6683_; uint8_t v___x_6684_; 
v___x_6683_ = lean_byte_array_size(v_a_6677_);
v___x_6684_ = lean_nat_dec_lt(v_i_6678_, v___x_6683_);
if (v___x_6684_ == 0)
{
lean_object* v___x_6685_; 
lean_dec(v_i_6678_);
v___x_6685_ = lean_box(0);
return v___x_6685_;
}
else
{
uint8_t v___x_6686_; uint8_t v___x_6687_; uint8_t v___x_6688_; 
v___x_6686_ = lean_byte_array_fget(v_a_6677_, v_i_6678_);
v___x_6687_ = 13;
v___x_6688_ = lean_uint8_dec_eq(v___x_6686_, v___x_6687_);
if (v___x_6688_ == 0)
{
uint8_t v___x_6689_; uint8_t v___x_6690_; 
v___x_6689_ = 10;
v___x_6690_ = lean_uint8_dec_eq(v___x_6686_, v___x_6689_);
if (v___x_6690_ == 0)
{
lean_object* v___x_6691_; 
v___x_6691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6691_, 0, v_i_6678_);
return v___x_6691_;
}
else
{
goto v___jp_6679_;
}
}
else
{
goto v___jp_6679_;
}
}
v___jp_6679_:
{
lean_object* v___x_6680_; lean_object* v___x_6681_; 
v___x_6680_ = lean_unsigned_to_nat(1u);
v___x_6681_ = lean_nat_add(v_i_6678_, v___x_6680_);
lean_dec(v_i_6678_);
v_i_6678_ = v___x_6681_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object* v_a_6692_, lean_object* v_i_6693_){
_start:
{
lean_object* v_res_6694_; 
v_res_6694_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_a_6692_, v_i_6693_);
lean_dec_ref(v_a_6692_);
return v_res_6694_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object* v_input_6695_){
_start:
{
lean_object* v_array_6696_; lean_object* v_idx_6697_; lean_object* v___x_6698_; 
v_array_6696_ = lean_ctor_get(v_input_6695_, 0);
lean_inc_ref(v_array_6696_);
v_idx_6697_ = lean_ctor_get(v_input_6695_, 1);
lean_inc(v_idx_6697_);
lean_dec_ref(v_input_6695_);
v___x_6698_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_array_6696_, v_idx_6697_);
lean_dec_ref(v_array_6696_);
if (lean_obj_tag(v___x_6698_) == 0)
{
uint8_t v___x_6699_; 
v___x_6699_ = 1;
return v___x_6699_;
}
else
{
uint8_t v___x_6700_; 
lean_dec_ref_known(v___x_6698_, 1);
v___x_6700_ = 0;
return v___x_6700_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object* v_input_6701_){
_start:
{
uint8_t v_res_6702_; lean_object* v_r_6703_; 
v_res_6702_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6701_);
v_r_6703_ = lean_box(v_res_6702_);
return v_r_6703_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t v_x_6704_){
_start:
{
uint8_t v___x_6705_; uint8_t v___x_6706_; 
v___x_6705_ = 10;
v___x_6706_ = lean_uint8_dec_eq(v_x_6704_, v___x_6705_);
return v___x_6706_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object* v_x_6707_){
_start:
{
uint8_t v_x_421__boxed_6708_; uint8_t v_res_6709_; lean_object* v_r_6710_; 
v_x_421__boxed_6708_ = lean_unbox(v_x_6707_);
v_res_6709_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v_x_421__boxed_6708_);
v_r_6710_ = lean_box(v_res_6709_);
return v_r_6710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object* v_bytes_6711_, lean_object* v_i_6712_, lean_object* v_fuel_6713_){
_start:
{
lean_object* v_zero_6714_; uint8_t v_isZero_6715_; 
v_zero_6714_ = lean_unsigned_to_nat(0u);
v_isZero_6715_ = lean_nat_dec_eq(v_fuel_6713_, v_zero_6714_);
if (v_isZero_6715_ == 1)
{
lean_dec(v_fuel_6713_);
return v_i_6712_;
}
else
{
uint8_t v___x_6716_; 
v___x_6716_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6711_, v_i_6712_);
if (v___x_6716_ == 0)
{
lean_dec(v_fuel_6713_);
return v_i_6712_;
}
else
{
lean_object* v_one_6717_; lean_object* v_n_6718_; uint8_t v___x_6719_; uint8_t v___x_6720_; 
v_one_6717_ = lean_unsigned_to_nat(1u);
v_n_6718_ = lean_nat_sub(v_fuel_6713_, v_one_6717_);
lean_dec(v_fuel_6713_);
v___x_6719_ = lean_byte_array_fget(v_bytes_6711_, v_i_6712_);
v___x_6720_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6719_);
if (v___x_6720_ == 0)
{
uint8_t v___x_6721_; uint8_t v___x_6722_; 
v___x_6721_ = 13;
v___x_6722_ = lean_uint8_dec_eq(v___x_6719_, v___x_6721_);
if (v___x_6722_ == 0)
{
lean_dec(v_n_6718_);
return v_i_6712_;
}
else
{
lean_object* v___x_6723_; uint8_t v___x_6724_; 
v___x_6723_ = lean_nat_add(v_i_6712_, v_one_6717_);
v___x_6724_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6711_, v___x_6723_);
if (v___x_6724_ == 0)
{
lean_dec(v___x_6723_);
lean_dec(v_n_6718_);
return v_i_6712_;
}
else
{
uint8_t v___x_6725_; uint8_t v___x_6726_; 
v___x_6725_ = lean_byte_array_fget(v_bytes_6711_, v___x_6723_);
lean_dec(v___x_6723_);
v___x_6726_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6725_);
if (v___x_6726_ == 0)
{
lean_dec(v_n_6718_);
return v_i_6712_;
}
else
{
lean_object* v___x_6727_; lean_object* v___x_6728_; 
v___x_6727_ = lean_unsigned_to_nat(2u);
v___x_6728_ = lean_nat_add(v_i_6712_, v___x_6727_);
lean_dec(v_i_6712_);
v_i_6712_ = v___x_6728_;
v_fuel_6713_ = v_n_6718_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6730_; 
v___x_6730_ = lean_nat_add(v_i_6712_, v_one_6717_);
lean_dec(v_i_6712_);
v_i_6712_ = v___x_6730_;
v_fuel_6713_ = v_n_6718_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object* v_bytes_6732_, lean_object* v_i_6733_, lean_object* v_fuel_6734_){
_start:
{
lean_object* v_res_6735_; 
v_res_6735_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_bytes_6732_, v_i_6733_, v_fuel_6734_);
lean_dec_ref(v_bytes_6732_);
return v_res_6735_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object* v_input_6736_){
_start:
{
lean_object* v_array_6737_; lean_object* v_idx_6738_; lean_object* v___x_6739_; lean_object* v___x_6741_; uint8_t v_isShared_6742_; uint8_t v_isSharedCheck_6749_; 
v_array_6737_ = lean_ctor_get(v_input_6736_, 0);
lean_inc_ref(v_array_6737_);
v_idx_6738_ = lean_ctor_get(v_input_6736_, 1);
lean_inc(v_idx_6738_);
v___x_6739_ = l_ByteArray_Iterator_remainingBytes(v_input_6736_);
v_isSharedCheck_6749_ = !lean_is_exclusive(v_input_6736_);
if (v_isSharedCheck_6749_ == 0)
{
lean_object* v_unused_6750_; lean_object* v_unused_6751_; 
v_unused_6750_ = lean_ctor_get(v_input_6736_, 1);
lean_dec(v_unused_6750_);
v_unused_6751_ = lean_ctor_get(v_input_6736_, 0);
lean_dec(v_unused_6751_);
v___x_6741_ = v_input_6736_;
v_isShared_6742_ = v_isSharedCheck_6749_;
goto v_resetjp_6740_;
}
else
{
lean_dec(v_input_6736_);
v___x_6741_ = lean_box(0);
v_isShared_6742_ = v_isSharedCheck_6749_;
goto v_resetjp_6740_;
}
v_resetjp_6740_:
{
lean_object* v___x_6743_; lean_object* v___x_6744_; lean_object* v___x_6745_; lean_object* v___x_6747_; 
lean_inc(v_idx_6738_);
v___x_6743_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_array_6737_, v_idx_6738_, v___x_6739_);
v___x_6744_ = lean_nat_sub(v___x_6743_, v_idx_6738_);
lean_dec(v___x_6743_);
v___x_6745_ = lean_nat_add(v_idx_6738_, v___x_6744_);
lean_dec(v___x_6744_);
lean_dec(v_idx_6738_);
if (v_isShared_6742_ == 0)
{
lean_ctor_set(v___x_6741_, 1, v___x_6745_);
v___x_6747_ = v___x_6741_;
goto v_reusejp_6746_;
}
else
{
lean_object* v_reuseFailAlloc_6748_; 
v_reuseFailAlloc_6748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6748_, 0, v_array_6737_);
lean_ctor_set(v_reuseFailAlloc_6748_, 1, v___x_6745_);
v___x_6747_ = v_reuseFailAlloc_6748_;
goto v_reusejp_6746_;
}
v_reusejp_6746_:
{
return v___x_6747_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object* v_input_6752_){
_start:
{
uint8_t v___y_6754_; lean_object* v___x_6757_; lean_object* v___x_6758_; uint8_t v___x_6759_; 
v___x_6757_ = l_ByteArray_Iterator_remainingBytes(v_input_6752_);
v___x_6758_ = lean_unsigned_to_nat(1u);
v___x_6759_ = lean_nat_dec_eq(v___x_6757_, v___x_6758_);
lean_dec(v___x_6757_);
if (v___x_6759_ == 0)
{
return v___x_6759_;
}
else
{
lean_object* v_array_6760_; lean_object* v_idx_6761_; lean_object* v___x_6762_; uint8_t v___x_6763_; 
v_array_6760_ = lean_ctor_get(v_input_6752_, 0);
v_idx_6761_ = lean_ctor_get(v_input_6752_, 1);
v___x_6762_ = lean_byte_array_size(v_array_6760_);
v___x_6763_ = lean_nat_dec_lt(v_idx_6761_, v___x_6762_);
if (v___x_6763_ == 0)
{
uint8_t v___x_6764_; 
v___x_6764_ = 0;
v___y_6754_ = v___x_6764_;
goto v___jp_6753_;
}
else
{
uint8_t v___x_6765_; 
v___x_6765_ = lean_byte_array_fget(v_array_6760_, v_idx_6761_);
v___y_6754_ = v___x_6765_;
goto v___jp_6753_;
}
}
v___jp_6753_:
{
uint8_t v___x_6755_; uint8_t v___x_6756_; 
v___x_6755_ = 13;
v___x_6756_ = lean_uint8_dec_eq(v___y_6754_, v___x_6755_);
return v___x_6756_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object* v_input_6766_){
_start:
{
uint8_t v_res_6767_; lean_object* v_r_6768_; 
v_res_6767_ = l_Std_Http_Protocol_H1_isLoneCR(v_input_6766_);
lean_dec_ref(v_input_6766_);
v_r_6768_ = lean_box(v_res_6767_);
return v_r_6768_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object* v_config_6769_, lean_object* v_input_6770_){
_start:
{
uint8_t v___x_6771_; 
lean_inc_ref(v_input_6770_);
v___x_6771_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6770_);
if (v___x_6771_ == 0)
{
lean_dec_ref(v_input_6770_);
return v___x_6771_;
}
else
{
lean_object* v___x_6772_; 
v___x_6772_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_config_6769_, v_input_6770_);
if (lean_obj_tag(v___x_6772_) == 1)
{
lean_object* v_err_6773_; 
v_err_6773_ = lean_ctor_get(v___x_6772_, 1);
lean_inc(v_err_6773_);
lean_dec_ref_known(v___x_6772_, 2);
if (lean_obj_tag(v_err_6773_) == 0)
{
return v___x_6771_;
}
else
{
uint8_t v___x_6774_; 
lean_dec(v_err_6773_);
v___x_6774_ = 0;
return v___x_6774_;
}
}
else
{
uint8_t v___x_6775_; 
lean_dec_ref(v___x_6772_);
v___x_6775_ = 0;
return v___x_6775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object* v_config_6776_, lean_object* v_input_6777_){
_start:
{
uint8_t v_res_6778_; lean_object* v_r_6779_; 
v_res_6778_ = l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(v_config_6776_, v_input_6777_);
lean_dec_ref(v_config_6776_);
v_r_6779_ = lean_box(v_res_6778_);
return v_r_6779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object* v_input_6786_, lean_object* v_range_6787_, lean_object* v_b_6788_, lean_object* v_i_6789_){
_start:
{
lean_object* v_stop_6790_; lean_object* v_step_6791_; lean_object* v___y_6793_; uint8_t v___x_6800_; 
v_stop_6790_ = lean_ctor_get(v_range_6787_, 1);
v_step_6791_ = lean_ctor_get(v_range_6787_, 2);
v___x_6800_ = lean_nat_dec_lt(v_i_6789_, v_stop_6790_);
if (v___x_6800_ == 0)
{
lean_dec(v_i_6789_);
return v_b_6788_;
}
else
{
lean_object* v_array_6801_; lean_object* v_idx_6802_; lean_object* v___x_6803_; lean_object* v___y_6805_; lean_object* v___x_6816_; lean_object* v___x_6817_; uint8_t v___x_6818_; 
v_array_6801_ = lean_ctor_get(v_input_6786_, 0);
v_idx_6802_ = lean_ctor_get(v_input_6786_, 1);
v___x_6803_ = lean_unsigned_to_nat(1u);
v___x_6816_ = lean_nat_add(v_idx_6802_, v_b_6788_);
v___x_6817_ = lean_byte_array_size(v_array_6801_);
v___x_6818_ = lean_nat_dec_lt(v___x_6816_, v___x_6817_);
if (v___x_6818_ == 0)
{
lean_object* v___x_6819_; 
lean_dec(v___x_6816_);
v___x_6819_ = lean_box(0);
v___y_6805_ = v___x_6819_;
goto v___jp_6804_;
}
else
{
uint8_t v___x_6820_; lean_object* v___x_6821_; lean_object* v___x_6822_; 
v___x_6820_ = lean_byte_array_fget(v_array_6801_, v___x_6816_);
lean_dec(v___x_6816_);
v___x_6821_ = lean_box(v___x_6820_);
v___x_6822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6822_, 0, v___x_6821_);
v___y_6805_ = v___x_6822_;
goto v___jp_6804_;
}
v___jp_6804_:
{
lean_object* v___x_6806_; uint8_t v___x_6807_; 
v___x_6806_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1));
v___x_6807_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6805_, v___x_6806_);
lean_dec(v___y_6805_);
if (v___x_6807_ == 0)
{
lean_dec(v_i_6789_);
return v_b_6788_;
}
else
{
lean_object* v___x_6808_; lean_object* v___x_6809_; lean_object* v___x_6810_; uint8_t v___x_6811_; 
v___x_6808_ = lean_nat_add(v_idx_6802_, v_b_6788_);
v___x_6809_ = lean_nat_add(v___x_6808_, v___x_6803_);
lean_dec(v___x_6808_);
v___x_6810_ = lean_byte_array_size(v_array_6801_);
v___x_6811_ = lean_nat_dec_lt(v___x_6809_, v___x_6810_);
if (v___x_6811_ == 0)
{
lean_object* v___x_6812_; 
lean_dec(v___x_6809_);
v___x_6812_ = lean_box(0);
v___y_6793_ = v___x_6812_;
goto v___jp_6792_;
}
else
{
uint8_t v___x_6813_; lean_object* v___x_6814_; lean_object* v___x_6815_; 
v___x_6813_ = lean_byte_array_fget(v_array_6801_, v___x_6809_);
lean_dec(v___x_6809_);
v___x_6814_ = lean_box(v___x_6813_);
v___x_6815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6815_, 0, v___x_6814_);
v___y_6793_ = v___x_6815_;
goto v___jp_6792_;
}
}
}
}
v___jp_6792_:
{
lean_object* v___x_6794_; uint8_t v___x_6795_; 
v___x_6794_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0));
v___x_6795_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6793_, v___x_6794_);
lean_dec(v___y_6793_);
if (v___x_6795_ == 0)
{
lean_dec(v_i_6789_);
return v_b_6788_;
}
else
{
lean_object* v___x_6796_; lean_object* v___x_6797_; lean_object* v___x_6798_; 
v___x_6796_ = lean_unsigned_to_nat(2u);
v___x_6797_ = lean_nat_add(v_b_6788_, v___x_6796_);
lean_dec(v_b_6788_);
v___x_6798_ = lean_nat_add(v_i_6789_, v_step_6791_);
lean_dec(v_i_6789_);
v_b_6788_ = v___x_6797_;
v_i_6789_ = v___x_6798_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object* v_input_6823_, lean_object* v_range_6824_, lean_object* v_b_6825_, lean_object* v_i_6826_){
_start:
{
lean_object* v_res_6827_; 
v_res_6827_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6823_, v_range_6824_, v_b_6825_, v_i_6826_);
lean_dec_ref(v_range_6824_);
lean_dec_ref(v_input_6823_);
return v_res_6827_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object* v_config_6828_, lean_object* v_input_6829_){
_start:
{
lean_object* v_maxLeadingEmptyLines_6830_; lean_object* v_n_6831_; lean_object* v___x_6832_; lean_object* v___x_6833_; lean_object* v___x_6834_; 
v_maxLeadingEmptyLines_6830_ = lean_ctor_get(v_config_6828_, 11);
v_n_6831_ = lean_unsigned_to_nat(0u);
v___x_6832_ = lean_unsigned_to_nat(1u);
lean_inc(v_maxLeadingEmptyLines_6830_);
v___x_6833_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6833_, 0, v_n_6831_);
lean_ctor_set(v___x_6833_, 1, v_maxLeadingEmptyLines_6830_);
lean_ctor_set(v___x_6833_, 2, v___x_6832_);
v___x_6834_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6829_, v___x_6833_, v_n_6831_, v_n_6831_);
lean_dec_ref_known(v___x_6833_, 3);
return v___x_6834_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object* v_config_6835_, lean_object* v_input_6836_){
_start:
{
lean_object* v_res_6837_; 
v_res_6837_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6835_, v_input_6836_);
lean_dec_ref(v_input_6836_);
lean_dec_ref(v_config_6835_);
return v_res_6837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object* v_input_6838_, lean_object* v_range_6839_, lean_object* v_b_6840_, lean_object* v_i_6841_, lean_object* v_hs_6842_, lean_object* v_hl_6843_){
_start:
{
lean_object* v___x_6844_; 
v___x_6844_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6838_, v_range_6839_, v_b_6840_, v_i_6841_);
return v___x_6844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object* v_input_6845_, lean_object* v_range_6846_, lean_object* v_b_6847_, lean_object* v_i_6848_, lean_object* v_hs_6849_, lean_object* v_hl_6850_){
_start:
{
lean_object* v_res_6851_; 
v_res_6851_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(v_input_6845_, v_range_6846_, v_b_6847_, v_i_6848_, v_hs_6849_, v_hl_6850_);
lean_dec_ref(v_range_6846_);
lean_dec_ref(v_input_6845_);
return v_res_6851_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object* v_config_6867_, lean_object* v_input_6868_){
_start:
{
lean_object* v___y_6870_; lean_object* v_array_6873_; lean_object* v_idx_6874_; lean_object* v___x_6875_; lean_object* v_s_6876_; lean_object* v___y_6878_; lean_object* v___y_6890_; lean_object* v___y_6902_; lean_object* v___y_6914_; lean_object* v___x_6925_; uint8_t v___x_6926_; 
v_array_6873_ = lean_ctor_get(v_input_6868_, 0);
v_idx_6874_ = lean_ctor_get(v_input_6868_, 1);
v___x_6875_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6867_, v_input_6868_);
v_s_6876_ = lean_nat_add(v_idx_6874_, v___x_6875_);
lean_dec(v___x_6875_);
v___x_6925_ = lean_byte_array_size(v_array_6873_);
v___x_6926_ = lean_nat_dec_lt(v_s_6876_, v___x_6925_);
if (v___x_6926_ == 0)
{
lean_object* v___x_6927_; 
v___x_6927_ = lean_box(0);
v___y_6914_ = v___x_6927_;
goto v___jp_6913_;
}
else
{
uint8_t v___x_6928_; lean_object* v___x_6929_; lean_object* v___x_6930_; 
v___x_6928_ = lean_byte_array_fget(v_array_6873_, v_s_6876_);
v___x_6929_ = lean_box(v___x_6928_);
v___x_6930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6930_, 0, v___x_6929_);
v___y_6914_ = v___x_6930_;
goto v___jp_6913_;
}
v___jp_6869_:
{
lean_object* v___x_6871_; uint8_t v___x_6872_; 
v___x_6871_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__0));
v___x_6872_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6870_, v___x_6871_);
lean_dec(v___y_6870_);
return v___x_6872_;
}
v___jp_6877_:
{
lean_object* v___x_6879_; uint8_t v___x_6880_; 
v___x_6879_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__1));
v___x_6880_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6878_, v___x_6879_);
lean_dec(v___y_6878_);
if (v___x_6880_ == 0)
{
lean_dec(v_s_6876_);
return v___x_6880_;
}
else
{
lean_object* v___x_6881_; lean_object* v___x_6882_; lean_object* v___x_6883_; uint8_t v___x_6884_; 
v___x_6881_ = lean_unsigned_to_nat(4u);
v___x_6882_ = lean_nat_add(v_s_6876_, v___x_6881_);
lean_dec(v_s_6876_);
v___x_6883_ = lean_byte_array_size(v_array_6873_);
v___x_6884_ = lean_nat_dec_lt(v___x_6882_, v___x_6883_);
if (v___x_6884_ == 0)
{
lean_object* v___x_6885_; 
lean_dec(v___x_6882_);
v___x_6885_ = lean_box(0);
v___y_6870_ = v___x_6885_;
goto v___jp_6869_;
}
else
{
uint8_t v___x_6886_; lean_object* v___x_6887_; lean_object* v___x_6888_; 
v___x_6886_ = lean_byte_array_fget(v_array_6873_, v___x_6882_);
lean_dec(v___x_6882_);
v___x_6887_ = lean_box(v___x_6886_);
v___x_6888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6888_, 0, v___x_6887_);
v___y_6870_ = v___x_6888_;
goto v___jp_6869_;
}
}
}
v___jp_6889_:
{
lean_object* v___x_6891_; uint8_t v___x_6892_; 
v___x_6891_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__2));
v___x_6892_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6890_, v___x_6891_);
lean_dec(v___y_6890_);
if (v___x_6892_ == 0)
{
lean_dec(v_s_6876_);
return v___x_6892_;
}
else
{
lean_object* v___x_6893_; lean_object* v___x_6894_; lean_object* v___x_6895_; uint8_t v___x_6896_; 
v___x_6893_ = lean_unsigned_to_nat(3u);
v___x_6894_ = lean_nat_add(v_s_6876_, v___x_6893_);
v___x_6895_ = lean_byte_array_size(v_array_6873_);
v___x_6896_ = lean_nat_dec_lt(v___x_6894_, v___x_6895_);
if (v___x_6896_ == 0)
{
lean_object* v___x_6897_; 
lean_dec(v___x_6894_);
v___x_6897_ = lean_box(0);
v___y_6878_ = v___x_6897_;
goto v___jp_6877_;
}
else
{
uint8_t v___x_6898_; lean_object* v___x_6899_; lean_object* v___x_6900_; 
v___x_6898_ = lean_byte_array_fget(v_array_6873_, v___x_6894_);
lean_dec(v___x_6894_);
v___x_6899_ = lean_box(v___x_6898_);
v___x_6900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6900_, 0, v___x_6899_);
v___y_6878_ = v___x_6900_;
goto v___jp_6877_;
}
}
}
v___jp_6901_:
{
lean_object* v___x_6903_; uint8_t v___x_6904_; 
v___x_6903_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__3));
v___x_6904_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6902_, v___x_6903_);
lean_dec(v___y_6902_);
if (v___x_6904_ == 0)
{
lean_dec(v_s_6876_);
return v___x_6904_;
}
else
{
lean_object* v___x_6905_; lean_object* v___x_6906_; lean_object* v___x_6907_; uint8_t v___x_6908_; 
v___x_6905_ = lean_unsigned_to_nat(2u);
v___x_6906_ = lean_nat_add(v_s_6876_, v___x_6905_);
v___x_6907_ = lean_byte_array_size(v_array_6873_);
v___x_6908_ = lean_nat_dec_lt(v___x_6906_, v___x_6907_);
if (v___x_6908_ == 0)
{
lean_object* v___x_6909_; 
lean_dec(v___x_6906_);
v___x_6909_ = lean_box(0);
v___y_6890_ = v___x_6909_;
goto v___jp_6889_;
}
else
{
uint8_t v___x_6910_; lean_object* v___x_6911_; lean_object* v___x_6912_; 
v___x_6910_ = lean_byte_array_fget(v_array_6873_, v___x_6906_);
lean_dec(v___x_6906_);
v___x_6911_ = lean_box(v___x_6910_);
v___x_6912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6912_, 0, v___x_6911_);
v___y_6890_ = v___x_6912_;
goto v___jp_6889_;
}
}
}
v___jp_6913_:
{
lean_object* v___x_6915_; uint8_t v___x_6916_; 
v___x_6915_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__4));
v___x_6916_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6914_, v___x_6915_);
lean_dec(v___y_6914_);
if (v___x_6916_ == 0)
{
lean_dec(v_s_6876_);
return v___x_6916_;
}
else
{
lean_object* v___x_6917_; lean_object* v___x_6918_; lean_object* v___x_6919_; uint8_t v___x_6920_; 
v___x_6917_ = lean_unsigned_to_nat(1u);
v___x_6918_ = lean_nat_add(v_s_6876_, v___x_6917_);
v___x_6919_ = lean_byte_array_size(v_array_6873_);
v___x_6920_ = lean_nat_dec_lt(v___x_6918_, v___x_6919_);
if (v___x_6920_ == 0)
{
lean_object* v___x_6921_; 
lean_dec(v___x_6918_);
v___x_6921_ = lean_box(0);
v___y_6902_ = v___x_6921_;
goto v___jp_6901_;
}
else
{
uint8_t v___x_6922_; lean_object* v___x_6923_; lean_object* v___x_6924_; 
v___x_6922_ = lean_byte_array_fget(v_array_6873_, v___x_6918_);
lean_dec(v___x_6918_);
v___x_6923_ = lean_box(v___x_6922_);
v___x_6924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6924_, 0, v___x_6923_);
v___y_6902_ = v___x_6924_;
goto v___jp_6901_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object* v_config_6931_, lean_object* v_input_6932_){
_start:
{
uint8_t v_res_6933_; lean_object* v_r_6934_; 
v_res_6933_ = l_Std_Http_Protocol_H1_startsWithHead(v_config_6931_, v_input_6932_);
lean_dec_ref(v_input_6932_);
lean_dec_ref(v_config_6931_);
v_r_6934_ = lean_box(v_res_6933_);
return v_r_6934_;
}
}
lean_object* runtime_initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Config(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lossy(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Parser(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Http_Protocol_H1_maxChunkSizeDigits = _init_l_Std_Http_Protocol_H1_maxChunkSizeDigits();
lean_mark_persistent(l_Std_Http_Protocol_H1_maxChunkSizeDigits);
l_Std_Http_Protocol_H1_maxMethodLength = _init_l_Std_Http_Protocol_H1_maxMethodLength();
lean_mark_persistent(l_Std_Http_Protocol_H1_maxMethodLength);
l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength = _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength();
lean_mark_persistent(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Parser(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* initialize_Std_Http_Data(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec_ByteArray(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Config(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lossy(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Parser(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Parser(builtin);
}
#ifdef __cplusplus
}
#endif
