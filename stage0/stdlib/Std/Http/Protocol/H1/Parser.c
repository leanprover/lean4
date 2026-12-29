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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Method_all;
size_t lean_usize_of_nat(lean_object*);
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
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Std_Http_Header_Value_ofString_x3f(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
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
static const lean_string_object l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "expect"};
static const lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "authorization"};
static const lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "max-forwards"};
static const lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2_value;
static const lean_string_object l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "content-encoding"};
static const lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object*);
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
if (lean_ptr_tag(v___x_51_) == 0)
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
if (lean_ptr_tag(v___x_85_) == 0)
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
if (lean_ptr_tag(v___x_122_) == 0)
{
lean_object* v_res_123_; 
v_res_123_ = lean_ctor_get(v___x_122_, 1);
lean_inc(v_res_123_);
if (!lean_is_scalar(v_res_123_))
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
else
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
v___x_317_ = lean_nat_dec_le(v___y_315_, v___y_314_);
if (v___x_317_ == 0)
{
lean_dec(v___y_315_);
v___y_307_ = v___y_313_;
v_lower_308_ = v___y_316_;
v_upper_309_ = v___y_314_;
goto v___jp_306_;
}
else
{
lean_dec(v___y_314_);
v___y_307_ = v___y_313_;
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
v___y_313_ = v___x_321_;
v___y_314_ = v___x_323_;
v___y_315_ = v___y_319_;
v___y_316_ = v_idx_302_;
goto v___jp_312_;
}
else
{
lean_dec(v_idx_302_);
v___y_313_ = v___x_321_;
v___y_314_ = v___x_323_;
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
v___x_370_ = lean_nat_dec_le(v___y_368_, v___y_366_);
if (v___x_370_ == 0)
{
lean_dec(v___y_368_);
v___y_360_ = v___y_367_;
v_lower_361_ = v___y_369_;
v_upper_362_ = v___y_366_;
goto v___jp_359_;
}
else
{
lean_dec(v___y_366_);
v___y_360_ = v___y_367_;
v_lower_361_ = v___y_369_;
v_upper_362_ = v___y_368_;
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
v___y_366_ = v___x_380_;
v___y_367_ = v___x_378_;
v___y_368_ = v___y_372_;
v___y_369_ = v_idx_358_;
goto v___jp_365_;
}
else
{
lean_dec(v_idx_358_);
v___y_366_ = v___x_380_;
v___y_367_ = v___x_378_;
v___y_368_ = v___y_372_;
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
v___x_436_ = lean_nat_dec_le(v___y_432_, v___y_433_);
if (v___x_436_ == 0)
{
lean_dec(v___y_432_);
v___y_426_ = v___y_434_;
v_lower_427_ = v___y_435_;
v_upper_428_ = v___y_433_;
goto v___jp_425_;
}
else
{
lean_dec(v___y_433_);
v___y_426_ = v___y_434_;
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
v___y_433_ = v___x_446_;
v___y_434_ = v___x_444_;
v___y_435_ = v_idx_424_;
goto v___jp_431_;
}
else
{
lean_dec(v_idx_424_);
v___y_432_ = v___y_438_;
v___y_433_ = v___x_446_;
v___y_434_ = v___x_444_;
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
if (lean_ptr_tag(v___x_510_) == 0)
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
if (lean_ptr_tag(v___x_533_) == 0)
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
if (lean_ptr_tag(v___x_728_) == 0)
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
uint8_t v_x_506__boxed_779_; uint8_t v_res_780_; lean_object* v_r_781_; 
v_x_506__boxed_779_ = lean_unbox(v_x_778_);
v_res_780_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(v_x_506__boxed_779_);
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
if (lean_ptr_tag(v___x_867_) == 0)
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
if (lean_ptr_tag(v___x_941_) == 0)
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
lean_object* v___x_1008_; lean_object* v___y_1010_; uint8_t v___x_1022_; 
v___x_1008_ = lean_array_uget_borrowed(v_as_998_, v_i_999_);
v___x_1022_ = lean_unbox(v___x_1008_);
switch(v___x_1022_)
{
case 0:
{
lean_object* v___x_1023_; 
v___x_1023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0));
v___y_1010_ = v___x_1023_;
goto v___jp_1009_;
}
case 1:
{
lean_object* v___x_1024_; 
v___x_1024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1));
v___y_1010_ = v___x_1024_;
goto v___jp_1009_;
}
case 2:
{
lean_object* v___x_1025_; 
v___x_1025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2));
v___y_1010_ = v___x_1025_;
goto v___jp_1009_;
}
case 3:
{
lean_object* v___x_1026_; 
v___x_1026_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3));
v___y_1010_ = v___x_1026_;
goto v___jp_1009_;
}
case 4:
{
lean_object* v___x_1027_; 
v___x_1027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4));
v___y_1010_ = v___x_1027_;
goto v___jp_1009_;
}
case 5:
{
lean_object* v___x_1028_; 
v___x_1028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5));
v___y_1010_ = v___x_1028_;
goto v___jp_1009_;
}
case 6:
{
lean_object* v___x_1029_; 
v___x_1029_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6));
v___y_1010_ = v___x_1029_;
goto v___jp_1009_;
}
case 7:
{
lean_object* v___x_1030_; 
v___x_1030_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7));
v___y_1010_ = v___x_1030_;
goto v___jp_1009_;
}
case 8:
{
lean_object* v___x_1031_; 
v___x_1031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8));
v___y_1010_ = v___x_1031_;
goto v___jp_1009_;
}
case 9:
{
lean_object* v___x_1032_; 
v___x_1032_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9));
v___y_1010_ = v___x_1032_;
goto v___jp_1009_;
}
case 10:
{
lean_object* v___x_1033_; 
v___x_1033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10));
v___y_1010_ = v___x_1033_;
goto v___jp_1009_;
}
case 11:
{
lean_object* v___x_1034_; 
v___x_1034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11));
v___y_1010_ = v___x_1034_;
goto v___jp_1009_;
}
case 12:
{
lean_object* v___x_1035_; 
v___x_1035_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12));
v___y_1010_ = v___x_1035_;
goto v___jp_1009_;
}
case 13:
{
lean_object* v___x_1036_; 
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13));
v___y_1010_ = v___x_1036_;
goto v___jp_1009_;
}
case 14:
{
lean_object* v___x_1037_; 
v___x_1037_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14));
v___y_1010_ = v___x_1037_;
goto v___jp_1009_;
}
case 15:
{
lean_object* v___x_1038_; 
v___x_1038_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15));
v___y_1010_ = v___x_1038_;
goto v___jp_1009_;
}
case 16:
{
lean_object* v___x_1039_; 
v___x_1039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16));
v___y_1010_ = v___x_1039_;
goto v___jp_1009_;
}
case 17:
{
lean_object* v___x_1040_; 
v___x_1040_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17));
v___y_1010_ = v___x_1040_;
goto v___jp_1009_;
}
case 18:
{
lean_object* v___x_1041_; 
v___x_1041_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18));
v___y_1010_ = v___x_1041_;
goto v___jp_1009_;
}
case 19:
{
lean_object* v___x_1042_; 
v___x_1042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19));
v___y_1010_ = v___x_1042_;
goto v___jp_1009_;
}
case 20:
{
lean_object* v___x_1043_; 
v___x_1043_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20));
v___y_1010_ = v___x_1043_;
goto v___jp_1009_;
}
case 21:
{
lean_object* v___x_1044_; 
v___x_1044_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21));
v___y_1010_ = v___x_1044_;
goto v___jp_1009_;
}
case 22:
{
lean_object* v___x_1045_; 
v___x_1045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22));
v___y_1010_ = v___x_1045_;
goto v___jp_1009_;
}
case 23:
{
lean_object* v___x_1046_; 
v___x_1046_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23));
v___y_1010_ = v___x_1046_;
goto v___jp_1009_;
}
case 24:
{
lean_object* v___x_1047_; 
v___x_1047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24));
v___y_1010_ = v___x_1047_;
goto v___jp_1009_;
}
case 25:
{
lean_object* v___x_1048_; 
v___x_1048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25));
v___y_1010_ = v___x_1048_;
goto v___jp_1009_;
}
case 26:
{
lean_object* v___x_1049_; 
v___x_1049_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26));
v___y_1010_ = v___x_1049_;
goto v___jp_1009_;
}
case 27:
{
lean_object* v___x_1050_; 
v___x_1050_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27));
v___y_1010_ = v___x_1050_;
goto v___jp_1009_;
}
case 28:
{
lean_object* v___x_1051_; 
v___x_1051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28));
v___y_1010_ = v___x_1051_;
goto v___jp_1009_;
}
case 29:
{
lean_object* v___x_1052_; 
v___x_1052_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29));
v___y_1010_ = v___x_1052_;
goto v___jp_1009_;
}
case 30:
{
lean_object* v___x_1053_; 
v___x_1053_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30));
v___y_1010_ = v___x_1053_;
goto v___jp_1009_;
}
case 31:
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31));
v___y_1010_ = v___x_1054_;
goto v___jp_1009_;
}
case 32:
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32));
v___y_1010_ = v___x_1055_;
goto v___jp_1009_;
}
case 33:
{
lean_object* v___x_1056_; 
v___x_1056_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33));
v___y_1010_ = v___x_1056_;
goto v___jp_1009_;
}
case 34:
{
lean_object* v___x_1057_; 
v___x_1057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34));
v___y_1010_ = v___x_1057_;
goto v___jp_1009_;
}
case 35:
{
lean_object* v___x_1058_; 
v___x_1058_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35));
v___y_1010_ = v___x_1058_;
goto v___jp_1009_;
}
case 36:
{
lean_object* v___x_1059_; 
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36));
v___y_1010_ = v___x_1059_;
goto v___jp_1009_;
}
case 37:
{
lean_object* v___x_1060_; 
v___x_1060_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37));
v___y_1010_ = v___x_1060_;
goto v___jp_1009_;
}
case 38:
{
lean_object* v___x_1061_; 
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38));
v___y_1010_ = v___x_1061_;
goto v___jp_1009_;
}
case 39:
{
lean_object* v___x_1062_; 
v___x_1062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39));
v___y_1010_ = v___x_1062_;
goto v___jp_1009_;
}
default: LEAN_UNREACHABLE();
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
lean_object* v_xs_1015_; lean_object* v_v_1016_; lean_object* v___x_1017_; lean_object* v_xs_x27_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v_xs_1015_ = lean_ensure_exclusive_array(v_b_1001_);
v_v_1016_ = lean_array_fget_borrowed(v_xs_1015_, v___x_1012_);
v___x_1017_ = lean_box(0);
v_xs_x27_1018_ = lean_array_fset_exclusive_no_dec(v_xs_1015_, v___x_1012_, v___x_1017_);
lean_inc(v___x_1008_);
v___x_1019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1019_, 0, v_name_1011_);
lean_ctor_set(v___x_1019_, 1, v___x_1008_);
v___x_1020_ = lean_array_push(v_v_1016_, v___x_1019_);
v___x_1021_ = lean_array_fset(v_xs_x27_1018_, v___x_1012_, v___x_1020_);
v___y_1003_ = v___x_1021_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___boxed(lean_object* v_as_1063_, lean_object* v_i_1064_, lean_object* v_stop_1065_, lean_object* v_b_1066_){
_start:
{
size_t v_i_boxed_1067_; size_t v_stop_boxed_1068_; lean_object* v_res_1069_; 
v_i_boxed_1067_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
v_stop_boxed_1068_ = lean_unbox_usize(v_stop_1065_);
lean_dec(v_stop_1065_);
v_res_1069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v_as_1063_, v_i_boxed_1067_, v_stop_boxed_1068_, v_b_1066_);
lean_dec_ref(v_as_1063_);
return v_res_1069_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1072_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0));
v___x_1073_ = lean_unsigned_to_nat(64u);
v___x_1074_ = lean_mk_array(v___x_1073_, v___x_1072_);
return v___x_1074_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = l_Std_Http_Method_all;
v___x_1076_ = lean_array_get_size(v___x_1075_);
return v___x_1076_;
}
}
static uint8_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1077_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1078_ = lean_unsigned_to_nat(0u);
v___x_1079_ = lean_nat_dec_lt(v___x_1078_, v___x_1077_);
return v___x_1079_;
}
}
static size_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4(void){
_start:
{
lean_object* v___x_1080_; size_t v___x_1081_; 
v___x_1080_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1081_ = lean_usize_of_nat(v___x_1080_);
return v___x_1081_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5(void){
_start:
{
lean_object* v___x_1082_; size_t v___x_1083_; size_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1082_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1083_ = lean_usize_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4);
v___x_1084_ = ((size_t)0ULL);
v___x_1085_ = l_Std_Http_Method_all;
v___x_1086_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v___x_1085_, v___x_1084_, v___x_1083_, v___x_1082_);
return v___x_1086_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength(void){
_start:
{
lean_object* v___x_1087_; uint8_t v___x_1088_; 
v___x_1087_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1088_ = lean_uint8_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3);
if (v___x_1088_ == 0)
{
return v___x_1087_;
}
else
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5);
return v___x_1089_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(lean_object* v_x_1090_, lean_object* v_x_1091_){
_start:
{
if (!lean_is_scalar(v_x_1090_))
{
if (!lean_is_scalar(v_x_1091_))
{
lean_object* v_val_1095_; lean_object* v_val_1096_; uint8_t v___x_1097_; uint8_t v___x_1098_; uint8_t v___x_1099_; 
v_val_1095_ = lean_ctor_get(v_x_1090_, 0);
v_val_1096_ = lean_ctor_get(v_x_1091_, 0);
v___x_1097_ = lean_unbox(v_val_1095_);
v___x_1098_ = lean_unbox(v_val_1096_);
v___x_1099_ = lean_uint8_dec_eq(v___x_1097_, v___x_1098_);
return v___x_1099_;
}
else
{
uint8_t v___x_1094_; 
v___x_1094_ = 0;
return v___x_1094_;
}
}
else
{
if (!lean_is_scalar(v_x_1091_))
{
uint8_t v___x_1093_; 
v___x_1093_ = 0;
return v___x_1093_;
}
else
{
uint8_t v___x_1092_; 
v___x_1092_ = 1;
return v___x_1092_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0___boxed(lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
uint8_t v_res_1102_; lean_object* v_r_1103_; 
v_res_1102_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v_x_1100_, v_x_1101_);
lean_dec(v_x_1101_);
lean_dec(v_x_1100_);
v_r_1103_ = lean_box(v_res_1102_);
return v_r_1103_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(lean_object* v_a_1104_, lean_object* v_start_1105_, lean_object* v_name_1106_, lean_object* v_i_1107_){
_start:
{
lean_object* v___y_1109_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = lean_byte_array_size(v_name_1106_);
v___x_1118_ = lean_nat_dec_lt(v_i_1107_, v___x_1117_);
if (v___x_1118_ == 0)
{
uint8_t v___x_1119_; 
lean_dec(v_i_1107_);
v___x_1119_ = 1;
return v___x_1119_;
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1120_ = lean_nat_add(v_start_1105_, v_i_1107_);
v___x_1121_ = lean_byte_array_size(v_a_1104_);
v___x_1122_ = lean_nat_dec_lt(v___x_1120_, v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; 
lean_dec(v___x_1120_);
v___x_1123_ = lean_box(0);
v___y_1109_ = v___x_1123_;
goto v___jp_1108_;
}
else
{
uint8_t v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1124_ = lean_byte_array_fget(v_a_1104_, v___x_1120_);
lean_dec(v___x_1120_);
v___x_1125_ = lean_box(v___x_1124_);
v___x_1126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
v___y_1109_ = v___x_1126_;
goto v___jp_1108_;
}
}
v___jp_1108_:
{
uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1110_ = lean_byte_array_fget(v_name_1106_, v_i_1107_);
v___x_1111_ = lean_box(v___x_1110_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
v___x_1113_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_1109_, v___x_1112_);
lean_dec_ref_known(v___x_1112_, 1);
lean_dec(v___y_1109_);
if (v___x_1113_ == 0)
{
lean_dec(v_i_1107_);
return v___x_1113_;
}
else
{
lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1114_ = lean_unsigned_to_nat(1u);
v___x_1115_ = lean_nat_add(v_i_1107_, v___x_1114_);
lean_dec(v_i_1107_);
v_i_1107_ = v___x_1115_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt___boxed(lean_object* v_a_1127_, lean_object* v_start_1128_, lean_object* v_name_1129_, lean_object* v_i_1130_){
_start:
{
uint8_t v_res_1131_; lean_object* v_r_1132_; 
v_res_1131_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1127_, v_start_1128_, v_name_1129_, v_i_1130_);
lean_dec_ref(v_name_1129_);
lean_dec(v_start_1128_);
lean_dec_ref(v_a_1127_);
v_r_1132_ = lean_box(v_res_1131_);
return v_r_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(lean_object* v_a_1133_, lean_object* v_start_1134_, lean_object* v___x_1135_, lean_object* v___x_1136_, lean_object* v_a_1137_, lean_object* v_x_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_fst_1140_; lean_object* v___x_1141_; uint8_t v___x_1142_; 
v_fst_1140_ = lean_ctor_get(v_a_1137_, 0);
v___x_1141_ = lean_unsigned_to_nat(0u);
v___x_1142_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1133_, v_start_1134_, v_fst_1140_, v___x_1141_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; 
lean_dec_ref(v_a_1137_);
v___x_1143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1135_);
return v___x_1143_;
}
else
{
lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
lean_dec_ref(v___x_1135_);
v___x_1144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1144_, 0, v_a_1137_);
v___x_1145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
v___x_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
lean_ctor_set(v___x_1146_, 1, v___x_1136_);
v___x_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
return v___x_1147_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed(lean_object* v_a_1148_, lean_object* v_start_1149_, lean_object* v___x_1150_, lean_object* v___x_1151_, lean_object* v_a_1152_, lean_object* v_x_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_res_1155_; 
v_res_1155_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(v_a_1148_, v_start_1149_, v___x_1150_, v___x_1151_, v_a_1152_, v_x_1153_, v___y_1154_);
lean_dec_ref(v___y_1154_);
lean_dec(v_start_1149_);
lean_dec_ref(v_a_1148_);
return v_res_1155_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1157_ = lean_array_get_size(v___x_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(lean_object* v_a_1180_, lean_object* v_start_1181_, lean_object* v_n_1182_){
_start:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; 
v___x_1183_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1184_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1185_ = lean_nat_dec_lt(v_n_1182_, v___x_1184_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1186_; 
lean_dec(v_start_1181_);
lean_dec_ref(v_a_1180_);
v___x_1186_ = lean_box(0);
return v___x_1186_;
}
else
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___f_1192_; size_t v_sz_1193_; size_t v___x_1194_; lean_object* v___x_1195_; lean_object* v_fst_1196_; 
v___x_1187_ = lean_array_fget_borrowed(v___x_1183_, v_n_1182_);
v___x_1188_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10));
v___x_1189_ = lean_box(0);
v___x_1190_ = lean_box(0);
v___x_1191_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___f_1192_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed), 7, 4);
lean_closure_set(v___f_1192_, 0, v_a_1180_);
lean_closure_set(v___f_1192_, 1, v_start_1181_);
lean_closure_set(v___f_1192_, 2, v___x_1191_);
lean_closure_set(v___f_1192_, 3, v___x_1190_);
v_sz_1193_ = lean_array_size(v___x_1187_);
v___x_1194_ = ((size_t)0ULL);
lean_inc(v___x_1187_);
v___x_1195_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1188_, v___x_1187_, v___f_1192_, v_sz_1193_, v___x_1194_, v___x_1191_);
v_fst_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_fst_1196_);
lean_dec(v___x_1195_);
if (!lean_is_scalar(v_fst_1196_))
{
lean_object* v_val_1197_; 
v_val_1197_ = lean_ctor_get(v_fst_1196_, 0);
lean_inc(v_val_1197_);
lean_dec_ref_known(v_fst_1196_, 1);
if (!lean_is_scalar(v_val_1197_))
{
lean_object* v_val_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1206_; 
v_val_1198_ = lean_ctor_get(v_val_1197_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_val_1197_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1200_ = v_val_1197_;
v_isShared_1201_ = v_isSharedCheck_1206_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_val_1198_);
lean_dec(v_val_1197_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1206_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v_snd_1202_; lean_object* v___x_1204_; 
v_snd_1202_ = lean_ctor_get(v_val_1198_, 1);
lean_inc(v_snd_1202_);
lean_dec(v_val_1198_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 0, v_snd_1202_);
v___x_1204_ = v___x_1200_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_snd_1202_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
else
{
return v___x_1189_;
}
}
else
{
return v___x_1189_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___boxed(lean_object* v_a_1207_, lean_object* v_start_1208_, lean_object* v_n_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(v_a_1207_, v_start_1208_, v_n_1209_);
lean_dec(v_n_1209_);
return v_res_1210_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(lean_object* v_a_1211_, size_t v_i_1212_, size_t v_stop_1213_){
_start:
{
uint8_t v___x_1218_; 
v___x_1218_ = lean_usize_dec_lt(v_i_1212_, v_stop_1213_);
if (v___x_1218_ == 0)
{
return v_i_1212_;
}
else
{
uint8_t v___x_1219_; uint32_t v___x_1220_; uint32_t v___x_1231_; uint8_t v___x_1232_; 
v___x_1219_ = lean_byte_array_uget(v_a_1211_, v_i_1212_);
v___x_1220_ = lean_uint8_to_uint32(v___x_1219_);
v___x_1231_ = 33;
v___x_1232_ = lean_uint32_dec_eq(v___x_1220_, v___x_1231_);
if (v___x_1232_ == 0)
{
uint32_t v___x_1233_; uint8_t v___x_1234_; 
v___x_1233_ = 35;
v___x_1234_ = lean_uint32_dec_eq(v___x_1220_, v___x_1233_);
if (v___x_1234_ == 0)
{
uint32_t v___x_1235_; uint8_t v___x_1236_; 
v___x_1235_ = 36;
v___x_1236_ = lean_uint32_dec_eq(v___x_1220_, v___x_1235_);
if (v___x_1236_ == 0)
{
uint32_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = 37;
v___x_1238_ = lean_uint32_dec_eq(v___x_1220_, v___x_1237_);
if (v___x_1238_ == 0)
{
uint32_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 38;
v___x_1240_ = lean_uint32_dec_eq(v___x_1220_, v___x_1239_);
if (v___x_1240_ == 0)
{
uint32_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = 39;
v___x_1242_ = lean_uint32_dec_eq(v___x_1220_, v___x_1241_);
if (v___x_1242_ == 0)
{
uint32_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = 42;
v___x_1244_ = lean_uint32_dec_eq(v___x_1220_, v___x_1243_);
if (v___x_1244_ == 0)
{
uint32_t v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = 43;
v___x_1246_ = lean_uint32_dec_eq(v___x_1220_, v___x_1245_);
if (v___x_1246_ == 0)
{
uint32_t v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = 45;
v___x_1248_ = lean_uint32_dec_eq(v___x_1220_, v___x_1247_);
if (v___x_1248_ == 0)
{
uint32_t v___x_1249_; uint8_t v___x_1250_; 
v___x_1249_ = 46;
v___x_1250_ = lean_uint32_dec_eq(v___x_1220_, v___x_1249_);
if (v___x_1250_ == 0)
{
uint32_t v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = 94;
v___x_1252_ = lean_uint32_dec_eq(v___x_1220_, v___x_1251_);
if (v___x_1252_ == 0)
{
uint32_t v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = 95;
v___x_1254_ = lean_uint32_dec_eq(v___x_1220_, v___x_1253_);
if (v___x_1254_ == 0)
{
uint32_t v___x_1255_; uint8_t v___x_1256_; 
v___x_1255_ = 96;
v___x_1256_ = lean_uint32_dec_eq(v___x_1220_, v___x_1255_);
if (v___x_1256_ == 0)
{
uint32_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = 124;
v___x_1258_ = lean_uint32_dec_eq(v___x_1220_, v___x_1257_);
if (v___x_1258_ == 0)
{
uint32_t v___x_1259_; uint8_t v___x_1260_; 
v___x_1259_ = 126;
v___x_1260_ = lean_uint32_dec_eq(v___x_1220_, v___x_1259_);
if (v___x_1260_ == 0)
{
uint32_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1261_ = 48;
v___x_1262_ = lean_uint32_dec_le(v___x_1261_, v___x_1220_);
if (v___x_1262_ == 0)
{
goto v___jp_1226_;
}
else
{
uint32_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = 57;
v___x_1264_ = lean_uint32_dec_le(v___x_1220_, v___x_1263_);
if (v___x_1264_ == 0)
{
goto v___jp_1226_;
}
else
{
goto v___jp_1214_;
}
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
}
else
{
goto v___jp_1214_;
}
v___jp_1221_:
{
uint32_t v___x_1222_; uint8_t v___x_1223_; 
v___x_1222_ = 97;
v___x_1223_ = lean_uint32_dec_le(v___x_1222_, v___x_1220_);
if (v___x_1223_ == 0)
{
return v_i_1212_;
}
else
{
uint32_t v___x_1224_; uint8_t v___x_1225_; 
v___x_1224_ = 122;
v___x_1225_ = lean_uint32_dec_le(v___x_1220_, v___x_1224_);
if (v___x_1225_ == 0)
{
return v_i_1212_;
}
else
{
goto v___jp_1214_;
}
}
}
v___jp_1226_:
{
uint32_t v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = 65;
v___x_1228_ = lean_uint32_dec_le(v___x_1227_, v___x_1220_);
if (v___x_1228_ == 0)
{
goto v___jp_1221_;
}
else
{
uint32_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1229_ = 90;
v___x_1230_ = lean_uint32_dec_le(v___x_1220_, v___x_1229_);
if (v___x_1230_ == 0)
{
goto v___jp_1221_;
}
else
{
goto v___jp_1214_;
}
}
}
}
v___jp_1214_:
{
size_t v___x_1215_; size_t v___x_1216_; 
v___x_1215_ = ((size_t)1ULL);
v___x_1216_ = lean_usize_add(v_i_1212_, v___x_1215_);
v_i_1212_ = v___x_1216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg___boxed(lean_object* v_a_1265_, lean_object* v_i_1266_, lean_object* v_stop_1267_){
_start:
{
size_t v_i_boxed_1268_; size_t v_stop_boxed_1269_; size_t v_res_1270_; lean_object* v_r_1271_; 
v_i_boxed_1268_ = lean_unbox_usize(v_i_1266_);
lean_dec(v_i_1266_);
v_stop_boxed_1269_ = lean_unbox_usize(v_stop_1267_);
lean_dec(v_stop_1267_);
v_res_1270_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1265_, v_i_boxed_1268_, v_stop_boxed_1269_);
lean_dec_ref(v_a_1265_);
v_r_1271_ = lean_box_usize(v_res_1270_);
return v_r_1271_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(lean_object* v_limits_1278_, uint8_t v_long_1279_, lean_object* v_a_1280_){
_start:
{
lean_object* v_pos_1282_; lean_object* v___y_1286_; lean_object* v_array_1287_; lean_object* v_idx_1288_; 
if (v_long_1279_ == 0)
{
lean_object* v_array_1300_; lean_object* v_idx_1301_; 
v_array_1300_ = lean_ctor_get(v_a_1280_, 0);
lean_inc_ref(v_array_1300_);
v_idx_1301_ = lean_ctor_get(v_a_1280_, 1);
lean_inc(v_idx_1301_);
v___y_1286_ = v_a_1280_;
v_array_1287_ = v_array_1300_;
v_idx_1288_ = v_idx_1301_;
goto v___jp_1285_;
}
else
{
lean_object* v_maxStartLineLength_1302_; lean_object* v_array_1303_; lean_object* v_idx_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1404_; 
v_maxStartLineLength_1302_ = lean_ctor_get(v_limits_1278_, 5);
v_array_1303_ = lean_ctor_get(v_a_1280_, 0);
v_idx_1304_ = lean_ctor_get(v_a_1280_, 1);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_a_1280_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1306_ = v_a_1280_;
v_isShared_1307_ = v_isSharedCheck_1404_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_idx_1304_);
lean_inc(v_array_1303_);
lean_dec(v_a_1280_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1404_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___y_1309_; uint32_t v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1317_; uint32_t v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v_lower_1327_; lean_object* v_upper_1328_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1374_; lean_object* v___y_1377_; lean_object* v_stop_1384_; lean_object* v___y_1386_; lean_object* v___y_1394_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v_stop_1384_ = lean_nat_add(v_idx_1304_, v_maxStartLineLength_1302_);
v___x_1402_ = lean_byte_array_size(v_array_1303_);
v___x_1403_ = lean_nat_dec_le(v_stop_1384_, v___x_1402_);
if (v___x_1403_ == 0)
{
v___y_1394_ = v___x_1402_;
goto v___jp_1393_;
}
else
{
lean_inc(v_stop_1384_);
v___y_1394_ = v_stop_1384_;
goto v___jp_1393_;
}
v___jp_1308_:
{
uint32_t v___x_1312_; uint8_t v___x_1313_; 
v___x_1312_ = 97;
v___x_1313_ = lean_uint32_dec_le(v___x_1312_, v___y_1310_);
if (v___x_1313_ == 0)
{
v___y_1286_ = v___y_1309_;
v_array_1287_ = v_array_1303_;
v_idx_1288_ = v___y_1311_;
goto v___jp_1285_;
}
else
{
uint32_t v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = 122;
v___x_1315_ = lean_uint32_dec_le(v___y_1310_, v___x_1314_);
if (v___x_1315_ == 0)
{
v___y_1286_ = v___y_1309_;
v_array_1287_ = v_array_1303_;
v_idx_1288_ = v___y_1311_;
goto v___jp_1285_;
}
else
{
lean_dec(v___y_1311_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1309_;
goto v___jp_1281_;
}
}
}
v___jp_1316_:
{
uint32_t v___x_1320_; uint8_t v___x_1321_; 
v___x_1320_ = 65;
v___x_1321_ = lean_uint32_dec_le(v___x_1320_, v___y_1318_);
if (v___x_1321_ == 0)
{
v___y_1309_ = v___y_1317_;
v___y_1310_ = v___y_1318_;
v___y_1311_ = v___y_1319_;
goto v___jp_1308_;
}
else
{
uint32_t v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = 90;
v___x_1323_ = lean_uint32_dec_le(v___y_1318_, v___x_1322_);
if (v___x_1323_ == 0)
{
v___y_1309_ = v___y_1317_;
v___y_1310_ = v___y_1318_;
v___y_1311_ = v___y_1319_;
goto v___jp_1308_;
}
else
{
lean_dec(v___y_1319_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1317_;
goto v___jp_1281_;
}
}
}
v___jp_1324_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
lean_inc_ref(v_array_1303_);
v___x_1329_ = l_ByteArray_toByteSlice(v_array_1303_, v_lower_1327_, v_upper_1328_);
v___x_1330_ = l_ByteSlice_size(v___x_1329_);
lean_dec_ref(v___x_1329_);
v___x_1331_ = lean_nat_dec_eq(v___x_1330_, v_maxStartLineLength_1302_);
lean_dec(v___x_1330_);
if (v___x_1331_ == 0)
{
v___y_1286_ = v___y_1325_;
v_array_1287_ = v_array_1303_;
v_idx_1288_ = v___y_1326_;
goto v___jp_1285_;
}
else
{
lean_object* v___x_1332_; uint8_t v___x_1333_; 
v___x_1332_ = lean_byte_array_size(v_array_1303_);
v___x_1333_ = lean_nat_dec_lt(v___y_1326_, v___x_1332_);
if (v___x_1333_ == 0)
{
v___y_1286_ = v___y_1325_;
v_array_1287_ = v_array_1303_;
v_idx_1288_ = v___y_1326_;
goto v___jp_1285_;
}
else
{
uint8_t v___x_1334_; uint32_t v___x_1335_; uint32_t v___x_1336_; uint8_t v___x_1337_; 
v___x_1334_ = lean_byte_array_fget(v_array_1303_, v___y_1326_);
v___x_1335_ = lean_uint8_to_uint32(v___x_1334_);
v___x_1336_ = 33;
v___x_1337_ = lean_uint32_dec_eq(v___x_1335_, v___x_1336_);
if (v___x_1337_ == 0)
{
uint32_t v___x_1338_; uint8_t v___x_1339_; 
v___x_1338_ = 35;
v___x_1339_ = lean_uint32_dec_eq(v___x_1335_, v___x_1338_);
if (v___x_1339_ == 0)
{
uint32_t v___x_1340_; uint8_t v___x_1341_; 
v___x_1340_ = 36;
v___x_1341_ = lean_uint32_dec_eq(v___x_1335_, v___x_1340_);
if (v___x_1341_ == 0)
{
uint32_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = 37;
v___x_1343_ = lean_uint32_dec_eq(v___x_1335_, v___x_1342_);
if (v___x_1343_ == 0)
{
uint32_t v___x_1344_; uint8_t v___x_1345_; 
v___x_1344_ = 38;
v___x_1345_ = lean_uint32_dec_eq(v___x_1335_, v___x_1344_);
if (v___x_1345_ == 0)
{
uint32_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = 39;
v___x_1347_ = lean_uint32_dec_eq(v___x_1335_, v___x_1346_);
if (v___x_1347_ == 0)
{
uint32_t v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = 42;
v___x_1349_ = lean_uint32_dec_eq(v___x_1335_, v___x_1348_);
if (v___x_1349_ == 0)
{
uint32_t v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = 43;
v___x_1351_ = lean_uint32_dec_eq(v___x_1335_, v___x_1350_);
if (v___x_1351_ == 0)
{
uint32_t v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = 45;
v___x_1353_ = lean_uint32_dec_eq(v___x_1335_, v___x_1352_);
if (v___x_1353_ == 0)
{
uint32_t v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = 46;
v___x_1355_ = lean_uint32_dec_eq(v___x_1335_, v___x_1354_);
if (v___x_1355_ == 0)
{
uint32_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1356_ = 94;
v___x_1357_ = lean_uint32_dec_eq(v___x_1335_, v___x_1356_);
if (v___x_1357_ == 0)
{
uint32_t v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = 95;
v___x_1359_ = lean_uint32_dec_eq(v___x_1335_, v___x_1358_);
if (v___x_1359_ == 0)
{
uint32_t v___x_1360_; uint8_t v___x_1361_; 
v___x_1360_ = 96;
v___x_1361_ = lean_uint32_dec_eq(v___x_1335_, v___x_1360_);
if (v___x_1361_ == 0)
{
uint32_t v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = 124;
v___x_1363_ = lean_uint32_dec_eq(v___x_1335_, v___x_1362_);
if (v___x_1363_ == 0)
{
uint32_t v___x_1364_; uint8_t v___x_1365_; 
v___x_1364_ = 126;
v___x_1365_ = lean_uint32_dec_eq(v___x_1335_, v___x_1364_);
if (v___x_1365_ == 0)
{
uint32_t v___x_1366_; uint8_t v___x_1367_; 
v___x_1366_ = 48;
v___x_1367_ = lean_uint32_dec_le(v___x_1366_, v___x_1335_);
if (v___x_1367_ == 0)
{
v___y_1317_ = v___y_1325_;
v___y_1318_ = v___x_1335_;
v___y_1319_ = v___y_1326_;
goto v___jp_1316_;
}
else
{
uint32_t v___x_1368_; uint8_t v___x_1369_; 
v___x_1368_ = 57;
v___x_1369_ = lean_uint32_dec_le(v___x_1335_, v___x_1368_);
if (v___x_1369_ == 0)
{
v___y_1317_ = v___y_1325_;
v___y_1318_ = v___x_1335_;
v___y_1319_ = v___y_1326_;
goto v___jp_1316_;
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v_array_1303_);
v_pos_1282_ = v___y_1325_;
goto v___jp_1281_;
}
}
}
}
v___jp_1370_:
{
uint8_t v___x_1375_; 
v___x_1375_ = lean_nat_dec_le(v___y_1373_, v___y_1372_);
if (v___x_1375_ == 0)
{
v___y_1325_ = v___y_1371_;
v___y_1326_ = v___y_1373_;
v_lower_1327_ = v___y_1374_;
v_upper_1328_ = v___y_1372_;
goto v___jp_1324_;
}
else
{
lean_dec(v___y_1372_);
lean_inc(v___y_1373_);
v___y_1325_ = v___y_1371_;
v___y_1326_ = v___y_1373_;
v_lower_1327_ = v___y_1374_;
v_upper_1328_ = v___y_1373_;
goto v___jp_1324_;
}
}
v___jp_1376_:
{
lean_object* v___x_1379_; 
lean_inc(v___y_1377_);
lean_inc_ref(v_array_1303_);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 1, v___y_1377_);
v___x_1379_ = v___x_1306_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_array_1303_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v___y_1377_);
v___x_1379_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; 
v___x_1380_ = lean_unsigned_to_nat(0u);
v___x_1381_ = lean_byte_array_size(v_array_1303_);
v___x_1382_ = lean_nat_dec_le(v_idx_1304_, v___x_1380_);
if (v___x_1382_ == 0)
{
v___y_1371_ = v___x_1379_;
v___y_1372_ = v___x_1381_;
v___y_1373_ = v___y_1377_;
v___y_1374_ = v_idx_1304_;
goto v___jp_1370_;
}
else
{
lean_dec(v_idx_1304_);
v___y_1371_ = v___x_1379_;
v___y_1372_ = v___x_1381_;
v___y_1373_ = v___y_1377_;
v___y_1374_ = v___x_1380_;
goto v___jp_1370_;
}
}
}
v___jp_1385_:
{
lean_object* v___x_1387_; uint8_t v___x_1388_; 
v___x_1387_ = lean_byte_array_size(v_array_1303_);
v___x_1388_ = lean_nat_dec_le(v___x_1387_, v___y_1386_);
if (v___x_1388_ == 0)
{
lean_dec(v_stop_1384_);
v___y_1377_ = v___y_1386_;
goto v___jp_1376_;
}
else
{
uint8_t v___x_1389_; 
v___x_1389_ = lean_nat_dec_lt(v___y_1386_, v_stop_1384_);
lean_dec(v_stop_1384_);
if (v___x_1389_ == 0)
{
v___y_1377_ = v___y_1386_;
goto v___jp_1376_;
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
lean_del_object(v___x_1306_);
lean_dec(v_idx_1304_);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v_array_1303_);
lean_ctor_set(v___x_1390_, 1, v___y_1386_);
v___x_1391_ = lean_box(0);
v___x_1392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1390_);
lean_ctor_set(v___x_1392_, 1, v___x_1391_);
return v___x_1392_;
}
}
}
v___jp_1393_:
{
uint8_t v___x_1395_; 
v___x_1395_ = lean_nat_dec_le(v_idx_1304_, v___y_1394_);
if (v___x_1395_ == 0)
{
lean_dec(v___y_1394_);
lean_inc(v_idx_1304_);
v___y_1386_ = v_idx_1304_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1396_; uint8_t v___x_1397_; 
v___x_1396_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1397_ = lean_nat_dec_lt(v___y_1394_, v___x_1396_);
if (v___x_1397_ == 0)
{
lean_dec(v___y_1394_);
lean_inc(v_idx_1304_);
v___y_1386_ = v_idx_1304_;
goto v___jp_1385_;
}
else
{
size_t v___x_1398_; size_t v___x_1399_; size_t v___x_1400_; lean_object* v___x_1401_; 
v___x_1398_ = lean_usize_of_nat(v_idx_1304_);
v___x_1399_ = lean_usize_of_nat(v___y_1394_);
lean_dec(v___y_1394_);
v___x_1400_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1303_, v___x_1398_, v___x_1399_);
v___x_1401_ = lean_usize_to_nat(v___x_1400_);
v___y_1386_ = v___x_1401_;
goto v___jp_1385_;
}
}
}
}
}
v___jp_1281_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
v___x_1284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1284_, 0, v_pos_1282_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
return v___x_1284_;
}
v___jp_1285_:
{
lean_object* v___x_1289_; uint8_t v___x_1290_; 
v___x_1289_ = lean_byte_array_size(v_array_1287_);
v___x_1290_ = lean_nat_dec_lt(v_idx_1288_, v___x_1289_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1292_; 
lean_dec(v_idx_1288_);
lean_dec_ref(v_array_1287_);
v___x_1291_ = lean_box(0);
v___x_1292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___y_1286_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
return v___x_1292_;
}
else
{
uint8_t v___x_1293_; uint8_t v___x_1294_; uint8_t v___x_1295_; 
v___x_1293_ = lean_byte_array_fget(v_array_1287_, v_idx_1288_);
lean_dec(v_idx_1288_);
lean_dec_ref(v_array_1287_);
v___x_1294_ = 32;
v___x_1295_ = lean_uint8_dec_eq(v___x_1293_, v___x_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1296_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3));
v___x_1297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___y_1286_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
return v___x_1297_;
}
else
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1298_ = lean_box(0);
v___x_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___y_1286_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
return v___x_1299_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___boxed(lean_object* v_limits_1405_, lean_object* v_long_1406_, lean_object* v_a_1407_){
_start:
{
uint8_t v_long_boxed_1408_; lean_object* v_res_1409_; 
v_long_boxed_1408_ = lean_unbox(v_long_1406_);
v_res_1409_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1405_, v_long_boxed_1408_, v_a_1407_);
lean_dec_ref(v_limits_1405_);
return v_res_1409_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(lean_object* v_a_1410_, size_t v_i_1411_, size_t v_stop_1412_, lean_object* v_hs_1413_){
_start:
{
size_t v___x_1414_; 
v___x_1414_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1410_, v_i_1411_, v_stop_1412_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___boxed(lean_object* v_a_1415_, lean_object* v_i_1416_, lean_object* v_stop_1417_, lean_object* v_hs_1418_){
_start:
{
size_t v_i_boxed_1419_; size_t v_stop_boxed_1420_; size_t v_res_1421_; lean_object* v_r_1422_; 
v_i_boxed_1419_ = lean_unbox_usize(v_i_1416_);
lean_dec(v_i_1416_);
v_stop_boxed_1420_ = lean_unbox_usize(v_stop_1417_);
lean_dec(v_stop_1417_);
v_res_1421_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(v_a_1415_, v_i_boxed_1419_, v_stop_boxed_1420_, v_hs_1418_);
lean_dec_ref(v_a_1415_);
v_r_1422_ = lean_box_usize(v_res_1421_);
return v_r_1422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(lean_object* v_a_1423_, lean_object* v___x_1424_, lean_object* v_as_1425_, size_t v_sz_1426_, size_t v_i_1427_, lean_object* v_b_1428_){
_start:
{
uint8_t v___x_1429_; 
v___x_1429_ = lean_usize_dec_lt(v_i_1427_, v_sz_1426_);
if (v___x_1429_ == 0)
{
lean_inc_ref(v_b_1428_);
return v_b_1428_;
}
else
{
lean_object* v_a_1430_; lean_object* v_fst_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; uint8_t v___x_1434_; 
v_a_1430_ = lean_array_uget_borrowed(v_as_1425_, v_i_1427_);
v_fst_1431_ = lean_ctor_get(v_a_1430_, 0);
v___x_1432_ = lean_box(0);
v___x_1433_ = lean_unsigned_to_nat(0u);
v___x_1434_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1423_, v___x_1424_, v_fst_1431_, v___x_1433_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; size_t v___x_1436_; size_t v___x_1437_; 
v___x_1435_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___x_1436_ = ((size_t)1ULL);
v___x_1437_ = lean_usize_add(v_i_1427_, v___x_1436_);
v_i_1427_ = v___x_1437_;
v_b_1428_ = v___x_1435_;
goto _start;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
lean_inc(v_a_1430_);
v___x_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1439_, 0, v_a_1430_);
v___x_1440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
v___x_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1440_);
lean_ctor_set(v___x_1441_, 1, v___x_1432_);
return v___x_1441_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0___boxed(lean_object* v_a_1442_, lean_object* v___x_1443_, lean_object* v_as_1444_, lean_object* v_sz_1445_, lean_object* v_i_1446_, lean_object* v_b_1447_){
_start:
{
size_t v_sz_boxed_1448_; size_t v_i_boxed_1449_; lean_object* v_res_1450_; 
v_sz_boxed_1448_ = lean_unbox_usize(v_sz_1445_);
lean_dec(v_sz_1445_);
v_i_boxed_1449_ = lean_unbox_usize(v_i_1446_);
lean_dec(v_i_1446_);
v_res_1450_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_a_1442_, v___x_1443_, v_as_1444_, v_sz_boxed_1448_, v_i_boxed_1449_, v_b_1447_);
lean_dec_ref(v_b_1447_);
lean_dec_ref(v_as_1444_);
lean_dec(v___x_1443_);
lean_dec_ref(v_a_1442_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(lean_object* v_limits_1451_, lean_object* v_it_1452_){
_start:
{
lean_object* v_array_1453_; lean_object* v_idx_1454_; lean_object* v___x_1455_; lean_object* v___y_1457_; lean_object* v___y_1463_; lean_object* v_stop_1504_; lean_object* v___y_1506_; lean_object* v___y_1522_; lean_object* v___x_1530_; uint8_t v___x_1531_; 
v_array_1453_ = lean_ctor_get(v_it_1452_, 0);
v_idx_1454_ = lean_ctor_get(v_it_1452_, 1);
v___x_1455_ = lean_unsigned_to_nat(64u);
v_stop_1504_ = lean_nat_add(v_idx_1454_, v___x_1455_);
v___x_1530_ = lean_byte_array_size(v_array_1453_);
v___x_1531_ = lean_nat_dec_le(v_stop_1504_, v___x_1530_);
if (v___x_1531_ == 0)
{
v___y_1522_ = v___x_1530_;
goto v___jp_1521_;
}
else
{
lean_inc(v_stop_1504_);
v___y_1522_ = v_stop_1504_;
goto v___jp_1521_;
}
v___jp_1456_:
{
lean_object* v___x_1458_; uint8_t v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1458_ = lean_nat_sub(v___y_1457_, v_idx_1454_);
lean_dec(v_idx_1454_);
v___x_1459_ = lean_nat_dec_eq(v___x_1458_, v___x_1455_);
lean_dec(v___x_1458_);
v___x_1460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1460_, 0, v_array_1453_);
lean_ctor_set(v___x_1460_, 1, v___y_1457_);
v___x_1461_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1451_, v___x_1459_, v___x_1460_);
return v___x_1461_;
}
v___jp_1462_:
{
uint8_t v___x_1464_; 
v___x_1464_ = lean_nat_dec_eq(v___y_1463_, v_idx_1454_);
if (v___x_1464_ == 0)
{
lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1499_; 
lean_inc(v_idx_1454_);
lean_inc_ref(v_array_1453_);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_it_1452_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; lean_object* v_unused_1501_; 
v_unused_1500_ = lean_ctor_get(v_it_1452_, 1);
lean_dec(v_unused_1500_);
v_unused_1501_ = lean_ctor_get(v_it_1452_, 0);
lean_dec(v_unused_1501_);
v___x_1466_ = v_it_1452_;
v_isShared_1467_ = v_isSharedCheck_1499_;
goto v_resetjp_1465_;
}
else
{
lean_dec(v_it_1452_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1499_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1468_ = lean_nat_sub(v___y_1463_, v_idx_1454_);
v___x_1469_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1470_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1471_ = lean_nat_dec_lt(v___x_1468_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_dec(v___x_1468_);
lean_del_object(v___x_1466_);
v___y_1457_ = v___y_1463_;
goto v___jp_1456_;
}
else
{
lean_object* v___x_1472_; lean_object* v___x_1473_; size_t v_sz_1474_; size_t v___x_1475_; lean_object* v___x_1476_; lean_object* v_fst_1477_; 
v___x_1472_ = lean_array_fget_borrowed(v___x_1469_, v___x_1468_);
lean_dec(v___x_1468_);
v___x_1473_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v_sz_1474_ = lean_array_size(v___x_1472_);
v___x_1475_ = ((size_t)0ULL);
v___x_1476_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_array_1453_, v_idx_1454_, v___x_1472_, v_sz_1474_, v___x_1475_, v___x_1473_);
v_fst_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_fst_1477_);
lean_dec_ref(v___x_1476_);
if (!lean_is_scalar(v_fst_1477_))
{
lean_object* v_val_1478_; 
v_val_1478_ = lean_ctor_get(v_fst_1477_, 0);
lean_inc(v_val_1478_);
lean_dec_ref_known(v_fst_1477_, 1);
if (!lean_is_scalar(v_val_1478_))
{
lean_object* v_val_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1498_; 
lean_dec(v_idx_1454_);
v_val_1479_ = lean_ctor_get(v_val_1478_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_val_1478_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1481_ = v_val_1478_;
v_isShared_1482_ = v_isSharedCheck_1498_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_val_1479_);
lean_dec(v_val_1478_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1498_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v_snd_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1496_; 
v_snd_1483_ = lean_ctor_get(v_val_1479_, 1);
v_isSharedCheck_1496_ = !lean_is_exclusive(v_val_1479_);
if (v_isSharedCheck_1496_ == 0)
{
lean_object* v_unused_1497_; 
v_unused_1497_ = lean_ctor_get(v_val_1479_, 0);
lean_dec(v_unused_1497_);
v___x_1485_ = v_val_1479_;
v_isShared_1486_ = v_isSharedCheck_1496_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_snd_1483_);
lean_dec(v_val_1479_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1496_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1488_; 
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 1, v___y_1463_);
v___x_1488_ = v___x_1466_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_array_1453_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v___y_1463_);
v___x_1488_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1490_; 
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 0, v_snd_1483_);
v___x_1490_ = v___x_1481_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_snd_1483_);
v___x_1490_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
lean_object* v___x_1492_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v___x_1490_);
lean_ctor_set(v___x_1485_, 0, v___x_1488_);
v___x_1492_ = v___x_1485_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v___x_1488_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v___x_1490_);
v___x_1492_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
return v___x_1492_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_1466_);
v___y_1457_ = v___y_1463_;
goto v___jp_1456_;
}
}
else
{
lean_del_object(v___x_1466_);
v___y_1457_ = v___y_1463_;
goto v___jp_1456_;
}
}
}
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
lean_dec(v___y_1463_);
v___x_1502_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_1503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1503_, 0, v_it_1452_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
return v___x_1503_;
}
}
v___jp_1505_:
{
lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1507_ = lean_byte_array_size(v_array_1453_);
v___x_1508_ = lean_nat_dec_le(v___x_1507_, v___y_1506_);
if (v___x_1508_ == 0)
{
lean_dec(v_stop_1504_);
v___y_1463_ = v___y_1506_;
goto v___jp_1462_;
}
else
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_nat_dec_lt(v___y_1506_, v_stop_1504_);
lean_dec(v_stop_1504_);
if (v___x_1509_ == 0)
{
v___y_1463_ = v___y_1506_;
goto v___jp_1462_;
}
else
{
lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1518_; 
lean_inc_ref(v_array_1453_);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_it_1452_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; lean_object* v_unused_1520_; 
v_unused_1519_ = lean_ctor_get(v_it_1452_, 1);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_it_1452_, 0);
lean_dec(v_unused_1520_);
v___x_1511_ = v_it_1452_;
v_isShared_1512_ = v_isSharedCheck_1518_;
goto v_resetjp_1510_;
}
else
{
lean_dec(v_it_1452_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1518_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1514_; 
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 1, v___y_1506_);
v___x_1514_ = v___x_1511_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_array_1453_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v___y_1506_);
v___x_1514_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1515_ = lean_box(0);
v___x_1516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
return v___x_1516_;
}
}
}
}
}
v___jp_1521_:
{
uint8_t v___x_1523_; 
v___x_1523_ = lean_nat_dec_le(v_idx_1454_, v___y_1522_);
if (v___x_1523_ == 0)
{
lean_dec(v___y_1522_);
lean_inc(v_idx_1454_);
v___y_1506_ = v_idx_1454_;
goto v___jp_1505_;
}
else
{
lean_object* v___x_1524_; uint8_t v___x_1525_; 
v___x_1524_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1525_ = lean_nat_dec_lt(v___y_1522_, v___x_1524_);
if (v___x_1525_ == 0)
{
lean_dec(v___y_1522_);
lean_inc(v_idx_1454_);
v___y_1506_ = v_idx_1454_;
goto v___jp_1505_;
}
else
{
size_t v___x_1526_; size_t v___x_1527_; size_t v___x_1528_; lean_object* v___x_1529_; 
v___x_1526_ = lean_usize_of_nat(v_idx_1454_);
v___x_1527_ = lean_usize_of_nat(v___y_1522_);
lean_dec(v___y_1522_);
v___x_1528_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1453_, v___x_1526_, v___x_1527_);
v___x_1529_ = lean_usize_to_nat(v___x_1528_);
v___y_1506_ = v___x_1529_;
goto v___jp_1505_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod___boxed(lean_object* v_limits_1532_, lean_object* v_it_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_1532_, v_it_1533_);
lean_dec_ref(v_limits_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(lean_object* v_a_1535_, size_t v_i_1536_, size_t v_stop_1537_){
_start:
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_usize_dec_lt(v_i_1536_, v_stop_1537_);
if (v___x_1542_ == 0)
{
return v_i_1536_;
}
else
{
uint8_t v___x_1543_; uint8_t v___x_1599_; uint8_t v___x_1600_; 
v___x_1543_ = lean_byte_array_uget(v_a_1535_, v_i_1536_);
v___x_1599_ = 48;
v___x_1600_ = lean_uint8_dec_le(v___x_1599_, v___x_1543_);
if (v___x_1600_ == 0)
{
goto v___jp_1594_;
}
else
{
uint8_t v___x_1601_; uint8_t v___x_1602_; 
v___x_1601_ = 57;
v___x_1602_ = lean_uint8_dec_le(v___x_1543_, v___x_1601_);
if (v___x_1602_ == 0)
{
goto v___jp_1594_;
}
else
{
goto v___jp_1538_;
}
}
v___jp_1544_:
{
uint8_t v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = 45;
v___x_1546_ = lean_uint8_dec_eq(v___x_1543_, v___x_1545_);
if (v___x_1546_ == 0)
{
uint8_t v___x_1547_; uint8_t v___x_1548_; 
v___x_1547_ = 46;
v___x_1548_ = lean_uint8_dec_eq(v___x_1543_, v___x_1547_);
if (v___x_1548_ == 0)
{
uint8_t v___x_1549_; uint8_t v___x_1550_; 
v___x_1549_ = 95;
v___x_1550_ = lean_uint8_dec_eq(v___x_1543_, v___x_1549_);
if (v___x_1550_ == 0)
{
uint8_t v___x_1551_; uint8_t v___x_1552_; 
v___x_1551_ = 126;
v___x_1552_ = lean_uint8_dec_eq(v___x_1543_, v___x_1551_);
if (v___x_1552_ == 0)
{
uint8_t v___x_1553_; uint8_t v___x_1554_; 
v___x_1553_ = 33;
v___x_1554_ = lean_uint8_dec_eq(v___x_1543_, v___x_1553_);
if (v___x_1554_ == 0)
{
uint8_t v___x_1555_; uint8_t v___x_1556_; 
v___x_1555_ = 36;
v___x_1556_ = lean_uint8_dec_eq(v___x_1543_, v___x_1555_);
if (v___x_1556_ == 0)
{
uint8_t v___x_1557_; uint8_t v___x_1558_; 
v___x_1557_ = 38;
v___x_1558_ = lean_uint8_dec_eq(v___x_1543_, v___x_1557_);
if (v___x_1558_ == 0)
{
uint8_t v___x_1559_; uint8_t v___x_1560_; 
v___x_1559_ = 39;
v___x_1560_ = lean_uint8_dec_eq(v___x_1543_, v___x_1559_);
if (v___x_1560_ == 0)
{
uint8_t v___x_1561_; uint8_t v___x_1562_; 
v___x_1561_ = 40;
v___x_1562_ = lean_uint8_dec_eq(v___x_1543_, v___x_1561_);
if (v___x_1562_ == 0)
{
uint8_t v___x_1563_; uint8_t v___x_1564_; 
v___x_1563_ = 41;
v___x_1564_ = lean_uint8_dec_eq(v___x_1543_, v___x_1563_);
if (v___x_1564_ == 0)
{
uint8_t v___x_1565_; uint8_t v___x_1566_; 
v___x_1565_ = 42;
v___x_1566_ = lean_uint8_dec_eq(v___x_1543_, v___x_1565_);
if (v___x_1566_ == 0)
{
uint8_t v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = 43;
v___x_1568_ = lean_uint8_dec_eq(v___x_1543_, v___x_1567_);
if (v___x_1568_ == 0)
{
uint8_t v___x_1569_; uint8_t v___x_1570_; 
v___x_1569_ = 44;
v___x_1570_ = lean_uint8_dec_eq(v___x_1543_, v___x_1569_);
if (v___x_1570_ == 0)
{
uint8_t v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = 59;
v___x_1572_ = lean_uint8_dec_eq(v___x_1543_, v___x_1571_);
if (v___x_1572_ == 0)
{
uint8_t v___x_1573_; uint8_t v___x_1574_; 
v___x_1573_ = 61;
v___x_1574_ = lean_uint8_dec_eq(v___x_1543_, v___x_1573_);
if (v___x_1574_ == 0)
{
uint8_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = 58;
v___x_1576_ = lean_uint8_dec_eq(v___x_1543_, v___x_1575_);
if (v___x_1576_ == 0)
{
uint8_t v___x_1577_; uint8_t v___x_1578_; 
v___x_1577_ = 64;
v___x_1578_ = lean_uint8_dec_eq(v___x_1543_, v___x_1577_);
if (v___x_1578_ == 0)
{
uint8_t v___x_1579_; uint8_t v___x_1580_; 
v___x_1579_ = 47;
v___x_1580_ = lean_uint8_dec_eq(v___x_1543_, v___x_1579_);
if (v___x_1580_ == 0)
{
uint8_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = 63;
v___x_1582_ = lean_uint8_dec_eq(v___x_1543_, v___x_1581_);
if (v___x_1582_ == 0)
{
uint8_t v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = 37;
v___x_1584_ = lean_uint8_dec_eq(v___x_1543_, v___x_1583_);
if (v___x_1584_ == 0)
{
uint8_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1585_ = 91;
v___x_1586_ = lean_uint8_dec_eq(v___x_1543_, v___x_1585_);
if (v___x_1586_ == 0)
{
uint8_t v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = 93;
v___x_1588_ = lean_uint8_dec_eq(v___x_1543_, v___x_1587_);
if (v___x_1588_ == 0)
{
return v_i_1536_;
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
else
{
goto v___jp_1538_;
}
}
v___jp_1589_:
{
uint8_t v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = 65;
v___x_1591_ = lean_uint8_dec_le(v___x_1590_, v___x_1543_);
if (v___x_1591_ == 0)
{
goto v___jp_1544_;
}
else
{
uint8_t v___x_1592_; uint8_t v___x_1593_; 
v___x_1592_ = 90;
v___x_1593_ = lean_uint8_dec_le(v___x_1543_, v___x_1592_);
if (v___x_1593_ == 0)
{
goto v___jp_1544_;
}
else
{
goto v___jp_1538_;
}
}
}
v___jp_1594_:
{
uint8_t v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = 97;
v___x_1596_ = lean_uint8_dec_le(v___x_1595_, v___x_1543_);
if (v___x_1596_ == 0)
{
goto v___jp_1589_;
}
else
{
uint8_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = 122;
v___x_1598_ = lean_uint8_dec_le(v___x_1543_, v___x_1597_);
if (v___x_1598_ == 0)
{
goto v___jp_1589_;
}
else
{
goto v___jp_1538_;
}
}
}
}
v___jp_1538_:
{
size_t v___x_1539_; size_t v___x_1540_; 
v___x_1539_ = ((size_t)1ULL);
v___x_1540_ = lean_usize_add(v_i_1536_, v___x_1539_);
v_i_1536_ = v___x_1540_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg___boxed(lean_object* v_a_1603_, lean_object* v_i_1604_, lean_object* v_stop_1605_){
_start:
{
size_t v_i_boxed_1606_; size_t v_stop_boxed_1607_; size_t v_res_1608_; lean_object* v_r_1609_; 
v_i_boxed_1606_ = lean_unbox_usize(v_i_1604_);
lean_dec(v_i_1604_);
v_stop_boxed_1607_ = lean_unbox_usize(v_stop_1605_);
lean_dec(v_stop_1605_);
v_res_1608_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1603_, v_i_boxed_1606_, v_stop_boxed_1607_);
lean_dec_ref(v_a_1603_);
v_r_1609_ = lean_box_usize(v_res_1608_);
return v_r_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(lean_object* v_limits_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v_pos_1616_; lean_object* v___y_1620_; uint8_t v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1669_; uint8_t v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1677_; uint8_t v___y_1678_; lean_object* v___y_1679_; lean_object* v_maxUriLength_1684_; lean_object* v_array_1685_; lean_object* v_idx_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1741_; 
v_maxUriLength_1684_ = lean_ctor_get(v_limits_1613_, 4);
v_array_1685_ = lean_ctor_get(v_a_1614_, 0);
v_idx_1686_ = lean_ctor_get(v_a_1614_, 1);
v_isSharedCheck_1741_ = !lean_is_exclusive(v_a_1614_);
if (v_isSharedCheck_1741_ == 0)
{
v___x_1688_ = v_a_1614_;
v_isShared_1689_ = v_isSharedCheck_1741_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_idx_1686_);
lean_inc(v_array_1685_);
lean_dec(v_a_1614_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1741_;
goto v_resetjp_1687_;
}
v___jp_1615_:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1617_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_1618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1618_, 0, v_pos_1616_);
lean_ctor_set(v___x_1618_, 1, v___x_1617_);
return v___x_1618_;
}
v___jp_1619_:
{
uint8_t v___x_1623_; uint8_t v___x_1624_; 
v___x_1623_ = 45;
v___x_1624_ = lean_uint8_dec_eq(v___y_1621_, v___x_1623_);
if (v___x_1624_ == 0)
{
uint8_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1625_ = 46;
v___x_1626_ = lean_uint8_dec_eq(v___y_1621_, v___x_1625_);
if (v___x_1626_ == 0)
{
uint8_t v___x_1627_; uint8_t v___x_1628_; 
v___x_1627_ = 95;
v___x_1628_ = lean_uint8_dec_eq(v___y_1621_, v___x_1627_);
if (v___x_1628_ == 0)
{
uint8_t v___x_1629_; uint8_t v___x_1630_; 
v___x_1629_ = 126;
v___x_1630_ = lean_uint8_dec_eq(v___y_1621_, v___x_1629_);
if (v___x_1630_ == 0)
{
uint8_t v___x_1631_; uint8_t v___x_1632_; 
v___x_1631_ = 33;
v___x_1632_ = lean_uint8_dec_eq(v___y_1621_, v___x_1631_);
if (v___x_1632_ == 0)
{
uint8_t v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = 36;
v___x_1634_ = lean_uint8_dec_eq(v___y_1621_, v___x_1633_);
if (v___x_1634_ == 0)
{
uint8_t v___x_1635_; uint8_t v___x_1636_; 
v___x_1635_ = 38;
v___x_1636_ = lean_uint8_dec_eq(v___y_1621_, v___x_1635_);
if (v___x_1636_ == 0)
{
uint8_t v___x_1637_; uint8_t v___x_1638_; 
v___x_1637_ = 39;
v___x_1638_ = lean_uint8_dec_eq(v___y_1621_, v___x_1637_);
if (v___x_1638_ == 0)
{
uint8_t v___x_1639_; uint8_t v___x_1640_; 
v___x_1639_ = 40;
v___x_1640_ = lean_uint8_dec_eq(v___y_1621_, v___x_1639_);
if (v___x_1640_ == 0)
{
uint8_t v___x_1641_; uint8_t v___x_1642_; 
v___x_1641_ = 41;
v___x_1642_ = lean_uint8_dec_eq(v___y_1621_, v___x_1641_);
if (v___x_1642_ == 0)
{
uint8_t v___x_1643_; uint8_t v___x_1644_; 
v___x_1643_ = 42;
v___x_1644_ = lean_uint8_dec_eq(v___y_1621_, v___x_1643_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = 43;
v___x_1646_ = lean_uint8_dec_eq(v___y_1621_, v___x_1645_);
if (v___x_1646_ == 0)
{
uint8_t v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = 44;
v___x_1648_ = lean_uint8_dec_eq(v___y_1621_, v___x_1647_);
if (v___x_1648_ == 0)
{
uint8_t v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = 59;
v___x_1650_ = lean_uint8_dec_eq(v___y_1621_, v___x_1649_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = 61;
v___x_1652_ = lean_uint8_dec_eq(v___y_1621_, v___x_1651_);
if (v___x_1652_ == 0)
{
uint8_t v___x_1653_; uint8_t v___x_1654_; 
v___x_1653_ = 58;
v___x_1654_ = lean_uint8_dec_eq(v___y_1621_, v___x_1653_);
if (v___x_1654_ == 0)
{
uint8_t v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = 64;
v___x_1656_ = lean_uint8_dec_eq(v___y_1621_, v___x_1655_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; uint8_t v___x_1658_; 
v___x_1657_ = 47;
v___x_1658_ = lean_uint8_dec_eq(v___y_1621_, v___x_1657_);
if (v___x_1658_ == 0)
{
uint8_t v___x_1659_; uint8_t v___x_1660_; 
v___x_1659_ = 63;
v___x_1660_ = lean_uint8_dec_eq(v___y_1621_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; uint8_t v___x_1662_; 
v___x_1661_ = 37;
v___x_1662_ = lean_uint8_dec_eq(v___y_1621_, v___x_1661_);
if (v___x_1662_ == 0)
{
uint8_t v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = 91;
v___x_1664_ = lean_uint8_dec_eq(v___y_1621_, v___x_1663_);
if (v___x_1664_ == 0)
{
uint8_t v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = 93;
v___x_1666_ = lean_uint8_dec_eq(v___y_1621_, v___x_1665_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___y_1620_);
lean_ctor_set(v___x_1667_, 1, v___y_1622_);
return v___x_1667_;
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
else
{
lean_dec_ref(v___y_1622_);
v_pos_1616_ = v___y_1620_;
goto v___jp_1615_;
}
}
v___jp_1668_:
{
uint8_t v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = 65;
v___x_1673_ = lean_uint8_dec_le(v___x_1672_, v___y_1670_);
if (v___x_1673_ == 0)
{
v___y_1620_ = v___y_1669_;
v___y_1621_ = v___y_1670_;
v___y_1622_ = v___y_1671_;
goto v___jp_1619_;
}
else
{
uint8_t v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = 90;
v___x_1675_ = lean_uint8_dec_le(v___y_1670_, v___x_1674_);
if (v___x_1675_ == 0)
{
v___y_1620_ = v___y_1669_;
v___y_1621_ = v___y_1670_;
v___y_1622_ = v___y_1671_;
goto v___jp_1619_;
}
else
{
lean_dec_ref(v___y_1671_);
v_pos_1616_ = v___y_1669_;
goto v___jp_1615_;
}
}
}
v___jp_1676_:
{
uint8_t v___x_1680_; uint8_t v___x_1681_; 
v___x_1680_ = 97;
v___x_1681_ = lean_uint8_dec_le(v___x_1680_, v___y_1678_);
if (v___x_1681_ == 0)
{
v___y_1669_ = v___y_1677_;
v___y_1670_ = v___y_1678_;
v___y_1671_ = v___y_1679_;
goto v___jp_1668_;
}
else
{
uint8_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = 122;
v___x_1683_ = lean_uint8_dec_le(v___y_1678_, v___x_1682_);
if (v___x_1683_ == 0)
{
v___y_1669_ = v___y_1677_;
v___y_1670_ = v___y_1678_;
v___y_1671_ = v___y_1679_;
goto v___jp_1668_;
}
else
{
lean_dec_ref(v___y_1679_);
v_pos_1616_ = v___y_1677_;
goto v___jp_1615_;
}
}
}
v_resetjp_1687_:
{
lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v_lower_1693_; lean_object* v_upper_1694_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1711_; lean_object* v___y_1714_; lean_object* v_stop_1721_; lean_object* v___y_1723_; lean_object* v___y_1731_; lean_object* v___x_1739_; uint8_t v___x_1740_; 
v_stop_1721_ = lean_nat_add(v_idx_1686_, v_maxUriLength_1684_);
v___x_1739_ = lean_byte_array_size(v_array_1685_);
v___x_1740_ = lean_nat_dec_le(v_stop_1721_, v___x_1739_);
if (v___x_1740_ == 0)
{
v___y_1731_ = v___x_1739_;
goto v___jp_1730_;
}
else
{
lean_inc(v_stop_1721_);
v___y_1731_ = v_stop_1721_;
goto v___jp_1730_;
}
v___jp_1690_:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
lean_inc_ref(v_array_1685_);
v___x_1695_ = l_ByteArray_toByteSlice(v_array_1685_, v_lower_1693_, v_upper_1694_);
v___x_1696_ = l_ByteSlice_size(v___x_1695_);
v___x_1697_ = lean_nat_dec_eq(v___x_1696_, v_maxUriLength_1684_);
lean_dec(v___x_1696_);
if (v___x_1697_ == 0)
{
lean_object* v___x_1698_; 
lean_dec(v___y_1692_);
lean_dec_ref(v_array_1685_);
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___y_1691_);
lean_ctor_set(v___x_1698_, 1, v___x_1695_);
return v___x_1698_;
}
else
{
lean_object* v___x_1699_; uint8_t v___x_1700_; 
v___x_1699_ = lean_byte_array_size(v_array_1685_);
v___x_1700_ = lean_nat_dec_lt(v___y_1692_, v___x_1699_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1701_; 
lean_dec(v___y_1692_);
lean_dec_ref(v_array_1685_);
v___x_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1701_, 0, v___y_1691_);
lean_ctor_set(v___x_1701_, 1, v___x_1695_);
return v___x_1701_;
}
else
{
uint8_t v___x_1702_; uint8_t v___x_1703_; uint8_t v___x_1704_; 
v___x_1702_ = lean_byte_array_fget(v_array_1685_, v___y_1692_);
lean_dec(v___y_1692_);
lean_dec_ref(v_array_1685_);
v___x_1703_ = 48;
v___x_1704_ = lean_uint8_dec_le(v___x_1703_, v___x_1702_);
if (v___x_1704_ == 0)
{
v___y_1677_ = v___y_1691_;
v___y_1678_ = v___x_1702_;
v___y_1679_ = v___x_1695_;
goto v___jp_1676_;
}
else
{
uint8_t v___x_1705_; uint8_t v___x_1706_; 
v___x_1705_ = 57;
v___x_1706_ = lean_uint8_dec_le(v___x_1702_, v___x_1705_);
if (v___x_1706_ == 0)
{
v___y_1677_ = v___y_1691_;
v___y_1678_ = v___x_1702_;
v___y_1679_ = v___x_1695_;
goto v___jp_1676_;
}
else
{
lean_dec_ref(v___x_1695_);
v_pos_1616_ = v___y_1691_;
goto v___jp_1615_;
}
}
}
}
}
v___jp_1707_:
{
uint8_t v___x_1712_; 
v___x_1712_ = lean_nat_dec_le(v___y_1710_, v___y_1709_);
if (v___x_1712_ == 0)
{
v___y_1691_ = v___y_1708_;
v___y_1692_ = v___y_1710_;
v_lower_1693_ = v___y_1711_;
v_upper_1694_ = v___y_1709_;
goto v___jp_1690_;
}
else
{
lean_dec(v___y_1709_);
lean_inc(v___y_1710_);
v___y_1691_ = v___y_1708_;
v___y_1692_ = v___y_1710_;
v_lower_1693_ = v___y_1711_;
v_upper_1694_ = v___y_1710_;
goto v___jp_1690_;
}
}
v___jp_1713_:
{
lean_object* v___x_1716_; 
lean_inc(v___y_1714_);
lean_inc_ref(v_array_1685_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 1, v___y_1714_);
v___x_1716_ = v___x_1688_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_array_1685_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v___y_1714_);
v___x_1716_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1717_ = lean_unsigned_to_nat(0u);
v___x_1718_ = lean_byte_array_size(v_array_1685_);
v___x_1719_ = lean_nat_dec_le(v_idx_1686_, v___x_1717_);
if (v___x_1719_ == 0)
{
v___y_1708_ = v___x_1716_;
v___y_1709_ = v___x_1718_;
v___y_1710_ = v___y_1714_;
v___y_1711_ = v_idx_1686_;
goto v___jp_1707_;
}
else
{
lean_dec(v_idx_1686_);
v___y_1708_ = v___x_1716_;
v___y_1709_ = v___x_1718_;
v___y_1710_ = v___y_1714_;
v___y_1711_ = v___x_1717_;
goto v___jp_1707_;
}
}
}
v___jp_1722_:
{
lean_object* v___x_1724_; uint8_t v___x_1725_; 
v___x_1724_ = lean_byte_array_size(v_array_1685_);
v___x_1725_ = lean_nat_dec_le(v___x_1724_, v___y_1723_);
if (v___x_1725_ == 0)
{
lean_dec(v_stop_1721_);
v___y_1714_ = v___y_1723_;
goto v___jp_1713_;
}
else
{
uint8_t v___x_1726_; 
v___x_1726_ = lean_nat_dec_lt(v___y_1723_, v_stop_1721_);
lean_dec(v_stop_1721_);
if (v___x_1726_ == 0)
{
v___y_1714_ = v___y_1723_;
goto v___jp_1713_;
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
lean_del_object(v___x_1688_);
lean_dec(v_idx_1686_);
v___x_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1727_, 0, v_array_1685_);
lean_ctor_set(v___x_1727_, 1, v___y_1723_);
v___x_1728_ = lean_box(0);
v___x_1729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1727_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
return v___x_1729_;
}
}
}
v___jp_1730_:
{
uint8_t v___x_1732_; 
v___x_1732_ = lean_nat_dec_le(v_idx_1686_, v___y_1731_);
if (v___x_1732_ == 0)
{
lean_dec(v___y_1731_);
lean_inc(v_idx_1686_);
v___y_1723_ = v_idx_1686_;
goto v___jp_1722_;
}
else
{
lean_object* v___x_1733_; uint8_t v___x_1734_; 
v___x_1733_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1734_ = lean_nat_dec_lt(v___y_1731_, v___x_1733_);
if (v___x_1734_ == 0)
{
lean_dec(v___y_1731_);
lean_inc(v_idx_1686_);
v___y_1723_ = v_idx_1686_;
goto v___jp_1722_;
}
else
{
size_t v___x_1735_; size_t v___x_1736_; size_t v___x_1737_; lean_object* v___x_1738_; 
v___x_1735_ = lean_usize_of_nat(v_idx_1686_);
v___x_1736_ = lean_usize_of_nat(v___y_1731_);
lean_dec(v___y_1731_);
v___x_1737_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_array_1685_, v___x_1735_, v___x_1736_);
v___x_1738_ = lean_usize_to_nat(v___x_1737_);
v___y_1723_ = v___x_1738_;
goto v___jp_1722_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___boxed(lean_object* v_limits_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_1742_, v_a_1743_);
lean_dec_ref(v_limits_1742_);
return v_res_1744_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(lean_object* v_a_1745_, size_t v_i_1746_, size_t v_stop_1747_, lean_object* v_hs_1748_){
_start:
{
size_t v___x_1749_; 
v___x_1749_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1745_, v_i_1746_, v_stop_1747_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___boxed(lean_object* v_a_1750_, lean_object* v_i_1751_, lean_object* v_stop_1752_, lean_object* v_hs_1753_){
_start:
{
size_t v_i_boxed_1754_; size_t v_stop_boxed_1755_; size_t v_res_1756_; lean_object* v_r_1757_; 
v_i_boxed_1754_ = lean_unbox_usize(v_i_1751_);
lean_dec(v_i_1751_);
v_stop_boxed_1755_ = lean_unbox_usize(v_stop_1752_);
lean_dec(v_stop_1752_);
v_res_1756_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(v_a_1750_, v_i_boxed_1754_, v_stop_boxed_1755_, v_hs_1753_);
lean_dec_ref(v_a_1750_);
v_r_1757_ = lean_box_usize(v_res_1756_);
return v_r_1757_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(uint8_t v_c_1758_){
_start:
{
uint8_t v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = 48;
v___x_1809_ = lean_uint8_dec_le(v___x_1808_, v_c_1758_);
if (v___x_1809_ == 0)
{
goto v___jp_1803_;
}
else
{
uint8_t v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = 57;
v___x_1811_ = lean_uint8_dec_le(v_c_1758_, v___x_1810_);
if (v___x_1811_ == 0)
{
goto v___jp_1803_;
}
else
{
return v___x_1811_;
}
}
v___jp_1759_:
{
uint8_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = 45;
v___x_1761_ = lean_uint8_dec_eq(v_c_1758_, v___x_1760_);
if (v___x_1761_ == 0)
{
uint8_t v___x_1762_; uint8_t v___x_1763_; 
v___x_1762_ = 46;
v___x_1763_ = lean_uint8_dec_eq(v_c_1758_, v___x_1762_);
if (v___x_1763_ == 0)
{
uint8_t v___x_1764_; uint8_t v___x_1765_; 
v___x_1764_ = 95;
v___x_1765_ = lean_uint8_dec_eq(v_c_1758_, v___x_1764_);
if (v___x_1765_ == 0)
{
uint8_t v___x_1766_; uint8_t v___x_1767_; 
v___x_1766_ = 126;
v___x_1767_ = lean_uint8_dec_eq(v_c_1758_, v___x_1766_);
if (v___x_1767_ == 0)
{
uint8_t v___x_1768_; uint8_t v___x_1769_; 
v___x_1768_ = 33;
v___x_1769_ = lean_uint8_dec_eq(v_c_1758_, v___x_1768_);
if (v___x_1769_ == 0)
{
uint8_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1770_ = 36;
v___x_1771_ = lean_uint8_dec_eq(v_c_1758_, v___x_1770_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1772_ = 38;
v___x_1773_ = lean_uint8_dec_eq(v_c_1758_, v___x_1772_);
if (v___x_1773_ == 0)
{
uint8_t v___x_1774_; uint8_t v___x_1775_; 
v___x_1774_ = 39;
v___x_1775_ = lean_uint8_dec_eq(v_c_1758_, v___x_1774_);
if (v___x_1775_ == 0)
{
uint8_t v___x_1776_; uint8_t v___x_1777_; 
v___x_1776_ = 40;
v___x_1777_ = lean_uint8_dec_eq(v_c_1758_, v___x_1776_);
if (v___x_1777_ == 0)
{
uint8_t v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = 41;
v___x_1779_ = lean_uint8_dec_eq(v_c_1758_, v___x_1778_);
if (v___x_1779_ == 0)
{
uint8_t v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = 42;
v___x_1781_ = lean_uint8_dec_eq(v_c_1758_, v___x_1780_);
if (v___x_1781_ == 0)
{
uint8_t v___x_1782_; uint8_t v___x_1783_; 
v___x_1782_ = 43;
v___x_1783_ = lean_uint8_dec_eq(v_c_1758_, v___x_1782_);
if (v___x_1783_ == 0)
{
uint8_t v___x_1784_; uint8_t v___x_1785_; 
v___x_1784_ = 44;
v___x_1785_ = lean_uint8_dec_eq(v_c_1758_, v___x_1784_);
if (v___x_1785_ == 0)
{
uint8_t v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = 59;
v___x_1787_ = lean_uint8_dec_eq(v_c_1758_, v___x_1786_);
if (v___x_1787_ == 0)
{
uint8_t v___x_1788_; uint8_t v___x_1789_; 
v___x_1788_ = 61;
v___x_1789_ = lean_uint8_dec_eq(v_c_1758_, v___x_1788_);
if (v___x_1789_ == 0)
{
uint8_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1790_ = 58;
v___x_1791_ = lean_uint8_dec_eq(v_c_1758_, v___x_1790_);
if (v___x_1791_ == 0)
{
uint8_t v___x_1792_; uint8_t v___x_1793_; 
v___x_1792_ = 64;
v___x_1793_ = lean_uint8_dec_eq(v_c_1758_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint8_t v___x_1794_; uint8_t v___x_1795_; 
v___x_1794_ = 37;
v___x_1795_ = lean_uint8_dec_eq(v_c_1758_, v___x_1794_);
if (v___x_1795_ == 0)
{
uint8_t v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = 47;
v___x_1797_ = lean_uint8_dec_eq(v_c_1758_, v___x_1796_);
return v___x_1797_;
}
else
{
return v___x_1795_;
}
}
else
{
return v___x_1793_;
}
}
else
{
return v___x_1791_;
}
}
else
{
return v___x_1789_;
}
}
else
{
return v___x_1787_;
}
}
else
{
return v___x_1785_;
}
}
else
{
return v___x_1783_;
}
}
else
{
return v___x_1781_;
}
}
else
{
return v___x_1779_;
}
}
else
{
return v___x_1777_;
}
}
else
{
return v___x_1775_;
}
}
else
{
return v___x_1773_;
}
}
else
{
return v___x_1771_;
}
}
else
{
return v___x_1769_;
}
}
else
{
return v___x_1767_;
}
}
else
{
return v___x_1765_;
}
}
else
{
return v___x_1763_;
}
}
else
{
return v___x_1761_;
}
}
v___jp_1798_:
{
uint8_t v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = 65;
v___x_1800_ = lean_uint8_dec_le(v___x_1799_, v_c_1758_);
if (v___x_1800_ == 0)
{
goto v___jp_1759_;
}
else
{
uint8_t v___x_1801_; uint8_t v___x_1802_; 
v___x_1801_ = 90;
v___x_1802_ = lean_uint8_dec_le(v_c_1758_, v___x_1801_);
if (v___x_1802_ == 0)
{
goto v___jp_1759_;
}
else
{
return v___x_1802_;
}
}
}
v___jp_1803_:
{
uint8_t v___x_1804_; uint8_t v___x_1805_; 
v___x_1804_ = 97;
v___x_1805_ = lean_uint8_dec_le(v___x_1804_, v_c_1758_);
if (v___x_1805_ == 0)
{
goto v___jp_1798_;
}
else
{
uint8_t v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = 122;
v___x_1807_ = lean_uint8_dec_le(v_c_1758_, v___x_1806_);
if (v___x_1807_ == 0)
{
goto v___jp_1798_;
}
else
{
return v___x_1807_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte___boxed(lean_object* v_c_1812_){
_start:
{
uint8_t v_c_boxed_1813_; uint8_t v_res_1814_; lean_object* v_r_1815_; 
v_c_boxed_1813_ = lean_unbox(v_c_1812_);
v_res_1814_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(v_c_boxed_1813_);
v_r_1815_ = lean_box(v_res_1814_);
return v_r_1815_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(uint8_t v_c_1816_){
_start:
{
uint8_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = 48;
v___x_1869_ = lean_uint8_dec_le(v___x_1868_, v_c_1816_);
if (v___x_1869_ == 0)
{
goto v___jp_1863_;
}
else
{
uint8_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 57;
v___x_1871_ = lean_uint8_dec_le(v_c_1816_, v___x_1870_);
if (v___x_1871_ == 0)
{
goto v___jp_1863_;
}
else
{
return v___x_1871_;
}
}
v___jp_1817_:
{
uint8_t v___x_1818_; uint8_t v___x_1819_; 
v___x_1818_ = 45;
v___x_1819_ = lean_uint8_dec_eq(v_c_1816_, v___x_1818_);
if (v___x_1819_ == 0)
{
uint8_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1820_ = 46;
v___x_1821_ = lean_uint8_dec_eq(v_c_1816_, v___x_1820_);
if (v___x_1821_ == 0)
{
uint8_t v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = 95;
v___x_1823_ = lean_uint8_dec_eq(v_c_1816_, v___x_1822_);
if (v___x_1823_ == 0)
{
uint8_t v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = 126;
v___x_1825_ = lean_uint8_dec_eq(v_c_1816_, v___x_1824_);
if (v___x_1825_ == 0)
{
uint8_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = 33;
v___x_1827_ = lean_uint8_dec_eq(v_c_1816_, v___x_1826_);
if (v___x_1827_ == 0)
{
uint8_t v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = 36;
v___x_1829_ = lean_uint8_dec_eq(v_c_1816_, v___x_1828_);
if (v___x_1829_ == 0)
{
uint8_t v___x_1830_; uint8_t v___x_1831_; 
v___x_1830_ = 38;
v___x_1831_ = lean_uint8_dec_eq(v_c_1816_, v___x_1830_);
if (v___x_1831_ == 0)
{
uint8_t v___x_1832_; uint8_t v___x_1833_; 
v___x_1832_ = 39;
v___x_1833_ = lean_uint8_dec_eq(v_c_1816_, v___x_1832_);
if (v___x_1833_ == 0)
{
uint8_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = 40;
v___x_1835_ = lean_uint8_dec_eq(v_c_1816_, v___x_1834_);
if (v___x_1835_ == 0)
{
uint8_t v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = 41;
v___x_1837_ = lean_uint8_dec_eq(v_c_1816_, v___x_1836_);
if (v___x_1837_ == 0)
{
uint8_t v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = 42;
v___x_1839_ = lean_uint8_dec_eq(v_c_1816_, v___x_1838_);
if (v___x_1839_ == 0)
{
uint8_t v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = 43;
v___x_1841_ = lean_uint8_dec_eq(v_c_1816_, v___x_1840_);
if (v___x_1841_ == 0)
{
uint8_t v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = 44;
v___x_1843_ = lean_uint8_dec_eq(v_c_1816_, v___x_1842_);
if (v___x_1843_ == 0)
{
uint8_t v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = 59;
v___x_1845_ = lean_uint8_dec_eq(v_c_1816_, v___x_1844_);
if (v___x_1845_ == 0)
{
uint8_t v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = 61;
v___x_1847_ = lean_uint8_dec_eq(v_c_1816_, v___x_1846_);
if (v___x_1847_ == 0)
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 58;
v___x_1849_ = lean_uint8_dec_eq(v_c_1816_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 64;
v___x_1851_ = lean_uint8_dec_eq(v_c_1816_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = 47;
v___x_1853_ = lean_uint8_dec_eq(v_c_1816_, v___x_1852_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = 63;
v___x_1855_ = lean_uint8_dec_eq(v_c_1816_, v___x_1854_);
if (v___x_1855_ == 0)
{
uint8_t v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = 37;
v___x_1857_ = lean_uint8_dec_eq(v_c_1816_, v___x_1856_);
return v___x_1857_;
}
else
{
return v___x_1855_;
}
}
else
{
return v___x_1853_;
}
}
else
{
return v___x_1851_;
}
}
else
{
return v___x_1849_;
}
}
else
{
return v___x_1847_;
}
}
else
{
return v___x_1845_;
}
}
else
{
return v___x_1843_;
}
}
else
{
return v___x_1841_;
}
}
else
{
return v___x_1839_;
}
}
else
{
return v___x_1837_;
}
}
else
{
return v___x_1835_;
}
}
else
{
return v___x_1833_;
}
}
else
{
return v___x_1831_;
}
}
else
{
return v___x_1829_;
}
}
else
{
return v___x_1827_;
}
}
else
{
return v___x_1825_;
}
}
else
{
return v___x_1823_;
}
}
else
{
return v___x_1821_;
}
}
else
{
return v___x_1819_;
}
}
v___jp_1858_:
{
uint8_t v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = 65;
v___x_1860_ = lean_uint8_dec_le(v___x_1859_, v_c_1816_);
if (v___x_1860_ == 0)
{
goto v___jp_1817_;
}
else
{
uint8_t v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = 90;
v___x_1862_ = lean_uint8_dec_le(v_c_1816_, v___x_1861_);
if (v___x_1862_ == 0)
{
goto v___jp_1817_;
}
else
{
return v___x_1862_;
}
}
}
v___jp_1863_:
{
uint8_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 97;
v___x_1865_ = lean_uint8_dec_le(v___x_1864_, v_c_1816_);
if (v___x_1865_ == 0)
{
goto v___jp_1858_;
}
else
{
uint8_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 122;
v___x_1867_ = lean_uint8_dec_le(v_c_1816_, v___x_1866_);
if (v___x_1867_ == 0)
{
goto v___jp_1858_;
}
else
{
return v___x_1867_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte___boxed(lean_object* v_c_1872_){
_start:
{
uint8_t v_c_boxed_1873_; uint8_t v_res_1874_; lean_object* v_r_1875_; 
v_c_boxed_1873_ = lean_unbox(v_c_1872_);
v_res_1874_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(v_c_boxed_1873_);
v_r_1875_ = lean_box(v_res_1874_);
return v_r_1875_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(lean_object* v_a_1876_, size_t v_i_1877_, size_t v_stop_1878_){
_start:
{
uint8_t v___x_1879_; 
v___x_1879_ = lean_usize_dec_lt(v_i_1877_, v_stop_1878_);
if (v___x_1879_ == 0)
{
return v_i_1877_;
}
else
{
uint8_t v___x_1880_; uint8_t v___x_1881_; uint8_t v___x_1882_; 
v___x_1880_ = lean_byte_array_uget(v_a_1876_, v_i_1877_);
v___x_1881_ = 47;
v___x_1882_ = lean_uint8_dec_eq(v___x_1880_, v___x_1881_);
if (v___x_1882_ == 0)
{
size_t v___x_1883_; size_t v___x_1884_; 
v___x_1883_ = ((size_t)1ULL);
v___x_1884_ = lean_usize_add(v_i_1877_, v___x_1883_);
v_i_1877_ = v___x_1884_;
goto _start;
}
else
{
return v_i_1877_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg___boxed(lean_object* v_a_1886_, lean_object* v_i_1887_, lean_object* v_stop_1888_){
_start:
{
size_t v_i_boxed_1889_; size_t v_stop_boxed_1890_; size_t v_res_1891_; lean_object* v_r_1892_; 
v_i_boxed_1889_ = lean_unbox_usize(v_i_1887_);
lean_dec(v_i_1887_);
v_stop_boxed_1890_ = lean_unbox_usize(v_stop_1888_);
lean_dec(v_stop_1888_);
v_res_1891_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1886_, v_i_boxed_1889_, v_stop_boxed_1890_);
lean_dec_ref(v_a_1886_);
v_r_1892_ = lean_box_usize(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(lean_object* v_a_1893_, lean_object* v_i_1894_, lean_object* v_e_1895_, lean_object* v_acc_1896_){
_start:
{
lean_object* v___y_1898_; lean_object* v___y_1920_; lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1928_ = lean_byte_array_size(v_a_1893_);
v___x_1929_ = lean_nat_dec_le(v_e_1895_, v___x_1928_);
if (v___x_1929_ == 0)
{
v___y_1920_ = v___x_1928_;
goto v___jp_1919_;
}
else
{
lean_inc(v_e_1895_);
v___y_1920_ = v_e_1895_;
goto v___jp_1919_;
}
v___jp_1897_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1899_ = l_ByteArray_extract(v_a_1893_, v_i_1894_, v___y_1898_);
v___x_1900_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1899_);
if (!lean_is_scalar(v___x_1900_))
{
lean_object* v_val_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1918_; 
v_val_1902_ = lean_ctor_get(v___x_1900_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1900_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1904_ = v___x_1900_;
v_isShared_1905_ = v_isSharedCheck_1918_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_val_1902_);
lean_dec(v___x_1900_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1918_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1906_ = lean_array_push(v_acc_1896_, v_val_1902_);
v___x_1907_ = lean_nat_dec_le(v_i_1894_, v___y_1898_);
lean_dec(v_i_1894_);
if (v___x_1907_ == 0)
{
lean_object* v___x_1909_; 
lean_dec(v___y_1898_);
lean_dec(v_e_1895_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v___x_1906_);
v___x_1909_ = v___x_1904_;
goto v_reusejp_1908_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v___x_1906_);
v___x_1909_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1908_;
}
v_reusejp_1908_:
{
return v___x_1909_;
}
}
else
{
uint8_t v___x_1911_; 
v___x_1911_ = lean_nat_dec_lt(v___y_1898_, v_e_1895_);
if (v___x_1911_ == 0)
{
lean_object* v___x_1913_; 
lean_dec(v___y_1898_);
lean_dec(v_e_1895_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v___x_1906_);
v___x_1913_ = v___x_1904_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v___x_1906_);
v___x_1913_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
return v___x_1913_;
}
}
else
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
lean_del_object(v___x_1904_);
v___x_1915_ = lean_unsigned_to_nat(1u);
v___x_1916_ = lean_nat_add(v___y_1898_, v___x_1915_);
lean_dec(v___y_1898_);
v_i_1894_ = v___x_1916_;
v_acc_1896_ = v___x_1906_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1901_; 
lean_dec(v___y_1898_);
lean_dec_ref(v_acc_1896_);
lean_dec(v_e_1895_);
lean_dec(v_i_1894_);
v___x_1901_ = lean_box(0);
return v___x_1901_;
}
}
v___jp_1919_:
{
uint8_t v___x_1921_; 
v___x_1921_ = lean_nat_dec_le(v_i_1894_, v___y_1920_);
if (v___x_1921_ == 0)
{
lean_dec(v___y_1920_);
lean_inc(v_i_1894_);
v___y_1898_ = v_i_1894_;
goto v___jp_1897_;
}
else
{
lean_object* v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1923_ = lean_nat_dec_lt(v___y_1920_, v___x_1922_);
if (v___x_1923_ == 0)
{
lean_dec(v___y_1920_);
lean_inc(v_i_1894_);
v___y_1898_ = v_i_1894_;
goto v___jp_1897_;
}
else
{
size_t v___x_1924_; size_t v___x_1925_; size_t v___x_1926_; lean_object* v___x_1927_; 
v___x_1924_ = lean_usize_of_nat(v_i_1894_);
v___x_1925_ = lean_usize_of_nat(v___y_1920_);
lean_dec(v___y_1920_);
v___x_1926_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1893_, v___x_1924_, v___x_1925_);
v___x_1927_ = lean_usize_to_nat(v___x_1926_);
v___y_1898_ = v___x_1927_;
goto v___jp_1897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom___boxed(lean_object* v_a_1930_, lean_object* v_i_1931_, lean_object* v_e_1932_, lean_object* v_acc_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_1930_, v_i_1931_, v_e_1932_, v_acc_1933_);
lean_dec_ref(v_a_1930_);
return v_res_1934_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(lean_object* v_a_1935_, size_t v_i_1936_, size_t v_stop_1937_, lean_object* v_hs_1938_){
_start:
{
size_t v___x_1939_; 
v___x_1939_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1935_, v_i_1936_, v_stop_1937_);
return v___x_1939_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___boxed(lean_object* v_a_1940_, lean_object* v_i_1941_, lean_object* v_stop_1942_, lean_object* v_hs_1943_){
_start:
{
size_t v_i_boxed_1944_; size_t v_stop_boxed_1945_; size_t v_res_1946_; lean_object* v_r_1947_; 
v_i_boxed_1944_ = lean_unbox_usize(v_i_1941_);
lean_dec(v_i_1941_);
v_stop_boxed_1945_ = lean_unbox_usize(v_stop_1942_);
lean_dec(v_stop_1942_);
v_res_1946_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(v_a_1940_, v_i_boxed_1944_, v_stop_boxed_1945_, v_hs_1943_);
lean_dec_ref(v_a_1940_);
v_r_1947_ = lean_box_usize(v_res_1946_);
return v_r_1947_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(lean_object* v_a_1948_, size_t v_i_1949_, size_t v_stop_1950_){
_start:
{
uint8_t v___x_1951_; 
v___x_1951_ = lean_usize_dec_lt(v_i_1949_, v_stop_1950_);
if (v___x_1951_ == 0)
{
return v_i_1949_;
}
else
{
uint8_t v___x_1952_; uint8_t v___x_1953_; uint8_t v___x_1954_; 
v___x_1952_ = lean_byte_array_uget(v_a_1948_, v_i_1949_);
v___x_1953_ = 38;
v___x_1954_ = lean_uint8_dec_eq(v___x_1952_, v___x_1953_);
if (v___x_1954_ == 0)
{
size_t v___x_1955_; size_t v___x_1956_; 
v___x_1955_ = ((size_t)1ULL);
v___x_1956_ = lean_usize_add(v_i_1949_, v___x_1955_);
v_i_1949_ = v___x_1956_;
goto _start;
}
else
{
return v_i_1949_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg___boxed(lean_object* v_a_1958_, lean_object* v_i_1959_, lean_object* v_stop_1960_){
_start:
{
size_t v_i_boxed_1961_; size_t v_stop_boxed_1962_; size_t v_res_1963_; lean_object* v_r_1964_; 
v_i_boxed_1961_ = lean_unbox_usize(v_i_1959_);
lean_dec(v_i_1959_);
v_stop_boxed_1962_ = lean_unbox_usize(v_stop_1960_);
lean_dec(v_stop_1960_);
v_res_1963_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1958_, v_i_boxed_1961_, v_stop_boxed_1962_);
lean_dec_ref(v_a_1958_);
v_r_1964_ = lean_box_usize(v_res_1963_);
return v_r_1964_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(lean_object* v_a_1965_, size_t v_i_1966_, size_t v_stop_1967_){
_start:
{
uint8_t v___x_1968_; 
v___x_1968_ = lean_usize_dec_lt(v_i_1966_, v_stop_1967_);
if (v___x_1968_ == 0)
{
return v_i_1966_;
}
else
{
uint8_t v___x_1969_; uint8_t v___x_1970_; uint8_t v___x_1971_; 
v___x_1969_ = lean_byte_array_uget(v_a_1965_, v_i_1966_);
v___x_1970_ = 61;
v___x_1971_ = lean_uint8_dec_eq(v___x_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
size_t v___x_1972_; size_t v___x_1973_; 
v___x_1972_ = ((size_t)1ULL);
v___x_1973_ = lean_usize_add(v_i_1966_, v___x_1972_);
v_i_1966_ = v___x_1973_;
goto _start;
}
else
{
return v_i_1966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg___boxed(lean_object* v_a_1975_, lean_object* v_i_1976_, lean_object* v_stop_1977_){
_start:
{
size_t v_i_boxed_1978_; size_t v_stop_boxed_1979_; size_t v_res_1980_; lean_object* v_r_1981_; 
v_i_boxed_1978_ = lean_unbox_usize(v_i_1976_);
lean_dec(v_i_1976_);
v_stop_boxed_1979_ = lean_unbox_usize(v_stop_1977_);
lean_dec(v_stop_1977_);
v_res_1980_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1975_, v_i_boxed_1978_, v_stop_boxed_1979_);
lean_dec_ref(v_a_1975_);
v_r_1981_ = lean_box_usize(v_res_1980_);
return v_r_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(lean_object* v_a_1982_, lean_object* v_i_1983_, lean_object* v_e_1984_, lean_object* v_acc_1985_){
_start:
{
lean_object* v___y_1987_; lean_object* v___y_1988_; lean_object* v_value_1989_; lean_object* v___y_1999_; lean_object* v___y_2000_; lean_object* v___y_2013_; lean_object* v___y_2014_; lean_object* v___y_2023_; lean_object* v___y_2027_; lean_object* v___x_2035_; uint8_t v___x_2036_; 
v___x_2035_ = lean_byte_array_size(v_a_1982_);
v___x_2036_ = lean_nat_dec_le(v_e_1984_, v___x_2035_);
if (v___x_2036_ == 0)
{
v___y_2027_ = v___x_2035_;
goto v___jp_2026_;
}
else
{
lean_inc(v_e_1984_);
v___y_2027_ = v_e_1984_;
goto v___jp_2026_;
}
v___jp_1986_:
{
lean_object* v___x_1990_; uint8_t v___x_1991_; 
v___x_1990_ = l_Std_Http_URI_Query_insertEncoded(v_acc_1985_, v___y_1988_, v_value_1989_);
v___x_1991_ = lean_nat_dec_le(v_i_1983_, v___y_1987_);
lean_dec(v_i_1983_);
if (v___x_1991_ == 0)
{
lean_object* v___x_1992_; 
lean_dec(v___y_1987_);
lean_dec(v_e_1984_);
v___x_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1990_);
return v___x_1992_;
}
else
{
uint8_t v___x_1993_; 
v___x_1993_ = lean_nat_dec_lt(v___y_1987_, v_e_1984_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; 
lean_dec(v___y_1987_);
lean_dec(v_e_1984_);
v___x_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1990_);
return v___x_1994_;
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1995_ = lean_unsigned_to_nat(1u);
v___x_1996_ = lean_nat_add(v___y_1987_, v___x_1995_);
lean_dec(v___y_1987_);
v_i_1983_ = v___x_1996_;
v_acc_1985_ = v___x_1990_;
goto _start;
}
}
}
v___jp_1998_:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2001_ = l_ByteArray_extract(v_a_1982_, v_i_1983_, v___y_2000_);
v___x_2002_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2001_);
if (!lean_is_scalar(v___x_2002_))
{
lean_object* v_val_2004_; uint8_t v___x_2005_; 
v_val_2004_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_val_2004_);
lean_dec_ref_known(v___x_2002_, 1);
v___x_2005_ = lean_nat_dec_lt(v___y_2000_, v___y_1999_);
if (v___x_2005_ == 0)
{
lean_object* v___x_2006_; 
lean_dec(v___y_2000_);
v___x_2006_ = lean_box(0);
v___y_1987_ = v___y_1999_;
v___y_1988_ = v_val_2004_;
v_value_1989_ = v___x_2006_;
goto v___jp_1986_;
}
else
{
lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2007_ = lean_unsigned_to_nat(1u);
v___x_2008_ = lean_nat_add(v___y_2000_, v___x_2007_);
lean_dec(v___y_2000_);
v___x_2009_ = l_ByteArray_extract(v_a_1982_, v___x_2008_, v___y_1999_);
lean_dec(v___x_2008_);
v___x_2010_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2009_);
if (!lean_is_scalar(v___x_2010_))
{
v___y_1987_ = v___y_1999_;
v___y_1988_ = v_val_2004_;
v_value_1989_ = v___x_2010_;
goto v___jp_1986_;
}
else
{
lean_object* v___x_2011_; 
lean_dec(v_val_2004_);
lean_dec(v___y_1999_);
lean_dec_ref(v_acc_1985_);
lean_dec(v_e_1984_);
lean_dec(v_i_1983_);
v___x_2011_ = lean_box(0);
return v___x_2011_;
}
}
}
else
{
lean_object* v___x_2003_; 
lean_dec(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v_acc_1985_);
lean_dec(v_e_1984_);
lean_dec(v_i_1983_);
v___x_2003_ = lean_box(0);
return v___x_2003_;
}
}
v___jp_2012_:
{
uint8_t v___x_2015_; 
v___x_2015_ = lean_nat_dec_le(v_i_1983_, v___y_2014_);
if (v___x_2015_ == 0)
{
lean_dec(v___y_2014_);
lean_inc(v_i_1983_);
v___y_1999_ = v___y_2013_;
v___y_2000_ = v_i_1983_;
goto v___jp_1998_;
}
else
{
lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2017_ = lean_nat_dec_lt(v___y_2014_, v___x_2016_);
if (v___x_2017_ == 0)
{
lean_dec(v___y_2014_);
lean_inc(v_i_1983_);
v___y_1999_ = v___y_2013_;
v___y_2000_ = v_i_1983_;
goto v___jp_1998_;
}
else
{
size_t v___x_2018_; size_t v___x_2019_; size_t v___x_2020_; lean_object* v___x_2021_; 
v___x_2018_ = lean_usize_of_nat(v_i_1983_);
v___x_2019_ = lean_usize_of_nat(v___y_2014_);
lean_dec(v___y_2014_);
v___x_2020_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1982_, v___x_2018_, v___x_2019_);
v___x_2021_ = lean_usize_to_nat(v___x_2020_);
v___y_1999_ = v___y_2013_;
v___y_2000_ = v___x_2021_;
goto v___jp_1998_;
}
}
}
v___jp_2022_:
{
lean_object* v___x_2024_; uint8_t v___x_2025_; 
v___x_2024_ = lean_byte_array_size(v_a_1982_);
v___x_2025_ = lean_nat_dec_le(v___y_2023_, v___x_2024_);
if (v___x_2025_ == 0)
{
v___y_2013_ = v___y_2023_;
v___y_2014_ = v___x_2024_;
goto v___jp_2012_;
}
else
{
lean_inc(v___y_2023_);
v___y_2013_ = v___y_2023_;
v___y_2014_ = v___y_2023_;
goto v___jp_2012_;
}
}
v___jp_2026_:
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_nat_dec_le(v_i_1983_, v___y_2027_);
if (v___x_2028_ == 0)
{
lean_dec(v___y_2027_);
lean_inc(v_i_1983_);
v___y_2023_ = v_i_1983_;
goto v___jp_2022_;
}
else
{
lean_object* v___x_2029_; uint8_t v___x_2030_; 
v___x_2029_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2030_ = lean_nat_dec_lt(v___y_2027_, v___x_2029_);
if (v___x_2030_ == 0)
{
lean_dec(v___y_2027_);
lean_inc(v_i_1983_);
v___y_2023_ = v_i_1983_;
goto v___jp_2022_;
}
else
{
size_t v___x_2031_; size_t v___x_2032_; size_t v___x_2033_; lean_object* v___x_2034_; 
v___x_2031_ = lean_usize_of_nat(v_i_1983_);
v___x_2032_ = lean_usize_of_nat(v___y_2027_);
lean_dec(v___y_2027_);
v___x_2033_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1982_, v___x_2031_, v___x_2032_);
v___x_2034_ = lean_usize_to_nat(v___x_2033_);
v___y_2023_ = v___x_2034_;
goto v___jp_2022_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom___boxed(lean_object* v_a_2037_, lean_object* v_i_2038_, lean_object* v_e_2039_, lean_object* v_acc_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2037_, v_i_2038_, v_e_2039_, v_acc_2040_);
lean_dec_ref(v_a_2037_);
return v_res_2041_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(lean_object* v_a_2042_, size_t v_i_2043_, size_t v_stop_2044_, lean_object* v_hs_2045_){
_start:
{
size_t v___x_2046_; 
v___x_2046_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2042_, v_i_2043_, v_stop_2044_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___boxed(lean_object* v_a_2047_, lean_object* v_i_2048_, lean_object* v_stop_2049_, lean_object* v_hs_2050_){
_start:
{
size_t v_i_boxed_2051_; size_t v_stop_boxed_2052_; size_t v_res_2053_; lean_object* v_r_2054_; 
v_i_boxed_2051_ = lean_unbox_usize(v_i_2048_);
lean_dec(v_i_2048_);
v_stop_boxed_2052_ = lean_unbox_usize(v_stop_2049_);
lean_dec(v_stop_2049_);
v_res_2053_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(v_a_2047_, v_i_boxed_2051_, v_stop_boxed_2052_, v_hs_2050_);
lean_dec_ref(v_a_2047_);
v_r_2054_ = lean_box_usize(v_res_2053_);
return v_r_2054_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(lean_object* v_a_2055_, size_t v_i_2056_, size_t v_stop_2057_, lean_object* v_hs_2058_){
_start:
{
size_t v___x_2059_; 
v___x_2059_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_2055_, v_i_2056_, v_stop_2057_);
return v___x_2059_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___boxed(lean_object* v_a_2060_, lean_object* v_i_2061_, lean_object* v_stop_2062_, lean_object* v_hs_2063_){
_start:
{
size_t v_i_boxed_2064_; size_t v_stop_boxed_2065_; size_t v_res_2066_; lean_object* v_r_2067_; 
v_i_boxed_2064_ = lean_unbox_usize(v_i_2061_);
lean_dec(v_i_2061_);
v_stop_boxed_2065_ = lean_unbox_usize(v_stop_2062_);
lean_dec(v_stop_2062_);
v_res_2066_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(v_a_2060_, v_i_boxed_2064_, v_stop_boxed_2065_, v_hs_2063_);
lean_dec_ref(v_a_2060_);
v_r_2067_ = lean_box_usize(v_res_2066_);
return v_r_2067_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(lean_object* v_xs_2068_, lean_object* v_i_2069_){
_start:
{
lean_object* v___x_2070_; uint8_t v___x_2071_; 
v___x_2070_ = lean_byte_array_size(v_xs_2068_);
v___x_2071_ = lean_nat_dec_lt(v_i_2069_, v___x_2070_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0___boxed(lean_object* v_xs_2072_, lean_object* v_i_2073_){
_start:
{
uint8_t v_res_2074_; lean_object* v_r_2075_; 
v_res_2074_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_xs_2072_, v_i_2073_);
lean_dec(v_i_2073_);
lean_dec_ref(v_xs_2072_);
v_r_2075_ = lean_box(v_res_2074_);
return v_r_2075_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(lean_object* v_a_2076_, size_t v_i_2077_, size_t v_stop_2078_){
_start:
{
uint8_t v___x_2083_; 
v___x_2083_ = lean_usize_dec_lt(v_i_2077_, v_stop_2078_);
if (v___x_2083_ == 0)
{
return v_i_2077_;
}
else
{
uint8_t v___x_2084_; uint8_t v___x_2136_; uint8_t v___x_2137_; 
v___x_2084_ = lean_byte_array_uget(v_a_2076_, v_i_2077_);
v___x_2136_ = 48;
v___x_2137_ = lean_uint8_dec_le(v___x_2136_, v___x_2084_);
if (v___x_2137_ == 0)
{
goto v___jp_2131_;
}
else
{
uint8_t v___x_2138_; uint8_t v___x_2139_; 
v___x_2138_ = 57;
v___x_2139_ = lean_uint8_dec_le(v___x_2084_, v___x_2138_);
if (v___x_2139_ == 0)
{
goto v___jp_2131_;
}
else
{
goto v___jp_2079_;
}
}
v___jp_2085_:
{
uint8_t v___x_2086_; uint8_t v___x_2087_; 
v___x_2086_ = 45;
v___x_2087_ = lean_uint8_dec_eq(v___x_2084_, v___x_2086_);
if (v___x_2087_ == 0)
{
uint8_t v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = 46;
v___x_2089_ = lean_uint8_dec_eq(v___x_2084_, v___x_2088_);
if (v___x_2089_ == 0)
{
uint8_t v___x_2090_; uint8_t v___x_2091_; 
v___x_2090_ = 95;
v___x_2091_ = lean_uint8_dec_eq(v___x_2084_, v___x_2090_);
if (v___x_2091_ == 0)
{
uint8_t v___x_2092_; uint8_t v___x_2093_; 
v___x_2092_ = 126;
v___x_2093_ = lean_uint8_dec_eq(v___x_2084_, v___x_2092_);
if (v___x_2093_ == 0)
{
uint8_t v___x_2094_; uint8_t v___x_2095_; 
v___x_2094_ = 33;
v___x_2095_ = lean_uint8_dec_eq(v___x_2084_, v___x_2094_);
if (v___x_2095_ == 0)
{
uint8_t v___x_2096_; uint8_t v___x_2097_; 
v___x_2096_ = 36;
v___x_2097_ = lean_uint8_dec_eq(v___x_2084_, v___x_2096_);
if (v___x_2097_ == 0)
{
uint8_t v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = 38;
v___x_2099_ = lean_uint8_dec_eq(v___x_2084_, v___x_2098_);
if (v___x_2099_ == 0)
{
uint8_t v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = 39;
v___x_2101_ = lean_uint8_dec_eq(v___x_2084_, v___x_2100_);
if (v___x_2101_ == 0)
{
uint8_t v___x_2102_; uint8_t v___x_2103_; 
v___x_2102_ = 40;
v___x_2103_ = lean_uint8_dec_eq(v___x_2084_, v___x_2102_);
if (v___x_2103_ == 0)
{
uint8_t v___x_2104_; uint8_t v___x_2105_; 
v___x_2104_ = 41;
v___x_2105_ = lean_uint8_dec_eq(v___x_2084_, v___x_2104_);
if (v___x_2105_ == 0)
{
uint8_t v___x_2106_; uint8_t v___x_2107_; 
v___x_2106_ = 42;
v___x_2107_ = lean_uint8_dec_eq(v___x_2084_, v___x_2106_);
if (v___x_2107_ == 0)
{
uint8_t v___x_2108_; uint8_t v___x_2109_; 
v___x_2108_ = 43;
v___x_2109_ = lean_uint8_dec_eq(v___x_2084_, v___x_2108_);
if (v___x_2109_ == 0)
{
uint8_t v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = 44;
v___x_2111_ = lean_uint8_dec_eq(v___x_2084_, v___x_2110_);
if (v___x_2111_ == 0)
{
uint8_t v___x_2112_; uint8_t v___x_2113_; 
v___x_2112_ = 59;
v___x_2113_ = lean_uint8_dec_eq(v___x_2084_, v___x_2112_);
if (v___x_2113_ == 0)
{
uint8_t v___x_2114_; uint8_t v___x_2115_; 
v___x_2114_ = 61;
v___x_2115_ = lean_uint8_dec_eq(v___x_2084_, v___x_2114_);
if (v___x_2115_ == 0)
{
uint8_t v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = 58;
v___x_2117_ = lean_uint8_dec_eq(v___x_2084_, v___x_2116_);
if (v___x_2117_ == 0)
{
uint8_t v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = 64;
v___x_2119_ = lean_uint8_dec_eq(v___x_2084_, v___x_2118_);
if (v___x_2119_ == 0)
{
uint8_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2120_ = 47;
v___x_2121_ = lean_uint8_dec_eq(v___x_2084_, v___x_2120_);
if (v___x_2121_ == 0)
{
uint8_t v___x_2122_; uint8_t v___x_2123_; 
v___x_2122_ = 63;
v___x_2123_ = lean_uint8_dec_eq(v___x_2084_, v___x_2122_);
if (v___x_2123_ == 0)
{
uint8_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2124_ = 37;
v___x_2125_ = lean_uint8_dec_eq(v___x_2084_, v___x_2124_);
if (v___x_2125_ == 0)
{
return v_i_2077_;
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
v___jp_2126_:
{
uint8_t v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = 65;
v___x_2128_ = lean_uint8_dec_le(v___x_2127_, v___x_2084_);
if (v___x_2128_ == 0)
{
goto v___jp_2085_;
}
else
{
uint8_t v___x_2129_; uint8_t v___x_2130_; 
v___x_2129_ = 90;
v___x_2130_ = lean_uint8_dec_le(v___x_2084_, v___x_2129_);
if (v___x_2130_ == 0)
{
goto v___jp_2085_;
}
else
{
goto v___jp_2079_;
}
}
}
v___jp_2131_:
{
uint8_t v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = 97;
v___x_2133_ = lean_uint8_dec_le(v___x_2132_, v___x_2084_);
if (v___x_2133_ == 0)
{
goto v___jp_2126_;
}
else
{
uint8_t v___x_2134_; uint8_t v___x_2135_; 
v___x_2134_ = 122;
v___x_2135_ = lean_uint8_dec_le(v___x_2084_, v___x_2134_);
if (v___x_2135_ == 0)
{
goto v___jp_2126_;
}
else
{
goto v___jp_2079_;
}
}
}
}
v___jp_2079_:
{
size_t v___x_2080_; size_t v___x_2081_; 
v___x_2080_ = ((size_t)1ULL);
v___x_2081_ = lean_usize_add(v_i_2077_, v___x_2080_);
v_i_2077_ = v___x_2081_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg___boxed(lean_object* v_a_2140_, lean_object* v_i_2141_, lean_object* v_stop_2142_){
_start:
{
size_t v_i_boxed_2143_; size_t v_stop_boxed_2144_; size_t v_res_2145_; lean_object* v_r_2146_; 
v_i_boxed_2143_ = lean_unbox_usize(v_i_2141_);
lean_dec(v_i_2141_);
v_stop_boxed_2144_ = lean_unbox_usize(v_stop_2142_);
lean_dec(v_stop_2142_);
v_res_2145_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2140_, v_i_boxed_2143_, v_stop_boxed_2144_);
lean_dec_ref(v_a_2140_);
v_r_2146_ = lean_box_usize(v_res_2145_);
return v_r_2146_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(lean_object* v_a_2147_, size_t v_i_2148_, size_t v_stop_2149_){
_start:
{
uint8_t v___x_2154_; 
v___x_2154_ = lean_usize_dec_lt(v_i_2148_, v_stop_2149_);
if (v___x_2154_ == 0)
{
return v_i_2148_;
}
else
{
uint8_t v___x_2155_; uint8_t v___x_2205_; uint8_t v___x_2206_; 
v___x_2155_ = lean_byte_array_uget(v_a_2147_, v_i_2148_);
v___x_2205_ = 48;
v___x_2206_ = lean_uint8_dec_le(v___x_2205_, v___x_2155_);
if (v___x_2206_ == 0)
{
goto v___jp_2200_;
}
else
{
uint8_t v___x_2207_; uint8_t v___x_2208_; 
v___x_2207_ = 57;
v___x_2208_ = lean_uint8_dec_le(v___x_2155_, v___x_2207_);
if (v___x_2208_ == 0)
{
goto v___jp_2200_;
}
else
{
goto v___jp_2150_;
}
}
v___jp_2156_:
{
uint8_t v___x_2157_; uint8_t v___x_2158_; 
v___x_2157_ = 45;
v___x_2158_ = lean_uint8_dec_eq(v___x_2155_, v___x_2157_);
if (v___x_2158_ == 0)
{
uint8_t v___x_2159_; uint8_t v___x_2160_; 
v___x_2159_ = 46;
v___x_2160_ = lean_uint8_dec_eq(v___x_2155_, v___x_2159_);
if (v___x_2160_ == 0)
{
uint8_t v___x_2161_; uint8_t v___x_2162_; 
v___x_2161_ = 95;
v___x_2162_ = lean_uint8_dec_eq(v___x_2155_, v___x_2161_);
if (v___x_2162_ == 0)
{
uint8_t v___x_2163_; uint8_t v___x_2164_; 
v___x_2163_ = 126;
v___x_2164_ = lean_uint8_dec_eq(v___x_2155_, v___x_2163_);
if (v___x_2164_ == 0)
{
uint8_t v___x_2165_; uint8_t v___x_2166_; 
v___x_2165_ = 33;
v___x_2166_ = lean_uint8_dec_eq(v___x_2155_, v___x_2165_);
if (v___x_2166_ == 0)
{
uint8_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = 36;
v___x_2168_ = lean_uint8_dec_eq(v___x_2155_, v___x_2167_);
if (v___x_2168_ == 0)
{
uint8_t v___x_2169_; uint8_t v___x_2170_; 
v___x_2169_ = 38;
v___x_2170_ = lean_uint8_dec_eq(v___x_2155_, v___x_2169_);
if (v___x_2170_ == 0)
{
uint8_t v___x_2171_; uint8_t v___x_2172_; 
v___x_2171_ = 39;
v___x_2172_ = lean_uint8_dec_eq(v___x_2155_, v___x_2171_);
if (v___x_2172_ == 0)
{
uint8_t v___x_2173_; uint8_t v___x_2174_; 
v___x_2173_ = 40;
v___x_2174_ = lean_uint8_dec_eq(v___x_2155_, v___x_2173_);
if (v___x_2174_ == 0)
{
uint8_t v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = 41;
v___x_2176_ = lean_uint8_dec_eq(v___x_2155_, v___x_2175_);
if (v___x_2176_ == 0)
{
uint8_t v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = 42;
v___x_2178_ = lean_uint8_dec_eq(v___x_2155_, v___x_2177_);
if (v___x_2178_ == 0)
{
uint8_t v___x_2179_; uint8_t v___x_2180_; 
v___x_2179_ = 43;
v___x_2180_ = lean_uint8_dec_eq(v___x_2155_, v___x_2179_);
if (v___x_2180_ == 0)
{
uint8_t v___x_2181_; uint8_t v___x_2182_; 
v___x_2181_ = 44;
v___x_2182_ = lean_uint8_dec_eq(v___x_2155_, v___x_2181_);
if (v___x_2182_ == 0)
{
uint8_t v___x_2183_; uint8_t v___x_2184_; 
v___x_2183_ = 59;
v___x_2184_ = lean_uint8_dec_eq(v___x_2155_, v___x_2183_);
if (v___x_2184_ == 0)
{
uint8_t v___x_2185_; uint8_t v___x_2186_; 
v___x_2185_ = 61;
v___x_2186_ = lean_uint8_dec_eq(v___x_2155_, v___x_2185_);
if (v___x_2186_ == 0)
{
uint8_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2187_ = 58;
v___x_2188_ = lean_uint8_dec_eq(v___x_2155_, v___x_2187_);
if (v___x_2188_ == 0)
{
uint8_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = 64;
v___x_2190_ = lean_uint8_dec_eq(v___x_2155_, v___x_2189_);
if (v___x_2190_ == 0)
{
uint8_t v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = 37;
v___x_2192_ = lean_uint8_dec_eq(v___x_2155_, v___x_2191_);
if (v___x_2192_ == 0)
{
uint8_t v___x_2193_; uint8_t v___x_2194_; 
v___x_2193_ = 47;
v___x_2194_ = lean_uint8_dec_eq(v___x_2155_, v___x_2193_);
if (v___x_2194_ == 0)
{
return v_i_2148_;
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
else
{
goto v___jp_2150_;
}
}
v___jp_2195_:
{
uint8_t v___x_2196_; uint8_t v___x_2197_; 
v___x_2196_ = 65;
v___x_2197_ = lean_uint8_dec_le(v___x_2196_, v___x_2155_);
if (v___x_2197_ == 0)
{
goto v___jp_2156_;
}
else
{
uint8_t v___x_2198_; uint8_t v___x_2199_; 
v___x_2198_ = 90;
v___x_2199_ = lean_uint8_dec_le(v___x_2155_, v___x_2198_);
if (v___x_2199_ == 0)
{
goto v___jp_2156_;
}
else
{
goto v___jp_2150_;
}
}
}
v___jp_2200_:
{
uint8_t v___x_2201_; uint8_t v___x_2202_; 
v___x_2201_ = 97;
v___x_2202_ = lean_uint8_dec_le(v___x_2201_, v___x_2155_);
if (v___x_2202_ == 0)
{
goto v___jp_2195_;
}
else
{
uint8_t v___x_2203_; uint8_t v___x_2204_; 
v___x_2203_ = 122;
v___x_2204_ = lean_uint8_dec_le(v___x_2155_, v___x_2203_);
if (v___x_2204_ == 0)
{
goto v___jp_2195_;
}
else
{
goto v___jp_2150_;
}
}
}
}
v___jp_2150_:
{
size_t v___x_2151_; size_t v___x_2152_; 
v___x_2151_ = ((size_t)1ULL);
v___x_2152_ = lean_usize_add(v_i_2148_, v___x_2151_);
v_i_2148_ = v___x_2152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg___boxed(lean_object* v_a_2209_, lean_object* v_i_2210_, lean_object* v_stop_2211_){
_start:
{
size_t v_i_boxed_2212_; size_t v_stop_boxed_2213_; size_t v_res_2214_; lean_object* v_r_2215_; 
v_i_boxed_2212_ = lean_unbox_usize(v_i_2210_);
lean_dec(v_i_2210_);
v_stop_boxed_2213_ = lean_unbox_usize(v_stop_2211_);
lean_dec(v_stop_2211_);
v_res_2214_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2209_, v_i_boxed_2212_, v_stop_boxed_2213_);
lean_dec_ref(v_a_2209_);
v_r_2215_ = lean_box_usize(v_res_2214_);
return v_r_2215_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0(void){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = l_Std_Http_URI_Query_empty;
v___x_2217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(lean_object* v_a_2226_, lean_object* v_start_2227_, lean_object* v_stop_2228_){
_start:
{
lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2271_; uint8_t v___y_2272_; lean_object* v___y_2273_; lean_object* v_segments_2274_; lean_object* v___y_2286_; uint8_t v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2297_; uint8_t v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2309_; uint8_t v___x_2317_; 
v___x_2317_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2226_, v_start_2227_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; 
v___x_2318_ = lean_box(0);
v___y_2309_ = v___x_2318_;
goto v___jp_2308_;
}
else
{
uint8_t v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2319_ = lean_byte_array_fget(v_a_2226_, v_start_2227_);
v___x_2320_ = lean_box(v___x_2319_);
v___x_2321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2321_, 0, v___x_2320_);
v___y_2309_ = v___x_2321_;
goto v___jp_2308_;
}
v___jp_2229_:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_nat_dec_eq(v___y_2233_, v_stop_2228_);
lean_dec(v___y_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; 
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v_stop_2228_);
v___x_2235_ = lean_box(0);
return v___x_2235_;
}
else
{
lean_object* v___x_2236_; uint8_t v___x_2237_; 
v___x_2236_ = lean_nat_add(v___y_2231_, v___y_2232_);
lean_dec(v___y_2231_);
v___x_2237_ = lean_nat_dec_eq(v___x_2236_, v_stop_2228_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2238_ = l_Std_Http_URI_Query_empty;
v___x_2239_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2226_, v___x_2236_, v_stop_2228_, v___x_2238_);
if (!lean_is_scalar(v___x_2239_))
{
lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2241_, 0, v___y_2230_);
lean_ctor_set(v___x_2241_, 1, v___x_2239_);
v___x_2242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2242_, 0, v___x_2241_);
return v___x_2242_;
}
else
{
lean_object* v___x_2240_; 
lean_dec_ref(v___y_2230_);
v___x_2240_ = lean_box(0);
return v___x_2240_;
}
}
else
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
lean_dec(v___x_2236_);
lean_dec(v_stop_2228_);
v___x_2243_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0);
v___x_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2244_, 0, v___y_2230_);
lean_ctor_set(v___x_2244_, 1, v___x_2243_);
v___x_2245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2244_);
return v___x_2245_;
}
}
}
v___jp_2246_:
{
uint8_t v___x_2252_; 
v___x_2252_ = lean_nat_dec_lt(v___y_2249_, v___y_2251_);
if (v___x_2252_ == 0)
{
lean_dec(v___y_2251_);
v___y_2230_ = v___y_2248_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___y_2250_;
v___y_2233_ = v___y_2247_;
goto v___jp_2229_;
}
else
{
lean_object* v___x_2253_; uint8_t v___x_2254_; 
v___x_2253_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2254_ = lean_nat_dec_lt(v___y_2251_, v___x_2253_);
if (v___x_2254_ == 0)
{
lean_dec(v___y_2251_);
v___y_2230_ = v___y_2248_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___y_2250_;
v___y_2233_ = v___y_2247_;
goto v___jp_2229_;
}
else
{
size_t v___x_2255_; size_t v___x_2256_; size_t v___x_2257_; lean_object* v___x_2258_; 
v___x_2255_ = lean_usize_of_nat(v___y_2247_);
lean_dec(v___y_2247_);
v___x_2256_ = lean_usize_of_nat(v___y_2251_);
lean_dec(v___y_2251_);
v___x_2257_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2226_, v___x_2255_, v___x_2256_);
v___x_2258_ = lean_usize_to_nat(v___x_2257_);
v___y_2230_ = v___y_2248_;
v___y_2231_ = v___y_2249_;
v___y_2232_ = v___y_2250_;
v___y_2233_ = v___x_2258_;
goto v___jp_2229_;
}
}
}
v___jp_2259_:
{
lean_object* v___x_2264_; uint8_t v___x_2265_; 
v___x_2264_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1));
v___x_2265_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2263_, v___x_2264_);
lean_dec(v___y_2263_);
if (v___x_2265_ == 0)
{
lean_object* v___x_2266_; 
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v_stop_2228_);
v___x_2266_ = lean_box(0);
return v___x_2266_;
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2267_ = lean_nat_add(v___y_2261_, v___y_2262_);
v___x_2268_ = lean_byte_array_size(v_a_2226_);
v___x_2269_ = lean_nat_dec_le(v_stop_2228_, v___x_2268_);
if (v___x_2269_ == 0)
{
v___y_2247_ = v___x_2267_;
v___y_2248_ = v___y_2260_;
v___y_2249_ = v___y_2261_;
v___y_2250_ = v___y_2262_;
v___y_2251_ = v___x_2268_;
goto v___jp_2246_;
}
else
{
lean_inc(v_stop_2228_);
v___y_2247_ = v___x_2267_;
v___y_2248_ = v___y_2260_;
v___y_2249_ = v___y_2261_;
v___y_2250_ = v___y_2262_;
v___y_2251_ = v_stop_2228_;
goto v___jp_2246_;
}
}
}
v___jp_2270_:
{
lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2275_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2275_, 0, v_segments_2274_);
lean_ctor_set_uint8(v___x_2275_, sizeof(void*)*1, v___y_2272_);
v___x_2276_ = lean_nat_dec_eq(v___y_2271_, v_stop_2228_);
if (v___x_2276_ == 0)
{
uint8_t v___x_2277_; 
v___x_2277_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2226_, v___y_2271_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; 
v___x_2278_ = lean_box(0);
v___y_2260_ = v___x_2275_;
v___y_2261_ = v___y_2271_;
v___y_2262_ = v___y_2273_;
v___y_2263_ = v___x_2278_;
goto v___jp_2259_;
}
else
{
uint8_t v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2279_ = lean_byte_array_fget(v_a_2226_, v___y_2271_);
v___x_2280_ = lean_box(v___x_2279_);
v___x_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2280_);
v___y_2260_ = v___x_2275_;
v___y_2261_ = v___y_2271_;
v___y_2262_ = v___y_2273_;
v___y_2263_ = v___x_2281_;
goto v___jp_2259_;
}
}
else
{
lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
lean_dec(v___y_2271_);
lean_dec(v_stop_2228_);
v___x_2282_ = lean_box(0);
v___x_2283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2275_);
lean_ctor_set(v___x_2283_, 1, v___x_2282_);
v___x_2284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2284_, 0, v___x_2283_);
return v___x_2284_;
}
}
v___jp_2285_:
{
uint8_t v___x_2290_; 
v___x_2290_ = lean_nat_dec_eq(v___y_2289_, v___y_2286_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2291_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
lean_inc(v___y_2289_);
v___x_2292_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_2226_, v___y_2286_, v___y_2289_, v___x_2291_);
if (!lean_is_scalar(v___x_2292_))
{
lean_object* v_val_2294_; 
v_val_2294_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_val_2294_);
lean_dec_ref_known(v___x_2292_, 1);
v___y_2271_ = v___y_2289_;
v___y_2272_ = v___y_2287_;
v___y_2273_ = v___y_2288_;
v_segments_2274_ = v_val_2294_;
goto v___jp_2270_;
}
else
{
lean_object* v___x_2293_; 
lean_dec(v___y_2289_);
lean_dec(v_stop_2228_);
v___x_2293_ = lean_box(0);
return v___x_2293_;
}
}
else
{
lean_object* v___x_2295_; 
lean_dec(v___y_2286_);
v___x_2295_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
v___y_2271_ = v___y_2289_;
v___y_2272_ = v___y_2287_;
v___y_2273_ = v___y_2288_;
v_segments_2274_ = v___x_2295_;
goto v___jp_2270_;
}
}
v___jp_2296_:
{
uint8_t v___x_2301_; 
v___x_2301_ = lean_nat_dec_lt(v_start_2227_, v___y_2300_);
if (v___x_2301_ == 0)
{
lean_dec(v___y_2300_);
lean_inc(v___y_2297_);
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___y_2299_;
v___y_2289_ = v___y_2297_;
goto v___jp_2285_;
}
else
{
lean_object* v___x_2302_; uint8_t v___x_2303_; 
v___x_2302_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2303_ = lean_nat_dec_lt(v___y_2300_, v___x_2302_);
if (v___x_2303_ == 0)
{
lean_dec(v___y_2300_);
lean_inc(v___y_2297_);
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___y_2299_;
v___y_2289_ = v___y_2297_;
goto v___jp_2285_;
}
else
{
size_t v___x_2304_; size_t v___x_2305_; size_t v___x_2306_; lean_object* v___x_2307_; 
v___x_2304_ = lean_usize_of_nat(v___y_2297_);
v___x_2305_ = lean_usize_of_nat(v___y_2300_);
lean_dec(v___y_2300_);
v___x_2306_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2226_, v___x_2304_, v___x_2305_);
v___x_2307_ = lean_usize_to_nat(v___x_2306_);
v___y_2286_ = v___y_2297_;
v___y_2287_ = v___y_2298_;
v___y_2288_ = v___y_2299_;
v___y_2289_ = v___x_2307_;
goto v___jp_2285_;
}
}
}
v___jp_2308_:
{
lean_object* v___x_2310_; uint8_t v___x_2311_; 
v___x_2310_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3));
v___x_2311_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2309_, v___x_2310_);
lean_dec(v___y_2309_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; 
lean_dec(v_stop_2228_);
v___x_2312_ = lean_box(0);
return v___x_2312_;
}
else
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2313_ = lean_unsigned_to_nat(1u);
v___x_2314_ = lean_nat_add(v_start_2227_, v___x_2313_);
v___x_2315_ = lean_byte_array_size(v_a_2226_);
v___x_2316_ = lean_nat_dec_le(v_stop_2228_, v___x_2315_);
if (v___x_2316_ == 0)
{
v___y_2297_ = v___x_2314_;
v___y_2298_ = v___x_2311_;
v___y_2299_ = v___x_2313_;
v___y_2300_ = v___x_2315_;
goto v___jp_2296_;
}
else
{
lean_inc(v_stop_2228_);
v___y_2297_ = v___x_2314_;
v___y_2298_ = v___x_2311_;
v___y_2299_ = v___x_2313_;
v___y_2300_ = v_stop_2228_;
goto v___jp_2296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___boxed(lean_object* v_a_2322_, lean_object* v_start_2323_, lean_object* v_stop_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_a_2322_, v_start_2323_, v_stop_2324_);
lean_dec(v_start_2323_);
lean_dec_ref(v_a_2322_);
return v_res_2325_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(lean_object* v_a_2326_, size_t v_i_2327_, size_t v_stop_2328_, lean_object* v_hs_2329_){
_start:
{
size_t v___x_2330_; 
v___x_2330_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2326_, v_i_2327_, v_stop_2328_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___boxed(lean_object* v_a_2331_, lean_object* v_i_2332_, lean_object* v_stop_2333_, lean_object* v_hs_2334_){
_start:
{
size_t v_i_boxed_2335_; size_t v_stop_boxed_2336_; size_t v_res_2337_; lean_object* v_r_2338_; 
v_i_boxed_2335_ = lean_unbox_usize(v_i_2332_);
lean_dec(v_i_2332_);
v_stop_boxed_2336_ = lean_unbox_usize(v_stop_2333_);
lean_dec(v_stop_2333_);
v_res_2337_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(v_a_2331_, v_i_boxed_2335_, v_stop_boxed_2336_, v_hs_2334_);
lean_dec_ref(v_a_2331_);
v_r_2338_ = lean_box_usize(v_res_2337_);
return v_r_2338_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(lean_object* v_a_2339_, size_t v_i_2340_, size_t v_stop_2341_, lean_object* v_hs_2342_){
_start:
{
size_t v___x_2343_; 
v___x_2343_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2339_, v_i_2340_, v_stop_2341_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___boxed(lean_object* v_a_2344_, lean_object* v_i_2345_, lean_object* v_stop_2346_, lean_object* v_hs_2347_){
_start:
{
size_t v_i_boxed_2348_; size_t v_stop_boxed_2349_; size_t v_res_2350_; lean_object* v_r_2351_; 
v_i_boxed_2348_ = lean_unbox_usize(v_i_2345_);
lean_dec(v_i_2345_);
v_stop_boxed_2349_ = lean_unbox_usize(v_stop_2346_);
lean_dec(v_stop_2346_);
v_res_2350_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(v_a_2344_, v_i_boxed_2348_, v_stop_boxed_2349_, v_hs_2347_);
lean_dec_ref(v_a_2344_);
v_r_2351_ = lean_box_usize(v_res_2350_);
return v_r_2351_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(lean_object* v_limits_2352_){
_start:
{
lean_object* v_maxUriLength_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v_maxUriLength_2353_ = lean_ctor_get(v_limits_2352_, 4);
v___x_2354_ = lean_unsigned_to_nat(253u);
lean_inc_n(v_maxUriLength_2353_, 8);
v___x_2355_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2355_, 0, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 1, v___x_2354_);
lean_ctor_set(v___x_2355_, 2, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 3, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 4, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 5, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 6, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 7, v_maxUriLength_2353_);
lean_ctor_set(v___x_2355_, 8, v_maxUriLength_2353_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig___boxed(lean_object* v_limits_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2356_);
lean_dec_ref(v_limits_2356_);
return v_res_2357_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(lean_object* v_limits_2358_, lean_object* v_target_2359_){
_start:
{
lean_object* v___y_2361_; lean_object* v_path_2372_; lean_object* v_query_2373_; 
switch(lean_obj_tag(v_target_2359_))
{
case 0:
{
lean_object* v_path_2379_; lean_object* v_query_2380_; 
v_path_2379_ = lean_ctor_get(v_target_2359_, 0);
v_query_2380_ = lean_ctor_get(v_target_2359_, 1);
v_path_2372_ = v_path_2379_;
v_query_2373_ = v_query_2380_;
goto v___jp_2371_;
}
case 1:
{
lean_object* v_uri_2381_; lean_object* v_path_2382_; lean_object* v_query_2383_; 
v_uri_2381_ = lean_ctor_get(v_target_2359_, 0);
v_path_2382_ = lean_ctor_get(v_uri_2381_, 2);
v_query_2383_ = lean_ctor_get(v_uri_2381_, 3);
v_path_2372_ = v_path_2382_;
v_query_2373_ = v_query_2383_;
goto v___jp_2371_;
}
default: 
{
uint8_t v___x_2384_; 
v___x_2384_ = 0;
return v___x_2384_;
}
}
v___jp_2360_:
{
lean_object* v_maxQueryParams_2362_; 
v_maxQueryParams_2362_ = lean_ctor_get(v_limits_2358_, 7);
if (!lean_is_scalar(v_maxQueryParams_2362_))
{
if (!lean_is_scalar(v___y_2361_))
{
lean_object* v_val_2367_; lean_object* v_val_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v_val_2367_ = lean_ctor_get(v_maxQueryParams_2362_, 0);
v_val_2368_ = lean_ctor_get(v___y_2361_, 0);
v___x_2369_ = lean_array_get_size(v_val_2368_);
v___x_2370_ = lean_nat_dec_lt(v_val_2367_, v___x_2369_);
return v___x_2370_;
}
else
{
lean_object* v_val_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v_val_2364_ = lean_ctor_get(v_maxQueryParams_2362_, 0);
v___x_2365_ = lean_unsigned_to_nat(0u);
v___x_2366_ = lean_nat_dec_lt(v_val_2364_, v___x_2365_);
return v___x_2366_;
}
}
else
{
uint8_t v___x_2363_; 
v___x_2363_ = 0;
return v___x_2363_;
}
}
v___jp_2371_:
{
lean_object* v_maxPathSegments_2374_; 
v_maxPathSegments_2374_ = lean_ctor_get(v_limits_2358_, 6);
if (!lean_is_scalar(v_maxPathSegments_2374_))
{
lean_object* v_val_2375_; lean_object* v_segments_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; 
v_val_2375_ = lean_ctor_get(v_maxPathSegments_2374_, 0);
v_segments_2376_ = lean_ctor_get(v_path_2372_, 0);
v___x_2377_ = lean_array_get_size(v_segments_2376_);
v___x_2378_ = lean_nat_dec_lt(v_val_2375_, v___x_2377_);
if (v___x_2378_ == 0)
{
v___y_2361_ = v_query_2373_;
goto v___jp_2360_;
}
else
{
return v___x_2378_;
}
}
else
{
v___y_2361_ = v_query_2373_;
goto v___jp_2360_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits___boxed(lean_object* v_limits_2385_, lean_object* v_target_2386_){
_start:
{
uint8_t v_res_2387_; lean_object* v_r_2388_; 
v_res_2387_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2385_, v_target_2386_);
lean_dec(v_target_2386_);
lean_dec_ref(v_limits_2385_);
v_r_2388_ = lean_box(v_res_2387_);
return v_r_2388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(lean_object* v___x_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v___x_2394_; 
v___x_2394_ = l_Std_Http_URI_Parser_parseRequestTarget(v___x_2392_, v___y_2393_);
if (lean_ptr_tag(v___x_2394_) == 0)
{
lean_object* v_pos_2395_; lean_object* v_array_2396_; lean_object* v_idx_2397_; lean_object* v___x_2398_; uint8_t v___x_2399_; 
v_pos_2395_ = lean_ctor_get(v___x_2394_, 0);
v_array_2396_ = lean_ctor_get(v_pos_2395_, 0);
v_idx_2397_ = lean_ctor_get(v_pos_2395_, 1);
v___x_2398_ = lean_byte_array_size(v_array_2396_);
v___x_2399_ = lean_nat_dec_lt(v_idx_2397_, v___x_2398_);
if (v___x_2399_ == 0)
{
return v___x_2394_;
}
else
{
lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2407_; 
lean_inc(v_pos_2395_);
v_isSharedCheck_2407_ = !lean_is_exclusive(v___x_2394_);
if (v_isSharedCheck_2407_ == 0)
{
lean_object* v_unused_2408_; lean_object* v_unused_2409_; 
v_unused_2408_ = lean_ctor_get(v___x_2394_, 1);
lean_dec(v_unused_2408_);
v_unused_2409_ = lean_ctor_get(v___x_2394_, 0);
lean_dec(v_unused_2409_);
v___x_2401_ = v___x_2394_;
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
else
{
lean_dec(v___x_2394_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2403_; lean_object* v___x_2405_; 
v___x_2403_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1));
if (v_isShared_2402_ == 0)
{
lean_ctor_set_tag(v___x_2401_, 1);
lean_ctor_set(v___x_2401_, 1, v___x_2403_);
v___x_2405_ = v___x_2401_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v_pos_2395_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2403_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
}
}
else
{
return v___x_2394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed(lean_object* v___x_2410_, lean_object* v___y_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(v___x_2410_, v___y_2411_);
lean_dec_ref(v___x_2410_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(lean_object* v_limits_2413_, lean_object* v_a_2414_){
_start:
{
lean_object* v_target_2416_; lean_object* v___y_2417_; lean_object* v___x_2454_; 
v___x_2454_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_2413_, v_a_2414_);
if (lean_ptr_tag(v___x_2454_) == 0)
{
lean_object* v_pos_2455_; lean_object* v_res_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2507_; 
v_pos_2455_ = lean_ctor_get(v___x_2454_, 0);
v_res_2456_ = lean_ctor_get(v___x_2454_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2458_ = v___x_2454_;
v_isShared_2459_ = v_isSharedCheck_2507_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_res_2456_);
lean_inc(v_pos_2455_);
lean_dec(v___x_2454_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2507_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v_array_2460_; lean_object* v_idx_2461_; lean_object* v___x_2462_; uint8_t v___x_2463_; 
v_array_2460_ = lean_ctor_get(v_pos_2455_, 0);
v_idx_2461_ = lean_ctor_get(v_pos_2455_, 1);
v___x_2462_ = lean_byte_array_size(v_array_2460_);
v___x_2463_ = lean_nat_dec_lt(v_idx_2461_, v___x_2462_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v___x_2466_; 
lean_dec(v_res_2456_);
v___x_2464_ = lean_box(0);
if (v_isShared_2459_ == 0)
{
lean_ctor_set_tag(v___x_2458_, 1);
lean_ctor_set(v___x_2458_, 1, v___x_2464_);
v___x_2466_ = v___x_2458_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_pos_2455_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v___x_2464_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
else
{
uint8_t v___x_2468_; uint8_t v_got_2469_; uint8_t v___x_2470_; 
v___x_2468_ = 32;
v_got_2469_ = lean_byte_array_fget(v_array_2460_, v_idx_2461_);
v___x_2470_ = lean_uint8_dec_eq(v_got_2469_, v___x_2468_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2471_; lean_object* v___x_2473_; 
lean_dec(v_res_2456_);
v___x_2471_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2459_ == 0)
{
lean_ctor_set_tag(v___x_2458_, 1);
lean_ctor_set(v___x_2458_, 1, v___x_2471_);
v___x_2473_ = v___x_2458_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_pos_2455_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2471_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
else
{
lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2504_; 
lean_inc(v_idx_2461_);
lean_inc_ref(v_array_2460_);
v_isSharedCheck_2504_ = !lean_is_exclusive(v_pos_2455_);
if (v_isSharedCheck_2504_ == 0)
{
lean_object* v_unused_2505_; lean_object* v_unused_2506_; 
v_unused_2505_ = lean_ctor_get(v_pos_2455_, 1);
lean_dec(v_unused_2505_);
v_unused_2506_ = lean_ctor_get(v_pos_2455_, 0);
lean_dec(v_unused_2506_);
v___x_2476_ = v_pos_2455_;
v_isShared_2477_ = v_isSharedCheck_2504_;
goto v_resetjp_2475_;
}
else
{
lean_dec(v_pos_2455_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2504_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v_byteArray_2478_; lean_object* v_start_2479_; lean_object* v_stop_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2484_; 
v_byteArray_2478_ = lean_ctor_get(v_res_2456_, 0);
v_start_2479_ = lean_ctor_get(v_res_2456_, 1);
v_stop_2480_ = lean_ctor_get(v_res_2456_, 2);
v___x_2481_ = lean_unsigned_to_nat(1u);
v___x_2482_ = lean_nat_add(v_idx_2461_, v___x_2481_);
lean_dec(v_idx_2461_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v___x_2482_);
v___x_2484_ = v___x_2476_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v_array_2460_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v___x_2482_);
v___x_2484_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
lean_object* v___x_2485_; 
lean_inc(v_stop_2480_);
v___x_2485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_byteArray_2478_, v_start_2479_, v_stop_2480_);
if (!lean_is_scalar(v___x_2485_))
{
lean_object* v_val_2502_; 
lean_del_object(v___x_2458_);
lean_dec(v_res_2456_);
v_val_2502_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_val_2502_);
lean_dec_ref_known(v___x_2485_, 1);
v_target_2416_ = v_val_2502_;
v___y_2417_ = v___x_2484_;
goto v___jp_2415_;
}
else
{
lean_object* v___x_2486_; lean_object* v___f_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2486_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2413_);
v___f_2487_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2487_, 0, v___x_2486_);
v___x_2488_ = l_ByteSlice_toByteArray(v_res_2456_);
lean_dec(v_res_2456_);
v___x_2489_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_2487_, v___x_2488_);
if (lean_ptr_tag(v___x_2489_) == 0)
{
lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2500_; 
v_a_2490_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2492_ = v___x_2489_;
v_isShared_2493_ = v_isSharedCheck_2500_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v___x_2489_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2500_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2495_; 
if (v_isShared_2493_ == 0)
{
lean_ctor_set_tag(v___x_2492_, 1);
v___x_2495_ = v___x_2492_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_a_2490_);
v___x_2495_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
lean_object* v___x_2497_; 
if (v_isShared_2459_ == 0)
{
lean_ctor_set_tag(v___x_2458_, 1);
lean_ctor_set(v___x_2458_, 1, v___x_2495_);
lean_ctor_set(v___x_2458_, 0, v___x_2484_);
v___x_2497_ = v___x_2458_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___x_2484_);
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
}
else
{
lean_object* v_a_2501_; 
lean_del_object(v___x_2458_);
v_a_2501_ = lean_ctor_get(v___x_2489_, 0);
lean_inc(v_a_2501_);
lean_dec_ref_known(v___x_2489_, 1);
v_target_2416_ = v_a_2501_;
v___y_2417_ = v___x_2484_;
goto v___jp_2415_;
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
lean_object* v_pos_2508_; lean_object* v_err_2509_; lean_object* v___x_2511_; uint8_t v_isShared_2512_; uint8_t v_isSharedCheck_2516_; 
v_pos_2508_ = lean_ctor_get(v___x_2454_, 0);
v_err_2509_ = lean_ctor_get(v___x_2454_, 1);
v_isSharedCheck_2516_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2516_ == 0)
{
v___x_2511_ = v___x_2454_;
v_isShared_2512_ = v_isSharedCheck_2516_;
goto v_resetjp_2510_;
}
else
{
lean_inc(v_err_2509_);
lean_inc(v_pos_2508_);
lean_dec(v___x_2454_);
v___x_2511_ = lean_box(0);
v_isShared_2512_ = v_isSharedCheck_2516_;
goto v_resetjp_2510_;
}
v_resetjp_2510_:
{
lean_object* v___x_2514_; 
if (v_isShared_2512_ == 0)
{
v___x_2514_ = v___x_2511_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v_pos_2508_);
lean_ctor_set(v_reuseFailAlloc_2515_, 1, v_err_2509_);
v___x_2514_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
return v___x_2514_;
}
}
}
v___jp_2415_:
{
uint8_t v___x_2418_; 
v___x_2418_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2413_, v_target_2416_);
if (v___x_2418_ == 0)
{
lean_object* v___x_2419_; 
v___x_2419_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v___y_2417_);
if (lean_ptr_tag(v___x_2419_) == 0)
{
lean_object* v_pos_2420_; lean_object* v_res_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v_pos_2420_ = lean_ctor_get(v___x_2419_, 0);
lean_inc(v_pos_2420_);
v_res_2421_ = lean_ctor_get(v___x_2419_, 1);
lean_inc(v_res_2421_);
lean_dec_ref_known(v___x_2419_, 2);
v___x_2422_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2423_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2422_, v_pos_2420_);
if (lean_ptr_tag(v___x_2423_) == 0)
{
lean_object* v_pos_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2432_; 
v_pos_2424_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2432_ == 0)
{
lean_object* v_unused_2433_; 
v_unused_2433_ = lean_ctor_get(v___x_2423_, 1);
lean_dec(v_unused_2433_);
v___x_2426_ = v___x_2423_;
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_pos_2424_);
lean_dec(v___x_2423_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2428_; lean_object* v___x_2430_; 
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v_target_2416_);
lean_ctor_set(v___x_2428_, 1, v_res_2421_);
if (v_isShared_2427_ == 0)
{
lean_ctor_set(v___x_2426_, 1, v___x_2428_);
v___x_2430_ = v___x_2426_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_pos_2424_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v___x_2428_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
}
else
{
lean_object* v_pos_2434_; lean_object* v_err_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2442_; 
lean_dec(v_res_2421_);
lean_dec(v_target_2416_);
v_pos_2434_ = lean_ctor_get(v___x_2423_, 0);
v_err_2435_ = lean_ctor_get(v___x_2423_, 1);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2437_ = v___x_2423_;
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_err_2435_);
lean_inc(v_pos_2434_);
lean_dec(v___x_2423_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v___x_2440_; 
if (v_isShared_2438_ == 0)
{
v___x_2440_ = v___x_2437_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_pos_2434_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v_err_2435_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
return v___x_2440_;
}
}
}
}
else
{
lean_object* v_pos_2443_; lean_object* v_err_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2451_; 
lean_dec(v_target_2416_);
v_pos_2443_ = lean_ctor_get(v___x_2419_, 0);
v_err_2444_ = lean_ctor_get(v___x_2419_, 1);
v_isSharedCheck_2451_ = !lean_is_exclusive(v___x_2419_);
if (v_isSharedCheck_2451_ == 0)
{
v___x_2446_ = v___x_2419_;
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_err_2444_);
lean_inc(v_pos_2443_);
lean_dec(v___x_2419_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2449_; 
if (v_isShared_2447_ == 0)
{
v___x_2449_ = v___x_2446_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_pos_2443_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_err_2444_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
else
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
lean_dec(v_target_2416_);
v___x_2452_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_2453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2453_, 0, v___y_2417_);
lean_ctor_set(v___x_2453_, 1, v___x_2452_);
return v___x_2453_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object* v_limits_2517_, lean_object* v_a_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2517_, v_a_2518_);
lean_dec_ref(v_limits_2517_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object* v_limits_2520_, lean_object* v_a_2521_){
_start:
{
lean_object* v___x_2522_; 
v___x_2522_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_2520_, v_a_2521_);
if (lean_ptr_tag(v___x_2522_) == 0)
{
lean_object* v_pos_2523_; lean_object* v___x_2524_; 
v_pos_2523_ = lean_ctor_get(v___x_2522_, 0);
lean_inc(v_pos_2523_);
lean_dec_ref_known(v___x_2522_, 2);
v___x_2524_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_2520_, v_pos_2523_);
if (lean_ptr_tag(v___x_2524_) == 0)
{
lean_object* v_pos_2525_; lean_object* v_res_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2587_; 
v_pos_2525_ = lean_ctor_get(v___x_2524_, 0);
v_res_2526_ = lean_ctor_get(v___x_2524_, 1);
v_isSharedCheck_2587_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2587_ == 0)
{
v___x_2528_ = v___x_2524_;
v_isShared_2529_ = v_isSharedCheck_2587_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_res_2526_);
lean_inc(v_pos_2525_);
lean_dec(v___x_2524_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2587_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v_array_2530_; lean_object* v_idx_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v_array_2530_ = lean_ctor_get(v_pos_2525_, 0);
v_idx_2531_ = lean_ctor_get(v_pos_2525_, 1);
v___x_2532_ = lean_byte_array_size(v_array_2530_);
v___x_2533_ = lean_nat_dec_lt(v_idx_2531_, v___x_2532_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2536_; 
lean_dec(v_res_2526_);
v___x_2534_ = lean_box(0);
if (v_isShared_2529_ == 0)
{
lean_ctor_set_tag(v___x_2528_, 1);
lean_ctor_set(v___x_2528_, 1, v___x_2534_);
v___x_2536_ = v___x_2528_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_pos_2525_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v___x_2534_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
else
{
uint8_t v___x_2538_; uint8_t v_got_2539_; uint8_t v___x_2540_; 
v___x_2538_ = 32;
v_got_2539_ = lean_byte_array_fget(v_array_2530_, v_idx_2531_);
v___x_2540_ = lean_uint8_dec_eq(v_got_2539_, v___x_2538_);
if (v___x_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2543_; 
lean_dec(v_res_2526_);
v___x_2541_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2529_ == 0)
{
lean_ctor_set_tag(v___x_2528_, 1);
lean_ctor_set(v___x_2528_, 1, v___x_2541_);
v___x_2543_ = v___x_2528_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v_pos_2525_);
lean_ctor_set(v_reuseFailAlloc_2544_, 1, v___x_2541_);
v___x_2543_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
return v___x_2543_;
}
}
else
{
lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2584_; 
lean_inc(v_idx_2531_);
lean_inc_ref(v_array_2530_);
lean_del_object(v___x_2528_);
v_isSharedCheck_2584_ = !lean_is_exclusive(v_pos_2525_);
if (v_isSharedCheck_2584_ == 0)
{
lean_object* v_unused_2585_; lean_object* v_unused_2586_; 
v_unused_2585_ = lean_ctor_get(v_pos_2525_, 1);
lean_dec(v_unused_2585_);
v_unused_2586_ = lean_ctor_get(v_pos_2525_, 0);
lean_dec(v_unused_2586_);
v___x_2546_ = v_pos_2525_;
v_isShared_2547_ = v_isSharedCheck_2584_;
goto v_resetjp_2545_;
}
else
{
lean_dec(v_pos_2525_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2584_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2551_; 
v___x_2548_ = lean_unsigned_to_nat(1u);
v___x_2549_ = lean_nat_add(v_idx_2531_, v___x_2548_);
lean_dec(v_idx_2531_);
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 1, v___x_2549_);
v___x_2551_ = v___x_2546_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_array_2530_);
lean_ctor_set(v_reuseFailAlloc_2583_, 1, v___x_2549_);
v___x_2551_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
lean_object* v___x_2552_; 
v___x_2552_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2520_, v___x_2551_);
if (lean_ptr_tag(v___x_2552_) == 0)
{
if (lean_obj_tag(v_res_2526_) == 1)
{
lean_object* v_pos_2553_; lean_object* v_res_2554_; lean_object* v___x_2556_; uint8_t v_isShared_2557_; uint8_t v_isSharedCheck_2563_; 
v_pos_2553_ = lean_ctor_get(v___x_2552_, 0);
v_res_2554_ = lean_ctor_get(v___x_2552_, 1);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2556_ = v___x_2552_;
v_isShared_2557_ = v_isSharedCheck_2563_;
goto v_resetjp_2555_;
}
else
{
lean_inc(v_res_2554_);
lean_inc(v_pos_2553_);
lean_dec(v___x_2552_);
v___x_2556_ = lean_box(0);
v_isShared_2557_ = v_isSharedCheck_2563_;
goto v_resetjp_2555_;
}
v_resetjp_2555_:
{
lean_object* v_val_2558_; lean_object* v___x_2559_; lean_object* v___x_2561_; 
v_val_2558_ = lean_ctor_get(v_res_2526_, 0);
lean_inc(v_val_2558_);
lean_dec_ref_known(v_res_2526_, 1);
v___x_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2559_, 0, v_val_2558_);
lean_ctor_set(v___x_2559_, 1, v_res_2554_);
if (v_isShared_2557_ == 0)
{
lean_ctor_set(v___x_2556_, 1, v___x_2559_);
v___x_2561_ = v___x_2556_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v_pos_2553_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
}
else
{
lean_object* v_pos_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2572_; 
lean_dec(v_res_2526_);
v_pos_2564_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2572_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2572_ == 0)
{
lean_object* v_unused_2573_; 
v_unused_2573_ = lean_ctor_get(v___x_2552_, 1);
lean_dec(v_unused_2573_);
v___x_2566_ = v___x_2552_;
v_isShared_2567_ = v_isSharedCheck_2572_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_pos_2564_);
lean_dec(v___x_2552_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2572_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2568_; lean_object* v___x_2570_; 
v___x_2568_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
if (v_isShared_2567_ == 0)
{
lean_ctor_set_tag(v___x_2566_, 1);
lean_ctor_set(v___x_2566_, 1, v___x_2568_);
v___x_2570_ = v___x_2566_;
goto v_reusejp_2569_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v_pos_2564_);
lean_ctor_set(v_reuseFailAlloc_2571_, 1, v___x_2568_);
v___x_2570_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2569_;
}
v_reusejp_2569_:
{
return v___x_2570_;
}
}
}
}
else
{
lean_object* v_pos_2574_; lean_object* v_err_2575_; lean_object* v___x_2577_; uint8_t v_isShared_2578_; uint8_t v_isSharedCheck_2582_; 
lean_dec(v_res_2526_);
v_pos_2574_ = lean_ctor_get(v___x_2552_, 0);
v_err_2575_ = lean_ctor_get(v___x_2552_, 1);
v_isSharedCheck_2582_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2577_ = v___x_2552_;
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
else
{
lean_inc(v_err_2575_);
lean_inc(v_pos_2574_);
lean_dec(v___x_2552_);
v___x_2577_ = lean_box(0);
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
v_resetjp_2576_:
{
lean_object* v___x_2580_; 
if (v_isShared_2578_ == 0)
{
v___x_2580_ = v___x_2577_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_pos_2574_);
lean_ctor_set(v_reuseFailAlloc_2581_, 1, v_err_2575_);
v___x_2580_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
return v___x_2580_;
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
lean_object* v_pos_2588_; lean_object* v_err_2589_; lean_object* v___x_2591_; uint8_t v_isShared_2592_; uint8_t v_isSharedCheck_2596_; 
v_pos_2588_ = lean_ctor_get(v___x_2524_, 0);
v_err_2589_ = lean_ctor_get(v___x_2524_, 1);
v_isSharedCheck_2596_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2591_ = v___x_2524_;
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
else
{
lean_inc(v_err_2589_);
lean_inc(v_pos_2588_);
lean_dec(v___x_2524_);
v___x_2591_ = lean_box(0);
v_isShared_2592_ = v_isSharedCheck_2596_;
goto v_resetjp_2590_;
}
v_resetjp_2590_:
{
lean_object* v___x_2594_; 
if (v_isShared_2592_ == 0)
{
v___x_2594_ = v___x_2591_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v_pos_2588_);
lean_ctor_set(v_reuseFailAlloc_2595_, 1, v_err_2589_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
}
}
else
{
lean_object* v_pos_2597_; lean_object* v_err_2598_; lean_object* v___x_2600_; uint8_t v_isShared_2601_; uint8_t v_isSharedCheck_2605_; 
v_pos_2597_ = lean_ctor_get(v___x_2522_, 0);
v_err_2598_ = lean_ctor_get(v___x_2522_, 1);
v_isSharedCheck_2605_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2600_ = v___x_2522_;
v_isShared_2601_ = v_isSharedCheck_2605_;
goto v_resetjp_2599_;
}
else
{
lean_inc(v_err_2598_);
lean_inc(v_pos_2597_);
lean_dec(v___x_2522_);
v___x_2600_ = lean_box(0);
v_isShared_2601_ = v_isSharedCheck_2605_;
goto v_resetjp_2599_;
}
v_resetjp_2599_:
{
lean_object* v___x_2603_; 
if (v_isShared_2601_ == 0)
{
v___x_2603_ = v___x_2600_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v_pos_2597_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_err_2598_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object* v_limits_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2606_, v_a_2607_);
lean_dec_ref(v_limits_2606_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object* v_limits_2612_, lean_object* v_a_2613_){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2612_, v_a_2613_);
if (lean_ptr_tag(v___x_2614_) == 0)
{
lean_object* v_pos_2615_; lean_object* v_res_2616_; lean_object* v___x_2618_; uint8_t v_isShared_2619_; uint8_t v_isSharedCheck_2660_; 
v_pos_2615_ = lean_ctor_get(v___x_2614_, 0);
v_res_2616_ = lean_ctor_get(v___x_2614_, 1);
v_isSharedCheck_2660_ = !lean_is_exclusive(v___x_2614_);
if (v_isSharedCheck_2660_ == 0)
{
v___x_2618_ = v___x_2614_;
v_isShared_2619_ = v_isSharedCheck_2660_;
goto v_resetjp_2617_;
}
else
{
lean_inc(v_res_2616_);
lean_inc(v_pos_2615_);
lean_dec(v___x_2614_);
v___x_2618_ = lean_box(0);
v_isShared_2619_ = v_isSharedCheck_2660_;
goto v_resetjp_2617_;
}
v_resetjp_2617_:
{
lean_object* v_snd_2625_; lean_object* v_snd_2626_; lean_object* v_fst_2627_; lean_object* v_fst_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2658_; 
v_snd_2625_ = lean_ctor_get(v_res_2616_, 1);
lean_inc(v_snd_2625_);
v_snd_2626_ = lean_ctor_get(v_snd_2625_, 1);
lean_inc(v_snd_2626_);
v_fst_2627_ = lean_ctor_get(v_res_2616_, 0);
lean_inc(v_fst_2627_);
lean_dec(v_res_2616_);
v_fst_2628_ = lean_ctor_get(v_snd_2625_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_snd_2625_);
if (v_isSharedCheck_2658_ == 0)
{
lean_object* v_unused_2659_; 
v_unused_2659_ = lean_ctor_get(v_snd_2625_, 1);
lean_dec(v_unused_2659_);
v___x_2630_ = v_snd_2625_;
v_isShared_2631_ = v_isSharedCheck_2658_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_fst_2628_);
lean_dec(v_snd_2625_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2658_;
goto v_resetjp_2629_;
}
v___jp_2620_:
{
lean_object* v___x_2621_; lean_object* v___x_2623_; 
v___x_2621_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_2619_ == 0)
{
lean_ctor_set_tag(v___x_2618_, 1);
lean_ctor_set(v___x_2618_, 1, v___x_2621_);
v___x_2623_ = v___x_2618_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v_pos_2615_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v___x_2621_);
v___x_2623_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
return v___x_2623_;
}
}
v_resetjp_2629_:
{
lean_object* v_fst_2632_; lean_object* v_snd_2633_; lean_object* v___x_2635_; uint8_t v_isShared_2636_; uint8_t v_isSharedCheck_2657_; 
v_fst_2632_ = lean_ctor_get(v_snd_2626_, 0);
v_snd_2633_ = lean_ctor_get(v_snd_2626_, 1);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_snd_2626_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2635_ = v_snd_2626_;
v_isShared_2636_ = v_isSharedCheck_2657_;
goto v_resetjp_2634_;
}
else
{
lean_inc(v_snd_2633_);
lean_inc(v_fst_2632_);
lean_dec(v_snd_2626_);
v___x_2635_ = lean_box(0);
v_isShared_2636_ = v_isSharedCheck_2657_;
goto v_resetjp_2634_;
}
v_resetjp_2634_:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2637_ = lean_unsigned_to_nat(1u);
v___x_2638_ = lean_nat_dec_eq(v_fst_2632_, v___x_2637_);
lean_dec(v_fst_2632_);
if (v___x_2638_ == 0)
{
lean_del_object(v___x_2630_);
goto v___jp_2639_;
}
else
{
uint8_t v___x_2649_; 
v___x_2649_ = lean_nat_dec_le(v___x_2637_, v_snd_2633_);
if (v___x_2649_ == 0)
{
lean_del_object(v___x_2630_);
goto v___jp_2639_;
}
else
{
uint8_t v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; uint8_t v___x_2653_; lean_object* v___x_2655_; 
lean_del_object(v___x_2635_);
lean_dec(v_snd_2633_);
lean_del_object(v___x_2618_);
v___x_2650_ = 1;
v___x_2651_ = l_Std_Http_Headers_empty;
v___x_2652_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2652_, 0, v_fst_2628_);
lean_ctor_set(v___x_2652_, 1, v___x_2651_);
v___x_2653_ = lean_unbox(v_fst_2627_);
lean_dec(v_fst_2627_);
lean_ctor_set_uint8(v___x_2652_, sizeof(void*)*2, v___x_2653_);
lean_ctor_set_uint8(v___x_2652_, sizeof(void*)*2 + 1, v___x_2650_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 1, v___x_2652_);
lean_ctor_set(v___x_2630_, 0, v_pos_2615_);
v___x_2655_ = v___x_2630_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_pos_2615_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v___x_2652_);
v___x_2655_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
return v___x_2655_;
}
}
}
v___jp_2639_:
{
if (v___x_2638_ == 0)
{
lean_del_object(v___x_2635_);
lean_dec(v_snd_2633_);
lean_dec(v_fst_2628_);
lean_dec(v_fst_2627_);
goto v___jp_2620_;
}
else
{
lean_object* v___x_2640_; uint8_t v___x_2641_; 
v___x_2640_ = lean_unsigned_to_nat(0u);
v___x_2641_ = lean_nat_dec_eq(v_snd_2633_, v___x_2640_);
lean_dec(v_snd_2633_);
if (v___x_2641_ == 0)
{
lean_del_object(v___x_2635_);
lean_dec(v_fst_2628_);
lean_dec(v_fst_2627_);
goto v___jp_2620_;
}
else
{
uint8_t v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; lean_object* v___x_2647_; 
lean_del_object(v___x_2618_);
v___x_2642_ = 0;
v___x_2643_ = l_Std_Http_Headers_empty;
v___x_2644_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2644_, 0, v_fst_2628_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
v___x_2645_ = lean_unbox(v_fst_2627_);
lean_dec(v_fst_2627_);
lean_ctor_set_uint8(v___x_2644_, sizeof(void*)*2, v___x_2645_);
lean_ctor_set_uint8(v___x_2644_, sizeof(void*)*2 + 1, v___x_2642_);
if (v_isShared_2636_ == 0)
{
lean_ctor_set(v___x_2635_, 1, v___x_2644_);
lean_ctor_set(v___x_2635_, 0, v_pos_2615_);
v___x_2647_ = v___x_2635_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v_pos_2615_);
lean_ctor_set(v_reuseFailAlloc_2648_, 1, v___x_2644_);
v___x_2647_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
return v___x_2647_;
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
lean_object* v_pos_2661_; lean_object* v_err_2662_; lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2669_; 
v_pos_2661_ = lean_ctor_get(v___x_2614_, 0);
v_err_2662_ = lean_ctor_get(v___x_2614_, 1);
v_isSharedCheck_2669_ = !lean_is_exclusive(v___x_2614_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2664_ = v___x_2614_;
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
else
{
lean_inc(v_err_2662_);
lean_inc(v_pos_2661_);
lean_dec(v___x_2614_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2669_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v___x_2667_; 
if (v_isShared_2665_ == 0)
{
v___x_2667_ = v___x_2664_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_pos_2661_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_err_2662_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object* v_limits_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
v_res_2672_ = l_Std_Http_Protocol_H1_parseRequestLine(v_limits_2670_, v_a_2671_);
lean_dec_ref(v_limits_2670_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object* v_limits_2673_, lean_object* v_a_2674_){
_start:
{
lean_object* v___x_2675_; 
v___x_2675_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2673_, v_a_2674_);
if (lean_ptr_tag(v___x_2675_) == 0)
{
lean_object* v_res_2676_; lean_object* v_snd_2677_; lean_object* v_snd_2678_; lean_object* v_pos_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2711_; 
v_res_2676_ = lean_ctor_get(v___x_2675_, 1);
lean_inc(v_res_2676_);
v_snd_2677_ = lean_ctor_get(v_res_2676_, 1);
lean_inc(v_snd_2677_);
v_snd_2678_ = lean_ctor_get(v_snd_2677_, 1);
lean_inc(v_snd_2678_);
v_pos_2679_ = lean_ctor_get(v___x_2675_, 0);
v_isSharedCheck_2711_ = !lean_is_exclusive(v___x_2675_);
if (v_isSharedCheck_2711_ == 0)
{
lean_object* v_unused_2712_; 
v_unused_2712_ = lean_ctor_get(v___x_2675_, 1);
lean_dec(v_unused_2712_);
v___x_2681_ = v___x_2675_;
v_isShared_2682_ = v_isSharedCheck_2711_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_pos_2679_);
lean_dec(v___x_2675_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2711_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v_fst_2683_; lean_object* v_fst_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2709_; 
v_fst_2683_ = lean_ctor_get(v_res_2676_, 0);
lean_inc(v_fst_2683_);
lean_dec(v_res_2676_);
v_fst_2684_ = lean_ctor_get(v_snd_2677_, 0);
v_isSharedCheck_2709_ = !lean_is_exclusive(v_snd_2677_);
if (v_isSharedCheck_2709_ == 0)
{
lean_object* v_unused_2710_; 
v_unused_2710_ = lean_ctor_get(v_snd_2677_, 1);
lean_dec(v_unused_2710_);
v___x_2686_ = v_snd_2677_;
v_isShared_2687_ = v_isSharedCheck_2709_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_fst_2684_);
lean_dec(v_snd_2677_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2709_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v_fst_2688_; lean_object* v_snd_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2708_; 
v_fst_2688_ = lean_ctor_get(v_snd_2678_, 0);
v_snd_2689_ = lean_ctor_get(v_snd_2678_, 1);
v_isSharedCheck_2708_ = !lean_is_exclusive(v_snd_2678_);
if (v_isSharedCheck_2708_ == 0)
{
v___x_2691_ = v_snd_2678_;
v_isShared_2692_ = v_isSharedCheck_2708_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_snd_2689_);
lean_inc(v_fst_2688_);
lean_dec(v_snd_2678_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2708_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v___y_2694_; lean_object* v___x_2705_; uint8_t v___x_2706_; 
v___x_2705_ = lean_unsigned_to_nat(1u);
v___x_2706_ = lean_nat_dec_eq(v_fst_2688_, v___x_2705_);
if (v___x_2706_ == 0)
{
v___y_2694_ = v_snd_2689_;
goto v___jp_2693_;
}
else
{
uint8_t v___x_2707_; 
v___x_2707_ = lean_nat_dec_le(v_snd_2689_, v___x_2705_);
if (v___x_2707_ == 0)
{
lean_dec(v_snd_2689_);
v___y_2694_ = v___x_2705_;
goto v___jp_2693_;
}
else
{
v___y_2694_ = v_snd_2689_;
goto v___jp_2693_;
}
}
v___jp_2693_:
{
lean_object* v___x_2695_; lean_object* v___x_2697_; 
v___x_2695_ = l_Std_Http_Version_ofNumber_x3f(v_fst_2688_, v___y_2694_);
lean_dec(v___y_2694_);
lean_dec(v_fst_2688_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 1, v___x_2695_);
lean_ctor_set(v___x_2691_, 0, v_fst_2684_);
v___x_2697_ = v___x_2691_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_fst_2684_);
lean_ctor_set(v_reuseFailAlloc_2704_, 1, v___x_2695_);
v___x_2697_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
lean_object* v___x_2699_; 
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 1, v___x_2697_);
lean_ctor_set(v___x_2686_, 0, v_fst_2683_);
v___x_2699_ = v___x_2686_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v_fst_2683_);
lean_ctor_set(v_reuseFailAlloc_2703_, 1, v___x_2697_);
v___x_2699_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
lean_object* v___x_2701_; 
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 1, v___x_2699_);
v___x_2701_ = v___x_2681_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_pos_2679_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v___x_2699_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
return v___x_2701_;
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
lean_object* v_pos_2713_; lean_object* v_err_2714_; lean_object* v___x_2716_; uint8_t v_isShared_2717_; uint8_t v_isSharedCheck_2721_; 
v_pos_2713_ = lean_ctor_get(v___x_2675_, 0);
v_err_2714_ = lean_ctor_get(v___x_2675_, 1);
v_isSharedCheck_2721_ = !lean_is_exclusive(v___x_2675_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2716_ = v___x_2675_;
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
else
{
lean_inc(v_err_2714_);
lean_inc(v_pos_2713_);
lean_dec(v___x_2675_);
v___x_2716_ = lean_box(0);
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
v_resetjp_2715_:
{
lean_object* v___x_2719_; 
if (v_isShared_2717_ == 0)
{
v___x_2719_ = v___x_2716_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_pos_2713_);
lean_ctor_set(v_reuseFailAlloc_2720_, 1, v_err_2714_);
v___x_2719_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
return v___x_2719_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object* v_limits_2722_, lean_object* v_a_2723_){
_start:
{
lean_object* v_res_2724_; 
v_res_2724_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_limits_2722_, v_a_2723_);
lean_dec_ref(v_limits_2722_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object* v_limits_2728_, lean_object* v_value_2729_, lean_object* v_a_2730_){
_start:
{
lean_object* v_pos_2732_; lean_object* v_pos_2736_; 
if (lean_obj_tag(v_value_2729_) == 1)
{
lean_object* v_val_2739_; lean_object* v_maxHeaderValueLength_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
v_val_2739_ = lean_ctor_get(v_value_2729_, 0);
v_maxHeaderValueLength_2740_ = lean_ctor_get(v_limits_2728_, 9);
v___x_2741_ = l_ByteSlice_size(v_val_2739_);
v___x_2742_ = lean_nat_dec_eq(v___x_2741_, v_maxHeaderValueLength_2740_);
lean_dec(v___x_2741_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = lean_box(0);
v___x_2744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2744_, 0, v_a_2730_);
lean_ctor_set(v___x_2744_, 1, v___x_2743_);
return v___x_2744_;
}
else
{
lean_object* v_array_2745_; lean_object* v_idx_2746_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
v_array_2745_ = lean_ctor_get(v_a_2730_, 0);
v_idx_2746_ = lean_ctor_get(v_a_2730_, 1);
v___x_2747_ = lean_byte_array_size(v_array_2745_);
v___x_2748_ = lean_nat_dec_lt(v_idx_2746_, v___x_2747_);
if (v___x_2748_ == 0)
{
v_pos_2736_ = v_a_2730_;
goto v___jp_2735_;
}
else
{
uint8_t v___x_2749_; uint32_t v___x_2750_; uint32_t v___x_2758_; uint8_t v___x_2759_; 
v___x_2749_ = lean_byte_array_fget(v_array_2745_, v_idx_2746_);
v___x_2750_ = lean_uint8_to_uint32(v___x_2749_);
v___x_2758_ = 33;
v___x_2759_ = lean_uint32_dec_le(v___x_2758_, v___x_2750_);
if (v___x_2759_ == 0)
{
goto v___jp_2751_;
}
else
{
uint32_t v___x_2760_; uint8_t v___x_2761_; 
v___x_2760_ = 126;
v___x_2761_ = lean_uint32_dec_le(v___x_2750_, v___x_2760_);
if (v___x_2761_ == 0)
{
goto v___jp_2751_;
}
else
{
v_pos_2732_ = v_a_2730_;
goto v___jp_2731_;
}
}
v___jp_2751_:
{
uint32_t v___x_2752_; uint8_t v___x_2753_; 
v___x_2752_ = 128;
v___x_2753_ = lean_uint32_dec_le(v___x_2752_, v___x_2750_);
if (v___x_2753_ == 0)
{
uint32_t v___x_2754_; uint8_t v___x_2755_; 
v___x_2754_ = 32;
v___x_2755_ = lean_uint32_dec_eq(v___x_2750_, v___x_2754_);
if (v___x_2755_ == 0)
{
uint32_t v___x_2756_; uint8_t v___x_2757_; 
v___x_2756_ = 9;
v___x_2757_ = lean_uint32_dec_eq(v___x_2750_, v___x_2756_);
if (v___x_2757_ == 0)
{
v_pos_2736_ = v_a_2730_;
goto v___jp_2735_;
}
else
{
v_pos_2732_ = v_a_2730_;
goto v___jp_2731_;
}
}
else
{
v_pos_2732_ = v_a_2730_;
goto v___jp_2731_;
}
}
else
{
v_pos_2732_ = v_a_2730_;
goto v___jp_2731_;
}
}
}
}
}
else
{
lean_object* v___x_2762_; lean_object* v___x_2763_; 
v___x_2762_ = lean_box(0);
v___x_2763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2763_, 0, v_a_2730_);
lean_ctor_set(v___x_2763_, 1, v___x_2762_);
return v___x_2763_;
}
v___jp_2731_:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2733_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1));
v___x_2734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2734_, 0, v_pos_2732_);
lean_ctor_set(v___x_2734_, 1, v___x_2733_);
return v___x_2734_;
}
v___jp_2735_:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = lean_box(0);
v___x_2738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2738_, 0, v_pos_2736_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
return v___x_2738_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object* v_limits_2764_, lean_object* v_value_2765_, lean_object* v_a_2766_){
_start:
{
lean_object* v_res_2767_; 
v_res_2767_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2764_, v_value_2765_, v_a_2766_);
lean_dec(v_value_2765_);
lean_dec_ref(v_limits_2764_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object* v_a_2768_, lean_object* v_start_2769_, lean_object* v_j_2770_){
_start:
{
uint8_t v___x_2771_; 
v___x_2771_ = lean_nat_dec_lt(v_start_2769_, v_j_2770_);
if (v___x_2771_ == 0)
{
return v_j_2770_;
}
else
{
lean_object* v___x_2772_; uint8_t v___x_2773_; 
v___x_2772_ = lean_byte_array_size(v_a_2768_);
v___x_2773_ = lean_nat_dec_le(v_j_2770_, v___x_2772_);
if (v___x_2773_ == 0)
{
return v_j_2770_;
}
else
{
lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; uint32_t v___x_2777_; uint32_t v___x_2778_; uint8_t v___x_2779_; 
v___x_2774_ = lean_unsigned_to_nat(1u);
v___x_2775_ = lean_nat_sub(v_j_2770_, v___x_2774_);
v___x_2776_ = lean_byte_array_fget(v_a_2768_, v___x_2775_);
v___x_2777_ = lean_uint8_to_uint32(v___x_2776_);
v___x_2778_ = 32;
v___x_2779_ = lean_uint32_dec_eq(v___x_2777_, v___x_2778_);
if (v___x_2779_ == 0)
{
uint32_t v___x_2780_; uint8_t v___x_2781_; 
v___x_2780_ = 9;
v___x_2781_ = lean_uint32_dec_eq(v___x_2777_, v___x_2780_);
if (v___x_2781_ == 0)
{
uint32_t v___x_2782_; uint8_t v___x_2783_; 
v___x_2782_ = 13;
v___x_2783_ = lean_uint32_dec_eq(v___x_2777_, v___x_2782_);
if (v___x_2783_ == 0)
{
uint32_t v___x_2784_; uint8_t v___x_2785_; 
v___x_2784_ = 10;
v___x_2785_ = lean_uint32_dec_eq(v___x_2777_, v___x_2784_);
if (v___x_2785_ == 0)
{
lean_dec(v___x_2775_);
return v_j_2770_;
}
else
{
lean_dec(v_j_2770_);
v_j_2770_ = v___x_2775_;
goto _start;
}
}
else
{
lean_dec(v_j_2770_);
v_j_2770_ = v___x_2775_;
goto _start;
}
}
else
{
lean_dec(v_j_2770_);
v_j_2770_ = v___x_2775_;
goto _start;
}
}
else
{
lean_dec(v_j_2770_);
v_j_2770_ = v___x_2775_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object* v_a_2790_, lean_object* v_start_2791_, lean_object* v_j_2792_){
_start:
{
lean_object* v_res_2793_; 
v_res_2793_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_2790_, v_start_2791_, v_j_2792_);
lean_dec(v_start_2791_);
lean_dec_ref(v_a_2790_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object* v_limits_2804_, lean_object* v_mk_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v_pos_2808_; lean_object* v_pos_2812_; lean_object* v_pos_2816_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v_pos_2822_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v_lower_2911_; lean_object* v_upper_2912_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v_array_2967_; lean_object* v_idx_2968_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v_array_3024_; lean_object* v_idx_3025_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; uint32_t v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3055_; uint32_t v___y_3056_; lean_object* v___y_3057_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v_lower_3071_; lean_object* v_upper_3072_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3140_; lean_object* v___y_3141_; lean_object* v___y_3142_; lean_object* v___y_3143_; lean_object* v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v_pos_3172_; lean_object* v_pos_3183_; lean_object* v_array_3205_; lean_object* v_idx_3206_; lean_object* v___x_3207_; uint8_t v___x_3208_; 
v_array_3205_ = lean_ctor_get(v_a_2806_, 0);
v_idx_3206_ = lean_ctor_get(v_a_2806_, 1);
v___x_3207_ = lean_byte_array_size(v_array_3205_);
v___x_3208_ = lean_nat_dec_lt(v_idx_3206_, v___x_3207_);
if (v___x_3208_ == 0)
{
v_pos_3172_ = v_a_2806_;
goto v___jp_3171_;
}
else
{
uint8_t v___x_3209_; uint8_t v___x_3210_; uint8_t v___x_3211_; 
v___x_3209_ = lean_byte_array_fget(v_array_3205_, v_idx_3206_);
v___x_3210_ = 13;
v___x_3211_ = lean_uint8_dec_eq(v___x_3209_, v___x_3210_);
if (v___x_3211_ == 0)
{
uint8_t v___x_3212_; uint8_t v___x_3213_; 
v___x_3212_ = 10;
v___x_3213_ = lean_uint8_dec_eq(v___x_3209_, v___x_3212_);
if (v___x_3213_ == 0)
{
v_pos_3172_ = v_a_2806_;
goto v___jp_3171_;
}
else
{
lean_dec_ref(v_mk_2805_);
v_pos_3183_ = v_a_2806_;
goto v___jp_3182_;
}
}
else
{
lean_dec_ref(v_mk_2805_);
v_pos_3183_ = v_a_2806_;
goto v___jp_3182_;
}
}
v___jp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2809_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_2810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2810_, 0, v_pos_2808_);
lean_ctor_set(v___x_2810_, 1, v___x_2809_);
return v___x_2810_;
}
v___jp_2811_:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2813_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2814_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2814_, 0, v_pos_2812_);
lean_ctor_set(v___x_2814_, 1, v___x_2813_);
return v___x_2814_;
}
v___jp_2815_:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2818_, 0, v_pos_2816_);
lean_ctor_set(v___x_2818_, 1, v___x_2817_);
return v___x_2818_;
}
v___jp_2819_:
{
lean_object* v___x_2823_; lean_object* v___x_2824_; 
lean_inc_ref(v___y_2821_);
v___x_2823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2823_, 0, v___y_2821_);
v___x_2824_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2804_, v___x_2823_, v_pos_2822_);
lean_dec_ref_known(v___x_2823_, 1);
if (lean_ptr_tag(v___x_2824_) == 0)
{
lean_object* v_pos_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; 
v_pos_2825_ = lean_ctor_get(v___x_2824_, 0);
lean_inc(v_pos_2825_);
lean_dec_ref_known(v___x_2824_, 2);
v___x_2826_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2827_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2826_, v_pos_2825_);
if (lean_ptr_tag(v___x_2827_) == 0)
{
lean_object* v_pos_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2845_; 
v_pos_2828_ = lean_ctor_get(v___x_2827_, 0);
v_isSharedCheck_2845_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2845_ == 0)
{
lean_object* v_unused_2846_; 
v_unused_2846_ = lean_ctor_get(v___x_2827_, 1);
lean_dec(v_unused_2846_);
v___x_2830_ = v___x_2827_;
v_isShared_2831_ = v_isSharedCheck_2845_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_pos_2828_);
lean_dec(v___x_2827_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2845_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
lean_object* v_byteArray_2832_; lean_object* v_start_2833_; lean_object* v_stop_2834_; lean_object* v_start_2835_; lean_object* v_stop_2836_; lean_object* v___x_2837_; 
v_byteArray_2832_ = lean_ctor_get(v___y_2820_, 0);
lean_inc_ref(v_byteArray_2832_);
v_start_2833_ = lean_ctor_get(v___y_2820_, 1);
lean_inc(v_start_2833_);
v_stop_2834_ = lean_ctor_get(v___y_2820_, 2);
lean_inc(v_stop_2834_);
lean_dec_ref(v___y_2820_);
v_start_2835_ = lean_ctor_get(v___y_2821_, 1);
lean_inc(v_start_2835_);
v_stop_2836_ = lean_ctor_get(v___y_2821_, 2);
lean_inc(v_stop_2836_);
lean_dec_ref(v___y_2821_);
v___x_2837_ = lean_apply_5(v_mk_2805_, v_byteArray_2832_, v_start_2833_, v_stop_2834_, v_start_2835_, v_stop_2836_);
if (!lean_is_scalar(v___x_2837_))
{
lean_object* v___x_2843_; 
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 1, v___x_2837_);
v___x_2843_ = v___x_2830_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_pos_2828_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v___x_2837_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
else
{
lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2838_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_2831_ == 0)
{
lean_ctor_set_tag(v___x_2830_, 1);
lean_ctor_set(v___x_2830_, 1, v___x_2838_);
v___x_2840_ = v___x_2830_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_pos_2828_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v___x_2838_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
}
else
{
lean_object* v_pos_2847_; lean_object* v_err_2848_; lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_2855_; 
lean_dec_ref(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec_ref(v_mk_2805_);
v_pos_2847_ = lean_ctor_get(v___x_2827_, 0);
v_err_2848_ = lean_ctor_get(v___x_2827_, 1);
v_isSharedCheck_2855_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2850_ = v___x_2827_;
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
else
{
lean_inc(v_err_2848_);
lean_inc(v_pos_2847_);
lean_dec(v___x_2827_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_2855_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
lean_object* v___x_2853_; 
if (v_isShared_2851_ == 0)
{
v___x_2853_ = v___x_2850_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_pos_2847_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v_err_2848_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
}
}
else
{
lean_object* v_pos_2856_; lean_object* v_err_2857_; lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2864_; 
lean_dec_ref(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec_ref(v_mk_2805_);
v_pos_2856_ = lean_ctor_get(v___x_2824_, 0);
v_err_2857_ = lean_ctor_get(v___x_2824_, 1);
v_isSharedCheck_2864_ = !lean_is_exclusive(v___x_2824_);
if (v_isSharedCheck_2864_ == 0)
{
v___x_2859_ = v___x_2824_;
v_isShared_2860_ = v_isSharedCheck_2864_;
goto v_resetjp_2858_;
}
else
{
lean_inc(v_err_2857_);
lean_inc(v_pos_2856_);
lean_dec(v___x_2824_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2864_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
lean_object* v___x_2862_; 
if (v_isShared_2860_ == 0)
{
v___x_2862_ = v___x_2859_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v_pos_2856_);
lean_ctor_set(v_reuseFailAlloc_2863_, 1, v_err_2857_);
v___x_2862_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
return v___x_2862_;
}
}
}
}
v___jp_2865_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; uint8_t v___x_2872_; 
lean_inc(v___y_2867_);
lean_inc_ref(v___y_2869_);
v___x_2870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___y_2869_);
lean_ctor_set(v___x_2870_, 1, v___y_2867_);
v___x_2871_ = lean_byte_array_size(v___y_2869_);
v___x_2872_ = lean_nat_dec_lt(v___y_2867_, v___x_2871_);
if (v___x_2872_ == 0)
{
lean_dec_ref(v___y_2869_);
lean_dec(v___y_2867_);
v___y_2820_ = v___y_2866_;
v___y_2821_ = v___y_2868_;
v_pos_2822_ = v___x_2870_;
goto v___jp_2819_;
}
else
{
uint8_t v___x_2873_; uint32_t v___x_2874_; uint32_t v___x_2875_; uint8_t v___x_2876_; 
v___x_2873_ = lean_byte_array_fget(v___y_2869_, v___y_2867_);
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2869_);
v___x_2874_ = lean_uint8_to_uint32(v___x_2873_);
v___x_2875_ = 32;
v___x_2876_ = lean_uint32_dec_eq(v___x_2874_, v___x_2875_);
if (v___x_2876_ == 0)
{
uint32_t v___x_2877_; uint8_t v___x_2878_; 
v___x_2877_ = 9;
v___x_2878_ = lean_uint32_dec_eq(v___x_2874_, v___x_2877_);
if (v___x_2878_ == 0)
{
v___y_2820_ = v___y_2866_;
v___y_2821_ = v___y_2868_;
v_pos_2822_ = v___x_2870_;
goto v___jp_2819_;
}
else
{
lean_dec_ref(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec_ref(v_mk_2805_);
v_pos_2816_ = v___x_2870_;
goto v___jp_2815_;
}
}
else
{
lean_dec_ref(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec_ref(v_mk_2805_);
v_pos_2816_ = v___x_2870_;
goto v___jp_2815_;
}
}
}
v___jp_2879_:
{
lean_object* v___x_2885_; uint8_t v___x_2886_; 
v___x_2885_ = lean_byte_array_size(v___y_2883_);
v___x_2886_ = lean_nat_dec_le(v___x_2885_, v___y_2884_);
if (v___x_2886_ == 0)
{
lean_dec(v___y_2880_);
v___y_2866_ = v___y_2881_;
v___y_2867_ = v___y_2884_;
v___y_2868_ = v___y_2882_;
v___y_2869_ = v___y_2883_;
goto v___jp_2865_;
}
else
{
uint8_t v___x_2887_; 
v___x_2887_ = lean_nat_dec_lt(v___y_2884_, v___y_2880_);
lean_dec(v___y_2880_);
if (v___x_2887_ == 0)
{
v___y_2866_ = v___y_2881_;
v___y_2867_ = v___y_2884_;
v___y_2868_ = v___y_2882_;
v___y_2869_ = v___y_2883_;
goto v___jp_2865_;
}
else
{
lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
lean_dec_ref(v___y_2882_);
lean_dec_ref(v___y_2881_);
lean_dec_ref(v_mk_2805_);
v___x_2888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2888_, 0, v___y_2883_);
lean_ctor_set(v___x_2888_, 1, v___y_2884_);
v___x_2889_ = lean_box(0);
v___x_2890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2888_);
lean_ctor_set(v___x_2890_, 1, v___x_2889_);
return v___x_2890_;
}
}
}
v___jp_2891_:
{
uint8_t v___x_2899_; 
v___x_2899_ = lean_nat_dec_le(v___y_2894_, v___y_2898_);
if (v___x_2899_ == 0)
{
lean_dec(v___y_2898_);
v___y_2880_ = v___y_2892_;
v___y_2881_ = v___y_2893_;
v___y_2882_ = v___y_2895_;
v___y_2883_ = v___y_2897_;
v___y_2884_ = v___y_2894_;
goto v___jp_2879_;
}
else
{
lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2900_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2901_ = lean_nat_dec_lt(v___y_2898_, v___x_2900_);
if (v___x_2901_ == 0)
{
lean_dec(v___y_2898_);
v___y_2880_ = v___y_2892_;
v___y_2881_ = v___y_2893_;
v___y_2882_ = v___y_2895_;
v___y_2883_ = v___y_2897_;
v___y_2884_ = v___y_2894_;
goto v___jp_2879_;
}
else
{
size_t v___x_2902_; size_t v___x_2903_; size_t v___x_2904_; lean_object* v___x_2905_; 
v___x_2902_ = lean_usize_of_nat(v___y_2894_);
lean_dec(v___y_2894_);
v___x_2903_ = lean_usize_of_nat(v___y_2898_);
lean_dec(v___y_2898_);
lean_inc_ref(v___y_2896_);
v___x_2904_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2896_, v___y_2897_, v___x_2902_, v___x_2903_);
v___x_2905_ = lean_usize_to_nat(v___x_2904_);
v___y_2880_ = v___y_2892_;
v___y_2881_ = v___y_2893_;
v___y_2882_ = v___y_2895_;
v___y_2883_ = v___y_2897_;
v___y_2884_ = v___x_2905_;
goto v___jp_2879_;
}
}
}
v___jp_2906_:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v_stop_2915_; lean_object* v___x_2916_; uint8_t v___x_2917_; 
lean_inc_ref(v___y_2910_);
v___x_2913_ = l_ByteArray_toByteSlice(v___y_2910_, v_lower_2911_, v_upper_2912_);
v___x_2914_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_2915_ = lean_nat_add(v___y_2908_, v___y_2909_);
v___x_2916_ = lean_byte_array_size(v___y_2910_);
v___x_2917_ = lean_nat_dec_le(v_stop_2915_, v___x_2916_);
if (v___x_2917_ == 0)
{
v___y_2892_ = v_stop_2915_;
v___y_2893_ = v___y_2907_;
v___y_2894_ = v___y_2908_;
v___y_2895_ = v___x_2913_;
v___y_2896_ = v___x_2914_;
v___y_2897_ = v___y_2910_;
v___y_2898_ = v___x_2916_;
goto v___jp_2891_;
}
else
{
lean_inc(v_stop_2915_);
v___y_2892_ = v_stop_2915_;
v___y_2893_ = v___y_2907_;
v___y_2894_ = v___y_2908_;
v___y_2895_ = v___x_2913_;
v___y_2896_ = v___x_2914_;
v___y_2897_ = v___y_2910_;
v___y_2898_ = v_stop_2915_;
goto v___jp_2891_;
}
}
v___jp_2918_:
{
uint8_t v___x_2925_; 
v___x_2925_ = lean_nat_dec_le(v___y_2920_, v___y_2922_);
if (v___x_2925_ == 0)
{
v___y_2907_ = v___y_2919_;
v___y_2908_ = v___y_2920_;
v___y_2909_ = v___y_2921_;
v___y_2910_ = v___y_2923_;
v_lower_2911_ = v___y_2924_;
v_upper_2912_ = v___y_2922_;
goto v___jp_2906_;
}
else
{
lean_dec(v___y_2922_);
lean_inc(v___y_2920_);
v___y_2907_ = v___y_2919_;
v___y_2908_ = v___y_2920_;
v___y_2909_ = v___y_2921_;
v___y_2910_ = v___y_2923_;
v_lower_2911_ = v___y_2924_;
v_upper_2912_ = v___y_2920_;
goto v___jp_2906_;
}
}
v___jp_2926_:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; uint8_t v___x_2934_; 
v___x_2932_ = lean_unsigned_to_nat(0u);
v___x_2933_ = lean_byte_array_size(v___y_2931_);
v___x_2934_ = lean_nat_dec_le(v___y_2930_, v___x_2932_);
if (v___x_2934_ == 0)
{
v___y_2919_ = v___y_2927_;
v___y_2920_ = v___y_2928_;
v___y_2921_ = v___y_2929_;
v___y_2922_ = v___x_2933_;
v___y_2923_ = v___y_2931_;
v___y_2924_ = v___y_2930_;
goto v___jp_2918_;
}
else
{
lean_dec(v___y_2930_);
v___y_2919_ = v___y_2927_;
v___y_2920_ = v___y_2928_;
v___y_2921_ = v___y_2929_;
v___y_2922_ = v___x_2933_;
v___y_2923_ = v___y_2931_;
v___y_2924_ = v___x_2932_;
goto v___jp_2918_;
}
}
v___jp_2935_:
{
lean_object* v___x_2942_; uint8_t v___x_2943_; 
v___x_2942_ = lean_byte_array_size(v___y_2940_);
v___x_2943_ = lean_nat_dec_le(v___x_2942_, v___y_2941_);
if (v___x_2943_ == 0)
{
lean_dec(v___y_2939_);
v___y_2927_ = v___y_2936_;
v___y_2928_ = v___y_2941_;
v___y_2929_ = v___y_2937_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___y_2940_;
goto v___jp_2926_;
}
else
{
uint8_t v___x_2944_; 
v___x_2944_ = lean_nat_dec_lt(v___y_2941_, v___y_2939_);
lean_dec(v___y_2939_);
if (v___x_2944_ == 0)
{
v___y_2927_ = v___y_2936_;
v___y_2928_ = v___y_2941_;
v___y_2929_ = v___y_2937_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___y_2940_;
goto v___jp_2926_;
}
else
{
lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2936_);
lean_dec_ref(v_mk_2805_);
v___x_2945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___y_2940_);
lean_ctor_set(v___x_2945_, 1, v___y_2941_);
v___x_2946_ = lean_box(0);
v___x_2947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2945_);
lean_ctor_set(v___x_2947_, 1, v___x_2946_);
return v___x_2947_;
}
}
}
v___jp_2948_:
{
uint8_t v___x_2956_; 
v___x_2956_ = lean_nat_dec_le(v___y_2952_, v___y_2955_);
if (v___x_2956_ == 0)
{
lean_dec(v___y_2955_);
lean_inc(v___y_2952_);
v___y_2936_ = v___y_2949_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2954_;
v___y_2940_ = v___y_2953_;
v___y_2941_ = v___y_2952_;
goto v___jp_2935_;
}
else
{
lean_object* v___x_2957_; uint8_t v___x_2958_; 
v___x_2957_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2958_ = lean_nat_dec_lt(v___y_2955_, v___x_2957_);
if (v___x_2958_ == 0)
{
lean_dec(v___y_2955_);
lean_inc(v___y_2952_);
v___y_2936_ = v___y_2949_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2954_;
v___y_2940_ = v___y_2953_;
v___y_2941_ = v___y_2952_;
goto v___jp_2935_;
}
else
{
size_t v___x_2959_; size_t v___x_2960_; size_t v___x_2961_; lean_object* v___x_2962_; 
v___x_2959_ = lean_usize_of_nat(v___y_2952_);
v___x_2960_ = lean_usize_of_nat(v___y_2955_);
lean_dec(v___y_2955_);
lean_inc_ref(v___y_2950_);
v___x_2961_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2950_, v___y_2953_, v___x_2959_, v___x_2960_);
v___x_2962_ = lean_usize_to_nat(v___x_2961_);
v___y_2936_ = v___y_2949_;
v___y_2937_ = v___y_2951_;
v___y_2938_ = v___y_2952_;
v___y_2939_ = v___y_2954_;
v___y_2940_ = v___y_2953_;
v___y_2941_ = v___x_2962_;
goto v___jp_2935_;
}
}
}
v___jp_2963_:
{
lean_object* v___x_2969_; lean_object* v_stop_2970_; lean_object* v___x_2971_; uint8_t v___x_2972_; 
v___x_2969_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_2970_ = lean_nat_add(v_idx_2968_, v___y_2965_);
v___x_2971_ = lean_byte_array_size(v_array_2967_);
v___x_2972_ = lean_nat_dec_le(v_stop_2970_, v___x_2971_);
if (v___x_2972_ == 0)
{
v___y_2949_ = v___y_2964_;
v___y_2950_ = v___x_2969_;
v___y_2951_ = v___y_2966_;
v___y_2952_ = v_idx_2968_;
v___y_2953_ = v_array_2967_;
v___y_2954_ = v_stop_2970_;
v___y_2955_ = v___x_2971_;
goto v___jp_2948_;
}
else
{
lean_inc(v_stop_2970_);
v___y_2949_ = v___y_2964_;
v___y_2950_ = v___x_2969_;
v___y_2951_ = v___y_2966_;
v___y_2952_ = v_idx_2968_;
v___y_2953_ = v_array_2967_;
v___y_2954_ = v_stop_2970_;
v___y_2955_ = v_stop_2970_;
goto v___jp_2948_;
}
}
v___jp_2973_:
{
uint8_t v___x_2980_; 
v___x_2980_ = lean_nat_dec_lt(v___y_2977_, v___y_2975_);
lean_dec(v___y_2975_);
if (v___x_2980_ == 0)
{
v___y_2964_ = v___y_2974_;
v___y_2965_ = v___y_2978_;
v___y_2966_ = v___y_2979_;
v_array_2967_ = v___y_2976_;
v_idx_2968_ = v___y_2977_;
goto v___jp_2963_;
}
else
{
lean_object* v___x_2981_; uint8_t v___x_2982_; uint32_t v___x_2983_; uint32_t v___x_2984_; uint8_t v___x_2985_; 
lean_inc(v___y_2977_);
lean_inc_ref(v___y_2976_);
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v___y_2976_);
lean_ctor_set(v___x_2981_, 1, v___y_2977_);
v___x_2982_ = lean_byte_array_fget(v___y_2976_, v___y_2977_);
v___x_2983_ = lean_uint8_to_uint32(v___x_2982_);
v___x_2984_ = 32;
v___x_2985_ = lean_uint32_dec_eq(v___x_2983_, v___x_2984_);
if (v___x_2985_ == 0)
{
uint32_t v___x_2986_; uint8_t v___x_2987_; 
v___x_2986_ = 9;
v___x_2987_ = lean_uint32_dec_eq(v___x_2983_, v___x_2986_);
if (v___x_2987_ == 0)
{
lean_dec_ref_known(v___x_2981_, 2);
v___y_2964_ = v___y_2974_;
v___y_2965_ = v___y_2978_;
v___y_2966_ = v___y_2979_;
v_array_2967_ = v___y_2976_;
v_idx_2968_ = v___y_2977_;
goto v___jp_2963_;
}
else
{
lean_dec(v___y_2977_);
lean_dec_ref(v___y_2976_);
lean_dec_ref(v___y_2974_);
lean_dec_ref(v_mk_2805_);
v_pos_2812_ = v___x_2981_;
goto v___jp_2811_;
}
}
else
{
lean_dec(v___y_2977_);
lean_dec_ref(v___y_2976_);
lean_dec_ref(v___y_2974_);
lean_dec_ref(v_mk_2805_);
v_pos_2812_ = v___x_2981_;
goto v___jp_2811_;
}
}
}
v___jp_2988_:
{
uint8_t v___x_2996_; 
v___x_2996_ = lean_nat_dec_le(v___y_2989_, v___y_2995_);
if (v___x_2996_ == 0)
{
lean_dec(v___y_2992_);
v___y_2974_ = v___y_2990_;
v___y_2975_ = v___y_2989_;
v___y_2976_ = v___y_2991_;
v___y_2977_ = v___y_2995_;
v___y_2978_ = v___y_2993_;
v___y_2979_ = v___y_2994_;
goto v___jp_2973_;
}
else
{
uint8_t v___x_2997_; 
v___x_2997_ = lean_nat_dec_lt(v___y_2995_, v___y_2992_);
lean_dec(v___y_2992_);
if (v___x_2997_ == 0)
{
v___y_2974_ = v___y_2990_;
v___y_2975_ = v___y_2989_;
v___y_2976_ = v___y_2991_;
v___y_2977_ = v___y_2995_;
v___y_2978_ = v___y_2993_;
v___y_2979_ = v___y_2994_;
goto v___jp_2973_;
}
else
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; 
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v_mk_2805_);
v___x_2998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2998_, 0, v___y_2991_);
lean_ctor_set(v___x_2998_, 1, v___y_2995_);
v___x_2999_ = lean_box(0);
v___x_3000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3000_, 0, v___x_2998_);
lean_ctor_set(v___x_3000_, 1, v___x_2999_);
return v___x_3000_;
}
}
}
v___jp_3001_:
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_nat_dec_lt(v___y_3005_, v___y_3011_);
lean_dec(v___y_3005_);
if (v___x_3012_ == 0)
{
lean_dec(v___y_3011_);
v___y_2989_ = v___y_3003_;
v___y_2990_ = v___y_3002_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3009_;
v___y_2995_ = v___y_3010_;
goto v___jp_2988_;
}
else
{
lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3013_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3014_ = lean_nat_dec_lt(v___y_3011_, v___x_3013_);
if (v___x_3014_ == 0)
{
lean_dec(v___y_3011_);
v___y_2989_ = v___y_3003_;
v___y_2990_ = v___y_3002_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3009_;
v___y_2995_ = v___y_3010_;
goto v___jp_2988_;
}
else
{
size_t v___x_3015_; size_t v___x_3016_; size_t v___x_3017_; lean_object* v___x_3018_; 
v___x_3015_ = lean_usize_of_nat(v___y_3010_);
lean_dec(v___y_3010_);
v___x_3016_ = lean_usize_of_nat(v___y_3011_);
lean_dec(v___y_3011_);
lean_inc_ref(v___y_3006_);
v___x_3017_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3006_, v___y_3004_, v___x_3015_, v___x_3016_);
v___x_3018_ = lean_usize_to_nat(v___x_3017_);
v___y_2989_ = v___y_3003_;
v___y_2990_ = v___y_3002_;
v___y_2991_ = v___y_3004_;
v___y_2992_ = v___y_3007_;
v___y_2993_ = v___y_3008_;
v___y_2994_ = v___y_3009_;
v___y_2995_ = v___x_3018_;
goto v___jp_2988_;
}
}
}
v___jp_3019_:
{
lean_object* v___x_3026_; uint8_t v___x_3027_; 
v___x_3026_ = lean_byte_array_size(v_array_3024_);
v___x_3027_ = lean_nat_dec_lt(v_idx_3025_, v___x_3026_);
if (v___x_3027_ == 0)
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
lean_dec(v_idx_3025_);
lean_dec_ref(v_array_3024_);
lean_dec_ref(v___y_3020_);
lean_dec_ref(v_mk_2805_);
v___x_3028_ = lean_box(0);
v___x_3029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3029_, 0, v___y_3023_);
lean_ctor_set(v___x_3029_, 1, v___x_3028_);
return v___x_3029_;
}
else
{
uint8_t v___x_3030_; uint8_t v_got_3031_; uint8_t v___x_3032_; 
v___x_3030_ = 58;
v_got_3031_ = lean_byte_array_fget(v_array_3024_, v_idx_3025_);
v___x_3032_ = lean_uint8_dec_eq(v_got_3031_, v___x_3030_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
lean_dec(v_idx_3025_);
lean_dec_ref(v_array_3024_);
lean_dec_ref(v___y_3020_);
lean_dec_ref(v_mk_2805_);
v___x_3033_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3034_, 0, v___y_3023_);
lean_ctor_set(v___x_3034_, 1, v___x_3033_);
return v___x_3034_;
}
else
{
lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v_stop_3038_; uint8_t v___x_3039_; 
lean_dec_ref(v___y_3023_);
v___x_3035_ = lean_unsigned_to_nat(1u);
v___x_3036_ = lean_nat_add(v_idx_3025_, v___x_3035_);
v___x_3037_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3038_ = lean_nat_add(v___x_3036_, v___y_3022_);
v___x_3039_ = lean_nat_dec_le(v_stop_3038_, v___x_3026_);
if (v___x_3039_ == 0)
{
v___y_3002_ = v___y_3020_;
v___y_3003_ = v___x_3026_;
v___y_3004_ = v_array_3024_;
v___y_3005_ = v_idx_3025_;
v___y_3006_ = v___x_3037_;
v___y_3007_ = v_stop_3038_;
v___y_3008_ = v___y_3021_;
v___y_3009_ = v___y_3022_;
v___y_3010_ = v___x_3036_;
v___y_3011_ = v___x_3026_;
goto v___jp_3001_;
}
else
{
lean_inc(v_stop_3038_);
v___y_3002_ = v___y_3020_;
v___y_3003_ = v___x_3026_;
v___y_3004_ = v_array_3024_;
v___y_3005_ = v_idx_3025_;
v___y_3006_ = v___x_3037_;
v___y_3007_ = v_stop_3038_;
v___y_3008_ = v___y_3021_;
v___y_3009_ = v___y_3022_;
v___y_3010_ = v___x_3036_;
v___y_3011_ = v_stop_3038_;
goto v___jp_3001_;
}
}
}
}
v___jp_3040_:
{
uint32_t v___x_3048_; uint8_t v___x_3049_; 
v___x_3048_ = 97;
v___x_3049_ = lean_uint32_dec_le(v___x_3048_, v___y_3044_);
if (v___x_3049_ == 0)
{
v___y_3020_ = v___y_3041_;
v___y_3021_ = v___y_3045_;
v___y_3022_ = v___y_3046_;
v___y_3023_ = v___y_3043_;
v_array_3024_ = v___y_3047_;
v_idx_3025_ = v___y_3042_;
goto v___jp_3019_;
}
else
{
uint32_t v___x_3050_; uint8_t v___x_3051_; 
v___x_3050_ = 122;
v___x_3051_ = lean_uint32_dec_le(v___y_3044_, v___x_3050_);
if (v___x_3051_ == 0)
{
v___y_3020_ = v___y_3041_;
v___y_3021_ = v___y_3045_;
v___y_3022_ = v___y_3046_;
v___y_3023_ = v___y_3043_;
v_array_3024_ = v___y_3047_;
v_idx_3025_ = v___y_3042_;
goto v___jp_3019_;
}
else
{
lean_dec_ref(v___y_3047_);
lean_dec(v___y_3042_);
lean_dec_ref(v___y_3041_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3043_;
goto v___jp_2807_;
}
}
}
v___jp_3052_:
{
uint32_t v___x_3060_; uint8_t v___x_3061_; 
v___x_3060_ = 65;
v___x_3061_ = lean_uint32_dec_le(v___x_3060_, v___y_3056_);
if (v___x_3061_ == 0)
{
v___y_3041_ = v___y_3054_;
v___y_3042_ = v___y_3053_;
v___y_3043_ = v___y_3055_;
v___y_3044_ = v___y_3056_;
v___y_3045_ = v___y_3057_;
v___y_3046_ = v___y_3058_;
v___y_3047_ = v___y_3059_;
goto v___jp_3040_;
}
else
{
uint32_t v___x_3062_; uint8_t v___x_3063_; 
v___x_3062_ = 90;
v___x_3063_ = lean_uint32_dec_le(v___y_3056_, v___x_3062_);
if (v___x_3063_ == 0)
{
v___y_3041_ = v___y_3054_;
v___y_3042_ = v___y_3053_;
v___y_3043_ = v___y_3055_;
v___y_3044_ = v___y_3056_;
v___y_3045_ = v___y_3057_;
v___y_3046_ = v___y_3058_;
v___y_3047_ = v___y_3059_;
goto v___jp_3040_;
}
else
{
lean_dec_ref(v___y_3059_);
lean_dec_ref(v___y_3054_);
lean_dec(v___y_3053_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3055_;
goto v___jp_2807_;
}
}
}
v___jp_3064_:
{
lean_object* v___x_3073_; lean_object* v___x_3074_; uint8_t v___x_3075_; 
lean_inc_ref(v___y_3070_);
v___x_3073_ = l_ByteArray_toByteSlice(v___y_3070_, v_lower_3071_, v_upper_3072_);
v___x_3074_ = l_ByteSlice_size(v___x_3073_);
v___x_3075_ = lean_nat_dec_eq(v___x_3074_, v___y_3069_);
lean_dec(v___x_3074_);
if (v___x_3075_ == 0)
{
v___y_3020_ = v___x_3073_;
v___y_3021_ = v___y_3067_;
v___y_3022_ = v___y_3068_;
v___y_3023_ = v___y_3066_;
v_array_3024_ = v___y_3070_;
v_idx_3025_ = v___y_3065_;
goto v___jp_3019_;
}
else
{
lean_object* v___x_3076_; uint8_t v___x_3077_; 
v___x_3076_ = lean_byte_array_size(v___y_3070_);
v___x_3077_ = lean_nat_dec_lt(v___y_3065_, v___x_3076_);
if (v___x_3077_ == 0)
{
v___y_3020_ = v___x_3073_;
v___y_3021_ = v___y_3067_;
v___y_3022_ = v___y_3068_;
v___y_3023_ = v___y_3066_;
v_array_3024_ = v___y_3070_;
v_idx_3025_ = v___y_3065_;
goto v___jp_3019_;
}
else
{
uint8_t v___x_3078_; uint32_t v___x_3079_; uint32_t v___x_3080_; uint8_t v___x_3081_; 
v___x_3078_ = lean_byte_array_fget(v___y_3070_, v___y_3065_);
v___x_3079_ = lean_uint8_to_uint32(v___x_3078_);
v___x_3080_ = 33;
v___x_3081_ = lean_uint32_dec_eq(v___x_3079_, v___x_3080_);
if (v___x_3081_ == 0)
{
uint32_t v___x_3082_; uint8_t v___x_3083_; 
v___x_3082_ = 35;
v___x_3083_ = lean_uint32_dec_eq(v___x_3079_, v___x_3082_);
if (v___x_3083_ == 0)
{
uint32_t v___x_3084_; uint8_t v___x_3085_; 
v___x_3084_ = 36;
v___x_3085_ = lean_uint32_dec_eq(v___x_3079_, v___x_3084_);
if (v___x_3085_ == 0)
{
uint32_t v___x_3086_; uint8_t v___x_3087_; 
v___x_3086_ = 37;
v___x_3087_ = lean_uint32_dec_eq(v___x_3079_, v___x_3086_);
if (v___x_3087_ == 0)
{
uint32_t v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = 38;
v___x_3089_ = lean_uint32_dec_eq(v___x_3079_, v___x_3088_);
if (v___x_3089_ == 0)
{
uint32_t v___x_3090_; uint8_t v___x_3091_; 
v___x_3090_ = 39;
v___x_3091_ = lean_uint32_dec_eq(v___x_3079_, v___x_3090_);
if (v___x_3091_ == 0)
{
uint32_t v___x_3092_; uint8_t v___x_3093_; 
v___x_3092_ = 42;
v___x_3093_ = lean_uint32_dec_eq(v___x_3079_, v___x_3092_);
if (v___x_3093_ == 0)
{
uint32_t v___x_3094_; uint8_t v___x_3095_; 
v___x_3094_ = 43;
v___x_3095_ = lean_uint32_dec_eq(v___x_3079_, v___x_3094_);
if (v___x_3095_ == 0)
{
uint32_t v___x_3096_; uint8_t v___x_3097_; 
v___x_3096_ = 45;
v___x_3097_ = lean_uint32_dec_eq(v___x_3079_, v___x_3096_);
if (v___x_3097_ == 0)
{
uint32_t v___x_3098_; uint8_t v___x_3099_; 
v___x_3098_ = 46;
v___x_3099_ = lean_uint32_dec_eq(v___x_3079_, v___x_3098_);
if (v___x_3099_ == 0)
{
uint32_t v___x_3100_; uint8_t v___x_3101_; 
v___x_3100_ = 94;
v___x_3101_ = lean_uint32_dec_eq(v___x_3079_, v___x_3100_);
if (v___x_3101_ == 0)
{
uint32_t v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = 95;
v___x_3103_ = lean_uint32_dec_eq(v___x_3079_, v___x_3102_);
if (v___x_3103_ == 0)
{
uint32_t v___x_3104_; uint8_t v___x_3105_; 
v___x_3104_ = 96;
v___x_3105_ = lean_uint32_dec_eq(v___x_3079_, v___x_3104_);
if (v___x_3105_ == 0)
{
uint32_t v___x_3106_; uint8_t v___x_3107_; 
v___x_3106_ = 124;
v___x_3107_ = lean_uint32_dec_eq(v___x_3079_, v___x_3106_);
if (v___x_3107_ == 0)
{
uint32_t v___x_3108_; uint8_t v___x_3109_; 
v___x_3108_ = 126;
v___x_3109_ = lean_uint32_dec_eq(v___x_3079_, v___x_3108_);
if (v___x_3109_ == 0)
{
uint32_t v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = 48;
v___x_3111_ = lean_uint32_dec_le(v___x_3110_, v___x_3079_);
if (v___x_3111_ == 0)
{
v___y_3053_ = v___y_3065_;
v___y_3054_ = v___x_3073_;
v___y_3055_ = v___y_3066_;
v___y_3056_ = v___x_3079_;
v___y_3057_ = v___y_3067_;
v___y_3058_ = v___y_3068_;
v___y_3059_ = v___y_3070_;
goto v___jp_3052_;
}
else
{
uint32_t v___x_3112_; uint8_t v___x_3113_; 
v___x_3112_ = 57;
v___x_3113_ = lean_uint32_dec_le(v___x_3079_, v___x_3112_);
if (v___x_3113_ == 0)
{
v___y_3053_ = v___y_3065_;
v___y_3054_ = v___x_3073_;
v___y_3055_ = v___y_3066_;
v___y_3056_ = v___x_3079_;
v___y_3057_ = v___y_3067_;
v___y_3058_ = v___y_3068_;
v___y_3059_ = v___y_3070_;
goto v___jp_3052_;
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
else
{
lean_dec_ref(v___x_3073_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3065_);
lean_dec_ref(v_mk_2805_);
v_pos_2808_ = v___y_3066_;
goto v___jp_2807_;
}
}
}
}
v___jp_3114_:
{
uint8_t v___x_3123_; 
v___x_3123_ = lean_nat_dec_le(v___y_3115_, v___y_3119_);
if (v___x_3123_ == 0)
{
v___y_3065_ = v___y_3115_;
v___y_3066_ = v___y_3116_;
v___y_3067_ = v___y_3117_;
v___y_3068_ = v___y_3118_;
v___y_3069_ = v___y_3121_;
v___y_3070_ = v___y_3120_;
v_lower_3071_ = v___y_3122_;
v_upper_3072_ = v___y_3119_;
goto v___jp_3064_;
}
else
{
lean_dec(v___y_3119_);
lean_inc(v___y_3115_);
v___y_3065_ = v___y_3115_;
v___y_3066_ = v___y_3116_;
v___y_3067_ = v___y_3117_;
v___y_3068_ = v___y_3118_;
v___y_3069_ = v___y_3121_;
v___y_3070_ = v___y_3120_;
v_lower_3071_ = v___y_3122_;
v_upper_3072_ = v___y_3115_;
goto v___jp_3064_;
}
}
v___jp_3124_:
{
uint8_t v___x_3132_; 
v___x_3132_ = lean_nat_dec_eq(v___y_3125_, v___y_3128_);
if (v___x_3132_ == 0)
{
lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; uint8_t v___x_3136_; 
lean_dec_ref(v___y_3129_);
lean_inc(v___y_3125_);
lean_inc_ref(v___y_3131_);
v___x_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___y_3131_);
lean_ctor_set(v___x_3133_, 1, v___y_3125_);
v___x_3134_ = lean_unsigned_to_nat(0u);
v___x_3135_ = lean_byte_array_size(v___y_3131_);
v___x_3136_ = lean_nat_dec_le(v___y_3128_, v___x_3134_);
if (v___x_3136_ == 0)
{
v___y_3115_ = v___y_3125_;
v___y_3116_ = v___x_3133_;
v___y_3117_ = v___y_3126_;
v___y_3118_ = v___y_3127_;
v___y_3119_ = v___x_3135_;
v___y_3120_ = v___y_3131_;
v___y_3121_ = v___y_3130_;
v___y_3122_ = v___y_3128_;
goto v___jp_3114_;
}
else
{
lean_dec(v___y_3128_);
v___y_3115_ = v___y_3125_;
v___y_3116_ = v___x_3133_;
v___y_3117_ = v___y_3126_;
v___y_3118_ = v___y_3127_;
v___y_3119_ = v___x_3135_;
v___y_3120_ = v___y_3131_;
v___y_3121_ = v___y_3130_;
v___y_3122_ = v___x_3134_;
goto v___jp_3114_;
}
}
else
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
lean_dec_ref(v___y_3131_);
lean_dec(v___y_3128_);
lean_dec(v___y_3125_);
lean_dec_ref(v_mk_2805_);
v___x_3137_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3138_, 0, v___y_3129_);
lean_ctor_set(v___x_3138_, 1, v___x_3137_);
return v___x_3138_;
}
}
v___jp_3139_:
{
lean_object* v___x_3148_; uint8_t v___x_3149_; 
v___x_3148_ = lean_byte_array_size(v___y_3145_);
v___x_3149_ = lean_nat_dec_le(v___x_3148_, v___y_3147_);
if (v___x_3149_ == 0)
{
lean_dec(v___y_3143_);
v___y_3125_ = v___y_3147_;
v___y_3126_ = v___y_3140_;
v___y_3127_ = v___y_3142_;
v___y_3128_ = v___y_3141_;
v___y_3129_ = v___y_3144_;
v___y_3130_ = v___y_3146_;
v___y_3131_ = v___y_3145_;
goto v___jp_3124_;
}
else
{
uint8_t v___x_3150_; 
v___x_3150_ = lean_nat_dec_lt(v___y_3147_, v___y_3143_);
lean_dec(v___y_3143_);
if (v___x_3150_ == 0)
{
v___y_3125_ = v___y_3147_;
v___y_3126_ = v___y_3140_;
v___y_3127_ = v___y_3142_;
v___y_3128_ = v___y_3141_;
v___y_3129_ = v___y_3144_;
v___y_3130_ = v___y_3146_;
v___y_3131_ = v___y_3145_;
goto v___jp_3124_;
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
lean_dec_ref(v___y_3144_);
lean_dec(v___y_3141_);
lean_dec_ref(v_mk_2805_);
v___x_3151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3151_, 0, v___y_3145_);
lean_ctor_set(v___x_3151_, 1, v___y_3147_);
v___x_3152_ = lean_box(0);
v___x_3153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3153_, 0, v___x_3151_);
lean_ctor_set(v___x_3153_, 1, v___x_3152_);
return v___x_3153_;
}
}
}
v___jp_3154_:
{
uint8_t v___x_3164_; 
v___x_3164_ = lean_nat_dec_le(v___y_3158_, v___y_3163_);
if (v___x_3164_ == 0)
{
lean_dec(v___y_3163_);
lean_inc(v___y_3158_);
v___y_3140_ = v___y_3156_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___y_3162_;
v___y_3146_ = v___y_3161_;
v___y_3147_ = v___y_3158_;
goto v___jp_3139_;
}
else
{
lean_object* v___x_3165_; uint8_t v___x_3166_; 
v___x_3165_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3166_ = lean_nat_dec_lt(v___y_3163_, v___x_3165_);
if (v___x_3166_ == 0)
{
lean_dec(v___y_3163_);
lean_inc(v___y_3158_);
v___y_3140_ = v___y_3156_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___y_3162_;
v___y_3146_ = v___y_3161_;
v___y_3147_ = v___y_3158_;
goto v___jp_3139_;
}
else
{
size_t v___x_3167_; size_t v___x_3168_; size_t v___x_3169_; lean_object* v___x_3170_; 
v___x_3167_ = lean_usize_of_nat(v___y_3158_);
v___x_3168_ = lean_usize_of_nat(v___y_3163_);
lean_dec(v___y_3163_);
lean_inc_ref(v___y_3155_);
v___x_3169_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3155_, v___y_3162_, v___x_3167_, v___x_3168_);
v___x_3170_ = lean_usize_to_nat(v___x_3169_);
v___y_3140_ = v___y_3156_;
v___y_3141_ = v___y_3158_;
v___y_3142_ = v___y_3157_;
v___y_3143_ = v___y_3159_;
v___y_3144_ = v___y_3160_;
v___y_3145_ = v___y_3162_;
v___y_3146_ = v___y_3161_;
v___y_3147_ = v___x_3170_;
goto v___jp_3139_;
}
}
}
v___jp_3171_:
{
lean_object* v_maxHeaderNameLength_3173_; lean_object* v_maxHeaderValueLength_3174_; lean_object* v_maxSpaceSequence_3175_; lean_object* v_array_3176_; lean_object* v_idx_3177_; lean_object* v___x_3178_; lean_object* v_stop_3179_; lean_object* v___x_3180_; uint8_t v___x_3181_; 
v_maxHeaderNameLength_3173_ = lean_ctor_get(v_limits_2804_, 8);
v_maxHeaderValueLength_3174_ = lean_ctor_get(v_limits_2804_, 9);
v_maxSpaceSequence_3175_ = lean_ctor_get(v_limits_2804_, 10);
v_array_3176_ = lean_ctor_get(v_pos_3172_, 0);
lean_inc_ref(v_array_3176_);
v_idx_3177_ = lean_ctor_get(v_pos_3172_, 1);
lean_inc(v_idx_3177_);
v___x_3178_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3179_ = lean_nat_add(v_idx_3177_, v_maxHeaderNameLength_3173_);
v___x_3180_ = lean_byte_array_size(v_array_3176_);
v___x_3181_ = lean_nat_dec_le(v_stop_3179_, v___x_3180_);
if (v___x_3181_ == 0)
{
v___y_3155_ = v___x_3178_;
v___y_3156_ = v_maxHeaderValueLength_3174_;
v___y_3157_ = v_maxSpaceSequence_3175_;
v___y_3158_ = v_idx_3177_;
v___y_3159_ = v_stop_3179_;
v___y_3160_ = v_pos_3172_;
v___y_3161_ = v_maxHeaderNameLength_3173_;
v___y_3162_ = v_array_3176_;
v___y_3163_ = v___x_3180_;
goto v___jp_3154_;
}
else
{
lean_inc(v_stop_3179_);
v___y_3155_ = v___x_3178_;
v___y_3156_ = v_maxHeaderValueLength_3174_;
v___y_3157_ = v_maxSpaceSequence_3175_;
v___y_3158_ = v_idx_3177_;
v___y_3159_ = v_stop_3179_;
v___y_3160_ = v_pos_3172_;
v___y_3161_ = v_maxHeaderNameLength_3173_;
v___y_3162_ = v_array_3176_;
v___y_3163_ = v_stop_3179_;
goto v___jp_3154_;
}
}
v___jp_3182_:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3185_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3184_, v_pos_3183_);
if (lean_ptr_tag(v___x_3185_) == 0)
{
lean_object* v_pos_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3194_; 
v_pos_3186_ = lean_ctor_get(v___x_3185_, 0);
v_isSharedCheck_3194_ = !lean_is_exclusive(v___x_3185_);
if (v_isSharedCheck_3194_ == 0)
{
lean_object* v_unused_3195_; 
v_unused_3195_ = lean_ctor_get(v___x_3185_, 1);
lean_dec(v_unused_3195_);
v___x_3188_ = v___x_3185_;
v_isShared_3189_ = v_isSharedCheck_3194_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_pos_3186_);
lean_dec(v___x_3185_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3194_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3190_; lean_object* v___x_3192_; 
v___x_3190_ = lean_box(0);
if (v_isShared_3189_ == 0)
{
lean_ctor_set(v___x_3188_, 1, v___x_3190_);
v___x_3192_ = v___x_3188_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_pos_3186_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v___x_3190_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
}
else
{
lean_object* v_pos_3196_; lean_object* v_err_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3204_; 
v_pos_3196_ = lean_ctor_get(v___x_3185_, 0);
v_err_3197_ = lean_ctor_get(v___x_3185_, 1);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3185_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3199_ = v___x_3185_;
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_err_3197_);
lean_inc(v_pos_3196_);
lean_dec(v___x_3185_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3204_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3202_; 
if (v_isShared_3200_ == 0)
{
v___x_3202_ = v___x_3199_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v_pos_3196_);
lean_ctor_set(v_reuseFailAlloc_3203_, 1, v_err_3197_);
v___x_3202_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
return v___x_3202_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object* v_limits_3214_, lean_object* v_mk_3215_, lean_object* v_a_3216_){
_start:
{
lean_object* v_res_3217_; 
v_res_3217_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(v_limits_3214_, v_mk_3215_, v_a_3216_);
lean_dec_ref(v_limits_3214_);
return v_res_3217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object* v_00_u03b2_3218_, lean_object* v_limits_3219_, lean_object* v_mk_3220_, lean_object* v_a_3221_){
_start:
{
lean_object* v_pos_3223_; lean_object* v_pos_3227_; lean_object* v_pos_3231_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v_pos_3237_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3322_; lean_object* v___y_3323_; lean_object* v___y_3324_; lean_object* v___y_3325_; lean_object* v_lower_3326_; lean_object* v_upper_3327_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v___y_3370_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v_array_3382_; lean_object* v_idx_3383_; lean_object* v___y_3389_; lean_object* v___y_3390_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3394_; lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3408_; lean_object* v___y_3409_; lean_object* v___y_3410_; lean_object* v___y_3417_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3420_; lean_object* v___y_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3435_; lean_object* v___y_3436_; lean_object* v___y_3437_; lean_object* v___y_3438_; lean_object* v_array_3439_; lean_object* v_idx_3440_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; uint32_t v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; uint32_t v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3480_; lean_object* v___y_3481_; lean_object* v___y_3482_; lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v_lower_3486_; lean_object* v_upper_3487_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___y_3537_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3542_; lean_object* v___y_3543_; lean_object* v___y_3544_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v_pos_3587_; lean_object* v_pos_3598_; lean_object* v_array_3620_; lean_object* v_idx_3621_; lean_object* v___x_3622_; uint8_t v___x_3623_; 
v_array_3620_ = lean_ctor_get(v_a_3221_, 0);
v_idx_3621_ = lean_ctor_get(v_a_3221_, 1);
v___x_3622_ = lean_byte_array_size(v_array_3620_);
v___x_3623_ = lean_nat_dec_lt(v_idx_3621_, v___x_3622_);
if (v___x_3623_ == 0)
{
v_pos_3587_ = v_a_3221_;
goto v___jp_3586_;
}
else
{
uint8_t v___x_3624_; uint8_t v___x_3625_; uint8_t v___x_3626_; 
v___x_3624_ = lean_byte_array_fget(v_array_3620_, v_idx_3621_);
v___x_3625_ = 13;
v___x_3626_ = lean_uint8_dec_eq(v___x_3624_, v___x_3625_);
if (v___x_3626_ == 0)
{
uint8_t v___x_3627_; uint8_t v___x_3628_; 
v___x_3627_ = 10;
v___x_3628_ = lean_uint8_dec_eq(v___x_3624_, v___x_3627_);
if (v___x_3628_ == 0)
{
v_pos_3587_ = v_a_3221_;
goto v___jp_3586_;
}
else
{
lean_dec_ref(v_mk_3220_);
v_pos_3598_ = v_a_3221_;
goto v___jp_3597_;
}
}
else
{
lean_dec_ref(v_mk_3220_);
v_pos_3598_ = v_a_3221_;
goto v___jp_3597_;
}
}
v___jp_3222_:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3224_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3225_, 0, v_pos_3223_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
return v___x_3225_;
}
v___jp_3226_:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3228_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3229_, 0, v_pos_3227_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
return v___x_3229_;
}
v___jp_3230_:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3233_, 0, v_pos_3231_);
lean_ctor_set(v___x_3233_, 1, v___x_3232_);
return v___x_3233_;
}
v___jp_3234_:
{
lean_object* v___x_3238_; lean_object* v___x_3239_; 
lean_inc_ref(v___y_3236_);
v___x_3238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3238_, 0, v___y_3236_);
v___x_3239_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3219_, v___x_3238_, v_pos_3237_);
lean_dec_ref_known(v___x_3238_, 1);
if (lean_ptr_tag(v___x_3239_) == 0)
{
lean_object* v_pos_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v_pos_3240_ = lean_ctor_get(v___x_3239_, 0);
lean_inc(v_pos_3240_);
lean_dec_ref_known(v___x_3239_, 2);
v___x_3241_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3242_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3241_, v_pos_3240_);
if (lean_ptr_tag(v___x_3242_) == 0)
{
lean_object* v_pos_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3260_; 
v_pos_3243_ = lean_ctor_get(v___x_3242_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3260_ == 0)
{
lean_object* v_unused_3261_; 
v_unused_3261_ = lean_ctor_get(v___x_3242_, 1);
lean_dec(v_unused_3261_);
v___x_3245_ = v___x_3242_;
v_isShared_3246_ = v_isSharedCheck_3260_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_pos_3243_);
lean_dec(v___x_3242_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3260_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v_byteArray_3247_; lean_object* v_start_3248_; lean_object* v_stop_3249_; lean_object* v_start_3250_; lean_object* v_stop_3251_; lean_object* v___x_3252_; 
v_byteArray_3247_ = lean_ctor_get(v___y_3235_, 0);
lean_inc_ref(v_byteArray_3247_);
v_start_3248_ = lean_ctor_get(v___y_3235_, 1);
lean_inc(v_start_3248_);
v_stop_3249_ = lean_ctor_get(v___y_3235_, 2);
lean_inc(v_stop_3249_);
lean_dec_ref(v___y_3235_);
v_start_3250_ = lean_ctor_get(v___y_3236_, 1);
lean_inc(v_start_3250_);
v_stop_3251_ = lean_ctor_get(v___y_3236_, 2);
lean_inc(v_stop_3251_);
lean_dec_ref(v___y_3236_);
v___x_3252_ = lean_apply_5(v_mk_3220_, v_byteArray_3247_, v_start_3248_, v_stop_3249_, v_start_3250_, v_stop_3251_);
if (!lean_is_scalar(v___x_3252_))
{
lean_object* v___x_3258_; 
if (v_isShared_3246_ == 0)
{
lean_ctor_set(v___x_3245_, 1, v___x_3252_);
v___x_3258_ = v___x_3245_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_pos_3243_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v___x_3252_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
else
{
lean_object* v___x_3253_; lean_object* v___x_3255_; 
v___x_3253_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3246_ == 0)
{
lean_ctor_set_tag(v___x_3245_, 1);
lean_ctor_set(v___x_3245_, 1, v___x_3253_);
v___x_3255_ = v___x_3245_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v_pos_3243_);
lean_ctor_set(v_reuseFailAlloc_3256_, 1, v___x_3253_);
v___x_3255_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
return v___x_3255_;
}
}
}
}
else
{
lean_object* v_pos_3262_; lean_object* v_err_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3270_; 
lean_dec_ref(v___y_3236_);
lean_dec_ref(v___y_3235_);
lean_dec_ref(v_mk_3220_);
v_pos_3262_ = lean_ctor_get(v___x_3242_, 0);
v_err_3263_ = lean_ctor_get(v___x_3242_, 1);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3265_ = v___x_3242_;
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_err_3263_);
lean_inc(v_pos_3262_);
lean_dec(v___x_3242_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3268_; 
if (v_isShared_3266_ == 0)
{
v___x_3268_ = v___x_3265_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_pos_3262_);
lean_ctor_set(v_reuseFailAlloc_3269_, 1, v_err_3263_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
return v___x_3268_;
}
}
}
}
else
{
lean_object* v_pos_3271_; lean_object* v_err_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3279_; 
lean_dec_ref(v___y_3236_);
lean_dec_ref(v___y_3235_);
lean_dec_ref(v_mk_3220_);
v_pos_3271_ = lean_ctor_get(v___x_3239_, 0);
v_err_3272_ = lean_ctor_get(v___x_3239_, 1);
v_isSharedCheck_3279_ = !lean_is_exclusive(v___x_3239_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3274_ = v___x_3239_;
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_err_3272_);
lean_inc(v_pos_3271_);
lean_dec(v___x_3239_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v___x_3277_; 
if (v_isShared_3275_ == 0)
{
v___x_3277_ = v___x_3274_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_pos_3271_);
lean_ctor_set(v_reuseFailAlloc_3278_, 1, v_err_3272_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
return v___x_3277_;
}
}
}
}
v___jp_3280_:
{
lean_object* v___x_3285_; lean_object* v___x_3286_; uint8_t v___x_3287_; 
lean_inc(v___y_3282_);
lean_inc_ref(v___y_3284_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___y_3284_);
lean_ctor_set(v___x_3285_, 1, v___y_3282_);
v___x_3286_ = lean_byte_array_size(v___y_3284_);
v___x_3287_ = lean_nat_dec_lt(v___y_3282_, v___x_3286_);
if (v___x_3287_ == 0)
{
lean_dec_ref(v___y_3284_);
lean_dec(v___y_3282_);
v___y_3235_ = v___y_3281_;
v___y_3236_ = v___y_3283_;
v_pos_3237_ = v___x_3285_;
goto v___jp_3234_;
}
else
{
uint8_t v___x_3288_; uint32_t v___x_3289_; uint32_t v___x_3290_; uint8_t v___x_3291_; 
v___x_3288_ = lean_byte_array_fget(v___y_3284_, v___y_3282_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3284_);
v___x_3289_ = lean_uint8_to_uint32(v___x_3288_);
v___x_3290_ = 32;
v___x_3291_ = lean_uint32_dec_eq(v___x_3289_, v___x_3290_);
if (v___x_3291_ == 0)
{
uint32_t v___x_3292_; uint8_t v___x_3293_; 
v___x_3292_ = 9;
v___x_3293_ = lean_uint32_dec_eq(v___x_3289_, v___x_3292_);
if (v___x_3293_ == 0)
{
v___y_3235_ = v___y_3281_;
v___y_3236_ = v___y_3283_;
v_pos_3237_ = v___x_3285_;
goto v___jp_3234_;
}
else
{
lean_dec_ref(v___y_3283_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_mk_3220_);
v_pos_3231_ = v___x_3285_;
goto v___jp_3230_;
}
}
else
{
lean_dec_ref(v___y_3283_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_mk_3220_);
v_pos_3231_ = v___x_3285_;
goto v___jp_3230_;
}
}
}
v___jp_3294_:
{
lean_object* v___x_3300_; uint8_t v___x_3301_; 
v___x_3300_ = lean_byte_array_size(v___y_3298_);
v___x_3301_ = lean_nat_dec_le(v___x_3300_, v___y_3299_);
if (v___x_3301_ == 0)
{
lean_dec(v___y_3295_);
v___y_3281_ = v___y_3296_;
v___y_3282_ = v___y_3299_;
v___y_3283_ = v___y_3297_;
v___y_3284_ = v___y_3298_;
goto v___jp_3280_;
}
else
{
uint8_t v___x_3302_; 
v___x_3302_ = lean_nat_dec_lt(v___y_3299_, v___y_3295_);
lean_dec(v___y_3295_);
if (v___x_3302_ == 0)
{
v___y_3281_ = v___y_3296_;
v___y_3282_ = v___y_3299_;
v___y_3283_ = v___y_3297_;
v___y_3284_ = v___y_3298_;
goto v___jp_3280_;
}
else
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
lean_dec_ref(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec_ref(v_mk_3220_);
v___x_3303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3303_, 0, v___y_3298_);
lean_ctor_set(v___x_3303_, 1, v___y_3299_);
v___x_3304_ = lean_box(0);
v___x_3305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3305_, 0, v___x_3303_);
lean_ctor_set(v___x_3305_, 1, v___x_3304_);
return v___x_3305_;
}
}
}
v___jp_3306_:
{
uint8_t v___x_3314_; 
v___x_3314_ = lean_nat_dec_le(v___y_3309_, v___y_3313_);
if (v___x_3314_ == 0)
{
lean_dec(v___y_3313_);
v___y_3295_ = v___y_3307_;
v___y_3296_ = v___y_3308_;
v___y_3297_ = v___y_3310_;
v___y_3298_ = v___y_3312_;
v___y_3299_ = v___y_3309_;
goto v___jp_3294_;
}
else
{
lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3315_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3316_ = lean_nat_dec_lt(v___y_3313_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_dec(v___y_3313_);
v___y_3295_ = v___y_3307_;
v___y_3296_ = v___y_3308_;
v___y_3297_ = v___y_3310_;
v___y_3298_ = v___y_3312_;
v___y_3299_ = v___y_3309_;
goto v___jp_3294_;
}
else
{
size_t v___x_3317_; size_t v___x_3318_; size_t v___x_3319_; lean_object* v___x_3320_; 
v___x_3317_ = lean_usize_of_nat(v___y_3309_);
lean_dec(v___y_3309_);
v___x_3318_ = lean_usize_of_nat(v___y_3313_);
lean_dec(v___y_3313_);
lean_inc_ref(v___y_3311_);
v___x_3319_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3311_, v___y_3312_, v___x_3317_, v___x_3318_);
v___x_3320_ = lean_usize_to_nat(v___x_3319_);
v___y_3295_ = v___y_3307_;
v___y_3296_ = v___y_3308_;
v___y_3297_ = v___y_3310_;
v___y_3298_ = v___y_3312_;
v___y_3299_ = v___x_3320_;
goto v___jp_3294_;
}
}
}
v___jp_3321_:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v_stop_3330_; lean_object* v___x_3331_; uint8_t v___x_3332_; 
lean_inc_ref(v___y_3325_);
v___x_3328_ = l_ByteArray_toByteSlice(v___y_3325_, v_lower_3326_, v_upper_3327_);
v___x_3329_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3330_ = lean_nat_add(v___y_3323_, v___y_3324_);
v___x_3331_ = lean_byte_array_size(v___y_3325_);
v___x_3332_ = lean_nat_dec_le(v_stop_3330_, v___x_3331_);
if (v___x_3332_ == 0)
{
v___y_3307_ = v_stop_3330_;
v___y_3308_ = v___y_3322_;
v___y_3309_ = v___y_3323_;
v___y_3310_ = v___x_3328_;
v___y_3311_ = v___x_3329_;
v___y_3312_ = v___y_3325_;
v___y_3313_ = v___x_3331_;
goto v___jp_3306_;
}
else
{
lean_inc(v_stop_3330_);
v___y_3307_ = v_stop_3330_;
v___y_3308_ = v___y_3322_;
v___y_3309_ = v___y_3323_;
v___y_3310_ = v___x_3328_;
v___y_3311_ = v___x_3329_;
v___y_3312_ = v___y_3325_;
v___y_3313_ = v_stop_3330_;
goto v___jp_3306_;
}
}
v___jp_3333_:
{
uint8_t v___x_3340_; 
v___x_3340_ = lean_nat_dec_le(v___y_3335_, v___y_3337_);
if (v___x_3340_ == 0)
{
v___y_3322_ = v___y_3334_;
v___y_3323_ = v___y_3335_;
v___y_3324_ = v___y_3336_;
v___y_3325_ = v___y_3338_;
v_lower_3326_ = v___y_3339_;
v_upper_3327_ = v___y_3337_;
goto v___jp_3321_;
}
else
{
lean_dec(v___y_3337_);
lean_inc(v___y_3335_);
v___y_3322_ = v___y_3334_;
v___y_3323_ = v___y_3335_;
v___y_3324_ = v___y_3336_;
v___y_3325_ = v___y_3338_;
v_lower_3326_ = v___y_3339_;
v_upper_3327_ = v___y_3335_;
goto v___jp_3321_;
}
}
v___jp_3341_:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; uint8_t v___x_3349_; 
v___x_3347_ = lean_unsigned_to_nat(0u);
v___x_3348_ = lean_byte_array_size(v___y_3346_);
v___x_3349_ = lean_nat_dec_le(v___y_3345_, v___x_3347_);
if (v___x_3349_ == 0)
{
v___y_3334_ = v___y_3342_;
v___y_3335_ = v___y_3343_;
v___y_3336_ = v___y_3344_;
v___y_3337_ = v___x_3348_;
v___y_3338_ = v___y_3346_;
v___y_3339_ = v___y_3345_;
goto v___jp_3333_;
}
else
{
lean_dec(v___y_3345_);
v___y_3334_ = v___y_3342_;
v___y_3335_ = v___y_3343_;
v___y_3336_ = v___y_3344_;
v___y_3337_ = v___x_3348_;
v___y_3338_ = v___y_3346_;
v___y_3339_ = v___x_3347_;
goto v___jp_3333_;
}
}
v___jp_3350_:
{
lean_object* v___x_3357_; uint8_t v___x_3358_; 
v___x_3357_ = lean_byte_array_size(v___y_3355_);
v___x_3358_ = lean_nat_dec_le(v___x_3357_, v___y_3356_);
if (v___x_3358_ == 0)
{
lean_dec(v___y_3354_);
v___y_3342_ = v___y_3351_;
v___y_3343_ = v___y_3356_;
v___y_3344_ = v___y_3352_;
v___y_3345_ = v___y_3353_;
v___y_3346_ = v___y_3355_;
goto v___jp_3341_;
}
else
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_nat_dec_lt(v___y_3356_, v___y_3354_);
lean_dec(v___y_3354_);
if (v___x_3359_ == 0)
{
v___y_3342_ = v___y_3351_;
v___y_3343_ = v___y_3356_;
v___y_3344_ = v___y_3352_;
v___y_3345_ = v___y_3353_;
v___y_3346_ = v___y_3355_;
goto v___jp_3341_;
}
else
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
lean_dec(v___y_3353_);
lean_dec_ref(v___y_3351_);
lean_dec_ref(v_mk_3220_);
v___x_3360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3360_, 0, v___y_3355_);
lean_ctor_set(v___x_3360_, 1, v___y_3356_);
v___x_3361_ = lean_box(0);
v___x_3362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3360_);
lean_ctor_set(v___x_3362_, 1, v___x_3361_);
return v___x_3362_;
}
}
}
v___jp_3363_:
{
uint8_t v___x_3371_; 
v___x_3371_ = lean_nat_dec_le(v___y_3367_, v___y_3370_);
if (v___x_3371_ == 0)
{
lean_dec(v___y_3370_);
lean_inc(v___y_3367_);
v___y_3351_ = v___y_3364_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___y_3369_;
v___y_3355_ = v___y_3368_;
v___y_3356_ = v___y_3367_;
goto v___jp_3350_;
}
else
{
lean_object* v___x_3372_; uint8_t v___x_3373_; 
v___x_3372_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3373_ = lean_nat_dec_lt(v___y_3370_, v___x_3372_);
if (v___x_3373_ == 0)
{
lean_dec(v___y_3370_);
lean_inc(v___y_3367_);
v___y_3351_ = v___y_3364_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___y_3369_;
v___y_3355_ = v___y_3368_;
v___y_3356_ = v___y_3367_;
goto v___jp_3350_;
}
else
{
size_t v___x_3374_; size_t v___x_3375_; size_t v___x_3376_; lean_object* v___x_3377_; 
v___x_3374_ = lean_usize_of_nat(v___y_3367_);
v___x_3375_ = lean_usize_of_nat(v___y_3370_);
lean_dec(v___y_3370_);
lean_inc_ref(v___y_3365_);
v___x_3376_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3365_, v___y_3368_, v___x_3374_, v___x_3375_);
v___x_3377_ = lean_usize_to_nat(v___x_3376_);
v___y_3351_ = v___y_3364_;
v___y_3352_ = v___y_3366_;
v___y_3353_ = v___y_3367_;
v___y_3354_ = v___y_3369_;
v___y_3355_ = v___y_3368_;
v___y_3356_ = v___x_3377_;
goto v___jp_3350_;
}
}
}
v___jp_3378_:
{
lean_object* v___x_3384_; lean_object* v_stop_3385_; lean_object* v___x_3386_; uint8_t v___x_3387_; 
v___x_3384_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3385_ = lean_nat_add(v_idx_3383_, v___y_3380_);
v___x_3386_ = lean_byte_array_size(v_array_3382_);
v___x_3387_ = lean_nat_dec_le(v_stop_3385_, v___x_3386_);
if (v___x_3387_ == 0)
{
v___y_3364_ = v___y_3379_;
v___y_3365_ = v___x_3384_;
v___y_3366_ = v___y_3381_;
v___y_3367_ = v_idx_3383_;
v___y_3368_ = v_array_3382_;
v___y_3369_ = v_stop_3385_;
v___y_3370_ = v___x_3386_;
goto v___jp_3363_;
}
else
{
lean_inc(v_stop_3385_);
v___y_3364_ = v___y_3379_;
v___y_3365_ = v___x_3384_;
v___y_3366_ = v___y_3381_;
v___y_3367_ = v_idx_3383_;
v___y_3368_ = v_array_3382_;
v___y_3369_ = v_stop_3385_;
v___y_3370_ = v_stop_3385_;
goto v___jp_3363_;
}
}
v___jp_3388_:
{
uint8_t v___x_3395_; 
v___x_3395_ = lean_nat_dec_lt(v___y_3392_, v___y_3390_);
lean_dec(v___y_3390_);
if (v___x_3395_ == 0)
{
v___y_3379_ = v___y_3389_;
v___y_3380_ = v___y_3393_;
v___y_3381_ = v___y_3394_;
v_array_3382_ = v___y_3391_;
v_idx_3383_ = v___y_3392_;
goto v___jp_3378_;
}
else
{
lean_object* v___x_3396_; uint8_t v___x_3397_; uint32_t v___x_3398_; uint32_t v___x_3399_; uint8_t v___x_3400_; 
lean_inc(v___y_3392_);
lean_inc_ref(v___y_3391_);
v___x_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___y_3391_);
lean_ctor_set(v___x_3396_, 1, v___y_3392_);
v___x_3397_ = lean_byte_array_fget(v___y_3391_, v___y_3392_);
v___x_3398_ = lean_uint8_to_uint32(v___x_3397_);
v___x_3399_ = 32;
v___x_3400_ = lean_uint32_dec_eq(v___x_3398_, v___x_3399_);
if (v___x_3400_ == 0)
{
uint32_t v___x_3401_; uint8_t v___x_3402_; 
v___x_3401_ = 9;
v___x_3402_ = lean_uint32_dec_eq(v___x_3398_, v___x_3401_);
if (v___x_3402_ == 0)
{
lean_dec_ref_known(v___x_3396_, 2);
v___y_3379_ = v___y_3389_;
v___y_3380_ = v___y_3393_;
v___y_3381_ = v___y_3394_;
v_array_3382_ = v___y_3391_;
v_idx_3383_ = v___y_3392_;
goto v___jp_3378_;
}
else
{
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
lean_dec_ref(v___y_3389_);
lean_dec_ref(v_mk_3220_);
v_pos_3227_ = v___x_3396_;
goto v___jp_3226_;
}
}
else
{
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
lean_dec_ref(v___y_3389_);
lean_dec_ref(v_mk_3220_);
v_pos_3227_ = v___x_3396_;
goto v___jp_3226_;
}
}
}
v___jp_3403_:
{
uint8_t v___x_3411_; 
v___x_3411_ = lean_nat_dec_le(v___y_3404_, v___y_3410_);
if (v___x_3411_ == 0)
{
lean_dec(v___y_3407_);
v___y_3389_ = v___y_3405_;
v___y_3390_ = v___y_3404_;
v___y_3391_ = v___y_3406_;
v___y_3392_ = v___y_3410_;
v___y_3393_ = v___y_3408_;
v___y_3394_ = v___y_3409_;
goto v___jp_3388_;
}
else
{
uint8_t v___x_3412_; 
v___x_3412_ = lean_nat_dec_lt(v___y_3410_, v___y_3407_);
lean_dec(v___y_3407_);
if (v___x_3412_ == 0)
{
v___y_3389_ = v___y_3405_;
v___y_3390_ = v___y_3404_;
v___y_3391_ = v___y_3406_;
v___y_3392_ = v___y_3410_;
v___y_3393_ = v___y_3408_;
v___y_3394_ = v___y_3409_;
goto v___jp_3388_;
}
else
{
lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
lean_dec_ref(v___y_3405_);
lean_dec(v___y_3404_);
lean_dec_ref(v_mk_3220_);
v___x_3413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___y_3406_);
lean_ctor_set(v___x_3413_, 1, v___y_3410_);
v___x_3414_ = lean_box(0);
v___x_3415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3415_, 0, v___x_3413_);
lean_ctor_set(v___x_3415_, 1, v___x_3414_);
return v___x_3415_;
}
}
}
v___jp_3416_:
{
uint8_t v___x_3427_; 
v___x_3427_ = lean_nat_dec_lt(v___y_3420_, v___y_3426_);
lean_dec(v___y_3420_);
if (v___x_3427_ == 0)
{
lean_dec(v___y_3426_);
v___y_3404_ = v___y_3418_;
v___y_3405_ = v___y_3417_;
v___y_3406_ = v___y_3419_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___y_3423_;
v___y_3409_ = v___y_3424_;
v___y_3410_ = v___y_3425_;
goto v___jp_3403_;
}
else
{
lean_object* v___x_3428_; uint8_t v___x_3429_; 
v___x_3428_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3429_ = lean_nat_dec_lt(v___y_3426_, v___x_3428_);
if (v___x_3429_ == 0)
{
lean_dec(v___y_3426_);
v___y_3404_ = v___y_3418_;
v___y_3405_ = v___y_3417_;
v___y_3406_ = v___y_3419_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___y_3423_;
v___y_3409_ = v___y_3424_;
v___y_3410_ = v___y_3425_;
goto v___jp_3403_;
}
else
{
size_t v___x_3430_; size_t v___x_3431_; size_t v___x_3432_; lean_object* v___x_3433_; 
v___x_3430_ = lean_usize_of_nat(v___y_3425_);
lean_dec(v___y_3425_);
v___x_3431_ = lean_usize_of_nat(v___y_3426_);
lean_dec(v___y_3426_);
lean_inc_ref(v___y_3421_);
v___x_3432_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3421_, v___y_3419_, v___x_3430_, v___x_3431_);
v___x_3433_ = lean_usize_to_nat(v___x_3432_);
v___y_3404_ = v___y_3418_;
v___y_3405_ = v___y_3417_;
v___y_3406_ = v___y_3419_;
v___y_3407_ = v___y_3422_;
v___y_3408_ = v___y_3423_;
v___y_3409_ = v___y_3424_;
v___y_3410_ = v___x_3433_;
goto v___jp_3403_;
}
}
}
v___jp_3434_:
{
lean_object* v___x_3441_; uint8_t v___x_3442_; 
v___x_3441_ = lean_byte_array_size(v_array_3439_);
v___x_3442_ = lean_nat_dec_lt(v_idx_3440_, v___x_3441_);
if (v___x_3442_ == 0)
{
lean_object* v___x_3443_; lean_object* v___x_3444_; 
lean_dec(v_idx_3440_);
lean_dec_ref(v_array_3439_);
lean_dec_ref(v___y_3435_);
lean_dec_ref(v_mk_3220_);
v___x_3443_ = lean_box(0);
v___x_3444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3444_, 0, v___y_3438_);
lean_ctor_set(v___x_3444_, 1, v___x_3443_);
return v___x_3444_;
}
else
{
uint8_t v___x_3445_; uint8_t v_got_3446_; uint8_t v___x_3447_; 
v___x_3445_ = 58;
v_got_3446_ = lean_byte_array_fget(v_array_3439_, v_idx_3440_);
v___x_3447_ = lean_uint8_dec_eq(v_got_3446_, v___x_3445_);
if (v___x_3447_ == 0)
{
lean_object* v___x_3448_; lean_object* v___x_3449_; 
lean_dec(v_idx_3440_);
lean_dec_ref(v_array_3439_);
lean_dec_ref(v___y_3435_);
lean_dec_ref(v_mk_3220_);
v___x_3448_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3449_, 0, v___y_3438_);
lean_ctor_set(v___x_3449_, 1, v___x_3448_);
return v___x_3449_;
}
else
{
lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v_stop_3453_; uint8_t v___x_3454_; 
lean_dec_ref(v___y_3438_);
v___x_3450_ = lean_unsigned_to_nat(1u);
v___x_3451_ = lean_nat_add(v_idx_3440_, v___x_3450_);
v___x_3452_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3453_ = lean_nat_add(v___x_3451_, v___y_3437_);
v___x_3454_ = lean_nat_dec_le(v_stop_3453_, v___x_3441_);
if (v___x_3454_ == 0)
{
v___y_3417_ = v___y_3435_;
v___y_3418_ = v___x_3441_;
v___y_3419_ = v_array_3439_;
v___y_3420_ = v_idx_3440_;
v___y_3421_ = v___x_3452_;
v___y_3422_ = v_stop_3453_;
v___y_3423_ = v___y_3436_;
v___y_3424_ = v___y_3437_;
v___y_3425_ = v___x_3451_;
v___y_3426_ = v___x_3441_;
goto v___jp_3416_;
}
else
{
lean_inc(v_stop_3453_);
v___y_3417_ = v___y_3435_;
v___y_3418_ = v___x_3441_;
v___y_3419_ = v_array_3439_;
v___y_3420_ = v_idx_3440_;
v___y_3421_ = v___x_3452_;
v___y_3422_ = v_stop_3453_;
v___y_3423_ = v___y_3436_;
v___y_3424_ = v___y_3437_;
v___y_3425_ = v___x_3451_;
v___y_3426_ = v_stop_3453_;
goto v___jp_3416_;
}
}
}
}
v___jp_3455_:
{
uint32_t v___x_3463_; uint8_t v___x_3464_; 
v___x_3463_ = 97;
v___x_3464_ = lean_uint32_dec_le(v___x_3463_, v___y_3459_);
if (v___x_3464_ == 0)
{
v___y_3435_ = v___y_3456_;
v___y_3436_ = v___y_3460_;
v___y_3437_ = v___y_3461_;
v___y_3438_ = v___y_3458_;
v_array_3439_ = v___y_3462_;
v_idx_3440_ = v___y_3457_;
goto v___jp_3434_;
}
else
{
uint32_t v___x_3465_; uint8_t v___x_3466_; 
v___x_3465_ = 122;
v___x_3466_ = lean_uint32_dec_le(v___y_3459_, v___x_3465_);
if (v___x_3466_ == 0)
{
v___y_3435_ = v___y_3456_;
v___y_3436_ = v___y_3460_;
v___y_3437_ = v___y_3461_;
v___y_3438_ = v___y_3458_;
v_array_3439_ = v___y_3462_;
v_idx_3440_ = v___y_3457_;
goto v___jp_3434_;
}
else
{
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3458_;
goto v___jp_3222_;
}
}
}
v___jp_3467_:
{
uint32_t v___x_3475_; uint8_t v___x_3476_; 
v___x_3475_ = 65;
v___x_3476_ = lean_uint32_dec_le(v___x_3475_, v___y_3471_);
if (v___x_3476_ == 0)
{
v___y_3456_ = v___y_3469_;
v___y_3457_ = v___y_3468_;
v___y_3458_ = v___y_3470_;
v___y_3459_ = v___y_3471_;
v___y_3460_ = v___y_3472_;
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3474_;
goto v___jp_3455_;
}
else
{
uint32_t v___x_3477_; uint8_t v___x_3478_; 
v___x_3477_ = 90;
v___x_3478_ = lean_uint32_dec_le(v___y_3471_, v___x_3477_);
if (v___x_3478_ == 0)
{
v___y_3456_ = v___y_3469_;
v___y_3457_ = v___y_3468_;
v___y_3458_ = v___y_3470_;
v___y_3459_ = v___y_3471_;
v___y_3460_ = v___y_3472_;
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3474_;
goto v___jp_3455_;
}
else
{
lean_dec_ref(v___y_3474_);
lean_dec_ref(v___y_3469_);
lean_dec(v___y_3468_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3470_;
goto v___jp_3222_;
}
}
}
v___jp_3479_:
{
lean_object* v___x_3488_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
lean_inc_ref(v___y_3485_);
v___x_3488_ = l_ByteArray_toByteSlice(v___y_3485_, v_lower_3486_, v_upper_3487_);
v___x_3489_ = l_ByteSlice_size(v___x_3488_);
v___x_3490_ = lean_nat_dec_eq(v___x_3489_, v___y_3484_);
lean_dec(v___x_3489_);
if (v___x_3490_ == 0)
{
v___y_3435_ = v___x_3488_;
v___y_3436_ = v___y_3482_;
v___y_3437_ = v___y_3483_;
v___y_3438_ = v___y_3481_;
v_array_3439_ = v___y_3485_;
v_idx_3440_ = v___y_3480_;
goto v___jp_3434_;
}
else
{
lean_object* v___x_3491_; uint8_t v___x_3492_; 
v___x_3491_ = lean_byte_array_size(v___y_3485_);
v___x_3492_ = lean_nat_dec_lt(v___y_3480_, v___x_3491_);
if (v___x_3492_ == 0)
{
v___y_3435_ = v___x_3488_;
v___y_3436_ = v___y_3482_;
v___y_3437_ = v___y_3483_;
v___y_3438_ = v___y_3481_;
v_array_3439_ = v___y_3485_;
v_idx_3440_ = v___y_3480_;
goto v___jp_3434_;
}
else
{
uint8_t v___x_3493_; uint32_t v___x_3494_; uint32_t v___x_3495_; uint8_t v___x_3496_; 
v___x_3493_ = lean_byte_array_fget(v___y_3485_, v___y_3480_);
v___x_3494_ = lean_uint8_to_uint32(v___x_3493_);
v___x_3495_ = 33;
v___x_3496_ = lean_uint32_dec_eq(v___x_3494_, v___x_3495_);
if (v___x_3496_ == 0)
{
uint32_t v___x_3497_; uint8_t v___x_3498_; 
v___x_3497_ = 35;
v___x_3498_ = lean_uint32_dec_eq(v___x_3494_, v___x_3497_);
if (v___x_3498_ == 0)
{
uint32_t v___x_3499_; uint8_t v___x_3500_; 
v___x_3499_ = 36;
v___x_3500_ = lean_uint32_dec_eq(v___x_3494_, v___x_3499_);
if (v___x_3500_ == 0)
{
uint32_t v___x_3501_; uint8_t v___x_3502_; 
v___x_3501_ = 37;
v___x_3502_ = lean_uint32_dec_eq(v___x_3494_, v___x_3501_);
if (v___x_3502_ == 0)
{
uint32_t v___x_3503_; uint8_t v___x_3504_; 
v___x_3503_ = 38;
v___x_3504_ = lean_uint32_dec_eq(v___x_3494_, v___x_3503_);
if (v___x_3504_ == 0)
{
uint32_t v___x_3505_; uint8_t v___x_3506_; 
v___x_3505_ = 39;
v___x_3506_ = lean_uint32_dec_eq(v___x_3494_, v___x_3505_);
if (v___x_3506_ == 0)
{
uint32_t v___x_3507_; uint8_t v___x_3508_; 
v___x_3507_ = 42;
v___x_3508_ = lean_uint32_dec_eq(v___x_3494_, v___x_3507_);
if (v___x_3508_ == 0)
{
uint32_t v___x_3509_; uint8_t v___x_3510_; 
v___x_3509_ = 43;
v___x_3510_ = lean_uint32_dec_eq(v___x_3494_, v___x_3509_);
if (v___x_3510_ == 0)
{
uint32_t v___x_3511_; uint8_t v___x_3512_; 
v___x_3511_ = 45;
v___x_3512_ = lean_uint32_dec_eq(v___x_3494_, v___x_3511_);
if (v___x_3512_ == 0)
{
uint32_t v___x_3513_; uint8_t v___x_3514_; 
v___x_3513_ = 46;
v___x_3514_ = lean_uint32_dec_eq(v___x_3494_, v___x_3513_);
if (v___x_3514_ == 0)
{
uint32_t v___x_3515_; uint8_t v___x_3516_; 
v___x_3515_ = 94;
v___x_3516_ = lean_uint32_dec_eq(v___x_3494_, v___x_3515_);
if (v___x_3516_ == 0)
{
uint32_t v___x_3517_; uint8_t v___x_3518_; 
v___x_3517_ = 95;
v___x_3518_ = lean_uint32_dec_eq(v___x_3494_, v___x_3517_);
if (v___x_3518_ == 0)
{
uint32_t v___x_3519_; uint8_t v___x_3520_; 
v___x_3519_ = 96;
v___x_3520_ = lean_uint32_dec_eq(v___x_3494_, v___x_3519_);
if (v___x_3520_ == 0)
{
uint32_t v___x_3521_; uint8_t v___x_3522_; 
v___x_3521_ = 124;
v___x_3522_ = lean_uint32_dec_eq(v___x_3494_, v___x_3521_);
if (v___x_3522_ == 0)
{
uint32_t v___x_3523_; uint8_t v___x_3524_; 
v___x_3523_ = 126;
v___x_3524_ = lean_uint32_dec_eq(v___x_3494_, v___x_3523_);
if (v___x_3524_ == 0)
{
uint32_t v___x_3525_; uint8_t v___x_3526_; 
v___x_3525_ = 48;
v___x_3526_ = lean_uint32_dec_le(v___x_3525_, v___x_3494_);
if (v___x_3526_ == 0)
{
v___y_3468_ = v___y_3480_;
v___y_3469_ = v___x_3488_;
v___y_3470_ = v___y_3481_;
v___y_3471_ = v___x_3494_;
v___y_3472_ = v___y_3482_;
v___y_3473_ = v___y_3483_;
v___y_3474_ = v___y_3485_;
goto v___jp_3467_;
}
else
{
uint32_t v___x_3527_; uint8_t v___x_3528_; 
v___x_3527_ = 57;
v___x_3528_ = lean_uint32_dec_le(v___x_3494_, v___x_3527_);
if (v___x_3528_ == 0)
{
v___y_3468_ = v___y_3480_;
v___y_3469_ = v___x_3488_;
v___y_3470_ = v___y_3481_;
v___y_3471_ = v___x_3494_;
v___y_3472_ = v___y_3482_;
v___y_3473_ = v___y_3483_;
v___y_3474_ = v___y_3485_;
goto v___jp_3467_;
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
else
{
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3480_);
lean_dec_ref(v_mk_3220_);
v_pos_3223_ = v___y_3481_;
goto v___jp_3222_;
}
}
}
}
v___jp_3529_:
{
uint8_t v___x_3538_; 
v___x_3538_ = lean_nat_dec_le(v___y_3530_, v___y_3534_);
if (v___x_3538_ == 0)
{
v___y_3480_ = v___y_3530_;
v___y_3481_ = v___y_3531_;
v___y_3482_ = v___y_3532_;
v___y_3483_ = v___y_3533_;
v___y_3484_ = v___y_3536_;
v___y_3485_ = v___y_3535_;
v_lower_3486_ = v___y_3537_;
v_upper_3487_ = v___y_3534_;
goto v___jp_3479_;
}
else
{
lean_dec(v___y_3534_);
lean_inc(v___y_3530_);
v___y_3480_ = v___y_3530_;
v___y_3481_ = v___y_3531_;
v___y_3482_ = v___y_3532_;
v___y_3483_ = v___y_3533_;
v___y_3484_ = v___y_3536_;
v___y_3485_ = v___y_3535_;
v_lower_3486_ = v___y_3537_;
v_upper_3487_ = v___y_3530_;
goto v___jp_3479_;
}
}
v___jp_3539_:
{
uint8_t v___x_3547_; 
v___x_3547_ = lean_nat_dec_eq(v___y_3540_, v___y_3543_);
if (v___x_3547_ == 0)
{
lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; uint8_t v___x_3551_; 
lean_dec_ref(v___y_3544_);
lean_inc(v___y_3540_);
lean_inc_ref(v___y_3546_);
v___x_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3548_, 0, v___y_3546_);
lean_ctor_set(v___x_3548_, 1, v___y_3540_);
v___x_3549_ = lean_unsigned_to_nat(0u);
v___x_3550_ = lean_byte_array_size(v___y_3546_);
v___x_3551_ = lean_nat_dec_le(v___y_3543_, v___x_3549_);
if (v___x_3551_ == 0)
{
v___y_3530_ = v___y_3540_;
v___y_3531_ = v___x_3548_;
v___y_3532_ = v___y_3541_;
v___y_3533_ = v___y_3542_;
v___y_3534_ = v___x_3550_;
v___y_3535_ = v___y_3546_;
v___y_3536_ = v___y_3545_;
v___y_3537_ = v___y_3543_;
goto v___jp_3529_;
}
else
{
lean_dec(v___y_3543_);
v___y_3530_ = v___y_3540_;
v___y_3531_ = v___x_3548_;
v___y_3532_ = v___y_3541_;
v___y_3533_ = v___y_3542_;
v___y_3534_ = v___x_3550_;
v___y_3535_ = v___y_3546_;
v___y_3536_ = v___y_3545_;
v___y_3537_ = v___x_3549_;
goto v___jp_3529_;
}
}
else
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
lean_dec_ref(v___y_3546_);
lean_dec(v___y_3543_);
lean_dec(v___y_3540_);
lean_dec_ref(v_mk_3220_);
v___x_3552_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3553_, 0, v___y_3544_);
lean_ctor_set(v___x_3553_, 1, v___x_3552_);
return v___x_3553_;
}
}
v___jp_3554_:
{
lean_object* v___x_3563_; uint8_t v___x_3564_; 
v___x_3563_ = lean_byte_array_size(v___y_3560_);
v___x_3564_ = lean_nat_dec_le(v___x_3563_, v___y_3562_);
if (v___x_3564_ == 0)
{
lean_dec(v___y_3558_);
v___y_3540_ = v___y_3562_;
v___y_3541_ = v___y_3555_;
v___y_3542_ = v___y_3557_;
v___y_3543_ = v___y_3556_;
v___y_3544_ = v___y_3559_;
v___y_3545_ = v___y_3561_;
v___y_3546_ = v___y_3560_;
goto v___jp_3539_;
}
else
{
uint8_t v___x_3565_; 
v___x_3565_ = lean_nat_dec_lt(v___y_3562_, v___y_3558_);
lean_dec(v___y_3558_);
if (v___x_3565_ == 0)
{
v___y_3540_ = v___y_3562_;
v___y_3541_ = v___y_3555_;
v___y_3542_ = v___y_3557_;
v___y_3543_ = v___y_3556_;
v___y_3544_ = v___y_3559_;
v___y_3545_ = v___y_3561_;
v___y_3546_ = v___y_3560_;
goto v___jp_3539_;
}
else
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
lean_dec_ref(v___y_3559_);
lean_dec(v___y_3556_);
lean_dec_ref(v_mk_3220_);
v___x_3566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3566_, 0, v___y_3560_);
lean_ctor_set(v___x_3566_, 1, v___y_3562_);
v___x_3567_ = lean_box(0);
v___x_3568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3568_, 0, v___x_3566_);
lean_ctor_set(v___x_3568_, 1, v___x_3567_);
return v___x_3568_;
}
}
}
v___jp_3569_:
{
uint8_t v___x_3579_; 
v___x_3579_ = lean_nat_dec_le(v___y_3573_, v___y_3578_);
if (v___x_3579_ == 0)
{
lean_dec(v___y_3578_);
lean_inc(v___y_3573_);
v___y_3555_ = v___y_3571_;
v___y_3556_ = v___y_3573_;
v___y_3557_ = v___y_3572_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___y_3575_;
v___y_3560_ = v___y_3577_;
v___y_3561_ = v___y_3576_;
v___y_3562_ = v___y_3573_;
goto v___jp_3554_;
}
else
{
lean_object* v___x_3580_; uint8_t v___x_3581_; 
v___x_3580_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3581_ = lean_nat_dec_lt(v___y_3578_, v___x_3580_);
if (v___x_3581_ == 0)
{
lean_dec(v___y_3578_);
lean_inc(v___y_3573_);
v___y_3555_ = v___y_3571_;
v___y_3556_ = v___y_3573_;
v___y_3557_ = v___y_3572_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___y_3575_;
v___y_3560_ = v___y_3577_;
v___y_3561_ = v___y_3576_;
v___y_3562_ = v___y_3573_;
goto v___jp_3554_;
}
else
{
size_t v___x_3582_; size_t v___x_3583_; size_t v___x_3584_; lean_object* v___x_3585_; 
v___x_3582_ = lean_usize_of_nat(v___y_3573_);
v___x_3583_ = lean_usize_of_nat(v___y_3578_);
lean_dec(v___y_3578_);
lean_inc_ref(v___y_3570_);
v___x_3584_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3570_, v___y_3577_, v___x_3582_, v___x_3583_);
v___x_3585_ = lean_usize_to_nat(v___x_3584_);
v___y_3555_ = v___y_3571_;
v___y_3556_ = v___y_3573_;
v___y_3557_ = v___y_3572_;
v___y_3558_ = v___y_3574_;
v___y_3559_ = v___y_3575_;
v___y_3560_ = v___y_3577_;
v___y_3561_ = v___y_3576_;
v___y_3562_ = v___x_3585_;
goto v___jp_3554_;
}
}
}
v___jp_3586_:
{
lean_object* v_maxHeaderNameLength_3588_; lean_object* v_maxHeaderValueLength_3589_; lean_object* v_maxSpaceSequence_3590_; lean_object* v_array_3591_; lean_object* v_idx_3592_; lean_object* v___x_3593_; lean_object* v_stop_3594_; lean_object* v___x_3595_; uint8_t v___x_3596_; 
v_maxHeaderNameLength_3588_ = lean_ctor_get(v_limits_3219_, 8);
v_maxHeaderValueLength_3589_ = lean_ctor_get(v_limits_3219_, 9);
v_maxSpaceSequence_3590_ = lean_ctor_get(v_limits_3219_, 10);
v_array_3591_ = lean_ctor_get(v_pos_3587_, 0);
lean_inc_ref(v_array_3591_);
v_idx_3592_ = lean_ctor_get(v_pos_3587_, 1);
lean_inc(v_idx_3592_);
v___x_3593_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3594_ = lean_nat_add(v_idx_3592_, v_maxHeaderNameLength_3588_);
v___x_3595_ = lean_byte_array_size(v_array_3591_);
v___x_3596_ = lean_nat_dec_le(v_stop_3594_, v___x_3595_);
if (v___x_3596_ == 0)
{
v___y_3570_ = v___x_3593_;
v___y_3571_ = v_maxHeaderValueLength_3589_;
v___y_3572_ = v_maxSpaceSequence_3590_;
v___y_3573_ = v_idx_3592_;
v___y_3574_ = v_stop_3594_;
v___y_3575_ = v_pos_3587_;
v___y_3576_ = v_maxHeaderNameLength_3588_;
v___y_3577_ = v_array_3591_;
v___y_3578_ = v___x_3595_;
goto v___jp_3569_;
}
else
{
lean_inc(v_stop_3594_);
v___y_3570_ = v___x_3593_;
v___y_3571_ = v_maxHeaderValueLength_3589_;
v___y_3572_ = v_maxSpaceSequence_3590_;
v___y_3573_ = v_idx_3592_;
v___y_3574_ = v_stop_3594_;
v___y_3575_ = v_pos_3587_;
v___y_3576_ = v_maxHeaderNameLength_3588_;
v___y_3577_ = v_array_3591_;
v___y_3578_ = v_stop_3594_;
goto v___jp_3569_;
}
}
v___jp_3597_:
{
lean_object* v___x_3599_; lean_object* v___x_3600_; 
v___x_3599_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3600_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3599_, v_pos_3598_);
if (lean_ptr_tag(v___x_3600_) == 0)
{
lean_object* v_pos_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3609_; 
v_pos_3601_ = lean_ctor_get(v___x_3600_, 0);
v_isSharedCheck_3609_ = !lean_is_exclusive(v___x_3600_);
if (v_isSharedCheck_3609_ == 0)
{
lean_object* v_unused_3610_; 
v_unused_3610_ = lean_ctor_get(v___x_3600_, 1);
lean_dec(v_unused_3610_);
v___x_3603_ = v___x_3600_;
v_isShared_3604_ = v_isSharedCheck_3609_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_pos_3601_);
lean_dec(v___x_3600_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3609_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v___x_3605_; lean_object* v___x_3607_; 
v___x_3605_ = lean_box(0);
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 1, v___x_3605_);
v___x_3607_ = v___x_3603_;
goto v_reusejp_3606_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v_pos_3601_);
lean_ctor_set(v_reuseFailAlloc_3608_, 1, v___x_3605_);
v___x_3607_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3606_;
}
v_reusejp_3606_:
{
return v___x_3607_;
}
}
}
else
{
lean_object* v_pos_3611_; lean_object* v_err_3612_; lean_object* v___x_3614_; uint8_t v_isShared_3615_; uint8_t v_isSharedCheck_3619_; 
v_pos_3611_ = lean_ctor_get(v___x_3600_, 0);
v_err_3612_ = lean_ctor_get(v___x_3600_, 1);
v_isSharedCheck_3619_ = !lean_is_exclusive(v___x_3600_);
if (v_isSharedCheck_3619_ == 0)
{
v___x_3614_ = v___x_3600_;
v_isShared_3615_ = v_isSharedCheck_3619_;
goto v_resetjp_3613_;
}
else
{
lean_inc(v_err_3612_);
lean_inc(v_pos_3611_);
lean_dec(v___x_3600_);
v___x_3614_ = lean_box(0);
v_isShared_3615_ = v_isSharedCheck_3619_;
goto v_resetjp_3613_;
}
v_resetjp_3613_:
{
lean_object* v___x_3617_; 
if (v_isShared_3615_ == 0)
{
v___x_3617_ = v___x_3614_;
goto v_reusejp_3616_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v_pos_3611_);
lean_ctor_set(v_reuseFailAlloc_3618_, 1, v_err_3612_);
v___x_3617_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3616_;
}
v_reusejp_3616_:
{
return v___x_3617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object* v_00_u03b2_3629_, lean_object* v_limits_3630_, lean_object* v_mk_3631_, lean_object* v_a_3632_){
_start:
{
lean_object* v_res_3633_; 
v_res_3633_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(v_00_u03b2_3629_, v_limits_3630_, v_mk_3631_, v_a_3632_);
lean_dec_ref(v_limits_3630_);
return v_res_3633_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object* v_a_3634_, size_t v_i_3635_, size_t v_stop_3636_){
_start:
{
uint8_t v___x_3641_; 
v___x_3641_ = lean_usize_dec_lt(v_i_3635_, v_stop_3636_);
if (v___x_3641_ == 0)
{
return v_i_3635_;
}
else
{
uint8_t v___x_3642_; uint32_t v___x_3643_; uint32_t v___x_3644_; uint8_t v___x_3645_; 
v___x_3642_ = lean_byte_array_uget(v_a_3634_, v_i_3635_);
v___x_3643_ = lean_uint8_to_uint32(v___x_3642_);
v___x_3644_ = 32;
v___x_3645_ = lean_uint32_dec_eq(v___x_3643_, v___x_3644_);
if (v___x_3645_ == 0)
{
uint32_t v___x_3646_; uint8_t v___x_3647_; 
v___x_3646_ = 9;
v___x_3647_ = lean_uint32_dec_eq(v___x_3643_, v___x_3646_);
if (v___x_3647_ == 0)
{
return v_i_3635_;
}
else
{
goto v___jp_3637_;
}
}
else
{
goto v___jp_3637_;
}
}
v___jp_3637_:
{
size_t v___x_3638_; size_t v___x_3639_; 
v___x_3638_ = ((size_t)1ULL);
v___x_3639_ = lean_usize_add(v_i_3635_, v___x_3638_);
v_i_3635_ = v___x_3639_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object* v_a_3648_, lean_object* v_i_3649_, lean_object* v_stop_3650_){
_start:
{
size_t v_i_boxed_3651_; size_t v_stop_boxed_3652_; size_t v_res_3653_; lean_object* v_r_3654_; 
v_i_boxed_3651_ = lean_unbox_usize(v_i_3649_);
lean_dec(v_i_3649_);
v_stop_boxed_3652_ = lean_unbox_usize(v_stop_3650_);
lean_dec(v_stop_3650_);
v_res_3653_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_3648_, v_i_boxed_3651_, v_stop_boxed_3652_);
lean_dec_ref(v_a_3648_);
v_r_3654_ = lean_box_usize(v_res_3653_);
return v_r_3654_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object* v_s_3655_, lean_object* v_pos_3656_){
_start:
{
lean_object* v_str_3657_; lean_object* v_startInclusive_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; uint8_t v_decide_3662_; 
v_str_3657_ = lean_ctor_get(v_s_3655_, 0);
v_startInclusive_3658_ = lean_ctor_get(v_s_3655_, 1);
v___x_3659_ = lean_nat_add(v_startInclusive_3658_, v_pos_3656_);
v___x_3660_ = lean_nat_sub(v___x_3659_, v_startInclusive_3658_);
v___x_3661_ = lean_unsigned_to_nat(0u);
v_decide_3662_ = lean_nat_dec_eq(v___x_3660_, v___x_3661_);
if (v_decide_3662_ == 0)
{
lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3670_; uint32_t v___x_3671_; uint32_t v___x_3672_; uint8_t v___x_3673_; 
lean_inc(v_startInclusive_3658_);
lean_inc_ref(v_str_3657_);
v___x_3663_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3663_, 0, v_str_3657_);
lean_ctor_set(v___x_3663_, 1, v_startInclusive_3658_);
lean_ctor_set(v___x_3663_, 2, v___x_3659_);
v___x_3664_ = lean_unsigned_to_nat(1u);
v___x_3665_ = lean_nat_sub(v___x_3660_, v___x_3664_);
lean_dec(v___x_3660_);
v___x_3666_ = l_String_Slice_posLE(v___x_3663_, v___x_3665_);
lean_dec_ref_known(v___x_3663_, 3);
v___x_3670_ = lean_nat_add(v_startInclusive_3658_, v___x_3666_);
v___x_3671_ = lean_string_utf8_get_fast(v_str_3657_, v___x_3670_);
lean_dec(v___x_3670_);
v___x_3672_ = 32;
v___x_3673_ = lean_uint32_dec_eq(v___x_3671_, v___x_3672_);
if (v___x_3673_ == 0)
{
uint32_t v___x_3674_; uint8_t v___x_3675_; 
v___x_3674_ = 9;
v___x_3675_ = lean_uint32_dec_eq(v___x_3671_, v___x_3674_);
if (v___x_3675_ == 0)
{
uint32_t v___x_3676_; uint8_t v___x_3677_; 
v___x_3676_ = 13;
v___x_3677_ = lean_uint32_dec_eq(v___x_3671_, v___x_3676_);
if (v___x_3677_ == 0)
{
uint32_t v___x_3678_; uint8_t v___x_3679_; 
v___x_3678_ = 10;
v___x_3679_ = lean_uint32_dec_eq(v___x_3671_, v___x_3678_);
if (v___x_3679_ == 0)
{
lean_dec(v___x_3666_);
return v_pos_3656_;
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
v___jp_3667_:
{
uint8_t v___x_3668_; 
v___x_3668_ = lean_nat_dec_lt(v___x_3666_, v_pos_3656_);
if (v___x_3668_ == 0)
{
lean_dec(v___x_3666_);
return v_pos_3656_;
}
else
{
lean_dec(v_pos_3656_);
v_pos_3656_ = v___x_3666_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3660_);
lean_dec(v___x_3659_);
return v_pos_3656_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object* v_s_3680_, lean_object* v_pos_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v_s_3680_, v_pos_3681_);
lean_dec_ref(v_s_3680_);
return v_res_3682_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object* v_a_3683_, size_t v_i_3684_, size_t v_stop_3685_){
_start:
{
uint8_t v___x_3690_; 
v___x_3690_ = lean_usize_dec_lt(v_i_3684_, v_stop_3685_);
if (v___x_3690_ == 0)
{
return v_i_3684_;
}
else
{
uint8_t v___x_3691_; uint32_t v___x_3692_; uint32_t v___x_3700_; uint8_t v___x_3701_; 
v___x_3691_ = lean_byte_array_uget(v_a_3683_, v_i_3684_);
v___x_3692_ = lean_uint8_to_uint32(v___x_3691_);
v___x_3700_ = 33;
v___x_3701_ = lean_uint32_dec_le(v___x_3700_, v___x_3692_);
if (v___x_3701_ == 0)
{
goto v___jp_3693_;
}
else
{
uint32_t v___x_3702_; uint8_t v___x_3703_; 
v___x_3702_ = 126;
v___x_3703_ = lean_uint32_dec_le(v___x_3692_, v___x_3702_);
if (v___x_3703_ == 0)
{
goto v___jp_3693_;
}
else
{
goto v___jp_3686_;
}
}
v___jp_3693_:
{
uint32_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3694_ = 128;
v___x_3695_ = lean_uint32_dec_le(v___x_3694_, v___x_3692_);
if (v___x_3695_ == 0)
{
uint32_t v___x_3696_; uint8_t v___x_3697_; 
v___x_3696_ = 32;
v___x_3697_ = lean_uint32_dec_eq(v___x_3692_, v___x_3696_);
if (v___x_3697_ == 0)
{
uint32_t v___x_3698_; uint8_t v___x_3699_; 
v___x_3698_ = 9;
v___x_3699_ = lean_uint32_dec_eq(v___x_3692_, v___x_3698_);
if (v___x_3699_ == 0)
{
return v_i_3684_;
}
else
{
goto v___jp_3686_;
}
}
else
{
goto v___jp_3686_;
}
}
else
{
goto v___jp_3686_;
}
}
}
v___jp_3686_:
{
size_t v___x_3687_; size_t v___x_3688_; 
v___x_3687_ = ((size_t)1ULL);
v___x_3688_ = lean_usize_add(v_i_3684_, v___x_3687_);
v_i_3684_ = v___x_3688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object* v_a_3704_, lean_object* v_i_3705_, lean_object* v_stop_3706_){
_start:
{
size_t v_i_boxed_3707_; size_t v_stop_boxed_3708_; size_t v_res_3709_; lean_object* v_r_3710_; 
v_i_boxed_3707_ = lean_unbox_usize(v_i_3705_);
lean_dec(v_i_3705_);
v_stop_boxed_3708_ = lean_unbox_usize(v_stop_3706_);
lean_dec(v_stop_3706_);
v_res_3709_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_3704_, v_i_boxed_3707_, v_stop_boxed_3708_);
lean_dec_ref(v_a_3704_);
v_r_3710_ = lean_box_usize(v_res_3709_);
return v_r_3710_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object* v_limits_3712_, lean_object* v_a_3713_){
_start:
{
lean_object* v_pos_3715_; lean_object* v_pos_3719_; lean_object* v_pos_3723_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v_pos_3729_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3817_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v_lower_3843_; lean_object* v_upper_3844_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v_array_3897_; lean_object* v_idx_3898_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v___y_3906_; lean_object* v___y_3907_; lean_object* v___y_3908_; lean_object* v___y_3918_; lean_object* v___y_3919_; lean_object* v___y_3920_; lean_object* v___y_3921_; lean_object* v___y_3922_; lean_object* v___y_3923_; lean_object* v___y_3924_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v___y_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3948_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___y_3951_; lean_object* v_array_3952_; lean_object* v_idx_3953_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v___y_3970_; lean_object* v___y_3971_; uint32_t v___y_3972_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v___y_3982_; lean_object* v___y_3983_; uint32_t v___y_3984_; lean_object* v___y_3985_; lean_object* v___y_3986_; lean_object* v___y_3992_; lean_object* v___y_3993_; lean_object* v___y_3994_; lean_object* v___y_3995_; lean_object* v___y_3996_; lean_object* v___y_3997_; lean_object* v_lower_3998_; lean_object* v_upper_3999_; lean_object* v___y_4042_; lean_object* v___y_4043_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v___y_4048_; lean_object* v___y_4049_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4055_; lean_object* v___y_4056_; lean_object* v___y_4057_; lean_object* v___y_4058_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4082_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v_pos_4098_; lean_object* v_pos_4108_; lean_object* v_array_4130_; lean_object* v_idx_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; 
v_array_4130_ = lean_ctor_get(v_a_3713_, 0);
v_idx_4131_ = lean_ctor_get(v_a_3713_, 1);
v___x_4132_ = lean_byte_array_size(v_array_4130_);
v___x_4133_ = lean_nat_dec_lt(v_idx_4131_, v___x_4132_);
if (v___x_4133_ == 0)
{
v_pos_4098_ = v_a_3713_;
goto v___jp_4097_;
}
else
{
uint8_t v___x_4134_; uint8_t v___x_4135_; uint8_t v___x_4136_; 
v___x_4134_ = lean_byte_array_fget(v_array_4130_, v_idx_4131_);
v___x_4135_ = 13;
v___x_4136_ = lean_uint8_dec_eq(v___x_4134_, v___x_4135_);
if (v___x_4136_ == 0)
{
uint8_t v___x_4137_; uint8_t v___x_4138_; 
v___x_4137_ = 10;
v___x_4138_ = lean_uint8_dec_eq(v___x_4134_, v___x_4137_);
if (v___x_4138_ == 0)
{
v_pos_4098_ = v_a_3713_;
goto v___jp_4097_;
}
else
{
v_pos_4108_ = v_a_3713_;
goto v___jp_4107_;
}
}
else
{
v_pos_4108_ = v_a_3713_;
goto v___jp_4107_;
}
}
v___jp_3714_:
{
lean_object* v___x_3716_; lean_object* v___x_3717_; 
v___x_3716_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3717_, 0, v_pos_3715_);
lean_ctor_set(v___x_3717_, 1, v___x_3716_);
return v___x_3717_;
}
v___jp_3718_:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; 
v___x_3720_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3721_, 0, v_pos_3719_);
lean_ctor_set(v___x_3721_, 1, v___x_3720_);
return v___x_3721_;
}
v___jp_3722_:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; 
v___x_3724_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3725_, 0, v_pos_3723_);
lean_ctor_set(v___x_3725_, 1, v___x_3724_);
return v___x_3725_;
}
v___jp_3726_:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; 
lean_inc_ref(v___y_3728_);
v___x_3730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3730_, 0, v___y_3728_);
v___x_3731_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3712_, v___x_3730_, v_pos_3729_);
lean_dec_ref_known(v___x_3730_, 1);
if (lean_ptr_tag(v___x_3731_) == 0)
{
lean_object* v_pos_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; 
v_pos_3732_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_pos_3732_);
lean_dec_ref_known(v___x_3731_, 2);
v___x_3733_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3734_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3733_, v_pos_3732_);
if (lean_ptr_tag(v___x_3734_) == 0)
{
lean_object* v_pos_3735_; lean_object* v___x_3737_; uint8_t v_isShared_3738_; uint8_t v_isSharedCheck_3778_; 
v_pos_3735_ = lean_ctor_get(v___x_3734_, 0);
v_isSharedCheck_3778_ = !lean_is_exclusive(v___x_3734_);
if (v_isSharedCheck_3778_ == 0)
{
lean_object* v_unused_3779_; 
v_unused_3779_ = lean_ctor_get(v___x_3734_, 1);
lean_dec(v_unused_3779_);
v___x_3737_ = v___x_3734_;
v_isShared_3738_ = v_isSharedCheck_3778_;
goto v_resetjp_3736_;
}
else
{
lean_inc(v_pos_3735_);
lean_dec(v___x_3734_);
v___x_3737_ = lean_box(0);
v_isShared_3738_ = v_isSharedCheck_3778_;
goto v_resetjp_3736_;
}
v_resetjp_3736_:
{
lean_object* v_byteArray_3739_; lean_object* v_start_3740_; lean_object* v_stop_3741_; lean_object* v___x_3743_; uint8_t v_isShared_3744_; uint8_t v_isSharedCheck_3777_; 
v_byteArray_3739_ = lean_ctor_get(v___y_3727_, 0);
v_start_3740_ = lean_ctor_get(v___y_3727_, 1);
v_stop_3741_ = lean_ctor_get(v___y_3727_, 2);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___y_3727_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3743_ = v___y_3727_;
v_isShared_3744_ = v_isSharedCheck_3777_;
goto v_resetjp_3742_;
}
else
{
lean_inc(v_stop_3741_);
lean_inc(v_start_3740_);
lean_inc(v_byteArray_3739_);
lean_dec(v___y_3727_);
v___x_3743_ = lean_box(0);
v_isShared_3744_ = v_isSharedCheck_3777_;
goto v_resetjp_3742_;
}
v_resetjp_3742_:
{
lean_object* v___x_3745_; uint8_t v___x_3746_; 
v___x_3745_ = l_ByteArray_extract(v_byteArray_3739_, v_start_3740_, v_stop_3741_);
lean_dec(v_stop_3741_);
lean_dec(v_start_3740_);
v___x_3746_ = lean_string_validate_utf8(v___x_3745_);
if (v___x_3746_ == 0)
{
lean_object* v___x_3747_; lean_object* v___x_3749_; 
lean_dec_ref(v___x_3745_);
lean_del_object(v___x_3743_);
lean_dec_ref(v_byteArray_3739_);
lean_dec_ref(v___y_3728_);
v___x_3747_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3738_ == 0)
{
lean_ctor_set_tag(v___x_3737_, 1);
lean_ctor_set(v___x_3737_, 1, v___x_3747_);
v___x_3749_ = v___x_3737_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v_pos_3735_);
lean_ctor_set(v_reuseFailAlloc_3750_, 1, v___x_3747_);
v___x_3749_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
return v___x_3749_;
}
}
else
{
lean_object* v_start_3751_; lean_object* v_stop_3752_; lean_object* v___x_3754_; uint8_t v_isShared_3755_; uint8_t v_isSharedCheck_3775_; 
v_start_3751_ = lean_ctor_get(v___y_3728_, 1);
v_stop_3752_ = lean_ctor_get(v___y_3728_, 2);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___y_3728_);
if (v_isSharedCheck_3775_ == 0)
{
lean_object* v_unused_3776_; 
v_unused_3776_ = lean_ctor_get(v___y_3728_, 0);
lean_dec(v_unused_3776_);
v___x_3754_ = v___y_3728_;
v_isShared_3755_ = v_isSharedCheck_3775_;
goto v_resetjp_3753_;
}
else
{
lean_inc(v_stop_3752_);
lean_inc(v_start_3751_);
lean_dec(v___y_3728_);
v___x_3754_ = lean_box(0);
v_isShared_3755_ = v_isSharedCheck_3775_;
goto v_resetjp_3753_;
}
v_resetjp_3753_:
{
lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3763_; 
v___x_3756_ = lean_string_from_utf8_unchecked(v___x_3745_);
v___x_3757_ = l_ByteArray_extract(v_byteArray_3739_, v_start_3751_, v_stop_3752_);
lean_dec(v_stop_3752_);
lean_dec(v_start_3751_);
lean_dec_ref(v_byteArray_3739_);
v___x_3758_ = lean_unsigned_to_nat(0u);
v___x_3759_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_3760_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_3757_, v___x_3758_, v___x_3759_);
lean_dec_ref(v___x_3757_);
v___x_3761_ = lean_string_utf8_byte_size(v___x_3760_);
lean_inc_ref(v___x_3760_);
if (v_isShared_3755_ == 0)
{
lean_ctor_set(v___x_3754_, 2, v___x_3761_);
lean_ctor_set(v___x_3754_, 1, v___x_3758_);
lean_ctor_set(v___x_3754_, 0, v___x_3760_);
v___x_3763_ = v___x_3754_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v___x_3760_);
lean_ctor_set(v_reuseFailAlloc_3774_, 1, v___x_3758_);
lean_ctor_set(v_reuseFailAlloc_3774_, 2, v___x_3761_);
v___x_3763_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
lean_object* v___x_3764_; lean_object* v___x_3766_; 
v___x_3764_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_3763_, v___x_3761_);
lean_dec_ref(v___x_3763_);
if (v_isShared_3744_ == 0)
{
lean_ctor_set(v___x_3743_, 2, v___x_3764_);
lean_ctor_set(v___x_3743_, 1, v___x_3758_);
lean_ctor_set(v___x_3743_, 0, v___x_3760_);
v___x_3766_ = v___x_3743_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v___x_3760_);
lean_ctor_set(v_reuseFailAlloc_3773_, 1, v___x_3758_);
lean_ctor_set(v_reuseFailAlloc_3773_, 2, v___x_3764_);
v___x_3766_ = v_reuseFailAlloc_3773_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
v___x_3767_ = l_String_Slice_toString(v___x_3766_);
lean_dec_ref(v___x_3766_);
v___x_3768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3768_, 0, v___x_3756_);
lean_ctor_set(v___x_3768_, 1, v___x_3767_);
v___x_3769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3768_);
if (v_isShared_3738_ == 0)
{
lean_ctor_set(v___x_3737_, 1, v___x_3769_);
v___x_3771_ = v___x_3737_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_pos_3735_);
lean_ctor_set(v_reuseFailAlloc_3772_, 1, v___x_3769_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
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
lean_object* v_pos_3780_; lean_object* v_err_3781_; lean_object* v___x_3783_; uint8_t v_isShared_3784_; uint8_t v_isSharedCheck_3788_; 
lean_dec_ref(v___y_3728_);
lean_dec_ref(v___y_3727_);
v_pos_3780_ = lean_ctor_get(v___x_3734_, 0);
v_err_3781_ = lean_ctor_get(v___x_3734_, 1);
v_isSharedCheck_3788_ = !lean_is_exclusive(v___x_3734_);
if (v_isSharedCheck_3788_ == 0)
{
v___x_3783_ = v___x_3734_;
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
else
{
lean_inc(v_err_3781_);
lean_inc(v_pos_3780_);
lean_dec(v___x_3734_);
v___x_3783_ = lean_box(0);
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
v_resetjp_3782_:
{
lean_object* v___x_3786_; 
if (v_isShared_3784_ == 0)
{
v___x_3786_ = v___x_3783_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_pos_3780_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_err_3781_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
return v___x_3786_;
}
}
}
}
else
{
lean_object* v_pos_3789_; lean_object* v_err_3790_; lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3797_; 
lean_dec_ref(v___y_3728_);
lean_dec_ref(v___y_3727_);
v_pos_3789_ = lean_ctor_get(v___x_3731_, 0);
v_err_3790_ = lean_ctor_get(v___x_3731_, 1);
v_isSharedCheck_3797_ = !lean_is_exclusive(v___x_3731_);
if (v_isSharedCheck_3797_ == 0)
{
v___x_3792_ = v___x_3731_;
v_isShared_3793_ = v_isSharedCheck_3797_;
goto v_resetjp_3791_;
}
else
{
lean_inc(v_err_3790_);
lean_inc(v_pos_3789_);
lean_dec(v___x_3731_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3797_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v___x_3795_; 
if (v_isShared_3793_ == 0)
{
v___x_3795_ = v___x_3792_;
goto v_reusejp_3794_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v_pos_3789_);
lean_ctor_set(v_reuseFailAlloc_3796_, 1, v_err_3790_);
v___x_3795_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3794_;
}
v_reusejp_3794_:
{
return v___x_3795_;
}
}
}
}
v___jp_3798_:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; uint8_t v___x_3805_; 
lean_inc(v___y_3802_);
lean_inc_ref(v___y_3800_);
v___x_3803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3803_, 0, v___y_3800_);
lean_ctor_set(v___x_3803_, 1, v___y_3802_);
v___x_3804_ = lean_byte_array_size(v___y_3800_);
v___x_3805_ = lean_nat_dec_lt(v___y_3802_, v___x_3804_);
if (v___x_3805_ == 0)
{
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3800_);
v___y_3727_ = v___y_3799_;
v___y_3728_ = v___y_3801_;
v_pos_3729_ = v___x_3803_;
goto v___jp_3726_;
}
else
{
uint8_t v___x_3806_; uint32_t v___x_3807_; uint32_t v___x_3808_; uint8_t v___x_3809_; 
v___x_3806_ = lean_byte_array_fget(v___y_3800_, v___y_3802_);
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3800_);
v___x_3807_ = lean_uint8_to_uint32(v___x_3806_);
v___x_3808_ = 32;
v___x_3809_ = lean_uint32_dec_eq(v___x_3807_, v___x_3808_);
if (v___x_3809_ == 0)
{
uint32_t v___x_3810_; uint8_t v___x_3811_; 
v___x_3810_ = 9;
v___x_3811_ = lean_uint32_dec_eq(v___x_3807_, v___x_3810_);
if (v___x_3811_ == 0)
{
v___y_3727_ = v___y_3799_;
v___y_3728_ = v___y_3801_;
v_pos_3729_ = v___x_3803_;
goto v___jp_3726_;
}
else
{
lean_dec_ref(v___y_3801_);
lean_dec_ref(v___y_3799_);
v_pos_3723_ = v___x_3803_;
goto v___jp_3722_;
}
}
else
{
lean_dec_ref(v___y_3801_);
lean_dec_ref(v___y_3799_);
v_pos_3723_ = v___x_3803_;
goto v___jp_3722_;
}
}
}
v___jp_3812_:
{
lean_object* v___x_3818_; uint8_t v___x_3819_; 
v___x_3818_ = lean_byte_array_size(v___y_3814_);
v___x_3819_ = lean_nat_dec_le(v___x_3818_, v___y_3817_);
if (v___x_3819_ == 0)
{
lean_dec(v___y_3816_);
v___y_3799_ = v___y_3813_;
v___y_3800_ = v___y_3814_;
v___y_3801_ = v___y_3815_;
v___y_3802_ = v___y_3817_;
goto v___jp_3798_;
}
else
{
uint8_t v___x_3820_; 
v___x_3820_ = lean_nat_dec_lt(v___y_3817_, v___y_3816_);
lean_dec(v___y_3816_);
if (v___x_3820_ == 0)
{
v___y_3799_ = v___y_3813_;
v___y_3800_ = v___y_3814_;
v___y_3801_ = v___y_3815_;
v___y_3802_ = v___y_3817_;
goto v___jp_3798_;
}
else
{
lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; 
lean_dec_ref(v___y_3815_);
lean_dec_ref(v___y_3813_);
v___x_3821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3821_, 0, v___y_3814_);
lean_ctor_set(v___x_3821_, 1, v___y_3817_);
v___x_3822_ = lean_box(0);
v___x_3823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3821_);
lean_ctor_set(v___x_3823_, 1, v___x_3822_);
return v___x_3823_;
}
}
}
v___jp_3824_:
{
uint8_t v___x_3831_; 
v___x_3831_ = lean_nat_dec_le(v___y_3829_, v___y_3830_);
if (v___x_3831_ == 0)
{
lean_dec(v___y_3830_);
v___y_3813_ = v___y_3825_;
v___y_3814_ = v___y_3826_;
v___y_3815_ = v___y_3827_;
v___y_3816_ = v___y_3828_;
v___y_3817_ = v___y_3829_;
goto v___jp_3812_;
}
else
{
lean_object* v___x_3832_; uint8_t v___x_3833_; 
v___x_3832_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3833_ = lean_nat_dec_lt(v___y_3830_, v___x_3832_);
if (v___x_3833_ == 0)
{
lean_dec(v___y_3830_);
v___y_3813_ = v___y_3825_;
v___y_3814_ = v___y_3826_;
v___y_3815_ = v___y_3827_;
v___y_3816_ = v___y_3828_;
v___y_3817_ = v___y_3829_;
goto v___jp_3812_;
}
else
{
size_t v___x_3834_; size_t v___x_3835_; size_t v___x_3836_; lean_object* v___x_3837_; 
v___x_3834_ = lean_usize_of_nat(v___y_3829_);
lean_dec(v___y_3829_);
v___x_3835_ = lean_usize_of_nat(v___y_3830_);
lean_dec(v___y_3830_);
v___x_3836_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3826_, v___x_3834_, v___x_3835_);
v___x_3837_ = lean_usize_to_nat(v___x_3836_);
v___y_3813_ = v___y_3825_;
v___y_3814_ = v___y_3826_;
v___y_3815_ = v___y_3827_;
v___y_3816_ = v___y_3828_;
v___y_3817_ = v___x_3837_;
goto v___jp_3812_;
}
}
}
v___jp_3838_:
{
lean_object* v___x_3845_; lean_object* v_stop_3846_; lean_object* v___x_3847_; uint8_t v___x_3848_; 
lean_inc_ref(v___y_3840_);
v___x_3845_ = l_ByteArray_toByteSlice(v___y_3840_, v_lower_3843_, v_upper_3844_);
v_stop_3846_ = lean_nat_add(v___y_3842_, v___y_3841_);
v___x_3847_ = lean_byte_array_size(v___y_3840_);
v___x_3848_ = lean_nat_dec_le(v_stop_3846_, v___x_3847_);
if (v___x_3848_ == 0)
{
v___y_3825_ = v___y_3839_;
v___y_3826_ = v___y_3840_;
v___y_3827_ = v___x_3845_;
v___y_3828_ = v_stop_3846_;
v___y_3829_ = v___y_3842_;
v___y_3830_ = v___x_3847_;
goto v___jp_3824_;
}
else
{
lean_inc(v_stop_3846_);
v___y_3825_ = v___y_3839_;
v___y_3826_ = v___y_3840_;
v___y_3827_ = v___x_3845_;
v___y_3828_ = v_stop_3846_;
v___y_3829_ = v___y_3842_;
v___y_3830_ = v_stop_3846_;
goto v___jp_3824_;
}
}
v___jp_3849_:
{
uint8_t v___x_3856_; 
v___x_3856_ = lean_nat_dec_le(v___y_3854_, v___y_3853_);
if (v___x_3856_ == 0)
{
v___y_3839_ = v___y_3850_;
v___y_3840_ = v___y_3851_;
v___y_3841_ = v___y_3852_;
v___y_3842_ = v___y_3854_;
v_lower_3843_ = v___y_3855_;
v_upper_3844_ = v___y_3853_;
goto v___jp_3838_;
}
else
{
lean_dec(v___y_3853_);
lean_inc(v___y_3854_);
v___y_3839_ = v___y_3850_;
v___y_3840_ = v___y_3851_;
v___y_3841_ = v___y_3852_;
v___y_3842_ = v___y_3854_;
v_lower_3843_ = v___y_3855_;
v_upper_3844_ = v___y_3854_;
goto v___jp_3838_;
}
}
v___jp_3857_:
{
lean_object* v___x_3863_; lean_object* v___x_3864_; uint8_t v___x_3865_; 
v___x_3863_ = lean_unsigned_to_nat(0u);
v___x_3864_ = lean_byte_array_size(v___y_3859_);
v___x_3865_ = lean_nat_dec_le(v___y_3861_, v___x_3863_);
if (v___x_3865_ == 0)
{
v___y_3850_ = v___y_3858_;
v___y_3851_ = v___y_3859_;
v___y_3852_ = v___y_3860_;
v___y_3853_ = v___x_3864_;
v___y_3854_ = v___y_3862_;
v___y_3855_ = v___y_3861_;
goto v___jp_3849_;
}
else
{
lean_dec(v___y_3861_);
v___y_3850_ = v___y_3858_;
v___y_3851_ = v___y_3859_;
v___y_3852_ = v___y_3860_;
v___y_3853_ = v___x_3864_;
v___y_3854_ = v___y_3862_;
v___y_3855_ = v___x_3863_;
goto v___jp_3849_;
}
}
v___jp_3866_:
{
lean_object* v___x_3873_; uint8_t v___x_3874_; 
v___x_3873_ = lean_byte_array_size(v___y_3868_);
v___x_3874_ = lean_nat_dec_le(v___x_3873_, v___y_3872_);
if (v___x_3874_ == 0)
{
lean_dec(v___y_3870_);
v___y_3858_ = v___y_3867_;
v___y_3859_ = v___y_3868_;
v___y_3860_ = v___y_3869_;
v___y_3861_ = v___y_3871_;
v___y_3862_ = v___y_3872_;
goto v___jp_3857_;
}
else
{
uint8_t v___x_3875_; 
v___x_3875_ = lean_nat_dec_lt(v___y_3872_, v___y_3870_);
lean_dec(v___y_3870_);
if (v___x_3875_ == 0)
{
v___y_3858_ = v___y_3867_;
v___y_3859_ = v___y_3868_;
v___y_3860_ = v___y_3869_;
v___y_3861_ = v___y_3871_;
v___y_3862_ = v___y_3872_;
goto v___jp_3857_;
}
else
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; 
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3867_);
v___x_3876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3876_, 0, v___y_3868_);
lean_ctor_set(v___x_3876_, 1, v___y_3872_);
v___x_3877_ = lean_box(0);
v___x_3878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3878_, 0, v___x_3876_);
lean_ctor_set(v___x_3878_, 1, v___x_3877_);
return v___x_3878_;
}
}
}
v___jp_3879_:
{
uint8_t v___x_3886_; 
v___x_3886_ = lean_nat_dec_le(v___y_3884_, v___y_3885_);
if (v___x_3886_ == 0)
{
lean_dec(v___y_3885_);
lean_inc(v___y_3884_);
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___y_3883_;
v___y_3871_ = v___y_3884_;
v___y_3872_ = v___y_3884_;
goto v___jp_3866_;
}
else
{
lean_object* v___x_3887_; uint8_t v___x_3888_; 
v___x_3887_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3888_ = lean_nat_dec_lt(v___y_3885_, v___x_3887_);
if (v___x_3888_ == 0)
{
lean_dec(v___y_3885_);
lean_inc(v___y_3884_);
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___y_3883_;
v___y_3871_ = v___y_3884_;
v___y_3872_ = v___y_3884_;
goto v___jp_3866_;
}
else
{
size_t v___x_3889_; size_t v___x_3890_; size_t v___x_3891_; lean_object* v___x_3892_; 
v___x_3889_ = lean_usize_of_nat(v___y_3884_);
v___x_3890_ = lean_usize_of_nat(v___y_3885_);
lean_dec(v___y_3885_);
v___x_3891_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_3881_, v___x_3889_, v___x_3890_);
v___x_3892_ = lean_usize_to_nat(v___x_3891_);
v___y_3867_ = v___y_3880_;
v___y_3868_ = v___y_3881_;
v___y_3869_ = v___y_3882_;
v___y_3870_ = v___y_3883_;
v___y_3871_ = v___y_3884_;
v___y_3872_ = v___x_3892_;
goto v___jp_3866_;
}
}
}
v___jp_3893_:
{
lean_object* v_stop_3899_; lean_object* v___x_3900_; uint8_t v___x_3901_; 
v_stop_3899_ = lean_nat_add(v_idx_3898_, v___y_3896_);
v___x_3900_ = lean_byte_array_size(v_array_3897_);
v___x_3901_ = lean_nat_dec_le(v_stop_3899_, v___x_3900_);
if (v___x_3901_ == 0)
{
v___y_3880_ = v___y_3894_;
v___y_3881_ = v_array_3897_;
v___y_3882_ = v___y_3895_;
v___y_3883_ = v_stop_3899_;
v___y_3884_ = v_idx_3898_;
v___y_3885_ = v___x_3900_;
goto v___jp_3879_;
}
else
{
lean_inc(v_stop_3899_);
v___y_3880_ = v___y_3894_;
v___y_3881_ = v_array_3897_;
v___y_3882_ = v___y_3895_;
v___y_3883_ = v_stop_3899_;
v___y_3884_ = v_idx_3898_;
v___y_3885_ = v_stop_3899_;
goto v___jp_3879_;
}
}
v___jp_3902_:
{
uint8_t v___x_3909_; 
v___x_3909_ = lean_nat_dec_lt(v___y_3905_, v___y_3907_);
lean_dec(v___y_3907_);
if (v___x_3909_ == 0)
{
v___y_3894_ = v___y_3903_;
v___y_3895_ = v___y_3904_;
v___y_3896_ = v___y_3908_;
v_array_3897_ = v___y_3906_;
v_idx_3898_ = v___y_3905_;
goto v___jp_3893_;
}
else
{
lean_object* v___x_3910_; uint8_t v___x_3911_; uint32_t v___x_3912_; uint32_t v___x_3913_; uint8_t v___x_3914_; 
lean_inc(v___y_3905_);
lean_inc_ref(v___y_3906_);
v___x_3910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3910_, 0, v___y_3906_);
lean_ctor_set(v___x_3910_, 1, v___y_3905_);
v___x_3911_ = lean_byte_array_fget(v___y_3906_, v___y_3905_);
v___x_3912_ = lean_uint8_to_uint32(v___x_3911_);
v___x_3913_ = 32;
v___x_3914_ = lean_uint32_dec_eq(v___x_3912_, v___x_3913_);
if (v___x_3914_ == 0)
{
uint32_t v___x_3915_; uint8_t v___x_3916_; 
v___x_3915_ = 9;
v___x_3916_ = lean_uint32_dec_eq(v___x_3912_, v___x_3915_);
if (v___x_3916_ == 0)
{
lean_dec_ref_known(v___x_3910_, 2);
v___y_3894_ = v___y_3903_;
v___y_3895_ = v___y_3904_;
v___y_3896_ = v___y_3908_;
v_array_3897_ = v___y_3906_;
v_idx_3898_ = v___y_3905_;
goto v___jp_3893_;
}
else
{
lean_dec_ref(v___y_3906_);
lean_dec(v___y_3905_);
lean_dec_ref(v___y_3903_);
v_pos_3719_ = v___x_3910_;
goto v___jp_3718_;
}
}
else
{
lean_dec_ref(v___y_3906_);
lean_dec(v___y_3905_);
lean_dec_ref(v___y_3903_);
v_pos_3719_ = v___x_3910_;
goto v___jp_3718_;
}
}
}
v___jp_3917_:
{
uint8_t v___x_3925_; 
v___x_3925_ = lean_nat_dec_le(v___y_3921_, v___y_3924_);
if (v___x_3925_ == 0)
{
lean_dec(v___y_3922_);
v___y_3903_ = v___y_3918_;
v___y_3904_ = v___y_3919_;
v___y_3905_ = v___y_3924_;
v___y_3906_ = v___y_3920_;
v___y_3907_ = v___y_3921_;
v___y_3908_ = v___y_3923_;
goto v___jp_3902_;
}
else
{
uint8_t v___x_3926_; 
v___x_3926_ = lean_nat_dec_lt(v___y_3924_, v___y_3922_);
lean_dec(v___y_3922_);
if (v___x_3926_ == 0)
{
v___y_3903_ = v___y_3918_;
v___y_3904_ = v___y_3919_;
v___y_3905_ = v___y_3924_;
v___y_3906_ = v___y_3920_;
v___y_3907_ = v___y_3921_;
v___y_3908_ = v___y_3923_;
goto v___jp_3902_;
}
else
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; 
lean_dec(v___y_3921_);
lean_dec_ref(v___y_3918_);
v___x_3927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___y_3920_);
lean_ctor_set(v___x_3927_, 1, v___y_3924_);
v___x_3928_ = lean_box(0);
v___x_3929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3929_, 0, v___x_3927_);
lean_ctor_set(v___x_3929_, 1, v___x_3928_);
return v___x_3929_;
}
}
}
v___jp_3930_:
{
uint8_t v___x_3940_; 
v___x_3940_ = lean_nat_dec_lt(v___y_3932_, v___y_3939_);
lean_dec(v___y_3932_);
if (v___x_3940_ == 0)
{
lean_dec(v___y_3939_);
v___y_3918_ = v___y_3933_;
v___y_3919_ = v___y_3934_;
v___y_3920_ = v___y_3935_;
v___y_3921_ = v___y_3936_;
v___y_3922_ = v___y_3938_;
v___y_3923_ = v___y_3937_;
v___y_3924_ = v___y_3931_;
goto v___jp_3917_;
}
else
{
lean_object* v___x_3941_; uint8_t v___x_3942_; 
v___x_3941_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3942_ = lean_nat_dec_lt(v___y_3939_, v___x_3941_);
if (v___x_3942_ == 0)
{
lean_dec(v___y_3939_);
v___y_3918_ = v___y_3933_;
v___y_3919_ = v___y_3934_;
v___y_3920_ = v___y_3935_;
v___y_3921_ = v___y_3936_;
v___y_3922_ = v___y_3938_;
v___y_3923_ = v___y_3937_;
v___y_3924_ = v___y_3931_;
goto v___jp_3917_;
}
else
{
size_t v___x_3943_; size_t v___x_3944_; size_t v___x_3945_; lean_object* v___x_3946_; 
v___x_3943_ = lean_usize_of_nat(v___y_3931_);
lean_dec(v___y_3931_);
v___x_3944_ = lean_usize_of_nat(v___y_3939_);
lean_dec(v___y_3939_);
v___x_3945_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3935_, v___x_3943_, v___x_3944_);
v___x_3946_ = lean_usize_to_nat(v___x_3945_);
v___y_3918_ = v___y_3933_;
v___y_3919_ = v___y_3934_;
v___y_3920_ = v___y_3935_;
v___y_3921_ = v___y_3936_;
v___y_3922_ = v___y_3938_;
v___y_3923_ = v___y_3937_;
v___y_3924_ = v___x_3946_;
goto v___jp_3917_;
}
}
}
v___jp_3947_:
{
lean_object* v___x_3954_; uint8_t v___x_3955_; 
v___x_3954_ = lean_byte_array_size(v_array_3952_);
v___x_3955_ = lean_nat_dec_lt(v_idx_3953_, v___x_3954_);
if (v___x_3955_ == 0)
{
lean_object* v___x_3956_; lean_object* v___x_3957_; 
lean_dec(v_idx_3953_);
lean_dec_ref(v_array_3952_);
lean_dec_ref(v___y_3948_);
v___x_3956_ = lean_box(0);
v___x_3957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3957_, 0, v___y_3951_);
lean_ctor_set(v___x_3957_, 1, v___x_3956_);
return v___x_3957_;
}
else
{
uint8_t v___x_3958_; uint8_t v_got_3959_; uint8_t v___x_3960_; 
v___x_3958_ = 58;
v_got_3959_ = lean_byte_array_fget(v_array_3952_, v_idx_3953_);
v___x_3960_ = lean_uint8_dec_eq(v_got_3959_, v___x_3958_);
if (v___x_3960_ == 0)
{
lean_object* v___x_3961_; lean_object* v___x_3962_; 
lean_dec(v_idx_3953_);
lean_dec_ref(v_array_3952_);
lean_dec_ref(v___y_3948_);
v___x_3961_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3962_, 0, v___y_3951_);
lean_ctor_set(v___x_3962_, 1, v___x_3961_);
return v___x_3962_;
}
else
{
lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v_stop_3965_; uint8_t v___x_3966_; 
lean_dec_ref(v___y_3951_);
v___x_3963_ = lean_unsigned_to_nat(1u);
v___x_3964_ = lean_nat_add(v_idx_3953_, v___x_3963_);
v_stop_3965_ = lean_nat_add(v___x_3964_, v___y_3949_);
v___x_3966_ = lean_nat_dec_le(v_stop_3965_, v___x_3954_);
if (v___x_3966_ == 0)
{
v___y_3931_ = v___x_3964_;
v___y_3932_ = v_idx_3953_;
v___y_3933_ = v___y_3948_;
v___y_3934_ = v___y_3949_;
v___y_3935_ = v_array_3952_;
v___y_3936_ = v___x_3954_;
v___y_3937_ = v___y_3950_;
v___y_3938_ = v_stop_3965_;
v___y_3939_ = v___x_3954_;
goto v___jp_3930_;
}
else
{
lean_inc(v_stop_3965_);
v___y_3931_ = v___x_3964_;
v___y_3932_ = v_idx_3953_;
v___y_3933_ = v___y_3948_;
v___y_3934_ = v___y_3949_;
v___y_3935_ = v_array_3952_;
v___y_3936_ = v___x_3954_;
v___y_3937_ = v___y_3950_;
v___y_3938_ = v_stop_3965_;
v___y_3939_ = v_stop_3965_;
goto v___jp_3930_;
}
}
}
}
v___jp_3967_:
{
uint32_t v___x_3975_; uint8_t v___x_3976_; 
v___x_3975_ = 97;
v___x_3976_ = lean_uint32_dec_le(v___x_3975_, v___y_3972_);
if (v___x_3976_ == 0)
{
v___y_3948_ = v___y_3968_;
v___y_3949_ = v___y_3970_;
v___y_3950_ = v___y_3973_;
v___y_3951_ = v___y_3969_;
v_array_3952_ = v___y_3974_;
v_idx_3953_ = v___y_3971_;
goto v___jp_3947_;
}
else
{
uint32_t v___x_3977_; uint8_t v___x_3978_; 
v___x_3977_ = 122;
v___x_3978_ = lean_uint32_dec_le(v___y_3972_, v___x_3977_);
if (v___x_3978_ == 0)
{
v___y_3948_ = v___y_3968_;
v___y_3949_ = v___y_3970_;
v___y_3950_ = v___y_3973_;
v___y_3951_ = v___y_3969_;
v_array_3952_ = v___y_3974_;
v_idx_3953_ = v___y_3971_;
goto v___jp_3947_;
}
else
{
lean_dec_ref(v___y_3974_);
lean_dec(v___y_3971_);
lean_dec_ref(v___y_3968_);
v_pos_3715_ = v___y_3969_;
goto v___jp_3714_;
}
}
}
v___jp_3979_:
{
uint32_t v___x_3987_; uint8_t v___x_3988_; 
v___x_3987_ = 65;
v___x_3988_ = lean_uint32_dec_le(v___x_3987_, v___y_3984_);
if (v___x_3988_ == 0)
{
v___y_3968_ = v___y_3981_;
v___y_3969_ = v___y_3980_;
v___y_3970_ = v___y_3983_;
v___y_3971_ = v___y_3982_;
v___y_3972_ = v___y_3984_;
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___y_3986_;
goto v___jp_3967_;
}
else
{
uint32_t v___x_3989_; uint8_t v___x_3990_; 
v___x_3989_ = 90;
v___x_3990_ = lean_uint32_dec_le(v___y_3984_, v___x_3989_);
if (v___x_3990_ == 0)
{
v___y_3968_ = v___y_3981_;
v___y_3969_ = v___y_3980_;
v___y_3970_ = v___y_3983_;
v___y_3971_ = v___y_3982_;
v___y_3972_ = v___y_3984_;
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___y_3986_;
goto v___jp_3967_;
}
else
{
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3982_);
lean_dec_ref(v___y_3981_);
v_pos_3715_ = v___y_3980_;
goto v___jp_3714_;
}
}
}
v___jp_3991_:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; uint8_t v___x_4002_; 
lean_inc_ref(v___y_3997_);
v___x_4000_ = l_ByteArray_toByteSlice(v___y_3997_, v_lower_3998_, v_upper_3999_);
v___x_4001_ = l_ByteSlice_size(v___x_4000_);
v___x_4002_ = lean_nat_dec_eq(v___x_4001_, v___y_3995_);
lean_dec(v___x_4001_);
if (v___x_4002_ == 0)
{
v___y_3948_ = v___x_4000_;
v___y_3949_ = v___y_3994_;
v___y_3950_ = v___y_3996_;
v___y_3951_ = v___y_3992_;
v_array_3952_ = v___y_3997_;
v_idx_3953_ = v___y_3993_;
goto v___jp_3947_;
}
else
{
lean_object* v___x_4003_; uint8_t v___x_4004_; 
v___x_4003_ = lean_byte_array_size(v___y_3997_);
v___x_4004_ = lean_nat_dec_lt(v___y_3993_, v___x_4003_);
if (v___x_4004_ == 0)
{
v___y_3948_ = v___x_4000_;
v___y_3949_ = v___y_3994_;
v___y_3950_ = v___y_3996_;
v___y_3951_ = v___y_3992_;
v_array_3952_ = v___y_3997_;
v_idx_3953_ = v___y_3993_;
goto v___jp_3947_;
}
else
{
uint8_t v___x_4005_; uint32_t v___x_4006_; uint32_t v___x_4007_; uint8_t v___x_4008_; 
v___x_4005_ = lean_byte_array_fget(v___y_3997_, v___y_3993_);
v___x_4006_ = lean_uint8_to_uint32(v___x_4005_);
v___x_4007_ = 33;
v___x_4008_ = lean_uint32_dec_eq(v___x_4006_, v___x_4007_);
if (v___x_4008_ == 0)
{
uint32_t v___x_4009_; uint8_t v___x_4010_; 
v___x_4009_ = 35;
v___x_4010_ = lean_uint32_dec_eq(v___x_4006_, v___x_4009_);
if (v___x_4010_ == 0)
{
uint32_t v___x_4011_; uint8_t v___x_4012_; 
v___x_4011_ = 36;
v___x_4012_ = lean_uint32_dec_eq(v___x_4006_, v___x_4011_);
if (v___x_4012_ == 0)
{
uint32_t v___x_4013_; uint8_t v___x_4014_; 
v___x_4013_ = 37;
v___x_4014_ = lean_uint32_dec_eq(v___x_4006_, v___x_4013_);
if (v___x_4014_ == 0)
{
uint32_t v___x_4015_; uint8_t v___x_4016_; 
v___x_4015_ = 38;
v___x_4016_ = lean_uint32_dec_eq(v___x_4006_, v___x_4015_);
if (v___x_4016_ == 0)
{
uint32_t v___x_4017_; uint8_t v___x_4018_; 
v___x_4017_ = 39;
v___x_4018_ = lean_uint32_dec_eq(v___x_4006_, v___x_4017_);
if (v___x_4018_ == 0)
{
uint32_t v___x_4019_; uint8_t v___x_4020_; 
v___x_4019_ = 42;
v___x_4020_ = lean_uint32_dec_eq(v___x_4006_, v___x_4019_);
if (v___x_4020_ == 0)
{
uint32_t v___x_4021_; uint8_t v___x_4022_; 
v___x_4021_ = 43;
v___x_4022_ = lean_uint32_dec_eq(v___x_4006_, v___x_4021_);
if (v___x_4022_ == 0)
{
uint32_t v___x_4023_; uint8_t v___x_4024_; 
v___x_4023_ = 45;
v___x_4024_ = lean_uint32_dec_eq(v___x_4006_, v___x_4023_);
if (v___x_4024_ == 0)
{
uint32_t v___x_4025_; uint8_t v___x_4026_; 
v___x_4025_ = 46;
v___x_4026_ = lean_uint32_dec_eq(v___x_4006_, v___x_4025_);
if (v___x_4026_ == 0)
{
uint32_t v___x_4027_; uint8_t v___x_4028_; 
v___x_4027_ = 94;
v___x_4028_ = lean_uint32_dec_eq(v___x_4006_, v___x_4027_);
if (v___x_4028_ == 0)
{
uint32_t v___x_4029_; uint8_t v___x_4030_; 
v___x_4029_ = 95;
v___x_4030_ = lean_uint32_dec_eq(v___x_4006_, v___x_4029_);
if (v___x_4030_ == 0)
{
uint32_t v___x_4031_; uint8_t v___x_4032_; 
v___x_4031_ = 96;
v___x_4032_ = lean_uint32_dec_eq(v___x_4006_, v___x_4031_);
if (v___x_4032_ == 0)
{
uint32_t v___x_4033_; uint8_t v___x_4034_; 
v___x_4033_ = 124;
v___x_4034_ = lean_uint32_dec_eq(v___x_4006_, v___x_4033_);
if (v___x_4034_ == 0)
{
uint32_t v___x_4035_; uint8_t v___x_4036_; 
v___x_4035_ = 126;
v___x_4036_ = lean_uint32_dec_eq(v___x_4006_, v___x_4035_);
if (v___x_4036_ == 0)
{
uint32_t v___x_4037_; uint8_t v___x_4038_; 
v___x_4037_ = 48;
v___x_4038_ = lean_uint32_dec_le(v___x_4037_, v___x_4006_);
if (v___x_4038_ == 0)
{
v___y_3980_ = v___y_3992_;
v___y_3981_ = v___x_4000_;
v___y_3982_ = v___y_3993_;
v___y_3983_ = v___y_3994_;
v___y_3984_ = v___x_4006_;
v___y_3985_ = v___y_3996_;
v___y_3986_ = v___y_3997_;
goto v___jp_3979_;
}
else
{
uint32_t v___x_4039_; uint8_t v___x_4040_; 
v___x_4039_ = 57;
v___x_4040_ = lean_uint32_dec_le(v___x_4006_, v___x_4039_);
if (v___x_4040_ == 0)
{
v___y_3980_ = v___y_3992_;
v___y_3981_ = v___x_4000_;
v___y_3982_ = v___y_3993_;
v___y_3983_ = v___y_3994_;
v___y_3984_ = v___x_4006_;
v___y_3985_ = v___y_3996_;
v___y_3986_ = v___y_3997_;
goto v___jp_3979_;
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
else
{
lean_dec_ref(v___x_4000_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3993_);
v_pos_3715_ = v___y_3992_;
goto v___jp_3714_;
}
}
}
}
v___jp_4041_:
{
uint8_t v___x_4050_; 
v___x_4050_ = lean_nat_dec_le(v___y_4045_, v___y_4042_);
if (v___x_4050_ == 0)
{
v___y_3992_ = v___y_4043_;
v___y_3993_ = v___y_4045_;
v___y_3994_ = v___y_4044_;
v___y_3995_ = v___y_4046_;
v___y_3996_ = v___y_4047_;
v___y_3997_ = v___y_4048_;
v_lower_3998_ = v___y_4049_;
v_upper_3999_ = v___y_4042_;
goto v___jp_3991_;
}
else
{
lean_dec(v___y_4042_);
lean_inc(v___y_4045_);
v___y_3992_ = v___y_4043_;
v___y_3993_ = v___y_4045_;
v___y_3994_ = v___y_4044_;
v___y_3995_ = v___y_4046_;
v___y_3996_ = v___y_4047_;
v___y_3997_ = v___y_4048_;
v_lower_3998_ = v___y_4049_;
v_upper_3999_ = v___y_4045_;
goto v___jp_3991_;
}
}
v___jp_4051_:
{
uint8_t v___x_4059_; 
v___x_4059_ = lean_nat_dec_eq(v___y_4053_, v___y_4058_);
if (v___x_4059_ == 0)
{
lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; uint8_t v___x_4063_; 
lean_dec_ref(v___y_4054_);
lean_inc(v___y_4053_);
lean_inc_ref(v___y_4057_);
v___x_4060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4060_, 0, v___y_4057_);
lean_ctor_set(v___x_4060_, 1, v___y_4053_);
v___x_4061_ = lean_unsigned_to_nat(0u);
v___x_4062_ = lean_byte_array_size(v___y_4057_);
v___x_4063_ = lean_nat_dec_le(v___y_4058_, v___x_4061_);
if (v___x_4063_ == 0)
{
v___y_4042_ = v___x_4062_;
v___y_4043_ = v___x_4060_;
v___y_4044_ = v___y_4052_;
v___y_4045_ = v___y_4053_;
v___y_4046_ = v___y_4055_;
v___y_4047_ = v___y_4056_;
v___y_4048_ = v___y_4057_;
v___y_4049_ = v___y_4058_;
goto v___jp_4041_;
}
else
{
lean_dec(v___y_4058_);
v___y_4042_ = v___x_4062_;
v___y_4043_ = v___x_4060_;
v___y_4044_ = v___y_4052_;
v___y_4045_ = v___y_4053_;
v___y_4046_ = v___y_4055_;
v___y_4047_ = v___y_4056_;
v___y_4048_ = v___y_4057_;
v___y_4049_ = v___x_4061_;
goto v___jp_4041_;
}
}
else
{
lean_object* v___x_4064_; lean_object* v___x_4065_; 
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
lean_dec(v___y_4053_);
v___x_4064_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4065_, 0, v___y_4054_);
lean_ctor_set(v___x_4065_, 1, v___x_4064_);
return v___x_4065_;
}
}
v___jp_4066_:
{
lean_object* v___x_4075_; uint8_t v___x_4076_; 
v___x_4075_ = lean_byte_array_size(v___y_4072_);
v___x_4076_ = lean_nat_dec_le(v___x_4075_, v___y_4074_);
if (v___x_4076_ == 0)
{
lean_dec(v___y_4070_);
v___y_4052_ = v___y_4067_;
v___y_4053_ = v___y_4074_;
v___y_4054_ = v___y_4068_;
v___y_4055_ = v___y_4069_;
v___y_4056_ = v___y_4071_;
v___y_4057_ = v___y_4072_;
v___y_4058_ = v___y_4073_;
goto v___jp_4051_;
}
else
{
uint8_t v___x_4077_; 
v___x_4077_ = lean_nat_dec_lt(v___y_4074_, v___y_4070_);
lean_dec(v___y_4070_);
if (v___x_4077_ == 0)
{
v___y_4052_ = v___y_4067_;
v___y_4053_ = v___y_4074_;
v___y_4054_ = v___y_4068_;
v___y_4055_ = v___y_4069_;
v___y_4056_ = v___y_4071_;
v___y_4057_ = v___y_4072_;
v___y_4058_ = v___y_4073_;
goto v___jp_4051_;
}
else
{
lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; 
lean_dec(v___y_4073_);
lean_dec_ref(v___y_4068_);
v___x_4078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4078_, 0, v___y_4072_);
lean_ctor_set(v___x_4078_, 1, v___y_4074_);
v___x_4079_ = lean_box(0);
v___x_4080_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4078_);
lean_ctor_set(v___x_4080_, 1, v___x_4079_);
return v___x_4080_;
}
}
}
v___jp_4081_:
{
uint8_t v___x_4090_; 
v___x_4090_ = lean_nat_dec_le(v___y_4088_, v___y_4089_);
if (v___x_4090_ == 0)
{
lean_dec(v___y_4089_);
lean_inc(v___y_4088_);
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___y_4086_;
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___y_4088_;
goto v___jp_4066_;
}
else
{
lean_object* v___x_4091_; uint8_t v___x_4092_; 
v___x_4091_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4092_ = lean_nat_dec_lt(v___y_4089_, v___x_4091_);
if (v___x_4092_ == 0)
{
lean_dec(v___y_4089_);
lean_inc(v___y_4088_);
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___y_4086_;
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___y_4088_;
goto v___jp_4066_;
}
else
{
size_t v___x_4093_; size_t v___x_4094_; size_t v___x_4095_; lean_object* v___x_4096_; 
v___x_4093_ = lean_usize_of_nat(v___y_4088_);
v___x_4094_ = lean_usize_of_nat(v___y_4089_);
lean_dec(v___y_4089_);
v___x_4095_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4087_, v___x_4093_, v___x_4094_);
v___x_4096_ = lean_usize_to_nat(v___x_4095_);
v___y_4067_ = v___y_4082_;
v___y_4068_ = v___y_4083_;
v___y_4069_ = v___y_4084_;
v___y_4070_ = v___y_4085_;
v___y_4071_ = v___y_4086_;
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___x_4096_;
goto v___jp_4066_;
}
}
}
v___jp_4097_:
{
lean_object* v_maxHeaderNameLength_4099_; lean_object* v_maxHeaderValueLength_4100_; lean_object* v_maxSpaceSequence_4101_; lean_object* v_array_4102_; lean_object* v_idx_4103_; lean_object* v_stop_4104_; lean_object* v___x_4105_; uint8_t v___x_4106_; 
v_maxHeaderNameLength_4099_ = lean_ctor_get(v_limits_3712_, 8);
v_maxHeaderValueLength_4100_ = lean_ctor_get(v_limits_3712_, 9);
v_maxSpaceSequence_4101_ = lean_ctor_get(v_limits_3712_, 10);
v_array_4102_ = lean_ctor_get(v_pos_4098_, 0);
lean_inc_ref(v_array_4102_);
v_idx_4103_ = lean_ctor_get(v_pos_4098_, 1);
lean_inc(v_idx_4103_);
v_stop_4104_ = lean_nat_add(v_idx_4103_, v_maxHeaderNameLength_4099_);
v___x_4105_ = lean_byte_array_size(v_array_4102_);
v___x_4106_ = lean_nat_dec_le(v_stop_4104_, v___x_4105_);
if (v___x_4106_ == 0)
{
v___y_4082_ = v_maxSpaceSequence_4101_;
v___y_4083_ = v_pos_4098_;
v___y_4084_ = v_maxHeaderNameLength_4099_;
v___y_4085_ = v_stop_4104_;
v___y_4086_ = v_maxHeaderValueLength_4100_;
v___y_4087_ = v_array_4102_;
v___y_4088_ = v_idx_4103_;
v___y_4089_ = v___x_4105_;
goto v___jp_4081_;
}
else
{
lean_inc(v_stop_4104_);
v___y_4082_ = v_maxSpaceSequence_4101_;
v___y_4083_ = v_pos_4098_;
v___y_4084_ = v_maxHeaderNameLength_4099_;
v___y_4085_ = v_stop_4104_;
v___y_4086_ = v_maxHeaderValueLength_4100_;
v___y_4087_ = v_array_4102_;
v___y_4088_ = v_idx_4103_;
v___y_4089_ = v_stop_4104_;
goto v___jp_4081_;
}
}
v___jp_4107_:
{
lean_object* v___x_4109_; lean_object* v___x_4110_; 
v___x_4109_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4110_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4109_, v_pos_4108_);
if (lean_ptr_tag(v___x_4110_) == 0)
{
lean_object* v_pos_4111_; lean_object* v___x_4113_; uint8_t v_isShared_4114_; uint8_t v_isSharedCheck_4119_; 
v_pos_4111_ = lean_ctor_get(v___x_4110_, 0);
v_isSharedCheck_4119_ = !lean_is_exclusive(v___x_4110_);
if (v_isSharedCheck_4119_ == 0)
{
lean_object* v_unused_4120_; 
v_unused_4120_ = lean_ctor_get(v___x_4110_, 1);
lean_dec(v_unused_4120_);
v___x_4113_ = v___x_4110_;
v_isShared_4114_ = v_isSharedCheck_4119_;
goto v_resetjp_4112_;
}
else
{
lean_inc(v_pos_4111_);
lean_dec(v___x_4110_);
v___x_4113_ = lean_box(0);
v_isShared_4114_ = v_isSharedCheck_4119_;
goto v_resetjp_4112_;
}
v_resetjp_4112_:
{
lean_object* v___x_4115_; lean_object* v___x_4117_; 
v___x_4115_ = lean_box(0);
if (v_isShared_4114_ == 0)
{
lean_ctor_set(v___x_4113_, 1, v___x_4115_);
v___x_4117_ = v___x_4113_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4118_; 
v_reuseFailAlloc_4118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4118_, 0, v_pos_4111_);
lean_ctor_set(v_reuseFailAlloc_4118_, 1, v___x_4115_);
v___x_4117_ = v_reuseFailAlloc_4118_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
return v___x_4117_;
}
}
}
else
{
lean_object* v_pos_4121_; lean_object* v_err_4122_; lean_object* v___x_4124_; uint8_t v_isShared_4125_; uint8_t v_isSharedCheck_4129_; 
v_pos_4121_ = lean_ctor_get(v___x_4110_, 0);
v_err_4122_ = lean_ctor_get(v___x_4110_, 1);
v_isSharedCheck_4129_ = !lean_is_exclusive(v___x_4110_);
if (v_isSharedCheck_4129_ == 0)
{
v___x_4124_ = v___x_4110_;
v_isShared_4125_ = v_isSharedCheck_4129_;
goto v_resetjp_4123_;
}
else
{
lean_inc(v_err_4122_);
lean_inc(v_pos_4121_);
lean_dec(v___x_4110_);
v___x_4124_ = lean_box(0);
v_isShared_4125_ = v_isSharedCheck_4129_;
goto v_resetjp_4123_;
}
v_resetjp_4123_:
{
lean_object* v___x_4127_; 
if (v_isShared_4125_ == 0)
{
v___x_4127_ = v___x_4124_;
goto v_reusejp_4126_;
}
else
{
lean_object* v_reuseFailAlloc_4128_; 
v_reuseFailAlloc_4128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4128_, 0, v_pos_4121_);
lean_ctor_set(v_reuseFailAlloc_4128_, 1, v_err_4122_);
v___x_4127_ = v_reuseFailAlloc_4128_;
goto v_reusejp_4126_;
}
v_reusejp_4126_:
{
return v___x_4127_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object* v_limits_4139_, lean_object* v_a_4140_){
_start:
{
lean_object* v_res_4141_; 
v_res_4141_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_4139_, v_a_4140_);
lean_dec_ref(v_limits_4139_);
return v_res_4141_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object* v_a_4142_, size_t v_i_4143_, size_t v_stop_4144_, lean_object* v_hs_4145_){
_start:
{
size_t v___x_4146_; 
v___x_4146_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_4142_, v_i_4143_, v_stop_4144_);
return v___x_4146_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object* v_a_4147_, lean_object* v_i_4148_, lean_object* v_stop_4149_, lean_object* v_hs_4150_){
_start:
{
size_t v_i_boxed_4151_; size_t v_stop_boxed_4152_; size_t v_res_4153_; lean_object* v_r_4154_; 
v_i_boxed_4151_ = lean_unbox_usize(v_i_4148_);
lean_dec(v_i_4148_);
v_stop_boxed_4152_ = lean_unbox_usize(v_stop_4149_);
lean_dec(v_stop_4149_);
v_res_4153_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(v_a_4147_, v_i_boxed_4151_, v_stop_boxed_4152_, v_hs_4150_);
lean_dec_ref(v_a_4147_);
v_r_4154_ = lean_box_usize(v_res_4153_);
return v_r_4154_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object* v_a_4155_, size_t v_i_4156_, size_t v_stop_4157_, lean_object* v_hs_4158_){
_start:
{
size_t v___x_4159_; 
v___x_4159_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_4155_, v_i_4156_, v_stop_4157_);
return v___x_4159_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object* v_a_4160_, lean_object* v_i_4161_, lean_object* v_stop_4162_, lean_object* v_hs_4163_){
_start:
{
size_t v_i_boxed_4164_; size_t v_stop_boxed_4165_; size_t v_res_4166_; lean_object* v_r_4167_; 
v_i_boxed_4164_ = lean_unbox_usize(v_i_4161_);
lean_dec(v_i_4161_);
v_stop_boxed_4165_ = lean_unbox_usize(v_stop_4162_);
lean_dec(v_stop_4162_);
v_res_4166_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(v_a_4160_, v_i_boxed_4164_, v_stop_boxed_4165_, v_hs_4163_);
lean_dec_ref(v_a_4160_);
v_r_4167_ = lean_box_usize(v_res_4166_);
return v_r_4167_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object* v_a_4168_, lean_object* v_start_4169_, lean_object* v_lower_4170_, lean_object* v_i_4171_){
_start:
{
uint8_t v___y_4173_; lean_object* v___x_4179_; uint8_t v___x_4180_; 
v___x_4179_ = lean_string_utf8_byte_size(v_lower_4170_);
v___x_4180_ = lean_nat_dec_lt(v_i_4171_, v___x_4179_);
if (v___x_4180_ == 0)
{
uint8_t v___x_4181_; 
lean_dec(v_i_4171_);
v___x_4181_ = 1;
return v___x_4181_;
}
else
{
lean_object* v___x_4182_; lean_object* v___x_4183_; uint8_t v___x_4184_; 
v___x_4182_ = lean_nat_add(v_start_4169_, v_i_4171_);
v___x_4183_ = lean_byte_array_size(v_a_4168_);
v___x_4184_ = lean_nat_dec_lt(v___x_4182_, v___x_4183_);
if (v___x_4184_ == 0)
{
lean_dec(v___x_4182_);
lean_dec(v_i_4171_);
return v___x_4184_;
}
else
{
uint8_t v_b_4185_; uint8_t v___x_4186_; uint8_t v___x_4187_; 
v_b_4185_ = lean_byte_array_fget(v_a_4168_, v___x_4182_);
lean_dec(v___x_4182_);
v___x_4186_ = 65;
v___x_4187_ = lean_uint8_dec_le(v___x_4186_, v_b_4185_);
if (v___x_4187_ == 0)
{
v___y_4173_ = v_b_4185_;
goto v___jp_4172_;
}
else
{
uint8_t v___x_4188_; uint8_t v___x_4189_; 
v___x_4188_ = 90;
v___x_4189_ = lean_uint8_dec_le(v_b_4185_, v___x_4188_);
if (v___x_4189_ == 0)
{
v___y_4173_ = v_b_4185_;
goto v___jp_4172_;
}
else
{
uint8_t v___x_4190_; uint8_t v___x_4191_; 
v___x_4190_ = 32;
v___x_4191_ = lean_uint8_add(v_b_4185_, v___x_4190_);
v___y_4173_ = v___x_4191_;
goto v___jp_4172_;
}
}
}
}
v___jp_4172_:
{
uint8_t v___x_4174_; uint8_t v___x_4175_; 
lean_inc(v_i_4171_);
v___x_4174_ = lean_string_get_byte_fast(v_lower_4170_, v_i_4171_);
v___x_4175_ = lean_uint8_dec_eq(v___y_4173_, v___x_4174_);
if (v___x_4175_ == 0)
{
lean_dec(v_i_4171_);
return v___x_4175_;
}
else
{
lean_object* v___x_4176_; lean_object* v___x_4177_; 
v___x_4176_ = lean_unsigned_to_nat(1u);
v___x_4177_ = lean_nat_add(v_i_4171_, v___x_4176_);
lean_dec(v_i_4171_);
v_i_4171_ = v___x_4177_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object* v_a_4192_, lean_object* v_start_4193_, lean_object* v_lower_4194_, lean_object* v_i_4195_){
_start:
{
uint8_t v_res_4196_; lean_object* v_r_4197_; 
v_res_4196_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4192_, v_start_4193_, v_lower_4194_, v_i_4195_);
lean_dec_ref(v_lower_4194_);
lean_dec(v_start_4193_);
lean_dec_ref(v_a_4192_);
v_r_4197_ = lean_box(v_res_4196_);
return v_r_4197_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object* v_a_4240_, lean_object* v_start_4241_, lean_object* v_name_4242_){
_start:
{
lean_object* v___x_4243_; uint8_t v___x_4244_; 
v___x_4243_ = lean_unsigned_to_nat(0u);
v___x_4244_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4240_, v_start_4241_, v_name_4242_, v___x_4243_);
return v___x_4244_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object* v_a_4245_, lean_object* v_start_4246_, lean_object* v_name_4247_){
_start:
{
uint8_t v_res_4248_; lean_object* v_r_4249_; 
v_res_4248_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4245_, v_start_4246_, v_name_4247_);
lean_dec_ref(v_name_4247_);
lean_dec(v_start_4246_);
lean_dec_ref(v_a_4245_);
v_r_4249_ = lean_box(v_res_4248_);
return v_r_4249_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2(void){
_start:
{
lean_object* v___x_4254_; lean_object* v___x_4255_; 
v___x_4254_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4255_, 0, v___x_4254_);
return v___x_4255_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3(void){
_start:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; 
v___x_4256_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4257_, 0, v___x_4256_);
return v___x_4257_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4(void){
_start:
{
lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4258_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4258_);
return v___x_4259_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5(void){
_start:
{
lean_object* v___x_4260_; lean_object* v___x_4261_; 
v___x_4260_ = l_Std_Http_Header_Name_contentLocation;
v___x_4261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4261_, 0, v___x_4260_);
return v___x_4261_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6(void){
_start:
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
v___x_4262_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4263_, 0, v___x_4262_);
return v___x_4263_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7(void){
_start:
{
lean_object* v___x_4264_; lean_object* v___x_4265_; 
v___x_4264_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4265_, 0, v___x_4264_);
return v___x_4265_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15(void){
_start:
{
lean_object* v___x_4280_; lean_object* v___x_4281_; 
v___x_4280_ = l_Std_Http_Header_Name_contentLength;
v___x_4281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4281_, 0, v___x_4280_);
return v___x_4281_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18(void){
_start:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4286_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4287_, 0, v___x_4286_);
return v___x_4287_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19(void){
_start:
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4288_ = l_Std_Http_Header_Name_lastModified;
v___x_4289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4288_);
return v___x_4289_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20(void){
_start:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; 
v___x_4290_ = l_Std_Http_Header_Name_authorization;
v___x_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4291_, 0, v___x_4290_);
return v___x_4291_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21(void){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; 
v___x_4292_ = l_Std_Http_Header_Name_contentType;
v___x_4293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4292_);
return v___x_4293_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22(void){
_start:
{
lean_object* v___x_4294_; lean_object* v___x_4295_; 
v___x_4294_ = l_Std_Http_Header_Name_keepAlive;
v___x_4295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4295_, 0, v___x_4294_);
return v___x_4295_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23(void){
_start:
{
lean_object* v___x_4296_; lean_object* v___x_4297_; 
v___x_4296_ = l_Std_Http_Header_Name_setCookie;
v___x_4297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4297_, 0, v___x_4296_);
return v___x_4297_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24(void){
_start:
{
lean_object* v___x_4298_; lean_object* v___x_4299_; 
v___x_4298_ = l_Std_Http_Header_Name_connection;
v___x_4299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4299_, 0, v___x_4298_);
return v___x_4299_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25(void){
_start:
{
lean_object* v___x_4300_; lean_object* v___x_4301_; 
v___x_4300_ = l_Std_Http_Header_Name_userAgent;
v___x_4301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4301_, 0, v___x_4300_);
return v___x_4301_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27(void){
_start:
{
lean_object* v___x_4304_; lean_object* v___x_4305_; 
v___x_4304_ = l_Std_Http_Header_Name_location;
v___x_4305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4305_, 0, v___x_4304_);
return v___x_4305_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31(void){
_start:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; 
v___x_4312_ = l_Std_Http_Header_Name_referer;
v___x_4313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4313_, 0, v___x_4312_);
return v___x_4313_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4316_ = l_Std_Http_Header_Name_expect;
v___x_4317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4316_);
return v___x_4317_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34(void){
_start:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
v___x_4318_ = l_Std_Http_Header_Name_server;
v___x_4319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4318_);
return v___x_4319_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35(void){
_start:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; 
v___x_4320_ = l_Std_Http_Header_Name_origin;
v___x_4321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4320_);
return v___x_4321_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36(void){
_start:
{
lean_object* v___x_4322_; lean_object* v___x_4323_; 
v___x_4322_ = l_Std_Http_Header_Name_cookie;
v___x_4323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4322_);
return v___x_4323_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37(void){
_start:
{
lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4324_ = l_Std_Http_Header_Name_accept;
v___x_4325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4324_);
return v___x_4325_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41(void){
_start:
{
lean_object* v___x_4332_; lean_object* v___x_4333_; 
v___x_4332_ = l_Std_Http_Header_Name_date;
v___x_4333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4333_, 0, v___x_4332_);
return v___x_4333_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42(void){
_start:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; 
v___x_4334_ = l_Std_Http_Header_Name_host;
v___x_4335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
return v___x_4335_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object* v_a_4340_, lean_object* v_start_4341_, lean_object* v_n_4342_){
_start:
{
lean_object* v___x_4343_; uint8_t v___x_4344_; 
v___x_4343_ = lean_unsigned_to_nat(2u);
v___x_4344_ = lean_nat_dec_eq(v_n_4342_, v___x_4343_);
if (v___x_4344_ == 0)
{
lean_object* v___x_4345_; uint8_t v___x_4346_; 
v___x_4345_ = lean_unsigned_to_nat(3u);
v___x_4346_ = lean_nat_dec_eq(v_n_4342_, v___x_4345_);
if (v___x_4346_ == 0)
{
lean_object* v___x_4347_; uint8_t v___x_4348_; 
v___x_4347_ = lean_unsigned_to_nat(4u);
v___x_4348_ = lean_nat_dec_eq(v_n_4342_, v___x_4347_);
if (v___x_4348_ == 0)
{
lean_object* v___x_4349_; uint8_t v___x_4350_; 
v___x_4349_ = lean_unsigned_to_nat(5u);
v___x_4350_ = lean_nat_dec_eq(v_n_4342_, v___x_4349_);
if (v___x_4350_ == 0)
{
lean_object* v___x_4351_; uint8_t v___x_4352_; 
v___x_4351_ = lean_unsigned_to_nat(6u);
v___x_4352_ = lean_nat_dec_eq(v_n_4342_, v___x_4351_);
if (v___x_4352_ == 0)
{
lean_object* v___x_4353_; uint8_t v___x_4354_; 
v___x_4353_ = lean_unsigned_to_nat(7u);
v___x_4354_ = lean_nat_dec_eq(v_n_4342_, v___x_4353_);
if (v___x_4354_ == 0)
{
lean_object* v___x_4355_; uint8_t v___x_4356_; 
v___x_4355_ = lean_unsigned_to_nat(8u);
v___x_4356_ = lean_nat_dec_eq(v_n_4342_, v___x_4355_);
if (v___x_4356_ == 0)
{
lean_object* v___x_4357_; uint8_t v___x_4358_; 
v___x_4357_ = lean_unsigned_to_nat(10u);
v___x_4358_ = lean_nat_dec_eq(v_n_4342_, v___x_4357_);
if (v___x_4358_ == 0)
{
lean_object* v___x_4359_; uint8_t v___x_4360_; 
v___x_4359_ = lean_unsigned_to_nat(12u);
v___x_4360_ = lean_nat_dec_eq(v_n_4342_, v___x_4359_);
if (v___x_4360_ == 0)
{
lean_object* v___x_4361_; uint8_t v___x_4362_; 
v___x_4361_ = lean_unsigned_to_nat(13u);
v___x_4362_ = lean_nat_dec_eq(v_n_4342_, v___x_4361_);
if (v___x_4362_ == 0)
{
lean_object* v___x_4363_; uint8_t v___x_4364_; 
v___x_4363_ = lean_unsigned_to_nat(14u);
v___x_4364_ = lean_nat_dec_eq(v_n_4342_, v___x_4363_);
if (v___x_4364_ == 0)
{
lean_object* v___x_4365_; uint8_t v___x_4366_; 
v___x_4365_ = lean_unsigned_to_nat(15u);
v___x_4366_ = lean_nat_dec_eq(v_n_4342_, v___x_4365_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4367_; uint8_t v___x_4368_; 
v___x_4367_ = lean_unsigned_to_nat(16u);
v___x_4368_ = lean_nat_dec_eq(v_n_4342_, v___x_4367_);
if (v___x_4368_ == 0)
{
lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4369_ = lean_unsigned_to_nat(17u);
v___x_4370_ = lean_nat_dec_eq(v_n_4342_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; uint8_t v___x_4372_; 
v___x_4371_ = lean_unsigned_to_nat(19u);
v___x_4372_ = lean_nat_dec_eq(v_n_4342_, v___x_4371_);
if (v___x_4372_ == 0)
{
lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4373_ = lean_unsigned_to_nat(25u);
v___x_4374_ = lean_nat_dec_eq(v_n_4342_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; 
v___x_4375_ = lean_box(0);
return v___x_4375_;
}
else
{
lean_object* v___x_4376_; uint8_t v___x_4377_; 
v___x_4376_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0));
v___x_4377_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4376_);
if (v___x_4377_ == 0)
{
lean_object* v___x_4378_; 
v___x_4378_ = lean_box(0);
return v___x_4378_;
}
else
{
lean_object* v___x_4379_; 
v___x_4379_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0));
return v___x_4379_;
}
}
}
else
{
lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4380_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4381_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4380_);
if (v___x_4381_ == 0)
{
lean_object* v___x_4382_; uint8_t v___x_4383_; 
v___x_4382_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0));
v___x_4383_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4382_);
if (v___x_4383_ == 0)
{
lean_object* v___x_4384_; 
v___x_4384_ = lean_box(0);
return v___x_4384_;
}
else
{
lean_object* v___x_4385_; 
v___x_4385_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1));
return v___x_4385_;
}
}
else
{
lean_object* v___x_4386_; 
v___x_4386_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2);
return v___x_4386_;
}
}
}
else
{
lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4387_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4388_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4389_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4390_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; 
v___x_4391_ = lean_box(0);
return v___x_4391_;
}
else
{
lean_object* v___x_4392_; 
v___x_4392_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3);
return v___x_4392_;
}
}
else
{
lean_object* v___x_4393_; 
v___x_4393_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4);
return v___x_4393_;
}
}
}
else
{
lean_object* v___x_4394_; uint8_t v___x_4395_; 
v___x_4394_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4395_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4394_);
if (v___x_4395_ == 0)
{
lean_object* v___x_4396_; uint8_t v___x_4397_; 
v___x_4396_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4397_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4396_);
if (v___x_4397_ == 0)
{
lean_object* v___x_4398_; uint8_t v___x_4399_; 
v___x_4398_ = l_Std_Http_Header_Name_contentLocation;
v___x_4399_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4398_);
if (v___x_4399_ == 0)
{
lean_object* v___x_4400_; 
v___x_4400_ = lean_box(0);
return v___x_4400_;
}
else
{
lean_object* v___x_4401_; 
v___x_4401_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5);
return v___x_4401_;
}
}
else
{
lean_object* v___x_4402_; 
v___x_4402_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6);
return v___x_4402_;
}
}
else
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7);
return v___x_4403_;
}
}
}
else
{
lean_object* v___x_4404_; uint8_t v___x_4405_; 
v___x_4404_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0));
v___x_4405_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4404_);
if (v___x_4405_ == 0)
{
lean_object* v___x_4406_; uint8_t v___x_4407_; 
v___x_4406_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0));
v___x_4407_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4406_);
if (v___x_4407_ == 0)
{
lean_object* v___x_4408_; uint8_t v___x_4409_; 
v___x_4408_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0));
v___x_4409_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4408_);
if (v___x_4409_ == 0)
{
lean_object* v___x_4410_; 
v___x_4410_ = lean_box(0);
return v___x_4410_;
}
else
{
lean_object* v___x_4411_; 
v___x_4411_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8));
return v___x_4411_;
}
}
else
{
lean_object* v___x_4412_; 
v___x_4412_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9));
return v___x_4412_;
}
}
else
{
lean_object* v___x_4413_; 
v___x_4413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10));
return v___x_4413_;
}
}
}
else
{
lean_object* v___x_4414_; uint8_t v___x_4415_; 
v___x_4414_ = l_Std_Http_Header_Name_contentLength;
v___x_4415_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4414_);
if (v___x_4415_ == 0)
{
lean_object* v___x_4416_; uint8_t v___x_4417_; 
v___x_4416_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0));
v___x_4417_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4416_);
if (v___x_4417_ == 0)
{
lean_object* v___x_4418_; uint8_t v___x_4419_; 
v___x_4418_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0));
v___x_4419_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4418_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; uint8_t v___x_4421_; 
v___x_4420_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0));
v___x_4421_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4420_);
if (v___x_4421_ == 0)
{
lean_object* v___x_4422_; uint8_t v___x_4423_; 
v___x_4422_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0));
v___x_4423_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4422_);
if (v___x_4423_ == 0)
{
lean_object* v___x_4424_; 
v___x_4424_ = lean_box(0);
return v___x_4424_;
}
else
{
lean_object* v___x_4425_; 
v___x_4425_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11));
return v___x_4425_;
}
}
else
{
lean_object* v___x_4426_; 
v___x_4426_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12));
return v___x_4426_;
}
}
else
{
lean_object* v___x_4427_; 
v___x_4427_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13));
return v___x_4427_;
}
}
else
{
lean_object* v___x_4428_; 
v___x_4428_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14));
return v___x_4428_;
}
}
else
{
lean_object* v___x_4429_; 
v___x_4429_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15);
return v___x_4429_;
}
}
}
else
{
lean_object* v___x_4430_; uint8_t v___x_4431_; 
v___x_4430_ = l_Std_Http_Header_Name_authorization;
v___x_4431_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4430_);
if (v___x_4431_ == 0)
{
lean_object* v___x_4432_; uint8_t v___x_4433_; 
v___x_4432_ = l_Std_Http_Header_Name_lastModified;
v___x_4433_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4432_);
if (v___x_4433_ == 0)
{
lean_object* v___x_4434_; uint8_t v___x_4435_; 
v___x_4434_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4435_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4434_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; uint8_t v___x_4437_; 
v___x_4436_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_4437_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4436_);
if (v___x_4437_ == 0)
{
lean_object* v___x_4438_; uint8_t v___x_4439_; 
v___x_4438_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0));
v___x_4439_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4438_);
if (v___x_4439_ == 0)
{
lean_object* v___x_4440_; 
v___x_4440_ = lean_box(0);
return v___x_4440_;
}
else
{
lean_object* v___x_4441_; 
v___x_4441_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16));
return v___x_4441_;
}
}
else
{
lean_object* v___x_4442_; 
v___x_4442_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17));
return v___x_4442_;
}
}
else
{
lean_object* v___x_4443_; 
v___x_4443_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18);
return v___x_4443_;
}
}
else
{
lean_object* v___x_4444_; 
v___x_4444_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19);
return v___x_4444_;
}
}
else
{
lean_object* v___x_4445_; 
v___x_4445_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20);
return v___x_4445_;
}
}
}
else
{
lean_object* v___x_4446_; uint8_t v___x_4447_; 
v___x_4446_ = l_Std_Http_Header_Name_contentType;
v___x_4447_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4446_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; 
v___x_4448_ = lean_box(0);
return v___x_4448_;
}
else
{
lean_object* v___x_4449_; 
v___x_4449_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21);
return v___x_4449_;
}
}
}
else
{
lean_object* v___x_4450_; uint8_t v___x_4451_; 
v___x_4450_ = l_Std_Http_Header_Name_userAgent;
v___x_4451_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4450_);
if (v___x_4451_ == 0)
{
lean_object* v___x_4452_; uint8_t v___x_4453_; 
v___x_4452_ = l_Std_Http_Header_Name_connection;
v___x_4453_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4452_);
if (v___x_4453_ == 0)
{
lean_object* v___x_4454_; uint8_t v___x_4455_; 
v___x_4454_ = l_Std_Http_Header_Name_setCookie;
v___x_4455_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4454_);
if (v___x_4455_ == 0)
{
lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4456_ = l_Std_Http_Header_Name_keepAlive;
v___x_4457_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; 
v___x_4458_ = lean_box(0);
return v___x_4458_;
}
else
{
lean_object* v___x_4459_; 
v___x_4459_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22);
return v___x_4459_;
}
}
else
{
lean_object* v___x_4460_; 
v___x_4460_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23);
return v___x_4460_;
}
}
else
{
lean_object* v___x_4461_; 
v___x_4461_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24);
return v___x_4461_;
}
}
else
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25);
return v___x_4462_;
}
}
}
else
{
lean_object* v___x_4463_; uint8_t v___x_4464_; 
v___x_4463_ = l_Std_Http_Header_Name_location;
v___x_4464_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4463_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4465_; uint8_t v___x_4466_; 
v___x_4465_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0));
v___x_4466_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4465_);
if (v___x_4466_ == 0)
{
lean_object* v___x_4467_; 
v___x_4467_ = lean_box(0);
return v___x_4467_;
}
else
{
lean_object* v___x_4468_; 
v___x_4468_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26));
return v___x_4468_;
}
}
else
{
lean_object* v___x_4469_; 
v___x_4469_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27);
return v___x_4469_;
}
}
}
else
{
lean_object* v___x_4470_; uint8_t v___x_4471_; 
v___x_4470_ = l_Std_Http_Header_Name_referer;
v___x_4471_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4470_);
if (v___x_4471_ == 0)
{
lean_object* v___x_4472_; uint8_t v___x_4473_; 
v___x_4472_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_4473_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4472_);
if (v___x_4473_ == 0)
{
lean_object* v___x_4474_; uint8_t v___x_4475_; 
v___x_4474_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_4475_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4474_);
if (v___x_4475_ == 0)
{
lean_object* v___x_4476_; uint8_t v___x_4477_; 
v___x_4476_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0));
v___x_4477_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4476_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4478_; 
v___x_4478_ = lean_box(0);
return v___x_4478_;
}
else
{
lean_object* v___x_4479_; 
v___x_4479_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28));
return v___x_4479_;
}
}
else
{
lean_object* v___x_4480_; 
v___x_4480_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29));
return v___x_4480_;
}
}
else
{
lean_object* v___x_4481_; 
v___x_4481_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30));
return v___x_4481_;
}
}
else
{
lean_object* v___x_4482_; 
v___x_4482_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31);
return v___x_4482_;
}
}
}
else
{
lean_object* v___x_4483_; uint8_t v___x_4484_; 
v___x_4483_ = l_Std_Http_Header_Name_accept;
v___x_4484_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4483_);
if (v___x_4484_ == 0)
{
lean_object* v___x_4485_; uint8_t v___x_4486_; 
v___x_4485_ = l_Std_Http_Header_Name_cookie;
v___x_4486_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4485_);
if (v___x_4486_ == 0)
{
lean_object* v___x_4487_; uint8_t v___x_4488_; 
v___x_4487_ = l_Std_Http_Header_Name_origin;
v___x_4488_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4487_);
if (v___x_4488_ == 0)
{
lean_object* v___x_4489_; uint8_t v___x_4490_; 
v___x_4489_ = l_Std_Http_Header_Name_server;
v___x_4490_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4489_);
if (v___x_4490_ == 0)
{
lean_object* v___x_4491_; uint8_t v___x_4492_; 
v___x_4491_ = l_Std_Http_Header_Name_expect;
v___x_4492_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4491_);
if (v___x_4492_ == 0)
{
lean_object* v___x_4493_; uint8_t v___x_4494_; 
v___x_4493_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0));
v___x_4494_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4493_);
if (v___x_4494_ == 0)
{
lean_object* v___x_4495_; 
v___x_4495_ = lean_box(0);
return v___x_4495_;
}
else
{
lean_object* v___x_4496_; 
v___x_4496_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32));
return v___x_4496_;
}
}
else
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33);
return v___x_4497_;
}
}
else
{
lean_object* v___x_4498_; 
v___x_4498_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34);
return v___x_4498_;
}
}
else
{
lean_object* v___x_4499_; 
v___x_4499_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35);
return v___x_4499_;
}
}
else
{
lean_object* v___x_4500_; 
v___x_4500_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36);
return v___x_4500_;
}
}
else
{
lean_object* v___x_4501_; 
v___x_4501_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37);
return v___x_4501_;
}
}
}
else
{
lean_object* v___x_4502_; uint8_t v___x_4503_; 
v___x_4502_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0));
v___x_4503_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4502_);
if (v___x_4503_ == 0)
{
lean_object* v___x_4504_; 
v___x_4504_ = lean_box(0);
return v___x_4504_;
}
else
{
lean_object* v___x_4505_; 
v___x_4505_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38));
return v___x_4505_;
}
}
}
else
{
lean_object* v___x_4506_; uint8_t v___x_4507_; 
v___x_4506_ = l_Std_Http_Header_Name_host;
v___x_4507_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4506_);
if (v___x_4507_ == 0)
{
lean_object* v___x_4508_; uint8_t v___x_4509_; 
v___x_4508_ = l_Std_Http_Header_Name_date;
v___x_4509_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4508_);
if (v___x_4509_ == 0)
{
lean_object* v___x_4510_; uint8_t v___x_4511_; 
v___x_4510_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0));
v___x_4511_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4510_);
if (v___x_4511_ == 0)
{
lean_object* v___x_4512_; uint8_t v___x_4513_; 
v___x_4512_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0));
v___x_4513_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4512_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; 
v___x_4514_ = lean_box(0);
return v___x_4514_;
}
else
{
lean_object* v___x_4515_; 
v___x_4515_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39));
return v___x_4515_;
}
}
else
{
lean_object* v___x_4516_; 
v___x_4516_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40));
return v___x_4516_;
}
}
else
{
lean_object* v___x_4517_; 
v___x_4517_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41);
return v___x_4517_;
}
}
else
{
lean_object* v___x_4518_; 
v___x_4518_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42);
return v___x_4518_;
}
}
}
else
{
lean_object* v___x_4519_; uint8_t v___x_4520_; 
v___x_4519_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0));
v___x_4520_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4519_);
if (v___x_4520_ == 0)
{
lean_object* v___x_4521_; 
v___x_4521_ = lean_box(0);
return v___x_4521_;
}
else
{
lean_object* v___x_4522_; 
v___x_4522_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43));
return v___x_4522_;
}
}
}
else
{
lean_object* v___x_4523_; uint8_t v___x_4524_; 
v___x_4523_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_4524_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4340_, v_start_4341_, v___x_4523_);
if (v___x_4524_ == 0)
{
lean_object* v___x_4525_; 
v___x_4525_ = lean_box(0);
return v___x_4525_;
}
else
{
lean_object* v___x_4526_; 
v___x_4526_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44));
return v___x_4526_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object* v_a_4527_, lean_object* v_start_4528_, lean_object* v_n_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4527_, v_start_4528_, v_n_4529_);
lean_dec(v_n_4529_);
lean_dec(v_start_4528_);
lean_dec_ref(v_a_4527_);
return v_res_4530_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object* v_a_4531_, lean_object* v_start_4532_, lean_object* v_stop_4533_){
_start:
{
lean_object* v_n_4534_; lean_object* v___x_4535_; 
v_n_4534_ = lean_nat_sub(v_stop_4533_, v_start_4532_);
v___x_4535_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4531_, v_start_4532_, v_n_4534_);
lean_dec(v_n_4534_);
if (!lean_is_scalar(v___x_4535_))
{
return v___x_4535_;
}
else
{
lean_object* v___x_4536_; lean_object* v___x_4537_; 
v___x_4536_ = l_ByteArray_extract(v_a_4531_, v_start_4532_, v_stop_4533_);
v___x_4537_ = l_Std_Http_Header_Name_ofAsciiBytes_x3f(v___x_4536_);
return v___x_4537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object* v_a_4538_, lean_object* v_start_4539_, lean_object* v_stop_4540_){
_start:
{
lean_object* v_res_4541_; 
v_res_4541_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_a_4538_, v_start_4539_, v_stop_4540_);
lean_dec(v_stop_4540_);
lean_dec(v_start_4539_);
lean_dec_ref(v_a_4538_);
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object* v_a_4544_, lean_object* v_start_4545_, lean_object* v_stop_4546_){
_start:
{
lean_object* v_stop_x27_4547_; uint8_t v___x_4548_; 
lean_inc(v_stop_4546_);
v_stop_x27_4547_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_4544_, v_start_4545_, v_stop_4546_);
v___x_4548_ = lean_nat_dec_eq(v_stop_x27_4547_, v_start_4545_);
if (v___x_4548_ == 0)
{
lean_object* v___x_4549_; lean_object* v___x_4550_; 
v___x_4549_ = l_ByteArray_extract(v_a_4544_, v_start_4545_, v_stop_x27_4547_);
lean_dec(v_stop_x27_4547_);
lean_inc_ref(v___x_4549_);
v___x_4550_ = l_Std_Http_Header_Value_ofAsciiBytes_x3f(v___x_4549_);
if (!lean_is_scalar(v___x_4550_))
{
lean_dec_ref(v___x_4549_);
lean_dec(v_stop_4546_);
return v___x_4550_;
}
else
{
uint8_t v___x_4551_; 
v___x_4551_ = lean_string_validate_utf8(v___x_4549_);
if (v___x_4551_ == 0)
{
lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; 
lean_dec_ref(v___x_4549_);
v___x_4552_ = l_ByteArray_extract(v_a_4544_, v_start_4545_, v_stop_4546_);
lean_dec(v_stop_4546_);
v___x_4553_ = lean_unsigned_to_nat(0u);
v___x_4554_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4555_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_4552_, v___x_4553_, v___x_4554_);
lean_dec_ref(v___x_4552_);
v___x_4556_ = lean_string_utf8_byte_size(v___x_4555_);
lean_inc_ref(v___x_4555_);
v___x_4557_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4557_, 0, v___x_4555_);
lean_ctor_set(v___x_4557_, 1, v___x_4553_);
lean_ctor_set(v___x_4557_, 2, v___x_4556_);
v___x_4558_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_4557_, v___x_4556_);
lean_dec_ref_known(v___x_4557_, 3);
v___x_4559_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4555_);
lean_ctor_set(v___x_4559_, 1, v___x_4553_);
lean_ctor_set(v___x_4559_, 2, v___x_4558_);
v___x_4560_ = l_String_Slice_toString(v___x_4559_);
lean_dec_ref_known(v___x_4559_, 3);
v___x_4561_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4560_);
return v___x_4561_;
}
else
{
lean_object* v___x_4562_; lean_object* v___x_4563_; 
lean_dec(v_stop_4546_);
v___x_4562_ = lean_string_from_utf8_unchecked(v___x_4549_);
v___x_4563_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4562_);
return v___x_4563_;
}
}
}
else
{
lean_object* v___x_4564_; 
lean_dec(v_stop_x27_4547_);
lean_dec(v_stop_4546_);
v___x_4564_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0));
return v___x_4564_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object* v_a_4565_, lean_object* v_start_4566_, lean_object* v_stop_4567_){
_start:
{
lean_object* v_res_4568_; 
v_res_4568_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_a_4565_, v_start_4566_, v_stop_4567_);
lean_dec(v_start_4566_);
lean_dec_ref(v_a_4565_);
return v_res_4568_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object* v_limits_4569_, lean_object* v_a_4570_){
_start:
{
lean_object* v_pos_4572_; lean_object* v_pos_4576_; lean_object* v_pos_4580_; lean_object* v___y_4584_; lean_object* v___y_4588_; lean_object* v___y_4589_; lean_object* v_pos_4590_; lean_object* v___y_4641_; lean_object* v___y_4642_; lean_object* v___y_4643_; lean_object* v___y_4644_; lean_object* v___y_4655_; lean_object* v___y_4656_; lean_object* v___y_4657_; lean_object* v___y_4658_; lean_object* v___y_4659_; lean_object* v___y_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___y_4672_; lean_object* v___y_4681_; lean_object* v___y_4682_; lean_object* v___y_4683_; lean_object* v___y_4684_; lean_object* v_lower_4685_; lean_object* v_upper_4686_; lean_object* v___y_4692_; lean_object* v___y_4693_; lean_object* v___y_4694_; lean_object* v___y_4695_; lean_object* v___y_4696_; lean_object* v___y_4697_; lean_object* v___y_4700_; lean_object* v___y_4701_; lean_object* v___y_4702_; lean_object* v___y_4703_; lean_object* v___y_4704_; lean_object* v___y_4709_; lean_object* v___y_4710_; lean_object* v___y_4711_; lean_object* v___y_4712_; lean_object* v___y_4713_; lean_object* v___y_4714_; lean_object* v___y_4722_; lean_object* v___y_4723_; lean_object* v___y_4724_; lean_object* v___y_4725_; lean_object* v___y_4726_; lean_object* v___y_4727_; lean_object* v___y_4736_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v_array_4739_; lean_object* v_idx_4740_; lean_object* v___y_4745_; lean_object* v___y_4746_; lean_object* v___y_4747_; lean_object* v___y_4748_; lean_object* v___y_4749_; lean_object* v___y_4750_; lean_object* v___y_4760_; lean_object* v___y_4761_; lean_object* v___y_4762_; lean_object* v___y_4763_; lean_object* v___y_4764_; lean_object* v___y_4765_; lean_object* v___y_4766_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4775_; lean_object* v___y_4776_; lean_object* v___y_4777_; lean_object* v___y_4778_; lean_object* v___y_4779_; lean_object* v___y_4780_; lean_object* v___y_4781_; lean_object* v___y_4790_; lean_object* v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; lean_object* v_array_4794_; lean_object* v_idx_4795_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; uint32_t v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4822_; lean_object* v___y_4823_; lean_object* v___y_4824_; uint32_t v___y_4825_; lean_object* v___y_4826_; lean_object* v___y_4827_; lean_object* v___y_4828_; lean_object* v___y_4834_; lean_object* v___y_4835_; lean_object* v___y_4836_; lean_object* v___y_4837_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v_lower_4840_; lean_object* v_upper_4841_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; lean_object* v___y_4887_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4896_; lean_object* v___y_4897_; lean_object* v___y_4898_; lean_object* v___y_4899_; lean_object* v___y_4900_; lean_object* v___y_4909_; lean_object* v___y_4910_; lean_object* v___y_4911_; lean_object* v___y_4912_; lean_object* v___y_4913_; lean_object* v___y_4914_; lean_object* v___y_4915_; lean_object* v___y_4916_; lean_object* v___y_4924_; lean_object* v___y_4925_; lean_object* v___y_4926_; lean_object* v___y_4927_; lean_object* v___y_4928_; lean_object* v___y_4929_; lean_object* v___y_4930_; lean_object* v___y_4931_; lean_object* v_pos_4940_; lean_object* v_pos_4950_; lean_object* v_array_4972_; lean_object* v_idx_4973_; lean_object* v___x_4974_; uint8_t v___x_4975_; 
v_array_4972_ = lean_ctor_get(v_a_4570_, 0);
v_idx_4973_ = lean_ctor_get(v_a_4570_, 1);
v___x_4974_ = lean_byte_array_size(v_array_4972_);
v___x_4975_ = lean_nat_dec_lt(v_idx_4973_, v___x_4974_);
if (v___x_4975_ == 0)
{
v_pos_4940_ = v_a_4570_;
goto v___jp_4939_;
}
else
{
uint8_t v___x_4976_; uint8_t v___x_4977_; uint8_t v___x_4978_; 
v___x_4976_ = lean_byte_array_fget(v_array_4972_, v_idx_4973_);
v___x_4977_ = 13;
v___x_4978_ = lean_uint8_dec_eq(v___x_4976_, v___x_4977_);
if (v___x_4978_ == 0)
{
uint8_t v___x_4979_; uint8_t v___x_4980_; 
v___x_4979_ = 10;
v___x_4980_ = lean_uint8_dec_eq(v___x_4976_, v___x_4979_);
if (v___x_4980_ == 0)
{
v_pos_4940_ = v_a_4570_;
goto v___jp_4939_;
}
else
{
v_pos_4950_ = v_a_4570_;
goto v___jp_4949_;
}
}
else
{
v_pos_4950_ = v_a_4570_;
goto v___jp_4949_;
}
}
v___jp_4571_:
{
lean_object* v___x_4573_; lean_object* v___x_4574_; 
v___x_4573_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_4574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4574_, 0, v_pos_4572_);
lean_ctor_set(v___x_4574_, 1, v___x_4573_);
return v___x_4574_;
}
v___jp_4575_:
{
lean_object* v___x_4577_; lean_object* v___x_4578_; 
v___x_4577_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4578_, 0, v_pos_4576_);
lean_ctor_set(v___x_4578_, 1, v___x_4577_);
return v___x_4578_;
}
v___jp_4579_:
{
lean_object* v___x_4581_; lean_object* v___x_4582_; 
v___x_4581_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4582_, 0, v_pos_4580_);
lean_ctor_set(v___x_4582_, 1, v___x_4581_);
return v___x_4582_;
}
v___jp_4583_:
{
lean_object* v___x_4585_; lean_object* v___x_4586_; 
v___x_4585_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
v___x_4586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4586_, 0, v___y_4584_);
lean_ctor_set(v___x_4586_, 1, v___x_4585_);
return v___x_4586_;
}
v___jp_4587_:
{
lean_object* v___x_4591_; lean_object* v___x_4592_; 
lean_inc_ref(v___y_4589_);
v___x_4591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4591_, 0, v___y_4589_);
v___x_4592_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4569_, v___x_4591_, v_pos_4590_);
lean_dec_ref_known(v___x_4591_, 1);
if (lean_ptr_tag(v___x_4592_) == 0)
{
lean_object* v_pos_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; 
v_pos_4593_ = lean_ctor_get(v___x_4592_, 0);
lean_inc(v_pos_4593_);
lean_dec_ref_known(v___x_4592_, 2);
v___x_4594_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4595_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4594_, v_pos_4593_);
if (lean_ptr_tag(v___x_4595_) == 0)
{
lean_object* v_pos_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4620_; 
v_pos_4596_ = lean_ctor_get(v___x_4595_, 0);
v_isSharedCheck_4620_ = !lean_is_exclusive(v___x_4595_);
if (v_isSharedCheck_4620_ == 0)
{
lean_object* v_unused_4621_; 
v_unused_4621_ = lean_ctor_get(v___x_4595_, 1);
lean_dec(v_unused_4621_);
v___x_4598_ = v___x_4595_;
v_isShared_4599_ = v_isSharedCheck_4620_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_pos_4596_);
lean_dec(v___x_4595_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4620_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v_byteArray_4600_; lean_object* v_start_4601_; lean_object* v_stop_4602_; lean_object* v___x_4603_; 
v_byteArray_4600_ = lean_ctor_get(v___y_4588_, 0);
lean_inc_ref(v_byteArray_4600_);
v_start_4601_ = lean_ctor_get(v___y_4588_, 1);
lean_inc(v_start_4601_);
v_stop_4602_ = lean_ctor_get(v___y_4588_, 2);
lean_inc(v_stop_4602_);
lean_dec_ref(v___y_4588_);
v___x_4603_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_byteArray_4600_, v_start_4601_, v_stop_4602_);
lean_dec(v_stop_4602_);
lean_dec(v_start_4601_);
if (!lean_is_scalar(v___x_4603_))
{
lean_object* v_val_4604_; lean_object* v_start_4605_; lean_object* v_stop_4606_; lean_object* v___x_4607_; 
v_val_4604_ = lean_ctor_get(v___x_4603_, 0);
lean_inc(v_val_4604_);
lean_dec_ref_known(v___x_4603_, 1);
v_start_4605_ = lean_ctor_get(v___y_4589_, 1);
lean_inc(v_start_4605_);
v_stop_4606_ = lean_ctor_get(v___y_4589_, 2);
lean_inc(v_stop_4606_);
lean_dec_ref(v___y_4589_);
v___x_4607_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_byteArray_4600_, v_start_4605_, v_stop_4606_);
lean_dec(v_start_4605_);
lean_dec_ref(v_byteArray_4600_);
if (!lean_is_scalar(v___x_4607_))
{
lean_object* v_val_4608_; lean_object* v___x_4610_; uint8_t v_isShared_4611_; uint8_t v_isSharedCheck_4619_; 
v_val_4608_ = lean_ctor_get(v___x_4607_, 0);
v_isSharedCheck_4619_ = !lean_is_exclusive(v___x_4607_);
if (v_isSharedCheck_4619_ == 0)
{
v___x_4610_ = v___x_4607_;
v_isShared_4611_ = v_isSharedCheck_4619_;
goto v_resetjp_4609_;
}
else
{
lean_inc(v_val_4608_);
lean_dec(v___x_4607_);
v___x_4610_ = lean_box(0);
v_isShared_4611_ = v_isSharedCheck_4619_;
goto v_resetjp_4609_;
}
v_resetjp_4609_:
{
lean_object* v___x_4612_; lean_object* v___x_4614_; 
v___x_4612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4612_, 0, v_val_4604_);
lean_ctor_set(v___x_4612_, 1, v_val_4608_);
if (v_isShared_4611_ == 0)
{
lean_ctor_set(v___x_4610_, 0, v___x_4612_);
v___x_4614_ = v___x_4610_;
goto v_reusejp_4613_;
}
else
{
lean_object* v_reuseFailAlloc_4618_; 
v_reuseFailAlloc_4618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4618_, 0, v___x_4612_);
v___x_4614_ = v_reuseFailAlloc_4618_;
goto v_reusejp_4613_;
}
v_reusejp_4613_:
{
lean_object* v___x_4616_; 
if (v_isShared_4599_ == 0)
{
lean_ctor_set(v___x_4598_, 1, v___x_4614_);
v___x_4616_ = v___x_4598_;
goto v_reusejp_4615_;
}
else
{
lean_object* v_reuseFailAlloc_4617_; 
v_reuseFailAlloc_4617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4617_, 0, v_pos_4596_);
lean_ctor_set(v_reuseFailAlloc_4617_, 1, v___x_4614_);
v___x_4616_ = v_reuseFailAlloc_4617_;
goto v_reusejp_4615_;
}
v_reusejp_4615_:
{
return v___x_4616_;
}
}
}
}
else
{
lean_dec(v_val_4604_);
lean_del_object(v___x_4598_);
v___y_4584_ = v_pos_4596_;
goto v___jp_4583_;
}
}
else
{
lean_dec_ref(v_byteArray_4600_);
lean_del_object(v___x_4598_);
lean_dec_ref(v___y_4589_);
v___y_4584_ = v_pos_4596_;
goto v___jp_4583_;
}
}
}
else
{
lean_object* v_pos_4622_; lean_object* v_err_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4630_; 
lean_dec_ref(v___y_4589_);
lean_dec_ref(v___y_4588_);
v_pos_4622_ = lean_ctor_get(v___x_4595_, 0);
v_err_4623_ = lean_ctor_get(v___x_4595_, 1);
v_isSharedCheck_4630_ = !lean_is_exclusive(v___x_4595_);
if (v_isSharedCheck_4630_ == 0)
{
v___x_4625_ = v___x_4595_;
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_err_4623_);
lean_inc(v_pos_4622_);
lean_dec(v___x_4595_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4628_; 
if (v_isShared_4626_ == 0)
{
v___x_4628_ = v___x_4625_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4629_; 
v_reuseFailAlloc_4629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4629_, 0, v_pos_4622_);
lean_ctor_set(v_reuseFailAlloc_4629_, 1, v_err_4623_);
v___x_4628_ = v_reuseFailAlloc_4629_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
return v___x_4628_;
}
}
}
}
else
{
lean_object* v_pos_4631_; lean_object* v_err_4632_; lean_object* v___x_4634_; uint8_t v_isShared_4635_; uint8_t v_isSharedCheck_4639_; 
lean_dec_ref(v___y_4589_);
lean_dec_ref(v___y_4588_);
v_pos_4631_ = lean_ctor_get(v___x_4592_, 0);
v_err_4632_ = lean_ctor_get(v___x_4592_, 1);
v_isSharedCheck_4639_ = !lean_is_exclusive(v___x_4592_);
if (v_isSharedCheck_4639_ == 0)
{
v___x_4634_ = v___x_4592_;
v_isShared_4635_ = v_isSharedCheck_4639_;
goto v_resetjp_4633_;
}
else
{
lean_inc(v_err_4632_);
lean_inc(v_pos_4631_);
lean_dec(v___x_4592_);
v___x_4634_ = lean_box(0);
v_isShared_4635_ = v_isSharedCheck_4639_;
goto v_resetjp_4633_;
}
v_resetjp_4633_:
{
lean_object* v___x_4637_; 
if (v_isShared_4635_ == 0)
{
v___x_4637_ = v___x_4634_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v_pos_4631_);
lean_ctor_set(v_reuseFailAlloc_4638_, 1, v_err_4632_);
v___x_4637_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
return v___x_4637_;
}
}
}
}
v___jp_4640_:
{
lean_object* v___x_4645_; lean_object* v___x_4646_; uint8_t v___x_4647_; 
lean_inc(v___y_4644_);
lean_inc_ref(v___y_4641_);
v___x_4645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4645_, 0, v___y_4641_);
lean_ctor_set(v___x_4645_, 1, v___y_4644_);
v___x_4646_ = lean_byte_array_size(v___y_4641_);
v___x_4647_ = lean_nat_dec_lt(v___y_4644_, v___x_4646_);
if (v___x_4647_ == 0)
{
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4641_);
v___y_4588_ = v___y_4642_;
v___y_4589_ = v___y_4643_;
v_pos_4590_ = v___x_4645_;
goto v___jp_4587_;
}
else
{
uint8_t v___x_4648_; uint32_t v___x_4649_; uint32_t v___x_4650_; uint8_t v___x_4651_; 
v___x_4648_ = lean_byte_array_fget(v___y_4641_, v___y_4644_);
lean_dec(v___y_4644_);
lean_dec_ref(v___y_4641_);
v___x_4649_ = lean_uint8_to_uint32(v___x_4648_);
v___x_4650_ = 32;
v___x_4651_ = lean_uint32_dec_eq(v___x_4649_, v___x_4650_);
if (v___x_4651_ == 0)
{
uint32_t v___x_4652_; uint8_t v___x_4653_; 
v___x_4652_ = 9;
v___x_4653_ = lean_uint32_dec_eq(v___x_4649_, v___x_4652_);
if (v___x_4653_ == 0)
{
v___y_4588_ = v___y_4642_;
v___y_4589_ = v___y_4643_;
v_pos_4590_ = v___x_4645_;
goto v___jp_4587_;
}
else
{
lean_dec_ref(v___y_4643_);
lean_dec_ref(v___y_4642_);
v_pos_4580_ = v___x_4645_;
goto v___jp_4579_;
}
}
else
{
lean_dec_ref(v___y_4643_);
lean_dec_ref(v___y_4642_);
v_pos_4580_ = v___x_4645_;
goto v___jp_4579_;
}
}
}
v___jp_4654_:
{
lean_object* v___x_4660_; uint8_t v___x_4661_; 
v___x_4660_ = lean_byte_array_size(v___y_4655_);
v___x_4661_ = lean_nat_dec_le(v___x_4660_, v___y_4659_);
if (v___x_4661_ == 0)
{
lean_dec(v___y_4658_);
v___y_4641_ = v___y_4655_;
v___y_4642_ = v___y_4656_;
v___y_4643_ = v___y_4657_;
v___y_4644_ = v___y_4659_;
goto v___jp_4640_;
}
else
{
uint8_t v___x_4662_; 
v___x_4662_ = lean_nat_dec_lt(v___y_4659_, v___y_4658_);
lean_dec(v___y_4658_);
if (v___x_4662_ == 0)
{
v___y_4641_ = v___y_4655_;
v___y_4642_ = v___y_4656_;
v___y_4643_ = v___y_4657_;
v___y_4644_ = v___y_4659_;
goto v___jp_4640_;
}
else
{
lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; 
lean_dec_ref(v___y_4657_);
lean_dec_ref(v___y_4656_);
v___x_4663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4663_, 0, v___y_4655_);
lean_ctor_set(v___x_4663_, 1, v___y_4659_);
v___x_4664_ = lean_box(0);
v___x_4665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4665_, 0, v___x_4663_);
lean_ctor_set(v___x_4665_, 1, v___x_4664_);
return v___x_4665_;
}
}
}
v___jp_4666_:
{
uint8_t v___x_4673_; 
v___x_4673_ = lean_nat_dec_le(v___y_4671_, v___y_4672_);
if (v___x_4673_ == 0)
{
lean_dec(v___y_4672_);
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___y_4668_;
v___y_4657_ = v___y_4669_;
v___y_4658_ = v___y_4670_;
v___y_4659_ = v___y_4671_;
goto v___jp_4654_;
}
else
{
lean_object* v___x_4674_; uint8_t v___x_4675_; 
v___x_4674_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4675_ = lean_nat_dec_lt(v___y_4672_, v___x_4674_);
if (v___x_4675_ == 0)
{
lean_dec(v___y_4672_);
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___y_4668_;
v___y_4657_ = v___y_4669_;
v___y_4658_ = v___y_4670_;
v___y_4659_ = v___y_4671_;
goto v___jp_4654_;
}
else
{
size_t v___x_4676_; size_t v___x_4677_; size_t v___x_4678_; lean_object* v___x_4679_; 
v___x_4676_ = lean_usize_of_nat(v___y_4671_);
lean_dec(v___y_4671_);
v___x_4677_ = lean_usize_of_nat(v___y_4672_);
lean_dec(v___y_4672_);
v___x_4678_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4667_, v___x_4676_, v___x_4677_);
v___x_4679_ = lean_usize_to_nat(v___x_4678_);
v___y_4655_ = v___y_4667_;
v___y_4656_ = v___y_4668_;
v___y_4657_ = v___y_4669_;
v___y_4658_ = v___y_4670_;
v___y_4659_ = v___x_4679_;
goto v___jp_4654_;
}
}
}
v___jp_4680_:
{
lean_object* v___x_4687_; lean_object* v_stop_4688_; lean_object* v___x_4689_; uint8_t v___x_4690_; 
lean_inc_ref(v___y_4681_);
v___x_4687_ = l_ByteArray_toByteSlice(v___y_4681_, v_lower_4685_, v_upper_4686_);
v_stop_4688_ = lean_nat_add(v___y_4684_, v___y_4682_);
v___x_4689_ = lean_byte_array_size(v___y_4681_);
v___x_4690_ = lean_nat_dec_le(v_stop_4688_, v___x_4689_);
if (v___x_4690_ == 0)
{
v___y_4667_ = v___y_4681_;
v___y_4668_ = v___y_4683_;
v___y_4669_ = v___x_4687_;
v___y_4670_ = v_stop_4688_;
v___y_4671_ = v___y_4684_;
v___y_4672_ = v___x_4689_;
goto v___jp_4666_;
}
else
{
lean_inc(v_stop_4688_);
v___y_4667_ = v___y_4681_;
v___y_4668_ = v___y_4683_;
v___y_4669_ = v___x_4687_;
v___y_4670_ = v_stop_4688_;
v___y_4671_ = v___y_4684_;
v___y_4672_ = v_stop_4688_;
goto v___jp_4666_;
}
}
v___jp_4691_:
{
uint8_t v___x_4698_; 
v___x_4698_ = lean_nat_dec_le(v___y_4696_, v___y_4692_);
if (v___x_4698_ == 0)
{
v___y_4681_ = v___y_4693_;
v___y_4682_ = v___y_4695_;
v___y_4683_ = v___y_4694_;
v___y_4684_ = v___y_4696_;
v_lower_4685_ = v___y_4697_;
v_upper_4686_ = v___y_4692_;
goto v___jp_4680_;
}
else
{
lean_dec(v___y_4692_);
lean_inc(v___y_4696_);
v___y_4681_ = v___y_4693_;
v___y_4682_ = v___y_4695_;
v___y_4683_ = v___y_4694_;
v___y_4684_ = v___y_4696_;
v_lower_4685_ = v___y_4697_;
v_upper_4686_ = v___y_4696_;
goto v___jp_4680_;
}
}
v___jp_4699_:
{
lean_object* v___x_4705_; lean_object* v___x_4706_; uint8_t v___x_4707_; 
v___x_4705_ = lean_unsigned_to_nat(0u);
v___x_4706_ = lean_byte_array_size(v___y_4701_);
v___x_4707_ = lean_nat_dec_le(v___y_4700_, v___x_4705_);
if (v___x_4707_ == 0)
{
v___y_4692_ = v___x_4706_;
v___y_4693_ = v___y_4701_;
v___y_4694_ = v___y_4703_;
v___y_4695_ = v___y_4702_;
v___y_4696_ = v___y_4704_;
v___y_4697_ = v___y_4700_;
goto v___jp_4691_;
}
else
{
lean_dec(v___y_4700_);
v___y_4692_ = v___x_4706_;
v___y_4693_ = v___y_4701_;
v___y_4694_ = v___y_4703_;
v___y_4695_ = v___y_4702_;
v___y_4696_ = v___y_4704_;
v___y_4697_ = v___x_4705_;
goto v___jp_4691_;
}
}
v___jp_4708_:
{
lean_object* v___x_4715_; uint8_t v___x_4716_; 
v___x_4715_ = lean_byte_array_size(v___y_4710_);
v___x_4716_ = lean_nat_dec_le(v___x_4715_, v___y_4714_);
if (v___x_4716_ == 0)
{
lean_dec(v___y_4711_);
v___y_4700_ = v___y_4709_;
v___y_4701_ = v___y_4710_;
v___y_4702_ = v___y_4713_;
v___y_4703_ = v___y_4712_;
v___y_4704_ = v___y_4714_;
goto v___jp_4699_;
}
else
{
uint8_t v___x_4717_; 
v___x_4717_ = lean_nat_dec_lt(v___y_4714_, v___y_4711_);
lean_dec(v___y_4711_);
if (v___x_4717_ == 0)
{
v___y_4700_ = v___y_4709_;
v___y_4701_ = v___y_4710_;
v___y_4702_ = v___y_4713_;
v___y_4703_ = v___y_4712_;
v___y_4704_ = v___y_4714_;
goto v___jp_4699_;
}
else
{
lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; 
lean_dec_ref(v___y_4712_);
lean_dec(v___y_4709_);
v___x_4718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4718_, 0, v___y_4710_);
lean_ctor_set(v___x_4718_, 1, v___y_4714_);
v___x_4719_ = lean_box(0);
v___x_4720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4720_, 0, v___x_4718_);
lean_ctor_set(v___x_4720_, 1, v___x_4719_);
return v___x_4720_;
}
}
}
v___jp_4721_:
{
uint8_t v___x_4728_; 
v___x_4728_ = lean_nat_dec_le(v___y_4722_, v___y_4727_);
if (v___x_4728_ == 0)
{
lean_dec(v___y_4727_);
lean_inc(v___y_4722_);
v___y_4709_ = v___y_4722_;
v___y_4710_ = v___y_4723_;
v___y_4711_ = v___y_4724_;
v___y_4712_ = v___y_4726_;
v___y_4713_ = v___y_4725_;
v___y_4714_ = v___y_4722_;
goto v___jp_4708_;
}
else
{
lean_object* v___x_4729_; uint8_t v___x_4730_; 
v___x_4729_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4730_ = lean_nat_dec_lt(v___y_4727_, v___x_4729_);
if (v___x_4730_ == 0)
{
lean_dec(v___y_4727_);
lean_inc(v___y_4722_);
v___y_4709_ = v___y_4722_;
v___y_4710_ = v___y_4723_;
v___y_4711_ = v___y_4724_;
v___y_4712_ = v___y_4726_;
v___y_4713_ = v___y_4725_;
v___y_4714_ = v___y_4722_;
goto v___jp_4708_;
}
else
{
size_t v___x_4731_; size_t v___x_4732_; size_t v___x_4733_; lean_object* v___x_4734_; 
v___x_4731_ = lean_usize_of_nat(v___y_4722_);
v___x_4732_ = lean_usize_of_nat(v___y_4727_);
lean_dec(v___y_4727_);
v___x_4733_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_4723_, v___x_4731_, v___x_4732_);
v___x_4734_ = lean_usize_to_nat(v___x_4733_);
v___y_4709_ = v___y_4722_;
v___y_4710_ = v___y_4723_;
v___y_4711_ = v___y_4724_;
v___y_4712_ = v___y_4726_;
v___y_4713_ = v___y_4725_;
v___y_4714_ = v___x_4734_;
goto v___jp_4708_;
}
}
}
v___jp_4735_:
{
lean_object* v_stop_4741_; lean_object* v___x_4742_; uint8_t v___x_4743_; 
v_stop_4741_ = lean_nat_add(v_idx_4740_, v___y_4736_);
v___x_4742_ = lean_byte_array_size(v_array_4739_);
v___x_4743_ = lean_nat_dec_le(v_stop_4741_, v___x_4742_);
if (v___x_4743_ == 0)
{
v___y_4722_ = v_idx_4740_;
v___y_4723_ = v_array_4739_;
v___y_4724_ = v_stop_4741_;
v___y_4725_ = v___y_4737_;
v___y_4726_ = v___y_4738_;
v___y_4727_ = v___x_4742_;
goto v___jp_4721_;
}
else
{
lean_inc(v_stop_4741_);
v___y_4722_ = v_idx_4740_;
v___y_4723_ = v_array_4739_;
v___y_4724_ = v_stop_4741_;
v___y_4725_ = v___y_4737_;
v___y_4726_ = v___y_4738_;
v___y_4727_ = v_stop_4741_;
goto v___jp_4721_;
}
}
v___jp_4744_:
{
uint8_t v___x_4751_; 
v___x_4751_ = lean_nat_dec_lt(v___y_4746_, v___y_4749_);
lean_dec(v___y_4749_);
if (v___x_4751_ == 0)
{
v___y_4736_ = v___y_4745_;
v___y_4737_ = v___y_4748_;
v___y_4738_ = v___y_4747_;
v_array_4739_ = v___y_4750_;
v_idx_4740_ = v___y_4746_;
goto v___jp_4735_;
}
else
{
lean_object* v___x_4752_; uint8_t v___x_4753_; uint32_t v___x_4754_; uint32_t v___x_4755_; uint8_t v___x_4756_; 
lean_inc(v___y_4746_);
lean_inc_ref(v___y_4750_);
v___x_4752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4752_, 0, v___y_4750_);
lean_ctor_set(v___x_4752_, 1, v___y_4746_);
v___x_4753_ = lean_byte_array_fget(v___y_4750_, v___y_4746_);
v___x_4754_ = lean_uint8_to_uint32(v___x_4753_);
v___x_4755_ = 32;
v___x_4756_ = lean_uint32_dec_eq(v___x_4754_, v___x_4755_);
if (v___x_4756_ == 0)
{
uint32_t v___x_4757_; uint8_t v___x_4758_; 
v___x_4757_ = 9;
v___x_4758_ = lean_uint32_dec_eq(v___x_4754_, v___x_4757_);
if (v___x_4758_ == 0)
{
lean_dec_ref_known(v___x_4752_, 2);
v___y_4736_ = v___y_4745_;
v___y_4737_ = v___y_4748_;
v___y_4738_ = v___y_4747_;
v_array_4739_ = v___y_4750_;
v_idx_4740_ = v___y_4746_;
goto v___jp_4735_;
}
else
{
lean_dec_ref(v___y_4750_);
lean_dec_ref(v___y_4747_);
lean_dec(v___y_4746_);
v_pos_4576_ = v___x_4752_;
goto v___jp_4575_;
}
}
else
{
lean_dec_ref(v___y_4750_);
lean_dec_ref(v___y_4747_);
lean_dec(v___y_4746_);
v_pos_4576_ = v___x_4752_;
goto v___jp_4575_;
}
}
}
v___jp_4759_:
{
uint8_t v___x_4767_; 
v___x_4767_ = lean_nat_dec_le(v___y_4762_, v___y_4766_);
if (v___x_4767_ == 0)
{
lean_dec(v___y_4760_);
v___y_4745_ = v___y_4761_;
v___y_4746_ = v___y_4766_;
v___y_4747_ = v___y_4764_;
v___y_4748_ = v___y_4763_;
v___y_4749_ = v___y_4762_;
v___y_4750_ = v___y_4765_;
goto v___jp_4744_;
}
else
{
uint8_t v___x_4768_; 
v___x_4768_ = lean_nat_dec_lt(v___y_4766_, v___y_4760_);
lean_dec(v___y_4760_);
if (v___x_4768_ == 0)
{
v___y_4745_ = v___y_4761_;
v___y_4746_ = v___y_4766_;
v___y_4747_ = v___y_4764_;
v___y_4748_ = v___y_4763_;
v___y_4749_ = v___y_4762_;
v___y_4750_ = v___y_4765_;
goto v___jp_4744_;
}
else
{
lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; 
lean_dec_ref(v___y_4764_);
lean_dec(v___y_4762_);
v___x_4769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4769_, 0, v___y_4765_);
lean_ctor_set(v___x_4769_, 1, v___y_4766_);
v___x_4770_ = lean_box(0);
v___x_4771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4771_, 0, v___x_4769_);
lean_ctor_set(v___x_4771_, 1, v___x_4770_);
return v___x_4771_;
}
}
}
v___jp_4772_:
{
uint8_t v___x_4782_; 
v___x_4782_ = lean_nat_dec_lt(v___y_4776_, v___y_4781_);
lean_dec(v___y_4776_);
if (v___x_4782_ == 0)
{
lean_dec(v___y_4781_);
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4779_;
v___y_4763_ = v___y_4778_;
v___y_4764_ = v___y_4777_;
v___y_4765_ = v___y_4780_;
v___y_4766_ = v___y_4773_;
goto v___jp_4759_;
}
else
{
lean_object* v___x_4783_; uint8_t v___x_4784_; 
v___x_4783_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4784_ = lean_nat_dec_lt(v___y_4781_, v___x_4783_);
if (v___x_4784_ == 0)
{
lean_dec(v___y_4781_);
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4779_;
v___y_4763_ = v___y_4778_;
v___y_4764_ = v___y_4777_;
v___y_4765_ = v___y_4780_;
v___y_4766_ = v___y_4773_;
goto v___jp_4759_;
}
else
{
size_t v___x_4785_; size_t v___x_4786_; size_t v___x_4787_; lean_object* v___x_4788_; 
v___x_4785_ = lean_usize_of_nat(v___y_4773_);
lean_dec(v___y_4773_);
v___x_4786_ = lean_usize_of_nat(v___y_4781_);
lean_dec(v___y_4781_);
v___x_4787_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4780_, v___x_4785_, v___x_4786_);
v___x_4788_ = lean_usize_to_nat(v___x_4787_);
v___y_4760_ = v___y_4774_;
v___y_4761_ = v___y_4775_;
v___y_4762_ = v___y_4779_;
v___y_4763_ = v___y_4778_;
v___y_4764_ = v___y_4777_;
v___y_4765_ = v___y_4780_;
v___y_4766_ = v___x_4788_;
goto v___jp_4759_;
}
}
}
v___jp_4789_:
{
lean_object* v___x_4796_; uint8_t v___x_4797_; 
v___x_4796_ = lean_byte_array_size(v_array_4794_);
v___x_4797_ = lean_nat_dec_lt(v_idx_4795_, v___x_4796_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; lean_object* v___x_4799_; 
lean_dec(v_idx_4795_);
lean_dec_ref(v_array_4794_);
lean_dec_ref(v___y_4791_);
v___x_4798_ = lean_box(0);
v___x_4799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4799_, 0, v___y_4793_);
lean_ctor_set(v___x_4799_, 1, v___x_4798_);
return v___x_4799_;
}
else
{
uint8_t v___x_4800_; uint8_t v_got_4801_; uint8_t v___x_4802_; 
v___x_4800_ = 58;
v_got_4801_ = lean_byte_array_fget(v_array_4794_, v_idx_4795_);
v___x_4802_ = lean_uint8_dec_eq(v_got_4801_, v___x_4800_);
if (v___x_4802_ == 0)
{
lean_object* v___x_4803_; lean_object* v___x_4804_; 
lean_dec(v_idx_4795_);
lean_dec_ref(v_array_4794_);
lean_dec_ref(v___y_4791_);
v___x_4803_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_4804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4804_, 0, v___y_4793_);
lean_ctor_set(v___x_4804_, 1, v___x_4803_);
return v___x_4804_;
}
else
{
lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v_stop_4807_; uint8_t v___x_4808_; 
lean_dec_ref(v___y_4793_);
v___x_4805_ = lean_unsigned_to_nat(1u);
v___x_4806_ = lean_nat_add(v_idx_4795_, v___x_4805_);
v_stop_4807_ = lean_nat_add(v___x_4806_, v___y_4792_);
v___x_4808_ = lean_nat_dec_le(v_stop_4807_, v___x_4796_);
if (v___x_4808_ == 0)
{
v___y_4773_ = v___x_4806_;
v___y_4774_ = v_stop_4807_;
v___y_4775_ = v___y_4790_;
v___y_4776_ = v_idx_4795_;
v___y_4777_ = v___y_4791_;
v___y_4778_ = v___y_4792_;
v___y_4779_ = v___x_4796_;
v___y_4780_ = v_array_4794_;
v___y_4781_ = v___x_4796_;
goto v___jp_4772_;
}
else
{
lean_inc(v_stop_4807_);
v___y_4773_ = v___x_4806_;
v___y_4774_ = v_stop_4807_;
v___y_4775_ = v___y_4790_;
v___y_4776_ = v_idx_4795_;
v___y_4777_ = v___y_4791_;
v___y_4778_ = v___y_4792_;
v___y_4779_ = v___x_4796_;
v___y_4780_ = v_array_4794_;
v___y_4781_ = v_stop_4807_;
goto v___jp_4772_;
}
}
}
}
v___jp_4809_:
{
uint32_t v___x_4817_; uint8_t v___x_4818_; 
v___x_4817_ = 97;
v___x_4818_ = lean_uint32_dec_le(v___x_4817_, v___y_4813_);
if (v___x_4818_ == 0)
{
v___y_4790_ = v___y_4811_;
v___y_4791_ = v___y_4815_;
v___y_4792_ = v___y_4814_;
v___y_4793_ = v___y_4810_;
v_array_4794_ = v___y_4816_;
v_idx_4795_ = v___y_4812_;
goto v___jp_4789_;
}
else
{
uint32_t v___x_4819_; uint8_t v___x_4820_; 
v___x_4819_ = 122;
v___x_4820_ = lean_uint32_dec_le(v___y_4813_, v___x_4819_);
if (v___x_4820_ == 0)
{
v___y_4790_ = v___y_4811_;
v___y_4791_ = v___y_4815_;
v___y_4792_ = v___y_4814_;
v___y_4793_ = v___y_4810_;
v_array_4794_ = v___y_4816_;
v_idx_4795_ = v___y_4812_;
goto v___jp_4789_;
}
else
{
lean_dec_ref(v___y_4816_);
lean_dec_ref(v___y_4815_);
lean_dec(v___y_4812_);
v_pos_4572_ = v___y_4810_;
goto v___jp_4571_;
}
}
}
v___jp_4821_:
{
uint32_t v___x_4829_; uint8_t v___x_4830_; 
v___x_4829_ = 65;
v___x_4830_ = lean_uint32_dec_le(v___x_4829_, v___y_4825_);
if (v___x_4830_ == 0)
{
v___y_4810_ = v___y_4822_;
v___y_4811_ = v___y_4823_;
v___y_4812_ = v___y_4824_;
v___y_4813_ = v___y_4825_;
v___y_4814_ = v___y_4827_;
v___y_4815_ = v___y_4826_;
v___y_4816_ = v___y_4828_;
goto v___jp_4809_;
}
else
{
uint32_t v___x_4831_; uint8_t v___x_4832_; 
v___x_4831_ = 90;
v___x_4832_ = lean_uint32_dec_le(v___y_4825_, v___x_4831_);
if (v___x_4832_ == 0)
{
v___y_4810_ = v___y_4822_;
v___y_4811_ = v___y_4823_;
v___y_4812_ = v___y_4824_;
v___y_4813_ = v___y_4825_;
v___y_4814_ = v___y_4827_;
v___y_4815_ = v___y_4826_;
v___y_4816_ = v___y_4828_;
goto v___jp_4809_;
}
else
{
lean_dec_ref(v___y_4828_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4824_);
v_pos_4572_ = v___y_4822_;
goto v___jp_4571_;
}
}
}
v___jp_4833_:
{
lean_object* v___x_4842_; lean_object* v___x_4843_; uint8_t v___x_4844_; 
lean_inc_ref(v___y_4839_);
v___x_4842_ = l_ByteArray_toByteSlice(v___y_4839_, v_lower_4840_, v_upper_4841_);
v___x_4843_ = l_ByteSlice_size(v___x_4842_);
v___x_4844_ = lean_nat_dec_eq(v___x_4843_, v___y_4837_);
lean_dec(v___x_4843_);
if (v___x_4844_ == 0)
{
v___y_4790_ = v___y_4835_;
v___y_4791_ = v___x_4842_;
v___y_4792_ = v___y_4838_;
v___y_4793_ = v___y_4834_;
v_array_4794_ = v___y_4839_;
v_idx_4795_ = v___y_4836_;
goto v___jp_4789_;
}
else
{
lean_object* v___x_4845_; uint8_t v___x_4846_; 
v___x_4845_ = lean_byte_array_size(v___y_4839_);
v___x_4846_ = lean_nat_dec_lt(v___y_4836_, v___x_4845_);
if (v___x_4846_ == 0)
{
v___y_4790_ = v___y_4835_;
v___y_4791_ = v___x_4842_;
v___y_4792_ = v___y_4838_;
v___y_4793_ = v___y_4834_;
v_array_4794_ = v___y_4839_;
v_idx_4795_ = v___y_4836_;
goto v___jp_4789_;
}
else
{
uint8_t v___x_4847_; uint32_t v___x_4848_; uint32_t v___x_4849_; uint8_t v___x_4850_; 
v___x_4847_ = lean_byte_array_fget(v___y_4839_, v___y_4836_);
v___x_4848_ = lean_uint8_to_uint32(v___x_4847_);
v___x_4849_ = 33;
v___x_4850_ = lean_uint32_dec_eq(v___x_4848_, v___x_4849_);
if (v___x_4850_ == 0)
{
uint32_t v___x_4851_; uint8_t v___x_4852_; 
v___x_4851_ = 35;
v___x_4852_ = lean_uint32_dec_eq(v___x_4848_, v___x_4851_);
if (v___x_4852_ == 0)
{
uint32_t v___x_4853_; uint8_t v___x_4854_; 
v___x_4853_ = 36;
v___x_4854_ = lean_uint32_dec_eq(v___x_4848_, v___x_4853_);
if (v___x_4854_ == 0)
{
uint32_t v___x_4855_; uint8_t v___x_4856_; 
v___x_4855_ = 37;
v___x_4856_ = lean_uint32_dec_eq(v___x_4848_, v___x_4855_);
if (v___x_4856_ == 0)
{
uint32_t v___x_4857_; uint8_t v___x_4858_; 
v___x_4857_ = 38;
v___x_4858_ = lean_uint32_dec_eq(v___x_4848_, v___x_4857_);
if (v___x_4858_ == 0)
{
uint32_t v___x_4859_; uint8_t v___x_4860_; 
v___x_4859_ = 39;
v___x_4860_ = lean_uint32_dec_eq(v___x_4848_, v___x_4859_);
if (v___x_4860_ == 0)
{
uint32_t v___x_4861_; uint8_t v___x_4862_; 
v___x_4861_ = 42;
v___x_4862_ = lean_uint32_dec_eq(v___x_4848_, v___x_4861_);
if (v___x_4862_ == 0)
{
uint32_t v___x_4863_; uint8_t v___x_4864_; 
v___x_4863_ = 43;
v___x_4864_ = lean_uint32_dec_eq(v___x_4848_, v___x_4863_);
if (v___x_4864_ == 0)
{
uint32_t v___x_4865_; uint8_t v___x_4866_; 
v___x_4865_ = 45;
v___x_4866_ = lean_uint32_dec_eq(v___x_4848_, v___x_4865_);
if (v___x_4866_ == 0)
{
uint32_t v___x_4867_; uint8_t v___x_4868_; 
v___x_4867_ = 46;
v___x_4868_ = lean_uint32_dec_eq(v___x_4848_, v___x_4867_);
if (v___x_4868_ == 0)
{
uint32_t v___x_4869_; uint8_t v___x_4870_; 
v___x_4869_ = 94;
v___x_4870_ = lean_uint32_dec_eq(v___x_4848_, v___x_4869_);
if (v___x_4870_ == 0)
{
uint32_t v___x_4871_; uint8_t v___x_4872_; 
v___x_4871_ = 95;
v___x_4872_ = lean_uint32_dec_eq(v___x_4848_, v___x_4871_);
if (v___x_4872_ == 0)
{
uint32_t v___x_4873_; uint8_t v___x_4874_; 
v___x_4873_ = 96;
v___x_4874_ = lean_uint32_dec_eq(v___x_4848_, v___x_4873_);
if (v___x_4874_ == 0)
{
uint32_t v___x_4875_; uint8_t v___x_4876_; 
v___x_4875_ = 124;
v___x_4876_ = lean_uint32_dec_eq(v___x_4848_, v___x_4875_);
if (v___x_4876_ == 0)
{
uint32_t v___x_4877_; uint8_t v___x_4878_; 
v___x_4877_ = 126;
v___x_4878_ = lean_uint32_dec_eq(v___x_4848_, v___x_4877_);
if (v___x_4878_ == 0)
{
uint32_t v___x_4879_; uint8_t v___x_4880_; 
v___x_4879_ = 48;
v___x_4880_ = lean_uint32_dec_le(v___x_4879_, v___x_4848_);
if (v___x_4880_ == 0)
{
v___y_4822_ = v___y_4834_;
v___y_4823_ = v___y_4835_;
v___y_4824_ = v___y_4836_;
v___y_4825_ = v___x_4848_;
v___y_4826_ = v___x_4842_;
v___y_4827_ = v___y_4838_;
v___y_4828_ = v___y_4839_;
goto v___jp_4821_;
}
else
{
uint32_t v___x_4881_; uint8_t v___x_4882_; 
v___x_4881_ = 57;
v___x_4882_ = lean_uint32_dec_le(v___x_4848_, v___x_4881_);
if (v___x_4882_ == 0)
{
v___y_4822_ = v___y_4834_;
v___y_4823_ = v___y_4835_;
v___y_4824_ = v___y_4836_;
v___y_4825_ = v___x_4848_;
v___y_4826_ = v___x_4842_;
v___y_4827_ = v___y_4838_;
v___y_4828_ = v___y_4839_;
goto v___jp_4821_;
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
else
{
lean_dec_ref(v___x_4842_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4836_);
v_pos_4572_ = v___y_4834_;
goto v___jp_4571_;
}
}
}
}
v___jp_4883_:
{
uint8_t v___x_4892_; 
v___x_4892_ = lean_nat_dec_le(v___y_4886_, v___y_4890_);
if (v___x_4892_ == 0)
{
v___y_4834_ = v___y_4884_;
v___y_4835_ = v___y_4885_;
v___y_4836_ = v___y_4886_;
v___y_4837_ = v___y_4888_;
v___y_4838_ = v___y_4887_;
v___y_4839_ = v___y_4889_;
v_lower_4840_ = v___y_4891_;
v_upper_4841_ = v___y_4890_;
goto v___jp_4833_;
}
else
{
lean_dec(v___y_4890_);
lean_inc(v___y_4886_);
v___y_4834_ = v___y_4884_;
v___y_4835_ = v___y_4885_;
v___y_4836_ = v___y_4886_;
v___y_4837_ = v___y_4888_;
v___y_4838_ = v___y_4887_;
v___y_4839_ = v___y_4889_;
v_lower_4840_ = v___y_4891_;
v_upper_4841_ = v___y_4886_;
goto v___jp_4833_;
}
}
v___jp_4893_:
{
uint8_t v___x_4901_; 
v___x_4901_ = lean_nat_dec_eq(v___y_4896_, v___y_4900_);
if (v___x_4901_ == 0)
{
lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; uint8_t v___x_4905_; 
lean_dec_ref(v___y_4894_);
lean_inc(v___y_4896_);
lean_inc_ref(v___y_4899_);
v___x_4902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4902_, 0, v___y_4899_);
lean_ctor_set(v___x_4902_, 1, v___y_4896_);
v___x_4903_ = lean_unsigned_to_nat(0u);
v___x_4904_ = lean_byte_array_size(v___y_4899_);
v___x_4905_ = lean_nat_dec_le(v___y_4900_, v___x_4903_);
if (v___x_4905_ == 0)
{
v___y_4884_ = v___x_4902_;
v___y_4885_ = v___y_4895_;
v___y_4886_ = v___y_4896_;
v___y_4887_ = v___y_4897_;
v___y_4888_ = v___y_4898_;
v___y_4889_ = v___y_4899_;
v___y_4890_ = v___x_4904_;
v___y_4891_ = v___y_4900_;
goto v___jp_4883_;
}
else
{
lean_dec(v___y_4900_);
v___y_4884_ = v___x_4902_;
v___y_4885_ = v___y_4895_;
v___y_4886_ = v___y_4896_;
v___y_4887_ = v___y_4897_;
v___y_4888_ = v___y_4898_;
v___y_4889_ = v___y_4899_;
v___y_4890_ = v___x_4904_;
v___y_4891_ = v___x_4903_;
goto v___jp_4883_;
}
}
else
{
lean_object* v___x_4906_; lean_object* v___x_4907_; 
lean_dec(v___y_4900_);
lean_dec_ref(v___y_4899_);
lean_dec(v___y_4896_);
v___x_4906_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4907_, 0, v___y_4894_);
lean_ctor_set(v___x_4907_, 1, v___x_4906_);
return v___x_4907_;
}
}
v___jp_4908_:
{
lean_object* v___x_4917_; uint8_t v___x_4918_; 
v___x_4917_ = lean_byte_array_size(v___y_4914_);
v___x_4918_ = lean_nat_dec_le(v___x_4917_, v___y_4916_);
if (v___x_4918_ == 0)
{
lean_dec(v___y_4911_);
v___y_4894_ = v___y_4909_;
v___y_4895_ = v___y_4910_;
v___y_4896_ = v___y_4916_;
v___y_4897_ = v___y_4913_;
v___y_4898_ = v___y_4912_;
v___y_4899_ = v___y_4914_;
v___y_4900_ = v___y_4915_;
goto v___jp_4893_;
}
else
{
uint8_t v___x_4919_; 
v___x_4919_ = lean_nat_dec_lt(v___y_4916_, v___y_4911_);
lean_dec(v___y_4911_);
if (v___x_4919_ == 0)
{
v___y_4894_ = v___y_4909_;
v___y_4895_ = v___y_4910_;
v___y_4896_ = v___y_4916_;
v___y_4897_ = v___y_4913_;
v___y_4898_ = v___y_4912_;
v___y_4899_ = v___y_4914_;
v___y_4900_ = v___y_4915_;
goto v___jp_4893_;
}
else
{
lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; 
lean_dec(v___y_4915_);
lean_dec_ref(v___y_4909_);
v___x_4920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4920_, 0, v___y_4914_);
lean_ctor_set(v___x_4920_, 1, v___y_4916_);
v___x_4921_ = lean_box(0);
v___x_4922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4922_, 0, v___x_4920_);
lean_ctor_set(v___x_4922_, 1, v___x_4921_);
return v___x_4922_;
}
}
}
v___jp_4923_:
{
uint8_t v___x_4932_; 
v___x_4932_ = lean_nat_dec_le(v___y_4930_, v___y_4931_);
if (v___x_4932_ == 0)
{
lean_dec(v___y_4931_);
lean_inc(v___y_4930_);
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___y_4928_;
v___y_4913_ = v___y_4927_;
v___y_4914_ = v___y_4929_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___y_4930_;
goto v___jp_4908_;
}
else
{
lean_object* v___x_4933_; uint8_t v___x_4934_; 
v___x_4933_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4934_ = lean_nat_dec_lt(v___y_4931_, v___x_4933_);
if (v___x_4934_ == 0)
{
lean_dec(v___y_4931_);
lean_inc(v___y_4930_);
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___y_4928_;
v___y_4913_ = v___y_4927_;
v___y_4914_ = v___y_4929_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___y_4930_;
goto v___jp_4908_;
}
else
{
size_t v___x_4935_; size_t v___x_4936_; size_t v___x_4937_; lean_object* v___x_4938_; 
v___x_4935_ = lean_usize_of_nat(v___y_4930_);
v___x_4936_ = lean_usize_of_nat(v___y_4931_);
lean_dec(v___y_4931_);
v___x_4937_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4929_, v___x_4935_, v___x_4936_);
v___x_4938_ = lean_usize_to_nat(v___x_4937_);
v___y_4909_ = v___y_4924_;
v___y_4910_ = v___y_4925_;
v___y_4911_ = v___y_4926_;
v___y_4912_ = v___y_4928_;
v___y_4913_ = v___y_4927_;
v___y_4914_ = v___y_4929_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___x_4938_;
goto v___jp_4908_;
}
}
}
v___jp_4939_:
{
lean_object* v_maxHeaderNameLength_4941_; lean_object* v_maxHeaderValueLength_4942_; lean_object* v_maxSpaceSequence_4943_; lean_object* v_array_4944_; lean_object* v_idx_4945_; lean_object* v_stop_4946_; lean_object* v___x_4947_; uint8_t v___x_4948_; 
v_maxHeaderNameLength_4941_ = lean_ctor_get(v_limits_4569_, 8);
v_maxHeaderValueLength_4942_ = lean_ctor_get(v_limits_4569_, 9);
v_maxSpaceSequence_4943_ = lean_ctor_get(v_limits_4569_, 10);
v_array_4944_ = lean_ctor_get(v_pos_4940_, 0);
lean_inc_ref(v_array_4944_);
v_idx_4945_ = lean_ctor_get(v_pos_4940_, 1);
lean_inc(v_idx_4945_);
v_stop_4946_ = lean_nat_add(v_idx_4945_, v_maxHeaderNameLength_4941_);
v___x_4947_ = lean_byte_array_size(v_array_4944_);
v___x_4948_ = lean_nat_dec_le(v_stop_4946_, v___x_4947_);
if (v___x_4948_ == 0)
{
v___y_4924_ = v_pos_4940_;
v___y_4925_ = v_maxHeaderValueLength_4942_;
v___y_4926_ = v_stop_4946_;
v___y_4927_ = v_maxSpaceSequence_4943_;
v___y_4928_ = v_maxHeaderNameLength_4941_;
v___y_4929_ = v_array_4944_;
v___y_4930_ = v_idx_4945_;
v___y_4931_ = v___x_4947_;
goto v___jp_4923_;
}
else
{
lean_inc(v_stop_4946_);
v___y_4924_ = v_pos_4940_;
v___y_4925_ = v_maxHeaderValueLength_4942_;
v___y_4926_ = v_stop_4946_;
v___y_4927_ = v_maxSpaceSequence_4943_;
v___y_4928_ = v_maxHeaderNameLength_4941_;
v___y_4929_ = v_array_4944_;
v___y_4930_ = v_idx_4945_;
v___y_4931_ = v_stop_4946_;
goto v___jp_4923_;
}
}
v___jp_4949_:
{
lean_object* v___x_4951_; lean_object* v___x_4952_; 
v___x_4951_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4952_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4951_, v_pos_4950_);
if (lean_ptr_tag(v___x_4952_) == 0)
{
lean_object* v_pos_4953_; lean_object* v___x_4955_; uint8_t v_isShared_4956_; uint8_t v_isSharedCheck_4961_; 
v_pos_4953_ = lean_ctor_get(v___x_4952_, 0);
v_isSharedCheck_4961_ = !lean_is_exclusive(v___x_4952_);
if (v_isSharedCheck_4961_ == 0)
{
lean_object* v_unused_4962_; 
v_unused_4962_ = lean_ctor_get(v___x_4952_, 1);
lean_dec(v_unused_4962_);
v___x_4955_ = v___x_4952_;
v_isShared_4956_ = v_isSharedCheck_4961_;
goto v_resetjp_4954_;
}
else
{
lean_inc(v_pos_4953_);
lean_dec(v___x_4952_);
v___x_4955_ = lean_box(0);
v_isShared_4956_ = v_isSharedCheck_4961_;
goto v_resetjp_4954_;
}
v_resetjp_4954_:
{
lean_object* v___x_4957_; lean_object* v___x_4959_; 
v___x_4957_ = lean_box(0);
if (v_isShared_4956_ == 0)
{
lean_ctor_set(v___x_4955_, 1, v___x_4957_);
v___x_4959_ = v___x_4955_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_pos_4953_);
lean_ctor_set(v_reuseFailAlloc_4960_, 1, v___x_4957_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
else
{
lean_object* v_pos_4963_; lean_object* v_err_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4971_; 
v_pos_4963_ = lean_ctor_get(v___x_4952_, 0);
v_err_4964_ = lean_ctor_get(v___x_4952_, 1);
v_isSharedCheck_4971_ = !lean_is_exclusive(v___x_4952_);
if (v_isSharedCheck_4971_ == 0)
{
v___x_4966_ = v___x_4952_;
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_err_4964_);
lean_inc(v_pos_4963_);
lean_dec(v___x_4952_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
lean_object* v___x_4969_; 
if (v_isShared_4967_ == 0)
{
v___x_4969_ = v___x_4966_;
goto v_reusejp_4968_;
}
else
{
lean_object* v_reuseFailAlloc_4970_; 
v_reuseFailAlloc_4970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4970_, 0, v_pos_4963_);
lean_ctor_set(v_reuseFailAlloc_4970_, 1, v_err_4964_);
v___x_4969_ = v_reuseFailAlloc_4970_;
goto v_reusejp_4968_;
}
v_reusejp_4968_:
{
return v___x_4969_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object* v_limits_4981_, lean_object* v_a_4982_){
_start:
{
lean_object* v_res_4983_; 
v_res_4983_ = l_Std_Http_Protocol_H1_parseHeaderField(v_limits_4981_, v_a_4982_);
lean_dec_ref(v_limits_4981_);
return v_res_4983_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object* v_limits_4984_, lean_object* v_a_4985_){
_start:
{
lean_object* v___y_4987_; lean_object* v___y_4988_; lean_object* v_pos_4998_; lean_object* v_res_4999_; lean_object* v_pos_5028_; lean_object* v___y_5032_; lean_object* v___y_5033_; lean_object* v___y_5034_; lean_object* v___y_5045_; lean_object* v___y_5046_; lean_object* v___y_5047_; lean_object* v___y_5048_; lean_object* v___y_5056_; lean_object* v___y_5057_; lean_object* v___y_5058_; lean_object* v___y_5059_; lean_object* v___y_5060_; lean_object* v_pos_5069_; lean_object* v_maxHeaderValueLength_5072_; lean_object* v_maxSpaceSequence_5073_; lean_object* v_array_5075_; lean_object* v_idx_5076_; lean_object* v_res_5077_; lean_object* v___y_5082_; lean_object* v___y_5083_; lean_object* v_lower_5084_; lean_object* v_upper_5085_; lean_object* v___y_5091_; lean_object* v___y_5092_; lean_object* v___y_5093_; lean_object* v___y_5094_; lean_object* v___y_5095_; lean_object* v___y_5098_; lean_object* v___y_5099_; lean_object* v___y_5100_; lean_object* v___y_5106_; lean_object* v___y_5107_; lean_object* v___y_5108_; lean_object* v___y_5109_; lean_object* v___y_5119_; lean_object* v___y_5120_; lean_object* v___y_5121_; lean_object* v___y_5122_; lean_object* v_array_5131_; lean_object* v_idx_5132_; lean_object* v_array_5136_; lean_object* v_idx_5137_; lean_object* v___x_5139_; uint8_t v_isShared_5140_; uint8_t v_isSharedCheck_5174_; 
v_maxHeaderValueLength_5072_ = lean_ctor_get(v_limits_4984_, 9);
v_maxSpaceSequence_5073_ = lean_ctor_get(v_limits_4984_, 10);
v_array_5136_ = lean_ctor_get(v_a_4985_, 0);
v_idx_5137_ = lean_ctor_get(v_a_4985_, 1);
v_isSharedCheck_5174_ = !lean_is_exclusive(v_a_4985_);
if (v_isSharedCheck_5174_ == 0)
{
v___x_5139_ = v_a_4985_;
v_isShared_5140_ = v_isSharedCheck_5174_;
goto v_resetjp_5138_;
}
else
{
lean_inc(v_idx_5137_);
lean_inc(v_array_5136_);
lean_dec(v_a_4985_);
v___x_5139_ = lean_box(0);
v_isShared_5140_ = v_isSharedCheck_5174_;
goto v_resetjp_5138_;
}
v___jp_4986_:
{
lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; 
v___x_4989_ = lean_unsigned_to_nat(0u);
v___x_4990_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4991_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___y_4988_, v___x_4989_, v___x_4990_);
lean_dec_ref(v___y_4988_);
v___x_4992_ = lean_string_utf8_byte_size(v___x_4991_);
v___x_4993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4993_, 0, v___x_4991_);
lean_ctor_set(v___x_4993_, 1, v___x_4989_);
lean_ctor_set(v___x_4993_, 2, v___x_4992_);
v___x_4994_ = l_String_Slice_trimAscii(v___x_4993_);
v___x_4995_ = l_String_Slice_toString(v___x_4994_);
lean_dec_ref(v___x_4994_);
v___x_4996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4996_, 0, v___y_4987_);
lean_ctor_set(v___x_4996_, 1, v___x_4995_);
return v___x_4996_;
}
v___jp_4997_:
{
lean_object* v___x_5000_; 
v___x_5000_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4984_, v_res_4999_, v_pos_4998_);
if (lean_ptr_tag(v___x_5000_) == 0)
{
lean_object* v_pos_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; 
v_pos_5001_ = lean_ctor_get(v___x_5000_, 0);
lean_inc(v_pos_5001_);
lean_dec_ref_known(v___x_5000_, 2);
v___x_5002_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5003_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5002_, v_pos_5001_);
if (lean_ptr_tag(v___x_5003_) == 0)
{
if (!lean_is_scalar(v_res_4999_))
{
lean_object* v_pos_5006_; lean_object* v_val_5007_; lean_object* v___x_5008_; 
v_pos_5006_ = lean_ctor_get(v___x_5003_, 0);
lean_inc(v_pos_5006_);
lean_dec_ref_known(v___x_5003_, 2);
v_val_5007_ = lean_ctor_get(v_res_4999_, 0);
lean_inc(v_val_5007_);
lean_dec_ref_known(v_res_4999_, 1);
v___x_5008_ = l_ByteSlice_toByteArray(v_val_5007_);
lean_dec(v_val_5007_);
v___y_4987_ = v_pos_5006_;
v___y_4988_ = v___x_5008_;
goto v___jp_4986_;
}
else
{
lean_object* v_pos_5004_; lean_object* v___x_5005_; 
v_pos_5004_ = lean_ctor_get(v___x_5003_, 0);
lean_inc(v_pos_5004_);
lean_dec_ref_known(v___x_5003_, 2);
v___x_5005_ = l_ByteArray_empty;
v___y_4987_ = v_pos_5004_;
v___y_4988_ = v___x_5005_;
goto v___jp_4986_;
}
}
else
{
lean_object* v_pos_5009_; lean_object* v_err_5010_; lean_object* v___x_5012_; uint8_t v_isShared_5013_; uint8_t v_isSharedCheck_5017_; 
lean_dec(v_res_4999_);
v_pos_5009_ = lean_ctor_get(v___x_5003_, 0);
v_err_5010_ = lean_ctor_get(v___x_5003_, 1);
v_isSharedCheck_5017_ = !lean_is_exclusive(v___x_5003_);
if (v_isSharedCheck_5017_ == 0)
{
v___x_5012_ = v___x_5003_;
v_isShared_5013_ = v_isSharedCheck_5017_;
goto v_resetjp_5011_;
}
else
{
lean_inc(v_err_5010_);
lean_inc(v_pos_5009_);
lean_dec(v___x_5003_);
v___x_5012_ = lean_box(0);
v_isShared_5013_ = v_isSharedCheck_5017_;
goto v_resetjp_5011_;
}
v_resetjp_5011_:
{
lean_object* v___x_5015_; 
if (v_isShared_5013_ == 0)
{
v___x_5015_ = v___x_5012_;
goto v_reusejp_5014_;
}
else
{
lean_object* v_reuseFailAlloc_5016_; 
v_reuseFailAlloc_5016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5016_, 0, v_pos_5009_);
lean_ctor_set(v_reuseFailAlloc_5016_, 1, v_err_5010_);
v___x_5015_ = v_reuseFailAlloc_5016_;
goto v_reusejp_5014_;
}
v_reusejp_5014_:
{
return v___x_5015_;
}
}
}
}
else
{
lean_object* v_pos_5018_; lean_object* v_err_5019_; lean_object* v___x_5021_; uint8_t v_isShared_5022_; uint8_t v_isSharedCheck_5026_; 
lean_dec(v_res_4999_);
v_pos_5018_ = lean_ctor_get(v___x_5000_, 0);
v_err_5019_ = lean_ctor_get(v___x_5000_, 1);
v_isSharedCheck_5026_ = !lean_is_exclusive(v___x_5000_);
if (v_isSharedCheck_5026_ == 0)
{
v___x_5021_ = v___x_5000_;
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
else
{
lean_inc(v_err_5019_);
lean_inc(v_pos_5018_);
lean_dec(v___x_5000_);
v___x_5021_ = lean_box(0);
v_isShared_5022_ = v_isSharedCheck_5026_;
goto v_resetjp_5020_;
}
v_resetjp_5020_:
{
lean_object* v___x_5024_; 
if (v_isShared_5022_ == 0)
{
v___x_5024_ = v___x_5021_;
goto v_reusejp_5023_;
}
else
{
lean_object* v_reuseFailAlloc_5025_; 
v_reuseFailAlloc_5025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5025_, 0, v_pos_5018_);
lean_ctor_set(v_reuseFailAlloc_5025_, 1, v_err_5019_);
v___x_5024_ = v_reuseFailAlloc_5025_;
goto v_reusejp_5023_;
}
v_reusejp_5023_:
{
return v___x_5024_;
}
}
}
}
v___jp_5027_:
{
lean_object* v___x_5029_; lean_object* v___x_5030_; 
v___x_5029_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5030_, 0, v_pos_5028_);
lean_ctor_set(v___x_5030_, 1, v___x_5029_);
return v___x_5030_;
}
v___jp_5031_:
{
lean_object* v___x_5035_; lean_object* v___x_5036_; uint8_t v___x_5037_; 
lean_inc(v___y_5034_);
lean_inc_ref(v___y_5033_);
v___x_5035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5035_, 0, v___y_5033_);
lean_ctor_set(v___x_5035_, 1, v___y_5034_);
v___x_5036_ = lean_byte_array_size(v___y_5033_);
v___x_5037_ = lean_nat_dec_lt(v___y_5034_, v___x_5036_);
if (v___x_5037_ == 0)
{
lean_dec(v___y_5034_);
lean_dec_ref(v___y_5033_);
v_pos_4998_ = v___x_5035_;
v_res_4999_ = v___y_5032_;
goto v___jp_4997_;
}
else
{
uint8_t v___x_5038_; uint32_t v___x_5039_; uint32_t v___x_5040_; uint8_t v___x_5041_; 
v___x_5038_ = lean_byte_array_fget(v___y_5033_, v___y_5034_);
lean_dec(v___y_5034_);
lean_dec_ref(v___y_5033_);
v___x_5039_ = lean_uint8_to_uint32(v___x_5038_);
v___x_5040_ = 32;
v___x_5041_ = lean_uint32_dec_eq(v___x_5039_, v___x_5040_);
if (v___x_5041_ == 0)
{
uint32_t v___x_5042_; uint8_t v___x_5043_; 
v___x_5042_ = 9;
v___x_5043_ = lean_uint32_dec_eq(v___x_5039_, v___x_5042_);
if (v___x_5043_ == 0)
{
v_pos_4998_ = v___x_5035_;
v_res_4999_ = v___y_5032_;
goto v___jp_4997_;
}
else
{
lean_dec(v___y_5032_);
v_pos_5028_ = v___x_5035_;
goto v___jp_5027_;
}
}
else
{
lean_dec(v___y_5032_);
v_pos_5028_ = v___x_5035_;
goto v___jp_5027_;
}
}
}
v___jp_5044_:
{
lean_object* v___x_5049_; uint8_t v___x_5050_; 
v___x_5049_ = lean_byte_array_size(v___y_5046_);
v___x_5050_ = lean_nat_dec_le(v___x_5049_, v___y_5048_);
if (v___x_5050_ == 0)
{
lean_dec(v___y_5047_);
v___y_5032_ = v___y_5045_;
v___y_5033_ = v___y_5046_;
v___y_5034_ = v___y_5048_;
goto v___jp_5031_;
}
else
{
uint8_t v___x_5051_; 
v___x_5051_ = lean_nat_dec_lt(v___y_5048_, v___y_5047_);
lean_dec(v___y_5047_);
if (v___x_5051_ == 0)
{
v___y_5032_ = v___y_5045_;
v___y_5033_ = v___y_5046_;
v___y_5034_ = v___y_5048_;
goto v___jp_5031_;
}
else
{
lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; 
lean_dec(v___y_5045_);
v___x_5052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5052_, 0, v___y_5046_);
lean_ctor_set(v___x_5052_, 1, v___y_5048_);
v___x_5053_ = lean_box(0);
v___x_5054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5054_, 0, v___x_5052_);
lean_ctor_set(v___x_5054_, 1, v___x_5053_);
return v___x_5054_;
}
}
}
v___jp_5055_:
{
uint8_t v___x_5061_; 
v___x_5061_ = lean_nat_dec_le(v___y_5059_, v___y_5060_);
if (v___x_5061_ == 0)
{
lean_dec(v___y_5060_);
v___y_5045_ = v___y_5056_;
v___y_5046_ = v___y_5057_;
v___y_5047_ = v___y_5058_;
v___y_5048_ = v___y_5059_;
goto v___jp_5044_;
}
else
{
lean_object* v___x_5062_; uint8_t v___x_5063_; 
v___x_5062_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5063_ = lean_nat_dec_lt(v___y_5060_, v___x_5062_);
if (v___x_5063_ == 0)
{
lean_dec(v___y_5060_);
v___y_5045_ = v___y_5056_;
v___y_5046_ = v___y_5057_;
v___y_5047_ = v___y_5058_;
v___y_5048_ = v___y_5059_;
goto v___jp_5044_;
}
else
{
size_t v___x_5064_; size_t v___x_5065_; size_t v___x_5066_; lean_object* v___x_5067_; 
v___x_5064_ = lean_usize_of_nat(v___y_5059_);
lean_dec(v___y_5059_);
v___x_5065_ = lean_usize_of_nat(v___y_5060_);
lean_dec(v___y_5060_);
v___x_5066_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5057_, v___x_5064_, v___x_5065_);
v___x_5067_ = lean_usize_to_nat(v___x_5066_);
v___y_5045_ = v___y_5056_;
v___y_5046_ = v___y_5057_;
v___y_5047_ = v___y_5058_;
v___y_5048_ = v___x_5067_;
goto v___jp_5044_;
}
}
}
v___jp_5068_:
{
lean_object* v___x_5070_; lean_object* v___x_5071_; 
v___x_5070_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5071_, 0, v_pos_5069_);
lean_ctor_set(v___x_5071_, 1, v___x_5070_);
return v___x_5071_;
}
v___jp_5074_:
{
lean_object* v_stop_5078_; lean_object* v___x_5079_; uint8_t v___x_5080_; 
v_stop_5078_ = lean_nat_add(v_idx_5076_, v_maxSpaceSequence_5073_);
v___x_5079_ = lean_byte_array_size(v_array_5075_);
v___x_5080_ = lean_nat_dec_le(v_stop_5078_, v___x_5079_);
if (v___x_5080_ == 0)
{
v___y_5056_ = v_res_5077_;
v___y_5057_ = v_array_5075_;
v___y_5058_ = v_stop_5078_;
v___y_5059_ = v_idx_5076_;
v___y_5060_ = v___x_5079_;
goto v___jp_5055_;
}
else
{
lean_inc(v_stop_5078_);
v___y_5056_ = v_res_5077_;
v___y_5057_ = v_array_5075_;
v___y_5058_ = v_stop_5078_;
v___y_5059_ = v_idx_5076_;
v___y_5060_ = v_stop_5078_;
goto v___jp_5055_;
}
}
v___jp_5081_:
{
lean_object* v_array_5086_; lean_object* v_idx_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; 
v_array_5086_ = lean_ctor_get(v___y_5082_, 0);
lean_inc_ref(v_array_5086_);
v_idx_5087_ = lean_ctor_get(v___y_5082_, 1);
lean_inc(v_idx_5087_);
lean_dec_ref(v___y_5082_);
v___x_5088_ = l_ByteArray_toByteSlice(v___y_5083_, v_lower_5084_, v_upper_5085_);
v___x_5089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5089_, 0, v___x_5088_);
v_array_5075_ = v_array_5086_;
v_idx_5076_ = v_idx_5087_;
v_res_5077_ = v___x_5089_;
goto v___jp_5074_;
}
v___jp_5090_:
{
uint8_t v___x_5096_; 
v___x_5096_ = lean_nat_dec_le(v___y_5092_, v___y_5091_);
if (v___x_5096_ == 0)
{
lean_dec(v___y_5092_);
v___y_5082_ = v___y_5093_;
v___y_5083_ = v___y_5094_;
v_lower_5084_ = v___y_5095_;
v_upper_5085_ = v___y_5091_;
goto v___jp_5081_;
}
else
{
lean_dec(v___y_5091_);
v___y_5082_ = v___y_5093_;
v___y_5083_ = v___y_5094_;
v_lower_5084_ = v___y_5095_;
v_upper_5085_ = v___y_5092_;
goto v___jp_5081_;
}
}
v___jp_5097_:
{
lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; uint8_t v___x_5104_; 
lean_inc(v___y_5098_);
lean_inc_ref(v___y_5099_);
v___x_5101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5101_, 0, v___y_5099_);
lean_ctor_set(v___x_5101_, 1, v___y_5098_);
v___x_5102_ = lean_unsigned_to_nat(0u);
v___x_5103_ = lean_byte_array_size(v___y_5099_);
v___x_5104_ = lean_nat_dec_le(v___y_5100_, v___x_5102_);
if (v___x_5104_ == 0)
{
v___y_5091_ = v___x_5103_;
v___y_5092_ = v___y_5098_;
v___y_5093_ = v___x_5101_;
v___y_5094_ = v___y_5099_;
v___y_5095_ = v___y_5100_;
goto v___jp_5090_;
}
else
{
lean_dec(v___y_5100_);
v___y_5091_ = v___x_5103_;
v___y_5092_ = v___y_5098_;
v___y_5093_ = v___x_5101_;
v___y_5094_ = v___y_5099_;
v___y_5095_ = v___x_5102_;
goto v___jp_5090_;
}
}
v___jp_5105_:
{
lean_object* v___x_5110_; uint8_t v___x_5111_; 
v___x_5110_ = lean_byte_array_size(v___y_5107_);
v___x_5111_ = lean_nat_dec_le(v___x_5110_, v___y_5109_);
if (v___x_5111_ == 0)
{
lean_dec(v___y_5106_);
v___y_5098_ = v___y_5109_;
v___y_5099_ = v___y_5107_;
v___y_5100_ = v___y_5108_;
goto v___jp_5097_;
}
else
{
uint8_t v___x_5112_; 
v___x_5112_ = lean_nat_dec_lt(v___y_5109_, v___y_5106_);
lean_dec(v___y_5106_);
if (v___x_5112_ == 0)
{
v___y_5098_ = v___y_5109_;
v___y_5099_ = v___y_5107_;
v___y_5100_ = v___y_5108_;
goto v___jp_5097_;
}
else
{
uint8_t v___x_5113_; 
v___x_5113_ = lean_nat_dec_eq(v___y_5108_, v___y_5109_);
lean_dec(v___y_5108_);
if (v___x_5113_ == 0)
{
lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v___x_5114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5114_, 0, v___y_5107_);
lean_ctor_set(v___x_5114_, 1, v___y_5109_);
v___x_5115_ = lean_box(0);
v___x_5116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5116_, 0, v___x_5114_);
lean_ctor_set(v___x_5116_, 1, v___x_5115_);
return v___x_5116_;
}
else
{
lean_object* v___x_5117_; 
v___x_5117_ = lean_box(0);
v_array_5075_ = v___y_5107_;
v_idx_5076_ = v___y_5109_;
v_res_5077_ = v___x_5117_;
goto v___jp_5074_;
}
}
}
}
v___jp_5118_:
{
uint8_t v___x_5123_; 
v___x_5123_ = lean_nat_dec_le(v___y_5121_, v___y_5122_);
if (v___x_5123_ == 0)
{
lean_dec(v___y_5122_);
lean_inc(v___y_5121_);
v___y_5106_ = v___y_5119_;
v___y_5107_ = v___y_5120_;
v___y_5108_ = v___y_5121_;
v___y_5109_ = v___y_5121_;
goto v___jp_5105_;
}
else
{
lean_object* v___x_5124_; uint8_t v___x_5125_; 
v___x_5124_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5125_ = lean_nat_dec_lt(v___y_5122_, v___x_5124_);
if (v___x_5125_ == 0)
{
lean_dec(v___y_5122_);
lean_inc(v___y_5121_);
v___y_5106_ = v___y_5119_;
v___y_5107_ = v___y_5120_;
v___y_5108_ = v___y_5121_;
v___y_5109_ = v___y_5121_;
goto v___jp_5105_;
}
else
{
size_t v___x_5126_; size_t v___x_5127_; size_t v___x_5128_; lean_object* v___x_5129_; 
v___x_5126_ = lean_usize_of_nat(v___y_5121_);
v___x_5127_ = lean_usize_of_nat(v___y_5122_);
lean_dec(v___y_5122_);
v___x_5128_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_5120_, v___x_5126_, v___x_5127_);
v___x_5129_ = lean_usize_to_nat(v___x_5128_);
v___y_5106_ = v___y_5119_;
v___y_5107_ = v___y_5120_;
v___y_5108_ = v___y_5121_;
v___y_5109_ = v___x_5129_;
goto v___jp_5105_;
}
}
}
v___jp_5130_:
{
lean_object* v_stop_5133_; lean_object* v___x_5134_; uint8_t v___x_5135_; 
v_stop_5133_ = lean_nat_add(v_idx_5132_, v_maxHeaderValueLength_5072_);
v___x_5134_ = lean_byte_array_size(v_array_5131_);
v___x_5135_ = lean_nat_dec_le(v_stop_5133_, v___x_5134_);
if (v___x_5135_ == 0)
{
v___y_5119_ = v_stop_5133_;
v___y_5120_ = v_array_5131_;
v___y_5121_ = v_idx_5132_;
v___y_5122_ = v___x_5134_;
goto v___jp_5118_;
}
else
{
lean_inc(v_stop_5133_);
v___y_5119_ = v_stop_5133_;
v___y_5120_ = v_array_5131_;
v___y_5121_ = v_idx_5132_;
v___y_5122_ = v_stop_5133_;
goto v___jp_5118_;
}
}
v_resetjp_5138_:
{
lean_object* v___y_5142_; lean_object* v_stop_5154_; lean_object* v___y_5156_; lean_object* v___y_5164_; lean_object* v___x_5172_; uint8_t v___x_5173_; 
v_stop_5154_ = lean_nat_add(v_idx_5137_, v_maxSpaceSequence_5073_);
v___x_5172_ = lean_byte_array_size(v_array_5136_);
v___x_5173_ = lean_nat_dec_le(v_stop_5154_, v___x_5172_);
if (v___x_5173_ == 0)
{
v___y_5164_ = v___x_5172_;
goto v___jp_5163_;
}
else
{
lean_inc(v_stop_5154_);
v___y_5164_ = v_stop_5154_;
goto v___jp_5163_;
}
v___jp_5141_:
{
lean_object* v___x_5143_; uint8_t v___x_5144_; 
v___x_5143_ = lean_byte_array_size(v_array_5136_);
v___x_5144_ = lean_nat_dec_lt(v___y_5142_, v___x_5143_);
if (v___x_5144_ == 0)
{
lean_del_object(v___x_5139_);
v_array_5131_ = v_array_5136_;
v_idx_5132_ = v___y_5142_;
goto v___jp_5130_;
}
else
{
lean_object* v___x_5146_; 
lean_inc(v___y_5142_);
lean_inc_ref(v_array_5136_);
if (v_isShared_5140_ == 0)
{
lean_ctor_set(v___x_5139_, 1, v___y_5142_);
v___x_5146_ = v___x_5139_;
goto v_reusejp_5145_;
}
else
{
lean_object* v_reuseFailAlloc_5153_; 
v_reuseFailAlloc_5153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5153_, 0, v_array_5136_);
lean_ctor_set(v_reuseFailAlloc_5153_, 1, v___y_5142_);
v___x_5146_ = v_reuseFailAlloc_5153_;
goto v_reusejp_5145_;
}
v_reusejp_5145_:
{
uint8_t v___x_5147_; uint32_t v___x_5148_; uint32_t v___x_5149_; uint8_t v___x_5150_; 
v___x_5147_ = lean_byte_array_fget(v_array_5136_, v___y_5142_);
v___x_5148_ = lean_uint8_to_uint32(v___x_5147_);
v___x_5149_ = 32;
v___x_5150_ = lean_uint32_dec_eq(v___x_5148_, v___x_5149_);
if (v___x_5150_ == 0)
{
uint32_t v___x_5151_; uint8_t v___x_5152_; 
v___x_5151_ = 9;
v___x_5152_ = lean_uint32_dec_eq(v___x_5148_, v___x_5151_);
if (v___x_5152_ == 0)
{
lean_dec_ref(v___x_5146_);
v_array_5131_ = v_array_5136_;
v_idx_5132_ = v___y_5142_;
goto v___jp_5130_;
}
else
{
lean_dec(v___y_5142_);
lean_dec_ref(v_array_5136_);
v_pos_5069_ = v___x_5146_;
goto v___jp_5068_;
}
}
else
{
lean_dec(v___y_5142_);
lean_dec_ref(v_array_5136_);
v_pos_5069_ = v___x_5146_;
goto v___jp_5068_;
}
}
}
}
v___jp_5155_:
{
lean_object* v___x_5157_; uint8_t v___x_5158_; 
v___x_5157_ = lean_byte_array_size(v_array_5136_);
v___x_5158_ = lean_nat_dec_le(v___x_5157_, v___y_5156_);
if (v___x_5158_ == 0)
{
lean_dec(v_stop_5154_);
v___y_5142_ = v___y_5156_;
goto v___jp_5141_;
}
else
{
uint8_t v___x_5159_; 
v___x_5159_ = lean_nat_dec_lt(v___y_5156_, v_stop_5154_);
lean_dec(v_stop_5154_);
if (v___x_5159_ == 0)
{
v___y_5142_ = v___y_5156_;
goto v___jp_5141_;
}
else
{
lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; 
lean_del_object(v___x_5139_);
v___x_5160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5160_, 0, v_array_5136_);
lean_ctor_set(v___x_5160_, 1, v___y_5156_);
v___x_5161_ = lean_box(0);
v___x_5162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5162_, 0, v___x_5160_);
lean_ctor_set(v___x_5162_, 1, v___x_5161_);
return v___x_5162_;
}
}
}
v___jp_5163_:
{
uint8_t v___x_5165_; 
v___x_5165_ = lean_nat_dec_le(v_idx_5137_, v___y_5164_);
if (v___x_5165_ == 0)
{
lean_dec(v___y_5164_);
v___y_5156_ = v_idx_5137_;
goto v___jp_5155_;
}
else
{
lean_object* v___x_5166_; uint8_t v___x_5167_; 
v___x_5166_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5167_ = lean_nat_dec_lt(v___y_5164_, v___x_5166_);
if (v___x_5167_ == 0)
{
lean_dec(v___y_5164_);
v___y_5156_ = v_idx_5137_;
goto v___jp_5155_;
}
else
{
size_t v___x_5168_; size_t v___x_5169_; size_t v___x_5170_; lean_object* v___x_5171_; 
v___x_5168_ = lean_usize_of_nat(v_idx_5137_);
lean_dec(v_idx_5137_);
v___x_5169_ = lean_usize_of_nat(v___y_5164_);
lean_dec(v___y_5164_);
v___x_5170_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5136_, v___x_5168_, v___x_5169_);
v___x_5171_ = lean_usize_to_nat(v___x_5170_);
v___y_5156_ = v___x_5171_;
goto v___jp_5155_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object* v_limits_5175_, lean_object* v_a_5176_){
_start:
{
lean_object* v_res_5177_; 
v_res_5177_ = l_Std_Http_Protocol_H1_parseObsFoldContinuation(v_limits_5175_, v_a_5176_);
lean_dec_ref(v_limits_5175_);
return v_res_5177_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object* v_a_5182_){
_start:
{
lean_object* v_array_5183_; lean_object* v_idx_5184_; lean_object* v___x_5185_; uint8_t v___x_5186_; 
v_array_5183_ = lean_ctor_get(v_a_5182_, 0);
v_idx_5184_ = lean_ctor_get(v_a_5182_, 1);
v___x_5185_ = lean_byte_array_size(v_array_5183_);
v___x_5186_ = lean_nat_dec_lt(v_idx_5184_, v___x_5185_);
if (v___x_5186_ == 0)
{
lean_object* v___x_5187_; lean_object* v___x_5188_; 
v___x_5187_ = lean_box(0);
v___x_5188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5188_, 0, v_a_5182_);
lean_ctor_set(v___x_5188_, 1, v___x_5187_);
return v___x_5188_;
}
else
{
uint8_t v___x_5189_; uint8_t v_got_5190_; uint8_t v___x_5191_; 
v___x_5189_ = 92;
v_got_5190_ = lean_byte_array_fget(v_array_5183_, v_idx_5184_);
v___x_5191_ = lean_uint8_dec_eq(v_got_5190_, v___x_5189_);
if (v___x_5191_ == 0)
{
lean_object* v___x_5192_; lean_object* v___x_5193_; 
v___x_5192_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1));
v___x_5193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5193_, 0, v_a_5182_);
lean_ctor_set(v___x_5193_, 1, v___x_5192_);
return v___x_5193_;
}
else
{
lean_object* v___x_5195_; uint8_t v_isShared_5196_; uint8_t v_isSharedCheck_5227_; 
lean_inc(v_idx_5184_);
lean_inc_ref(v_array_5183_);
v_isSharedCheck_5227_ = !lean_is_exclusive(v_a_5182_);
if (v_isSharedCheck_5227_ == 0)
{
lean_object* v_unused_5228_; lean_object* v_unused_5229_; 
v_unused_5228_ = lean_ctor_get(v_a_5182_, 1);
lean_dec(v_unused_5228_);
v_unused_5229_ = lean_ctor_get(v_a_5182_, 0);
lean_dec(v_unused_5229_);
v___x_5195_ = v_a_5182_;
v_isShared_5196_ = v_isSharedCheck_5227_;
goto v_resetjp_5194_;
}
else
{
lean_dec(v_a_5182_);
v___x_5195_ = lean_box(0);
v_isShared_5196_ = v_isSharedCheck_5227_;
goto v_resetjp_5194_;
}
v_resetjp_5194_:
{
lean_object* v___x_5197_; lean_object* v___x_5198_; uint8_t v___x_5199_; 
v___x_5197_ = lean_unsigned_to_nat(1u);
v___x_5198_ = lean_nat_add(v_idx_5184_, v___x_5197_);
lean_dec(v_idx_5184_);
v___x_5199_ = lean_nat_dec_lt(v___x_5198_, v___x_5185_);
if (v___x_5199_ == 0)
{
lean_object* v___x_5201_; 
if (v_isShared_5196_ == 0)
{
lean_ctor_set(v___x_5195_, 1, v___x_5198_);
v___x_5201_ = v___x_5195_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5204_; 
v_reuseFailAlloc_5204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5204_, 0, v_array_5183_);
lean_ctor_set(v_reuseFailAlloc_5204_, 1, v___x_5198_);
v___x_5201_ = v_reuseFailAlloc_5204_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
lean_object* v___x_5202_; lean_object* v___x_5203_; 
v___x_5202_ = lean_box(0);
v___x_5203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5203_, 0, v___x_5201_);
lean_ctor_set(v___x_5203_, 1, v___x_5202_);
return v___x_5203_;
}
}
else
{
uint8_t v___x_5205_; lean_object* v___x_5206_; lean_object* v___x_5208_; 
v___x_5205_ = lean_byte_array_fget(v_array_5183_, v___x_5198_);
v___x_5206_ = lean_nat_add(v___x_5198_, v___x_5197_);
lean_dec(v___x_5198_);
if (v_isShared_5196_ == 0)
{
lean_ctor_set(v___x_5195_, 1, v___x_5206_);
v___x_5208_ = v___x_5195_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5226_; 
v_reuseFailAlloc_5226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5226_, 0, v_array_5183_);
lean_ctor_set(v_reuseFailAlloc_5226_, 1, v___x_5206_);
v___x_5208_ = v_reuseFailAlloc_5226_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
lean_object* v___x_5209_; lean_object* v___x_5210_; uint32_t v___x_5211_; uint32_t v___x_5218_; uint8_t v___x_5219_; 
v___x_5209_ = lean_box(v___x_5205_);
lean_inc_ref(v___x_5208_);
v___x_5210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5210_, 0, v___x_5208_);
lean_ctor_set(v___x_5210_, 1, v___x_5209_);
v___x_5211_ = lean_uint8_to_uint32(v___x_5205_);
v___x_5218_ = 9;
v___x_5219_ = lean_uint32_dec_eq(v___x_5211_, v___x_5218_);
if (v___x_5219_ == 0)
{
uint32_t v___x_5220_; uint8_t v___x_5221_; 
v___x_5220_ = 32;
v___x_5221_ = lean_uint32_dec_eq(v___x_5211_, v___x_5220_);
if (v___x_5221_ == 0)
{
uint32_t v___x_5222_; uint8_t v___x_5223_; 
v___x_5222_ = 33;
v___x_5223_ = lean_uint32_dec_le(v___x_5222_, v___x_5211_);
if (v___x_5223_ == 0)
{
lean_dec_ref_known(v___x_5210_, 2);
goto v___jp_5212_;
}
else
{
uint32_t v___x_5224_; uint8_t v___x_5225_; 
v___x_5224_ = 126;
v___x_5225_ = lean_uint32_dec_le(v___x_5211_, v___x_5224_);
if (v___x_5225_ == 0)
{
lean_dec_ref_known(v___x_5210_, 2);
goto v___jp_5212_;
}
else
{
lean_dec_ref(v___x_5208_);
return v___x_5210_;
}
}
}
else
{
lean_dec_ref(v___x_5208_);
return v___x_5210_;
}
}
else
{
lean_dec_ref(v___x_5208_);
return v___x_5210_;
}
v___jp_5212_:
{
lean_object* v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; 
v___x_5213_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5214_ = l_Char_quote(v___x_5211_);
v___x_5215_ = lean_string_append(v___x_5213_, v___x_5214_);
lean_dec_ref(v___x_5214_);
v___x_5216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5216_, 0, v___x_5215_);
v___x_5217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5217_, 0, v___x_5208_);
lean_ctor_set(v___x_5217_, 1, v___x_5216_);
return v___x_5217_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object* v_maxLength_5234_, lean_object* v_buf_5235_, lean_object* v_length_5236_, lean_object* v_a_5237_){
_start:
{
lean_object* v_array_5238_; lean_object* v_idx_5239_; lean_object* v___x_5240_; uint8_t v___x_5241_; 
v_array_5238_ = lean_ctor_get(v_a_5237_, 0);
v_idx_5239_ = lean_ctor_get(v_a_5237_, 1);
v___x_5240_ = lean_byte_array_size(v_array_5238_);
v___x_5241_ = lean_nat_dec_lt(v_idx_5239_, v___x_5240_);
if (v___x_5241_ == 0)
{
lean_object* v___x_5242_; lean_object* v___x_5243_; 
lean_dec(v_length_5236_);
lean_dec_ref(v_buf_5235_);
v___x_5242_ = lean_box(0);
v___x_5243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5243_, 0, v_a_5237_);
lean_ctor_set(v___x_5243_, 1, v___x_5242_);
return v___x_5243_;
}
else
{
lean_object* v___x_5245_; uint8_t v_isShared_5246_; uint8_t v_isSharedCheck_5320_; 
lean_inc(v_idx_5239_);
lean_inc_ref(v_array_5238_);
v_isSharedCheck_5320_ = !lean_is_exclusive(v_a_5237_);
if (v_isSharedCheck_5320_ == 0)
{
lean_object* v_unused_5321_; lean_object* v_unused_5322_; 
v_unused_5321_ = lean_ctor_get(v_a_5237_, 1);
lean_dec(v_unused_5321_);
v_unused_5322_ = lean_ctor_get(v_a_5237_, 0);
lean_dec(v_unused_5322_);
v___x_5245_ = v_a_5237_;
v_isShared_5246_ = v_isSharedCheck_5320_;
goto v_resetjp_5244_;
}
else
{
lean_dec(v_a_5237_);
v___x_5245_ = lean_box(0);
v_isShared_5246_ = v_isSharedCheck_5320_;
goto v_resetjp_5244_;
}
v_resetjp_5244_:
{
uint8_t v_c_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v_it_x27_5251_; 
v_c_5247_ = lean_byte_array_fget(v_array_5238_, v_idx_5239_);
v___x_5248_ = lean_unsigned_to_nat(1u);
v___x_5249_ = lean_nat_add(v_idx_5239_, v___x_5248_);
lean_dec(v_idx_5239_);
lean_inc(v___x_5249_);
lean_inc_ref(v_array_5238_);
if (v_isShared_5246_ == 0)
{
lean_ctor_set(v___x_5245_, 1, v___x_5249_);
v_it_x27_5251_ = v___x_5245_;
goto v_reusejp_5250_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v_array_5238_);
lean_ctor_set(v_reuseFailAlloc_5319_, 1, v___x_5249_);
v_it_x27_5251_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5250_;
}
v_reusejp_5250_:
{
uint8_t v___x_5268_; uint8_t v___x_5269_; 
v___x_5268_ = 34;
v___x_5269_ = lean_uint8_dec_eq(v_c_5247_, v___x_5268_);
if (v___x_5269_ == 0)
{
uint8_t v___x_5270_; uint8_t v___x_5271_; 
v___x_5270_ = 92;
v___x_5271_ = lean_uint8_dec_eq(v_c_5247_, v___x_5270_);
if (v___x_5271_ == 0)
{
uint32_t v___x_5272_; uint32_t v___x_5278_; uint8_t v___x_5279_; 
lean_dec(v___x_5249_);
lean_dec_ref(v_array_5238_);
v___x_5272_ = lean_uint8_to_uint32(v_c_5247_);
v___x_5278_ = 9;
v___x_5279_ = lean_uint32_dec_eq(v___x_5272_, v___x_5278_);
if (v___x_5279_ == 0)
{
uint32_t v___x_5280_; uint8_t v___x_5281_; 
v___x_5280_ = 32;
v___x_5281_ = lean_uint32_dec_eq(v___x_5272_, v___x_5280_);
if (v___x_5281_ == 0)
{
uint32_t v___x_5282_; uint8_t v___x_5283_; 
v___x_5282_ = 33;
v___x_5283_ = lean_uint32_dec_eq(v___x_5272_, v___x_5282_);
if (v___x_5283_ == 0)
{
uint32_t v___x_5284_; uint8_t v___x_5285_; 
v___x_5284_ = 35;
v___x_5285_ = lean_uint32_dec_le(v___x_5284_, v___x_5272_);
if (v___x_5285_ == 0)
{
goto v___jp_5273_;
}
else
{
uint32_t v___x_5286_; uint8_t v___x_5287_; 
v___x_5286_ = 91;
v___x_5287_ = lean_uint32_dec_le(v___x_5272_, v___x_5286_);
if (v___x_5287_ == 0)
{
goto v___jp_5273_;
}
else
{
goto v___jp_5252_;
}
}
}
else
{
goto v___jp_5252_;
}
}
else
{
goto v___jp_5252_;
}
}
else
{
goto v___jp_5252_;
}
v___jp_5273_:
{
uint32_t v___x_5274_; uint8_t v___x_5275_; 
v___x_5274_ = 93;
v___x_5275_ = lean_uint32_dec_le(v___x_5274_, v___x_5272_);
if (v___x_5275_ == 0)
{
goto v___jp_5259_;
}
else
{
uint32_t v___x_5276_; uint8_t v___x_5277_; 
v___x_5276_ = 126;
v___x_5277_ = lean_uint32_dec_le(v___x_5272_, v___x_5276_);
if (v___x_5277_ == 0)
{
goto v___jp_5259_;
}
else
{
goto v___jp_5252_;
}
}
}
}
else
{
uint8_t v___x_5288_; 
v___x_5288_ = lean_nat_dec_lt(v___x_5249_, v___x_5240_);
if (v___x_5288_ == 0)
{
lean_object* v___x_5289_; lean_object* v___x_5290_; 
lean_dec(v___x_5249_);
lean_dec_ref(v_array_5238_);
lean_dec(v_length_5236_);
lean_dec_ref(v_buf_5235_);
v___x_5289_ = lean_box(0);
v___x_5290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5290_, 0, v_it_x27_5251_);
lean_ctor_set(v___x_5290_, 1, v___x_5289_);
return v___x_5290_;
}
else
{
uint8_t v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; uint32_t v___x_5301_; uint32_t v___x_5310_; uint8_t v___x_5311_; 
lean_dec_ref(v_it_x27_5251_);
v___x_5291_ = lean_byte_array_fget(v_array_5238_, v___x_5249_);
v___x_5292_ = lean_nat_add(v___x_5249_, v___x_5248_);
lean_dec(v___x_5249_);
v___x_5293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5293_, 0, v_array_5238_);
lean_ctor_set(v___x_5293_, 1, v___x_5292_);
v___x_5301_ = lean_uint8_to_uint32(v___x_5291_);
v___x_5310_ = 9;
v___x_5311_ = lean_uint32_dec_eq(v___x_5301_, v___x_5310_);
if (v___x_5311_ == 0)
{
uint32_t v___x_5312_; uint8_t v___x_5313_; 
v___x_5312_ = 32;
v___x_5313_ = lean_uint32_dec_eq(v___x_5301_, v___x_5312_);
if (v___x_5313_ == 0)
{
uint32_t v___x_5314_; uint8_t v___x_5315_; 
v___x_5314_ = 33;
v___x_5315_ = lean_uint32_dec_le(v___x_5314_, v___x_5301_);
if (v___x_5315_ == 0)
{
goto v___jp_5302_;
}
else
{
uint32_t v___x_5316_; uint8_t v___x_5317_; 
v___x_5316_ = 126;
v___x_5317_ = lean_uint32_dec_le(v___x_5301_, v___x_5316_);
if (v___x_5317_ == 0)
{
goto v___jp_5302_;
}
else
{
goto v___jp_5294_;
}
}
}
else
{
goto v___jp_5294_;
}
}
else
{
goto v___jp_5294_;
}
v___jp_5294_:
{
lean_object* v___x_5295_; uint8_t v___x_5296_; 
v___x_5295_ = lean_nat_add(v_length_5236_, v___x_5248_);
lean_dec(v_length_5236_);
v___x_5296_ = lean_nat_dec_lt(v_maxLength_5234_, v___x_5295_);
if (v___x_5296_ == 0)
{
lean_object* v___x_5297_; 
v___x_5297_ = lean_byte_array_push(v_buf_5235_, v___x_5291_);
v_buf_5235_ = v___x_5297_;
v_length_5236_ = v___x_5295_;
v_a_5237_ = v___x_5293_;
goto _start;
}
else
{
lean_object* v___x_5299_; lean_object* v___x_5300_; 
lean_dec(v___x_5295_);
lean_dec_ref(v_buf_5235_);
v___x_5299_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5300_, 0, v___x_5293_);
lean_ctor_set(v___x_5300_, 1, v___x_5299_);
return v___x_5300_;
}
}
v___jp_5302_:
{
uint8_t v___x_5303_; uint8_t v___x_5304_; 
v___x_5303_ = 128;
v___x_5304_ = lean_uint8_dec_le(v___x_5303_, v___x_5291_);
if (v___x_5304_ == 0)
{
lean_object* v___x_5305_; lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; 
lean_dec(v_length_5236_);
lean_dec_ref(v_buf_5235_);
v___x_5305_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5306_ = l_Char_quote(v___x_5301_);
v___x_5307_ = lean_string_append(v___x_5305_, v___x_5306_);
lean_dec_ref(v___x_5306_);
v___x_5308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5308_, 0, v___x_5307_);
v___x_5309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5309_, 0, v___x_5293_);
lean_ctor_set(v___x_5309_, 1, v___x_5308_);
return v___x_5309_;
}
else
{
goto v___jp_5294_;
}
}
}
}
}
else
{
lean_object* v___x_5318_; 
lean_dec(v___x_5249_);
lean_dec_ref(v_array_5238_);
lean_dec(v_length_5236_);
v___x_5318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5318_, 0, v_it_x27_5251_);
lean_ctor_set(v___x_5318_, 1, v_buf_5235_);
return v___x_5318_;
}
v___jp_5252_:
{
lean_object* v___x_5253_; uint8_t v___x_5254_; 
v___x_5253_ = lean_nat_add(v_length_5236_, v___x_5248_);
lean_dec(v_length_5236_);
v___x_5254_ = lean_nat_dec_lt(v_maxLength_5234_, v___x_5253_);
if (v___x_5254_ == 0)
{
lean_object* v___x_5255_; 
v___x_5255_ = lean_byte_array_push(v_buf_5235_, v_c_5247_);
v_buf_5235_ = v___x_5255_;
v_length_5236_ = v___x_5253_;
v_a_5237_ = v_it_x27_5251_;
goto _start;
}
else
{
lean_object* v___x_5257_; lean_object* v___x_5258_; 
lean_dec(v___x_5253_);
lean_dec_ref(v_buf_5235_);
v___x_5257_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5258_, 0, v_it_x27_5251_);
lean_ctor_set(v___x_5258_, 1, v___x_5257_);
return v___x_5258_;
}
}
v___jp_5259_:
{
uint8_t v___x_5260_; uint8_t v___x_5261_; 
v___x_5260_ = 128;
v___x_5261_ = lean_uint8_dec_le(v___x_5260_, v_c_5247_);
if (v___x_5261_ == 0)
{
lean_object* v___x_5262_; uint32_t v___x_5263_; lean_object* v___x_5264_; lean_object* v___x_5265_; lean_object* v___x_5266_; lean_object* v___x_5267_; 
lean_dec(v_length_5236_);
lean_dec_ref(v_buf_5235_);
v___x_5262_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2));
v___x_5263_ = lean_uint8_to_uint32(v_c_5247_);
v___x_5264_ = l_Char_quote(v___x_5263_);
v___x_5265_ = lean_string_append(v___x_5262_, v___x_5264_);
lean_dec_ref(v___x_5264_);
v___x_5266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5266_, 0, v___x_5265_);
v___x_5267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5267_, 0, v_it_x27_5251_);
lean_ctor_set(v___x_5267_, 1, v___x_5266_);
return v___x_5267_;
}
else
{
goto v___jp_5252_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object* v_maxLength_5323_, lean_object* v_buf_5324_, lean_object* v_length_5325_, lean_object* v_a_5326_){
_start:
{
lean_object* v_res_5327_; 
v_res_5327_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5323_, v_buf_5324_, v_length_5325_, v_a_5326_);
lean_dec(v_maxLength_5323_);
return v_res_5327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object* v_maxLength_5331_, lean_object* v_a_5332_){
_start:
{
lean_object* v_array_5333_; lean_object* v_idx_5334_; lean_object* v___x_5335_; uint8_t v___x_5336_; 
v_array_5333_ = lean_ctor_get(v_a_5332_, 0);
v_idx_5334_ = lean_ctor_get(v_a_5332_, 1);
v___x_5335_ = lean_byte_array_size(v_array_5333_);
v___x_5336_ = lean_nat_dec_lt(v_idx_5334_, v___x_5335_);
if (v___x_5336_ == 0)
{
lean_object* v___x_5337_; lean_object* v___x_5338_; 
v___x_5337_ = lean_box(0);
v___x_5338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5338_, 0, v_a_5332_);
lean_ctor_set(v___x_5338_, 1, v___x_5337_);
return v___x_5338_;
}
else
{
uint8_t v___x_5339_; uint8_t v_got_5340_; uint8_t v___x_5341_; 
v___x_5339_ = 34;
v_got_5340_ = lean_byte_array_fget(v_array_5333_, v_idx_5334_);
v___x_5341_ = lean_uint8_dec_eq(v_got_5340_, v___x_5339_);
if (v___x_5341_ == 0)
{
lean_object* v___x_5342_; lean_object* v___x_5343_; 
v___x_5342_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1));
v___x_5343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5343_, 0, v_a_5332_);
lean_ctor_set(v___x_5343_, 1, v___x_5342_);
return v___x_5343_;
}
else
{
lean_object* v___x_5345_; uint8_t v_isShared_5346_; uint8_t v_isSharedCheck_5355_; 
lean_inc(v_idx_5334_);
lean_inc_ref(v_array_5333_);
v_isSharedCheck_5355_ = !lean_is_exclusive(v_a_5332_);
if (v_isSharedCheck_5355_ == 0)
{
lean_object* v_unused_5356_; lean_object* v_unused_5357_; 
v_unused_5356_ = lean_ctor_get(v_a_5332_, 1);
lean_dec(v_unused_5356_);
v_unused_5357_ = lean_ctor_get(v_a_5332_, 0);
lean_dec(v_unused_5357_);
v___x_5345_ = v_a_5332_;
v_isShared_5346_ = v_isSharedCheck_5355_;
goto v_resetjp_5344_;
}
else
{
lean_dec(v_a_5332_);
v___x_5345_ = lean_box(0);
v_isShared_5346_ = v_isSharedCheck_5355_;
goto v_resetjp_5344_;
}
v_resetjp_5344_:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5350_; 
v___x_5347_ = lean_unsigned_to_nat(1u);
v___x_5348_ = lean_nat_add(v_idx_5334_, v___x_5347_);
lean_dec(v_idx_5334_);
if (v_isShared_5346_ == 0)
{
lean_ctor_set(v___x_5345_, 1, v___x_5348_);
v___x_5350_ = v___x_5345_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5354_; 
v_reuseFailAlloc_5354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5354_, 0, v_array_5333_);
lean_ctor_set(v_reuseFailAlloc_5354_, 1, v___x_5348_);
v___x_5350_ = v_reuseFailAlloc_5354_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; 
v___x_5351_ = l_ByteArray_empty;
v___x_5352_ = lean_unsigned_to_nat(0u);
v___x_5353_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5331_, v___x_5351_, v___x_5352_, v___x_5350_);
return v___x_5353_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object* v_maxLength_5358_, lean_object* v_a_5359_){
_start:
{
lean_object* v_res_5360_; 
v_res_5360_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxLength_5358_, v_a_5359_);
lean_dec(v_maxLength_5358_);
return v_res_5360_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object* v_limits_5370_, lean_object* v_a_5371_){
_start:
{
lean_object* v_pos_5373_; lean_object* v_pos_5377_; lean_object* v___y_5381_; lean_object* v_pos_5382_; lean_object* v___y_5388_; lean_object* v___y_5392_; lean_object* v_pos_5393_; lean_object* v_res_5394_; lean_object* v___y_5422_; lean_object* v___y_5423_; lean_object* v___y_5424_; lean_object* v_lower_5425_; lean_object* v_upper_5426_; lean_object* v___y_5434_; lean_object* v___y_5435_; lean_object* v___y_5436_; lean_object* v___y_5437_; lean_object* v___y_5438_; lean_object* v___y_5439_; lean_object* v___y_5442_; lean_object* v___y_5443_; lean_object* v___y_5444_; lean_object* v___y_5445_; lean_object* v___y_5446_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; lean_object* v___y_5458_; lean_object* v___y_5459_; lean_object* v___y_5460_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v___y_5470_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v_pos_5482_; lean_object* v_maxSpaceSequence_5485_; lean_object* v_maxChunkExtNameLength_5486_; lean_object* v_maxChunkExtValueLength_5487_; lean_object* v___y_5489_; lean_object* v_pos_5490_; lean_object* v___y_5497_; lean_object* v_pos_5498_; lean_object* v_array_5499_; lean_object* v_idx_5500_; lean_object* v___y_5531_; lean_object* v___y_5532_; lean_object* v___y_5533_; lean_object* v___y_5534_; lean_object* v___y_5544_; lean_object* v___y_5545_; lean_object* v___y_5546_; lean_object* v___y_5547_; lean_object* v___y_5548_; lean_object* v___y_5555_; lean_object* v___y_5556_; lean_object* v___y_5557_; lean_object* v___y_5558_; lean_object* v___y_5559_; lean_object* v___y_5560_; lean_object* v___y_5561_; lean_object* v___y_5570_; lean_object* v___y_5571_; lean_object* v_pos_5572_; lean_object* v_array_5573_; lean_object* v_idx_5574_; lean_object* v___y_5587_; lean_object* v___y_5588_; lean_object* v___y_5589_; lean_object* v___y_5590_; lean_object* v___y_5601_; lean_object* v___y_5602_; lean_object* v___y_5603_; lean_object* v___y_5604_; lean_object* v___y_5605_; lean_object* v___y_5613_; lean_object* v___y_5614_; lean_object* v___y_5615_; lean_object* v___y_5616_; lean_object* v___y_5617_; lean_object* v___y_5618_; lean_object* v_pos_5627_; lean_object* v_res_5628_; lean_object* v___y_5657_; lean_object* v___y_5658_; lean_object* v_lower_5659_; lean_object* v_upper_5660_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5675_; lean_object* v___y_5676_; lean_object* v___y_5677_; lean_object* v___y_5678_; lean_object* v___y_5687_; lean_object* v___y_5688_; lean_object* v___y_5689_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5699_; lean_object* v___y_5700_; lean_object* v___y_5701_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v_pos_5712_; lean_object* v_array_5713_; lean_object* v_idx_5714_; lean_object* v___y_5719_; lean_object* v___y_5720_; lean_object* v___y_5721_; lean_object* v___y_5731_; lean_object* v___y_5732_; lean_object* v___y_5733_; lean_object* v___y_5734_; lean_object* v___y_5741_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v_array_5754_; lean_object* v_idx_5755_; lean_object* v___x_5757_; uint8_t v_isShared_5758_; uint8_t v_isSharedCheck_5808_; 
v_maxSpaceSequence_5485_ = lean_ctor_get(v_limits_5370_, 10);
v_maxChunkExtNameLength_5486_ = lean_ctor_get(v_limits_5370_, 13);
v_maxChunkExtValueLength_5487_ = lean_ctor_get(v_limits_5370_, 14);
v_array_5754_ = lean_ctor_get(v_a_5371_, 0);
v_idx_5755_ = lean_ctor_get(v_a_5371_, 1);
v_isSharedCheck_5808_ = !lean_is_exclusive(v_a_5371_);
if (v_isSharedCheck_5808_ == 0)
{
v___x_5757_ = v_a_5371_;
v_isShared_5758_ = v_isSharedCheck_5808_;
goto v_resetjp_5756_;
}
else
{
lean_inc(v_idx_5755_);
lean_inc(v_array_5754_);
lean_dec(v_a_5371_);
v___x_5757_ = lean_box(0);
v_isShared_5758_ = v_isSharedCheck_5808_;
goto v_resetjp_5756_;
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
lean_object* v___x_5378_; lean_object* v___x_5379_; 
v___x_5378_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5379_, 0, v_pos_5377_);
lean_ctor_set(v___x_5379_, 1, v___x_5378_);
return v___x_5379_;
}
v___jp_5380_:
{
lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; 
v___x_5383_ = lean_box(0);
v___x_5384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5384_, 0, v___y_5381_);
lean_ctor_set(v___x_5384_, 1, v___x_5383_);
v___x_5385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5384_);
v___x_5386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5386_, 0, v_pos_5382_);
lean_ctor_set(v___x_5386_, 1, v___x_5385_);
return v___x_5386_;
}
v___jp_5387_:
{
lean_object* v___x_5389_; lean_object* v___x_5390_; 
v___x_5389_ = lean_box(0);
v___x_5390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5390_, 0, v___y_5388_);
lean_ctor_set(v___x_5390_, 1, v___x_5389_);
return v___x_5390_;
}
v___jp_5391_:
{
lean_object* v___x_5395_; 
v___x_5395_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5394_, v_pos_5393_);
lean_dec(v_res_5394_);
if (lean_ptr_tag(v___x_5395_) == 0)
{
lean_object* v_pos_5396_; lean_object* v_res_5397_; lean_object* v___x_5399_; uint8_t v_isShared_5400_; uint8_t v_isSharedCheck_5411_; 
v_pos_5396_ = lean_ctor_get(v___x_5395_, 0);
v_res_5397_ = lean_ctor_get(v___x_5395_, 1);
v_isSharedCheck_5411_ = !lean_is_exclusive(v___x_5395_);
if (v_isSharedCheck_5411_ == 0)
{
v___x_5399_ = v___x_5395_;
v_isShared_5400_ = v_isSharedCheck_5411_;
goto v_resetjp_5398_;
}
else
{
lean_inc(v_res_5397_);
lean_inc(v_pos_5396_);
lean_dec(v___x_5395_);
v___x_5399_ = lean_box(0);
v_isShared_5400_ = v_isSharedCheck_5411_;
goto v_resetjp_5398_;
}
v_resetjp_5398_:
{
lean_object* v___x_5401_; 
v___x_5401_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v_res_5397_);
if (lean_obj_tag(v___x_5401_) == 1)
{
lean_object* v___x_5402_; lean_object* v___x_5403_; lean_object* v___x_5405_; 
v___x_5402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5402_, 0, v___y_5392_);
lean_ctor_set(v___x_5402_, 1, v___x_5401_);
v___x_5403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5403_, 0, v___x_5402_);
if (v_isShared_5400_ == 0)
{
lean_ctor_set(v___x_5399_, 1, v___x_5403_);
v___x_5405_ = v___x_5399_;
goto v_reusejp_5404_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v_pos_5396_);
lean_ctor_set(v_reuseFailAlloc_5406_, 1, v___x_5403_);
v___x_5405_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5404_;
}
v_reusejp_5404_:
{
return v___x_5405_;
}
}
else
{
lean_object* v___x_5407_; lean_object* v___x_5409_; 
lean_dec(v___x_5401_);
lean_dec_ref(v___y_5392_);
v___x_5407_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1));
if (v_isShared_5400_ == 0)
{
lean_ctor_set_tag(v___x_5399_, 1);
lean_ctor_set(v___x_5399_, 1, v___x_5407_);
v___x_5409_ = v___x_5399_;
goto v_reusejp_5408_;
}
else
{
lean_object* v_reuseFailAlloc_5410_; 
v_reuseFailAlloc_5410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5410_, 0, v_pos_5396_);
lean_ctor_set(v_reuseFailAlloc_5410_, 1, v___x_5407_);
v___x_5409_ = v_reuseFailAlloc_5410_;
goto v_reusejp_5408_;
}
v_reusejp_5408_:
{
return v___x_5409_;
}
}
}
}
else
{
lean_object* v_pos_5412_; lean_object* v_err_5413_; lean_object* v___x_5415_; uint8_t v_isShared_5416_; uint8_t v_isSharedCheck_5420_; 
lean_dec_ref(v___y_5392_);
v_pos_5412_ = lean_ctor_get(v___x_5395_, 0);
v_err_5413_ = lean_ctor_get(v___x_5395_, 1);
v_isSharedCheck_5420_ = !lean_is_exclusive(v___x_5395_);
if (v_isSharedCheck_5420_ == 0)
{
v___x_5415_ = v___x_5395_;
v_isShared_5416_ = v_isSharedCheck_5420_;
goto v_resetjp_5414_;
}
else
{
lean_inc(v_err_5413_);
lean_inc(v_pos_5412_);
lean_dec(v___x_5395_);
v___x_5415_ = lean_box(0);
v_isShared_5416_ = v_isSharedCheck_5420_;
goto v_resetjp_5414_;
}
v_resetjp_5414_:
{
lean_object* v___x_5418_; 
if (v_isShared_5416_ == 0)
{
v___x_5418_ = v___x_5415_;
goto v_reusejp_5417_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v_pos_5412_);
lean_ctor_set(v_reuseFailAlloc_5419_, 1, v_err_5413_);
v___x_5418_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5417_;
}
v_reusejp_5417_:
{
return v___x_5418_;
}
}
}
}
v___jp_5421_:
{
lean_object* v___x_5427_; lean_object* v___x_5428_; uint8_t v___x_5429_; 
v___x_5427_ = l_ByteArray_toByteSlice(v___y_5422_, v_lower_5425_, v_upper_5426_);
v___x_5428_ = l_ByteSlice_toByteArray(v___x_5427_);
lean_dec_ref(v___x_5427_);
v___x_5429_ = lean_string_validate_utf8(v___x_5428_);
if (v___x_5429_ == 0)
{
lean_object* v___x_5430_; 
lean_dec_ref(v___x_5428_);
v___x_5430_ = lean_box(0);
v___y_5392_ = v___y_5423_;
v_pos_5393_ = v___y_5424_;
v_res_5394_ = v___x_5430_;
goto v___jp_5391_;
}
else
{
lean_object* v___x_5431_; lean_object* v___x_5432_; 
v___x_5431_ = lean_string_from_utf8_unchecked(v___x_5428_);
v___x_5432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5432_, 0, v___x_5431_);
v___y_5392_ = v___y_5423_;
v_pos_5393_ = v___y_5424_;
v_res_5394_ = v___x_5432_;
goto v___jp_5391_;
}
}
v___jp_5433_:
{
uint8_t v___x_5440_; 
v___x_5440_ = lean_nat_dec_le(v___y_5434_, v___y_5437_);
if (v___x_5440_ == 0)
{
lean_dec(v___y_5434_);
v___y_5422_ = v___y_5435_;
v___y_5423_ = v___y_5436_;
v___y_5424_ = v___y_5438_;
v_lower_5425_ = v___y_5439_;
v_upper_5426_ = v___y_5437_;
goto v___jp_5421_;
}
else
{
lean_dec(v___y_5437_);
v___y_5422_ = v___y_5435_;
v___y_5423_ = v___y_5436_;
v___y_5424_ = v___y_5438_;
v_lower_5425_ = v___y_5439_;
v_upper_5426_ = v___y_5434_;
goto v___jp_5421_;
}
}
v___jp_5441_:
{
uint8_t v___x_5447_; 
v___x_5447_ = lean_nat_dec_eq(v___y_5442_, v___y_5446_);
if (v___x_5447_ == 0)
{
lean_object* v___x_5448_; lean_object* v___x_5449_; lean_object* v___x_5450_; uint8_t v___x_5451_; 
lean_dec_ref(v___y_5445_);
lean_inc(v___y_5442_);
lean_inc_ref(v___y_5443_);
v___x_5448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5448_, 0, v___y_5443_);
lean_ctor_set(v___x_5448_, 1, v___y_5442_);
v___x_5449_ = lean_unsigned_to_nat(0u);
v___x_5450_ = lean_byte_array_size(v___y_5443_);
v___x_5451_ = lean_nat_dec_le(v___y_5446_, v___x_5449_);
if (v___x_5451_ == 0)
{
v___y_5434_ = v___y_5442_;
v___y_5435_ = v___y_5443_;
v___y_5436_ = v___y_5444_;
v___y_5437_ = v___x_5450_;
v___y_5438_ = v___x_5448_;
v___y_5439_ = v___y_5446_;
goto v___jp_5433_;
}
else
{
lean_dec(v___y_5446_);
v___y_5434_ = v___y_5442_;
v___y_5435_ = v___y_5443_;
v___y_5436_ = v___y_5444_;
v___y_5437_ = v___x_5450_;
v___y_5438_ = v___x_5448_;
v___y_5439_ = v___x_5449_;
goto v___jp_5433_;
}
}
else
{
lean_object* v___x_5452_; lean_object* v___x_5453_; 
lean_dec(v___y_5446_);
lean_dec_ref(v___y_5444_);
lean_dec_ref(v___y_5443_);
lean_dec(v___y_5442_);
v___x_5452_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5453_, 0, v___y_5445_);
lean_ctor_set(v___x_5453_, 1, v___x_5452_);
return v___x_5453_;
}
}
v___jp_5454_:
{
lean_object* v___x_5461_; uint8_t v___x_5462_; 
v___x_5461_ = lean_byte_array_size(v___y_5455_);
v___x_5462_ = lean_nat_dec_le(v___x_5461_, v___y_5460_);
if (v___x_5462_ == 0)
{
lean_dec(v___y_5457_);
v___y_5442_ = v___y_5460_;
v___y_5443_ = v___y_5455_;
v___y_5444_ = v___y_5456_;
v___y_5445_ = v___y_5458_;
v___y_5446_ = v___y_5459_;
goto v___jp_5441_;
}
else
{
uint8_t v___x_5463_; 
v___x_5463_ = lean_nat_dec_lt(v___y_5460_, v___y_5457_);
lean_dec(v___y_5457_);
if (v___x_5463_ == 0)
{
v___y_5442_ = v___y_5460_;
v___y_5443_ = v___y_5455_;
v___y_5444_ = v___y_5456_;
v___y_5445_ = v___y_5458_;
v___y_5446_ = v___y_5459_;
goto v___jp_5441_;
}
else
{
lean_object* v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; 
lean_dec(v___y_5459_);
lean_dec_ref(v___y_5458_);
lean_dec_ref(v___y_5456_);
v___x_5464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5464_, 0, v___y_5455_);
lean_ctor_set(v___x_5464_, 1, v___y_5460_);
v___x_5465_ = lean_box(0);
v___x_5466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5466_, 0, v___x_5464_);
lean_ctor_set(v___x_5466_, 1, v___x_5465_);
return v___x_5466_;
}
}
}
v___jp_5467_:
{
uint8_t v___x_5474_; 
v___x_5474_ = lean_nat_dec_le(v___y_5472_, v___y_5473_);
if (v___x_5474_ == 0)
{
lean_dec(v___y_5473_);
lean_inc(v___y_5472_);
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5469_;
v___y_5457_ = v___y_5470_;
v___y_5458_ = v___y_5471_;
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5472_;
goto v___jp_5454_;
}
else
{
lean_object* v___x_5475_; uint8_t v___x_5476_; 
v___x_5475_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5476_ = lean_nat_dec_lt(v___y_5473_, v___x_5475_);
if (v___x_5476_ == 0)
{
lean_dec(v___y_5473_);
lean_inc(v___y_5472_);
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5469_;
v___y_5457_ = v___y_5470_;
v___y_5458_ = v___y_5471_;
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5472_;
goto v___jp_5454_;
}
else
{
size_t v___x_5477_; size_t v___x_5478_; size_t v___x_5479_; lean_object* v___x_5480_; 
v___x_5477_ = lean_usize_of_nat(v___y_5472_);
v___x_5478_ = lean_usize_of_nat(v___y_5473_);
lean_dec(v___y_5473_);
v___x_5479_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5468_, v___x_5477_, v___x_5478_);
v___x_5480_ = lean_usize_to_nat(v___x_5479_);
v___y_5455_ = v___y_5468_;
v___y_5456_ = v___y_5469_;
v___y_5457_ = v___y_5470_;
v___y_5458_ = v___y_5471_;
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___x_5480_;
goto v___jp_5454_;
}
}
}
v___jp_5481_:
{
lean_object* v___x_5483_; lean_object* v___x_5484_; 
v___x_5483_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5484_, 0, v_pos_5482_);
lean_ctor_set(v___x_5484_, 1, v___x_5483_);
return v___x_5484_;
}
v___jp_5488_:
{
lean_object* v_array_5491_; lean_object* v_idx_5492_; lean_object* v_stop_5493_; lean_object* v___x_5494_; uint8_t v___x_5495_; 
v_array_5491_ = lean_ctor_get(v_pos_5490_, 0);
lean_inc_ref(v_array_5491_);
v_idx_5492_ = lean_ctor_get(v_pos_5490_, 1);
lean_inc(v_idx_5492_);
v_stop_5493_ = lean_nat_add(v_idx_5492_, v_maxChunkExtValueLength_5487_);
v___x_5494_ = lean_byte_array_size(v_array_5491_);
v___x_5495_ = lean_nat_dec_le(v_stop_5493_, v___x_5494_);
if (v___x_5495_ == 0)
{
v___y_5468_ = v_array_5491_;
v___y_5469_ = v___y_5489_;
v___y_5470_ = v_stop_5493_;
v___y_5471_ = v_pos_5490_;
v___y_5472_ = v_idx_5492_;
v___y_5473_ = v___x_5494_;
goto v___jp_5467_;
}
else
{
lean_inc(v_stop_5493_);
v___y_5468_ = v_array_5491_;
v___y_5469_ = v___y_5489_;
v___y_5470_ = v_stop_5493_;
v___y_5471_ = v_pos_5490_;
v___y_5472_ = v_idx_5492_;
v___y_5473_ = v_stop_5493_;
goto v___jp_5467_;
}
}
v___jp_5496_:
{
lean_object* v___x_5501_; uint8_t v___x_5502_; 
v___x_5501_ = lean_byte_array_size(v_array_5499_);
v___x_5502_ = lean_nat_dec_lt(v_idx_5500_, v___x_5501_);
if (v___x_5502_ == 0)
{
lean_dec(v_idx_5500_);
lean_dec_ref(v_array_5499_);
v___y_5489_ = v___y_5497_;
v_pos_5490_ = v_pos_5498_;
goto v___jp_5488_;
}
else
{
uint8_t v___x_5503_; uint8_t v___x_5504_; uint8_t v___x_5505_; 
v___x_5503_ = lean_byte_array_fget(v_array_5499_, v_idx_5500_);
lean_dec(v_idx_5500_);
lean_dec_ref(v_array_5499_);
v___x_5504_ = 34;
v___x_5505_ = lean_uint8_dec_eq(v___x_5503_, v___x_5504_);
if (v___x_5505_ == 0)
{
v___y_5489_ = v___y_5497_;
v_pos_5490_ = v_pos_5498_;
goto v___jp_5488_;
}
else
{
lean_object* v___x_5506_; 
v___x_5506_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxChunkExtValueLength_5487_, v_pos_5498_);
if (lean_ptr_tag(v___x_5506_) == 0)
{
lean_object* v_pos_5507_; lean_object* v_res_5508_; lean_object* v___x_5510_; uint8_t v_isShared_5511_; uint8_t v_isSharedCheck_5520_; 
v_pos_5507_ = lean_ctor_get(v___x_5506_, 0);
v_res_5508_ = lean_ctor_get(v___x_5506_, 1);
v_isSharedCheck_5520_ = !lean_is_exclusive(v___x_5506_);
if (v_isSharedCheck_5520_ == 0)
{
v___x_5510_ = v___x_5506_;
v_isShared_5511_ = v_isSharedCheck_5520_;
goto v_resetjp_5509_;
}
else
{
lean_inc(v_res_5508_);
lean_inc(v_pos_5507_);
lean_dec(v___x_5506_);
v___x_5510_ = lean_box(0);
v_isShared_5511_ = v_isSharedCheck_5520_;
goto v_resetjp_5509_;
}
v_resetjp_5509_:
{
uint8_t v___x_5512_; 
v___x_5512_ = lean_string_validate_utf8(v_res_5508_);
if (v___x_5512_ == 0)
{
lean_del_object(v___x_5510_);
lean_dec(v_res_5508_);
lean_dec_ref(v___y_5497_);
v___y_5388_ = v_pos_5507_;
goto v___jp_5387_;
}
else
{
lean_object* v___x_5513_; lean_object* v___x_5514_; 
v___x_5513_ = lean_string_from_utf8_unchecked(v_res_5508_);
v___x_5514_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v___x_5513_);
if (!lean_is_scalar(v___x_5514_))
{
lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5518_; 
v___x_5515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5515_, 0, v___y_5497_);
lean_ctor_set(v___x_5515_, 1, v___x_5514_);
v___x_5516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5516_, 0, v___x_5515_);
if (v_isShared_5511_ == 0)
{
lean_ctor_set(v___x_5510_, 1, v___x_5516_);
v___x_5518_ = v___x_5510_;
goto v_reusejp_5517_;
}
else
{
lean_object* v_reuseFailAlloc_5519_; 
v_reuseFailAlloc_5519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5519_, 0, v_pos_5507_);
lean_ctor_set(v_reuseFailAlloc_5519_, 1, v___x_5516_);
v___x_5518_ = v_reuseFailAlloc_5519_;
goto v_reusejp_5517_;
}
v_reusejp_5517_:
{
return v___x_5518_;
}
}
else
{
lean_del_object(v___x_5510_);
lean_dec_ref(v___y_5497_);
v___y_5388_ = v_pos_5507_;
goto v___jp_5387_;
}
}
}
}
else
{
lean_object* v_pos_5521_; lean_object* v_err_5522_; lean_object* v___x_5524_; uint8_t v_isShared_5525_; uint8_t v_isSharedCheck_5529_; 
lean_dec_ref(v___y_5497_);
v_pos_5521_ = lean_ctor_get(v___x_5506_, 0);
v_err_5522_ = lean_ctor_get(v___x_5506_, 1);
v_isSharedCheck_5529_ = !lean_is_exclusive(v___x_5506_);
if (v_isSharedCheck_5529_ == 0)
{
v___x_5524_ = v___x_5506_;
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
else
{
lean_inc(v_err_5522_);
lean_inc(v_pos_5521_);
lean_dec(v___x_5506_);
v___x_5524_ = lean_box(0);
v_isShared_5525_ = v_isSharedCheck_5529_;
goto v_resetjp_5523_;
}
v_resetjp_5523_:
{
lean_object* v___x_5527_; 
if (v_isShared_5525_ == 0)
{
v___x_5527_ = v___x_5524_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_pos_5521_);
lean_ctor_set(v_reuseFailAlloc_5528_, 1, v_err_5522_);
v___x_5527_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
return v___x_5527_;
}
}
}
}
}
}
v___jp_5530_:
{
lean_object* v___x_5535_; uint8_t v___x_5536_; 
lean_inc(v___y_5534_);
lean_inc_ref(v___y_5532_);
v___x_5535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5535_, 0, v___y_5532_);
lean_ctor_set(v___x_5535_, 1, v___y_5534_);
v___x_5536_ = lean_nat_dec_lt(v___y_5534_, v___y_5531_);
lean_dec(v___y_5531_);
if (v___x_5536_ == 0)
{
v___y_5497_ = v___y_5533_;
v_pos_5498_ = v___x_5535_;
v_array_5499_ = v___y_5532_;
v_idx_5500_ = v___y_5534_;
goto v___jp_5496_;
}
else
{
uint8_t v___x_5537_; uint32_t v___x_5538_; uint32_t v___x_5539_; uint8_t v___x_5540_; 
v___x_5537_ = lean_byte_array_fget(v___y_5532_, v___y_5534_);
v___x_5538_ = lean_uint8_to_uint32(v___x_5537_);
v___x_5539_ = 32;
v___x_5540_ = lean_uint32_dec_eq(v___x_5538_, v___x_5539_);
if (v___x_5540_ == 0)
{
uint32_t v___x_5541_; uint8_t v___x_5542_; 
v___x_5541_ = 9;
v___x_5542_ = lean_uint32_dec_eq(v___x_5538_, v___x_5541_);
if (v___x_5542_ == 0)
{
v___y_5497_ = v___y_5533_;
v_pos_5498_ = v___x_5535_;
v_array_5499_ = v___y_5532_;
v_idx_5500_ = v___y_5534_;
goto v___jp_5496_;
}
else
{
lean_dec(v___y_5534_);
lean_dec_ref(v___y_5533_);
lean_dec_ref(v___y_5532_);
v_pos_5482_ = v___x_5535_;
goto v___jp_5481_;
}
}
else
{
lean_dec(v___y_5534_);
lean_dec_ref(v___y_5533_);
lean_dec_ref(v___y_5532_);
v_pos_5482_ = v___x_5535_;
goto v___jp_5481_;
}
}
}
v___jp_5543_:
{
uint8_t v___x_5549_; 
v___x_5549_ = lean_nat_dec_le(v___y_5545_, v___y_5548_);
if (v___x_5549_ == 0)
{
lean_dec(v___y_5547_);
v___y_5531_ = v___y_5545_;
v___y_5532_ = v___y_5544_;
v___y_5533_ = v___y_5546_;
v___y_5534_ = v___y_5548_;
goto v___jp_5530_;
}
else
{
uint8_t v___x_5550_; 
v___x_5550_ = lean_nat_dec_lt(v___y_5548_, v___y_5547_);
lean_dec(v___y_5547_);
if (v___x_5550_ == 0)
{
v___y_5531_ = v___y_5545_;
v___y_5532_ = v___y_5544_;
v___y_5533_ = v___y_5546_;
v___y_5534_ = v___y_5548_;
goto v___jp_5530_;
}
else
{
lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; 
lean_dec_ref(v___y_5546_);
lean_dec(v___y_5545_);
v___x_5551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5551_, 0, v___y_5544_);
lean_ctor_set(v___x_5551_, 1, v___y_5548_);
v___x_5552_ = lean_box(0);
v___x_5553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5553_, 0, v___x_5551_);
lean_ctor_set(v___x_5553_, 1, v___x_5552_);
return v___x_5553_;
}
}
}
v___jp_5554_:
{
uint8_t v___x_5562_; 
v___x_5562_ = lean_nat_dec_lt(v___y_5559_, v___y_5561_);
lean_dec(v___y_5559_);
if (v___x_5562_ == 0)
{
lean_dec(v___y_5561_);
v___y_5544_ = v___y_5556_;
v___y_5545_ = v___y_5555_;
v___y_5546_ = v___y_5558_;
v___y_5547_ = v___y_5560_;
v___y_5548_ = v___y_5557_;
goto v___jp_5543_;
}
else
{
lean_object* v___x_5563_; uint8_t v___x_5564_; 
v___x_5563_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5564_ = lean_nat_dec_lt(v___y_5561_, v___x_5563_);
if (v___x_5564_ == 0)
{
lean_dec(v___y_5561_);
v___y_5544_ = v___y_5556_;
v___y_5545_ = v___y_5555_;
v___y_5546_ = v___y_5558_;
v___y_5547_ = v___y_5560_;
v___y_5548_ = v___y_5557_;
goto v___jp_5543_;
}
else
{
size_t v___x_5565_; size_t v___x_5566_; size_t v___x_5567_; lean_object* v___x_5568_; 
v___x_5565_ = lean_usize_of_nat(v___y_5557_);
lean_dec(v___y_5557_);
v___x_5566_ = lean_usize_of_nat(v___y_5561_);
lean_dec(v___y_5561_);
v___x_5567_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5556_, v___x_5565_, v___x_5566_);
v___x_5568_ = lean_usize_to_nat(v___x_5567_);
v___y_5544_ = v___y_5556_;
v___y_5545_ = v___y_5555_;
v___y_5546_ = v___y_5558_;
v___y_5547_ = v___y_5560_;
v___y_5548_ = v___x_5568_;
goto v___jp_5543_;
}
}
}
v___jp_5569_:
{
lean_object* v___x_5575_; uint8_t v___x_5576_; 
v___x_5575_ = lean_byte_array_size(v_array_5573_);
v___x_5576_ = lean_nat_dec_lt(v_idx_5574_, v___x_5575_);
if (v___x_5576_ == 0)
{
lean_object* v___x_5577_; lean_object* v___x_5578_; 
lean_dec(v_idx_5574_);
lean_dec_ref(v_array_5573_);
lean_dec_ref(v___y_5571_);
lean_dec_ref(v___y_5570_);
v___x_5577_ = lean_box(0);
v___x_5578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5578_, 0, v_pos_5572_);
lean_ctor_set(v___x_5578_, 1, v___x_5577_);
return v___x_5578_;
}
else
{
uint8_t v___x_5579_; uint8_t v_got_5580_; uint8_t v___x_5581_; 
lean_dec_ref(v_pos_5572_);
v___x_5579_ = 61;
v_got_5580_ = lean_byte_array_fget(v_array_5573_, v_idx_5574_);
v___x_5581_ = lean_uint8_dec_eq(v_got_5580_, v___x_5579_);
if (v___x_5581_ == 0)
{
lean_dec(v_idx_5574_);
lean_dec_ref(v_array_5573_);
v___y_5381_ = v___y_5570_;
v_pos_5382_ = v___y_5571_;
goto v___jp_5380_;
}
else
{
lean_object* v___x_5582_; lean_object* v___x_5583_; lean_object* v_stop_5584_; uint8_t v___x_5585_; 
lean_dec_ref(v___y_5571_);
v___x_5582_ = lean_unsigned_to_nat(1u);
v___x_5583_ = lean_nat_add(v_idx_5574_, v___x_5582_);
v_stop_5584_ = lean_nat_add(v___x_5583_, v_maxSpaceSequence_5485_);
v___x_5585_ = lean_nat_dec_le(v_stop_5584_, v___x_5575_);
if (v___x_5585_ == 0)
{
v___y_5555_ = v___x_5575_;
v___y_5556_ = v_array_5573_;
v___y_5557_ = v___x_5583_;
v___y_5558_ = v___y_5570_;
v___y_5559_ = v_idx_5574_;
v___y_5560_ = v_stop_5584_;
v___y_5561_ = v___x_5575_;
goto v___jp_5554_;
}
else
{
lean_inc(v_stop_5584_);
v___y_5555_ = v___x_5575_;
v___y_5556_ = v_array_5573_;
v___y_5557_ = v___x_5583_;
v___y_5558_ = v___y_5570_;
v___y_5559_ = v_idx_5574_;
v___y_5560_ = v_stop_5584_;
v___y_5561_ = v_stop_5584_;
goto v___jp_5554_;
}
}
}
}
v___jp_5586_:
{
lean_object* v___x_5591_; lean_object* v___x_5592_; uint8_t v___x_5593_; 
lean_inc(v___y_5589_);
lean_inc_ref(v___y_5590_);
v___x_5591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5591_, 0, v___y_5590_);
lean_ctor_set(v___x_5591_, 1, v___y_5589_);
v___x_5592_ = lean_byte_array_size(v___y_5590_);
v___x_5593_ = lean_nat_dec_lt(v___y_5589_, v___x_5592_);
if (v___x_5593_ == 0)
{
v___y_5570_ = v___y_5588_;
v___y_5571_ = v___y_5587_;
v_pos_5572_ = v___x_5591_;
v_array_5573_ = v___y_5590_;
v_idx_5574_ = v___y_5589_;
goto v___jp_5569_;
}
else
{
uint8_t v___x_5594_; uint32_t v___x_5595_; uint32_t v___x_5596_; uint8_t v___x_5597_; 
v___x_5594_ = lean_byte_array_fget(v___y_5590_, v___y_5589_);
v___x_5595_ = lean_uint8_to_uint32(v___x_5594_);
v___x_5596_ = 32;
v___x_5597_ = lean_uint32_dec_eq(v___x_5595_, v___x_5596_);
if (v___x_5597_ == 0)
{
uint32_t v___x_5598_; uint8_t v___x_5599_; 
v___x_5598_ = 9;
v___x_5599_ = lean_uint32_dec_eq(v___x_5595_, v___x_5598_);
if (v___x_5599_ == 0)
{
v___y_5570_ = v___y_5588_;
v___y_5571_ = v___y_5587_;
v_pos_5572_ = v___x_5591_;
v_array_5573_ = v___y_5590_;
v_idx_5574_ = v___y_5589_;
goto v___jp_5569_;
}
else
{
lean_dec_ref_known(v___x_5591_, 2);
lean_dec_ref(v___y_5590_);
lean_dec(v___y_5589_);
v___y_5381_ = v___y_5588_;
v_pos_5382_ = v___y_5587_;
goto v___jp_5380_;
}
}
else
{
lean_dec_ref_known(v___x_5591_, 2);
lean_dec_ref(v___y_5590_);
lean_dec(v___y_5589_);
v___y_5381_ = v___y_5588_;
v_pos_5382_ = v___y_5587_;
goto v___jp_5380_;
}
}
}
v___jp_5600_:
{
lean_object* v___x_5606_; uint8_t v___x_5607_; 
v___x_5606_ = lean_byte_array_size(v___y_5604_);
v___x_5607_ = lean_nat_dec_le(v___x_5606_, v___y_5605_);
if (v___x_5607_ == 0)
{
lean_dec(v___y_5603_);
v___y_5587_ = v___y_5602_;
v___y_5588_ = v___y_5601_;
v___y_5589_ = v___y_5605_;
v___y_5590_ = v___y_5604_;
goto v___jp_5586_;
}
else
{
uint8_t v___x_5608_; 
v___x_5608_ = lean_nat_dec_lt(v___y_5605_, v___y_5603_);
lean_dec(v___y_5603_);
if (v___x_5608_ == 0)
{
v___y_5587_ = v___y_5602_;
v___y_5588_ = v___y_5601_;
v___y_5589_ = v___y_5605_;
v___y_5590_ = v___y_5604_;
goto v___jp_5586_;
}
else
{
lean_object* v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; 
lean_dec_ref(v___y_5602_);
lean_dec_ref(v___y_5601_);
v___x_5609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5609_, 0, v___y_5604_);
lean_ctor_set(v___x_5609_, 1, v___y_5605_);
v___x_5610_ = lean_box(0);
v___x_5611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5611_, 0, v___x_5609_);
lean_ctor_set(v___x_5611_, 1, v___x_5610_);
return v___x_5611_;
}
}
}
v___jp_5612_:
{
uint8_t v___x_5619_; 
v___x_5619_ = lean_nat_dec_le(v___y_5616_, v___y_5618_);
if (v___x_5619_ == 0)
{
lean_dec(v___y_5618_);
v___y_5601_ = v___y_5614_;
v___y_5602_ = v___y_5613_;
v___y_5603_ = v___y_5615_;
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___y_5616_;
goto v___jp_5600_;
}
else
{
lean_object* v___x_5620_; uint8_t v___x_5621_; 
v___x_5620_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5621_ = lean_nat_dec_lt(v___y_5618_, v___x_5620_);
if (v___x_5621_ == 0)
{
lean_dec(v___y_5618_);
v___y_5601_ = v___y_5614_;
v___y_5602_ = v___y_5613_;
v___y_5603_ = v___y_5615_;
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___y_5616_;
goto v___jp_5600_;
}
else
{
size_t v___x_5622_; size_t v___x_5623_; size_t v___x_5624_; lean_object* v___x_5625_; 
v___x_5622_ = lean_usize_of_nat(v___y_5616_);
lean_dec(v___y_5616_);
v___x_5623_ = lean_usize_of_nat(v___y_5618_);
lean_dec(v___y_5618_);
v___x_5624_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5617_, v___x_5622_, v___x_5623_);
v___x_5625_ = lean_usize_to_nat(v___x_5624_);
v___y_5601_ = v___y_5614_;
v___y_5602_ = v___y_5613_;
v___y_5603_ = v___y_5615_;
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___x_5625_;
goto v___jp_5600_;
}
}
}
v___jp_5626_:
{
lean_object* v___x_5629_; 
v___x_5629_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5628_, v_pos_5627_);
lean_dec(v_res_5628_);
if (lean_ptr_tag(v___x_5629_) == 0)
{
lean_object* v_pos_5630_; lean_object* v_res_5631_; lean_object* v___x_5633_; uint8_t v_isShared_5634_; uint8_t v_isSharedCheck_5646_; 
v_pos_5630_ = lean_ctor_get(v___x_5629_, 0);
v_res_5631_ = lean_ctor_get(v___x_5629_, 1);
v_isSharedCheck_5646_ = !lean_is_exclusive(v___x_5629_);
if (v_isSharedCheck_5646_ == 0)
{
v___x_5633_ = v___x_5629_;
v_isShared_5634_ = v_isSharedCheck_5646_;
goto v_resetjp_5632_;
}
else
{
lean_inc(v_res_5631_);
lean_inc(v_pos_5630_);
lean_dec(v___x_5629_);
v___x_5633_ = lean_box(0);
v_isShared_5634_ = v_isSharedCheck_5646_;
goto v_resetjp_5632_;
}
v_resetjp_5632_:
{
lean_object* v___x_5635_; 
v___x_5635_ = l_Std_Http_Chunk_ExtensionName_ofString_x3f(v_res_5631_);
if (lean_obj_tag(v___x_5635_) == 1)
{
lean_object* v_val_5636_; lean_object* v_array_5637_; lean_object* v_idx_5638_; lean_object* v_stop_5639_; lean_object* v___x_5640_; uint8_t v___x_5641_; 
lean_del_object(v___x_5633_);
v_val_5636_ = lean_ctor_get(v___x_5635_, 0);
lean_inc(v_val_5636_);
lean_dec_ref_known(v___x_5635_, 1);
v_array_5637_ = lean_ctor_get(v_pos_5630_, 0);
lean_inc_ref(v_array_5637_);
v_idx_5638_ = lean_ctor_get(v_pos_5630_, 1);
lean_inc(v_idx_5638_);
v_stop_5639_ = lean_nat_add(v_idx_5638_, v_maxSpaceSequence_5485_);
v___x_5640_ = lean_byte_array_size(v_array_5637_);
v___x_5641_ = lean_nat_dec_le(v_stop_5639_, v___x_5640_);
if (v___x_5641_ == 0)
{
v___y_5613_ = v_pos_5630_;
v___y_5614_ = v_val_5636_;
v___y_5615_ = v_stop_5639_;
v___y_5616_ = v_idx_5638_;
v___y_5617_ = v_array_5637_;
v___y_5618_ = v___x_5640_;
goto v___jp_5612_;
}
else
{
lean_inc(v_stop_5639_);
v___y_5613_ = v_pos_5630_;
v___y_5614_ = v_val_5636_;
v___y_5615_ = v_stop_5639_;
v___y_5616_ = v_idx_5638_;
v___y_5617_ = v_array_5637_;
v___y_5618_ = v_stop_5639_;
goto v___jp_5612_;
}
}
else
{
lean_object* v___x_5642_; lean_object* v___x_5644_; 
lean_dec(v___x_5635_);
v___x_5642_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3));
if (v_isShared_5634_ == 0)
{
lean_ctor_set_tag(v___x_5633_, 1);
lean_ctor_set(v___x_5633_, 1, v___x_5642_);
v___x_5644_ = v___x_5633_;
goto v_reusejp_5643_;
}
else
{
lean_object* v_reuseFailAlloc_5645_; 
v_reuseFailAlloc_5645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5645_, 0, v_pos_5630_);
lean_ctor_set(v_reuseFailAlloc_5645_, 1, v___x_5642_);
v___x_5644_ = v_reuseFailAlloc_5645_;
goto v_reusejp_5643_;
}
v_reusejp_5643_:
{
return v___x_5644_;
}
}
}
}
else
{
lean_object* v_pos_5647_; lean_object* v_err_5648_; lean_object* v___x_5650_; uint8_t v_isShared_5651_; uint8_t v_isSharedCheck_5655_; 
v_pos_5647_ = lean_ctor_get(v___x_5629_, 0);
v_err_5648_ = lean_ctor_get(v___x_5629_, 1);
v_isSharedCheck_5655_ = !lean_is_exclusive(v___x_5629_);
if (v_isSharedCheck_5655_ == 0)
{
v___x_5650_ = v___x_5629_;
v_isShared_5651_ = v_isSharedCheck_5655_;
goto v_resetjp_5649_;
}
else
{
lean_inc(v_err_5648_);
lean_inc(v_pos_5647_);
lean_dec(v___x_5629_);
v___x_5650_ = lean_box(0);
v_isShared_5651_ = v_isSharedCheck_5655_;
goto v_resetjp_5649_;
}
v_resetjp_5649_:
{
lean_object* v___x_5653_; 
if (v_isShared_5651_ == 0)
{
v___x_5653_ = v___x_5650_;
goto v_reusejp_5652_;
}
else
{
lean_object* v_reuseFailAlloc_5654_; 
v_reuseFailAlloc_5654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5654_, 0, v_pos_5647_);
lean_ctor_set(v_reuseFailAlloc_5654_, 1, v_err_5648_);
v___x_5653_ = v_reuseFailAlloc_5654_;
goto v_reusejp_5652_;
}
v_reusejp_5652_:
{
return v___x_5653_;
}
}
}
}
v___jp_5656_:
{
lean_object* v___x_5661_; lean_object* v___x_5662_; uint8_t v___x_5663_; 
v___x_5661_ = l_ByteArray_toByteSlice(v___y_5658_, v_lower_5659_, v_upper_5660_);
v___x_5662_ = l_ByteSlice_toByteArray(v___x_5661_);
lean_dec_ref(v___x_5661_);
v___x_5663_ = lean_string_validate_utf8(v___x_5662_);
if (v___x_5663_ == 0)
{
lean_object* v___x_5664_; 
lean_dec_ref(v___x_5662_);
v___x_5664_ = lean_box(0);
v_pos_5627_ = v___y_5657_;
v_res_5628_ = v___x_5664_;
goto v___jp_5626_;
}
else
{
lean_object* v___x_5665_; lean_object* v___x_5666_; 
v___x_5665_ = lean_string_from_utf8_unchecked(v___x_5662_);
v___x_5666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5666_, 0, v___x_5665_);
v_pos_5627_ = v___y_5657_;
v_res_5628_ = v___x_5666_;
goto v___jp_5626_;
}
}
v___jp_5667_:
{
uint8_t v___x_5673_; 
v___x_5673_ = lean_nat_dec_le(v___y_5668_, v___y_5671_);
if (v___x_5673_ == 0)
{
lean_dec(v___y_5668_);
v___y_5657_ = v___y_5670_;
v___y_5658_ = v___y_5669_;
v_lower_5659_ = v___y_5672_;
v_upper_5660_ = v___y_5671_;
goto v___jp_5656_;
}
else
{
lean_dec(v___y_5671_);
v___y_5657_ = v___y_5670_;
v___y_5658_ = v___y_5669_;
v_lower_5659_ = v___y_5672_;
v_upper_5660_ = v___y_5668_;
goto v___jp_5656_;
}
}
v___jp_5674_:
{
uint8_t v___x_5679_; 
v___x_5679_ = lean_nat_dec_eq(v___y_5677_, v___y_5675_);
if (v___x_5679_ == 0)
{
lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; uint8_t v___x_5683_; 
lean_dec_ref(v___y_5676_);
lean_inc(v___y_5677_);
lean_inc_ref(v___y_5678_);
v___x_5680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5680_, 0, v___y_5678_);
lean_ctor_set(v___x_5680_, 1, v___y_5677_);
v___x_5681_ = lean_unsigned_to_nat(0u);
v___x_5682_ = lean_byte_array_size(v___y_5678_);
v___x_5683_ = lean_nat_dec_le(v___y_5675_, v___x_5681_);
if (v___x_5683_ == 0)
{
v___y_5668_ = v___y_5677_;
v___y_5669_ = v___y_5678_;
v___y_5670_ = v___x_5680_;
v___y_5671_ = v___x_5682_;
v___y_5672_ = v___y_5675_;
goto v___jp_5667_;
}
else
{
lean_dec(v___y_5675_);
v___y_5668_ = v___y_5677_;
v___y_5669_ = v___y_5678_;
v___y_5670_ = v___x_5680_;
v___y_5671_ = v___x_5682_;
v___y_5672_ = v___x_5681_;
goto v___jp_5667_;
}
}
else
{
lean_object* v___x_5684_; lean_object* v___x_5685_; 
lean_dec_ref(v___y_5678_);
lean_dec(v___y_5677_);
lean_dec(v___y_5675_);
v___x_5684_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5685_, 0, v___y_5676_);
lean_ctor_set(v___x_5685_, 1, v___x_5684_);
return v___x_5685_;
}
}
v___jp_5686_:
{
lean_object* v___x_5692_; uint8_t v___x_5693_; 
v___x_5692_ = lean_byte_array_size(v___y_5690_);
v___x_5693_ = lean_nat_dec_le(v___x_5692_, v___y_5691_);
if (v___x_5693_ == 0)
{
lean_dec(v___y_5687_);
v___y_5675_ = v___y_5688_;
v___y_5676_ = v___y_5689_;
v___y_5677_ = v___y_5691_;
v___y_5678_ = v___y_5690_;
goto v___jp_5674_;
}
else
{
uint8_t v___x_5694_; 
v___x_5694_ = lean_nat_dec_lt(v___y_5691_, v___y_5687_);
lean_dec(v___y_5687_);
if (v___x_5694_ == 0)
{
v___y_5675_ = v___y_5688_;
v___y_5676_ = v___y_5689_;
v___y_5677_ = v___y_5691_;
v___y_5678_ = v___y_5690_;
goto v___jp_5674_;
}
else
{
lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; 
lean_dec_ref(v___y_5689_);
lean_dec(v___y_5688_);
v___x_5695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5695_, 0, v___y_5690_);
lean_ctor_set(v___x_5695_, 1, v___y_5691_);
v___x_5696_ = lean_box(0);
v___x_5697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5697_, 0, v___x_5695_);
lean_ctor_set(v___x_5697_, 1, v___x_5696_);
return v___x_5697_;
}
}
}
v___jp_5698_:
{
uint8_t v___x_5704_; 
v___x_5704_ = lean_nat_dec_le(v___y_5700_, v___y_5703_);
if (v___x_5704_ == 0)
{
lean_dec(v___y_5703_);
lean_inc(v___y_5700_);
v___y_5687_ = v___y_5699_;
v___y_5688_ = v___y_5700_;
v___y_5689_ = v___y_5701_;
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___y_5700_;
goto v___jp_5686_;
}
else
{
lean_object* v___x_5705_; uint8_t v___x_5706_; 
v___x_5705_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5706_ = lean_nat_dec_lt(v___y_5703_, v___x_5705_);
if (v___x_5706_ == 0)
{
lean_dec(v___y_5703_);
lean_inc(v___y_5700_);
v___y_5687_ = v___y_5699_;
v___y_5688_ = v___y_5700_;
v___y_5689_ = v___y_5701_;
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___y_5700_;
goto v___jp_5686_;
}
else
{
size_t v___x_5707_; size_t v___x_5708_; size_t v___x_5709_; lean_object* v___x_5710_; 
v___x_5707_ = lean_usize_of_nat(v___y_5700_);
v___x_5708_ = lean_usize_of_nat(v___y_5703_);
lean_dec(v___y_5703_);
v___x_5709_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5702_, v___x_5707_, v___x_5708_);
v___x_5710_ = lean_usize_to_nat(v___x_5709_);
v___y_5687_ = v___y_5699_;
v___y_5688_ = v___y_5700_;
v___y_5689_ = v___y_5701_;
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___x_5710_;
goto v___jp_5686_;
}
}
}
v___jp_5711_:
{
lean_object* v_stop_5715_; lean_object* v___x_5716_; uint8_t v___x_5717_; 
v_stop_5715_ = lean_nat_add(v_idx_5714_, v_maxChunkExtNameLength_5486_);
v___x_5716_ = lean_byte_array_size(v_array_5713_);
v___x_5717_ = lean_nat_dec_le(v_stop_5715_, v___x_5716_);
if (v___x_5717_ == 0)
{
v___y_5699_ = v_stop_5715_;
v___y_5700_ = v_idx_5714_;
v___y_5701_ = v_pos_5712_;
v___y_5702_ = v_array_5713_;
v___y_5703_ = v___x_5716_;
goto v___jp_5698_;
}
else
{
lean_inc(v_stop_5715_);
v___y_5699_ = v_stop_5715_;
v___y_5700_ = v_idx_5714_;
v___y_5701_ = v_pos_5712_;
v___y_5702_ = v_array_5713_;
v___y_5703_ = v_stop_5715_;
goto v___jp_5698_;
}
}
v___jp_5718_:
{
lean_object* v___x_5722_; uint8_t v___x_5723_; 
lean_inc(v___y_5721_);
lean_inc_ref(v___y_5720_);
v___x_5722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5722_, 0, v___y_5720_);
lean_ctor_set(v___x_5722_, 1, v___y_5721_);
v___x_5723_ = lean_nat_dec_lt(v___y_5721_, v___y_5719_);
lean_dec(v___y_5719_);
if (v___x_5723_ == 0)
{
v_pos_5712_ = v___x_5722_;
v_array_5713_ = v___y_5720_;
v_idx_5714_ = v___y_5721_;
goto v___jp_5711_;
}
else
{
uint8_t v___x_5724_; uint32_t v___x_5725_; uint32_t v___x_5726_; uint8_t v___x_5727_; 
v___x_5724_ = lean_byte_array_fget(v___y_5720_, v___y_5721_);
v___x_5725_ = lean_uint8_to_uint32(v___x_5724_);
v___x_5726_ = 32;
v___x_5727_ = lean_uint32_dec_eq(v___x_5725_, v___x_5726_);
if (v___x_5727_ == 0)
{
uint32_t v___x_5728_; uint8_t v___x_5729_; 
v___x_5728_ = 9;
v___x_5729_ = lean_uint32_dec_eq(v___x_5725_, v___x_5728_);
if (v___x_5729_ == 0)
{
v_pos_5712_ = v___x_5722_;
v_array_5713_ = v___y_5720_;
v_idx_5714_ = v___y_5721_;
goto v___jp_5711_;
}
else
{
lean_dec(v___y_5721_);
lean_dec_ref(v___y_5720_);
v_pos_5377_ = v___x_5722_;
goto v___jp_5376_;
}
}
else
{
lean_dec(v___y_5721_);
lean_dec_ref(v___y_5720_);
v_pos_5377_ = v___x_5722_;
goto v___jp_5376_;
}
}
}
v___jp_5730_:
{
uint8_t v___x_5735_; 
v___x_5735_ = lean_nat_dec_le(v___y_5731_, v___y_5734_);
if (v___x_5735_ == 0)
{
lean_dec(v___y_5733_);
v___y_5719_ = v___y_5731_;
v___y_5720_ = v___y_5732_;
v___y_5721_ = v___y_5734_;
goto v___jp_5718_;
}
else
{
uint8_t v___x_5736_; 
v___x_5736_ = lean_nat_dec_lt(v___y_5734_, v___y_5733_);
lean_dec(v___y_5733_);
if (v___x_5736_ == 0)
{
v___y_5719_ = v___y_5731_;
v___y_5720_ = v___y_5732_;
v___y_5721_ = v___y_5734_;
goto v___jp_5718_;
}
else
{
lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; 
lean_dec(v___y_5731_);
v___x_5737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5737_, 0, v___y_5732_);
lean_ctor_set(v___x_5737_, 1, v___y_5734_);
v___x_5738_ = lean_box(0);
v___x_5739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5739_, 0, v___x_5737_);
lean_ctor_set(v___x_5739_, 1, v___x_5738_);
return v___x_5739_;
}
}
}
v___jp_5740_:
{
uint8_t v___x_5747_; 
v___x_5747_ = lean_nat_dec_lt(v___y_5745_, v___y_5746_);
lean_dec(v___y_5745_);
if (v___x_5747_ == 0)
{
lean_dec(v___y_5746_);
v___y_5731_ = v___y_5741_;
v___y_5732_ = v___y_5742_;
v___y_5733_ = v___y_5743_;
v___y_5734_ = v___y_5744_;
goto v___jp_5730_;
}
else
{
lean_object* v___x_5748_; uint8_t v___x_5749_; 
v___x_5748_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5749_ = lean_nat_dec_lt(v___y_5746_, v___x_5748_);
if (v___x_5749_ == 0)
{
lean_dec(v___y_5746_);
v___y_5731_ = v___y_5741_;
v___y_5732_ = v___y_5742_;
v___y_5733_ = v___y_5743_;
v___y_5734_ = v___y_5744_;
goto v___jp_5730_;
}
else
{
size_t v___x_5750_; size_t v___x_5751_; size_t v___x_5752_; lean_object* v___x_5753_; 
v___x_5750_ = lean_usize_of_nat(v___y_5744_);
lean_dec(v___y_5744_);
v___x_5751_ = lean_usize_of_nat(v___y_5746_);
lean_dec(v___y_5746_);
v___x_5752_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5742_, v___x_5750_, v___x_5751_);
v___x_5753_ = lean_usize_to_nat(v___x_5752_);
v___y_5731_ = v___y_5741_;
v___y_5732_ = v___y_5742_;
v___y_5733_ = v___y_5743_;
v___y_5734_ = v___x_5753_;
goto v___jp_5730_;
}
}
}
v_resetjp_5756_:
{
lean_object* v_pos_5760_; lean_object* v_idx_5761_; lean_object* v___y_5776_; lean_object* v_stop_5788_; lean_object* v___y_5790_; lean_object* v___y_5798_; lean_object* v___x_5806_; uint8_t v___x_5807_; 
v_stop_5788_ = lean_nat_add(v_idx_5755_, v_maxSpaceSequence_5485_);
v___x_5806_ = lean_byte_array_size(v_array_5754_);
v___x_5807_ = lean_nat_dec_le(v_stop_5788_, v___x_5806_);
if (v___x_5807_ == 0)
{
v___y_5798_ = v___x_5806_;
goto v___jp_5797_;
}
else
{
lean_inc(v_stop_5788_);
v___y_5798_ = v_stop_5788_;
goto v___jp_5797_;
}
v___jp_5759_:
{
lean_object* v___x_5762_; uint8_t v___x_5763_; 
v___x_5762_ = lean_byte_array_size(v_array_5754_);
v___x_5763_ = lean_nat_dec_lt(v_idx_5761_, v___x_5762_);
if (v___x_5763_ == 0)
{
lean_object* v___x_5764_; lean_object* v___x_5765_; 
lean_dec(v_idx_5761_);
lean_dec_ref(v_array_5754_);
v___x_5764_ = lean_box(0);
v___x_5765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5765_, 0, v_pos_5760_);
lean_ctor_set(v___x_5765_, 1, v___x_5764_);
return v___x_5765_;
}
else
{
uint8_t v___x_5766_; uint8_t v_got_5767_; uint8_t v___x_5768_; 
v___x_5766_ = 59;
v_got_5767_ = lean_byte_array_fget(v_array_5754_, v_idx_5761_);
v___x_5768_ = lean_uint8_dec_eq(v_got_5767_, v___x_5766_);
if (v___x_5768_ == 0)
{
lean_object* v___x_5769_; lean_object* v___x_5770_; 
lean_dec(v_idx_5761_);
lean_dec_ref(v_array_5754_);
v___x_5769_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5));
v___x_5770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5770_, 0, v_pos_5760_);
lean_ctor_set(v___x_5770_, 1, v___x_5769_);
return v___x_5770_;
}
else
{
lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v_stop_5773_; uint8_t v___x_5774_; 
lean_dec_ref(v_pos_5760_);
v___x_5771_ = lean_unsigned_to_nat(1u);
v___x_5772_ = lean_nat_add(v_idx_5761_, v___x_5771_);
v_stop_5773_ = lean_nat_add(v___x_5772_, v_maxSpaceSequence_5485_);
v___x_5774_ = lean_nat_dec_le(v_stop_5773_, v___x_5762_);
if (v___x_5774_ == 0)
{
v___y_5741_ = v___x_5762_;
v___y_5742_ = v_array_5754_;
v___y_5743_ = v_stop_5773_;
v___y_5744_ = v___x_5772_;
v___y_5745_ = v_idx_5761_;
v___y_5746_ = v___x_5762_;
goto v___jp_5740_;
}
else
{
lean_inc(v_stop_5773_);
v___y_5741_ = v___x_5762_;
v___y_5742_ = v_array_5754_;
v___y_5743_ = v_stop_5773_;
v___y_5744_ = v___x_5772_;
v___y_5745_ = v_idx_5761_;
v___y_5746_ = v_stop_5773_;
goto v___jp_5740_;
}
}
}
}
v___jp_5775_:
{
lean_object* v___x_5778_; 
lean_inc(v___y_5776_);
lean_inc_ref(v_array_5754_);
if (v_isShared_5758_ == 0)
{
lean_ctor_set(v___x_5757_, 1, v___y_5776_);
v___x_5778_ = v___x_5757_;
goto v_reusejp_5777_;
}
else
{
lean_object* v_reuseFailAlloc_5787_; 
v_reuseFailAlloc_5787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5787_, 0, v_array_5754_);
lean_ctor_set(v_reuseFailAlloc_5787_, 1, v___y_5776_);
v___x_5778_ = v_reuseFailAlloc_5787_;
goto v_reusejp_5777_;
}
v_reusejp_5777_:
{
lean_object* v___x_5779_; uint8_t v___x_5780_; 
v___x_5779_ = lean_byte_array_size(v_array_5754_);
v___x_5780_ = lean_nat_dec_lt(v___y_5776_, v___x_5779_);
if (v___x_5780_ == 0)
{
v_pos_5760_ = v___x_5778_;
v_idx_5761_ = v___y_5776_;
goto v___jp_5759_;
}
else
{
uint8_t v___x_5781_; uint32_t v___x_5782_; uint32_t v___x_5783_; uint8_t v___x_5784_; 
v___x_5781_ = lean_byte_array_fget(v_array_5754_, v___y_5776_);
v___x_5782_ = lean_uint8_to_uint32(v___x_5781_);
v___x_5783_ = 32;
v___x_5784_ = lean_uint32_dec_eq(v___x_5782_, v___x_5783_);
if (v___x_5784_ == 0)
{
uint32_t v___x_5785_; uint8_t v___x_5786_; 
v___x_5785_ = 9;
v___x_5786_ = lean_uint32_dec_eq(v___x_5782_, v___x_5785_);
if (v___x_5786_ == 0)
{
v_pos_5760_ = v___x_5778_;
v_idx_5761_ = v___y_5776_;
goto v___jp_5759_;
}
else
{
lean_dec(v___y_5776_);
lean_dec_ref(v_array_5754_);
v_pos_5373_ = v___x_5778_;
goto v___jp_5372_;
}
}
else
{
lean_dec(v___y_5776_);
lean_dec_ref(v_array_5754_);
v_pos_5373_ = v___x_5778_;
goto v___jp_5372_;
}
}
}
}
v___jp_5789_:
{
lean_object* v___x_5791_; uint8_t v___x_5792_; 
v___x_5791_ = lean_byte_array_size(v_array_5754_);
v___x_5792_ = lean_nat_dec_le(v___x_5791_, v___y_5790_);
if (v___x_5792_ == 0)
{
lean_dec(v_stop_5788_);
v___y_5776_ = v___y_5790_;
goto v___jp_5775_;
}
else
{
uint8_t v___x_5793_; 
v___x_5793_ = lean_nat_dec_lt(v___y_5790_, v_stop_5788_);
lean_dec(v_stop_5788_);
if (v___x_5793_ == 0)
{
v___y_5776_ = v___y_5790_;
goto v___jp_5775_;
}
else
{
lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; 
lean_del_object(v___x_5757_);
v___x_5794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5794_, 0, v_array_5754_);
lean_ctor_set(v___x_5794_, 1, v___y_5790_);
v___x_5795_ = lean_box(0);
v___x_5796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5796_, 0, v___x_5794_);
lean_ctor_set(v___x_5796_, 1, v___x_5795_);
return v___x_5796_;
}
}
}
v___jp_5797_:
{
uint8_t v___x_5799_; 
v___x_5799_ = lean_nat_dec_le(v_idx_5755_, v___y_5798_);
if (v___x_5799_ == 0)
{
lean_dec(v___y_5798_);
v___y_5790_ = v_idx_5755_;
goto v___jp_5789_;
}
else
{
lean_object* v___x_5800_; uint8_t v___x_5801_; 
v___x_5800_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5801_ = lean_nat_dec_lt(v___y_5798_, v___x_5800_);
if (v___x_5801_ == 0)
{
lean_dec(v___y_5798_);
v___y_5790_ = v_idx_5755_;
goto v___jp_5789_;
}
else
{
size_t v___x_5802_; size_t v___x_5803_; size_t v___x_5804_; lean_object* v___x_5805_; 
v___x_5802_ = lean_usize_of_nat(v_idx_5755_);
lean_dec(v_idx_5755_);
v___x_5803_ = lean_usize_of_nat(v___y_5798_);
lean_dec(v___y_5798_);
v___x_5804_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5754_, v___x_5802_, v___x_5803_);
v___x_5805_ = lean_usize_to_nat(v___x_5804_);
v___y_5790_ = v___x_5805_;
goto v___jp_5789_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object* v_limits_5809_, lean_object* v_a_5810_){
_start:
{
lean_object* v_res_5811_; 
v_res_5811_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5809_, v_a_5810_);
lean_dec_ref(v_limits_5809_);
return v_res_5811_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object* v_limits_5812_, lean_object* v___y_5813_){
_start:
{
lean_object* v___x_5814_; 
v___x_5814_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5812_, v___y_5813_);
if (lean_ptr_tag(v___x_5814_) == 0)
{
lean_object* v_pos_5815_; lean_object* v_res_5816_; lean_object* v___x_5818_; uint8_t v_isShared_5819_; uint8_t v_isSharedCheck_5824_; 
v_pos_5815_ = lean_ctor_get(v___x_5814_, 0);
v_res_5816_ = lean_ctor_get(v___x_5814_, 1);
v_isSharedCheck_5824_ = !lean_is_exclusive(v___x_5814_);
if (v_isSharedCheck_5824_ == 0)
{
v___x_5818_ = v___x_5814_;
v_isShared_5819_ = v_isSharedCheck_5824_;
goto v_resetjp_5817_;
}
else
{
lean_inc(v_res_5816_);
lean_inc(v_pos_5815_);
lean_dec(v___x_5814_);
v___x_5818_ = lean_box(0);
v_isShared_5819_ = v_isSharedCheck_5824_;
goto v_resetjp_5817_;
}
v_resetjp_5817_:
{
lean_object* v___x_5820_; lean_object* v___x_5822_; 
v___x_5820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5820_, 0, v_res_5816_);
if (v_isShared_5819_ == 0)
{
lean_ctor_set(v___x_5818_, 1, v___x_5820_);
v___x_5822_ = v___x_5818_;
goto v_reusejp_5821_;
}
else
{
lean_object* v_reuseFailAlloc_5823_; 
v_reuseFailAlloc_5823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5823_, 0, v_pos_5815_);
lean_ctor_set(v_reuseFailAlloc_5823_, 1, v___x_5820_);
v___x_5822_ = v_reuseFailAlloc_5823_;
goto v_reusejp_5821_;
}
v_reusejp_5821_:
{
return v___x_5822_;
}
}
}
else
{
lean_object* v_pos_5825_; lean_object* v_err_5826_; lean_object* v___x_5828_; uint8_t v_isShared_5829_; uint8_t v_isSharedCheck_5833_; 
v_pos_5825_ = lean_ctor_get(v___x_5814_, 0);
v_err_5826_ = lean_ctor_get(v___x_5814_, 1);
v_isSharedCheck_5833_ = !lean_is_exclusive(v___x_5814_);
if (v_isSharedCheck_5833_ == 0)
{
v___x_5828_ = v___x_5814_;
v_isShared_5829_ = v_isSharedCheck_5833_;
goto v_resetjp_5827_;
}
else
{
lean_inc(v_err_5826_);
lean_inc(v_pos_5825_);
lean_dec(v___x_5814_);
v___x_5828_ = lean_box(0);
v_isShared_5829_ = v_isSharedCheck_5833_;
goto v_resetjp_5827_;
}
v_resetjp_5827_:
{
lean_object* v___x_5831_; 
if (v_isShared_5829_ == 0)
{
v___x_5831_ = v___x_5828_;
goto v_reusejp_5830_;
}
else
{
lean_object* v_reuseFailAlloc_5832_; 
v_reuseFailAlloc_5832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5832_, 0, v_pos_5825_);
lean_ctor_set(v_reuseFailAlloc_5832_, 1, v_err_5826_);
v___x_5831_ = v_reuseFailAlloc_5832_;
goto v_reusejp_5830_;
}
v_reusejp_5830_:
{
return v___x_5831_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object* v_limits_5834_, lean_object* v___y_5835_){
_start:
{
lean_object* v_res_5836_; 
v_res_5836_ = l_Std_Http_Protocol_H1_parseChunkSize___lam__0(v_limits_5834_, v___y_5835_);
lean_dec_ref(v_limits_5834_);
return v_res_5836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object* v_as_5837_, size_t v_i_5838_, size_t v_stop_5839_, lean_object* v_b_5840_){
_start:
{
lean_object* v___y_5842_; uint8_t v___x_5846_; 
v___x_5846_ = lean_usize_dec_eq(v_i_5838_, v_stop_5839_);
if (v___x_5846_ == 0)
{
lean_object* v___x_5847_; 
v___x_5847_ = lean_array_uget_borrowed(v_as_5837_, v_i_5838_);
if (!lean_is_scalar(v___x_5847_))
{
lean_object* v_val_5848_; lean_object* v___x_5849_; 
v_val_5848_ = lean_ctor_get(v___x_5847_, 0);
lean_inc(v_val_5848_);
v___x_5849_ = lean_array_push(v_b_5840_, v_val_5848_);
v___y_5842_ = v___x_5849_;
goto v___jp_5841_;
}
else
{
v___y_5842_ = v_b_5840_;
goto v___jp_5841_;
}
}
else
{
return v_b_5840_;
}
v___jp_5841_:
{
size_t v___x_5843_; size_t v___x_5844_; 
v___x_5843_ = ((size_t)1ULL);
v___x_5844_ = lean_usize_add(v_i_5838_, v___x_5843_);
v_i_5838_ = v___x_5844_;
v_b_5840_ = v___y_5842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object* v_as_5850_, lean_object* v_i_5851_, lean_object* v_stop_5852_, lean_object* v_b_5853_){
_start:
{
size_t v_i_boxed_5854_; size_t v_stop_boxed_5855_; lean_object* v_res_5856_; 
v_i_boxed_5854_ = lean_unbox_usize(v_i_5851_);
lean_dec(v_i_5851_);
v_stop_boxed_5855_ = lean_unbox_usize(v_stop_5852_);
lean_dec(v_stop_5852_);
v_res_5856_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5850_, v_i_boxed_5854_, v_stop_boxed_5855_, v_b_5853_);
lean_dec_ref(v_as_5850_);
return v_res_5856_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object* v_as_5859_, lean_object* v_start_5860_, lean_object* v_stop_5861_){
_start:
{
lean_object* v___x_5862_; uint8_t v___x_5863_; 
v___x_5862_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0));
v___x_5863_ = lean_nat_dec_lt(v_start_5860_, v_stop_5861_);
if (v___x_5863_ == 0)
{
return v___x_5862_;
}
else
{
lean_object* v___x_5864_; uint8_t v___x_5865_; 
v___x_5864_ = lean_array_get_size(v_as_5859_);
v___x_5865_ = lean_nat_dec_le(v_stop_5861_, v___x_5864_);
if (v___x_5865_ == 0)
{
uint8_t v___x_5866_; 
v___x_5866_ = lean_nat_dec_lt(v_start_5860_, v___x_5864_);
if (v___x_5866_ == 0)
{
return v___x_5862_;
}
else
{
size_t v___x_5867_; size_t v___x_5868_; lean_object* v___x_5869_; 
v___x_5867_ = lean_usize_of_nat(v_start_5860_);
v___x_5868_ = lean_usize_of_nat(v___x_5864_);
v___x_5869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5859_, v___x_5867_, v___x_5868_, v___x_5862_);
return v___x_5869_;
}
}
else
{
size_t v___x_5870_; size_t v___x_5871_; lean_object* v___x_5872_; 
v___x_5870_ = lean_usize_of_nat(v_start_5860_);
v___x_5871_ = lean_usize_of_nat(v_stop_5861_);
v___x_5872_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5859_, v___x_5870_, v___x_5871_, v___x_5862_);
return v___x_5872_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object* v_as_5873_, lean_object* v_start_5874_, lean_object* v_stop_5875_){
_start:
{
lean_object* v_res_5876_; 
v_res_5876_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_as_5873_, v_start_5874_, v_stop_5875_);
lean_dec(v_stop_5875_);
lean_dec(v_start_5874_);
lean_dec_ref(v_as_5873_);
return v_res_5876_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object* v_limits_5877_, lean_object* v_a_5878_){
_start:
{
lean_object* v___x_5879_; 
v___x_5879_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(v_a_5878_);
if (lean_ptr_tag(v___x_5879_) == 0)
{
lean_object* v_pos_5880_; lean_object* v_res_5881_; lean_object* v_maxChunkExtensions_5882_; lean_object* v___f_5883_; lean_object* v___x_5884_; 
v_pos_5880_ = lean_ctor_get(v___x_5879_, 0);
lean_inc(v_pos_5880_);
v_res_5881_ = lean_ctor_get(v___x_5879_, 1);
lean_inc(v_res_5881_);
lean_dec_ref_known(v___x_5879_, 2);
v_maxChunkExtensions_5882_ = lean_ctor_get(v_limits_5877_, 12);
lean_inc(v_maxChunkExtensions_5882_);
v___f_5883_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5883_, 0, v_limits_5877_);
v___x_5884_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___f_5883_, v_maxChunkExtensions_5882_, v_pos_5880_);
lean_dec(v_maxChunkExtensions_5882_);
if (lean_ptr_tag(v___x_5884_) == 0)
{
lean_object* v_pos_5885_; lean_object* v_res_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; 
v_pos_5885_ = lean_ctor_get(v___x_5884_, 0);
lean_inc(v_pos_5885_);
v_res_5886_ = lean_ctor_get(v___x_5884_, 1);
lean_inc(v_res_5886_);
lean_dec_ref_known(v___x_5884_, 2);
v___x_5887_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5888_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5887_, v_pos_5885_);
if (lean_ptr_tag(v___x_5888_) == 0)
{
lean_object* v_pos_5889_; lean_object* v___x_5891_; uint8_t v_isShared_5892_; uint8_t v_isSharedCheck_5900_; 
v_pos_5889_ = lean_ctor_get(v___x_5888_, 0);
v_isSharedCheck_5900_ = !lean_is_exclusive(v___x_5888_);
if (v_isSharedCheck_5900_ == 0)
{
lean_object* v_unused_5901_; 
v_unused_5901_ = lean_ctor_get(v___x_5888_, 1);
lean_dec(v_unused_5901_);
v___x_5891_ = v___x_5888_;
v_isShared_5892_ = v_isSharedCheck_5900_;
goto v_resetjp_5890_;
}
else
{
lean_inc(v_pos_5889_);
lean_dec(v___x_5888_);
v___x_5891_ = lean_box(0);
v_isShared_5892_ = v_isSharedCheck_5900_;
goto v_resetjp_5890_;
}
v_resetjp_5890_:
{
lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5898_; 
v___x_5893_ = lean_unsigned_to_nat(0u);
v___x_5894_ = lean_array_get_size(v_res_5886_);
v___x_5895_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_res_5886_, v___x_5893_, v___x_5894_);
lean_dec(v_res_5886_);
v___x_5896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5896_, 0, v_res_5881_);
lean_ctor_set(v___x_5896_, 1, v___x_5895_);
if (v_isShared_5892_ == 0)
{
lean_ctor_set(v___x_5891_, 1, v___x_5896_);
v___x_5898_ = v___x_5891_;
goto v_reusejp_5897_;
}
else
{
lean_object* v_reuseFailAlloc_5899_; 
v_reuseFailAlloc_5899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5899_, 0, v_pos_5889_);
lean_ctor_set(v_reuseFailAlloc_5899_, 1, v___x_5896_);
v___x_5898_ = v_reuseFailAlloc_5899_;
goto v_reusejp_5897_;
}
v_reusejp_5897_:
{
return v___x_5898_;
}
}
}
else
{
lean_object* v_pos_5902_; lean_object* v_err_5903_; lean_object* v___x_5905_; uint8_t v_isShared_5906_; uint8_t v_isSharedCheck_5910_; 
lean_dec(v_res_5886_);
lean_dec(v_res_5881_);
v_pos_5902_ = lean_ctor_get(v___x_5888_, 0);
v_err_5903_ = lean_ctor_get(v___x_5888_, 1);
v_isSharedCheck_5910_ = !lean_is_exclusive(v___x_5888_);
if (v_isSharedCheck_5910_ == 0)
{
v___x_5905_ = v___x_5888_;
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
else
{
lean_inc(v_err_5903_);
lean_inc(v_pos_5902_);
lean_dec(v___x_5888_);
v___x_5905_ = lean_box(0);
v_isShared_5906_ = v_isSharedCheck_5910_;
goto v_resetjp_5904_;
}
v_resetjp_5904_:
{
lean_object* v___x_5908_; 
if (v_isShared_5906_ == 0)
{
v___x_5908_ = v___x_5905_;
goto v_reusejp_5907_;
}
else
{
lean_object* v_reuseFailAlloc_5909_; 
v_reuseFailAlloc_5909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5909_, 0, v_pos_5902_);
lean_ctor_set(v_reuseFailAlloc_5909_, 1, v_err_5903_);
v___x_5908_ = v_reuseFailAlloc_5909_;
goto v_reusejp_5907_;
}
v_reusejp_5907_:
{
return v___x_5908_;
}
}
}
}
else
{
lean_object* v_pos_5911_; lean_object* v_err_5912_; lean_object* v___x_5914_; uint8_t v_isShared_5915_; uint8_t v_isSharedCheck_5919_; 
lean_dec(v_res_5881_);
v_pos_5911_ = lean_ctor_get(v___x_5884_, 0);
v_err_5912_ = lean_ctor_get(v___x_5884_, 1);
v_isSharedCheck_5919_ = !lean_is_exclusive(v___x_5884_);
if (v_isSharedCheck_5919_ == 0)
{
v___x_5914_ = v___x_5884_;
v_isShared_5915_ = v_isSharedCheck_5919_;
goto v_resetjp_5913_;
}
else
{
lean_inc(v_err_5912_);
lean_inc(v_pos_5911_);
lean_dec(v___x_5884_);
v___x_5914_ = lean_box(0);
v_isShared_5915_ = v_isSharedCheck_5919_;
goto v_resetjp_5913_;
}
v_resetjp_5913_:
{
lean_object* v___x_5917_; 
if (v_isShared_5915_ == 0)
{
v___x_5917_ = v___x_5914_;
goto v_reusejp_5916_;
}
else
{
lean_object* v_reuseFailAlloc_5918_; 
v_reuseFailAlloc_5918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5918_, 0, v_pos_5911_);
lean_ctor_set(v_reuseFailAlloc_5918_, 1, v_err_5912_);
v___x_5917_ = v_reuseFailAlloc_5918_;
goto v_reusejp_5916_;
}
v_reusejp_5916_:
{
return v___x_5917_;
}
}
}
}
else
{
lean_object* v_pos_5920_; lean_object* v_err_5921_; lean_object* v___x_5923_; uint8_t v_isShared_5924_; uint8_t v_isSharedCheck_5928_; 
lean_dec_ref(v_limits_5877_);
v_pos_5920_ = lean_ctor_get(v___x_5879_, 0);
v_err_5921_ = lean_ctor_get(v___x_5879_, 1);
v_isSharedCheck_5928_ = !lean_is_exclusive(v___x_5879_);
if (v_isSharedCheck_5928_ == 0)
{
v___x_5923_ = v___x_5879_;
v_isShared_5924_ = v_isSharedCheck_5928_;
goto v_resetjp_5922_;
}
else
{
lean_inc(v_err_5921_);
lean_inc(v_pos_5920_);
lean_dec(v___x_5879_);
v___x_5923_ = lean_box(0);
v_isShared_5924_ = v_isSharedCheck_5928_;
goto v_resetjp_5922_;
}
v_resetjp_5922_:
{
lean_object* v___x_5926_; 
if (v_isShared_5924_ == 0)
{
v___x_5926_ = v___x_5923_;
goto v_reusejp_5925_;
}
else
{
lean_object* v_reuseFailAlloc_5927_; 
v_reuseFailAlloc_5927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5927_, 0, v_pos_5920_);
lean_ctor_set(v_reuseFailAlloc_5927_, 1, v_err_5921_);
v___x_5926_ = v_reuseFailAlloc_5927_;
goto v_reusejp_5925_;
}
v_reusejp_5925_:
{
return v___x_5926_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object* v_x_5929_){
_start:
{
lean_object* v___x_5930_; 
v___x_5930_ = lean_obj_tag_nat(v_x_5929_);
return v___x_5930_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object* v_x_5931_){
_start:
{
lean_object* v_res_5932_; 
v_res_5932_ = l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(v_x_5931_);
lean_dec_ref(v_x_5931_);
return v_res_5932_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object* v_t_5933_, lean_object* v_k_5934_){
_start:
{
if (lean_ptr_tag(v_t_5933_) == 0)
{
lean_object* v_data_5935_; lean_object* v___x_5936_; 
v_data_5935_ = lean_ctor_get(v_t_5933_, 0);
lean_inc_ref(v_data_5935_);
lean_dec_ref_known(v_t_5933_, 1);
v___x_5936_ = lean_apply_1(v_k_5934_, v_data_5935_);
return v___x_5936_;
}
else
{
lean_object* v_data_5937_; lean_object* v_remaining_5938_; lean_object* v___x_5939_; 
v_data_5937_ = lean_ctor_get(v_t_5933_, 0);
lean_inc_ref(v_data_5937_);
v_remaining_5938_ = lean_ctor_get(v_t_5933_, 1);
lean_inc(v_remaining_5938_);
lean_dec_ref_known(v_t_5933_, 2);
v___x_5939_ = lean_apply_2(v_k_5934_, v_data_5937_, v_remaining_5938_);
return v___x_5939_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object* v_motive_5940_, lean_object* v_ctorIdx_5941_, lean_object* v_t_5942_, lean_object* v_h_5943_, lean_object* v_k_5944_){
_start:
{
lean_object* v___x_5945_; 
v___x_5945_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5942_, v_k_5944_);
return v___x_5945_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object* v_motive_5946_, lean_object* v_ctorIdx_5947_, lean_object* v_t_5948_, lean_object* v_h_5949_, lean_object* v_k_5950_){
_start:
{
lean_object* v_res_5951_; 
v_res_5951_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim(v_motive_5946_, v_ctorIdx_5947_, v_t_5948_, v_h_5949_, v_k_5950_);
lean_dec(v_ctorIdx_5947_);
return v_res_5951_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object* v_t_5952_, lean_object* v_complete_5953_){
_start:
{
lean_object* v___x_5954_; 
v___x_5954_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5952_, v_complete_5953_);
return v___x_5954_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object* v_motive_5955_, lean_object* v_t_5956_, lean_object* v_h_5957_, lean_object* v_complete_5958_){
_start:
{
lean_object* v___x_5959_; 
v___x_5959_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5956_, v_complete_5958_);
return v___x_5959_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object* v_t_5960_, lean_object* v_incomplete_5961_){
_start:
{
lean_object* v___x_5962_; 
v___x_5962_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5960_, v_incomplete_5961_);
return v___x_5962_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object* v_motive_5963_, lean_object* v_t_5964_, lean_object* v_h_5965_, lean_object* v_incomplete_5966_){
_start:
{
lean_object* v___x_5967_; 
v___x_5967_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5964_, v_incomplete_5966_);
return v___x_5967_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object* v_limits_5968_, lean_object* v_a_5969_){
_start:
{
lean_object* v___x_5970_; 
v___x_5970_ = l_Std_Http_Protocol_H1_parseChunkSize(v_limits_5968_, v_a_5969_);
if (lean_ptr_tag(v___x_5970_) == 0)
{
lean_object* v_res_5971_; lean_object* v_pos_5972_; lean_object* v___x_5974_; uint8_t v_isShared_5975_; uint8_t v_isSharedCheck_6012_; 
v_res_5971_ = lean_ctor_get(v___x_5970_, 1);
v_pos_5972_ = lean_ctor_get(v___x_5970_, 0);
v_isSharedCheck_6012_ = !lean_is_exclusive(v___x_5970_);
if (v_isSharedCheck_6012_ == 0)
{
v___x_5974_ = v___x_5970_;
v_isShared_5975_ = v_isSharedCheck_6012_;
goto v_resetjp_5973_;
}
else
{
lean_inc(v_res_5971_);
lean_inc(v_pos_5972_);
lean_dec(v___x_5970_);
v___x_5974_ = lean_box(0);
v_isShared_5975_ = v_isSharedCheck_6012_;
goto v_resetjp_5973_;
}
v_resetjp_5973_:
{
lean_object* v_fst_5976_; lean_object* v_snd_5977_; lean_object* v___x_5979_; uint8_t v_isShared_5980_; uint8_t v_isSharedCheck_6011_; 
v_fst_5976_ = lean_ctor_get(v_res_5971_, 0);
v_snd_5977_ = lean_ctor_get(v_res_5971_, 1);
v_isSharedCheck_6011_ = !lean_is_exclusive(v_res_5971_);
if (v_isSharedCheck_6011_ == 0)
{
v___x_5979_ = v_res_5971_;
v_isShared_5980_ = v_isSharedCheck_6011_;
goto v_resetjp_5978_;
}
else
{
lean_inc(v_snd_5977_);
lean_inc(v_fst_5976_);
lean_dec(v_res_5971_);
v___x_5979_ = lean_box(0);
v_isShared_5980_ = v_isSharedCheck_6011_;
goto v_resetjp_5978_;
}
v_resetjp_5978_:
{
lean_object* v___x_5981_; uint8_t v___x_5982_; 
v___x_5981_ = lean_unsigned_to_nat(0u);
v___x_5982_ = lean_nat_dec_eq(v_fst_5976_, v___x_5981_);
if (v___x_5982_ == 0)
{
lean_object* v___x_5983_; 
lean_del_object(v___x_5974_);
v___x_5983_ = l_Std_Internal_Parsec_ByteArray_take(v_fst_5976_, v_pos_5972_);
if (lean_ptr_tag(v___x_5983_) == 0)
{
lean_object* v_pos_5984_; lean_object* v_res_5985_; lean_object* v___x_5987_; uint8_t v_isShared_5988_; uint8_t v_isSharedCheck_5997_; 
v_pos_5984_ = lean_ctor_get(v___x_5983_, 0);
v_res_5985_ = lean_ctor_get(v___x_5983_, 1);
v_isSharedCheck_5997_ = !lean_is_exclusive(v___x_5983_);
if (v_isSharedCheck_5997_ == 0)
{
v___x_5987_ = v___x_5983_;
v_isShared_5988_ = v_isSharedCheck_5997_;
goto v_resetjp_5986_;
}
else
{
lean_inc(v_res_5985_);
lean_inc(v_pos_5984_);
lean_dec(v___x_5983_);
v___x_5987_ = lean_box(0);
v_isShared_5988_ = v_isSharedCheck_5997_;
goto v_resetjp_5986_;
}
v_resetjp_5986_:
{
lean_object* v___x_5990_; 
if (v_isShared_5980_ == 0)
{
lean_ctor_set(v___x_5979_, 1, v_res_5985_);
lean_ctor_set(v___x_5979_, 0, v_snd_5977_);
v___x_5990_ = v___x_5979_;
goto v_reusejp_5989_;
}
else
{
lean_object* v_reuseFailAlloc_5996_; 
v_reuseFailAlloc_5996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5996_, 0, v_snd_5977_);
lean_ctor_set(v_reuseFailAlloc_5996_, 1, v_res_5985_);
v___x_5990_ = v_reuseFailAlloc_5996_;
goto v_reusejp_5989_;
}
v_reusejp_5989_:
{
lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5994_; 
v___x_5991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5991_, 0, v_fst_5976_);
lean_ctor_set(v___x_5991_, 1, v___x_5990_);
v___x_5992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5992_, 0, v___x_5991_);
if (v_isShared_5988_ == 0)
{
lean_ctor_set(v___x_5987_, 1, v___x_5992_);
v___x_5994_ = v___x_5987_;
goto v_reusejp_5993_;
}
else
{
lean_object* v_reuseFailAlloc_5995_; 
v_reuseFailAlloc_5995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5995_, 0, v_pos_5984_);
lean_ctor_set(v_reuseFailAlloc_5995_, 1, v___x_5992_);
v___x_5994_ = v_reuseFailAlloc_5995_;
goto v_reusejp_5993_;
}
v_reusejp_5993_:
{
return v___x_5994_;
}
}
}
}
else
{
lean_object* v_pos_5998_; lean_object* v_err_5999_; lean_object* v___x_6001_; uint8_t v_isShared_6002_; uint8_t v_isSharedCheck_6006_; 
lean_del_object(v___x_5979_);
lean_dec(v_snd_5977_);
lean_dec(v_fst_5976_);
v_pos_5998_ = lean_ctor_get(v___x_5983_, 0);
v_err_5999_ = lean_ctor_get(v___x_5983_, 1);
v_isSharedCheck_6006_ = !lean_is_exclusive(v___x_5983_);
if (v_isSharedCheck_6006_ == 0)
{
v___x_6001_ = v___x_5983_;
v_isShared_6002_ = v_isSharedCheck_6006_;
goto v_resetjp_6000_;
}
else
{
lean_inc(v_err_5999_);
lean_inc(v_pos_5998_);
lean_dec(v___x_5983_);
v___x_6001_ = lean_box(0);
v_isShared_6002_ = v_isSharedCheck_6006_;
goto v_resetjp_6000_;
}
v_resetjp_6000_:
{
lean_object* v___x_6004_; 
if (v_isShared_6002_ == 0)
{
v___x_6004_ = v___x_6001_;
goto v_reusejp_6003_;
}
else
{
lean_object* v_reuseFailAlloc_6005_; 
v_reuseFailAlloc_6005_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6005_, 0, v_pos_5998_);
lean_ctor_set(v_reuseFailAlloc_6005_, 1, v_err_5999_);
v___x_6004_ = v_reuseFailAlloc_6005_;
goto v_reusejp_6003_;
}
v_reusejp_6003_:
{
return v___x_6004_;
}
}
}
}
else
{
lean_object* v___x_6007_; lean_object* v___x_6009_; 
lean_del_object(v___x_5979_);
lean_dec(v_snd_5977_);
lean_dec(v_fst_5976_);
v___x_6007_ = lean_box(0);
if (v_isShared_5975_ == 0)
{
lean_ctor_set(v___x_5974_, 1, v___x_6007_);
v___x_6009_ = v___x_5974_;
goto v_reusejp_6008_;
}
else
{
lean_object* v_reuseFailAlloc_6010_; 
v_reuseFailAlloc_6010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6010_, 0, v_pos_5972_);
lean_ctor_set(v_reuseFailAlloc_6010_, 1, v___x_6007_);
v___x_6009_ = v_reuseFailAlloc_6010_;
goto v_reusejp_6008_;
}
v_reusejp_6008_:
{
return v___x_6009_;
}
}
}
}
}
else
{
lean_object* v_pos_6013_; lean_object* v_err_6014_; lean_object* v___x_6016_; uint8_t v_isShared_6017_; uint8_t v_isSharedCheck_6021_; 
v_pos_6013_ = lean_ctor_get(v___x_5970_, 0);
v_err_6014_ = lean_ctor_get(v___x_5970_, 1);
v_isSharedCheck_6021_ = !lean_is_exclusive(v___x_5970_);
if (v_isSharedCheck_6021_ == 0)
{
v___x_6016_ = v___x_5970_;
v_isShared_6017_ = v_isSharedCheck_6021_;
goto v_resetjp_6015_;
}
else
{
lean_inc(v_err_6014_);
lean_inc(v_pos_6013_);
lean_dec(v___x_5970_);
v___x_6016_ = lean_box(0);
v_isShared_6017_ = v_isSharedCheck_6021_;
goto v_resetjp_6015_;
}
v_resetjp_6015_:
{
lean_object* v___x_6019_; 
if (v_isShared_6017_ == 0)
{
v___x_6019_ = v___x_6016_;
goto v_reusejp_6018_;
}
else
{
lean_object* v_reuseFailAlloc_6020_; 
v_reuseFailAlloc_6020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6020_, 0, v_pos_6013_);
lean_ctor_set(v_reuseFailAlloc_6020_, 1, v_err_6014_);
v___x_6019_ = v_reuseFailAlloc_6020_;
goto v_reusejp_6018_;
}
v_reusejp_6018_:
{
return v___x_6019_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object* v_size_6022_, lean_object* v_it_6023_){
_start:
{
lean_object* v___x_6024_; lean_object* v___x_6025_; uint8_t v___x_6026_; 
v___x_6024_ = l_ByteArray_Iterator_remainingBytes(v_it_6023_);
v___x_6025_ = lean_unsigned_to_nat(0u);
v___x_6026_ = lean_nat_dec_eq(v___x_6024_, v___x_6025_);
if (v___x_6026_ == 0)
{
uint8_t v___x_6027_; 
v___x_6027_ = lean_nat_dec_lt(v___x_6024_, v_size_6022_);
if (v___x_6027_ == 0)
{
lean_object* v_array_6028_; lean_object* v_idx_6029_; lean_object* v___x_6031_; uint8_t v_isShared_6032_; uint8_t v_isSharedCheck_6048_; 
lean_dec(v___x_6024_);
v_array_6028_ = lean_ctor_get(v_it_6023_, 0);
v_idx_6029_ = lean_ctor_get(v_it_6023_, 1);
v_isSharedCheck_6048_ = !lean_is_exclusive(v_it_6023_);
if (v_isSharedCheck_6048_ == 0)
{
v___x_6031_ = v_it_6023_;
v_isShared_6032_ = v_isSharedCheck_6048_;
goto v_resetjp_6030_;
}
else
{
lean_inc(v_idx_6029_);
lean_inc(v_array_6028_);
lean_dec(v_it_6023_);
v___x_6031_ = lean_box(0);
v_isShared_6032_ = v_isSharedCheck_6048_;
goto v_resetjp_6030_;
}
v_resetjp_6030_:
{
lean_object* v___x_6033_; lean_object* v___x_6035_; 
v___x_6033_ = lean_nat_add(v_idx_6029_, v_size_6022_);
lean_inc(v___x_6033_);
lean_inc_ref(v_array_6028_);
if (v_isShared_6032_ == 0)
{
lean_ctor_set(v___x_6031_, 1, v___x_6033_);
v___x_6035_ = v___x_6031_;
goto v_reusejp_6034_;
}
else
{
lean_object* v_reuseFailAlloc_6047_; 
v_reuseFailAlloc_6047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6047_, 0, v_array_6028_);
lean_ctor_set(v_reuseFailAlloc_6047_, 1, v___x_6033_);
v___x_6035_ = v_reuseFailAlloc_6047_;
goto v_reusejp_6034_;
}
v_reusejp_6034_:
{
lean_object* v_lower_6037_; lean_object* v_upper_6038_; lean_object* v___x_6042_; lean_object* v___y_6044_; uint8_t v___x_6046_; 
v___x_6042_ = lean_byte_array_size(v_array_6028_);
v___x_6046_ = lean_nat_dec_le(v_idx_6029_, v___x_6025_);
if (v___x_6046_ == 0)
{
v___y_6044_ = v_idx_6029_;
goto v___jp_6043_;
}
else
{
lean_dec(v_idx_6029_);
v___y_6044_ = v___x_6025_;
goto v___jp_6043_;
}
v___jp_6036_:
{
lean_object* v___x_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; 
v___x_6039_ = l_ByteArray_toByteSlice(v_array_6028_, v_lower_6037_, v_upper_6038_);
v___x_6040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6040_, 0, v___x_6039_);
v___x_6041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6041_, 0, v___x_6035_);
lean_ctor_set(v___x_6041_, 1, v___x_6040_);
return v___x_6041_;
}
v___jp_6043_:
{
uint8_t v___x_6045_; 
v___x_6045_ = lean_nat_dec_le(v___x_6033_, v___x_6042_);
if (v___x_6045_ == 0)
{
lean_dec(v___x_6033_);
v_lower_6037_ = v___y_6044_;
v_upper_6038_ = v___x_6042_;
goto v___jp_6036_;
}
else
{
v_lower_6037_ = v___y_6044_;
v_upper_6038_ = v___x_6033_;
goto v___jp_6036_;
}
}
}
}
}
else
{
lean_object* v_array_6049_; lean_object* v_idx_6050_; lean_object* v___x_6052_; uint8_t v_isShared_6053_; uint8_t v_isSharedCheck_6070_; 
v_array_6049_ = lean_ctor_get(v_it_6023_, 0);
v_idx_6050_ = lean_ctor_get(v_it_6023_, 1);
v_isSharedCheck_6070_ = !lean_is_exclusive(v_it_6023_);
if (v_isSharedCheck_6070_ == 0)
{
v___x_6052_ = v_it_6023_;
v_isShared_6053_ = v_isSharedCheck_6070_;
goto v_resetjp_6051_;
}
else
{
lean_inc(v_idx_6050_);
lean_inc(v_array_6049_);
lean_dec(v_it_6023_);
v___x_6052_ = lean_box(0);
v_isShared_6053_ = v_isSharedCheck_6070_;
goto v_resetjp_6051_;
}
v_resetjp_6051_:
{
lean_object* v___x_6054_; lean_object* v___x_6056_; 
v___x_6054_ = lean_nat_add(v_idx_6050_, v___x_6024_);
lean_inc(v___x_6054_);
lean_inc_ref(v_array_6049_);
if (v_isShared_6053_ == 0)
{
lean_ctor_set(v___x_6052_, 1, v___x_6054_);
v___x_6056_ = v___x_6052_;
goto v_reusejp_6055_;
}
else
{
lean_object* v_reuseFailAlloc_6069_; 
v_reuseFailAlloc_6069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6069_, 0, v_array_6049_);
lean_ctor_set(v_reuseFailAlloc_6069_, 1, v___x_6054_);
v___x_6056_ = v_reuseFailAlloc_6069_;
goto v_reusejp_6055_;
}
v_reusejp_6055_:
{
lean_object* v_lower_6058_; lean_object* v_upper_6059_; lean_object* v___x_6064_; lean_object* v___y_6066_; uint8_t v___x_6068_; 
v___x_6064_ = lean_byte_array_size(v_array_6049_);
v___x_6068_ = lean_nat_dec_le(v_idx_6050_, v___x_6025_);
if (v___x_6068_ == 0)
{
v___y_6066_ = v_idx_6050_;
goto v___jp_6065_;
}
else
{
lean_dec(v_idx_6050_);
v___y_6066_ = v___x_6025_;
goto v___jp_6065_;
}
v___jp_6057_:
{
lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; 
v___x_6060_ = l_ByteArray_toByteSlice(v_array_6049_, v_lower_6058_, v_upper_6059_);
v___x_6061_ = lean_nat_sub(v_size_6022_, v___x_6024_);
lean_dec(v___x_6024_);
v___x_6062_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6060_);
lean_ctor_set(v___x_6062_, 1, v___x_6061_);
v___x_6063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6063_, 0, v___x_6056_);
lean_ctor_set(v___x_6063_, 1, v___x_6062_);
return v___x_6063_;
}
v___jp_6065_:
{
uint8_t v___x_6067_; 
v___x_6067_ = lean_nat_dec_le(v___x_6054_, v___x_6064_);
if (v___x_6067_ == 0)
{
lean_dec(v___x_6054_);
v_lower_6058_ = v___y_6066_;
v_upper_6059_ = v___x_6064_;
goto v___jp_6057_;
}
else
{
v_lower_6058_ = v___y_6066_;
v_upper_6059_ = v___x_6054_;
goto v___jp_6057_;
}
}
}
}
}
}
else
{
lean_object* v___x_6071_; lean_object* v___x_6072_; 
lean_dec(v___x_6024_);
v___x_6071_ = lean_box(0);
v___x_6072_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6072_, 0, v_it_6023_);
lean_ctor_set(v___x_6072_, 1, v___x_6071_);
return v___x_6072_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object* v_size_6073_, lean_object* v_it_6074_){
_start:
{
lean_object* v_res_6075_; 
v_res_6075_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6073_, v_it_6074_);
lean_dec(v_size_6073_);
return v_res_6075_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object* v_size_6076_, lean_object* v_a_6077_){
_start:
{
lean_object* v___x_6078_; 
v___x_6078_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6076_, v_a_6077_);
if (lean_ptr_tag(v___x_6078_) == 0)
{
lean_object* v_res_6079_; 
v_res_6079_ = lean_ctor_get(v___x_6078_, 1);
if (lean_obj_tag(v_res_6079_) == 0)
{
lean_object* v_pos_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; 
lean_inc_ref(v_res_6079_);
v_pos_6080_ = lean_ctor_get(v___x_6078_, 0);
lean_inc(v_pos_6080_);
lean_dec_ref_known(v___x_6078_, 2);
v___x_6081_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6082_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6081_, v_pos_6080_);
if (lean_ptr_tag(v___x_6082_) == 0)
{
lean_object* v_pos_6083_; lean_object* v___x_6085_; uint8_t v_isShared_6086_; uint8_t v_isSharedCheck_6090_; 
v_pos_6083_ = lean_ctor_get(v___x_6082_, 0);
v_isSharedCheck_6090_ = !lean_is_exclusive(v___x_6082_);
if (v_isSharedCheck_6090_ == 0)
{
lean_object* v_unused_6091_; 
v_unused_6091_ = lean_ctor_get(v___x_6082_, 1);
lean_dec(v_unused_6091_);
v___x_6085_ = v___x_6082_;
v_isShared_6086_ = v_isSharedCheck_6090_;
goto v_resetjp_6084_;
}
else
{
lean_inc(v_pos_6083_);
lean_dec(v___x_6082_);
v___x_6085_ = lean_box(0);
v_isShared_6086_ = v_isSharedCheck_6090_;
goto v_resetjp_6084_;
}
v_resetjp_6084_:
{
lean_object* v___x_6088_; 
if (v_isShared_6086_ == 0)
{
lean_ctor_set(v___x_6085_, 1, v_res_6079_);
v___x_6088_ = v___x_6085_;
goto v_reusejp_6087_;
}
else
{
lean_object* v_reuseFailAlloc_6089_; 
v_reuseFailAlloc_6089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6089_, 0, v_pos_6083_);
lean_ctor_set(v_reuseFailAlloc_6089_, 1, v_res_6079_);
v___x_6088_ = v_reuseFailAlloc_6089_;
goto v_reusejp_6087_;
}
v_reusejp_6087_:
{
return v___x_6088_;
}
}
}
else
{
lean_object* v_pos_6092_; lean_object* v_err_6093_; lean_object* v___x_6095_; uint8_t v_isShared_6096_; uint8_t v_isSharedCheck_6100_; 
lean_dec_ref_known(v_res_6079_, 1);
v_pos_6092_ = lean_ctor_get(v___x_6082_, 0);
v_err_6093_ = lean_ctor_get(v___x_6082_, 1);
v_isSharedCheck_6100_ = !lean_is_exclusive(v___x_6082_);
if (v_isSharedCheck_6100_ == 0)
{
v___x_6095_ = v___x_6082_;
v_isShared_6096_ = v_isSharedCheck_6100_;
goto v_resetjp_6094_;
}
else
{
lean_inc(v_err_6093_);
lean_inc(v_pos_6092_);
lean_dec(v___x_6082_);
v___x_6095_ = lean_box(0);
v_isShared_6096_ = v_isSharedCheck_6100_;
goto v_resetjp_6094_;
}
v_resetjp_6094_:
{
lean_object* v___x_6098_; 
if (v_isShared_6096_ == 0)
{
v___x_6098_ = v___x_6095_;
goto v_reusejp_6097_;
}
else
{
lean_object* v_reuseFailAlloc_6099_; 
v_reuseFailAlloc_6099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6099_, 0, v_pos_6092_);
lean_ctor_set(v_reuseFailAlloc_6099_, 1, v_err_6093_);
v___x_6098_ = v_reuseFailAlloc_6099_;
goto v_reusejp_6097_;
}
v_reusejp_6097_:
{
return v___x_6098_;
}
}
}
}
else
{
return v___x_6078_;
}
}
else
{
return v___x_6078_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object* v_size_6101_, lean_object* v_a_6102_){
_start:
{
lean_object* v_res_6103_; 
v_res_6103_ = l_Std_Http_Protocol_H1_parseChunkSizedData(v_size_6101_, v_a_6102_);
lean_dec(v_size_6101_);
return v_res_6103_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object* v_s_6104_, lean_object* v_p_6105_){
_start:
{
lean_object* v___y_6107_; lean_object* v___y_6108_; uint32_t v___y_6112_; lean_object* v___x_6124_; uint8_t v_decide_6125_; 
v___x_6124_ = lean_string_utf8_byte_size(v_s_6104_);
v_decide_6125_ = lean_nat_dec_eq(v_p_6105_, v___x_6124_);
if (v_decide_6125_ == 0)
{
uint32_t v___x_6126_; uint32_t v___x_6127_; uint8_t v___x_6128_; 
v___x_6126_ = lean_string_utf8_get_fast(v_s_6104_, v_p_6105_);
v___x_6127_ = 65;
v___x_6128_ = lean_uint32_dec_le(v___x_6127_, v___x_6126_);
if (v___x_6128_ == 0)
{
v___y_6112_ = v___x_6126_;
goto v___jp_6111_;
}
else
{
uint32_t v___x_6129_; uint8_t v___x_6130_; 
v___x_6129_ = 90;
v___x_6130_ = lean_uint32_dec_le(v___x_6126_, v___x_6129_);
if (v___x_6130_ == 0)
{
v___y_6112_ = v___x_6126_;
goto v___jp_6111_;
}
else
{
uint32_t v___x_6131_; uint32_t v___x_6132_; 
v___x_6131_ = 32;
v___x_6132_ = lean_uint32_add(v___x_6126_, v___x_6131_);
v___y_6112_ = v___x_6132_;
goto v___jp_6111_;
}
}
}
else
{
lean_dec(v_p_6105_);
return v_s_6104_;
}
v___jp_6106_:
{
lean_object* v___x_6109_; 
v___x_6109_ = lean_nat_add(v_p_6105_, v___y_6108_);
lean_dec(v_p_6105_);
v_s_6104_ = v___y_6107_;
v_p_6105_ = v___x_6109_;
goto _start;
}
v___jp_6111_:
{
lean_object* v___x_6113_; uint32_t v___x_6114_; uint8_t v___x_6115_; 
lean_inc(v_p_6105_);
v___x_6113_ = lean_string_utf8_set(v_s_6104_, v_p_6105_, v___y_6112_);
v___x_6114_ = 127;
v___x_6115_ = lean_uint32_dec_le(v___y_6112_, v___x_6114_);
if (v___x_6115_ == 0)
{
uint32_t v___x_6116_; uint8_t v___x_6117_; 
v___x_6116_ = 2047;
v___x_6117_ = lean_uint32_dec_le(v___y_6112_, v___x_6116_);
if (v___x_6117_ == 0)
{
uint32_t v___x_6118_; uint8_t v___x_6119_; 
v___x_6118_ = 65535;
v___x_6119_ = lean_uint32_dec_le(v___y_6112_, v___x_6118_);
if (v___x_6119_ == 0)
{
lean_object* v___x_6120_; 
v___x_6120_ = lean_unsigned_to_nat(4u);
v___y_6107_ = v___x_6113_;
v___y_6108_ = v___x_6120_;
goto v___jp_6106_;
}
else
{
lean_object* v___x_6121_; 
v___x_6121_ = lean_unsigned_to_nat(3u);
v___y_6107_ = v___x_6113_;
v___y_6108_ = v___x_6121_;
goto v___jp_6106_;
}
}
else
{
lean_object* v___x_6122_; 
v___x_6122_ = lean_unsigned_to_nat(2u);
v___y_6107_ = v___x_6113_;
v___y_6108_ = v___x_6122_;
goto v___jp_6106_;
}
}
else
{
lean_object* v___x_6123_; 
v___x_6123_ = lean_unsigned_to_nat(1u);
v___y_6107_ = v___x_6113_;
v___y_6108_ = v___x_6123_;
goto v___jp_6106_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(lean_object* v_name_6137_){
_start:
{
lean_object* v___x_6138_; lean_object* v_n_6139_; lean_object* v___x_6140_; uint8_t v___x_6141_; 
v___x_6138_ = lean_unsigned_to_nat(0u);
v_n_6139_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6137_, v___x_6138_);
v___x_6140_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0));
v___x_6141_ = lean_string_dec_eq(v_n_6139_, v___x_6140_);
if (v___x_6141_ == 0)
{
lean_object* v___x_6142_; uint8_t v___x_6143_; 
v___x_6142_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1));
v___x_6143_ = lean_string_dec_eq(v_n_6139_, v___x_6142_);
if (v___x_6143_ == 0)
{
lean_object* v___x_6144_; uint8_t v___x_6145_; 
v___x_6144_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2));
v___x_6145_ = lean_string_dec_eq(v_n_6139_, v___x_6144_);
if (v___x_6145_ == 0)
{
lean_object* v___x_6146_; uint8_t v___x_6147_; 
v___x_6146_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3));
v___x_6147_ = lean_string_dec_eq(v_n_6139_, v___x_6146_);
if (v___x_6147_ == 0)
{
lean_object* v___x_6148_; uint8_t v___x_6149_; 
v___x_6148_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_6149_ = lean_string_dec_eq(v_n_6139_, v___x_6148_);
if (v___x_6149_ == 0)
{
lean_object* v___x_6150_; uint8_t v___x_6151_; 
v___x_6150_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_6151_ = lean_string_dec_eq(v_n_6139_, v___x_6150_);
if (v___x_6151_ == 0)
{
lean_object* v___x_6152_; uint8_t v___x_6153_; 
v___x_6152_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_6153_ = lean_string_dec_eq(v_n_6139_, v___x_6152_);
lean_dec_ref(v_n_6139_);
return v___x_6153_;
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6151_;
}
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6149_;
}
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6147_;
}
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6145_;
}
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6143_;
}
}
else
{
lean_dec_ref(v_n_6139_);
return v___x_6141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object* v_name_6154_){
_start:
{
uint8_t v_res_6155_; lean_object* v_r_6156_; 
v_res_6155_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6154_);
v_r_6156_ = lean_box(v_res_6155_);
return v_r_6156_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object* v_name_6161_){
_start:
{
lean_object* v___x_6162_; lean_object* v_n_6163_; uint8_t v___x_6164_; 
v___x_6162_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_name_6161_);
v_n_6163_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6161_, v___x_6162_);
v___x_6164_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6161_);
if (v___x_6164_ == 0)
{
lean_object* v___x_6165_; uint8_t v___x_6166_; 
v___x_6165_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0));
v___x_6166_ = lean_string_dec_eq(v_n_6163_, v___x_6165_);
if (v___x_6166_ == 0)
{
lean_object* v___x_6167_; uint8_t v___x_6168_; 
v___x_6167_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1));
v___x_6168_ = lean_string_dec_eq(v_n_6163_, v___x_6167_);
if (v___x_6168_ == 0)
{
lean_object* v___x_6169_; uint8_t v___x_6170_; 
v___x_6169_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2));
v___x_6170_ = lean_string_dec_eq(v_n_6163_, v___x_6169_);
if (v___x_6170_ == 0)
{
lean_object* v___x_6171_; uint8_t v___x_6172_; 
v___x_6171_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_6172_ = lean_string_dec_eq(v_n_6163_, v___x_6171_);
if (v___x_6172_ == 0)
{
lean_object* v___x_6173_; uint8_t v___x_6174_; 
v___x_6173_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3));
v___x_6174_ = lean_string_dec_eq(v_n_6163_, v___x_6173_);
lean_dec_ref(v_n_6163_);
return v___x_6174_;
}
else
{
lean_dec_ref(v_n_6163_);
return v___x_6172_;
}
}
else
{
lean_dec_ref(v_n_6163_);
return v___x_6170_;
}
}
else
{
lean_dec_ref(v_n_6163_);
return v___x_6168_;
}
}
else
{
lean_dec_ref(v_n_6163_);
return v___x_6166_;
}
}
else
{
lean_dec_ref(v_n_6163_);
return v___x_6164_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object* v_name_6175_){
_start:
{
uint8_t v_res_6176_; lean_object* v_r_6177_; 
v_res_6176_ = l_Std_Http_Protocol_H1_isForbiddenTrailerField(v_name_6175_);
v_r_6177_ = lean_box(v_res_6176_);
return v_r_6177_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object* v_limits_6179_, uint8_t v_strict_6180_, lean_object* v_a_6181_){
_start:
{
lean_object* v___x_6182_; 
v___x_6182_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_6179_, v_a_6181_);
if (lean_ptr_tag(v___x_6182_) == 0)
{
lean_object* v_res_6183_; 
v_res_6183_ = lean_ctor_get(v___x_6182_, 1);
lean_inc(v_res_6183_);
if (lean_obj_tag(v_res_6183_) == 1)
{
lean_object* v_val_6184_; lean_object* v___x_6186_; uint8_t v_isShared_6187_; uint8_t v_isSharedCheck_6205_; 
v_val_6184_ = lean_ctor_get(v_res_6183_, 0);
v_isSharedCheck_6205_ = !lean_is_exclusive(v_res_6183_);
if (v_isSharedCheck_6205_ == 0)
{
v___x_6186_ = v_res_6183_;
v_isShared_6187_ = v_isSharedCheck_6205_;
goto v_resetjp_6185_;
}
else
{
lean_inc(v_val_6184_);
lean_dec(v_res_6183_);
v___x_6186_ = lean_box(0);
v_isShared_6187_ = v_isSharedCheck_6205_;
goto v_resetjp_6185_;
}
v_resetjp_6185_:
{
if (v_strict_6180_ == 0)
{
lean_del_object(v___x_6186_);
lean_dec(v_val_6184_);
return v___x_6182_;
}
else
{
lean_object* v_pos_6188_; lean_object* v_fst_6189_; uint8_t v___x_6190_; 
v_pos_6188_ = lean_ctor_get(v___x_6182_, 0);
v_fst_6189_ = lean_ctor_get(v_val_6184_, 0);
lean_inc_n(v_fst_6189_, 2);
lean_dec(v_val_6184_);
v___x_6190_ = l_Std_Http_Protocol_H1_isForbiddenTrailerField(v_fst_6189_);
if (v___x_6190_ == 0)
{
lean_dec(v_fst_6189_);
lean_del_object(v___x_6186_);
return v___x_6182_;
}
else
{
lean_object* v___x_6192_; uint8_t v_isShared_6193_; uint8_t v_isSharedCheck_6202_; 
lean_inc(v_pos_6188_);
v_isSharedCheck_6202_ = !lean_is_exclusive(v___x_6182_);
if (v_isSharedCheck_6202_ == 0)
{
lean_object* v_unused_6203_; lean_object* v_unused_6204_; 
v_unused_6203_ = lean_ctor_get(v___x_6182_, 1);
lean_dec(v_unused_6203_);
v_unused_6204_ = lean_ctor_get(v___x_6182_, 0);
lean_dec(v_unused_6204_);
v___x_6192_ = v___x_6182_;
v_isShared_6193_ = v_isSharedCheck_6202_;
goto v_resetjp_6191_;
}
else
{
lean_dec(v___x_6182_);
v___x_6192_ = lean_box(0);
v_isShared_6193_ = v_isSharedCheck_6202_;
goto v_resetjp_6191_;
}
v_resetjp_6191_:
{
lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6197_; 
v___x_6194_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0));
v___x_6195_ = lean_string_append(v___x_6194_, v_fst_6189_);
lean_dec(v_fst_6189_);
if (v_isShared_6187_ == 0)
{
lean_ctor_set(v___x_6186_, 0, v___x_6195_);
v___x_6197_ = v___x_6186_;
goto v_reusejp_6196_;
}
else
{
lean_object* v_reuseFailAlloc_6201_; 
v_reuseFailAlloc_6201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6201_, 0, v___x_6195_);
v___x_6197_ = v_reuseFailAlloc_6201_;
goto v_reusejp_6196_;
}
v_reusejp_6196_:
{
lean_object* v___x_6199_; 
if (v_isShared_6193_ == 0)
{
lean_ctor_set_tag(v___x_6192_, 1);
lean_ctor_set(v___x_6192_, 1, v___x_6197_);
v___x_6199_ = v___x_6192_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6200_; 
v_reuseFailAlloc_6200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6200_, 0, v_pos_6188_);
lean_ctor_set(v_reuseFailAlloc_6200_, 1, v___x_6197_);
v___x_6199_ = v_reuseFailAlloc_6200_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
return v___x_6199_;
}
}
}
}
}
}
}
else
{
lean_dec(v_res_6183_);
return v___x_6182_;
}
}
else
{
return v___x_6182_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object* v_limits_6206_, lean_object* v_strict_6207_, lean_object* v_a_6208_){
_start:
{
uint8_t v_strict_boxed_6209_; lean_object* v_res_6210_; 
v_strict_boxed_6209_ = lean_unbox(v_strict_6207_);
v_res_6210_ = l_Std_Http_Protocol_H1_parseTrailerHeader(v_limits_6206_, v_strict_boxed_6209_, v_a_6208_);
lean_dec_ref(v_limits_6206_);
return v_res_6210_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object* v_limits_6211_, lean_object* v_a_6212_){
_start:
{
lean_object* v_maxTrailerHeaders_6213_; uint8_t v___x_6214_; lean_object* v___x_6215_; lean_object* v___x_6216_; lean_object* v___x_6217_; 
v_maxTrailerHeaders_6213_ = lean_ctor_get(v_limits_6211_, 20);
lean_inc(v_maxTrailerHeaders_6213_);
v___x_6214_ = 1;
v___x_6215_ = lean_box(v___x_6214_);
v___x_6216_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseTrailerHeader___boxed), 3, 2);
lean_closure_set(v___x_6216_, 0, v_limits_6211_);
lean_closure_set(v___x_6216_, 1, v___x_6215_);
v___x_6217_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___x_6216_, v_maxTrailerHeaders_6213_, v_a_6212_);
lean_dec(v_maxTrailerHeaders_6213_);
if (lean_ptr_tag(v___x_6217_) == 0)
{
lean_object* v_pos_6218_; lean_object* v_res_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; 
v_pos_6218_ = lean_ctor_get(v___x_6217_, 0);
lean_inc(v_pos_6218_);
v_res_6219_ = lean_ctor_get(v___x_6217_, 1);
lean_inc(v_res_6219_);
lean_dec_ref_known(v___x_6217_, 2);
v___x_6220_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6221_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6220_, v_pos_6218_);
if (lean_ptr_tag(v___x_6221_) == 0)
{
lean_object* v_pos_6222_; lean_object* v___x_6224_; uint8_t v_isShared_6225_; uint8_t v_isSharedCheck_6229_; 
v_pos_6222_ = lean_ctor_get(v___x_6221_, 0);
v_isSharedCheck_6229_ = !lean_is_exclusive(v___x_6221_);
if (v_isSharedCheck_6229_ == 0)
{
lean_object* v_unused_6230_; 
v_unused_6230_ = lean_ctor_get(v___x_6221_, 1);
lean_dec(v_unused_6230_);
v___x_6224_ = v___x_6221_;
v_isShared_6225_ = v_isSharedCheck_6229_;
goto v_resetjp_6223_;
}
else
{
lean_inc(v_pos_6222_);
lean_dec(v___x_6221_);
v___x_6224_ = lean_box(0);
v_isShared_6225_ = v_isSharedCheck_6229_;
goto v_resetjp_6223_;
}
v_resetjp_6223_:
{
lean_object* v___x_6227_; 
if (v_isShared_6225_ == 0)
{
lean_ctor_set(v___x_6224_, 1, v_res_6219_);
v___x_6227_ = v___x_6224_;
goto v_reusejp_6226_;
}
else
{
lean_object* v_reuseFailAlloc_6228_; 
v_reuseFailAlloc_6228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6228_, 0, v_pos_6222_);
lean_ctor_set(v_reuseFailAlloc_6228_, 1, v_res_6219_);
v___x_6227_ = v_reuseFailAlloc_6228_;
goto v_reusejp_6226_;
}
v_reusejp_6226_:
{
return v___x_6227_;
}
}
}
else
{
lean_object* v_pos_6231_; lean_object* v_err_6232_; lean_object* v___x_6234_; uint8_t v_isShared_6235_; uint8_t v_isSharedCheck_6239_; 
lean_dec(v_res_6219_);
v_pos_6231_ = lean_ctor_get(v___x_6221_, 0);
v_err_6232_ = lean_ctor_get(v___x_6221_, 1);
v_isSharedCheck_6239_ = !lean_is_exclusive(v___x_6221_);
if (v_isSharedCheck_6239_ == 0)
{
v___x_6234_ = v___x_6221_;
v_isShared_6235_ = v_isSharedCheck_6239_;
goto v_resetjp_6233_;
}
else
{
lean_inc(v_err_6232_);
lean_inc(v_pos_6231_);
lean_dec(v___x_6221_);
v___x_6234_ = lean_box(0);
v_isShared_6235_ = v_isSharedCheck_6239_;
goto v_resetjp_6233_;
}
v_resetjp_6233_:
{
lean_object* v___x_6237_; 
if (v_isShared_6235_ == 0)
{
v___x_6237_ = v___x_6234_;
goto v_reusejp_6236_;
}
else
{
lean_object* v_reuseFailAlloc_6238_; 
v_reuseFailAlloc_6238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6238_, 0, v_pos_6231_);
lean_ctor_set(v_reuseFailAlloc_6238_, 1, v_err_6232_);
v___x_6237_ = v_reuseFailAlloc_6238_;
goto v_reusejp_6236_;
}
v_reusejp_6236_:
{
return v___x_6237_;
}
}
}
}
else
{
return v___x_6217_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t v_c_6240_){
_start:
{
uint32_t v___x_6241_; uint32_t v___x_6249_; uint8_t v___x_6250_; 
v___x_6241_ = lean_uint8_to_uint32(v_c_6240_);
v___x_6249_ = 33;
v___x_6250_ = lean_uint32_dec_le(v___x_6249_, v___x_6241_);
if (v___x_6250_ == 0)
{
goto v___jp_6242_;
}
else
{
uint32_t v___x_6251_; uint8_t v___x_6252_; 
v___x_6251_ = 126;
v___x_6252_ = lean_uint32_dec_le(v___x_6241_, v___x_6251_);
if (v___x_6252_ == 0)
{
goto v___jp_6242_;
}
else
{
return v___x_6252_;
}
}
v___jp_6242_:
{
uint32_t v___x_6243_; uint8_t v___x_6244_; 
v___x_6243_ = 128;
v___x_6244_ = lean_uint32_dec_le(v___x_6243_, v___x_6241_);
if (v___x_6244_ == 0)
{
uint32_t v___x_6245_; uint8_t v___x_6246_; 
v___x_6245_ = 32;
v___x_6246_ = lean_uint32_dec_eq(v___x_6241_, v___x_6245_);
if (v___x_6246_ == 0)
{
uint32_t v___x_6247_; uint8_t v___x_6248_; 
v___x_6247_ = 9;
v___x_6248_ = lean_uint32_dec_eq(v___x_6241_, v___x_6247_);
return v___x_6248_;
}
else
{
return v___x_6246_;
}
}
else
{
return v___x_6244_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object* v_c_6253_){
_start:
{
uint8_t v_c_boxed_6254_; uint8_t v_res_6255_; lean_object* v_r_6256_; 
v_c_boxed_6254_ = lean_unbox(v_c_6253_);
v_res_6255_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(v_c_boxed_6254_);
v_r_6256_ = lean_box(v_res_6255_);
return v_r_6256_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t v___y_6257_){
_start:
{
uint32_t v___x_6258_; uint32_t v___x_6266_; uint8_t v___x_6267_; 
v___x_6258_ = lean_uint8_to_uint32(v___y_6257_);
v___x_6266_ = 33;
v___x_6267_ = lean_uint32_dec_le(v___x_6266_, v___x_6258_);
if (v___x_6267_ == 0)
{
goto v___jp_6259_;
}
else
{
uint32_t v___x_6268_; uint8_t v___x_6269_; 
v___x_6268_ = 126;
v___x_6269_ = lean_uint32_dec_le(v___x_6258_, v___x_6268_);
if (v___x_6269_ == 0)
{
goto v___jp_6259_;
}
else
{
return v___x_6269_;
}
}
v___jp_6259_:
{
uint32_t v___x_6260_; uint8_t v___x_6261_; 
v___x_6260_ = 128;
v___x_6261_ = lean_uint32_dec_le(v___x_6260_, v___x_6258_);
if (v___x_6261_ == 0)
{
uint32_t v___x_6262_; uint8_t v___x_6263_; 
v___x_6262_ = 32;
v___x_6263_ = lean_uint32_dec_eq(v___x_6258_, v___x_6262_);
if (v___x_6263_ == 0)
{
uint32_t v___x_6264_; uint8_t v___x_6265_; 
v___x_6264_ = 9;
v___x_6265_ = lean_uint32_dec_eq(v___x_6258_, v___x_6264_);
return v___x_6265_;
}
else
{
return v___x_6263_;
}
}
else
{
return v___x_6261_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object* v___y_6270_){
_start:
{
uint8_t v___y_373__boxed_6271_; uint8_t v_res_6272_; lean_object* v_r_6273_; 
v___y_373__boxed_6271_ = lean_unbox(v___y_6270_);
v_res_6272_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(v___y_373__boxed_6271_);
v_r_6273_ = lean_box(v_res_6272_);
return v_r_6273_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object* v_limits_6275_, lean_object* v_a_6276_){
_start:
{
lean_object* v___y_6278_; lean_object* v___y_6279_; lean_object* v_maxReasonPhraseLength_6285_; lean_object* v_array_6286_; lean_object* v_idx_6287_; lean_object* v___x_6289_; uint8_t v_isShared_6290_; uint8_t v_isSharedCheck_6349_; 
v_maxReasonPhraseLength_6285_ = lean_ctor_get(v_limits_6275_, 19);
v_array_6286_ = lean_ctor_get(v_a_6276_, 0);
v_idx_6287_ = lean_ctor_get(v_a_6276_, 1);
v_isSharedCheck_6349_ = !lean_is_exclusive(v_a_6276_);
if (v_isSharedCheck_6349_ == 0)
{
v___x_6289_ = v_a_6276_;
v_isShared_6290_ = v_isSharedCheck_6349_;
goto v_resetjp_6288_;
}
else
{
lean_inc(v_idx_6287_);
lean_inc(v_array_6286_);
lean_dec(v_a_6276_);
v___x_6289_ = lean_box(0);
v_isShared_6290_ = v_isSharedCheck_6349_;
goto v_resetjp_6288_;
}
v___jp_6277_:
{
lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; 
v___x_6280_ = l_ByteSlice_toByteArray(v___y_6278_);
lean_dec_ref(v___y_6278_);
v___x_6281_ = lean_unsigned_to_nat(0u);
v___x_6282_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_6283_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_6280_, v___x_6281_, v___x_6282_);
lean_dec_ref(v___x_6280_);
v___x_6284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6284_, 0, v___y_6279_);
lean_ctor_set(v___x_6284_, 1, v___x_6283_);
return v___x_6284_;
}
v_resetjp_6288_:
{
lean_object* v___f_6291_; lean_object* v___y_6293_; lean_object* v_lower_6294_; lean_object* v_upper_6295_; lean_object* v___y_6316_; lean_object* v___y_6317_; lean_object* v___y_6318_; lean_object* v___y_6319_; lean_object* v___y_6322_; lean_object* v_stop_6329_; lean_object* v___y_6331_; lean_object* v___y_6339_; lean_object* v___x_6347_; uint8_t v___x_6348_; 
v___f_6291_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0));
v_stop_6329_ = lean_nat_add(v_idx_6287_, v_maxReasonPhraseLength_6285_);
v___x_6347_ = lean_byte_array_size(v_array_6286_);
v___x_6348_ = lean_nat_dec_le(v_stop_6329_, v___x_6347_);
if (v___x_6348_ == 0)
{
v___y_6339_ = v___x_6347_;
goto v___jp_6338_;
}
else
{
lean_inc(v_stop_6329_);
v___y_6339_ = v_stop_6329_;
goto v___jp_6338_;
}
v___jp_6292_:
{
lean_object* v___x_6296_; lean_object* v___x_6297_; uint8_t v___x_6298_; 
v___x_6296_ = l_ByteArray_toByteSlice(v_array_6286_, v_lower_6294_, v_upper_6295_);
v___x_6297_ = l_ByteSlice_size(v___x_6296_);
v___x_6298_ = lean_nat_dec_eq(v___x_6297_, v_maxReasonPhraseLength_6285_);
lean_dec(v___x_6297_);
if (v___x_6298_ == 0)
{
v___y_6278_ = v___x_6296_;
v___y_6279_ = v___y_6293_;
goto v___jp_6277_;
}
else
{
lean_object* v___x_6299_; lean_object* v___x_6300_; lean_object* v_snd_6301_; lean_object* v_snd_6302_; uint8_t v___x_6303_; 
v___x_6299_ = lean_unsigned_to_nat(0u);
v___x_6300_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_6291_, v___x_6299_, v___y_6293_);
v_snd_6301_ = lean_ctor_get(v___x_6300_, 1);
lean_inc(v_snd_6301_);
lean_dec_ref(v___x_6300_);
v_snd_6302_ = lean_ctor_get(v_snd_6301_, 1);
v___x_6303_ = lean_unbox(v_snd_6302_);
if (v___x_6303_ == 0)
{
lean_object* v_fst_6304_; 
v_fst_6304_ = lean_ctor_get(v_snd_6301_, 0);
lean_inc(v_fst_6304_);
lean_dec(v_snd_6301_);
v___y_6278_ = v___x_6296_;
v___y_6279_ = v_fst_6304_;
goto v___jp_6277_;
}
else
{
lean_object* v_fst_6305_; lean_object* v___x_6307_; uint8_t v_isShared_6308_; uint8_t v_isSharedCheck_6313_; 
lean_dec_ref(v___x_6296_);
v_fst_6305_ = lean_ctor_get(v_snd_6301_, 0);
v_isSharedCheck_6313_ = !lean_is_exclusive(v_snd_6301_);
if (v_isSharedCheck_6313_ == 0)
{
lean_object* v_unused_6314_; 
v_unused_6314_ = lean_ctor_get(v_snd_6301_, 1);
lean_dec(v_unused_6314_);
v___x_6307_ = v_snd_6301_;
v_isShared_6308_ = v_isSharedCheck_6313_;
goto v_resetjp_6306_;
}
else
{
lean_inc(v_fst_6305_);
lean_dec(v_snd_6301_);
v___x_6307_ = lean_box(0);
v_isShared_6308_ = v_isSharedCheck_6313_;
goto v_resetjp_6306_;
}
v_resetjp_6306_:
{
lean_object* v___x_6309_; lean_object* v___x_6311_; 
v___x_6309_ = lean_box(0);
if (v_isShared_6308_ == 0)
{
lean_ctor_set_tag(v___x_6307_, 1);
lean_ctor_set(v___x_6307_, 1, v___x_6309_);
v___x_6311_ = v___x_6307_;
goto v_reusejp_6310_;
}
else
{
lean_object* v_reuseFailAlloc_6312_; 
v_reuseFailAlloc_6312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6312_, 0, v_fst_6305_);
lean_ctor_set(v_reuseFailAlloc_6312_, 1, v___x_6309_);
v___x_6311_ = v_reuseFailAlloc_6312_;
goto v_reusejp_6310_;
}
v_reusejp_6310_:
{
return v___x_6311_;
}
}
}
}
}
v___jp_6315_:
{
uint8_t v___x_6320_; 
v___x_6320_ = lean_nat_dec_le(v___y_6317_, v___y_6318_);
if (v___x_6320_ == 0)
{
lean_dec(v___y_6317_);
v___y_6293_ = v___y_6316_;
v_lower_6294_ = v___y_6319_;
v_upper_6295_ = v___y_6318_;
goto v___jp_6292_;
}
else
{
lean_dec(v___y_6318_);
v___y_6293_ = v___y_6316_;
v_lower_6294_ = v___y_6319_;
v_upper_6295_ = v___y_6317_;
goto v___jp_6292_;
}
}
v___jp_6321_:
{
lean_object* v___x_6324_; 
lean_inc(v___y_6322_);
lean_inc_ref(v_array_6286_);
if (v_isShared_6290_ == 0)
{
lean_ctor_set(v___x_6289_, 1, v___y_6322_);
v___x_6324_ = v___x_6289_;
goto v_reusejp_6323_;
}
else
{
lean_object* v_reuseFailAlloc_6328_; 
v_reuseFailAlloc_6328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6328_, 0, v_array_6286_);
lean_ctor_set(v_reuseFailAlloc_6328_, 1, v___y_6322_);
v___x_6324_ = v_reuseFailAlloc_6328_;
goto v_reusejp_6323_;
}
v_reusejp_6323_:
{
lean_object* v___x_6325_; lean_object* v___x_6326_; uint8_t v___x_6327_; 
v___x_6325_ = lean_unsigned_to_nat(0u);
v___x_6326_ = lean_byte_array_size(v_array_6286_);
v___x_6327_ = lean_nat_dec_le(v_idx_6287_, v___x_6325_);
if (v___x_6327_ == 0)
{
v___y_6316_ = v___x_6324_;
v___y_6317_ = v___y_6322_;
v___y_6318_ = v___x_6326_;
v___y_6319_ = v_idx_6287_;
goto v___jp_6315_;
}
else
{
lean_dec(v_idx_6287_);
v___y_6316_ = v___x_6324_;
v___y_6317_ = v___y_6322_;
v___y_6318_ = v___x_6326_;
v___y_6319_ = v___x_6325_;
goto v___jp_6315_;
}
}
}
v___jp_6330_:
{
lean_object* v___x_6332_; uint8_t v___x_6333_; 
v___x_6332_ = lean_byte_array_size(v_array_6286_);
v___x_6333_ = lean_nat_dec_le(v___x_6332_, v___y_6331_);
if (v___x_6333_ == 0)
{
lean_dec(v_stop_6329_);
v___y_6322_ = v___y_6331_;
goto v___jp_6321_;
}
else
{
uint8_t v___x_6334_; 
v___x_6334_ = lean_nat_dec_lt(v___y_6331_, v_stop_6329_);
lean_dec(v_stop_6329_);
if (v___x_6334_ == 0)
{
v___y_6322_ = v___y_6331_;
goto v___jp_6321_;
}
else
{
lean_object* v___x_6335_; lean_object* v___x_6336_; lean_object* v___x_6337_; 
lean_del_object(v___x_6289_);
lean_dec(v_idx_6287_);
v___x_6335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6335_, 0, v_array_6286_);
lean_ctor_set(v___x_6335_, 1, v___y_6331_);
v___x_6336_ = lean_box(0);
v___x_6337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6337_, 0, v___x_6335_);
lean_ctor_set(v___x_6337_, 1, v___x_6336_);
return v___x_6337_;
}
}
}
v___jp_6338_:
{
uint8_t v___x_6340_; 
v___x_6340_ = lean_nat_dec_le(v_idx_6287_, v___y_6339_);
if (v___x_6340_ == 0)
{
lean_dec(v___y_6339_);
lean_inc(v_idx_6287_);
v___y_6331_ = v_idx_6287_;
goto v___jp_6330_;
}
else
{
lean_object* v___x_6341_; uint8_t v___x_6342_; 
v___x_6341_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_6342_ = lean_nat_dec_lt(v___y_6339_, v___x_6341_);
if (v___x_6342_ == 0)
{
lean_dec(v___y_6339_);
lean_inc(v_idx_6287_);
v___y_6331_ = v_idx_6287_;
goto v___jp_6330_;
}
else
{
size_t v___x_6343_; size_t v___x_6344_; size_t v___x_6345_; lean_object* v___x_6346_; 
v___x_6343_ = lean_usize_of_nat(v_idx_6287_);
v___x_6344_ = lean_usize_of_nat(v___y_6339_);
lean_dec(v___y_6339_);
v___x_6345_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_array_6286_, v___x_6343_, v___x_6344_);
v___x_6346_ = lean_usize_to_nat(v___x_6345_);
v___y_6331_ = v___x_6346_;
goto v___jp_6330_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object* v_limits_6350_, lean_object* v_a_6351_){
_start:
{
lean_object* v_res_6352_; 
v_res_6352_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6350_, v_a_6351_);
lean_dec_ref(v_limits_6350_);
return v_res_6352_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object* v_x_6353_){
_start:
{
if (!lean_is_scalar(v_x_6353_))
{
lean_object* v_head_6355_; lean_object* v_tail_6356_; uint32_t v___x_6362_; uint32_t v___x_6363_; uint8_t v___x_6364_; 
v_head_6355_ = lean_ctor_get(v_x_6353_, 0);
v_tail_6356_ = lean_ctor_get(v_x_6353_, 1);
v___x_6362_ = 9;
v___x_6363_ = lean_unbox_uint32(v_head_6355_);
v___x_6364_ = lean_uint32_dec_eq(v___x_6363_, v___x_6362_);
if (v___x_6364_ == 0)
{
uint32_t v___x_6365_; uint32_t v___x_6366_; uint8_t v___x_6367_; 
v___x_6365_ = 32;
v___x_6366_ = lean_unbox_uint32(v_head_6355_);
v___x_6367_ = lean_uint32_dec_eq(v___x_6366_, v___x_6365_);
if (v___x_6367_ == 0)
{
uint32_t v___x_6368_; uint32_t v___x_6369_; uint8_t v___x_6370_; 
v___x_6368_ = 33;
v___x_6369_ = lean_unbox_uint32(v_head_6355_);
v___x_6370_ = lean_uint32_dec_le(v___x_6368_, v___x_6369_);
if (v___x_6370_ == 0)
{
goto v___jp_6357_;
}
else
{
uint32_t v___x_6371_; uint32_t v___x_6372_; uint8_t v___x_6373_; 
v___x_6371_ = 126;
v___x_6372_ = lean_unbox_uint32(v_head_6355_);
v___x_6373_ = lean_uint32_dec_le(v___x_6372_, v___x_6371_);
if (v___x_6373_ == 0)
{
goto v___jp_6357_;
}
else
{
v_x_6353_ = v_tail_6356_;
goto _start;
}
}
}
else
{
v_x_6353_ = v_tail_6356_;
goto _start;
}
}
else
{
v_x_6353_ = v_tail_6356_;
goto _start;
}
v___jp_6357_:
{
uint32_t v___x_6358_; uint32_t v___x_6359_; uint8_t v___x_6360_; 
v___x_6358_ = 128;
v___x_6359_ = lean_unbox_uint32(v_head_6355_);
v___x_6360_ = lean_uint32_dec_le(v___x_6358_, v___x_6359_);
if (v___x_6360_ == 0)
{
return v___x_6360_;
}
else
{
v_x_6353_ = v_tail_6356_;
goto _start;
}
}
}
else
{
uint8_t v___x_6354_; 
v___x_6354_ = 1;
return v___x_6354_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object* v_x_6377_){
_start:
{
uint8_t v_res_6378_; lean_object* v_r_6379_; 
v_res_6378_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v_x_6377_);
lean_dec(v_x_6377_);
v_r_6379_ = lean_box(v_res_6378_);
return v_r_6379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object* v_limits_6383_, lean_object* v_a_6384_){
_start:
{
lean_object* v___y_6389_; lean_object* v___y_6393_; lean_object* v_array_6396_; lean_object* v_idx_6397_; lean_object* v___x_6398_; uint8_t v___x_6399_; 
v_array_6396_ = lean_ctor_get(v_a_6384_, 0);
v_idx_6397_ = lean_ctor_get(v_a_6384_, 1);
v___x_6398_ = lean_byte_array_size(v_array_6396_);
v___x_6399_ = lean_nat_dec_lt(v_idx_6397_, v___x_6398_);
if (v___x_6399_ == 0)
{
lean_object* v___x_6400_; lean_object* v___x_6401_; 
v___x_6400_ = lean_box(0);
v___x_6401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6401_, 0, v_a_6384_);
lean_ctor_set(v___x_6401_, 1, v___x_6400_);
return v___x_6401_;
}
else
{
uint8_t v_c_6402_; uint8_t v___x_6403_; uint8_t v___x_6404_; 
v_c_6402_ = lean_byte_array_fget(v_array_6396_, v_idx_6397_);
v___x_6403_ = 48;
v___x_6404_ = lean_uint8_dec_le(v___x_6403_, v_c_6402_);
if (v___x_6404_ == 0)
{
goto v___jp_6385_;
}
else
{
uint8_t v___x_6405_; uint8_t v___x_6406_; 
v___x_6405_ = 57;
v___x_6406_ = lean_uint8_dec_le(v_c_6402_, v___x_6405_);
if (v___x_6406_ == 0)
{
goto v___jp_6385_;
}
else
{
lean_object* v___x_6408_; uint8_t v_isShared_6409_; uint8_t v_isSharedCheck_6506_; 
lean_inc(v_idx_6397_);
lean_inc_ref(v_array_6396_);
v_isSharedCheck_6506_ = !lean_is_exclusive(v_a_6384_);
if (v_isSharedCheck_6506_ == 0)
{
lean_object* v_unused_6507_; lean_object* v_unused_6508_; 
v_unused_6507_ = lean_ctor_get(v_a_6384_, 1);
lean_dec(v_unused_6507_);
v_unused_6508_ = lean_ctor_get(v_a_6384_, 0);
lean_dec(v_unused_6508_);
v___x_6408_ = v_a_6384_;
v_isShared_6409_ = v_isSharedCheck_6506_;
goto v_resetjp_6407_;
}
else
{
lean_dec(v_a_6384_);
v___x_6408_ = lean_box(0);
v_isShared_6409_ = v_isSharedCheck_6506_;
goto v_resetjp_6407_;
}
v_resetjp_6407_:
{
lean_object* v___x_6410_; lean_object* v___x_6411_; lean_object* v_it_x27_6413_; 
v___x_6410_ = lean_unsigned_to_nat(1u);
v___x_6411_ = lean_nat_add(v_idx_6397_, v___x_6410_);
lean_dec(v_idx_6397_);
lean_inc(v___x_6411_);
lean_inc_ref(v_array_6396_);
if (v_isShared_6409_ == 0)
{
lean_ctor_set(v___x_6408_, 1, v___x_6411_);
v_it_x27_6413_ = v___x_6408_;
goto v_reusejp_6412_;
}
else
{
lean_object* v_reuseFailAlloc_6505_; 
v_reuseFailAlloc_6505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6505_, 0, v_array_6396_);
lean_ctor_set(v_reuseFailAlloc_6505_, 1, v___x_6411_);
v_it_x27_6413_ = v_reuseFailAlloc_6505_;
goto v_reusejp_6412_;
}
v_reusejp_6412_:
{
uint8_t v___x_6417_; 
v___x_6417_ = lean_nat_dec_lt(v___x_6411_, v___x_6398_);
if (v___x_6417_ == 0)
{
lean_object* v___x_6418_; lean_object* v___x_6419_; 
lean_dec(v___x_6411_);
lean_dec_ref(v_array_6396_);
v___x_6418_ = lean_box(0);
v___x_6419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6419_, 0, v_it_x27_6413_);
lean_ctor_set(v___x_6419_, 1, v___x_6418_);
return v___x_6419_;
}
else
{
uint8_t v_c_6420_; uint8_t v___x_6421_; 
v_c_6420_ = lean_byte_array_fget(v_array_6396_, v___x_6411_);
v___x_6421_ = lean_uint8_dec_le(v___x_6403_, v_c_6420_);
if (v___x_6421_ == 0)
{
lean_dec(v___x_6411_);
lean_dec_ref(v_array_6396_);
goto v___jp_6414_;
}
else
{
uint8_t v___x_6422_; 
v___x_6422_ = lean_uint8_dec_le(v_c_6420_, v___x_6405_);
if (v___x_6422_ == 0)
{
lean_dec(v___x_6411_);
lean_dec_ref(v_array_6396_);
goto v___jp_6414_;
}
else
{
lean_object* v___x_6423_; lean_object* v_it_x27_6424_; uint8_t v___x_6428_; 
lean_dec_ref(v_it_x27_6413_);
v___x_6423_ = lean_nat_add(v___x_6411_, v___x_6410_);
lean_dec(v___x_6411_);
lean_inc(v___x_6423_);
lean_inc_ref(v_array_6396_);
v_it_x27_6424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6424_, 0, v_array_6396_);
lean_ctor_set(v_it_x27_6424_, 1, v___x_6423_);
v___x_6428_ = lean_nat_dec_lt(v___x_6423_, v___x_6398_);
if (v___x_6428_ == 0)
{
lean_object* v___x_6429_; lean_object* v___x_6430_; 
lean_dec(v___x_6423_);
lean_dec_ref(v_array_6396_);
v___x_6429_ = lean_box(0);
v___x_6430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6430_, 0, v_it_x27_6424_);
lean_ctor_set(v___x_6430_, 1, v___x_6429_);
return v___x_6430_;
}
else
{
uint8_t v_c_6431_; uint8_t v___x_6432_; 
v_c_6431_ = lean_byte_array_fget(v_array_6396_, v___x_6423_);
v___x_6432_ = lean_uint8_dec_le(v___x_6403_, v_c_6431_);
if (v___x_6432_ == 0)
{
lean_dec(v___x_6423_);
lean_dec_ref(v_array_6396_);
goto v___jp_6425_;
}
else
{
uint8_t v___x_6433_; 
v___x_6433_ = lean_uint8_dec_le(v_c_6431_, v___x_6405_);
if (v___x_6433_ == 0)
{
lean_dec(v___x_6423_);
lean_dec_ref(v_array_6396_);
goto v___jp_6425_;
}
else
{
lean_object* v___x_6434_; uint32_t v___x_6435_; uint32_t v___x_6436_; lean_object* v___x_6437_; lean_object* v_it_x27_6438_; uint32_t v___x_6439_; lean_object* v___x_6440_; lean_object* v___x_6441_; lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; lean_object* v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; lean_object* v___x_6449_; lean_object* v___x_6450_; lean_object* v___x_6451_; lean_object* v___y_6453_; lean_object* v___y_6454_; lean_object* v_pos_6485_; lean_object* v_idx_6486_; lean_object* v_err_6487_; uint8_t v___x_6491_; 
lean_dec_ref_known(v_it_x27_6424_, 2);
v___x_6434_ = lean_unsigned_to_nat(48u);
v___x_6435_ = lean_uint8_to_uint32(v_c_6402_);
v___x_6436_ = lean_uint8_to_uint32(v_c_6420_);
v___x_6437_ = lean_nat_add(v___x_6423_, v___x_6410_);
lean_dec(v___x_6423_);
lean_inc(v___x_6437_);
lean_inc_ref(v_array_6396_);
v_it_x27_6438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6438_, 0, v_array_6396_);
lean_ctor_set(v_it_x27_6438_, 1, v___x_6437_);
v___x_6439_ = lean_uint8_to_uint32(v_c_6431_);
v___x_6440_ = lean_uint32_to_nat(v___x_6435_);
v___x_6441_ = lean_nat_sub(v___x_6440_, v___x_6434_);
lean_dec(v___x_6440_);
v___x_6442_ = lean_unsigned_to_nat(100u);
v___x_6443_ = lean_nat_mul(v___x_6441_, v___x_6442_);
lean_dec(v___x_6441_);
v___x_6444_ = lean_uint32_to_nat(v___x_6436_);
v___x_6445_ = lean_nat_sub(v___x_6444_, v___x_6434_);
lean_dec(v___x_6444_);
v___x_6446_ = lean_unsigned_to_nat(10u);
v___x_6447_ = lean_nat_mul(v___x_6445_, v___x_6446_);
lean_dec(v___x_6445_);
v___x_6448_ = lean_nat_add(v___x_6443_, v___x_6447_);
lean_dec(v___x_6447_);
lean_dec(v___x_6443_);
v___x_6449_ = lean_uint32_to_nat(v___x_6439_);
v___x_6450_ = lean_nat_sub(v___x_6449_, v___x_6434_);
lean_dec(v___x_6449_);
v___x_6451_ = lean_nat_add(v___x_6448_, v___x_6450_);
lean_dec(v___x_6450_);
lean_dec(v___x_6448_);
v___x_6491_ = lean_nat_dec_lt(v___x_6437_, v___x_6398_);
if (v___x_6491_ == 0)
{
lean_object* v___x_6492_; 
lean_dec_ref(v_array_6396_);
v___x_6492_ = lean_box(0);
lean_inc(v___x_6437_);
v_pos_6485_ = v_it_x27_6438_;
v_idx_6486_ = v___x_6437_;
v_err_6487_ = v___x_6492_;
goto v___jp_6484_;
}
else
{
uint8_t v___x_6493_; uint8_t v_got_6494_; uint8_t v___x_6495_; 
v___x_6493_ = 32;
v_got_6494_ = lean_byte_array_fget(v_array_6396_, v___x_6437_);
v___x_6495_ = lean_uint8_dec_eq(v_got_6494_, v___x_6493_);
if (v___x_6495_ == 0)
{
lean_object* v___x_6496_; 
lean_dec_ref(v_array_6396_);
v___x_6496_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
lean_inc(v___x_6437_);
v_pos_6485_ = v_it_x27_6438_;
v_idx_6486_ = v___x_6437_;
v_err_6487_ = v___x_6496_;
goto v___jp_6484_;
}
else
{
lean_object* v___x_6497_; lean_object* v___x_6498_; lean_object* v___x_6499_; 
lean_dec_ref_known(v_it_x27_6438_, 2);
v___x_6497_ = lean_nat_add(v___x_6437_, v___x_6410_);
v___x_6498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6498_, 0, v_array_6396_);
lean_ctor_set(v___x_6498_, 1, v___x_6497_);
v___x_6499_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6383_, v___x_6498_);
if (lean_ptr_tag(v___x_6499_) == 0)
{
lean_object* v_pos_6500_; lean_object* v_res_6501_; 
lean_dec(v___x_6437_);
v_pos_6500_ = lean_ctor_get(v___x_6499_, 0);
lean_inc(v_pos_6500_);
v_res_6501_ = lean_ctor_get(v___x_6499_, 1);
lean_inc(v_res_6501_);
lean_dec_ref_known(v___x_6499_, 2);
v___y_6453_ = v_pos_6500_;
v___y_6454_ = v_res_6501_;
goto v___jp_6452_;
}
else
{
lean_object* v_pos_6502_; lean_object* v___x_6503_; lean_object* v_idx_6504_; 
v_pos_6502_ = lean_ctor_get(v___x_6499_, 0);
lean_inc(v_pos_6502_);
lean_dec_ref_known(v___x_6499_, 2);
v___x_6503_ = lean_box(0);
v_idx_6504_ = lean_ctor_get(v_pos_6502_, 1);
lean_inc(v_idx_6504_);
v_pos_6485_ = v_pos_6502_;
v_idx_6486_ = v_idx_6504_;
v_err_6487_ = v___x_6503_;
goto v___jp_6484_;
}
}
}
v___jp_6452_:
{
lean_object* v___x_6455_; lean_object* v___x_6456_; 
v___x_6455_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6456_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6455_, v___y_6453_);
if (lean_ptr_tag(v___x_6456_) == 0)
{
lean_object* v_pos_6457_; lean_object* v___x_6459_; uint8_t v_isShared_6460_; uint8_t v_isSharedCheck_6473_; 
v_pos_6457_ = lean_ctor_get(v___x_6456_, 0);
v_isSharedCheck_6473_ = !lean_is_exclusive(v___x_6456_);
if (v_isSharedCheck_6473_ == 0)
{
lean_object* v_unused_6474_; 
v_unused_6474_ = lean_ctor_get(v___x_6456_, 1);
lean_dec(v_unused_6474_);
v___x_6459_ = v___x_6456_;
v_isShared_6460_ = v_isSharedCheck_6473_;
goto v_resetjp_6458_;
}
else
{
lean_inc(v_pos_6457_);
lean_dec(v___x_6456_);
v___x_6459_ = lean_box(0);
v_isShared_6460_ = v_isSharedCheck_6473_;
goto v_resetjp_6458_;
}
v_resetjp_6458_:
{
uint8_t v___x_6461_; 
v___x_6461_ = lean_nat_dec_lt(v___x_6451_, v___x_6442_);
if (v___x_6461_ == 0)
{
lean_object* v___x_6462_; uint8_t v___x_6463_; 
v___x_6462_ = lean_unsigned_to_nat(600u);
v___x_6463_ = lean_nat_dec_le(v___x_6462_, v___x_6451_);
if (v___x_6463_ == 0)
{
lean_object* v___x_6464_; uint8_t v___x_6465_; 
lean_inc_ref(v___y_6454_);
v___x_6464_ = l_String_toListImpl(v___y_6454_);
v___x_6465_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v___x_6464_);
lean_dec(v___x_6464_);
if (v___x_6465_ == 0)
{
lean_del_object(v___x_6459_);
lean_dec_ref(v___y_6454_);
lean_dec(v___x_6451_);
v___y_6393_ = v_pos_6457_;
goto v___jp_6392_;
}
else
{
lean_object* v___x_6466_; uint16_t v___x_6467_; lean_object* v___x_6468_; 
v___x_6466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6466_, 0, v___y_6454_);
v___x_6467_ = lean_uint16_of_nat(v___x_6451_);
lean_dec(v___x_6451_);
v___x_6468_ = l_Std_Http_Status_ofCode(v___x_6466_, v___x_6467_);
if (lean_obj_tag(v___x_6468_) == 1)
{
lean_object* v_val_6469_; lean_object* v___x_6471_; 
v_val_6469_ = lean_ctor_get(v___x_6468_, 0);
lean_inc(v_val_6469_);
lean_dec_ref_known(v___x_6468_, 1);
if (v_isShared_6460_ == 0)
{
lean_ctor_set(v___x_6459_, 1, v_val_6469_);
v___x_6471_ = v___x_6459_;
goto v_reusejp_6470_;
}
else
{
lean_object* v_reuseFailAlloc_6472_; 
v_reuseFailAlloc_6472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6472_, 0, v_pos_6457_);
lean_ctor_set(v_reuseFailAlloc_6472_, 1, v_val_6469_);
v___x_6471_ = v_reuseFailAlloc_6472_;
goto v_reusejp_6470_;
}
v_reusejp_6470_:
{
return v___x_6471_;
}
}
else
{
lean_dec(v___x_6468_);
lean_del_object(v___x_6459_);
v___y_6393_ = v_pos_6457_;
goto v___jp_6392_;
}
}
}
else
{
lean_del_object(v___x_6459_);
lean_dec_ref(v___y_6454_);
lean_dec(v___x_6451_);
v___y_6389_ = v_pos_6457_;
goto v___jp_6388_;
}
}
else
{
lean_del_object(v___x_6459_);
lean_dec_ref(v___y_6454_);
lean_dec(v___x_6451_);
v___y_6389_ = v_pos_6457_;
goto v___jp_6388_;
}
}
}
else
{
lean_object* v_pos_6475_; lean_object* v_err_6476_; lean_object* v___x_6478_; uint8_t v_isShared_6479_; uint8_t v_isSharedCheck_6483_; 
lean_dec_ref(v___y_6454_);
lean_dec(v___x_6451_);
v_pos_6475_ = lean_ctor_get(v___x_6456_, 0);
v_err_6476_ = lean_ctor_get(v___x_6456_, 1);
v_isSharedCheck_6483_ = !lean_is_exclusive(v___x_6456_);
if (v_isSharedCheck_6483_ == 0)
{
v___x_6478_ = v___x_6456_;
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
else
{
lean_inc(v_err_6476_);
lean_inc(v_pos_6475_);
lean_dec(v___x_6456_);
v___x_6478_ = lean_box(0);
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
v_resetjp_6477_:
{
lean_object* v___x_6481_; 
if (v_isShared_6479_ == 0)
{
v___x_6481_ = v___x_6478_;
goto v_reusejp_6480_;
}
else
{
lean_object* v_reuseFailAlloc_6482_; 
v_reuseFailAlloc_6482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6482_, 0, v_pos_6475_);
lean_ctor_set(v_reuseFailAlloc_6482_, 1, v_err_6476_);
v___x_6481_ = v_reuseFailAlloc_6482_;
goto v_reusejp_6480_;
}
v_reusejp_6480_:
{
return v___x_6481_;
}
}
}
}
v___jp_6484_:
{
uint8_t v___x_6488_; 
v___x_6488_ = lean_nat_dec_eq(v___x_6437_, v_idx_6486_);
lean_dec(v_idx_6486_);
lean_dec(v___x_6437_);
if (v___x_6488_ == 0)
{
lean_object* v___x_6489_; 
lean_dec(v___x_6451_);
lean_inc(v_err_6487_);
v___x_6489_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6489_, 0, v_pos_6485_);
lean_ctor_set(v___x_6489_, 1, v_err_6487_);
return v___x_6489_;
}
else
{
lean_object* v___x_6490_; 
v___x_6490_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___y_6453_ = v_pos_6485_;
v___y_6454_ = v___x_6490_;
goto v___jp_6452_;
}
}
}
}
}
v___jp_6425_:
{
lean_object* v___x_6426_; lean_object* v___x_6427_; 
v___x_6426_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6427_, 0, v_it_x27_6424_);
lean_ctor_set(v___x_6427_, 1, v___x_6426_);
return v___x_6427_;
}
}
}
}
v___jp_6414_:
{
lean_object* v___x_6415_; lean_object* v___x_6416_; 
v___x_6415_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6416_, 0, v_it_x27_6413_);
lean_ctor_set(v___x_6416_, 1, v___x_6415_);
return v___x_6416_;
}
}
}
}
}
}
v___jp_6385_:
{
lean_object* v___x_6386_; lean_object* v___x_6387_; 
v___x_6386_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6387_, 0, v_a_6384_);
lean_ctor_set(v___x_6387_, 1, v___x_6386_);
return v___x_6387_;
}
v___jp_6388_:
{
lean_object* v___x_6390_; lean_object* v___x_6391_; 
v___x_6390_ = lean_box(52);
v___x_6391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6391_, 0, v___y_6389_);
lean_ctor_set(v___x_6391_, 1, v___x_6390_);
return v___x_6391_;
}
v___jp_6392_:
{
lean_object* v___x_6394_; lean_object* v___x_6395_; 
v___x_6394_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1));
v___x_6395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6395_, 0, v___y_6393_);
lean_ctor_set(v___x_6395_, 1, v___x_6394_);
return v___x_6395_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object* v_limits_6509_, lean_object* v_a_6510_){
_start:
{
lean_object* v_res_6511_; 
v_res_6511_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6509_, v_a_6510_);
lean_dec_ref(v_limits_6509_);
return v_res_6511_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object* v_limits_6512_, lean_object* v_a_6513_){
_start:
{
lean_object* v___x_6514_; 
v___x_6514_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6513_);
if (lean_ptr_tag(v___x_6514_) == 0)
{
lean_object* v_pos_6515_; lean_object* v_res_6516_; lean_object* v___x_6518_; uint8_t v_isShared_6519_; uint8_t v_isSharedCheck_6590_; 
v_pos_6515_ = lean_ctor_get(v___x_6514_, 0);
v_res_6516_ = lean_ctor_get(v___x_6514_, 1);
v_isSharedCheck_6590_ = !lean_is_exclusive(v___x_6514_);
if (v_isSharedCheck_6590_ == 0)
{
v___x_6518_ = v___x_6514_;
v_isShared_6519_ = v_isSharedCheck_6590_;
goto v_resetjp_6517_;
}
else
{
lean_inc(v_res_6516_);
lean_inc(v_pos_6515_);
lean_dec(v___x_6514_);
v___x_6518_ = lean_box(0);
v_isShared_6519_ = v_isSharedCheck_6590_;
goto v_resetjp_6517_;
}
v_resetjp_6517_:
{
lean_object* v_array_6520_; lean_object* v_idx_6521_; lean_object* v___x_6522_; uint8_t v___x_6523_; 
v_array_6520_ = lean_ctor_get(v_pos_6515_, 0);
v_idx_6521_ = lean_ctor_get(v_pos_6515_, 1);
v___x_6522_ = lean_byte_array_size(v_array_6520_);
v___x_6523_ = lean_nat_dec_lt(v_idx_6521_, v___x_6522_);
if (v___x_6523_ == 0)
{
lean_object* v___x_6524_; lean_object* v___x_6526_; 
lean_dec(v_res_6516_);
v___x_6524_ = lean_box(0);
if (v_isShared_6519_ == 0)
{
lean_ctor_set_tag(v___x_6518_, 1);
lean_ctor_set(v___x_6518_, 1, v___x_6524_);
v___x_6526_ = v___x_6518_;
goto v_reusejp_6525_;
}
else
{
lean_object* v_reuseFailAlloc_6527_; 
v_reuseFailAlloc_6527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6527_, 0, v_pos_6515_);
lean_ctor_set(v_reuseFailAlloc_6527_, 1, v___x_6524_);
v___x_6526_ = v_reuseFailAlloc_6527_;
goto v_reusejp_6525_;
}
v_reusejp_6525_:
{
return v___x_6526_;
}
}
else
{
uint8_t v___x_6528_; uint8_t v_got_6529_; uint8_t v___x_6530_; 
v___x_6528_ = 32;
v_got_6529_ = lean_byte_array_fget(v_array_6520_, v_idx_6521_);
v___x_6530_ = lean_uint8_dec_eq(v_got_6529_, v___x_6528_);
if (v___x_6530_ == 0)
{
lean_object* v___x_6531_; lean_object* v___x_6533_; 
lean_dec(v_res_6516_);
v___x_6531_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6519_ == 0)
{
lean_ctor_set_tag(v___x_6518_, 1);
lean_ctor_set(v___x_6518_, 1, v___x_6531_);
v___x_6533_ = v___x_6518_;
goto v_reusejp_6532_;
}
else
{
lean_object* v_reuseFailAlloc_6534_; 
v_reuseFailAlloc_6534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6534_, 0, v_pos_6515_);
lean_ctor_set(v_reuseFailAlloc_6534_, 1, v___x_6531_);
v___x_6533_ = v_reuseFailAlloc_6534_;
goto v_reusejp_6532_;
}
v_reusejp_6532_:
{
return v___x_6533_;
}
}
else
{
lean_object* v___x_6536_; uint8_t v_isShared_6537_; uint8_t v_isSharedCheck_6587_; 
lean_inc(v_idx_6521_);
lean_inc_ref(v_array_6520_);
v_isSharedCheck_6587_ = !lean_is_exclusive(v_pos_6515_);
if (v_isSharedCheck_6587_ == 0)
{
lean_object* v_unused_6588_; lean_object* v_unused_6589_; 
v_unused_6588_ = lean_ctor_get(v_pos_6515_, 1);
lean_dec(v_unused_6588_);
v_unused_6589_ = lean_ctor_get(v_pos_6515_, 0);
lean_dec(v_unused_6589_);
v___x_6536_ = v_pos_6515_;
v_isShared_6537_ = v_isSharedCheck_6587_;
goto v_resetjp_6535_;
}
else
{
lean_dec(v_pos_6515_);
v___x_6536_ = lean_box(0);
v_isShared_6537_ = v_isSharedCheck_6587_;
goto v_resetjp_6535_;
}
v_resetjp_6535_:
{
lean_object* v_fst_6538_; lean_object* v_snd_6539_; lean_object* v___x_6541_; uint8_t v_isShared_6542_; uint8_t v_isSharedCheck_6586_; 
v_fst_6538_ = lean_ctor_get(v_res_6516_, 0);
v_snd_6539_ = lean_ctor_get(v_res_6516_, 1);
v_isSharedCheck_6586_ = !lean_is_exclusive(v_res_6516_);
if (v_isSharedCheck_6586_ == 0)
{
v___x_6541_ = v_res_6516_;
v_isShared_6542_ = v_isSharedCheck_6586_;
goto v_resetjp_6540_;
}
else
{
lean_inc(v_snd_6539_);
lean_inc(v_fst_6538_);
lean_dec(v_res_6516_);
v___x_6541_ = lean_box(0);
v_isShared_6542_ = v_isSharedCheck_6586_;
goto v_resetjp_6540_;
}
v_resetjp_6540_:
{
lean_object* v___x_6543_; lean_object* v___x_6544_; lean_object* v___x_6546_; 
v___x_6543_ = lean_unsigned_to_nat(1u);
v___x_6544_ = lean_nat_add(v_idx_6521_, v___x_6543_);
lean_dec(v_idx_6521_);
if (v_isShared_6537_ == 0)
{
lean_ctor_set(v___x_6536_, 1, v___x_6544_);
v___x_6546_ = v___x_6536_;
goto v_reusejp_6545_;
}
else
{
lean_object* v_reuseFailAlloc_6585_; 
v_reuseFailAlloc_6585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6585_, 0, v_array_6520_);
lean_ctor_set(v_reuseFailAlloc_6585_, 1, v___x_6544_);
v___x_6546_ = v_reuseFailAlloc_6585_;
goto v_reusejp_6545_;
}
v_reusejp_6545_:
{
lean_object* v___x_6547_; 
v___x_6547_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6512_, v___x_6546_);
if (lean_ptr_tag(v___x_6547_) == 0)
{
lean_object* v_pos_6548_; lean_object* v_res_6549_; lean_object* v___x_6551_; uint8_t v_isShared_6552_; uint8_t v_isSharedCheck_6575_; 
v_pos_6548_ = lean_ctor_get(v___x_6547_, 0);
v_res_6549_ = lean_ctor_get(v___x_6547_, 1);
v_isSharedCheck_6575_ = !lean_is_exclusive(v___x_6547_);
if (v_isSharedCheck_6575_ == 0)
{
v___x_6551_ = v___x_6547_;
v_isShared_6552_ = v_isSharedCheck_6575_;
goto v_resetjp_6550_;
}
else
{
lean_inc(v_res_6549_);
lean_inc(v_pos_6548_);
lean_dec(v___x_6547_);
v___x_6551_ = lean_box(0);
v_isShared_6552_ = v_isSharedCheck_6575_;
goto v_resetjp_6550_;
}
v_resetjp_6550_:
{
uint8_t v___x_6558_; 
v___x_6558_ = lean_nat_dec_eq(v_fst_6538_, v___x_6543_);
lean_dec(v_fst_6538_);
if (v___x_6558_ == 0)
{
lean_del_object(v___x_6541_);
goto v___jp_6559_;
}
else
{
uint8_t v___x_6568_; 
v___x_6568_ = lean_nat_dec_le(v___x_6543_, v_snd_6539_);
if (v___x_6568_ == 0)
{
lean_del_object(v___x_6541_);
goto v___jp_6559_;
}
else
{
uint8_t v___x_6569_; lean_object* v___x_6570_; lean_object* v___x_6571_; lean_object* v___x_6573_; 
lean_del_object(v___x_6551_);
lean_dec(v_snd_6539_);
lean_del_object(v___x_6518_);
v___x_6569_ = 1;
v___x_6570_ = l_Std_Http_Headers_empty;
v___x_6571_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6571_, 0, v_res_6549_);
lean_ctor_set(v___x_6571_, 1, v___x_6570_);
lean_ctor_set_uint8(v___x_6571_, sizeof(void*)*2, v___x_6569_);
if (v_isShared_6542_ == 0)
{
lean_ctor_set(v___x_6541_, 1, v___x_6571_);
lean_ctor_set(v___x_6541_, 0, v_pos_6548_);
v___x_6573_ = v___x_6541_;
goto v_reusejp_6572_;
}
else
{
lean_object* v_reuseFailAlloc_6574_; 
v_reuseFailAlloc_6574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6574_, 0, v_pos_6548_);
lean_ctor_set(v_reuseFailAlloc_6574_, 1, v___x_6571_);
v___x_6573_ = v_reuseFailAlloc_6574_;
goto v_reusejp_6572_;
}
v_reusejp_6572_:
{
return v___x_6573_;
}
}
}
v___jp_6553_:
{
lean_object* v___x_6554_; lean_object* v___x_6556_; 
v___x_6554_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_6552_ == 0)
{
lean_ctor_set_tag(v___x_6551_, 1);
lean_ctor_set(v___x_6551_, 1, v___x_6554_);
v___x_6556_ = v___x_6551_;
goto v_reusejp_6555_;
}
else
{
lean_object* v_reuseFailAlloc_6557_; 
v_reuseFailAlloc_6557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6557_, 0, v_pos_6548_);
lean_ctor_set(v_reuseFailAlloc_6557_, 1, v___x_6554_);
v___x_6556_ = v_reuseFailAlloc_6557_;
goto v_reusejp_6555_;
}
v_reusejp_6555_:
{
return v___x_6556_;
}
}
v___jp_6559_:
{
if (v___x_6558_ == 0)
{
lean_dec(v_res_6549_);
lean_dec(v_snd_6539_);
lean_del_object(v___x_6518_);
goto v___jp_6553_;
}
else
{
lean_object* v___x_6560_; uint8_t v___x_6561_; 
v___x_6560_ = lean_unsigned_to_nat(0u);
v___x_6561_ = lean_nat_dec_eq(v_snd_6539_, v___x_6560_);
lean_dec(v_snd_6539_);
if (v___x_6561_ == 0)
{
lean_dec(v_res_6549_);
lean_del_object(v___x_6518_);
goto v___jp_6553_;
}
else
{
uint8_t v___x_6562_; lean_object* v___x_6563_; lean_object* v___x_6564_; lean_object* v___x_6566_; 
lean_del_object(v___x_6551_);
v___x_6562_ = 0;
v___x_6563_ = l_Std_Http_Headers_empty;
v___x_6564_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6564_, 0, v_res_6549_);
lean_ctor_set(v___x_6564_, 1, v___x_6563_);
lean_ctor_set_uint8(v___x_6564_, sizeof(void*)*2, v___x_6562_);
if (v_isShared_6519_ == 0)
{
lean_ctor_set(v___x_6518_, 1, v___x_6564_);
lean_ctor_set(v___x_6518_, 0, v_pos_6548_);
v___x_6566_ = v___x_6518_;
goto v_reusejp_6565_;
}
else
{
lean_object* v_reuseFailAlloc_6567_; 
v_reuseFailAlloc_6567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6567_, 0, v_pos_6548_);
lean_ctor_set(v_reuseFailAlloc_6567_, 1, v___x_6564_);
v___x_6566_ = v_reuseFailAlloc_6567_;
goto v_reusejp_6565_;
}
v_reusejp_6565_:
{
return v___x_6566_;
}
}
}
}
}
}
else
{
lean_object* v_pos_6576_; lean_object* v_err_6577_; lean_object* v___x_6579_; uint8_t v_isShared_6580_; uint8_t v_isSharedCheck_6584_; 
lean_del_object(v___x_6541_);
lean_dec(v_snd_6539_);
lean_dec(v_fst_6538_);
lean_del_object(v___x_6518_);
v_pos_6576_ = lean_ctor_get(v___x_6547_, 0);
v_err_6577_ = lean_ctor_get(v___x_6547_, 1);
v_isSharedCheck_6584_ = !lean_is_exclusive(v___x_6547_);
if (v_isSharedCheck_6584_ == 0)
{
v___x_6579_ = v___x_6547_;
v_isShared_6580_ = v_isSharedCheck_6584_;
goto v_resetjp_6578_;
}
else
{
lean_inc(v_err_6577_);
lean_inc(v_pos_6576_);
lean_dec(v___x_6547_);
v___x_6579_ = lean_box(0);
v_isShared_6580_ = v_isSharedCheck_6584_;
goto v_resetjp_6578_;
}
v_resetjp_6578_:
{
lean_object* v___x_6582_; 
if (v_isShared_6580_ == 0)
{
v___x_6582_ = v___x_6579_;
goto v_reusejp_6581_;
}
else
{
lean_object* v_reuseFailAlloc_6583_; 
v_reuseFailAlloc_6583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6583_, 0, v_pos_6576_);
lean_ctor_set(v_reuseFailAlloc_6583_, 1, v_err_6577_);
v___x_6582_ = v_reuseFailAlloc_6583_;
goto v_reusejp_6581_;
}
v_reusejp_6581_:
{
return v___x_6582_;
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
lean_object* v_pos_6591_; lean_object* v_err_6592_; lean_object* v___x_6594_; uint8_t v_isShared_6595_; uint8_t v_isSharedCheck_6599_; 
v_pos_6591_ = lean_ctor_get(v___x_6514_, 0);
v_err_6592_ = lean_ctor_get(v___x_6514_, 1);
v_isSharedCheck_6599_ = !lean_is_exclusive(v___x_6514_);
if (v_isSharedCheck_6599_ == 0)
{
v___x_6594_ = v___x_6514_;
v_isShared_6595_ = v_isSharedCheck_6599_;
goto v_resetjp_6593_;
}
else
{
lean_inc(v_err_6592_);
lean_inc(v_pos_6591_);
lean_dec(v___x_6514_);
v___x_6594_ = lean_box(0);
v_isShared_6595_ = v_isSharedCheck_6599_;
goto v_resetjp_6593_;
}
v_resetjp_6593_:
{
lean_object* v___x_6597_; 
if (v_isShared_6595_ == 0)
{
v___x_6597_ = v___x_6594_;
goto v_reusejp_6596_;
}
else
{
lean_object* v_reuseFailAlloc_6598_; 
v_reuseFailAlloc_6598_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6598_, 0, v_pos_6591_);
lean_ctor_set(v_reuseFailAlloc_6598_, 1, v_err_6592_);
v___x_6597_ = v_reuseFailAlloc_6598_;
goto v_reusejp_6596_;
}
v_reusejp_6596_:
{
return v___x_6597_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object* v_limits_6600_, lean_object* v_a_6601_){
_start:
{
lean_object* v_res_6602_; 
v_res_6602_ = l_Std_Http_Protocol_H1_parseStatusLine(v_limits_6600_, v_a_6601_);
lean_dec_ref(v_limits_6600_);
return v_res_6602_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object* v_limits_6603_, lean_object* v_a_6604_){
_start:
{
lean_object* v___x_6605_; 
v___x_6605_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6604_);
if (lean_ptr_tag(v___x_6605_) == 0)
{
lean_object* v_pos_6606_; lean_object* v_res_6607_; lean_object* v___x_6609_; uint8_t v_isShared_6610_; uint8_t v_isSharedCheck_6670_; 
v_pos_6606_ = lean_ctor_get(v___x_6605_, 0);
v_res_6607_ = lean_ctor_get(v___x_6605_, 1);
v_isSharedCheck_6670_ = !lean_is_exclusive(v___x_6605_);
if (v_isSharedCheck_6670_ == 0)
{
v___x_6609_ = v___x_6605_;
v_isShared_6610_ = v_isSharedCheck_6670_;
goto v_resetjp_6608_;
}
else
{
lean_inc(v_res_6607_);
lean_inc(v_pos_6606_);
lean_dec(v___x_6605_);
v___x_6609_ = lean_box(0);
v_isShared_6610_ = v_isSharedCheck_6670_;
goto v_resetjp_6608_;
}
v_resetjp_6608_:
{
lean_object* v_array_6611_; lean_object* v_idx_6612_; lean_object* v___x_6613_; uint8_t v___x_6614_; 
v_array_6611_ = lean_ctor_get(v_pos_6606_, 0);
v_idx_6612_ = lean_ctor_get(v_pos_6606_, 1);
v___x_6613_ = lean_byte_array_size(v_array_6611_);
v___x_6614_ = lean_nat_dec_lt(v_idx_6612_, v___x_6613_);
if (v___x_6614_ == 0)
{
lean_object* v___x_6615_; lean_object* v___x_6617_; 
lean_dec(v_res_6607_);
v___x_6615_ = lean_box(0);
if (v_isShared_6610_ == 0)
{
lean_ctor_set_tag(v___x_6609_, 1);
lean_ctor_set(v___x_6609_, 1, v___x_6615_);
v___x_6617_ = v___x_6609_;
goto v_reusejp_6616_;
}
else
{
lean_object* v_reuseFailAlloc_6618_; 
v_reuseFailAlloc_6618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6618_, 0, v_pos_6606_);
lean_ctor_set(v_reuseFailAlloc_6618_, 1, v___x_6615_);
v___x_6617_ = v_reuseFailAlloc_6618_;
goto v_reusejp_6616_;
}
v_reusejp_6616_:
{
return v___x_6617_;
}
}
else
{
uint8_t v___x_6619_; uint8_t v_got_6620_; uint8_t v___x_6621_; 
v___x_6619_ = 32;
v_got_6620_ = lean_byte_array_fget(v_array_6611_, v_idx_6612_);
v___x_6621_ = lean_uint8_dec_eq(v_got_6620_, v___x_6619_);
if (v___x_6621_ == 0)
{
lean_object* v___x_6622_; lean_object* v___x_6624_; 
lean_dec(v_res_6607_);
v___x_6622_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6610_ == 0)
{
lean_ctor_set_tag(v___x_6609_, 1);
lean_ctor_set(v___x_6609_, 1, v___x_6622_);
v___x_6624_ = v___x_6609_;
goto v_reusejp_6623_;
}
else
{
lean_object* v_reuseFailAlloc_6625_; 
v_reuseFailAlloc_6625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6625_, 0, v_pos_6606_);
lean_ctor_set(v_reuseFailAlloc_6625_, 1, v___x_6622_);
v___x_6624_ = v_reuseFailAlloc_6625_;
goto v_reusejp_6623_;
}
v_reusejp_6623_:
{
return v___x_6624_;
}
}
else
{
lean_object* v___x_6627_; uint8_t v_isShared_6628_; uint8_t v_isSharedCheck_6667_; 
lean_inc(v_idx_6612_);
lean_inc_ref(v_array_6611_);
lean_del_object(v___x_6609_);
v_isSharedCheck_6667_ = !lean_is_exclusive(v_pos_6606_);
if (v_isSharedCheck_6667_ == 0)
{
lean_object* v_unused_6668_; lean_object* v_unused_6669_; 
v_unused_6668_ = lean_ctor_get(v_pos_6606_, 1);
lean_dec(v_unused_6668_);
v_unused_6669_ = lean_ctor_get(v_pos_6606_, 0);
lean_dec(v_unused_6669_);
v___x_6627_ = v_pos_6606_;
v_isShared_6628_ = v_isSharedCheck_6667_;
goto v_resetjp_6626_;
}
else
{
lean_dec(v_pos_6606_);
v___x_6627_ = lean_box(0);
v_isShared_6628_ = v_isSharedCheck_6667_;
goto v_resetjp_6626_;
}
v_resetjp_6626_:
{
lean_object* v_fst_6629_; lean_object* v_snd_6630_; lean_object* v___x_6632_; uint8_t v_isShared_6633_; uint8_t v_isSharedCheck_6666_; 
v_fst_6629_ = lean_ctor_get(v_res_6607_, 0);
v_snd_6630_ = lean_ctor_get(v_res_6607_, 1);
v_isSharedCheck_6666_ = !lean_is_exclusive(v_res_6607_);
if (v_isSharedCheck_6666_ == 0)
{
v___x_6632_ = v_res_6607_;
v_isShared_6633_ = v_isSharedCheck_6666_;
goto v_resetjp_6631_;
}
else
{
lean_inc(v_snd_6630_);
lean_inc(v_fst_6629_);
lean_dec(v_res_6607_);
v___x_6632_ = lean_box(0);
v_isShared_6633_ = v_isSharedCheck_6666_;
goto v_resetjp_6631_;
}
v_resetjp_6631_:
{
lean_object* v___x_6634_; lean_object* v___x_6635_; lean_object* v___x_6637_; 
v___x_6634_ = lean_unsigned_to_nat(1u);
v___x_6635_ = lean_nat_add(v_idx_6612_, v___x_6634_);
lean_dec(v_idx_6612_);
if (v_isShared_6628_ == 0)
{
lean_ctor_set(v___x_6627_, 1, v___x_6635_);
v___x_6637_ = v___x_6627_;
goto v_reusejp_6636_;
}
else
{
lean_object* v_reuseFailAlloc_6665_; 
v_reuseFailAlloc_6665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6665_, 0, v_array_6611_);
lean_ctor_set(v_reuseFailAlloc_6665_, 1, v___x_6635_);
v___x_6637_ = v_reuseFailAlloc_6665_;
goto v_reusejp_6636_;
}
v_reusejp_6636_:
{
lean_object* v___x_6638_; 
v___x_6638_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6603_, v___x_6637_);
if (lean_ptr_tag(v___x_6638_) == 0)
{
lean_object* v_pos_6639_; lean_object* v_res_6640_; lean_object* v___x_6642_; uint8_t v_isShared_6643_; uint8_t v_isSharedCheck_6655_; 
v_pos_6639_ = lean_ctor_get(v___x_6638_, 0);
v_res_6640_ = lean_ctor_get(v___x_6638_, 1);
v_isSharedCheck_6655_ = !lean_is_exclusive(v___x_6638_);
if (v_isSharedCheck_6655_ == 0)
{
v___x_6642_ = v___x_6638_;
v_isShared_6643_ = v_isSharedCheck_6655_;
goto v_resetjp_6641_;
}
else
{
lean_inc(v_res_6640_);
lean_inc(v_pos_6639_);
lean_dec(v___x_6638_);
v___x_6642_ = lean_box(0);
v_isShared_6643_ = v_isSharedCheck_6655_;
goto v_resetjp_6641_;
}
v_resetjp_6641_:
{
lean_object* v___y_6645_; uint8_t v___x_6653_; 
v___x_6653_ = lean_nat_dec_eq(v_fst_6629_, v___x_6634_);
if (v___x_6653_ == 0)
{
v___y_6645_ = v_snd_6630_;
goto v___jp_6644_;
}
else
{
uint8_t v___x_6654_; 
v___x_6654_ = lean_nat_dec_le(v_snd_6630_, v___x_6634_);
if (v___x_6654_ == 0)
{
lean_dec(v_snd_6630_);
v___y_6645_ = v___x_6634_;
goto v___jp_6644_;
}
else
{
v___y_6645_ = v_snd_6630_;
goto v___jp_6644_;
}
}
v___jp_6644_:
{
lean_object* v___x_6646_; lean_object* v___x_6648_; 
v___x_6646_ = l_Std_Http_Version_ofNumber_x3f(v_fst_6629_, v___y_6645_);
lean_dec(v___y_6645_);
lean_dec(v_fst_6629_);
if (v_isShared_6633_ == 0)
{
lean_ctor_set(v___x_6632_, 1, v___x_6646_);
lean_ctor_set(v___x_6632_, 0, v_res_6640_);
v___x_6648_ = v___x_6632_;
goto v_reusejp_6647_;
}
else
{
lean_object* v_reuseFailAlloc_6652_; 
v_reuseFailAlloc_6652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6652_, 0, v_res_6640_);
lean_ctor_set(v_reuseFailAlloc_6652_, 1, v___x_6646_);
v___x_6648_ = v_reuseFailAlloc_6652_;
goto v_reusejp_6647_;
}
v_reusejp_6647_:
{
lean_object* v___x_6650_; 
if (v_isShared_6643_ == 0)
{
lean_ctor_set(v___x_6642_, 1, v___x_6648_);
v___x_6650_ = v___x_6642_;
goto v_reusejp_6649_;
}
else
{
lean_object* v_reuseFailAlloc_6651_; 
v_reuseFailAlloc_6651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6651_, 0, v_pos_6639_);
lean_ctor_set(v_reuseFailAlloc_6651_, 1, v___x_6648_);
v___x_6650_ = v_reuseFailAlloc_6651_;
goto v_reusejp_6649_;
}
v_reusejp_6649_:
{
return v___x_6650_;
}
}
}
}
}
else
{
lean_object* v_pos_6656_; lean_object* v_err_6657_; lean_object* v___x_6659_; uint8_t v_isShared_6660_; uint8_t v_isSharedCheck_6664_; 
lean_del_object(v___x_6632_);
lean_dec(v_snd_6630_);
lean_dec(v_fst_6629_);
v_pos_6656_ = lean_ctor_get(v___x_6638_, 0);
v_err_6657_ = lean_ctor_get(v___x_6638_, 1);
v_isSharedCheck_6664_ = !lean_is_exclusive(v___x_6638_);
if (v_isSharedCheck_6664_ == 0)
{
v___x_6659_ = v___x_6638_;
v_isShared_6660_ = v_isSharedCheck_6664_;
goto v_resetjp_6658_;
}
else
{
lean_inc(v_err_6657_);
lean_inc(v_pos_6656_);
lean_dec(v___x_6638_);
v___x_6659_ = lean_box(0);
v_isShared_6660_ = v_isSharedCheck_6664_;
goto v_resetjp_6658_;
}
v_resetjp_6658_:
{
lean_object* v___x_6662_; 
if (v_isShared_6660_ == 0)
{
v___x_6662_ = v___x_6659_;
goto v_reusejp_6661_;
}
else
{
lean_object* v_reuseFailAlloc_6663_; 
v_reuseFailAlloc_6663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6663_, 0, v_pos_6656_);
lean_ctor_set(v_reuseFailAlloc_6663_, 1, v_err_6657_);
v___x_6662_ = v_reuseFailAlloc_6663_;
goto v_reusejp_6661_;
}
v_reusejp_6661_:
{
return v___x_6662_;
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
lean_object* v_pos_6671_; lean_object* v_err_6672_; lean_object* v___x_6674_; uint8_t v_isShared_6675_; uint8_t v_isSharedCheck_6679_; 
v_pos_6671_ = lean_ctor_get(v___x_6605_, 0);
v_err_6672_ = lean_ctor_get(v___x_6605_, 1);
v_isSharedCheck_6679_ = !lean_is_exclusive(v___x_6605_);
if (v_isSharedCheck_6679_ == 0)
{
v___x_6674_ = v___x_6605_;
v_isShared_6675_ = v_isSharedCheck_6679_;
goto v_resetjp_6673_;
}
else
{
lean_inc(v_err_6672_);
lean_inc(v_pos_6671_);
lean_dec(v___x_6605_);
v___x_6674_ = lean_box(0);
v_isShared_6675_ = v_isSharedCheck_6679_;
goto v_resetjp_6673_;
}
v_resetjp_6673_:
{
lean_object* v___x_6677_; 
if (v_isShared_6675_ == 0)
{
v___x_6677_ = v___x_6674_;
goto v_reusejp_6676_;
}
else
{
lean_object* v_reuseFailAlloc_6678_; 
v_reuseFailAlloc_6678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6678_, 0, v_pos_6671_);
lean_ctor_set(v_reuseFailAlloc_6678_, 1, v_err_6672_);
v___x_6677_ = v_reuseFailAlloc_6678_;
goto v_reusejp_6676_;
}
v_reusejp_6676_:
{
return v___x_6677_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object* v_limits_6680_, lean_object* v_a_6681_){
_start:
{
lean_object* v_res_6682_; 
v_res_6682_ = l_Std_Http_Protocol_H1_parseStatusLineRawVersion(v_limits_6680_, v_a_6681_);
lean_dec_ref(v_limits_6680_);
return v_res_6682_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object* v_a_6683_, lean_object* v_i_6684_){
_start:
{
lean_object* v___x_6689_; uint8_t v___x_6690_; 
v___x_6689_ = lean_byte_array_size(v_a_6683_);
v___x_6690_ = lean_nat_dec_lt(v_i_6684_, v___x_6689_);
if (v___x_6690_ == 0)
{
lean_object* v___x_6691_; 
lean_dec(v_i_6684_);
v___x_6691_ = lean_box(0);
return v___x_6691_;
}
else
{
uint8_t v___x_6692_; uint8_t v___x_6693_; uint8_t v___x_6694_; 
v___x_6692_ = lean_byte_array_fget(v_a_6683_, v_i_6684_);
v___x_6693_ = 13;
v___x_6694_ = lean_uint8_dec_eq(v___x_6692_, v___x_6693_);
if (v___x_6694_ == 0)
{
uint8_t v___x_6695_; uint8_t v___x_6696_; 
v___x_6695_ = 10;
v___x_6696_ = lean_uint8_dec_eq(v___x_6692_, v___x_6695_);
if (v___x_6696_ == 0)
{
lean_object* v___x_6697_; 
v___x_6697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6697_, 0, v_i_6684_);
return v___x_6697_;
}
else
{
goto v___jp_6685_;
}
}
else
{
goto v___jp_6685_;
}
}
v___jp_6685_:
{
lean_object* v___x_6686_; lean_object* v___x_6687_; 
v___x_6686_ = lean_unsigned_to_nat(1u);
v___x_6687_ = lean_nat_add(v_i_6684_, v___x_6686_);
lean_dec(v_i_6684_);
v_i_6684_ = v___x_6687_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object* v_a_6698_, lean_object* v_i_6699_){
_start:
{
lean_object* v_res_6700_; 
v_res_6700_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_a_6698_, v_i_6699_);
lean_dec_ref(v_a_6698_);
return v_res_6700_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object* v_input_6701_){
_start:
{
lean_object* v_array_6702_; lean_object* v_idx_6703_; lean_object* v___x_6704_; 
v_array_6702_ = lean_ctor_get(v_input_6701_, 0);
lean_inc_ref(v_array_6702_);
v_idx_6703_ = lean_ctor_get(v_input_6701_, 1);
lean_inc(v_idx_6703_);
lean_dec_ref(v_input_6701_);
v___x_6704_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_array_6702_, v_idx_6703_);
lean_dec_ref(v_array_6702_);
if (!lean_is_scalar(v___x_6704_))
{
uint8_t v___x_6706_; 
lean_dec_ref_known(v___x_6704_, 1);
v___x_6706_ = 0;
return v___x_6706_;
}
else
{
uint8_t v___x_6705_; 
v___x_6705_ = 1;
return v___x_6705_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object* v_input_6707_){
_start:
{
uint8_t v_res_6708_; lean_object* v_r_6709_; 
v_res_6708_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6707_);
v_r_6709_ = lean_box(v_res_6708_);
return v_r_6709_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t v_x_6710_){
_start:
{
uint8_t v___x_6711_; uint8_t v___x_6712_; 
v___x_6711_ = 10;
v___x_6712_ = lean_uint8_dec_eq(v_x_6710_, v___x_6711_);
return v___x_6712_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object* v_x_6713_){
_start:
{
uint8_t v_x_402__boxed_6714_; uint8_t v_res_6715_; lean_object* v_r_6716_; 
v_x_402__boxed_6714_ = lean_unbox(v_x_6713_);
v_res_6715_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v_x_402__boxed_6714_);
v_r_6716_ = lean_box(v_res_6715_);
return v_r_6716_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object* v_bytes_6717_, lean_object* v_i_6718_, lean_object* v_fuel_6719_){
_start:
{
lean_object* v_zero_6720_; uint8_t v_isZero_6721_; 
v_zero_6720_ = lean_unsigned_to_nat(0u);
v_isZero_6721_ = lean_nat_dec_eq(v_fuel_6719_, v_zero_6720_);
if (v_isZero_6721_ == 1)
{
lean_dec(v_fuel_6719_);
return v_i_6718_;
}
else
{
uint8_t v___x_6722_; 
v___x_6722_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6717_, v_i_6718_);
if (v___x_6722_ == 0)
{
lean_dec(v_fuel_6719_);
return v_i_6718_;
}
else
{
lean_object* v_one_6723_; lean_object* v_n_6724_; uint8_t v___x_6725_; uint8_t v___x_6726_; 
v_one_6723_ = lean_unsigned_to_nat(1u);
v_n_6724_ = lean_nat_sub(v_fuel_6719_, v_one_6723_);
lean_dec(v_fuel_6719_);
v___x_6725_ = lean_byte_array_fget(v_bytes_6717_, v_i_6718_);
v___x_6726_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6725_);
if (v___x_6726_ == 0)
{
uint8_t v___x_6727_; uint8_t v___x_6728_; 
v___x_6727_ = 13;
v___x_6728_ = lean_uint8_dec_eq(v___x_6725_, v___x_6727_);
if (v___x_6728_ == 0)
{
lean_dec(v_n_6724_);
return v_i_6718_;
}
else
{
lean_object* v___x_6729_; uint8_t v___x_6730_; 
v___x_6729_ = lean_nat_add(v_i_6718_, v_one_6723_);
v___x_6730_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6717_, v___x_6729_);
if (v___x_6730_ == 0)
{
lean_dec(v___x_6729_);
lean_dec(v_n_6724_);
return v_i_6718_;
}
else
{
uint8_t v___x_6731_; uint8_t v___x_6732_; 
v___x_6731_ = lean_byte_array_fget(v_bytes_6717_, v___x_6729_);
lean_dec(v___x_6729_);
v___x_6732_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6731_);
if (v___x_6732_ == 0)
{
lean_dec(v_n_6724_);
return v_i_6718_;
}
else
{
lean_object* v___x_6733_; lean_object* v___x_6734_; 
v___x_6733_ = lean_unsigned_to_nat(2u);
v___x_6734_ = lean_nat_add(v_i_6718_, v___x_6733_);
lean_dec(v_i_6718_);
v_i_6718_ = v___x_6734_;
v_fuel_6719_ = v_n_6724_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6736_; 
v___x_6736_ = lean_nat_add(v_i_6718_, v_one_6723_);
lean_dec(v_i_6718_);
v_i_6718_ = v___x_6736_;
v_fuel_6719_ = v_n_6724_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object* v_bytes_6738_, lean_object* v_i_6739_, lean_object* v_fuel_6740_){
_start:
{
lean_object* v_res_6741_; 
v_res_6741_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_bytes_6738_, v_i_6739_, v_fuel_6740_);
lean_dec_ref(v_bytes_6738_);
return v_res_6741_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object* v_input_6742_){
_start:
{
lean_object* v_array_6743_; lean_object* v_idx_6744_; lean_object* v___x_6745_; lean_object* v___x_6747_; uint8_t v_isShared_6748_; uint8_t v_isSharedCheck_6755_; 
v_array_6743_ = lean_ctor_get(v_input_6742_, 0);
lean_inc_ref(v_array_6743_);
v_idx_6744_ = lean_ctor_get(v_input_6742_, 1);
lean_inc(v_idx_6744_);
v___x_6745_ = l_ByteArray_Iterator_remainingBytes(v_input_6742_);
v_isSharedCheck_6755_ = !lean_is_exclusive(v_input_6742_);
if (v_isSharedCheck_6755_ == 0)
{
lean_object* v_unused_6756_; lean_object* v_unused_6757_; 
v_unused_6756_ = lean_ctor_get(v_input_6742_, 1);
lean_dec(v_unused_6756_);
v_unused_6757_ = lean_ctor_get(v_input_6742_, 0);
lean_dec(v_unused_6757_);
v___x_6747_ = v_input_6742_;
v_isShared_6748_ = v_isSharedCheck_6755_;
goto v_resetjp_6746_;
}
else
{
lean_dec(v_input_6742_);
v___x_6747_ = lean_box(0);
v_isShared_6748_ = v_isSharedCheck_6755_;
goto v_resetjp_6746_;
}
v_resetjp_6746_:
{
lean_object* v___x_6749_; lean_object* v___x_6750_; lean_object* v___x_6751_; lean_object* v___x_6753_; 
lean_inc(v_idx_6744_);
v___x_6749_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_array_6743_, v_idx_6744_, v___x_6745_);
v___x_6750_ = lean_nat_sub(v___x_6749_, v_idx_6744_);
lean_dec(v___x_6749_);
v___x_6751_ = lean_nat_add(v_idx_6744_, v___x_6750_);
lean_dec(v___x_6750_);
lean_dec(v_idx_6744_);
if (v_isShared_6748_ == 0)
{
lean_ctor_set(v___x_6747_, 1, v___x_6751_);
v___x_6753_ = v___x_6747_;
goto v_reusejp_6752_;
}
else
{
lean_object* v_reuseFailAlloc_6754_; 
v_reuseFailAlloc_6754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6754_, 0, v_array_6743_);
lean_ctor_set(v_reuseFailAlloc_6754_, 1, v___x_6751_);
v___x_6753_ = v_reuseFailAlloc_6754_;
goto v_reusejp_6752_;
}
v_reusejp_6752_:
{
return v___x_6753_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object* v_input_6758_){
_start:
{
uint8_t v___y_6760_; lean_object* v___x_6763_; lean_object* v___x_6764_; uint8_t v___x_6765_; 
v___x_6763_ = l_ByteArray_Iterator_remainingBytes(v_input_6758_);
v___x_6764_ = lean_unsigned_to_nat(1u);
v___x_6765_ = lean_nat_dec_eq(v___x_6763_, v___x_6764_);
lean_dec(v___x_6763_);
if (v___x_6765_ == 0)
{
return v___x_6765_;
}
else
{
lean_object* v_array_6766_; lean_object* v_idx_6767_; lean_object* v___x_6768_; uint8_t v___x_6769_; 
v_array_6766_ = lean_ctor_get(v_input_6758_, 0);
v_idx_6767_ = lean_ctor_get(v_input_6758_, 1);
v___x_6768_ = lean_byte_array_size(v_array_6766_);
v___x_6769_ = lean_nat_dec_lt(v_idx_6767_, v___x_6768_);
if (v___x_6769_ == 0)
{
uint8_t v___x_6770_; 
v___x_6770_ = 0;
v___y_6760_ = v___x_6770_;
goto v___jp_6759_;
}
else
{
uint8_t v___x_6771_; 
v___x_6771_ = lean_byte_array_fget(v_array_6766_, v_idx_6767_);
v___y_6760_ = v___x_6771_;
goto v___jp_6759_;
}
}
v___jp_6759_:
{
uint8_t v___x_6761_; uint8_t v___x_6762_; 
v___x_6761_ = 13;
v___x_6762_ = lean_uint8_dec_eq(v___y_6760_, v___x_6761_);
return v___x_6762_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object* v_input_6772_){
_start:
{
uint8_t v_res_6773_; lean_object* v_r_6774_; 
v_res_6773_ = l_Std_Http_Protocol_H1_isLoneCR(v_input_6772_);
lean_dec_ref(v_input_6772_);
v_r_6774_ = lean_box(v_res_6773_);
return v_r_6774_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object* v_config_6775_, lean_object* v_input_6776_){
_start:
{
uint8_t v___x_6777_; 
lean_inc_ref(v_input_6776_);
v___x_6777_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6776_);
if (v___x_6777_ == 0)
{
lean_dec_ref(v_input_6776_);
return v___x_6777_;
}
else
{
lean_object* v___x_6778_; 
v___x_6778_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_config_6775_, v_input_6776_);
if (lean_ptr_tag(v___x_6778_) == 1)
{
lean_object* v_err_6779_; 
v_err_6779_ = lean_ctor_get(v___x_6778_, 1);
lean_inc(v_err_6779_);
lean_dec_ref_known(v___x_6778_, 2);
if (lean_obj_tag(v_err_6779_) == 0)
{
return v___x_6777_;
}
else
{
uint8_t v___x_6780_; 
lean_dec(v_err_6779_);
v___x_6780_ = 0;
return v___x_6780_;
}
}
else
{
uint8_t v___x_6781_; 
lean_dec_ref(v___x_6778_);
v___x_6781_ = 0;
return v___x_6781_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object* v_config_6782_, lean_object* v_input_6783_){
_start:
{
uint8_t v_res_6784_; lean_object* v_r_6785_; 
v_res_6784_ = l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(v_config_6782_, v_input_6783_);
lean_dec_ref(v_config_6782_);
v_r_6785_ = lean_box(v_res_6784_);
return v_r_6785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object* v_input_6792_, lean_object* v_range_6793_, lean_object* v_b_6794_, lean_object* v_i_6795_){
_start:
{
lean_object* v_stop_6796_; lean_object* v_step_6797_; lean_object* v___y_6799_; uint8_t v___x_6806_; 
v_stop_6796_ = lean_ctor_get(v_range_6793_, 1);
v_step_6797_ = lean_ctor_get(v_range_6793_, 2);
v___x_6806_ = lean_nat_dec_lt(v_i_6795_, v_stop_6796_);
if (v___x_6806_ == 0)
{
lean_dec(v_i_6795_);
return v_b_6794_;
}
else
{
lean_object* v_array_6807_; lean_object* v_idx_6808_; lean_object* v___x_6809_; lean_object* v___y_6811_; lean_object* v___x_6822_; lean_object* v___x_6823_; uint8_t v___x_6824_; 
v_array_6807_ = lean_ctor_get(v_input_6792_, 0);
v_idx_6808_ = lean_ctor_get(v_input_6792_, 1);
v___x_6809_ = lean_unsigned_to_nat(1u);
v___x_6822_ = lean_nat_add(v_idx_6808_, v_b_6794_);
v___x_6823_ = lean_byte_array_size(v_array_6807_);
v___x_6824_ = lean_nat_dec_lt(v___x_6822_, v___x_6823_);
if (v___x_6824_ == 0)
{
lean_object* v___x_6825_; 
lean_dec(v___x_6822_);
v___x_6825_ = lean_box(0);
v___y_6811_ = v___x_6825_;
goto v___jp_6810_;
}
else
{
uint8_t v___x_6826_; lean_object* v___x_6827_; lean_object* v___x_6828_; 
v___x_6826_ = lean_byte_array_fget(v_array_6807_, v___x_6822_);
lean_dec(v___x_6822_);
v___x_6827_ = lean_box(v___x_6826_);
v___x_6828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6828_, 0, v___x_6827_);
v___y_6811_ = v___x_6828_;
goto v___jp_6810_;
}
v___jp_6810_:
{
lean_object* v___x_6812_; uint8_t v___x_6813_; 
v___x_6812_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1));
v___x_6813_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6811_, v___x_6812_);
lean_dec(v___y_6811_);
if (v___x_6813_ == 0)
{
lean_dec(v_i_6795_);
return v_b_6794_;
}
else
{
lean_object* v___x_6814_; lean_object* v___x_6815_; lean_object* v___x_6816_; uint8_t v___x_6817_; 
v___x_6814_ = lean_nat_add(v_idx_6808_, v_b_6794_);
v___x_6815_ = lean_nat_add(v___x_6814_, v___x_6809_);
lean_dec(v___x_6814_);
v___x_6816_ = lean_byte_array_size(v_array_6807_);
v___x_6817_ = lean_nat_dec_lt(v___x_6815_, v___x_6816_);
if (v___x_6817_ == 0)
{
lean_object* v___x_6818_; 
lean_dec(v___x_6815_);
v___x_6818_ = lean_box(0);
v___y_6799_ = v___x_6818_;
goto v___jp_6798_;
}
else
{
uint8_t v___x_6819_; lean_object* v___x_6820_; lean_object* v___x_6821_; 
v___x_6819_ = lean_byte_array_fget(v_array_6807_, v___x_6815_);
lean_dec(v___x_6815_);
v___x_6820_ = lean_box(v___x_6819_);
v___x_6821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6821_, 0, v___x_6820_);
v___y_6799_ = v___x_6821_;
goto v___jp_6798_;
}
}
}
}
v___jp_6798_:
{
lean_object* v___x_6800_; uint8_t v___x_6801_; 
v___x_6800_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0));
v___x_6801_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6799_, v___x_6800_);
lean_dec(v___y_6799_);
if (v___x_6801_ == 0)
{
lean_dec(v_i_6795_);
return v_b_6794_;
}
else
{
lean_object* v___x_6802_; lean_object* v___x_6803_; lean_object* v___x_6804_; 
v___x_6802_ = lean_unsigned_to_nat(2u);
v___x_6803_ = lean_nat_add(v_b_6794_, v___x_6802_);
lean_dec(v_b_6794_);
v___x_6804_ = lean_nat_add(v_i_6795_, v_step_6797_);
lean_dec(v_i_6795_);
v_b_6794_ = v___x_6803_;
v_i_6795_ = v___x_6804_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object* v_input_6829_, lean_object* v_range_6830_, lean_object* v_b_6831_, lean_object* v_i_6832_){
_start:
{
lean_object* v_res_6833_; 
v_res_6833_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6829_, v_range_6830_, v_b_6831_, v_i_6832_);
lean_dec_ref(v_range_6830_);
lean_dec_ref(v_input_6829_);
return v_res_6833_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object* v_config_6834_, lean_object* v_input_6835_){
_start:
{
lean_object* v_maxLeadingEmptyLines_6836_; lean_object* v_n_6837_; lean_object* v___x_6838_; lean_object* v___x_6839_; lean_object* v___x_6840_; 
v_maxLeadingEmptyLines_6836_ = lean_ctor_get(v_config_6834_, 11);
v_n_6837_ = lean_unsigned_to_nat(0u);
v___x_6838_ = lean_unsigned_to_nat(1u);
lean_inc(v_maxLeadingEmptyLines_6836_);
v___x_6839_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6839_, 0, v_n_6837_);
lean_ctor_set(v___x_6839_, 1, v_maxLeadingEmptyLines_6836_);
lean_ctor_set(v___x_6839_, 2, v___x_6838_);
v___x_6840_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6835_, v___x_6839_, v_n_6837_, v_n_6837_);
lean_dec_ref_known(v___x_6839_, 3);
return v___x_6840_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object* v_config_6841_, lean_object* v_input_6842_){
_start:
{
lean_object* v_res_6843_; 
v_res_6843_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6841_, v_input_6842_);
lean_dec_ref(v_input_6842_);
lean_dec_ref(v_config_6841_);
return v_res_6843_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object* v_input_6844_, lean_object* v_range_6845_, lean_object* v_b_6846_, lean_object* v_i_6847_, lean_object* v_hs_6848_, lean_object* v_hl_6849_){
_start:
{
lean_object* v___x_6850_; 
v___x_6850_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6844_, v_range_6845_, v_b_6846_, v_i_6847_);
return v___x_6850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object* v_input_6851_, lean_object* v_range_6852_, lean_object* v_b_6853_, lean_object* v_i_6854_, lean_object* v_hs_6855_, lean_object* v_hl_6856_){
_start:
{
lean_object* v_res_6857_; 
v_res_6857_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(v_input_6851_, v_range_6852_, v_b_6853_, v_i_6854_, v_hs_6855_, v_hl_6856_);
lean_dec_ref(v_range_6852_);
lean_dec_ref(v_input_6851_);
return v_res_6857_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object* v_config_6873_, lean_object* v_input_6874_){
_start:
{
lean_object* v___y_6876_; lean_object* v_array_6879_; lean_object* v_idx_6880_; lean_object* v___x_6881_; lean_object* v_s_6882_; lean_object* v___y_6884_; lean_object* v___y_6896_; lean_object* v___y_6908_; lean_object* v___y_6920_; lean_object* v___x_6931_; uint8_t v___x_6932_; 
v_array_6879_ = lean_ctor_get(v_input_6874_, 0);
v_idx_6880_ = lean_ctor_get(v_input_6874_, 1);
v___x_6881_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6873_, v_input_6874_);
v_s_6882_ = lean_nat_add(v_idx_6880_, v___x_6881_);
lean_dec(v___x_6881_);
v___x_6931_ = lean_byte_array_size(v_array_6879_);
v___x_6932_ = lean_nat_dec_lt(v_s_6882_, v___x_6931_);
if (v___x_6932_ == 0)
{
lean_object* v___x_6933_; 
v___x_6933_ = lean_box(0);
v___y_6920_ = v___x_6933_;
goto v___jp_6919_;
}
else
{
uint8_t v___x_6934_; lean_object* v___x_6935_; lean_object* v___x_6936_; 
v___x_6934_ = lean_byte_array_fget(v_array_6879_, v_s_6882_);
v___x_6935_ = lean_box(v___x_6934_);
v___x_6936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6936_, 0, v___x_6935_);
v___y_6920_ = v___x_6936_;
goto v___jp_6919_;
}
v___jp_6875_:
{
lean_object* v___x_6877_; uint8_t v___x_6878_; 
v___x_6877_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__0));
v___x_6878_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6876_, v___x_6877_);
lean_dec(v___y_6876_);
return v___x_6878_;
}
v___jp_6883_:
{
lean_object* v___x_6885_; uint8_t v___x_6886_; 
v___x_6885_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__1));
v___x_6886_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6884_, v___x_6885_);
lean_dec(v___y_6884_);
if (v___x_6886_ == 0)
{
lean_dec(v_s_6882_);
return v___x_6886_;
}
else
{
lean_object* v___x_6887_; lean_object* v___x_6888_; lean_object* v___x_6889_; uint8_t v___x_6890_; 
v___x_6887_ = lean_unsigned_to_nat(4u);
v___x_6888_ = lean_nat_add(v_s_6882_, v___x_6887_);
lean_dec(v_s_6882_);
v___x_6889_ = lean_byte_array_size(v_array_6879_);
v___x_6890_ = lean_nat_dec_lt(v___x_6888_, v___x_6889_);
if (v___x_6890_ == 0)
{
lean_object* v___x_6891_; 
lean_dec(v___x_6888_);
v___x_6891_ = lean_box(0);
v___y_6876_ = v___x_6891_;
goto v___jp_6875_;
}
else
{
uint8_t v___x_6892_; lean_object* v___x_6893_; lean_object* v___x_6894_; 
v___x_6892_ = lean_byte_array_fget(v_array_6879_, v___x_6888_);
lean_dec(v___x_6888_);
v___x_6893_ = lean_box(v___x_6892_);
v___x_6894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6894_, 0, v___x_6893_);
v___y_6876_ = v___x_6894_;
goto v___jp_6875_;
}
}
}
v___jp_6895_:
{
lean_object* v___x_6897_; uint8_t v___x_6898_; 
v___x_6897_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__2));
v___x_6898_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6896_, v___x_6897_);
lean_dec(v___y_6896_);
if (v___x_6898_ == 0)
{
lean_dec(v_s_6882_);
return v___x_6898_;
}
else
{
lean_object* v___x_6899_; lean_object* v___x_6900_; lean_object* v___x_6901_; uint8_t v___x_6902_; 
v___x_6899_ = lean_unsigned_to_nat(3u);
v___x_6900_ = lean_nat_add(v_s_6882_, v___x_6899_);
v___x_6901_ = lean_byte_array_size(v_array_6879_);
v___x_6902_ = lean_nat_dec_lt(v___x_6900_, v___x_6901_);
if (v___x_6902_ == 0)
{
lean_object* v___x_6903_; 
lean_dec(v___x_6900_);
v___x_6903_ = lean_box(0);
v___y_6884_ = v___x_6903_;
goto v___jp_6883_;
}
else
{
uint8_t v___x_6904_; lean_object* v___x_6905_; lean_object* v___x_6906_; 
v___x_6904_ = lean_byte_array_fget(v_array_6879_, v___x_6900_);
lean_dec(v___x_6900_);
v___x_6905_ = lean_box(v___x_6904_);
v___x_6906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6906_, 0, v___x_6905_);
v___y_6884_ = v___x_6906_;
goto v___jp_6883_;
}
}
}
v___jp_6907_:
{
lean_object* v___x_6909_; uint8_t v___x_6910_; 
v___x_6909_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__3));
v___x_6910_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6908_, v___x_6909_);
lean_dec(v___y_6908_);
if (v___x_6910_ == 0)
{
lean_dec(v_s_6882_);
return v___x_6910_;
}
else
{
lean_object* v___x_6911_; lean_object* v___x_6912_; lean_object* v___x_6913_; uint8_t v___x_6914_; 
v___x_6911_ = lean_unsigned_to_nat(2u);
v___x_6912_ = lean_nat_add(v_s_6882_, v___x_6911_);
v___x_6913_ = lean_byte_array_size(v_array_6879_);
v___x_6914_ = lean_nat_dec_lt(v___x_6912_, v___x_6913_);
if (v___x_6914_ == 0)
{
lean_object* v___x_6915_; 
lean_dec(v___x_6912_);
v___x_6915_ = lean_box(0);
v___y_6896_ = v___x_6915_;
goto v___jp_6895_;
}
else
{
uint8_t v___x_6916_; lean_object* v___x_6917_; lean_object* v___x_6918_; 
v___x_6916_ = lean_byte_array_fget(v_array_6879_, v___x_6912_);
lean_dec(v___x_6912_);
v___x_6917_ = lean_box(v___x_6916_);
v___x_6918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6918_, 0, v___x_6917_);
v___y_6896_ = v___x_6918_;
goto v___jp_6895_;
}
}
}
v___jp_6919_:
{
lean_object* v___x_6921_; uint8_t v___x_6922_; 
v___x_6921_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__4));
v___x_6922_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6920_, v___x_6921_);
lean_dec(v___y_6920_);
if (v___x_6922_ == 0)
{
lean_dec(v_s_6882_);
return v___x_6922_;
}
else
{
lean_object* v___x_6923_; lean_object* v___x_6924_; lean_object* v___x_6925_; uint8_t v___x_6926_; 
v___x_6923_ = lean_unsigned_to_nat(1u);
v___x_6924_ = lean_nat_add(v_s_6882_, v___x_6923_);
v___x_6925_ = lean_byte_array_size(v_array_6879_);
v___x_6926_ = lean_nat_dec_lt(v___x_6924_, v___x_6925_);
if (v___x_6926_ == 0)
{
lean_object* v___x_6927_; 
lean_dec(v___x_6924_);
v___x_6927_ = lean_box(0);
v___y_6908_ = v___x_6927_;
goto v___jp_6907_;
}
else
{
uint8_t v___x_6928_; lean_object* v___x_6929_; lean_object* v___x_6930_; 
v___x_6928_ = lean_byte_array_fget(v_array_6879_, v___x_6924_);
lean_dec(v___x_6924_);
v___x_6929_ = lean_box(v___x_6928_);
v___x_6930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6930_, 0, v___x_6929_);
v___y_6908_ = v___x_6930_;
goto v___jp_6907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object* v_config_6937_, lean_object* v_input_6938_){
_start:
{
uint8_t v_res_6939_; lean_object* v_r_6940_; 
v_res_6939_ = l_Std_Http_Protocol_H1_startsWithHead(v_config_6937_, v_input_6938_);
lean_dec_ref(v_input_6938_);
lean_dec_ref(v_config_6937_);
v_r_6940_ = lean_box(v_res_6939_);
return v_r_6940_;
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
