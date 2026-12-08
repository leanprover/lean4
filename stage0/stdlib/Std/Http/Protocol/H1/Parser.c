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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter___redArg(lean_object* v_____do__lift_199_, lean_object* v_h__1_200_, lean_object* v_h__2_201_){
_start:
{
if (lean_obj_tag(v_____do__lift_199_) == 0)
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec(v_h__2_201_);
v___x_202_ = lean_box(0);
v___x_203_ = lean_apply_1(v_h__1_200_, v___x_202_);
return v___x_203_;
}
else
{
lean_object* v_val_204_; lean_object* v___x_205_; 
lean_dec(v_h__1_200_);
v_val_204_ = lean_ctor_get(v_____do__lift_199_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v_____do__lift_199_, 1);
v___x_205_ = lean_apply_1(v_h__2_201_, v_val_204_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter(lean_object* v_00_u03b1_206_, lean_object* v_motive_207_, lean_object* v_____do__lift_208_, lean_object* v_h__1_209_, lean_object* v_h__2_210_){
_start:
{
if (lean_obj_tag(v_____do__lift_208_) == 0)
{
lean_object* v___x_211_; lean_object* v___x_212_; 
lean_dec(v_h__2_210_);
v___x_211_ = lean_box(0);
v___x_212_ = lean_apply_1(v_h__1_209_, v___x_211_);
return v___x_212_;
}
else
{
lean_object* v_val_213_; lean_object* v___x_214_; 
lean_dec(v_h__1_209_);
v_val_213_ = lean_ctor_get(v_____do__lift_208_, 0);
lean_inc(v_val_213_);
lean_dec_ref_known(v_____do__lift_208_, 1);
v___x_214_ = lean_apply_1(v_h__2_210_, v_val_213_);
return v___x_214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(lean_object* v_parser_217_, lean_object* v_maxCount_218_, lean_object* v_a_219_){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0));
v___x_221_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_217_, v_maxCount_218_, v___x_220_, v_a_219_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___boxed(lean_object* v_parser_222_, lean_object* v_maxCount_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v_parser_222_, v_maxCount_223_, v_a_224_);
lean_dec(v_maxCount_223_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(lean_object* v_00_u03b1_226_, lean_object* v_parser_227_, lean_object* v_maxCount_228_, lean_object* v_a_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v_parser_227_, v_maxCount_228_, v_a_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___boxed(lean_object* v_00_u03b1_231_, lean_object* v_parser_232_, lean_object* v_maxCount_233_, lean_object* v_a_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(v_00_u03b1_231_, v_parser_232_, v_maxCount_233_, v_a_234_);
lean_dec(v_maxCount_233_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(lean_object* v_x_239_, lean_object* v_a_240_){
_start:
{
if (lean_obj_tag(v_x_239_) == 1)
{
lean_object* v_val_241_; lean_object* v___x_242_; 
v_val_241_ = lean_ctor_get(v_x_239_, 0);
lean_inc(v_val_241_);
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v_a_240_);
lean_ctor_set(v___x_242_, 1, v_val_241_);
return v___x_242_;
}
else
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1));
v___x_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_244_, 0, v_a_240_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
return v___x_244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___boxed(lean_object* v_x_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_245_, v_a_246_);
lean_dec(v_x_245_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(lean_object* v_00_u03b1_248_, lean_object* v_x_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_249_, v_a_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___boxed(lean_object* v_00_u03b1_252_, lean_object* v_x_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(v_00_u03b1_252_, v_x_253_, v_a_254_);
lean_dec(v_x_253_);
return v_res_255_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(lean_object* v_p_256_, lean_object* v_a_257_, size_t v_i_258_, size_t v_stop_259_){
_start:
{
uint8_t v___x_260_; 
v___x_260_ = lean_usize_dec_lt(v_i_258_, v_stop_259_);
if (v___x_260_ == 0)
{
lean_dec_ref(v_p_256_);
return v_i_258_;
}
else
{
uint8_t v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_261_ = lean_byte_array_uget(v_a_257_, v_i_258_);
v___x_262_ = lean_box(v___x_261_);
lean_inc_ref(v_p_256_);
v___x_263_ = lean_apply_1(v_p_256_, v___x_262_);
v___x_264_ = lean_unbox(v___x_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v_p_256_);
return v_i_258_;
}
else
{
size_t v___x_265_; size_t v___x_266_; 
v___x_265_ = ((size_t)1ULL);
v___x_266_ = lean_usize_add(v_i_258_, v___x_265_);
v_i_258_ = v___x_266_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg___boxed(lean_object* v_p_268_, lean_object* v_a_269_, lean_object* v_i_270_, lean_object* v_stop_271_){
_start:
{
size_t v_i_boxed_272_; size_t v_stop_boxed_273_; size_t v_res_274_; lean_object* v_r_275_; 
v_i_boxed_272_ = lean_unbox_usize(v_i_270_);
lean_dec(v_i_270_);
v_stop_boxed_273_ = lean_unbox_usize(v_stop_271_);
lean_dec(v_stop_271_);
v_res_274_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_268_, v_a_269_, v_i_boxed_272_, v_stop_boxed_273_);
lean_dec_ref(v_a_269_);
v_r_275_ = lean_box_usize(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(lean_object* v_p_276_, lean_object* v_a_277_, size_t v_i_278_, size_t v_stop_279_, lean_object* v_hs_280_){
_start:
{
size_t v___x_281_; 
v___x_281_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_276_, v_a_277_, v_i_278_, v_stop_279_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___boxed(lean_object* v_p_282_, lean_object* v_a_283_, lean_object* v_i_284_, lean_object* v_stop_285_, lean_object* v_hs_286_){
_start:
{
size_t v_i_boxed_287_; size_t v_stop_boxed_288_; size_t v_res_289_; lean_object* v_r_290_; 
v_i_boxed_287_ = lean_unbox_usize(v_i_284_);
lean_dec(v_i_284_);
v_stop_boxed_288_ = lean_unbox_usize(v_stop_285_);
lean_dec(v_stop_285_);
v_res_289_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(v_p_282_, v_a_283_, v_i_boxed_287_, v_stop_boxed_288_, v_hs_286_);
lean_dec_ref(v_a_283_);
v_r_290_ = lean_box_usize(v_res_289_);
return v_r_290_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_291_ = l_System_Platform_numBits;
v___x_292_ = lean_unsigned_to_nat(2u);
v___x_293_ = lean_nat_pow(v___x_292_, v___x_291_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(lean_object* v_p_294_, lean_object* v_a_295_, lean_object* v_i_296_, lean_object* v_stop_297_){
_start:
{
lean_object* v___y_299_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = lean_byte_array_size(v_a_295_);
v___x_308_ = lean_nat_dec_le(v_stop_297_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec(v_stop_297_);
v___y_299_ = v___x_307_;
goto v___jp_298_;
}
else
{
v___y_299_ = v_stop_297_;
goto v___jp_298_;
}
v___jp_298_:
{
uint8_t v___x_300_; 
v___x_300_ = lean_nat_dec_le(v_i_296_, v___y_299_);
if (v___x_300_ == 0)
{
lean_dec(v___y_299_);
lean_dec_ref(v_p_294_);
lean_inc(v_i_296_);
return v_i_296_;
}
else
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_302_ = lean_nat_dec_lt(v___y_299_, v___x_301_);
if (v___x_302_ == 0)
{
lean_dec(v___y_299_);
lean_dec_ref(v_p_294_);
lean_inc(v_i_296_);
return v_i_296_;
}
else
{
size_t v___x_303_; size_t v___x_304_; size_t v___x_305_; lean_object* v___x_306_; 
v___x_303_ = lean_usize_of_nat(v_i_296_);
v___x_304_ = lean_usize_of_nat(v___y_299_);
lean_dec(v___y_299_);
v___x_305_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_294_, v_a_295_, v___x_303_, v___x_304_);
v___x_306_ = lean_usize_to_nat(v___x_305_);
return v___x_306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___boxed(lean_object* v_p_309_, lean_object* v_a_310_, lean_object* v_i_311_, lean_object* v_stop_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(v_p_309_, v_a_310_, v_i_311_, v_stop_312_);
lean_dec(v_i_311_);
lean_dec_ref(v_a_310_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(lean_object* v_p_314_, lean_object* v_limit_315_, lean_object* v_it_316_){
_start:
{
lean_object* v_array_317_; lean_object* v_idx_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_362_; 
v_array_317_ = lean_ctor_get(v_it_316_, 0);
v_idx_318_ = lean_ctor_get(v_it_316_, 1);
v_isSharedCheck_362_ = !lean_is_exclusive(v_it_316_);
if (v_isSharedCheck_362_ == 0)
{
v___x_320_ = v_it_316_;
v_isShared_321_ = v_isSharedCheck_362_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_idx_318_);
lean_inc(v_array_317_);
lean_dec(v_it_316_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_362_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___y_323_; lean_object* v_lower_324_; lean_object* v_upper_325_; lean_object* v___y_329_; lean_object* v___y_330_; lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v___y_335_; lean_object* v_stop_342_; lean_object* v___y_344_; lean_object* v___y_352_; lean_object* v___x_360_; uint8_t v___x_361_; 
v_stop_342_ = lean_nat_add(v_idx_318_, v_limit_315_);
v___x_360_ = lean_byte_array_size(v_array_317_);
v___x_361_ = lean_nat_dec_le(v_stop_342_, v___x_360_);
if (v___x_361_ == 0)
{
v___y_352_ = v___x_360_;
goto v___jp_351_;
}
else
{
lean_inc(v_stop_342_);
v___y_352_ = v_stop_342_;
goto v___jp_351_;
}
v___jp_322_:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = l_ByteArray_toByteSlice(v_array_317_, v_lower_324_, v_upper_325_);
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v___y_323_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
return v___x_327_;
}
v___jp_328_:
{
uint8_t v___x_333_; 
v___x_333_ = lean_nat_dec_le(v___y_329_, v___y_330_);
if (v___x_333_ == 0)
{
lean_dec(v___y_329_);
v___y_323_ = v___y_331_;
v_lower_324_ = v___y_332_;
v_upper_325_ = v___y_330_;
goto v___jp_322_;
}
else
{
lean_dec(v___y_330_);
v___y_323_ = v___y_331_;
v_lower_324_ = v___y_332_;
v_upper_325_ = v___y_329_;
goto v___jp_322_;
}
}
v___jp_334_:
{
lean_object* v___x_337_; 
lean_inc(v___y_335_);
lean_inc_ref(v_array_317_);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 1, v___y_335_);
v___x_337_ = v___x_320_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_array_317_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___y_335_);
v___x_337_ = v_reuseFailAlloc_341_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; 
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_byte_array_size(v_array_317_);
v___x_340_ = lean_nat_dec_le(v_idx_318_, v___x_338_);
if (v___x_340_ == 0)
{
v___y_329_ = v___y_335_;
v___y_330_ = v___x_339_;
v___y_331_ = v___x_337_;
v___y_332_ = v_idx_318_;
goto v___jp_328_;
}
else
{
lean_dec(v_idx_318_);
v___y_329_ = v___y_335_;
v___y_330_ = v___x_339_;
v___y_331_ = v___x_337_;
v___y_332_ = v___x_338_;
goto v___jp_328_;
}
}
}
v___jp_343_:
{
lean_object* v___x_345_; uint8_t v___x_346_; 
v___x_345_ = lean_byte_array_size(v_array_317_);
v___x_346_ = lean_nat_dec_le(v___x_345_, v___y_344_);
if (v___x_346_ == 0)
{
lean_dec(v_stop_342_);
v___y_335_ = v___y_344_;
goto v___jp_334_;
}
else
{
uint8_t v___x_347_; 
v___x_347_ = lean_nat_dec_lt(v___y_344_, v_stop_342_);
lean_dec(v_stop_342_);
if (v___x_347_ == 0)
{
v___y_335_ = v___y_344_;
goto v___jp_334_;
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
lean_del_object(v___x_320_);
lean_dec(v_idx_318_);
v___x_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_348_, 0, v_array_317_);
lean_ctor_set(v___x_348_, 1, v___y_344_);
v___x_349_ = lean_box(0);
v___x_350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_348_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
return v___x_350_;
}
}
}
v___jp_351_:
{
uint8_t v___x_353_; 
v___x_353_ = lean_nat_dec_le(v_idx_318_, v___y_352_);
if (v___x_353_ == 0)
{
lean_dec(v___y_352_);
lean_dec_ref(v_p_314_);
lean_inc(v_idx_318_);
v___y_344_ = v_idx_318_;
goto v___jp_343_;
}
else
{
lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_354_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_355_ = lean_nat_dec_lt(v___y_352_, v___x_354_);
if (v___x_355_ == 0)
{
lean_dec(v___y_352_);
lean_dec_ref(v_p_314_);
lean_inc(v_idx_318_);
v___y_344_ = v_idx_318_;
goto v___jp_343_;
}
else
{
size_t v___x_356_; size_t v___x_357_; size_t v___x_358_; lean_object* v___x_359_; 
v___x_356_ = lean_usize_of_nat(v_idx_318_);
v___x_357_ = lean_usize_of_nat(v___y_352_);
lean_dec(v___y_352_);
v___x_358_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_314_, v_array_317_, v___x_356_, v___x_357_);
v___x_359_ = lean_usize_to_nat(v___x_358_);
v___y_344_ = v___x_359_;
goto v___jp_343_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo___boxed(lean_object* v_p_363_, lean_object* v_limit_364_, lean_object* v_it_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(v_p_363_, v_limit_364_, v_it_365_);
lean_dec(v_limit_364_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(lean_object* v_p_370_, lean_object* v_limit_371_, lean_object* v_it_372_){
_start:
{
lean_object* v_array_373_; lean_object* v_idx_374_; lean_object* v___y_376_; lean_object* v_lower_377_; lean_object* v_upper_378_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_388_; lean_object* v_stop_404_; lean_object* v___y_406_; lean_object* v___y_422_; lean_object* v___x_430_; uint8_t v___x_431_; 
v_array_373_ = lean_ctor_get(v_it_372_, 0);
v_idx_374_ = lean_ctor_get(v_it_372_, 1);
v_stop_404_ = lean_nat_add(v_idx_374_, v_limit_371_);
v___x_430_ = lean_byte_array_size(v_array_373_);
v___x_431_ = lean_nat_dec_le(v_stop_404_, v___x_430_);
if (v___x_431_ == 0)
{
v___y_422_ = v___x_430_;
goto v___jp_421_;
}
else
{
lean_inc(v_stop_404_);
v___y_422_ = v_stop_404_;
goto v___jp_421_;
}
v___jp_375_:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = l_ByteArray_toByteSlice(v_array_373_, v_lower_377_, v_upper_378_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v___y_376_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
return v___x_380_;
}
v___jp_381_:
{
uint8_t v___x_386_; 
v___x_386_ = lean_nat_dec_le(v___y_382_, v___y_383_);
if (v___x_386_ == 0)
{
lean_dec(v___y_382_);
v___y_376_ = v___y_384_;
v_lower_377_ = v___y_385_;
v_upper_378_ = v___y_383_;
goto v___jp_375_;
}
else
{
lean_dec(v___y_383_);
v___y_376_ = v___y_384_;
v_lower_377_ = v___y_385_;
v_upper_378_ = v___y_382_;
goto v___jp_375_;
}
}
v___jp_387_:
{
uint8_t v___x_389_; 
v___x_389_ = lean_nat_dec_eq(v___y_388_, v_idx_374_);
if (v___x_389_ == 0)
{
lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_399_; 
lean_inc(v_idx_374_);
lean_inc_ref(v_array_373_);
v_isSharedCheck_399_ = !lean_is_exclusive(v_it_372_);
if (v_isSharedCheck_399_ == 0)
{
lean_object* v_unused_400_; lean_object* v_unused_401_; 
v_unused_400_ = lean_ctor_get(v_it_372_, 1);
lean_dec(v_unused_400_);
v_unused_401_ = lean_ctor_get(v_it_372_, 0);
lean_dec(v_unused_401_);
v___x_391_ = v_it_372_;
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
else
{
lean_dec(v_it_372_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
lean_inc(v___y_388_);
lean_inc_ref(v_array_373_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v___y_388_);
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_array_373_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v___y_388_);
v___x_394_ = v_reuseFailAlloc_398_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_byte_array_size(v_array_373_);
v___x_397_ = lean_nat_dec_le(v_idx_374_, v___x_395_);
if (v___x_397_ == 0)
{
v___y_382_ = v___y_388_;
v___y_383_ = v___x_396_;
v___y_384_ = v___x_394_;
v___y_385_ = v_idx_374_;
goto v___jp_381_;
}
else
{
lean_dec(v_idx_374_);
v___y_382_ = v___y_388_;
v___y_383_ = v___x_396_;
v___y_384_ = v___x_394_;
v___y_385_ = v___x_395_;
goto v___jp_381_;
}
}
}
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; 
lean_dec(v___y_388_);
v___x_402_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_403_, 0, v_it_372_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
return v___x_403_;
}
}
v___jp_405_:
{
lean_object* v___x_407_; uint8_t v___x_408_; 
v___x_407_ = lean_byte_array_size(v_array_373_);
v___x_408_ = lean_nat_dec_le(v___x_407_, v___y_406_);
if (v___x_408_ == 0)
{
lean_dec(v_stop_404_);
v___y_388_ = v___y_406_;
goto v___jp_387_;
}
else
{
uint8_t v___x_409_; 
v___x_409_ = lean_nat_dec_lt(v___y_406_, v_stop_404_);
lean_dec(v_stop_404_);
if (v___x_409_ == 0)
{
v___y_388_ = v___y_406_;
goto v___jp_387_;
}
else
{
lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_418_; 
lean_inc_ref(v_array_373_);
v_isSharedCheck_418_ = !lean_is_exclusive(v_it_372_);
if (v_isSharedCheck_418_ == 0)
{
lean_object* v_unused_419_; lean_object* v_unused_420_; 
v_unused_419_ = lean_ctor_get(v_it_372_, 1);
lean_dec(v_unused_419_);
v_unused_420_ = lean_ctor_get(v_it_372_, 0);
lean_dec(v_unused_420_);
v___x_411_ = v_it_372_;
v_isShared_412_ = v_isSharedCheck_418_;
goto v_resetjp_410_;
}
else
{
lean_dec(v_it_372_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_418_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_414_; 
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 1, v___y_406_);
v___x_414_ = v___x_411_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_array_373_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v___y_406_);
v___x_414_ = v_reuseFailAlloc_417_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = lean_box(0);
v___x_416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
return v___x_416_;
}
}
}
}
}
v___jp_421_:
{
uint8_t v___x_423_; 
v___x_423_ = lean_nat_dec_le(v_idx_374_, v___y_422_);
if (v___x_423_ == 0)
{
lean_dec(v___y_422_);
lean_dec_ref(v_p_370_);
lean_inc(v_idx_374_);
v___y_406_ = v_idx_374_;
goto v___jp_405_;
}
else
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_425_ = lean_nat_dec_lt(v___y_422_, v___x_424_);
if (v___x_425_ == 0)
{
lean_dec(v___y_422_);
lean_dec_ref(v_p_370_);
lean_inc(v_idx_374_);
v___y_406_ = v_idx_374_;
goto v___jp_405_;
}
else
{
size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; lean_object* v___x_429_; 
v___x_426_ = lean_usize_of_nat(v_idx_374_);
v___x_427_ = lean_usize_of_nat(v___y_422_);
lean_dec(v___y_422_);
v___x_428_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_370_, v_array_373_, v___x_426_, v___x_427_);
v___x_429_ = lean_usize_to_nat(v___x_428_);
v___y_406_ = v___x_429_;
goto v___jp_405_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___boxed(lean_object* v_p_432_, lean_object* v_limit_433_, lean_object* v_it_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(v_p_432_, v_limit_433_, v_it_434_);
lean_dec(v_limit_433_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(lean_object* v_limit_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_array_439_; lean_object* v_idx_440_; lean_object* v___y_442_; lean_object* v_lower_443_; lean_object* v_upper_444_; lean_object* v___y_448_; lean_object* v___y_449_; lean_object* v___y_450_; lean_object* v___y_451_; lean_object* v___y_454_; lean_object* v___x_470_; lean_object* v_stop_471_; lean_object* v___y_473_; lean_object* v___y_489_; lean_object* v___x_497_; uint8_t v___x_498_; 
v_array_439_ = lean_ctor_get(v_a_438_, 0);
v_idx_440_ = lean_ctor_get(v_a_438_, 1);
v___x_470_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_471_ = lean_nat_add(v_idx_440_, v_limit_437_);
v___x_497_ = lean_byte_array_size(v_array_439_);
v___x_498_ = lean_nat_dec_le(v_stop_471_, v___x_497_);
if (v___x_498_ == 0)
{
v___y_489_ = v___x_497_;
goto v___jp_488_;
}
else
{
lean_inc(v_stop_471_);
v___y_489_ = v_stop_471_;
goto v___jp_488_;
}
v___jp_441_:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = l_ByteArray_toByteSlice(v_array_439_, v_lower_443_, v_upper_444_);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v___y_442_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
return v___x_446_;
}
v___jp_447_:
{
uint8_t v___x_452_; 
v___x_452_ = lean_nat_dec_le(v___y_448_, v___y_450_);
if (v___x_452_ == 0)
{
lean_dec(v___y_448_);
v___y_442_ = v___y_449_;
v_lower_443_ = v___y_451_;
v_upper_444_ = v___y_450_;
goto v___jp_441_;
}
else
{
lean_dec(v___y_450_);
v___y_442_ = v___y_449_;
v_lower_443_ = v___y_451_;
v_upper_444_ = v___y_448_;
goto v___jp_441_;
}
}
v___jp_453_:
{
uint8_t v___x_455_; 
v___x_455_ = lean_nat_dec_eq(v___y_454_, v_idx_440_);
if (v___x_455_ == 0)
{
lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_465_; 
lean_inc(v_idx_440_);
lean_inc_ref(v_array_439_);
v_isSharedCheck_465_ = !lean_is_exclusive(v_a_438_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; lean_object* v_unused_467_; 
v_unused_466_ = lean_ctor_get(v_a_438_, 1);
lean_dec(v_unused_466_);
v_unused_467_ = lean_ctor_get(v_a_438_, 0);
lean_dec(v_unused_467_);
v___x_457_ = v_a_438_;
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
else
{
lean_dec(v_a_438_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_460_; 
lean_inc(v___y_454_);
lean_inc_ref(v_array_439_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 1, v___y_454_);
v___x_460_ = v___x_457_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_array_439_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v___y_454_);
v___x_460_ = v_reuseFailAlloc_464_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_461_ = lean_unsigned_to_nat(0u);
v___x_462_ = lean_byte_array_size(v_array_439_);
v___x_463_ = lean_nat_dec_le(v_idx_440_, v___x_461_);
if (v___x_463_ == 0)
{
v___y_448_ = v___y_454_;
v___y_449_ = v___x_460_;
v___y_450_ = v___x_462_;
v___y_451_ = v_idx_440_;
goto v___jp_447_;
}
else
{
lean_dec(v_idx_440_);
v___y_448_ = v___y_454_;
v___y_449_ = v___x_460_;
v___y_450_ = v___x_462_;
v___y_451_ = v___x_461_;
goto v___jp_447_;
}
}
}
}
else
{
lean_object* v___x_468_; lean_object* v___x_469_; 
lean_dec(v___y_454_);
v___x_468_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_469_, 0, v_a_438_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
return v___x_469_;
}
}
v___jp_472_:
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = lean_byte_array_size(v_array_439_);
v___x_475_ = lean_nat_dec_le(v___x_474_, v___y_473_);
if (v___x_475_ == 0)
{
lean_dec(v_stop_471_);
v___y_454_ = v___y_473_;
goto v___jp_453_;
}
else
{
uint8_t v___x_476_; 
v___x_476_ = lean_nat_dec_lt(v___y_473_, v_stop_471_);
lean_dec(v_stop_471_);
if (v___x_476_ == 0)
{
v___y_454_ = v___y_473_;
goto v___jp_453_;
}
else
{
lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_485_; 
lean_inc_ref(v_array_439_);
v_isSharedCheck_485_ = !lean_is_exclusive(v_a_438_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; lean_object* v_unused_487_; 
v_unused_486_ = lean_ctor_get(v_a_438_, 1);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_a_438_, 0);
lean_dec(v_unused_487_);
v___x_478_ = v_a_438_;
v_isShared_479_ = v_isSharedCheck_485_;
goto v_resetjp_477_;
}
else
{
lean_dec(v_a_438_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_485_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 1, v___y_473_);
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_array_439_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v___y_473_);
v___x_481_ = v_reuseFailAlloc_484_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_box(0);
v___x_483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_481_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
return v___x_483_;
}
}
}
}
}
v___jp_488_:
{
uint8_t v___x_490_; 
v___x_490_ = lean_nat_dec_le(v_idx_440_, v___y_489_);
if (v___x_490_ == 0)
{
lean_dec(v___y_489_);
lean_inc(v_idx_440_);
v___y_473_ = v_idx_440_;
goto v___jp_472_;
}
else
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_492_ = lean_nat_dec_lt(v___y_489_, v___x_491_);
if (v___x_492_ == 0)
{
lean_dec(v___y_489_);
lean_inc(v_idx_440_);
v___y_473_ = v_idx_440_;
goto v___jp_472_;
}
else
{
size_t v___x_493_; size_t v___x_494_; size_t v___x_495_; lean_object* v___x_496_; 
v___x_493_ = lean_usize_of_nat(v_idx_440_);
v___x_494_ = lean_usize_of_nat(v___y_489_);
lean_dec(v___y_489_);
v___x_495_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_470_, v_array_439_, v___x_493_, v___x_494_);
v___x_496_ = lean_usize_to_nat(v___x_495_);
v___y_473_ = v___x_496_;
goto v___jp_472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___boxed(lean_object* v_limit_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(v_limit_499_, v_a_500_);
lean_dec(v_limit_499_);
return v_res_501_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1(void){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0));
v___x_504_ = lean_string_to_utf8(v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf(lean_object* v_a_505_){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_507_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_506_, v_a_505_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(lean_object* v_limits_511_, lean_object* v_a_512_, lean_object* v___y_513_){
_start:
{
lean_object* v_array_514_; lean_object* v_idx_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
v_array_514_ = lean_ctor_get(v___y_513_, 0);
v_idx_515_ = lean_ctor_get(v___y_513_, 1);
v___x_516_ = lean_byte_array_size(v_array_514_);
v___x_517_ = lean_nat_dec_lt(v_idx_515_, v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; 
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v___y_513_);
lean_ctor_set(v___x_518_, 1, v_a_512_);
return v___x_518_;
}
else
{
uint8_t v___x_519_; uint8_t v___x_520_; uint8_t v___x_521_; 
v___x_519_ = lean_byte_array_fget(v_array_514_, v_idx_515_);
v___x_520_ = 13;
v___x_521_ = lean_uint8_dec_eq(v___x_519_, v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; 
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___y_513_);
lean_ctor_set(v___x_522_, 1, v_a_512_);
return v___x_522_;
}
else
{
lean_object* v_maxLeadingEmptyLines_523_; uint8_t v___x_524_; 
v_maxLeadingEmptyLines_523_ = lean_ctor_get(v_limits_511_, 11);
v___x_524_ = lean_nat_dec_le(v_maxLeadingEmptyLines_523_, v_a_512_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_526_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_525_, v___y_513_);
if (lean_obj_tag(v___x_526_) == 0)
{
lean_object* v_pos_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v_pos_527_ = lean_ctor_get(v___x_526_, 0);
lean_inc(v_pos_527_);
lean_dec_ref_known(v___x_526_, 2);
v___x_528_ = lean_unsigned_to_nat(1u);
v___x_529_ = lean_nat_add(v_a_512_, v___x_528_);
lean_dec(v_a_512_);
v_a_512_ = v___x_529_;
v___y_513_ = v_pos_527_;
goto _start;
}
else
{
lean_object* v_pos_531_; lean_object* v_err_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_539_; 
lean_dec(v_a_512_);
v_pos_531_ = lean_ctor_get(v___x_526_, 0);
v_err_532_ = lean_ctor_get(v___x_526_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_539_ == 0)
{
v___x_534_ = v___x_526_;
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_err_532_);
lean_inc(v_pos_531_);
lean_dec(v___x_526_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_539_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_pos_531_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_err_532_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; 
lean_dec(v_a_512_);
v___x_540_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1));
v___x_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_541_, 0, v___y_513_);
lean_ctor_set(v___x_541_, 1, v___x_540_);
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___boxed(lean_object* v_limits_542_, lean_object* v_a_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_542_, v_a_543_, v___y_544_);
lean_dec_ref(v_limits_542_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(lean_object* v_limits_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_count_548_; lean_object* v___x_549_; 
v_count_548_ = lean_unsigned_to_nat(0u);
v___x_549_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_546_, v_count_548_, v_a_547_);
if (lean_obj_tag(v___x_549_) == 0)
{
lean_object* v_pos_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_558_; 
v_pos_550_ = lean_ctor_get(v___x_549_, 0);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_549_);
if (v_isSharedCheck_558_ == 0)
{
lean_object* v_unused_559_; 
v_unused_559_ = lean_ctor_get(v___x_549_, 1);
lean_dec(v_unused_559_);
v___x_552_ = v___x_549_;
v_isShared_553_ = v_isSharedCheck_558_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_pos_550_);
lean_dec(v___x_549_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_558_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = lean_box(0);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v___x_554_);
v___x_556_ = v___x_552_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_pos_550_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
else
{
lean_object* v_pos_560_; lean_object* v_err_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_568_; 
v_pos_560_ = lean_ctor_get(v___x_549_, 0);
v_err_561_ = lean_ctor_get(v___x_549_, 1);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_549_);
if (v_isSharedCheck_568_ == 0)
{
v___x_563_ = v___x_549_;
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_err_561_);
lean_inc(v_pos_560_);
lean_dec(v___x_549_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_566_; 
if (v_isShared_564_ == 0)
{
v___x_566_ = v___x_563_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_pos_560_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_err_561_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines___boxed(lean_object* v_limits_569_, lean_object* v_a_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_569_, v_a_570_);
lean_dec_ref(v_limits_569_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(lean_object* v_limits_572_, lean_object* v_inst_573_, lean_object* v_a_574_, lean_object* v___y_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_572_, v_a_574_, v___y_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___boxed(lean_object* v_limits_577_, lean_object* v_inst_578_, lean_object* v_a_579_, lean_object* v___y_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(v_limits_577_, v_inst_578_, v_a_579_, v___y_580_);
lean_dec_ref(v_limits_577_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp(lean_object* v_a_585_){
_start:
{
lean_object* v_array_586_; lean_object* v_idx_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v_array_586_ = lean_ctor_get(v_a_585_, 0);
v_idx_587_ = lean_ctor_get(v_a_585_, 1);
v___x_588_ = lean_byte_array_size(v_array_586_);
v___x_589_ = lean_nat_dec_lt(v_idx_587_, v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_box(0);
v___x_591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_591_, 0, v_a_585_);
lean_ctor_set(v___x_591_, 1, v___x_590_);
return v___x_591_;
}
else
{
uint8_t v___x_592_; uint8_t v_got_593_; uint8_t v___x_594_; 
v___x_592_ = 32;
v_got_593_ = lean_byte_array_fget(v_array_586_, v_idx_587_);
v___x_594_ = lean_uint8_dec_eq(v_got_593_, v___x_592_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v_a_585_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
return v___x_596_;
}
else
{
lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_607_; 
lean_inc(v_idx_587_);
lean_inc_ref(v_array_586_);
v_isSharedCheck_607_ = !lean_is_exclusive(v_a_585_);
if (v_isSharedCheck_607_ == 0)
{
lean_object* v_unused_608_; lean_object* v_unused_609_; 
v_unused_608_ = lean_ctor_get(v_a_585_, 1);
lean_dec(v_unused_608_);
v_unused_609_ = lean_ctor_get(v_a_585_, 0);
lean_dec(v_unused_609_);
v___x_598_ = v_a_585_;
v_isShared_599_ = v_isSharedCheck_607_;
goto v_resetjp_597_;
}
else
{
lean_dec(v_a_585_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_607_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_add(v_idx_587_, v___x_600_);
lean_dec(v_idx_587_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 1, v___x_601_);
v___x_603_ = v___x_598_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_array_586_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v___x_601_);
v___x_603_ = v_reuseFailAlloc_606_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = lean_box(0);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_603_);
lean_ctor_set(v___x_605_, 1, v___x_604_);
return v___x_605_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(lean_object* v_limits_614_, lean_object* v_a_615_){
_start:
{
lean_object* v_pos_617_; lean_object* v_pos_621_; lean_object* v_maxSpaceSequence_624_; lean_object* v_array_625_; lean_object* v_idx_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_664_; 
v_maxSpaceSequence_624_ = lean_ctor_get(v_limits_614_, 10);
v_array_625_ = lean_ctor_get(v_a_615_, 0);
v_idx_626_ = lean_ctor_get(v_a_615_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v_a_615_);
if (v_isSharedCheck_664_ == 0)
{
v___x_628_ = v_a_615_;
v_isShared_629_ = v_isSharedCheck_664_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_idx_626_);
lean_inc(v_array_625_);
lean_dec(v_a_615_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_664_;
goto v_resetjp_627_;
}
v___jp_616_:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_619_, 0, v_pos_617_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
return v___x_619_;
}
v___jp_620_:
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = lean_box(0);
v___x_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_623_, 0, v_pos_621_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
return v___x_623_;
}
v_resetjp_627_:
{
lean_object* v___y_631_; lean_object* v___x_643_; lean_object* v_stop_644_; lean_object* v___y_646_; lean_object* v___y_654_; lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_643_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_644_ = lean_nat_add(v_idx_626_, v_maxSpaceSequence_624_);
v___x_662_ = lean_byte_array_size(v_array_625_);
v___x_663_ = lean_nat_dec_le(v_stop_644_, v___x_662_);
if (v___x_663_ == 0)
{
v___y_654_ = v___x_662_;
goto v___jp_653_;
}
else
{
lean_inc(v_stop_644_);
v___y_654_ = v_stop_644_;
goto v___jp_653_;
}
v___jp_630_:
{
lean_object* v___x_633_; 
lean_inc(v___y_631_);
lean_inc_ref(v_array_625_);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 1, v___y_631_);
v___x_633_ = v___x_628_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_array_625_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v___y_631_);
v___x_633_ = v_reuseFailAlloc_642_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_634_ = lean_byte_array_size(v_array_625_);
v___x_635_ = lean_nat_dec_lt(v___y_631_, v___x_634_);
if (v___x_635_ == 0)
{
lean_dec(v___y_631_);
lean_dec_ref(v_array_625_);
v_pos_621_ = v___x_633_;
goto v___jp_620_;
}
else
{
uint8_t v___x_636_; uint32_t v___x_637_; uint32_t v___x_638_; uint8_t v___x_639_; 
v___x_636_ = lean_byte_array_fget(v_array_625_, v___y_631_);
lean_dec(v___y_631_);
lean_dec_ref(v_array_625_);
v___x_637_ = lean_uint8_to_uint32(v___x_636_);
v___x_638_ = 32;
v___x_639_ = lean_uint32_dec_eq(v___x_637_, v___x_638_);
if (v___x_639_ == 0)
{
uint32_t v___x_640_; uint8_t v___x_641_; 
v___x_640_ = 9;
v___x_641_ = lean_uint32_dec_eq(v___x_637_, v___x_640_);
if (v___x_641_ == 0)
{
v_pos_621_ = v___x_633_;
goto v___jp_620_;
}
else
{
v_pos_617_ = v___x_633_;
goto v___jp_616_;
}
}
else
{
v_pos_617_ = v___x_633_;
goto v___jp_616_;
}
}
}
}
v___jp_645_:
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = lean_byte_array_size(v_array_625_);
v___x_648_ = lean_nat_dec_le(v___x_647_, v___y_646_);
if (v___x_648_ == 0)
{
lean_dec(v_stop_644_);
v___y_631_ = v___y_646_;
goto v___jp_630_;
}
else
{
uint8_t v___x_649_; 
v___x_649_ = lean_nat_dec_lt(v___y_646_, v_stop_644_);
lean_dec(v_stop_644_);
if (v___x_649_ == 0)
{
v___y_631_ = v___y_646_;
goto v___jp_630_;
}
else
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
lean_del_object(v___x_628_);
v___x_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_650_, 0, v_array_625_);
lean_ctor_set(v___x_650_, 1, v___y_646_);
v___x_651_ = lean_box(0);
v___x_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_650_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
return v___x_652_;
}
}
}
v___jp_653_:
{
uint8_t v___x_655_; 
v___x_655_ = lean_nat_dec_le(v_idx_626_, v___y_654_);
if (v___x_655_ == 0)
{
lean_dec(v___y_654_);
v___y_646_ = v_idx_626_;
goto v___jp_645_;
}
else
{
lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_656_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_657_ = lean_nat_dec_lt(v___y_654_, v___x_656_);
if (v___x_657_ == 0)
{
lean_dec(v___y_654_);
v___y_646_ = v_idx_626_;
goto v___jp_645_;
}
else
{
size_t v___x_658_; size_t v___x_659_; size_t v___x_660_; lean_object* v___x_661_; 
v___x_658_ = lean_usize_of_nat(v_idx_626_);
lean_dec(v_idx_626_);
v___x_659_ = lean_usize_of_nat(v___y_654_);
lean_dec(v___y_654_);
v___x_660_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_643_, v_array_625_, v___x_658_, v___x_659_);
v___x_661_ = lean_usize_to_nat(v___x_660_);
v___y_646_ = v___x_661_;
goto v___jp_645_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___boxed(lean_object* v_limits_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(v_limits_665_, v_a_666_);
lean_dec_ref(v_limits_665_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(lean_object* v_a_669_){
_start:
{
lean_object* v_array_670_; lean_object* v_idx_671_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_array_670_ = lean_ctor_get(v_a_669_, 0);
v_idx_671_ = lean_ctor_get(v_a_669_, 1);
v___x_672_ = lean_byte_array_size(v_array_670_);
v___x_673_ = lean_nat_dec_lt(v_idx_671_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = lean_box(0);
v___x_675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_675_, 0, v_a_669_);
lean_ctor_set(v___x_675_, 1, v___x_674_);
return v___x_675_;
}
else
{
lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_731_; 
lean_inc(v_idx_671_);
lean_inc_ref(v_array_670_);
v_isSharedCheck_731_ = !lean_is_exclusive(v_a_669_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; lean_object* v_unused_733_; 
v_unused_732_ = lean_ctor_get(v_a_669_, 1);
lean_dec(v_unused_732_);
v_unused_733_ = lean_ctor_get(v_a_669_, 0);
lean_dec(v_unused_733_);
v___x_677_ = v_a_669_;
v_isShared_678_ = v_isSharedCheck_731_;
goto v_resetjp_676_;
}
else
{
lean_dec(v_a_669_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_731_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
uint8_t v_c_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v_it_x27_683_; 
v_c_679_ = lean_byte_array_fget(v_array_670_, v_idx_671_);
v___x_680_ = lean_unsigned_to_nat(1u);
v___x_681_ = lean_nat_add(v_idx_671_, v___x_680_);
lean_dec(v_idx_671_);
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 1, v___x_681_);
v_it_x27_683_ = v___x_677_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_array_670_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v___x_681_);
v_it_x27_683_ = v_reuseFailAlloc_730_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
uint8_t v___x_726_; uint8_t v___x_727_; 
v___x_726_ = 48;
v___x_727_ = lean_uint8_dec_le(v___x_726_, v_c_679_);
if (v___x_727_ == 0)
{
goto v___jp_721_;
}
else
{
uint8_t v___x_728_; uint8_t v___x_729_; 
v___x_728_ = 57;
v___x_729_ = lean_uint8_dec_le(v_c_679_, v___x_728_);
if (v___x_729_ == 0)
{
goto v___jp_721_;
}
else
{
goto v___jp_701_;
}
}
v___jp_684_:
{
uint8_t v___x_685_; uint8_t v___x_686_; uint8_t v___x_687_; uint8_t v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_685_ = 97;
v___x_686_ = lean_uint8_sub(v_c_679_, v___x_685_);
v___x_687_ = 10;
v___x_688_ = lean_uint8_add(v___x_686_, v___x_687_);
v___x_689_ = lean_box(v___x_688_);
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v_it_x27_683_);
lean_ctor_set(v___x_690_, 1, v___x_689_);
return v___x_690_;
}
v___jp_691_:
{
uint8_t v___x_692_; uint8_t v___x_693_; 
v___x_692_ = 65;
v___x_693_ = lean_uint8_dec_le(v___x_692_, v_c_679_);
if (v___x_693_ == 0)
{
goto v___jp_684_;
}
else
{
uint8_t v___x_694_; uint8_t v___x_695_; 
v___x_694_ = 70;
v___x_695_ = lean_uint8_dec_le(v_c_679_, v___x_694_);
if (v___x_695_ == 0)
{
goto v___jp_684_;
}
else
{
uint8_t v___x_696_; uint8_t v___x_697_; uint8_t v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_696_ = lean_uint8_sub(v_c_679_, v___x_692_);
v___x_697_ = 10;
v___x_698_ = lean_uint8_add(v___x_696_, v___x_697_);
v___x_699_ = lean_box(v___x_698_);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v_it_x27_683_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
return v___x_700_;
}
}
}
v___jp_701_:
{
uint8_t v___x_702_; uint8_t v___x_703_; 
v___x_702_ = 48;
v___x_703_ = lean_uint8_dec_le(v___x_702_, v_c_679_);
if (v___x_703_ == 0)
{
goto v___jp_691_;
}
else
{
uint8_t v___x_704_; uint8_t v___x_705_; 
v___x_704_ = 57;
v___x_705_ = lean_uint8_dec_le(v_c_679_, v___x_704_);
if (v___x_705_ == 0)
{
goto v___jp_691_;
}
else
{
uint8_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_706_ = lean_uint8_sub(v_c_679_, v___x_702_);
v___x_707_ = lean_box(v___x_706_);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v_it_x27_683_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
return v___x_708_;
}
}
}
v___jp_709_:
{
lean_object* v___x_710_; uint32_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_710_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0));
v___x_711_ = lean_uint8_to_uint32(v_c_679_);
v___x_712_ = l_Char_quote(v___x_711_);
v___x_713_ = lean_string_append(v___x_710_, v___x_712_);
lean_dec_ref(v___x_712_);
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
v___x_715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_715_, 0, v_it_x27_683_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
return v___x_715_;
}
v___jp_716_:
{
uint8_t v___x_717_; uint8_t v___x_718_; 
v___x_717_ = 65;
v___x_718_ = lean_uint8_dec_le(v___x_717_, v_c_679_);
if (v___x_718_ == 0)
{
goto v___jp_709_;
}
else
{
uint8_t v___x_719_; uint8_t v___x_720_; 
v___x_719_ = 70;
v___x_720_ = lean_uint8_dec_le(v_c_679_, v___x_719_);
if (v___x_720_ == 0)
{
goto v___jp_709_;
}
else
{
goto v___jp_701_;
}
}
}
v___jp_721_:
{
uint8_t v___x_722_; uint8_t v___x_723_; 
v___x_722_ = 97;
v___x_723_ = lean_uint8_dec_le(v___x_722_, v_c_679_);
if (v___x_723_ == 0)
{
goto v___jp_716_;
}
else
{
uint8_t v___x_724_; uint8_t v___x_725_; 
v___x_724_ = 102;
v___x_725_ = lean_uint8_dec_le(v_c_679_, v___x_724_);
if (v___x_725_ == 0)
{
goto v___jp_716_;
}
else
{
goto v___jp_701_;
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
lean_object* v___x_734_; 
v___x_734_ = lean_unsigned_to_nat(16u);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(lean_object* v_acc_741_, lean_object* v_count_742_, lean_object* v_a_743_){
_start:
{
lean_object* v___x_744_; 
lean_inc_ref(v_a_743_);
v___x_744_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(v_a_743_);
if (lean_obj_tag(v___x_744_) == 0)
{
lean_object* v_pos_745_; lean_object* v_res_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_763_; 
lean_dec_ref(v_a_743_);
v_pos_745_ = lean_ctor_get(v___x_744_, 0);
v_res_746_ = lean_ctor_get(v___x_744_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_763_ == 0)
{
v___x_748_ = v___x_744_;
v_isShared_749_ = v_isSharedCheck_763_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_res_746_);
lean_inc(v_pos_745_);
lean_dec(v___x_744_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_763_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_750_ = lean_unsigned_to_nat(16u);
v___x_751_ = lean_unsigned_to_nat(1u);
v___x_752_ = lean_nat_add(v_count_742_, v___x_751_);
lean_dec(v_count_742_);
v___x_753_ = lean_nat_dec_lt(v___x_750_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; uint8_t v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
lean_del_object(v___x_748_);
v___x_754_ = lean_nat_mul(v_acc_741_, v___x_750_);
lean_dec(v_acc_741_);
v___x_755_ = lean_unbox(v_res_746_);
lean_dec(v_res_746_);
v___x_756_ = lean_uint8_to_nat(v___x_755_);
v___x_757_ = lean_nat_add(v___x_754_, v___x_756_);
lean_dec(v___x_754_);
v_acc_741_ = v___x_757_;
v_count_742_ = v___x_752_;
v_a_743_ = v_pos_745_;
goto _start;
}
else
{
lean_object* v___x_759_; lean_object* v___x_761_; 
lean_dec(v___x_752_);
lean_dec(v_res_746_);
lean_dec(v_acc_741_);
v___x_759_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1));
if (v_isShared_749_ == 0)
{
lean_ctor_set_tag(v___x_748_, 1);
lean_ctor_set(v___x_748_, 1, v___x_759_);
v___x_761_ = v___x_748_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_pos_745_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v___x_759_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
lean_object* v_err_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_789_; 
v_err_764_ = lean_ctor_get(v___x_744_, 1);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_789_ == 0)
{
lean_object* v_unused_790_; 
v_unused_790_ = lean_ctor_get(v___x_744_, 0);
lean_dec(v_unused_790_);
v___x_766_ = v___x_744_;
v_isShared_767_ = v_isSharedCheck_789_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_err_764_);
lean_dec(v___x_744_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_789_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v_array_768_; lean_object* v_idx_769_; uint8_t v___x_770_; 
v_array_768_ = lean_ctor_get(v_a_743_, 0);
v_idx_769_ = lean_ctor_get(v_a_743_, 1);
v___x_770_ = lean_nat_dec_eq(v_idx_769_, v_idx_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_772_; 
lean_dec(v_count_742_);
lean_dec(v_acc_741_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v_a_743_);
v___x_772_ = v___x_766_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_743_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_err_764_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v___x_774_; uint8_t v___x_775_; 
lean_dec(v_err_764_);
v___x_774_ = lean_unsigned_to_nat(0u);
v___x_775_ = lean_nat_dec_eq(v_count_742_, v___x_774_);
lean_dec(v_count_742_);
if (v___x_775_ == 0)
{
lean_object* v___x_777_; 
if (v_isShared_767_ == 0)
{
lean_ctor_set_tag(v___x_766_, 0);
lean_ctor_set(v___x_766_, 1, v_acc_741_);
lean_ctor_set(v___x_766_, 0, v_a_743_);
v___x_777_ = v___x_766_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_a_743_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_acc_741_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
else
{
lean_object* v___x_779_; uint8_t v___x_780_; 
lean_dec(v_acc_741_);
v___x_779_ = lean_byte_array_size(v_array_768_);
v___x_780_ = lean_nat_dec_lt(v_idx_769_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_781_ = lean_box(0);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 1, v___x_781_);
lean_ctor_set(v___x_766_, 0, v_a_743_);
v___x_783_ = v___x_766_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_a_743_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_781_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
else
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3));
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 1, v___x_785_);
lean_ctor_set(v___x_766_, 0, v_a_743_);
v___x_787_ = v___x_766_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_743_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter___redArg(lean_object* v_____do__lift_791_, lean_object* v_h__1_792_, lean_object* v_h__2_793_){
_start:
{
if (lean_obj_tag(v_____do__lift_791_) == 0)
{
lean_object* v___x_794_; lean_object* v___x_795_; 
lean_dec(v_h__1_792_);
v___x_794_ = lean_box(0);
v___x_795_ = lean_apply_1(v_h__2_793_, v___x_794_);
return v___x_795_;
}
else
{
lean_object* v_val_796_; lean_object* v___x_797_; 
lean_dec(v_h__2_793_);
v_val_796_ = lean_ctor_get(v_____do__lift_791_, 0);
lean_inc(v_val_796_);
lean_dec_ref_known(v_____do__lift_791_, 1);
v___x_797_ = lean_apply_1(v_h__1_792_, v_val_796_);
return v___x_797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter(lean_object* v_motive_798_, lean_object* v_____do__lift_799_, lean_object* v_h__1_800_, lean_object* v_h__2_801_){
_start:
{
if (lean_obj_tag(v_____do__lift_799_) == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v_h__1_800_);
v___x_802_ = lean_box(0);
v___x_803_ = lean_apply_1(v_h__2_801_, v___x_802_);
return v___x_803_;
}
else
{
lean_object* v_val_804_; lean_object* v___x_805_; 
lean_dec(v_h__2_801_);
v_val_804_ = lean_ctor_get(v_____do__lift_799_, 0);
lean_inc(v_val_804_);
lean_dec_ref_known(v_____do__lift_799_, 1);
v___x_805_ = lean_apply_1(v_h__1_800_, v_val_804_);
return v___x_805_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(uint8_t v_x_806_){
_start:
{
uint8_t v___x_807_; uint8_t v___x_808_; 
v___x_807_ = 48;
v___x_808_ = lean_uint8_dec_eq(v_x_806_, v___x_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0___boxed(lean_object* v_x_809_){
_start:
{
uint8_t v_x_760__boxed_810_; uint8_t v_res_811_; lean_object* v_r_812_; 
v_x_760__boxed_810_ = lean_unbox(v_x_809_);
v_res_811_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(v_x_760__boxed_810_);
v_r_812_ = lean_box(v_res_811_);
return v_r_812_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(lean_object* v_a_814_){
_start:
{
lean_object* v___f_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_snd_818_; lean_object* v_fst_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_886_; 
v___f_815_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0));
v___x_816_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_814_);
v___x_817_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_815_, v___x_816_, v_a_814_);
v_snd_818_ = lean_ctor_get(v___x_817_, 1);
v_fst_819_ = lean_ctor_get(v___x_817_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_886_ == 0)
{
v___x_821_ = v___x_817_;
v_isShared_822_ = v_isSharedCheck_886_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_snd_818_);
lean_inc(v_fst_819_);
lean_dec(v___x_817_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_886_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v_fst_823_; lean_object* v_snd_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_885_; 
v_fst_823_ = lean_ctor_get(v_snd_818_, 0);
v_snd_824_ = lean_ctor_get(v_snd_818_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v_snd_818_);
if (v_isSharedCheck_885_ == 0)
{
v___x_826_ = v_snd_818_;
v_isShared_827_ = v_isSharedCheck_885_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_snd_824_);
lean_inc(v_fst_823_);
lean_dec(v_snd_818_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_885_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
uint8_t v___y_829_; uint8_t v___y_842_; uint8_t v___x_848_; 
v___x_848_ = lean_unbox(v_snd_824_);
lean_dec(v_snd_824_);
if (v___x_848_ == 0)
{
lean_object* v_array_849_; lean_object* v_idx_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_880_; 
lean_del_object(v___x_821_);
v_array_849_ = lean_ctor_get(v_a_814_, 0);
v_idx_850_ = lean_ctor_get(v_a_814_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v_a_814_);
if (v_isSharedCheck_880_ == 0)
{
v___x_852_ = v_a_814_;
v_isShared_853_ = v_isSharedCheck_880_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_idx_850_);
lean_inc(v_array_849_);
lean_dec(v_a_814_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_880_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v_lower_855_; lean_object* v_upper_856_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___y_877_; uint8_t v___x_879_; 
v___x_874_ = lean_nat_add(v_idx_850_, v_fst_819_);
lean_dec(v_fst_819_);
v___x_875_ = lean_byte_array_size(v_array_849_);
v___x_879_ = lean_nat_dec_le(v_idx_850_, v___x_816_);
if (v___x_879_ == 0)
{
v___y_877_ = v_idx_850_;
goto v___jp_876_;
}
else
{
lean_dec(v_idx_850_);
v___y_877_ = v___x_816_;
goto v___jp_876_;
}
v___jp_854_:
{
lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_857_ = l_ByteArray_toByteSlice(v_array_849_, v_lower_855_, v_upper_856_);
v___x_858_ = l_ByteSlice_size(v___x_857_);
lean_dec_ref(v___x_857_);
v___x_859_ = lean_nat_dec_lt(v___x_816_, v___x_858_);
lean_dec(v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; 
lean_del_object(v___x_852_);
lean_del_object(v___x_826_);
v___x_860_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_816_, v___x_816_, v_fst_823_);
return v___x_860_;
}
else
{
lean_object* v_array_861_; lean_object* v_idx_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v_array_861_ = lean_ctor_get(v_fst_823_, 0);
v_idx_862_ = lean_ctor_get(v_fst_823_, 1);
v___x_863_ = lean_byte_array_size(v_array_861_);
v___x_864_ = lean_nat_dec_lt(v_idx_862_, v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_866_; 
lean_del_object(v___x_826_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 1, v___x_816_);
lean_ctor_set(v___x_852_, 0, v_fst_823_);
v___x_866_ = v___x_852_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_fst_823_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v___x_816_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
else
{
uint8_t v___x_868_; uint8_t v___x_869_; uint8_t v___x_870_; 
lean_del_object(v___x_852_);
v___x_868_ = lean_byte_array_fget(v_array_861_, v_idx_862_);
v___x_869_ = 48;
v___x_870_ = lean_uint8_dec_le(v___x_869_, v___x_868_);
if (v___x_870_ == 0)
{
v___y_842_ = v___x_868_;
goto v___jp_841_;
}
else
{
uint8_t v___x_871_; uint8_t v___x_872_; 
v___x_871_ = 57;
v___x_872_ = lean_uint8_dec_le(v___x_868_, v___x_871_);
if (v___x_872_ == 0)
{
v___y_842_ = v___x_868_;
goto v___jp_841_;
}
else
{
lean_object* v___x_873_; 
lean_del_object(v___x_826_);
v___x_873_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_816_, v___x_816_, v_fst_823_);
return v___x_873_;
}
}
}
}
}
v___jp_876_:
{
uint8_t v___x_878_; 
v___x_878_ = lean_nat_dec_le(v___x_874_, v___x_875_);
if (v___x_878_ == 0)
{
lean_dec(v___x_874_);
v_lower_855_ = v___y_877_;
v_upper_856_ = v___x_875_;
goto v___jp_854_;
}
else
{
v_lower_855_ = v___y_877_;
v_upper_856_ = v___x_874_;
goto v___jp_854_;
}
}
}
}
else
{
lean_object* v___x_881_; lean_object* v___x_883_; 
lean_del_object(v___x_826_);
lean_dec(v_fst_819_);
lean_dec_ref(v_a_814_);
v___x_881_ = lean_box(0);
if (v_isShared_822_ == 0)
{
lean_ctor_set_tag(v___x_821_, 1);
lean_ctor_set(v___x_821_, 1, v___x_881_);
lean_ctor_set(v___x_821_, 0, v_fst_823_);
v___x_883_ = v___x_821_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_fst_823_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
v___jp_828_:
{
uint8_t v___x_830_; uint8_t v___x_831_; 
v___x_830_ = 65;
v___x_831_ = lean_uint8_dec_le(v___x_830_, v___y_829_);
if (v___x_831_ == 0)
{
lean_object* v___x_833_; 
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 1, v___x_816_);
v___x_833_ = v___x_826_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_fst_823_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v___x_816_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
else
{
uint8_t v___x_835_; uint8_t v___x_836_; 
v___x_835_ = 70;
v___x_836_ = lean_uint8_dec_le(v___y_829_, v___x_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_838_; 
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 1, v___x_816_);
v___x_838_ = v___x_826_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_fst_823_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v___x_816_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
else
{
lean_object* v___x_840_; 
lean_del_object(v___x_826_);
v___x_840_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_816_, v___x_816_, v_fst_823_);
return v___x_840_;
}
}
}
v___jp_841_:
{
uint8_t v___x_843_; uint8_t v___x_844_; 
v___x_843_ = 97;
v___x_844_ = lean_uint8_dec_le(v___x_843_, v___y_842_);
if (v___x_844_ == 0)
{
v___y_829_ = v___y_842_;
goto v___jp_828_;
}
else
{
uint8_t v___x_845_; uint8_t v___x_846_; 
v___x_845_ = 102;
v___x_846_ = lean_uint8_dec_le(v___y_842_, v___x_845_);
if (v___x_846_ == 0)
{
v___y_829_ = v___y_842_;
goto v___jp_828_;
}
else
{
lean_object* v___x_847_; 
lean_del_object(v___x_826_);
v___x_847_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_816_, v___x_816_, v_fst_823_);
return v___x_847_;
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
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0));
v___x_889_ = lean_string_to_utf8(v___x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(lean_object* v_a_896_){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1);
v___x_898_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_897_, v_a_896_);
if (lean_obj_tag(v___x_898_) == 0)
{
lean_object* v_pos_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_960_; 
v_pos_899_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_960_ == 0)
{
lean_object* v_unused_961_; 
v_unused_961_ = lean_ctor_get(v___x_898_, 1);
lean_dec(v_unused_961_);
v___x_901_ = v___x_898_;
v_isShared_902_ = v_isSharedCheck_960_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_pos_899_);
lean_dec(v___x_898_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_960_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v_array_908_; lean_object* v_idx_909_; lean_object* v___x_910_; uint8_t v___x_911_; 
v_array_908_ = lean_ctor_get(v_pos_899_, 0);
v_idx_909_ = lean_ctor_get(v_pos_899_, 1);
v___x_910_ = lean_byte_array_size(v_array_908_);
v___x_911_ = lean_nat_dec_lt(v_idx_909_, v___x_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; 
lean_del_object(v___x_901_);
v___x_912_ = lean_box(0);
v___x_913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_913_, 0, v_pos_899_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
return v___x_913_;
}
else
{
uint8_t v_c_914_; uint8_t v___x_915_; uint8_t v___x_916_; 
v_c_914_ = lean_byte_array_fget(v_array_908_, v_idx_909_);
v___x_915_ = 48;
v___x_916_ = lean_uint8_dec_le(v___x_915_, v_c_914_);
if (v___x_916_ == 0)
{
goto v___jp_903_;
}
else
{
uint8_t v___x_917_; uint8_t v___x_918_; 
v___x_917_ = 57;
v___x_918_ = lean_uint8_dec_le(v_c_914_, v___x_917_);
if (v___x_918_ == 0)
{
goto v___jp_903_;
}
else
{
lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_957_; 
lean_inc(v_idx_909_);
lean_inc_ref(v_array_908_);
lean_del_object(v___x_901_);
v_isSharedCheck_957_ = !lean_is_exclusive(v_pos_899_);
if (v_isSharedCheck_957_ == 0)
{
lean_object* v_unused_958_; lean_object* v_unused_959_; 
v_unused_958_ = lean_ctor_get(v_pos_899_, 1);
lean_dec(v_unused_958_);
v_unused_959_ = lean_ctor_get(v_pos_899_, 0);
lean_dec(v_unused_959_);
v___x_920_ = v_pos_899_;
v_isShared_921_ = v_isSharedCheck_957_;
goto v_resetjp_919_;
}
else
{
lean_dec(v_pos_899_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_957_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v_it_x27_925_; 
v___x_922_ = lean_unsigned_to_nat(1u);
v___x_923_ = lean_nat_add(v_idx_909_, v___x_922_);
lean_dec(v_idx_909_);
lean_inc(v___x_923_);
lean_inc_ref(v_array_908_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_923_);
v_it_x27_925_ = v___x_920_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v_array_908_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v___x_923_);
v_it_x27_925_ = v_reuseFailAlloc_956_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
uint8_t v___x_926_; 
v___x_926_ = lean_nat_dec_lt(v___x_923_, v___x_910_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___x_928_; 
lean_dec(v___x_923_);
lean_dec_ref(v_array_908_);
v___x_927_ = lean_box(0);
v___x_928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_928_, 0, v_it_x27_925_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
return v___x_928_;
}
else
{
uint8_t v___x_929_; uint8_t v_got_930_; uint8_t v___x_931_; 
v___x_929_ = 46;
v_got_930_ = lean_byte_array_fget(v_array_908_, v___x_923_);
v___x_931_ = lean_uint8_dec_eq(v_got_930_, v___x_929_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; 
lean_dec(v___x_923_);
lean_dec_ref(v_array_908_);
v___x_932_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5));
v___x_933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_933_, 0, v_it_x27_925_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
return v___x_933_;
}
else
{
lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v___x_939_; 
lean_dec_ref(v_it_x27_925_);
v___x_934_ = lean_nat_add(v___x_923_, v___x_922_);
lean_dec(v___x_923_);
lean_inc(v___x_934_);
lean_inc_ref(v_array_908_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v_array_908_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_939_ = lean_nat_dec_lt(v___x_934_, v___x_910_);
if (v___x_939_ == 0)
{
lean_object* v___x_940_; lean_object* v___x_941_; 
lean_dec(v___x_934_);
lean_dec_ref(v_array_908_);
v___x_940_ = lean_box(0);
v___x_941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_935_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
return v___x_941_;
}
else
{
uint8_t v_c_942_; uint8_t v___x_943_; 
v_c_942_ = lean_byte_array_fget(v_array_908_, v___x_934_);
v___x_943_ = lean_uint8_dec_le(v___x_915_, v_c_942_);
if (v___x_943_ == 0)
{
lean_dec(v___x_934_);
lean_dec_ref(v_array_908_);
goto v___jp_936_;
}
else
{
uint8_t v___x_944_; 
v___x_944_ = lean_uint8_dec_le(v_c_942_, v___x_917_);
if (v___x_944_ == 0)
{
lean_dec(v___x_934_);
lean_dec_ref(v_array_908_);
goto v___jp_936_;
}
else
{
lean_object* v___x_945_; uint32_t v___x_946_; lean_object* v___x_947_; lean_object* v_it_x27_948_; uint32_t v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
lean_dec_ref_known(v___x_935_, 2);
v___x_945_ = lean_unsigned_to_nat(48u);
v___x_946_ = lean_uint8_to_uint32(v_c_914_);
v___x_947_ = lean_nat_add(v___x_934_, v___x_922_);
lean_dec(v___x_934_);
v_it_x27_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_948_, 0, v_array_908_);
lean_ctor_set(v_it_x27_948_, 1, v___x_947_);
v___x_949_ = lean_uint8_to_uint32(v_c_942_);
v___x_950_ = lean_uint32_to_nat(v___x_946_);
v___x_951_ = lean_nat_sub(v___x_950_, v___x_945_);
lean_dec(v___x_950_);
v___x_952_ = lean_uint32_to_nat(v___x_949_);
v___x_953_ = lean_nat_sub(v___x_952_, v___x_945_);
lean_dec(v___x_952_);
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_951_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_it_x27_948_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
return v___x_955_;
}
}
}
v___jp_936_:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_935_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
return v___x_938_;
}
}
}
}
}
}
}
}
v___jp_903_:
{
lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_904_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
if (v_isShared_902_ == 0)
{
lean_ctor_set_tag(v___x_901_, 1);
lean_ctor_set(v___x_901_, 1, v___x_904_);
v___x_906_ = v___x_901_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_pos_899_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v___x_904_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
else
{
lean_object* v_pos_962_; lean_object* v_err_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
v_pos_962_ = lean_ctor_get(v___x_898_, 0);
v_err_963_ = lean_ctor_get(v___x_898_, 1);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_970_ == 0)
{
v___x_965_ = v___x_898_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_err_963_);
lean_inc(v_pos_962_);
lean_dec(v___x_898_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_pos_962_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_err_963_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersion(lean_object* v_a_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_971_);
if (lean_obj_tag(v___x_972_) == 0)
{
lean_object* v_res_973_; lean_object* v_pos_974_; lean_object* v_fst_975_; lean_object* v_snd_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v_res_973_ = lean_ctor_get(v___x_972_, 1);
lean_inc(v_res_973_);
v_pos_974_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_pos_974_);
lean_dec_ref_known(v___x_972_, 2);
v_fst_975_ = lean_ctor_get(v_res_973_, 0);
lean_inc(v_fst_975_);
v_snd_976_ = lean_ctor_get(v_res_973_, 1);
lean_inc(v_snd_976_);
lean_dec(v_res_973_);
v___x_977_ = l_Std_Http_Version_ofNumber_x3f(v_fst_975_, v_snd_976_);
lean_dec(v_snd_976_);
lean_dec(v_fst_975_);
v___x_978_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v___x_977_, v_pos_974_);
lean_dec(v___x_977_);
return v___x_978_;
}
else
{
lean_object* v_pos_979_; lean_object* v_err_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_987_; 
v_pos_979_ = lean_ctor_get(v___x_972_, 0);
v_err_980_ = lean_ctor_get(v___x_972_, 1);
v_isSharedCheck_987_ = !lean_is_exclusive(v___x_972_);
if (v_isSharedCheck_987_ == 0)
{
v___x_982_ = v___x_972_;
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_err_980_);
lean_inc(v_pos_979_);
lean_dec(v___x_972_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_987_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_985_; 
if (v_isShared_983_ == 0)
{
v___x_985_ = v___x_982_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_pos_979_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_err_980_);
v___x_985_ = v_reuseFailAlloc_986_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
return v___x_985_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_maxMethodLength(void){
_start:
{
lean_object* v___x_988_; 
v___x_988_ = lean_unsigned_to_nat(64u);
return v___x_988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(lean_object* v_as_1029_, size_t v_i_1030_, size_t v_stop_1031_, lean_object* v_b_1032_){
_start:
{
lean_object* v___y_1034_; uint8_t v___x_1038_; 
v___x_1038_ = lean_usize_dec_eq(v_i_1030_, v_stop_1031_);
if (v___x_1038_ == 0)
{
lean_object* v___x_1039_; lean_object* v___y_1041_; uint8_t v___x_1052_; 
v___x_1039_ = lean_array_uget_borrowed(v_as_1029_, v_i_1030_);
v___x_1052_ = lean_unbox(v___x_1039_);
switch(v___x_1052_)
{
case 0:
{
lean_object* v___x_1053_; 
v___x_1053_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0));
v___y_1041_ = v___x_1053_;
goto v___jp_1040_;
}
case 1:
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1));
v___y_1041_ = v___x_1054_;
goto v___jp_1040_;
}
case 2:
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2));
v___y_1041_ = v___x_1055_;
goto v___jp_1040_;
}
case 3:
{
lean_object* v___x_1056_; 
v___x_1056_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3));
v___y_1041_ = v___x_1056_;
goto v___jp_1040_;
}
case 4:
{
lean_object* v___x_1057_; 
v___x_1057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4));
v___y_1041_ = v___x_1057_;
goto v___jp_1040_;
}
case 5:
{
lean_object* v___x_1058_; 
v___x_1058_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5));
v___y_1041_ = v___x_1058_;
goto v___jp_1040_;
}
case 6:
{
lean_object* v___x_1059_; 
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6));
v___y_1041_ = v___x_1059_;
goto v___jp_1040_;
}
case 7:
{
lean_object* v___x_1060_; 
v___x_1060_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7));
v___y_1041_ = v___x_1060_;
goto v___jp_1040_;
}
case 8:
{
lean_object* v___x_1061_; 
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8));
v___y_1041_ = v___x_1061_;
goto v___jp_1040_;
}
case 9:
{
lean_object* v___x_1062_; 
v___x_1062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9));
v___y_1041_ = v___x_1062_;
goto v___jp_1040_;
}
case 10:
{
lean_object* v___x_1063_; 
v___x_1063_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10));
v___y_1041_ = v___x_1063_;
goto v___jp_1040_;
}
case 11:
{
lean_object* v___x_1064_; 
v___x_1064_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11));
v___y_1041_ = v___x_1064_;
goto v___jp_1040_;
}
case 12:
{
lean_object* v___x_1065_; 
v___x_1065_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12));
v___y_1041_ = v___x_1065_;
goto v___jp_1040_;
}
case 13:
{
lean_object* v___x_1066_; 
v___x_1066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13));
v___y_1041_ = v___x_1066_;
goto v___jp_1040_;
}
case 14:
{
lean_object* v___x_1067_; 
v___x_1067_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14));
v___y_1041_ = v___x_1067_;
goto v___jp_1040_;
}
case 15:
{
lean_object* v___x_1068_; 
v___x_1068_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15));
v___y_1041_ = v___x_1068_;
goto v___jp_1040_;
}
case 16:
{
lean_object* v___x_1069_; 
v___x_1069_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16));
v___y_1041_ = v___x_1069_;
goto v___jp_1040_;
}
case 17:
{
lean_object* v___x_1070_; 
v___x_1070_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17));
v___y_1041_ = v___x_1070_;
goto v___jp_1040_;
}
case 18:
{
lean_object* v___x_1071_; 
v___x_1071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18));
v___y_1041_ = v___x_1071_;
goto v___jp_1040_;
}
case 19:
{
lean_object* v___x_1072_; 
v___x_1072_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19));
v___y_1041_ = v___x_1072_;
goto v___jp_1040_;
}
case 20:
{
lean_object* v___x_1073_; 
v___x_1073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20));
v___y_1041_ = v___x_1073_;
goto v___jp_1040_;
}
case 21:
{
lean_object* v___x_1074_; 
v___x_1074_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21));
v___y_1041_ = v___x_1074_;
goto v___jp_1040_;
}
case 22:
{
lean_object* v___x_1075_; 
v___x_1075_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22));
v___y_1041_ = v___x_1075_;
goto v___jp_1040_;
}
case 23:
{
lean_object* v___x_1076_; 
v___x_1076_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23));
v___y_1041_ = v___x_1076_;
goto v___jp_1040_;
}
case 24:
{
lean_object* v___x_1077_; 
v___x_1077_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24));
v___y_1041_ = v___x_1077_;
goto v___jp_1040_;
}
case 25:
{
lean_object* v___x_1078_; 
v___x_1078_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25));
v___y_1041_ = v___x_1078_;
goto v___jp_1040_;
}
case 26:
{
lean_object* v___x_1079_; 
v___x_1079_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26));
v___y_1041_ = v___x_1079_;
goto v___jp_1040_;
}
case 27:
{
lean_object* v___x_1080_; 
v___x_1080_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27));
v___y_1041_ = v___x_1080_;
goto v___jp_1040_;
}
case 28:
{
lean_object* v___x_1081_; 
v___x_1081_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28));
v___y_1041_ = v___x_1081_;
goto v___jp_1040_;
}
case 29:
{
lean_object* v___x_1082_; 
v___x_1082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29));
v___y_1041_ = v___x_1082_;
goto v___jp_1040_;
}
case 30:
{
lean_object* v___x_1083_; 
v___x_1083_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30));
v___y_1041_ = v___x_1083_;
goto v___jp_1040_;
}
case 31:
{
lean_object* v___x_1084_; 
v___x_1084_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31));
v___y_1041_ = v___x_1084_;
goto v___jp_1040_;
}
case 32:
{
lean_object* v___x_1085_; 
v___x_1085_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32));
v___y_1041_ = v___x_1085_;
goto v___jp_1040_;
}
case 33:
{
lean_object* v___x_1086_; 
v___x_1086_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33));
v___y_1041_ = v___x_1086_;
goto v___jp_1040_;
}
case 34:
{
lean_object* v___x_1087_; 
v___x_1087_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34));
v___y_1041_ = v___x_1087_;
goto v___jp_1040_;
}
case 35:
{
lean_object* v___x_1088_; 
v___x_1088_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35));
v___y_1041_ = v___x_1088_;
goto v___jp_1040_;
}
case 36:
{
lean_object* v___x_1089_; 
v___x_1089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36));
v___y_1041_ = v___x_1089_;
goto v___jp_1040_;
}
case 37:
{
lean_object* v___x_1090_; 
v___x_1090_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37));
v___y_1041_ = v___x_1090_;
goto v___jp_1040_;
}
case 38:
{
lean_object* v___x_1091_; 
v___x_1091_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38));
v___y_1041_ = v___x_1091_;
goto v___jp_1040_;
}
default: 
{
lean_object* v___x_1092_; 
v___x_1092_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39));
v___y_1041_ = v___x_1092_;
goto v___jp_1040_;
}
}
v___jp_1040_:
{
lean_object* v_name_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; uint8_t v___x_1045_; 
lean_inc_ref(v___y_1041_);
v_name_1042_ = lean_string_to_utf8(v___y_1041_);
v___x_1043_ = lean_byte_array_size(v_name_1042_);
v___x_1044_ = lean_array_get_size(v_b_1032_);
v___x_1045_ = lean_nat_dec_lt(v___x_1043_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_dec_ref(v_name_1042_);
v___y_1034_ = v_b_1032_;
goto v___jp_1033_;
}
else
{
lean_object* v_v_1046_; lean_object* v___x_1047_; lean_object* v_xs_x27_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v_v_1046_ = lean_array_fget(v_b_1032_, v___x_1043_);
v___x_1047_ = lean_box(0);
v_xs_x27_1048_ = lean_array_fset(v_b_1032_, v___x_1043_, v___x_1047_);
lean_inc(v___x_1039_);
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v_name_1042_);
lean_ctor_set(v___x_1049_, 1, v___x_1039_);
v___x_1050_ = lean_array_push(v_v_1046_, v___x_1049_);
v___x_1051_ = lean_array_fset(v_xs_x27_1048_, v___x_1043_, v___x_1050_);
v___y_1034_ = v___x_1051_;
goto v___jp_1033_;
}
}
}
else
{
return v_b_1032_;
}
v___jp_1033_:
{
size_t v___x_1035_; size_t v___x_1036_; 
v___x_1035_ = ((size_t)1ULL);
v___x_1036_ = lean_usize_add(v_i_1030_, v___x_1035_);
v_i_1030_ = v___x_1036_;
v_b_1032_ = v___y_1034_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___boxed(lean_object* v_as_1093_, lean_object* v_i_1094_, lean_object* v_stop_1095_, lean_object* v_b_1096_){
_start:
{
size_t v_i_boxed_1097_; size_t v_stop_boxed_1098_; lean_object* v_res_1099_; 
v_i_boxed_1097_ = lean_unbox_usize(v_i_1094_);
lean_dec(v_i_1094_);
v_stop_boxed_1098_ = lean_unbox_usize(v_stop_1095_);
lean_dec(v_stop_1095_);
v_res_1099_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v_as_1093_, v_i_boxed_1097_, v_stop_boxed_1098_, v_b_1096_);
lean_dec_ref(v_as_1093_);
return v_res_1099_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1102_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0));
v___x_1103_ = lean_unsigned_to_nat(64u);
v___x_1104_ = lean_mk_array(v___x_1103_, v___x_1102_);
return v___x_1104_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2(void){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1105_ = l_Std_Http_Method_all;
v___x_1106_ = lean_array_get_size(v___x_1105_);
return v___x_1106_;
}
}
static uint8_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v___x_1107_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1108_ = lean_unsigned_to_nat(0u);
v___x_1109_ = lean_nat_dec_lt(v___x_1108_, v___x_1107_);
return v___x_1109_;
}
}
static size_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4(void){
_start:
{
lean_object* v___x_1110_; size_t v___x_1111_; 
v___x_1110_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1111_ = lean_usize_of_nat(v___x_1110_);
return v___x_1111_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5(void){
_start:
{
lean_object* v___x_1112_; size_t v___x_1113_; size_t v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1112_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1113_ = lean_usize_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4);
v___x_1114_ = ((size_t)0ULL);
v___x_1115_ = l_Std_Http_Method_all;
v___x_1116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v___x_1115_, v___x_1114_, v___x_1113_, v___x_1112_);
return v___x_1116_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength(void){
_start:
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1118_ = lean_uint8_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3);
if (v___x_1118_ == 0)
{
return v___x_1117_;
}
else
{
lean_object* v___x_1119_; 
v___x_1119_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5);
return v___x_1119_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(lean_object* v_x_1120_, lean_object* v_x_1121_){
_start:
{
if (lean_obj_tag(v_x_1120_) == 0)
{
if (lean_obj_tag(v_x_1121_) == 0)
{
uint8_t v___x_1122_; 
v___x_1122_ = 1;
return v___x_1122_;
}
else
{
uint8_t v___x_1123_; 
v___x_1123_ = 0;
return v___x_1123_;
}
}
else
{
if (lean_obj_tag(v_x_1121_) == 0)
{
uint8_t v___x_1124_; 
v___x_1124_ = 0;
return v___x_1124_;
}
else
{
lean_object* v_val_1125_; lean_object* v_val_1126_; uint8_t v___x_1127_; uint8_t v___x_1128_; uint8_t v___x_1129_; 
v_val_1125_ = lean_ctor_get(v_x_1120_, 0);
v_val_1126_ = lean_ctor_get(v_x_1121_, 0);
v___x_1127_ = lean_unbox(v_val_1125_);
v___x_1128_ = lean_unbox(v_val_1126_);
v___x_1129_ = lean_uint8_dec_eq(v___x_1127_, v___x_1128_);
return v___x_1129_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0___boxed(lean_object* v_x_1130_, lean_object* v_x_1131_){
_start:
{
uint8_t v_res_1132_; lean_object* v_r_1133_; 
v_res_1132_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v_x_1130_, v_x_1131_);
lean_dec(v_x_1131_);
lean_dec(v_x_1130_);
v_r_1133_ = lean_box(v_res_1132_);
return v_r_1133_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(lean_object* v_a_1134_, lean_object* v_start_1135_, lean_object* v_name_1136_, lean_object* v_i_1137_){
_start:
{
lean_object* v___y_1139_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1147_ = lean_byte_array_size(v_name_1136_);
v___x_1148_ = lean_nat_dec_lt(v_i_1137_, v___x_1147_);
if (v___x_1148_ == 0)
{
uint8_t v___x_1149_; 
lean_dec(v_i_1137_);
v___x_1149_ = 1;
return v___x_1149_;
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = lean_nat_add(v_start_1135_, v_i_1137_);
v___x_1151_ = lean_byte_array_size(v_a_1134_);
v___x_1152_ = lean_nat_dec_lt(v___x_1150_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_dec(v___x_1150_);
v___x_1153_ = lean_box(0);
v___y_1139_ = v___x_1153_;
goto v___jp_1138_;
}
else
{
uint8_t v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1154_ = lean_byte_array_fget(v_a_1134_, v___x_1150_);
lean_dec(v___x_1150_);
v___x_1155_ = lean_box(v___x_1154_);
v___x_1156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
v___y_1139_ = v___x_1156_;
goto v___jp_1138_;
}
}
v___jp_1138_:
{
uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1140_ = lean_byte_array_fget(v_name_1136_, v_i_1137_);
v___x_1141_ = lean_box(v___x_1140_);
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
v___x_1143_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_1139_, v___x_1142_);
lean_dec_ref_known(v___x_1142_, 1);
lean_dec(v___y_1139_);
if (v___x_1143_ == 0)
{
lean_dec(v_i_1137_);
return v___x_1143_;
}
else
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = lean_unsigned_to_nat(1u);
v___x_1145_ = lean_nat_add(v_i_1137_, v___x_1144_);
lean_dec(v_i_1137_);
v_i_1137_ = v___x_1145_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt___boxed(lean_object* v_a_1157_, lean_object* v_start_1158_, lean_object* v_name_1159_, lean_object* v_i_1160_){
_start:
{
uint8_t v_res_1161_; lean_object* v_r_1162_; 
v_res_1161_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1157_, v_start_1158_, v_name_1159_, v_i_1160_);
lean_dec_ref(v_name_1159_);
lean_dec(v_start_1158_);
lean_dec_ref(v_a_1157_);
v_r_1162_ = lean_box(v_res_1161_);
return v_r_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(lean_object* v_a_1163_, lean_object* v_start_1164_, lean_object* v___x_1165_, lean_object* v___x_1166_, lean_object* v_a_1167_, lean_object* v_x_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_fst_1170_; lean_object* v___x_1171_; uint8_t v___x_1172_; 
v_fst_1170_ = lean_ctor_get(v_a_1167_, 0);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1172_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1163_, v_start_1164_, v_fst_1170_, v___x_1171_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; 
lean_dec_ref(v_a_1167_);
v___x_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1165_);
return v___x_1173_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_dec_ref(v___x_1165_);
v___x_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1174_, 0, v_a_1167_);
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
v___x_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
lean_ctor_set(v___x_1176_, 1, v___x_1166_);
v___x_1177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
return v___x_1177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed(lean_object* v_a_1178_, lean_object* v_start_1179_, lean_object* v___x_1180_, lean_object* v___x_1181_, lean_object* v_a_1182_, lean_object* v_x_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(v_a_1178_, v_start_1179_, v___x_1180_, v___x_1181_, v_a_1182_, v_x_1183_, v___y_1184_);
lean_dec_ref(v___y_1184_);
lean_dec(v_start_1179_);
lean_dec_ref(v_a_1178_);
return v_res_1185_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0(void){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1187_ = lean_array_get_size(v___x_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(lean_object* v_a_1210_, lean_object* v_start_1211_, lean_object* v_n_1212_){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v___x_1213_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1214_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1215_ = lean_nat_dec_lt(v_n_1212_, v___x_1214_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; 
lean_dec(v_start_1211_);
lean_dec_ref(v_a_1210_);
v___x_1216_ = lean_box(0);
return v___x_1216_;
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___f_1222_; size_t v_sz_1223_; size_t v___x_1224_; lean_object* v___x_1225_; lean_object* v_fst_1226_; 
v___x_1217_ = lean_array_fget_borrowed(v___x_1213_, v_n_1212_);
v___x_1218_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10));
v___x_1219_ = lean_box(0);
v___x_1220_ = lean_box(0);
v___x_1221_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___f_1222_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed), 7, 4);
lean_closure_set(v___f_1222_, 0, v_a_1210_);
lean_closure_set(v___f_1222_, 1, v_start_1211_);
lean_closure_set(v___f_1222_, 2, v___x_1221_);
lean_closure_set(v___f_1222_, 3, v___x_1220_);
v_sz_1223_ = lean_array_size(v___x_1217_);
v___x_1224_ = ((size_t)0ULL);
lean_inc(v___x_1217_);
v___x_1225_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1218_, v___x_1217_, v___f_1222_, v_sz_1223_, v___x_1224_, v___x_1221_);
v_fst_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_fst_1226_);
lean_dec(v___x_1225_);
if (lean_obj_tag(v_fst_1226_) == 0)
{
return v___x_1219_;
}
else
{
lean_object* v_val_1227_; 
v_val_1227_ = lean_ctor_get(v_fst_1226_, 0);
lean_inc(v_val_1227_);
lean_dec_ref_known(v_fst_1226_, 1);
if (lean_obj_tag(v_val_1227_) == 0)
{
return v___x_1219_;
}
else
{
lean_object* v_val_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1236_; 
v_val_1228_ = lean_ctor_get(v_val_1227_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_val_1227_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1230_ = v_val_1227_;
v_isShared_1231_ = v_isSharedCheck_1236_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_val_1228_);
lean_dec(v_val_1227_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1236_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v_snd_1232_; lean_object* v___x_1234_; 
v_snd_1232_ = lean_ctor_get(v_val_1228_, 1);
lean_inc(v_snd_1232_);
lean_dec(v_val_1228_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 0, v_snd_1232_);
v___x_1234_ = v___x_1230_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_snd_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___boxed(lean_object* v_a_1237_, lean_object* v_start_1238_, lean_object* v_n_1239_){
_start:
{
lean_object* v_res_1240_; 
v_res_1240_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(v_a_1237_, v_start_1238_, v_n_1239_);
lean_dec(v_n_1239_);
return v_res_1240_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(lean_object* v_a_1241_, size_t v_i_1242_, size_t v_stop_1243_){
_start:
{
uint8_t v___x_1248_; 
v___x_1248_ = lean_usize_dec_lt(v_i_1242_, v_stop_1243_);
if (v___x_1248_ == 0)
{
return v_i_1242_;
}
else
{
uint8_t v___x_1249_; uint32_t v___x_1250_; uint32_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1249_ = lean_byte_array_uget(v_a_1241_, v_i_1242_);
v___x_1250_ = lean_uint8_to_uint32(v___x_1249_);
v___x_1261_ = 33;
v___x_1262_ = lean_uint32_dec_eq(v___x_1250_, v___x_1261_);
if (v___x_1262_ == 0)
{
uint32_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = 35;
v___x_1264_ = lean_uint32_dec_eq(v___x_1250_, v___x_1263_);
if (v___x_1264_ == 0)
{
uint32_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = 36;
v___x_1266_ = lean_uint32_dec_eq(v___x_1250_, v___x_1265_);
if (v___x_1266_ == 0)
{
uint32_t v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = 37;
v___x_1268_ = lean_uint32_dec_eq(v___x_1250_, v___x_1267_);
if (v___x_1268_ == 0)
{
uint32_t v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = 38;
v___x_1270_ = lean_uint32_dec_eq(v___x_1250_, v___x_1269_);
if (v___x_1270_ == 0)
{
uint32_t v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = 39;
v___x_1272_ = lean_uint32_dec_eq(v___x_1250_, v___x_1271_);
if (v___x_1272_ == 0)
{
uint32_t v___x_1273_; uint8_t v___x_1274_; 
v___x_1273_ = 42;
v___x_1274_ = lean_uint32_dec_eq(v___x_1250_, v___x_1273_);
if (v___x_1274_ == 0)
{
uint32_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = 43;
v___x_1276_ = lean_uint32_dec_eq(v___x_1250_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint32_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = 45;
v___x_1278_ = lean_uint32_dec_eq(v___x_1250_, v___x_1277_);
if (v___x_1278_ == 0)
{
uint32_t v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = 46;
v___x_1280_ = lean_uint32_dec_eq(v___x_1250_, v___x_1279_);
if (v___x_1280_ == 0)
{
uint32_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = 94;
v___x_1282_ = lean_uint32_dec_eq(v___x_1250_, v___x_1281_);
if (v___x_1282_ == 0)
{
uint32_t v___x_1283_; uint8_t v___x_1284_; 
v___x_1283_ = 95;
v___x_1284_ = lean_uint32_dec_eq(v___x_1250_, v___x_1283_);
if (v___x_1284_ == 0)
{
uint32_t v___x_1285_; uint8_t v___x_1286_; 
v___x_1285_ = 96;
v___x_1286_ = lean_uint32_dec_eq(v___x_1250_, v___x_1285_);
if (v___x_1286_ == 0)
{
uint32_t v___x_1287_; uint8_t v___x_1288_; 
v___x_1287_ = 124;
v___x_1288_ = lean_uint32_dec_eq(v___x_1250_, v___x_1287_);
if (v___x_1288_ == 0)
{
uint32_t v___x_1289_; uint8_t v___x_1290_; 
v___x_1289_ = 126;
v___x_1290_ = lean_uint32_dec_eq(v___x_1250_, v___x_1289_);
if (v___x_1290_ == 0)
{
uint32_t v___x_1291_; uint8_t v___x_1292_; 
v___x_1291_ = 48;
v___x_1292_ = lean_uint32_dec_le(v___x_1291_, v___x_1250_);
if (v___x_1292_ == 0)
{
goto v___jp_1256_;
}
else
{
uint32_t v___x_1293_; uint8_t v___x_1294_; 
v___x_1293_ = 57;
v___x_1294_ = lean_uint32_dec_le(v___x_1250_, v___x_1293_);
if (v___x_1294_ == 0)
{
goto v___jp_1256_;
}
else
{
goto v___jp_1244_;
}
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
}
else
{
goto v___jp_1244_;
}
v___jp_1251_:
{
uint32_t v___x_1252_; uint8_t v___x_1253_; 
v___x_1252_ = 97;
v___x_1253_ = lean_uint32_dec_le(v___x_1252_, v___x_1250_);
if (v___x_1253_ == 0)
{
return v_i_1242_;
}
else
{
uint32_t v___x_1254_; uint8_t v___x_1255_; 
v___x_1254_ = 122;
v___x_1255_ = lean_uint32_dec_le(v___x_1250_, v___x_1254_);
if (v___x_1255_ == 0)
{
return v_i_1242_;
}
else
{
goto v___jp_1244_;
}
}
}
v___jp_1256_:
{
uint32_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = 65;
v___x_1258_ = lean_uint32_dec_le(v___x_1257_, v___x_1250_);
if (v___x_1258_ == 0)
{
goto v___jp_1251_;
}
else
{
uint32_t v___x_1259_; uint8_t v___x_1260_; 
v___x_1259_ = 90;
v___x_1260_ = lean_uint32_dec_le(v___x_1250_, v___x_1259_);
if (v___x_1260_ == 0)
{
goto v___jp_1251_;
}
else
{
goto v___jp_1244_;
}
}
}
}
v___jp_1244_:
{
size_t v___x_1245_; size_t v___x_1246_; 
v___x_1245_ = ((size_t)1ULL);
v___x_1246_ = lean_usize_add(v_i_1242_, v___x_1245_);
v_i_1242_ = v___x_1246_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg___boxed(lean_object* v_a_1295_, lean_object* v_i_1296_, lean_object* v_stop_1297_){
_start:
{
size_t v_i_boxed_1298_; size_t v_stop_boxed_1299_; size_t v_res_1300_; lean_object* v_r_1301_; 
v_i_boxed_1298_ = lean_unbox_usize(v_i_1296_);
lean_dec(v_i_1296_);
v_stop_boxed_1299_ = lean_unbox_usize(v_stop_1297_);
lean_dec(v_stop_1297_);
v_res_1300_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1295_, v_i_boxed_1298_, v_stop_boxed_1299_);
lean_dec_ref(v_a_1295_);
v_r_1301_ = lean_box_usize(v_res_1300_);
return v_r_1301_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(lean_object* v_limits_1308_, uint8_t v_long_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_pos_1312_; lean_object* v___y_1316_; lean_object* v_array_1317_; lean_object* v_idx_1318_; 
if (v_long_1309_ == 0)
{
lean_object* v_array_1330_; lean_object* v_idx_1331_; 
v_array_1330_ = lean_ctor_get(v_a_1310_, 0);
lean_inc_ref(v_array_1330_);
v_idx_1331_ = lean_ctor_get(v_a_1310_, 1);
lean_inc(v_idx_1331_);
v___y_1316_ = v_a_1310_;
v_array_1317_ = v_array_1330_;
v_idx_1318_ = v_idx_1331_;
goto v___jp_1315_;
}
else
{
lean_object* v_maxStartLineLength_1332_; lean_object* v_array_1333_; lean_object* v_idx_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1434_; 
v_maxStartLineLength_1332_ = lean_ctor_get(v_limits_1308_, 5);
v_array_1333_ = lean_ctor_get(v_a_1310_, 0);
v_idx_1334_ = lean_ctor_get(v_a_1310_, 1);
v_isSharedCheck_1434_ = !lean_is_exclusive(v_a_1310_);
if (v_isSharedCheck_1434_ == 0)
{
v___x_1336_ = v_a_1310_;
v_isShared_1337_ = v_isSharedCheck_1434_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_idx_1334_);
lean_inc(v_array_1333_);
lean_dec(v_a_1310_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1434_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___y_1339_; lean_object* v___y_1340_; uint32_t v___y_1341_; lean_object* v___y_1347_; lean_object* v___y_1348_; uint32_t v___y_1349_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v_lower_1357_; lean_object* v_upper_1358_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1407_; lean_object* v_stop_1414_; lean_object* v___y_1416_; lean_object* v___y_1424_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v_stop_1414_ = lean_nat_add(v_idx_1334_, v_maxStartLineLength_1332_);
v___x_1432_ = lean_byte_array_size(v_array_1333_);
v___x_1433_ = lean_nat_dec_le(v_stop_1414_, v___x_1432_);
if (v___x_1433_ == 0)
{
v___y_1424_ = v___x_1432_;
goto v___jp_1423_;
}
else
{
lean_inc(v_stop_1414_);
v___y_1424_ = v_stop_1414_;
goto v___jp_1423_;
}
v___jp_1338_:
{
uint32_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = 97;
v___x_1343_ = lean_uint32_dec_le(v___x_1342_, v___y_1341_);
if (v___x_1343_ == 0)
{
v___y_1316_ = v___y_1339_;
v_array_1317_ = v_array_1333_;
v_idx_1318_ = v___y_1340_;
goto v___jp_1315_;
}
else
{
uint32_t v___x_1344_; uint8_t v___x_1345_; 
v___x_1344_ = 122;
v___x_1345_ = lean_uint32_dec_le(v___y_1341_, v___x_1344_);
if (v___x_1345_ == 0)
{
v___y_1316_ = v___y_1339_;
v_array_1317_ = v_array_1333_;
v_idx_1318_ = v___y_1340_;
goto v___jp_1315_;
}
else
{
lean_dec(v___y_1340_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1339_;
goto v___jp_1311_;
}
}
}
v___jp_1346_:
{
uint32_t v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = 65;
v___x_1351_ = lean_uint32_dec_le(v___x_1350_, v___y_1349_);
if (v___x_1351_ == 0)
{
v___y_1339_ = v___y_1347_;
v___y_1340_ = v___y_1348_;
v___y_1341_ = v___y_1349_;
goto v___jp_1338_;
}
else
{
uint32_t v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = 90;
v___x_1353_ = lean_uint32_dec_le(v___y_1349_, v___x_1352_);
if (v___x_1353_ == 0)
{
v___y_1339_ = v___y_1347_;
v___y_1340_ = v___y_1348_;
v___y_1341_ = v___y_1349_;
goto v___jp_1338_;
}
else
{
lean_dec(v___y_1348_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1347_;
goto v___jp_1311_;
}
}
}
v___jp_1354_:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
lean_inc_ref(v_array_1333_);
v___x_1359_ = l_ByteArray_toByteSlice(v_array_1333_, v_lower_1357_, v_upper_1358_);
v___x_1360_ = l_ByteSlice_size(v___x_1359_);
lean_dec_ref(v___x_1359_);
v___x_1361_ = lean_nat_dec_eq(v___x_1360_, v_maxStartLineLength_1332_);
lean_dec(v___x_1360_);
if (v___x_1361_ == 0)
{
v___y_1316_ = v___y_1355_;
v_array_1317_ = v_array_1333_;
v_idx_1318_ = v___y_1356_;
goto v___jp_1315_;
}
else
{
lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = lean_byte_array_size(v_array_1333_);
v___x_1363_ = lean_nat_dec_lt(v___y_1356_, v___x_1362_);
if (v___x_1363_ == 0)
{
v___y_1316_ = v___y_1355_;
v_array_1317_ = v_array_1333_;
v_idx_1318_ = v___y_1356_;
goto v___jp_1315_;
}
else
{
uint8_t v___x_1364_; uint32_t v___x_1365_; uint32_t v___x_1366_; uint8_t v___x_1367_; 
v___x_1364_ = lean_byte_array_fget(v_array_1333_, v___y_1356_);
v___x_1365_ = lean_uint8_to_uint32(v___x_1364_);
v___x_1366_ = 33;
v___x_1367_ = lean_uint32_dec_eq(v___x_1365_, v___x_1366_);
if (v___x_1367_ == 0)
{
uint32_t v___x_1368_; uint8_t v___x_1369_; 
v___x_1368_ = 35;
v___x_1369_ = lean_uint32_dec_eq(v___x_1365_, v___x_1368_);
if (v___x_1369_ == 0)
{
uint32_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = 36;
v___x_1371_ = lean_uint32_dec_eq(v___x_1365_, v___x_1370_);
if (v___x_1371_ == 0)
{
uint32_t v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = 37;
v___x_1373_ = lean_uint32_dec_eq(v___x_1365_, v___x_1372_);
if (v___x_1373_ == 0)
{
uint32_t v___x_1374_; uint8_t v___x_1375_; 
v___x_1374_ = 38;
v___x_1375_ = lean_uint32_dec_eq(v___x_1365_, v___x_1374_);
if (v___x_1375_ == 0)
{
uint32_t v___x_1376_; uint8_t v___x_1377_; 
v___x_1376_ = 39;
v___x_1377_ = lean_uint32_dec_eq(v___x_1365_, v___x_1376_);
if (v___x_1377_ == 0)
{
uint32_t v___x_1378_; uint8_t v___x_1379_; 
v___x_1378_ = 42;
v___x_1379_ = lean_uint32_dec_eq(v___x_1365_, v___x_1378_);
if (v___x_1379_ == 0)
{
uint32_t v___x_1380_; uint8_t v___x_1381_; 
v___x_1380_ = 43;
v___x_1381_ = lean_uint32_dec_eq(v___x_1365_, v___x_1380_);
if (v___x_1381_ == 0)
{
uint32_t v___x_1382_; uint8_t v___x_1383_; 
v___x_1382_ = 45;
v___x_1383_ = lean_uint32_dec_eq(v___x_1365_, v___x_1382_);
if (v___x_1383_ == 0)
{
uint32_t v___x_1384_; uint8_t v___x_1385_; 
v___x_1384_ = 46;
v___x_1385_ = lean_uint32_dec_eq(v___x_1365_, v___x_1384_);
if (v___x_1385_ == 0)
{
uint32_t v___x_1386_; uint8_t v___x_1387_; 
v___x_1386_ = 94;
v___x_1387_ = lean_uint32_dec_eq(v___x_1365_, v___x_1386_);
if (v___x_1387_ == 0)
{
uint32_t v___x_1388_; uint8_t v___x_1389_; 
v___x_1388_ = 95;
v___x_1389_ = lean_uint32_dec_eq(v___x_1365_, v___x_1388_);
if (v___x_1389_ == 0)
{
uint32_t v___x_1390_; uint8_t v___x_1391_; 
v___x_1390_ = 96;
v___x_1391_ = lean_uint32_dec_eq(v___x_1365_, v___x_1390_);
if (v___x_1391_ == 0)
{
uint32_t v___x_1392_; uint8_t v___x_1393_; 
v___x_1392_ = 124;
v___x_1393_ = lean_uint32_dec_eq(v___x_1365_, v___x_1392_);
if (v___x_1393_ == 0)
{
uint32_t v___x_1394_; uint8_t v___x_1395_; 
v___x_1394_ = 126;
v___x_1395_ = lean_uint32_dec_eq(v___x_1365_, v___x_1394_);
if (v___x_1395_ == 0)
{
uint32_t v___x_1396_; uint8_t v___x_1397_; 
v___x_1396_ = 48;
v___x_1397_ = lean_uint32_dec_le(v___x_1396_, v___x_1365_);
if (v___x_1397_ == 0)
{
v___y_1347_ = v___y_1355_;
v___y_1348_ = v___y_1356_;
v___y_1349_ = v___x_1365_;
goto v___jp_1346_;
}
else
{
uint32_t v___x_1398_; uint8_t v___x_1399_; 
v___x_1398_ = 57;
v___x_1399_ = lean_uint32_dec_le(v___x_1365_, v___x_1398_);
if (v___x_1399_ == 0)
{
v___y_1347_ = v___y_1355_;
v___y_1348_ = v___y_1356_;
v___y_1349_ = v___x_1365_;
goto v___jp_1346_;
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
else
{
lean_dec(v___y_1356_);
lean_dec_ref(v_array_1333_);
v_pos_1312_ = v___y_1355_;
goto v___jp_1311_;
}
}
}
}
v___jp_1400_:
{
uint8_t v___x_1405_; 
v___x_1405_ = lean_nat_dec_le(v___y_1403_, v___y_1402_);
if (v___x_1405_ == 0)
{
v___y_1355_ = v___y_1401_;
v___y_1356_ = v___y_1403_;
v_lower_1357_ = v___y_1404_;
v_upper_1358_ = v___y_1402_;
goto v___jp_1354_;
}
else
{
lean_dec(v___y_1402_);
lean_inc(v___y_1403_);
v___y_1355_ = v___y_1401_;
v___y_1356_ = v___y_1403_;
v_lower_1357_ = v___y_1404_;
v_upper_1358_ = v___y_1403_;
goto v___jp_1354_;
}
}
v___jp_1406_:
{
lean_object* v___x_1409_; 
lean_inc(v___y_1407_);
lean_inc_ref(v_array_1333_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 1, v___y_1407_);
v___x_1409_ = v___x_1336_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_array_1333_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v___y_1407_);
v___x_1409_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1410_ = lean_unsigned_to_nat(0u);
v___x_1411_ = lean_byte_array_size(v_array_1333_);
v___x_1412_ = lean_nat_dec_le(v_idx_1334_, v___x_1410_);
if (v___x_1412_ == 0)
{
v___y_1401_ = v___x_1409_;
v___y_1402_ = v___x_1411_;
v___y_1403_ = v___y_1407_;
v___y_1404_ = v_idx_1334_;
goto v___jp_1400_;
}
else
{
lean_dec(v_idx_1334_);
v___y_1401_ = v___x_1409_;
v___y_1402_ = v___x_1411_;
v___y_1403_ = v___y_1407_;
v___y_1404_ = v___x_1410_;
goto v___jp_1400_;
}
}
}
v___jp_1415_:
{
lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = lean_byte_array_size(v_array_1333_);
v___x_1418_ = lean_nat_dec_le(v___x_1417_, v___y_1416_);
if (v___x_1418_ == 0)
{
lean_dec(v_stop_1414_);
v___y_1407_ = v___y_1416_;
goto v___jp_1406_;
}
else
{
uint8_t v___x_1419_; 
v___x_1419_ = lean_nat_dec_lt(v___y_1416_, v_stop_1414_);
lean_dec(v_stop_1414_);
if (v___x_1419_ == 0)
{
v___y_1407_ = v___y_1416_;
goto v___jp_1406_;
}
else
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
lean_del_object(v___x_1336_);
lean_dec(v_idx_1334_);
v___x_1420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1420_, 0, v_array_1333_);
lean_ctor_set(v___x_1420_, 1, v___y_1416_);
v___x_1421_ = lean_box(0);
v___x_1422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1420_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
return v___x_1422_;
}
}
}
v___jp_1423_:
{
uint8_t v___x_1425_; 
v___x_1425_ = lean_nat_dec_le(v_idx_1334_, v___y_1424_);
if (v___x_1425_ == 0)
{
lean_dec(v___y_1424_);
lean_inc(v_idx_1334_);
v___y_1416_ = v_idx_1334_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1426_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1427_ = lean_nat_dec_lt(v___y_1424_, v___x_1426_);
if (v___x_1427_ == 0)
{
lean_dec(v___y_1424_);
lean_inc(v_idx_1334_);
v___y_1416_ = v_idx_1334_;
goto v___jp_1415_;
}
else
{
size_t v___x_1428_; size_t v___x_1429_; size_t v___x_1430_; lean_object* v___x_1431_; 
v___x_1428_ = lean_usize_of_nat(v_idx_1334_);
v___x_1429_ = lean_usize_of_nat(v___y_1424_);
lean_dec(v___y_1424_);
v___x_1430_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1333_, v___x_1428_, v___x_1429_);
v___x_1431_ = lean_usize_to_nat(v___x_1430_);
v___y_1416_ = v___x_1431_;
goto v___jp_1415_;
}
}
}
}
}
v___jp_1311_:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
v___x_1314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1314_, 0, v_pos_1312_);
lean_ctor_set(v___x_1314_, 1, v___x_1313_);
return v___x_1314_;
}
v___jp_1315_:
{
lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1319_ = lean_byte_array_size(v_array_1317_);
v___x_1320_ = lean_nat_dec_lt(v_idx_1318_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
lean_dec(v_idx_1318_);
lean_dec_ref(v_array_1317_);
v___x_1321_ = lean_box(0);
v___x_1322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1322_, 0, v___y_1316_);
lean_ctor_set(v___x_1322_, 1, v___x_1321_);
return v___x_1322_;
}
else
{
uint8_t v___x_1323_; uint8_t v___x_1324_; uint8_t v___x_1325_; 
v___x_1323_ = lean_byte_array_fget(v_array_1317_, v_idx_1318_);
lean_dec(v_idx_1318_);
lean_dec_ref(v_array_1317_);
v___x_1324_ = 32;
v___x_1325_ = lean_uint8_dec_eq(v___x_1323_, v___x_1324_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3));
v___x_1327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___y_1316_);
lean_ctor_set(v___x_1327_, 1, v___x_1326_);
return v___x_1327_;
}
else
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_box(0);
v___x_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___y_1316_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
return v___x_1329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___boxed(lean_object* v_limits_1435_, lean_object* v_long_1436_, lean_object* v_a_1437_){
_start:
{
uint8_t v_long_boxed_1438_; lean_object* v_res_1439_; 
v_long_boxed_1438_ = lean_unbox(v_long_1436_);
v_res_1439_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1435_, v_long_boxed_1438_, v_a_1437_);
lean_dec_ref(v_limits_1435_);
return v_res_1439_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(lean_object* v_a_1440_, size_t v_i_1441_, size_t v_stop_1442_, lean_object* v_hs_1443_){
_start:
{
size_t v___x_1444_; 
v___x_1444_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1440_, v_i_1441_, v_stop_1442_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___boxed(lean_object* v_a_1445_, lean_object* v_i_1446_, lean_object* v_stop_1447_, lean_object* v_hs_1448_){
_start:
{
size_t v_i_boxed_1449_; size_t v_stop_boxed_1450_; size_t v_res_1451_; lean_object* v_r_1452_; 
v_i_boxed_1449_ = lean_unbox_usize(v_i_1446_);
lean_dec(v_i_1446_);
v_stop_boxed_1450_ = lean_unbox_usize(v_stop_1447_);
lean_dec(v_stop_1447_);
v_res_1451_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(v_a_1445_, v_i_boxed_1449_, v_stop_boxed_1450_, v_hs_1448_);
lean_dec_ref(v_a_1445_);
v_r_1452_ = lean_box_usize(v_res_1451_);
return v_r_1452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(lean_object* v_a_1453_, lean_object* v___x_1454_, lean_object* v_as_1455_, size_t v_sz_1456_, size_t v_i_1457_, lean_object* v_b_1458_){
_start:
{
uint8_t v___x_1459_; 
v___x_1459_ = lean_usize_dec_lt(v_i_1457_, v_sz_1456_);
if (v___x_1459_ == 0)
{
lean_inc_ref(v_b_1458_);
return v_b_1458_;
}
else
{
lean_object* v_a_1460_; lean_object* v_fst_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; 
v_a_1460_ = lean_array_uget_borrowed(v_as_1455_, v_i_1457_);
v_fst_1461_ = lean_ctor_get(v_a_1460_, 0);
v___x_1462_ = lean_box(0);
v___x_1463_ = lean_unsigned_to_nat(0u);
v___x_1464_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1453_, v___x_1454_, v_fst_1461_, v___x_1463_);
if (v___x_1464_ == 0)
{
lean_object* v___x_1465_; size_t v___x_1466_; size_t v___x_1467_; 
v___x_1465_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___x_1466_ = ((size_t)1ULL);
v___x_1467_ = lean_usize_add(v_i_1457_, v___x_1466_);
v_i_1457_ = v___x_1467_;
v_b_1458_ = v___x_1465_;
goto _start;
}
else
{
lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_inc(v_a_1460_);
v___x_1469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1469_, 0, v_a_1460_);
v___x_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1469_);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v___x_1462_);
return v___x_1471_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0___boxed(lean_object* v_a_1472_, lean_object* v___x_1473_, lean_object* v_as_1474_, lean_object* v_sz_1475_, lean_object* v_i_1476_, lean_object* v_b_1477_){
_start:
{
size_t v_sz_boxed_1478_; size_t v_i_boxed_1479_; lean_object* v_res_1480_; 
v_sz_boxed_1478_ = lean_unbox_usize(v_sz_1475_);
lean_dec(v_sz_1475_);
v_i_boxed_1479_ = lean_unbox_usize(v_i_1476_);
lean_dec(v_i_1476_);
v_res_1480_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_a_1472_, v___x_1473_, v_as_1474_, v_sz_boxed_1478_, v_i_boxed_1479_, v_b_1477_);
lean_dec_ref(v_b_1477_);
lean_dec_ref(v_as_1474_);
lean_dec(v___x_1473_);
lean_dec_ref(v_a_1472_);
return v_res_1480_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(lean_object* v_limits_1481_, lean_object* v_it_1482_){
_start:
{
lean_object* v_array_1483_; lean_object* v_idx_1484_; lean_object* v___x_1485_; lean_object* v___y_1487_; lean_object* v___y_1493_; lean_object* v_stop_1534_; lean_object* v___y_1536_; lean_object* v___y_1552_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v_array_1483_ = lean_ctor_get(v_it_1482_, 0);
v_idx_1484_ = lean_ctor_get(v_it_1482_, 1);
v___x_1485_ = lean_unsigned_to_nat(64u);
v_stop_1534_ = lean_nat_add(v_idx_1484_, v___x_1485_);
v___x_1560_ = lean_byte_array_size(v_array_1483_);
v___x_1561_ = lean_nat_dec_le(v_stop_1534_, v___x_1560_);
if (v___x_1561_ == 0)
{
v___y_1552_ = v___x_1560_;
goto v___jp_1551_;
}
else
{
lean_inc(v_stop_1534_);
v___y_1552_ = v_stop_1534_;
goto v___jp_1551_;
}
v___jp_1486_:
{
lean_object* v___x_1488_; uint8_t v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1488_ = lean_nat_sub(v___y_1487_, v_idx_1484_);
lean_dec(v_idx_1484_);
v___x_1489_ = lean_nat_dec_eq(v___x_1488_, v___x_1485_);
lean_dec(v___x_1488_);
v___x_1490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1490_, 0, v_array_1483_);
lean_ctor_set(v___x_1490_, 1, v___y_1487_);
v___x_1491_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1481_, v___x_1489_, v___x_1490_);
return v___x_1491_;
}
v___jp_1492_:
{
uint8_t v___x_1494_; 
v___x_1494_ = lean_nat_dec_eq(v___y_1493_, v_idx_1484_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1529_; 
lean_inc(v_idx_1484_);
lean_inc_ref(v_array_1483_);
v_isSharedCheck_1529_ = !lean_is_exclusive(v_it_1482_);
if (v_isSharedCheck_1529_ == 0)
{
lean_object* v_unused_1530_; lean_object* v_unused_1531_; 
v_unused_1530_ = lean_ctor_get(v_it_1482_, 1);
lean_dec(v_unused_1530_);
v_unused_1531_ = lean_ctor_get(v_it_1482_, 0);
lean_dec(v_unused_1531_);
v___x_1496_ = v_it_1482_;
v_isShared_1497_ = v_isSharedCheck_1529_;
goto v_resetjp_1495_;
}
else
{
lean_dec(v_it_1482_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1529_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
v___x_1498_ = lean_nat_sub(v___y_1493_, v_idx_1484_);
v___x_1499_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1500_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1501_ = lean_nat_dec_lt(v___x_1498_, v___x_1500_);
if (v___x_1501_ == 0)
{
lean_dec(v___x_1498_);
lean_del_object(v___x_1496_);
v___y_1487_ = v___y_1493_;
goto v___jp_1486_;
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; size_t v_sz_1504_; size_t v___x_1505_; lean_object* v___x_1506_; lean_object* v_fst_1507_; 
v___x_1502_ = lean_array_fget_borrowed(v___x_1499_, v___x_1498_);
lean_dec(v___x_1498_);
v___x_1503_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v_sz_1504_ = lean_array_size(v___x_1502_);
v___x_1505_ = ((size_t)0ULL);
v___x_1506_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_array_1483_, v_idx_1484_, v___x_1502_, v_sz_1504_, v___x_1505_, v___x_1503_);
v_fst_1507_ = lean_ctor_get(v___x_1506_, 0);
lean_inc(v_fst_1507_);
lean_dec_ref(v___x_1506_);
if (lean_obj_tag(v_fst_1507_) == 0)
{
lean_del_object(v___x_1496_);
v___y_1487_ = v___y_1493_;
goto v___jp_1486_;
}
else
{
lean_object* v_val_1508_; 
v_val_1508_ = lean_ctor_get(v_fst_1507_, 0);
lean_inc(v_val_1508_);
lean_dec_ref_known(v_fst_1507_, 1);
if (lean_obj_tag(v_val_1508_) == 0)
{
lean_del_object(v___x_1496_);
v___y_1487_ = v___y_1493_;
goto v___jp_1486_;
}
else
{
lean_object* v_val_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1528_; 
lean_dec(v_idx_1484_);
v_val_1509_ = lean_ctor_get(v_val_1508_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v_val_1508_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1511_ = v_val_1508_;
v_isShared_1512_ = v_isSharedCheck_1528_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_val_1509_);
lean_dec(v_val_1508_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1528_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v_snd_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1526_; 
v_snd_1513_ = lean_ctor_get(v_val_1509_, 1);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_val_1509_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; 
v_unused_1527_ = lean_ctor_get(v_val_1509_, 0);
lean_dec(v_unused_1527_);
v___x_1515_ = v_val_1509_;
v_isShared_1516_ = v_isSharedCheck_1526_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_snd_1513_);
lean_dec(v_val_1509_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1526_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v___x_1518_; 
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 1, v___y_1493_);
v___x_1518_ = v___x_1496_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v_array_1483_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v___y_1493_);
v___x_1518_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
lean_object* v___x_1520_; 
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 0, v_snd_1513_);
v___x_1520_ = v___x_1511_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_snd_1513_);
v___x_1520_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
lean_object* v___x_1522_; 
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 1, v___x_1520_);
lean_ctor_set(v___x_1515_, 0, v___x_1518_);
v___x_1522_ = v___x_1515_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v___x_1518_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v___x_1520_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
return v___x_1522_;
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
lean_object* v___x_1532_; lean_object* v___x_1533_; 
lean_dec(v___y_1493_);
v___x_1532_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_1533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1533_, 0, v_it_1482_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
return v___x_1533_;
}
}
v___jp_1535_:
{
lean_object* v___x_1537_; uint8_t v___x_1538_; 
v___x_1537_ = lean_byte_array_size(v_array_1483_);
v___x_1538_ = lean_nat_dec_le(v___x_1537_, v___y_1536_);
if (v___x_1538_ == 0)
{
lean_dec(v_stop_1534_);
v___y_1493_ = v___y_1536_;
goto v___jp_1492_;
}
else
{
uint8_t v___x_1539_; 
v___x_1539_ = lean_nat_dec_lt(v___y_1536_, v_stop_1534_);
lean_dec(v_stop_1534_);
if (v___x_1539_ == 0)
{
v___y_1493_ = v___y_1536_;
goto v___jp_1492_;
}
else
{
lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1548_; 
lean_inc_ref(v_array_1483_);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_it_1482_);
if (v_isSharedCheck_1548_ == 0)
{
lean_object* v_unused_1549_; lean_object* v_unused_1550_; 
v_unused_1549_ = lean_ctor_get(v_it_1482_, 1);
lean_dec(v_unused_1549_);
v_unused_1550_ = lean_ctor_get(v_it_1482_, 0);
lean_dec(v_unused_1550_);
v___x_1541_ = v_it_1482_;
v_isShared_1542_ = v_isSharedCheck_1548_;
goto v_resetjp_1540_;
}
else
{
lean_dec(v_it_1482_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1548_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 1, v___y_1536_);
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_array_1483_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v___y_1536_);
v___x_1544_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = lean_box(0);
v___x_1546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1544_);
lean_ctor_set(v___x_1546_, 1, v___x_1545_);
return v___x_1546_;
}
}
}
}
}
v___jp_1551_:
{
uint8_t v___x_1553_; 
v___x_1553_ = lean_nat_dec_le(v_idx_1484_, v___y_1552_);
if (v___x_1553_ == 0)
{
lean_dec(v___y_1552_);
lean_inc(v_idx_1484_);
v___y_1536_ = v_idx_1484_;
goto v___jp_1535_;
}
else
{
lean_object* v___x_1554_; uint8_t v___x_1555_; 
v___x_1554_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1555_ = lean_nat_dec_lt(v___y_1552_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_dec(v___y_1552_);
lean_inc(v_idx_1484_);
v___y_1536_ = v_idx_1484_;
goto v___jp_1535_;
}
else
{
size_t v___x_1556_; size_t v___x_1557_; size_t v___x_1558_; lean_object* v___x_1559_; 
v___x_1556_ = lean_usize_of_nat(v_idx_1484_);
v___x_1557_ = lean_usize_of_nat(v___y_1552_);
lean_dec(v___y_1552_);
v___x_1558_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1483_, v___x_1556_, v___x_1557_);
v___x_1559_ = lean_usize_to_nat(v___x_1558_);
v___y_1536_ = v___x_1559_;
goto v___jp_1535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod___boxed(lean_object* v_limits_1562_, lean_object* v_it_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_1562_, v_it_1563_);
lean_dec_ref(v_limits_1562_);
return v_res_1564_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(lean_object* v_a_1565_, size_t v_i_1566_, size_t v_stop_1567_){
_start:
{
uint8_t v___x_1572_; 
v___x_1572_ = lean_usize_dec_lt(v_i_1566_, v_stop_1567_);
if (v___x_1572_ == 0)
{
return v_i_1566_;
}
else
{
uint8_t v___x_1573_; uint8_t v___x_1629_; uint8_t v___x_1630_; 
v___x_1573_ = lean_byte_array_uget(v_a_1565_, v_i_1566_);
v___x_1629_ = 48;
v___x_1630_ = lean_uint8_dec_le(v___x_1629_, v___x_1573_);
if (v___x_1630_ == 0)
{
goto v___jp_1624_;
}
else
{
uint8_t v___x_1631_; uint8_t v___x_1632_; 
v___x_1631_ = 57;
v___x_1632_ = lean_uint8_dec_le(v___x_1573_, v___x_1631_);
if (v___x_1632_ == 0)
{
goto v___jp_1624_;
}
else
{
goto v___jp_1568_;
}
}
v___jp_1574_:
{
uint8_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = 45;
v___x_1576_ = lean_uint8_dec_eq(v___x_1573_, v___x_1575_);
if (v___x_1576_ == 0)
{
uint8_t v___x_1577_; uint8_t v___x_1578_; 
v___x_1577_ = 46;
v___x_1578_ = lean_uint8_dec_eq(v___x_1573_, v___x_1577_);
if (v___x_1578_ == 0)
{
uint8_t v___x_1579_; uint8_t v___x_1580_; 
v___x_1579_ = 95;
v___x_1580_ = lean_uint8_dec_eq(v___x_1573_, v___x_1579_);
if (v___x_1580_ == 0)
{
uint8_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = 126;
v___x_1582_ = lean_uint8_dec_eq(v___x_1573_, v___x_1581_);
if (v___x_1582_ == 0)
{
uint8_t v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = 33;
v___x_1584_ = lean_uint8_dec_eq(v___x_1573_, v___x_1583_);
if (v___x_1584_ == 0)
{
uint8_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1585_ = 36;
v___x_1586_ = lean_uint8_dec_eq(v___x_1573_, v___x_1585_);
if (v___x_1586_ == 0)
{
uint8_t v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = 38;
v___x_1588_ = lean_uint8_dec_eq(v___x_1573_, v___x_1587_);
if (v___x_1588_ == 0)
{
uint8_t v___x_1589_; uint8_t v___x_1590_; 
v___x_1589_ = 39;
v___x_1590_ = lean_uint8_dec_eq(v___x_1573_, v___x_1589_);
if (v___x_1590_ == 0)
{
uint8_t v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = 40;
v___x_1592_ = lean_uint8_dec_eq(v___x_1573_, v___x_1591_);
if (v___x_1592_ == 0)
{
uint8_t v___x_1593_; uint8_t v___x_1594_; 
v___x_1593_ = 41;
v___x_1594_ = lean_uint8_dec_eq(v___x_1573_, v___x_1593_);
if (v___x_1594_ == 0)
{
uint8_t v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = 42;
v___x_1596_ = lean_uint8_dec_eq(v___x_1573_, v___x_1595_);
if (v___x_1596_ == 0)
{
uint8_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = 43;
v___x_1598_ = lean_uint8_dec_eq(v___x_1573_, v___x_1597_);
if (v___x_1598_ == 0)
{
uint8_t v___x_1599_; uint8_t v___x_1600_; 
v___x_1599_ = 44;
v___x_1600_ = lean_uint8_dec_eq(v___x_1573_, v___x_1599_);
if (v___x_1600_ == 0)
{
uint8_t v___x_1601_; uint8_t v___x_1602_; 
v___x_1601_ = 59;
v___x_1602_ = lean_uint8_dec_eq(v___x_1573_, v___x_1601_);
if (v___x_1602_ == 0)
{
uint8_t v___x_1603_; uint8_t v___x_1604_; 
v___x_1603_ = 61;
v___x_1604_ = lean_uint8_dec_eq(v___x_1573_, v___x_1603_);
if (v___x_1604_ == 0)
{
uint8_t v___x_1605_; uint8_t v___x_1606_; 
v___x_1605_ = 58;
v___x_1606_ = lean_uint8_dec_eq(v___x_1573_, v___x_1605_);
if (v___x_1606_ == 0)
{
uint8_t v___x_1607_; uint8_t v___x_1608_; 
v___x_1607_ = 64;
v___x_1608_ = lean_uint8_dec_eq(v___x_1573_, v___x_1607_);
if (v___x_1608_ == 0)
{
uint8_t v___x_1609_; uint8_t v___x_1610_; 
v___x_1609_ = 47;
v___x_1610_ = lean_uint8_dec_eq(v___x_1573_, v___x_1609_);
if (v___x_1610_ == 0)
{
uint8_t v___x_1611_; uint8_t v___x_1612_; 
v___x_1611_ = 63;
v___x_1612_ = lean_uint8_dec_eq(v___x_1573_, v___x_1611_);
if (v___x_1612_ == 0)
{
uint8_t v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = 37;
v___x_1614_ = lean_uint8_dec_eq(v___x_1573_, v___x_1613_);
if (v___x_1614_ == 0)
{
uint8_t v___x_1615_; uint8_t v___x_1616_; 
v___x_1615_ = 91;
v___x_1616_ = lean_uint8_dec_eq(v___x_1573_, v___x_1615_);
if (v___x_1616_ == 0)
{
uint8_t v___x_1617_; uint8_t v___x_1618_; 
v___x_1617_ = 93;
v___x_1618_ = lean_uint8_dec_eq(v___x_1573_, v___x_1617_);
if (v___x_1618_ == 0)
{
return v_i_1566_;
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
else
{
goto v___jp_1568_;
}
}
v___jp_1619_:
{
uint8_t v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = 65;
v___x_1621_ = lean_uint8_dec_le(v___x_1620_, v___x_1573_);
if (v___x_1621_ == 0)
{
goto v___jp_1574_;
}
else
{
uint8_t v___x_1622_; uint8_t v___x_1623_; 
v___x_1622_ = 90;
v___x_1623_ = lean_uint8_dec_le(v___x_1573_, v___x_1622_);
if (v___x_1623_ == 0)
{
goto v___jp_1574_;
}
else
{
goto v___jp_1568_;
}
}
}
v___jp_1624_:
{
uint8_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1625_ = 97;
v___x_1626_ = lean_uint8_dec_le(v___x_1625_, v___x_1573_);
if (v___x_1626_ == 0)
{
goto v___jp_1619_;
}
else
{
uint8_t v___x_1627_; uint8_t v___x_1628_; 
v___x_1627_ = 122;
v___x_1628_ = lean_uint8_dec_le(v___x_1573_, v___x_1627_);
if (v___x_1628_ == 0)
{
goto v___jp_1619_;
}
else
{
goto v___jp_1568_;
}
}
}
}
v___jp_1568_:
{
size_t v___x_1569_; size_t v___x_1570_; 
v___x_1569_ = ((size_t)1ULL);
v___x_1570_ = lean_usize_add(v_i_1566_, v___x_1569_);
v_i_1566_ = v___x_1570_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg___boxed(lean_object* v_a_1633_, lean_object* v_i_1634_, lean_object* v_stop_1635_){
_start:
{
size_t v_i_boxed_1636_; size_t v_stop_boxed_1637_; size_t v_res_1638_; lean_object* v_r_1639_; 
v_i_boxed_1636_ = lean_unbox_usize(v_i_1634_);
lean_dec(v_i_1634_);
v_stop_boxed_1637_ = lean_unbox_usize(v_stop_1635_);
lean_dec(v_stop_1635_);
v_res_1638_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1633_, v_i_boxed_1636_, v_stop_boxed_1637_);
lean_dec_ref(v_a_1633_);
v_r_1639_ = lean_box_usize(v_res_1638_);
return v_r_1639_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(lean_object* v_limits_1643_, lean_object* v_a_1644_){
_start:
{
lean_object* v_pos_1646_; uint8_t v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; uint8_t v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1701_; uint8_t v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v_maxUriLength_1714_; lean_object* v_array_1715_; lean_object* v_idx_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1771_; 
v_maxUriLength_1714_ = lean_ctor_get(v_limits_1643_, 4);
v_array_1715_ = lean_ctor_get(v_a_1644_, 0);
v_idx_1716_ = lean_ctor_get(v_a_1644_, 1);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_a_1644_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1718_ = v_a_1644_;
v_isShared_1719_ = v_isSharedCheck_1771_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_idx_1716_);
lean_inc(v_array_1715_);
lean_dec(v_a_1644_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1771_;
goto v_resetjp_1717_;
}
v___jp_1645_:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_1648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1648_, 0, v_pos_1646_);
lean_ctor_set(v___x_1648_, 1, v___x_1647_);
return v___x_1648_;
}
v___jp_1649_:
{
uint8_t v___x_1653_; uint8_t v___x_1654_; 
v___x_1653_ = 45;
v___x_1654_ = lean_uint8_dec_eq(v___y_1650_, v___x_1653_);
if (v___x_1654_ == 0)
{
uint8_t v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = 46;
v___x_1656_ = lean_uint8_dec_eq(v___y_1650_, v___x_1655_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; uint8_t v___x_1658_; 
v___x_1657_ = 95;
v___x_1658_ = lean_uint8_dec_eq(v___y_1650_, v___x_1657_);
if (v___x_1658_ == 0)
{
uint8_t v___x_1659_; uint8_t v___x_1660_; 
v___x_1659_ = 126;
v___x_1660_ = lean_uint8_dec_eq(v___y_1650_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; uint8_t v___x_1662_; 
v___x_1661_ = 33;
v___x_1662_ = lean_uint8_dec_eq(v___y_1650_, v___x_1661_);
if (v___x_1662_ == 0)
{
uint8_t v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = 36;
v___x_1664_ = lean_uint8_dec_eq(v___y_1650_, v___x_1663_);
if (v___x_1664_ == 0)
{
uint8_t v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = 38;
v___x_1666_ = lean_uint8_dec_eq(v___y_1650_, v___x_1665_);
if (v___x_1666_ == 0)
{
uint8_t v___x_1667_; uint8_t v___x_1668_; 
v___x_1667_ = 39;
v___x_1668_ = lean_uint8_dec_eq(v___y_1650_, v___x_1667_);
if (v___x_1668_ == 0)
{
uint8_t v___x_1669_; uint8_t v___x_1670_; 
v___x_1669_ = 40;
v___x_1670_ = lean_uint8_dec_eq(v___y_1650_, v___x_1669_);
if (v___x_1670_ == 0)
{
uint8_t v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = 41;
v___x_1672_ = lean_uint8_dec_eq(v___y_1650_, v___x_1671_);
if (v___x_1672_ == 0)
{
uint8_t v___x_1673_; uint8_t v___x_1674_; 
v___x_1673_ = 42;
v___x_1674_ = lean_uint8_dec_eq(v___y_1650_, v___x_1673_);
if (v___x_1674_ == 0)
{
uint8_t v___x_1675_; uint8_t v___x_1676_; 
v___x_1675_ = 43;
v___x_1676_ = lean_uint8_dec_eq(v___y_1650_, v___x_1675_);
if (v___x_1676_ == 0)
{
uint8_t v___x_1677_; uint8_t v___x_1678_; 
v___x_1677_ = 44;
v___x_1678_ = lean_uint8_dec_eq(v___y_1650_, v___x_1677_);
if (v___x_1678_ == 0)
{
uint8_t v___x_1679_; uint8_t v___x_1680_; 
v___x_1679_ = 59;
v___x_1680_ = lean_uint8_dec_eq(v___y_1650_, v___x_1679_);
if (v___x_1680_ == 0)
{
uint8_t v___x_1681_; uint8_t v___x_1682_; 
v___x_1681_ = 61;
v___x_1682_ = lean_uint8_dec_eq(v___y_1650_, v___x_1681_);
if (v___x_1682_ == 0)
{
uint8_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1683_ = 58;
v___x_1684_ = lean_uint8_dec_eq(v___y_1650_, v___x_1683_);
if (v___x_1684_ == 0)
{
uint8_t v___x_1685_; uint8_t v___x_1686_; 
v___x_1685_ = 64;
v___x_1686_ = lean_uint8_dec_eq(v___y_1650_, v___x_1685_);
if (v___x_1686_ == 0)
{
uint8_t v___x_1687_; uint8_t v___x_1688_; 
v___x_1687_ = 47;
v___x_1688_ = lean_uint8_dec_eq(v___y_1650_, v___x_1687_);
if (v___x_1688_ == 0)
{
uint8_t v___x_1689_; uint8_t v___x_1690_; 
v___x_1689_ = 63;
v___x_1690_ = lean_uint8_dec_eq(v___y_1650_, v___x_1689_);
if (v___x_1690_ == 0)
{
uint8_t v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = 37;
v___x_1692_ = lean_uint8_dec_eq(v___y_1650_, v___x_1691_);
if (v___x_1692_ == 0)
{
uint8_t v___x_1693_; uint8_t v___x_1694_; 
v___x_1693_ = 91;
v___x_1694_ = lean_uint8_dec_eq(v___y_1650_, v___x_1693_);
if (v___x_1694_ == 0)
{
uint8_t v___x_1695_; uint8_t v___x_1696_; 
v___x_1695_ = 93;
v___x_1696_ = lean_uint8_dec_eq(v___y_1650_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v___y_1651_);
lean_ctor_set(v___x_1697_, 1, v___y_1652_);
return v___x_1697_;
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
else
{
lean_dec_ref(v___y_1652_);
v_pos_1646_ = v___y_1651_;
goto v___jp_1645_;
}
}
v___jp_1698_:
{
uint8_t v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = 65;
v___x_1703_ = lean_uint8_dec_le(v___x_1702_, v___y_1699_);
if (v___x_1703_ == 0)
{
v___y_1650_ = v___y_1699_;
v___y_1651_ = v___y_1700_;
v___y_1652_ = v___y_1701_;
goto v___jp_1649_;
}
else
{
uint8_t v___x_1704_; uint8_t v___x_1705_; 
v___x_1704_ = 90;
v___x_1705_ = lean_uint8_dec_le(v___y_1699_, v___x_1704_);
if (v___x_1705_ == 0)
{
v___y_1650_ = v___y_1699_;
v___y_1651_ = v___y_1700_;
v___y_1652_ = v___y_1701_;
goto v___jp_1649_;
}
else
{
lean_dec_ref(v___y_1701_);
v_pos_1646_ = v___y_1700_;
goto v___jp_1645_;
}
}
}
v___jp_1706_:
{
uint8_t v___x_1710_; uint8_t v___x_1711_; 
v___x_1710_ = 97;
v___x_1711_ = lean_uint8_dec_le(v___x_1710_, v___y_1707_);
if (v___x_1711_ == 0)
{
v___y_1699_ = v___y_1707_;
v___y_1700_ = v___y_1708_;
v___y_1701_ = v___y_1709_;
goto v___jp_1698_;
}
else
{
uint8_t v___x_1712_; uint8_t v___x_1713_; 
v___x_1712_ = 122;
v___x_1713_ = lean_uint8_dec_le(v___y_1707_, v___x_1712_);
if (v___x_1713_ == 0)
{
v___y_1699_ = v___y_1707_;
v___y_1700_ = v___y_1708_;
v___y_1701_ = v___y_1709_;
goto v___jp_1698_;
}
else
{
lean_dec_ref(v___y_1709_);
v_pos_1646_ = v___y_1708_;
goto v___jp_1645_;
}
}
}
v_resetjp_1717_:
{
lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v_lower_1723_; lean_object* v_upper_1724_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1744_; lean_object* v_stop_1751_; lean_object* v___y_1753_; lean_object* v___y_1761_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v_stop_1751_ = lean_nat_add(v_idx_1716_, v_maxUriLength_1714_);
v___x_1769_ = lean_byte_array_size(v_array_1715_);
v___x_1770_ = lean_nat_dec_le(v_stop_1751_, v___x_1769_);
if (v___x_1770_ == 0)
{
v___y_1761_ = v___x_1769_;
goto v___jp_1760_;
}
else
{
lean_inc(v_stop_1751_);
v___y_1761_ = v_stop_1751_;
goto v___jp_1760_;
}
v___jp_1720_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
lean_inc_ref(v_array_1715_);
v___x_1725_ = l_ByteArray_toByteSlice(v_array_1715_, v_lower_1723_, v_upper_1724_);
v___x_1726_ = l_ByteSlice_size(v___x_1725_);
v___x_1727_ = lean_nat_dec_eq(v___x_1726_, v_maxUriLength_1714_);
lean_dec(v___x_1726_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; 
lean_dec(v___y_1721_);
lean_dec_ref(v_array_1715_);
v___x_1728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___y_1722_);
lean_ctor_set(v___x_1728_, 1, v___x_1725_);
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; uint8_t v___x_1730_; 
v___x_1729_ = lean_byte_array_size(v_array_1715_);
v___x_1730_ = lean_nat_dec_lt(v___y_1721_, v___x_1729_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; 
lean_dec(v___y_1721_);
lean_dec_ref(v_array_1715_);
v___x_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___y_1722_);
lean_ctor_set(v___x_1731_, 1, v___x_1725_);
return v___x_1731_;
}
else
{
uint8_t v___x_1732_; uint8_t v___x_1733_; uint8_t v___x_1734_; 
v___x_1732_ = lean_byte_array_fget(v_array_1715_, v___y_1721_);
lean_dec(v___y_1721_);
lean_dec_ref(v_array_1715_);
v___x_1733_ = 48;
v___x_1734_ = lean_uint8_dec_le(v___x_1733_, v___x_1732_);
if (v___x_1734_ == 0)
{
v___y_1707_ = v___x_1732_;
v___y_1708_ = v___y_1722_;
v___y_1709_ = v___x_1725_;
goto v___jp_1706_;
}
else
{
uint8_t v___x_1735_; uint8_t v___x_1736_; 
v___x_1735_ = 57;
v___x_1736_ = lean_uint8_dec_le(v___x_1732_, v___x_1735_);
if (v___x_1736_ == 0)
{
v___y_1707_ = v___x_1732_;
v___y_1708_ = v___y_1722_;
v___y_1709_ = v___x_1725_;
goto v___jp_1706_;
}
else
{
lean_dec_ref(v___x_1725_);
v_pos_1646_ = v___y_1722_;
goto v___jp_1645_;
}
}
}
}
}
v___jp_1737_:
{
uint8_t v___x_1742_; 
v___x_1742_ = lean_nat_dec_le(v___y_1738_, v___y_1739_);
if (v___x_1742_ == 0)
{
v___y_1721_ = v___y_1738_;
v___y_1722_ = v___y_1740_;
v_lower_1723_ = v___y_1741_;
v_upper_1724_ = v___y_1739_;
goto v___jp_1720_;
}
else
{
lean_dec(v___y_1739_);
lean_inc(v___y_1738_);
v___y_1721_ = v___y_1738_;
v___y_1722_ = v___y_1740_;
v_lower_1723_ = v___y_1741_;
v_upper_1724_ = v___y_1738_;
goto v___jp_1720_;
}
}
v___jp_1743_:
{
lean_object* v___x_1746_; 
lean_inc(v___y_1744_);
lean_inc_ref(v_array_1715_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 1, v___y_1744_);
v___x_1746_ = v___x_1718_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v_array_1715_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v___y_1744_);
v___x_1746_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; uint8_t v___x_1749_; 
v___x_1747_ = lean_unsigned_to_nat(0u);
v___x_1748_ = lean_byte_array_size(v_array_1715_);
v___x_1749_ = lean_nat_dec_le(v_idx_1716_, v___x_1747_);
if (v___x_1749_ == 0)
{
v___y_1738_ = v___y_1744_;
v___y_1739_ = v___x_1748_;
v___y_1740_ = v___x_1746_;
v___y_1741_ = v_idx_1716_;
goto v___jp_1737_;
}
else
{
lean_dec(v_idx_1716_);
v___y_1738_ = v___y_1744_;
v___y_1739_ = v___x_1748_;
v___y_1740_ = v___x_1746_;
v___y_1741_ = v___x_1747_;
goto v___jp_1737_;
}
}
}
v___jp_1752_:
{
lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1754_ = lean_byte_array_size(v_array_1715_);
v___x_1755_ = lean_nat_dec_le(v___x_1754_, v___y_1753_);
if (v___x_1755_ == 0)
{
lean_dec(v_stop_1751_);
v___y_1744_ = v___y_1753_;
goto v___jp_1743_;
}
else
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_nat_dec_lt(v___y_1753_, v_stop_1751_);
lean_dec(v_stop_1751_);
if (v___x_1756_ == 0)
{
v___y_1744_ = v___y_1753_;
goto v___jp_1743_;
}
else
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
lean_del_object(v___x_1718_);
lean_dec(v_idx_1716_);
v___x_1757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1757_, 0, v_array_1715_);
lean_ctor_set(v___x_1757_, 1, v___y_1753_);
v___x_1758_ = lean_box(0);
v___x_1759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1757_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
return v___x_1759_;
}
}
}
v___jp_1760_:
{
uint8_t v___x_1762_; 
v___x_1762_ = lean_nat_dec_le(v_idx_1716_, v___y_1761_);
if (v___x_1762_ == 0)
{
lean_dec(v___y_1761_);
lean_inc(v_idx_1716_);
v___y_1753_ = v_idx_1716_;
goto v___jp_1752_;
}
else
{
lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1764_ = lean_nat_dec_lt(v___y_1761_, v___x_1763_);
if (v___x_1764_ == 0)
{
lean_dec(v___y_1761_);
lean_inc(v_idx_1716_);
v___y_1753_ = v_idx_1716_;
goto v___jp_1752_;
}
else
{
size_t v___x_1765_; size_t v___x_1766_; size_t v___x_1767_; lean_object* v___x_1768_; 
v___x_1765_ = lean_usize_of_nat(v_idx_1716_);
v___x_1766_ = lean_usize_of_nat(v___y_1761_);
lean_dec(v___y_1761_);
v___x_1767_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_array_1715_, v___x_1765_, v___x_1766_);
v___x_1768_ = lean_usize_to_nat(v___x_1767_);
v___y_1753_ = v___x_1768_;
goto v___jp_1752_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___boxed(lean_object* v_limits_1772_, lean_object* v_a_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_1772_, v_a_1773_);
lean_dec_ref(v_limits_1772_);
return v_res_1774_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(lean_object* v_a_1775_, size_t v_i_1776_, size_t v_stop_1777_, lean_object* v_hs_1778_){
_start:
{
size_t v___x_1779_; 
v___x_1779_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1775_, v_i_1776_, v_stop_1777_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___boxed(lean_object* v_a_1780_, lean_object* v_i_1781_, lean_object* v_stop_1782_, lean_object* v_hs_1783_){
_start:
{
size_t v_i_boxed_1784_; size_t v_stop_boxed_1785_; size_t v_res_1786_; lean_object* v_r_1787_; 
v_i_boxed_1784_ = lean_unbox_usize(v_i_1781_);
lean_dec(v_i_1781_);
v_stop_boxed_1785_ = lean_unbox_usize(v_stop_1782_);
lean_dec(v_stop_1782_);
v_res_1786_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(v_a_1780_, v_i_boxed_1784_, v_stop_boxed_1785_, v_hs_1783_);
lean_dec_ref(v_a_1780_);
v_r_1787_ = lean_box_usize(v_res_1786_);
return v_r_1787_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(uint8_t v_c_1788_){
_start:
{
uint8_t v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = 48;
v___x_1839_ = lean_uint8_dec_le(v___x_1838_, v_c_1788_);
if (v___x_1839_ == 0)
{
goto v___jp_1833_;
}
else
{
uint8_t v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = 57;
v___x_1841_ = lean_uint8_dec_le(v_c_1788_, v___x_1840_);
if (v___x_1841_ == 0)
{
goto v___jp_1833_;
}
else
{
return v___x_1841_;
}
}
v___jp_1789_:
{
uint8_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1790_ = 45;
v___x_1791_ = lean_uint8_dec_eq(v_c_1788_, v___x_1790_);
if (v___x_1791_ == 0)
{
uint8_t v___x_1792_; uint8_t v___x_1793_; 
v___x_1792_ = 46;
v___x_1793_ = lean_uint8_dec_eq(v_c_1788_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint8_t v___x_1794_; uint8_t v___x_1795_; 
v___x_1794_ = 95;
v___x_1795_ = lean_uint8_dec_eq(v_c_1788_, v___x_1794_);
if (v___x_1795_ == 0)
{
uint8_t v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = 126;
v___x_1797_ = lean_uint8_dec_eq(v_c_1788_, v___x_1796_);
if (v___x_1797_ == 0)
{
uint8_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = 33;
v___x_1799_ = lean_uint8_dec_eq(v_c_1788_, v___x_1798_);
if (v___x_1799_ == 0)
{
uint8_t v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = 36;
v___x_1801_ = lean_uint8_dec_eq(v_c_1788_, v___x_1800_);
if (v___x_1801_ == 0)
{
uint8_t v___x_1802_; uint8_t v___x_1803_; 
v___x_1802_ = 38;
v___x_1803_ = lean_uint8_dec_eq(v_c_1788_, v___x_1802_);
if (v___x_1803_ == 0)
{
uint8_t v___x_1804_; uint8_t v___x_1805_; 
v___x_1804_ = 39;
v___x_1805_ = lean_uint8_dec_eq(v_c_1788_, v___x_1804_);
if (v___x_1805_ == 0)
{
uint8_t v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = 40;
v___x_1807_ = lean_uint8_dec_eq(v_c_1788_, v___x_1806_);
if (v___x_1807_ == 0)
{
uint8_t v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = 41;
v___x_1809_ = lean_uint8_dec_eq(v_c_1788_, v___x_1808_);
if (v___x_1809_ == 0)
{
uint8_t v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = 42;
v___x_1811_ = lean_uint8_dec_eq(v_c_1788_, v___x_1810_);
if (v___x_1811_ == 0)
{
uint8_t v___x_1812_; uint8_t v___x_1813_; 
v___x_1812_ = 43;
v___x_1813_ = lean_uint8_dec_eq(v_c_1788_, v___x_1812_);
if (v___x_1813_ == 0)
{
uint8_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = 44;
v___x_1815_ = lean_uint8_dec_eq(v_c_1788_, v___x_1814_);
if (v___x_1815_ == 0)
{
uint8_t v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = 59;
v___x_1817_ = lean_uint8_dec_eq(v_c_1788_, v___x_1816_);
if (v___x_1817_ == 0)
{
uint8_t v___x_1818_; uint8_t v___x_1819_; 
v___x_1818_ = 61;
v___x_1819_ = lean_uint8_dec_eq(v_c_1788_, v___x_1818_);
if (v___x_1819_ == 0)
{
uint8_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1820_ = 58;
v___x_1821_ = lean_uint8_dec_eq(v_c_1788_, v___x_1820_);
if (v___x_1821_ == 0)
{
uint8_t v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = 64;
v___x_1823_ = lean_uint8_dec_eq(v_c_1788_, v___x_1822_);
if (v___x_1823_ == 0)
{
uint8_t v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = 37;
v___x_1825_ = lean_uint8_dec_eq(v_c_1788_, v___x_1824_);
if (v___x_1825_ == 0)
{
uint8_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = 47;
v___x_1827_ = lean_uint8_dec_eq(v_c_1788_, v___x_1826_);
return v___x_1827_;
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
else
{
return v___x_1817_;
}
}
else
{
return v___x_1815_;
}
}
else
{
return v___x_1813_;
}
}
else
{
return v___x_1811_;
}
}
else
{
return v___x_1809_;
}
}
else
{
return v___x_1807_;
}
}
else
{
return v___x_1805_;
}
}
else
{
return v___x_1803_;
}
}
else
{
return v___x_1801_;
}
}
else
{
return v___x_1799_;
}
}
else
{
return v___x_1797_;
}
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
v___jp_1828_:
{
uint8_t v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = 65;
v___x_1830_ = lean_uint8_dec_le(v___x_1829_, v_c_1788_);
if (v___x_1830_ == 0)
{
goto v___jp_1789_;
}
else
{
uint8_t v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = 90;
v___x_1832_ = lean_uint8_dec_le(v_c_1788_, v___x_1831_);
if (v___x_1832_ == 0)
{
goto v___jp_1789_;
}
else
{
return v___x_1832_;
}
}
}
v___jp_1833_:
{
uint8_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = 97;
v___x_1835_ = lean_uint8_dec_le(v___x_1834_, v_c_1788_);
if (v___x_1835_ == 0)
{
goto v___jp_1828_;
}
else
{
uint8_t v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = 122;
v___x_1837_ = lean_uint8_dec_le(v_c_1788_, v___x_1836_);
if (v___x_1837_ == 0)
{
goto v___jp_1828_;
}
else
{
return v___x_1837_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte___boxed(lean_object* v_c_1842_){
_start:
{
uint8_t v_c_boxed_1843_; uint8_t v_res_1844_; lean_object* v_r_1845_; 
v_c_boxed_1843_ = lean_unbox(v_c_1842_);
v_res_1844_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(v_c_boxed_1843_);
v_r_1845_ = lean_box(v_res_1844_);
return v_r_1845_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(uint8_t v_c_1846_){
_start:
{
uint8_t v___x_1898_; uint8_t v___x_1899_; 
v___x_1898_ = 48;
v___x_1899_ = lean_uint8_dec_le(v___x_1898_, v_c_1846_);
if (v___x_1899_ == 0)
{
goto v___jp_1893_;
}
else
{
uint8_t v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = 57;
v___x_1901_ = lean_uint8_dec_le(v_c_1846_, v___x_1900_);
if (v___x_1901_ == 0)
{
goto v___jp_1893_;
}
else
{
return v___x_1901_;
}
}
v___jp_1847_:
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 45;
v___x_1849_ = lean_uint8_dec_eq(v_c_1846_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 46;
v___x_1851_ = lean_uint8_dec_eq(v_c_1846_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = 95;
v___x_1853_ = lean_uint8_dec_eq(v_c_1846_, v___x_1852_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = 126;
v___x_1855_ = lean_uint8_dec_eq(v_c_1846_, v___x_1854_);
if (v___x_1855_ == 0)
{
uint8_t v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = 33;
v___x_1857_ = lean_uint8_dec_eq(v_c_1846_, v___x_1856_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 36;
v___x_1859_ = lean_uint8_dec_eq(v_c_1846_, v___x_1858_);
if (v___x_1859_ == 0)
{
uint8_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 38;
v___x_1861_ = lean_uint8_dec_eq(v_c_1846_, v___x_1860_);
if (v___x_1861_ == 0)
{
uint8_t v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = 39;
v___x_1863_ = lean_uint8_dec_eq(v_c_1846_, v___x_1862_);
if (v___x_1863_ == 0)
{
uint8_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 40;
v___x_1865_ = lean_uint8_dec_eq(v_c_1846_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 41;
v___x_1867_ = lean_uint8_dec_eq(v_c_1846_, v___x_1866_);
if (v___x_1867_ == 0)
{
uint8_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = 42;
v___x_1869_ = lean_uint8_dec_eq(v_c_1846_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint8_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 43;
v___x_1871_ = lean_uint8_dec_eq(v_c_1846_, v___x_1870_);
if (v___x_1871_ == 0)
{
uint8_t v___x_1872_; uint8_t v___x_1873_; 
v___x_1872_ = 44;
v___x_1873_ = lean_uint8_dec_eq(v_c_1846_, v___x_1872_);
if (v___x_1873_ == 0)
{
uint8_t v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = 59;
v___x_1875_ = lean_uint8_dec_eq(v_c_1846_, v___x_1874_);
if (v___x_1875_ == 0)
{
uint8_t v___x_1876_; uint8_t v___x_1877_; 
v___x_1876_ = 61;
v___x_1877_ = lean_uint8_dec_eq(v_c_1846_, v___x_1876_);
if (v___x_1877_ == 0)
{
uint8_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = 58;
v___x_1879_ = lean_uint8_dec_eq(v_c_1846_, v___x_1878_);
if (v___x_1879_ == 0)
{
uint8_t v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = 64;
v___x_1881_ = lean_uint8_dec_eq(v_c_1846_, v___x_1880_);
if (v___x_1881_ == 0)
{
uint8_t v___x_1882_; uint8_t v___x_1883_; 
v___x_1882_ = 47;
v___x_1883_ = lean_uint8_dec_eq(v_c_1846_, v___x_1882_);
if (v___x_1883_ == 0)
{
uint8_t v___x_1884_; uint8_t v___x_1885_; 
v___x_1884_ = 63;
v___x_1885_ = lean_uint8_dec_eq(v_c_1846_, v___x_1884_);
if (v___x_1885_ == 0)
{
uint8_t v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = 37;
v___x_1887_ = lean_uint8_dec_eq(v_c_1846_, v___x_1886_);
return v___x_1887_;
}
else
{
return v___x_1885_;
}
}
else
{
return v___x_1883_;
}
}
else
{
return v___x_1881_;
}
}
else
{
return v___x_1879_;
}
}
else
{
return v___x_1877_;
}
}
else
{
return v___x_1875_;
}
}
else
{
return v___x_1873_;
}
}
else
{
return v___x_1871_;
}
}
else
{
return v___x_1869_;
}
}
else
{
return v___x_1867_;
}
}
else
{
return v___x_1865_;
}
}
else
{
return v___x_1863_;
}
}
else
{
return v___x_1861_;
}
}
else
{
return v___x_1859_;
}
}
else
{
return v___x_1857_;
}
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
v___jp_1888_:
{
uint8_t v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = 65;
v___x_1890_ = lean_uint8_dec_le(v___x_1889_, v_c_1846_);
if (v___x_1890_ == 0)
{
goto v___jp_1847_;
}
else
{
uint8_t v___x_1891_; uint8_t v___x_1892_; 
v___x_1891_ = 90;
v___x_1892_ = lean_uint8_dec_le(v_c_1846_, v___x_1891_);
if (v___x_1892_ == 0)
{
goto v___jp_1847_;
}
else
{
return v___x_1892_;
}
}
}
v___jp_1893_:
{
uint8_t v___x_1894_; uint8_t v___x_1895_; 
v___x_1894_ = 97;
v___x_1895_ = lean_uint8_dec_le(v___x_1894_, v_c_1846_);
if (v___x_1895_ == 0)
{
goto v___jp_1888_;
}
else
{
uint8_t v___x_1896_; uint8_t v___x_1897_; 
v___x_1896_ = 122;
v___x_1897_ = lean_uint8_dec_le(v_c_1846_, v___x_1896_);
if (v___x_1897_ == 0)
{
goto v___jp_1888_;
}
else
{
return v___x_1897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte___boxed(lean_object* v_c_1902_){
_start:
{
uint8_t v_c_boxed_1903_; uint8_t v_res_1904_; lean_object* v_r_1905_; 
v_c_boxed_1903_ = lean_unbox(v_c_1902_);
v_res_1904_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(v_c_boxed_1903_);
v_r_1905_ = lean_box(v_res_1904_);
return v_r_1905_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(lean_object* v_a_1906_, size_t v_i_1907_, size_t v_stop_1908_){
_start:
{
uint8_t v___x_1909_; 
v___x_1909_ = lean_usize_dec_lt(v_i_1907_, v_stop_1908_);
if (v___x_1909_ == 0)
{
return v_i_1907_;
}
else
{
uint8_t v___x_1910_; uint8_t v___x_1911_; uint8_t v___x_1912_; 
v___x_1910_ = lean_byte_array_uget(v_a_1906_, v_i_1907_);
v___x_1911_ = 47;
v___x_1912_ = lean_uint8_dec_eq(v___x_1910_, v___x_1911_);
if (v___x_1912_ == 0)
{
size_t v___x_1913_; size_t v___x_1914_; 
v___x_1913_ = ((size_t)1ULL);
v___x_1914_ = lean_usize_add(v_i_1907_, v___x_1913_);
v_i_1907_ = v___x_1914_;
goto _start;
}
else
{
return v_i_1907_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg___boxed(lean_object* v_a_1916_, lean_object* v_i_1917_, lean_object* v_stop_1918_){
_start:
{
size_t v_i_boxed_1919_; size_t v_stop_boxed_1920_; size_t v_res_1921_; lean_object* v_r_1922_; 
v_i_boxed_1919_ = lean_unbox_usize(v_i_1917_);
lean_dec(v_i_1917_);
v_stop_boxed_1920_ = lean_unbox_usize(v_stop_1918_);
lean_dec(v_stop_1918_);
v_res_1921_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1916_, v_i_boxed_1919_, v_stop_boxed_1920_);
lean_dec_ref(v_a_1916_);
v_r_1922_ = lean_box_usize(v_res_1921_);
return v_r_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(lean_object* v_a_1923_, lean_object* v_i_1924_, lean_object* v_e_1925_, lean_object* v_acc_1926_){
_start:
{
lean_object* v___y_1928_; lean_object* v___y_1950_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1958_ = lean_byte_array_size(v_a_1923_);
v___x_1959_ = lean_nat_dec_le(v_e_1925_, v___x_1958_);
if (v___x_1959_ == 0)
{
v___y_1950_ = v___x_1958_;
goto v___jp_1949_;
}
else
{
lean_inc(v_e_1925_);
v___y_1950_ = v_e_1925_;
goto v___jp_1949_;
}
v___jp_1927_:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1929_ = l_ByteArray_extract(v_a_1923_, v_i_1924_, v___y_1928_);
v___x_1930_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1929_);
if (lean_obj_tag(v___x_1930_) == 0)
{
lean_object* v___x_1931_; 
lean_dec(v___y_1928_);
lean_dec_ref(v_acc_1926_);
lean_dec(v_e_1925_);
lean_dec(v_i_1924_);
v___x_1931_ = lean_box(0);
return v___x_1931_;
}
else
{
lean_object* v_val_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1948_; 
v_val_1932_ = lean_ctor_get(v___x_1930_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___x_1930_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1934_ = v___x_1930_;
v_isShared_1935_ = v_isSharedCheck_1948_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_val_1932_);
lean_dec(v___x_1930_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1948_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1936_; uint8_t v___x_1937_; 
v___x_1936_ = lean_array_push(v_acc_1926_, v_val_1932_);
v___x_1937_ = lean_nat_dec_le(v_i_1924_, v___y_1928_);
lean_dec(v_i_1924_);
if (v___x_1937_ == 0)
{
lean_object* v___x_1939_; 
lean_dec(v___y_1928_);
lean_dec(v_e_1925_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v___x_1936_);
v___x_1939_ = v___x_1934_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___x_1936_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
else
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_nat_dec_lt(v___y_1928_, v_e_1925_);
if (v___x_1941_ == 0)
{
lean_object* v___x_1943_; 
lean_dec(v___y_1928_);
lean_dec(v_e_1925_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v___x_1936_);
v___x_1943_ = v___x_1934_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1936_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
else
{
lean_object* v___x_1945_; lean_object* v___x_1946_; 
lean_del_object(v___x_1934_);
v___x_1945_ = lean_unsigned_to_nat(1u);
v___x_1946_ = lean_nat_add(v___y_1928_, v___x_1945_);
lean_dec(v___y_1928_);
v_i_1924_ = v___x_1946_;
v_acc_1926_ = v___x_1936_;
goto _start;
}
}
}
}
}
v___jp_1949_:
{
uint8_t v___x_1951_; 
v___x_1951_ = lean_nat_dec_le(v_i_1924_, v___y_1950_);
if (v___x_1951_ == 0)
{
lean_dec(v___y_1950_);
lean_inc(v_i_1924_);
v___y_1928_ = v_i_1924_;
goto v___jp_1927_;
}
else
{
lean_object* v___x_1952_; uint8_t v___x_1953_; 
v___x_1952_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1953_ = lean_nat_dec_lt(v___y_1950_, v___x_1952_);
if (v___x_1953_ == 0)
{
lean_dec(v___y_1950_);
lean_inc(v_i_1924_);
v___y_1928_ = v_i_1924_;
goto v___jp_1927_;
}
else
{
size_t v___x_1954_; size_t v___x_1955_; size_t v___x_1956_; lean_object* v___x_1957_; 
v___x_1954_ = lean_usize_of_nat(v_i_1924_);
v___x_1955_ = lean_usize_of_nat(v___y_1950_);
lean_dec(v___y_1950_);
v___x_1956_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1923_, v___x_1954_, v___x_1955_);
v___x_1957_ = lean_usize_to_nat(v___x_1956_);
v___y_1928_ = v___x_1957_;
goto v___jp_1927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom___boxed(lean_object* v_a_1960_, lean_object* v_i_1961_, lean_object* v_e_1962_, lean_object* v_acc_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_1960_, v_i_1961_, v_e_1962_, v_acc_1963_);
lean_dec_ref(v_a_1960_);
return v_res_1964_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(lean_object* v_a_1965_, size_t v_i_1966_, size_t v_stop_1967_, lean_object* v_hs_1968_){
_start:
{
size_t v___x_1969_; 
v___x_1969_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1965_, v_i_1966_, v_stop_1967_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___boxed(lean_object* v_a_1970_, lean_object* v_i_1971_, lean_object* v_stop_1972_, lean_object* v_hs_1973_){
_start:
{
size_t v_i_boxed_1974_; size_t v_stop_boxed_1975_; size_t v_res_1976_; lean_object* v_r_1977_; 
v_i_boxed_1974_ = lean_unbox_usize(v_i_1971_);
lean_dec(v_i_1971_);
v_stop_boxed_1975_ = lean_unbox_usize(v_stop_1972_);
lean_dec(v_stop_1972_);
v_res_1976_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(v_a_1970_, v_i_boxed_1974_, v_stop_boxed_1975_, v_hs_1973_);
lean_dec_ref(v_a_1970_);
v_r_1977_ = lean_box_usize(v_res_1976_);
return v_r_1977_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(lean_object* v_a_1978_, size_t v_i_1979_, size_t v_stop_1980_){
_start:
{
uint8_t v___x_1981_; 
v___x_1981_ = lean_usize_dec_lt(v_i_1979_, v_stop_1980_);
if (v___x_1981_ == 0)
{
return v_i_1979_;
}
else
{
uint8_t v___x_1982_; uint8_t v___x_1983_; uint8_t v___x_1984_; 
v___x_1982_ = lean_byte_array_uget(v_a_1978_, v_i_1979_);
v___x_1983_ = 38;
v___x_1984_ = lean_uint8_dec_eq(v___x_1982_, v___x_1983_);
if (v___x_1984_ == 0)
{
size_t v___x_1985_; size_t v___x_1986_; 
v___x_1985_ = ((size_t)1ULL);
v___x_1986_ = lean_usize_add(v_i_1979_, v___x_1985_);
v_i_1979_ = v___x_1986_;
goto _start;
}
else
{
return v_i_1979_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg___boxed(lean_object* v_a_1988_, lean_object* v_i_1989_, lean_object* v_stop_1990_){
_start:
{
size_t v_i_boxed_1991_; size_t v_stop_boxed_1992_; size_t v_res_1993_; lean_object* v_r_1994_; 
v_i_boxed_1991_ = lean_unbox_usize(v_i_1989_);
lean_dec(v_i_1989_);
v_stop_boxed_1992_ = lean_unbox_usize(v_stop_1990_);
lean_dec(v_stop_1990_);
v_res_1993_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1988_, v_i_boxed_1991_, v_stop_boxed_1992_);
lean_dec_ref(v_a_1988_);
v_r_1994_ = lean_box_usize(v_res_1993_);
return v_r_1994_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(lean_object* v_a_1995_, size_t v_i_1996_, size_t v_stop_1997_){
_start:
{
uint8_t v___x_1998_; 
v___x_1998_ = lean_usize_dec_lt(v_i_1996_, v_stop_1997_);
if (v___x_1998_ == 0)
{
return v_i_1996_;
}
else
{
uint8_t v___x_1999_; uint8_t v___x_2000_; uint8_t v___x_2001_; 
v___x_1999_ = lean_byte_array_uget(v_a_1995_, v_i_1996_);
v___x_2000_ = 61;
v___x_2001_ = lean_uint8_dec_eq(v___x_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
size_t v___x_2002_; size_t v___x_2003_; 
v___x_2002_ = ((size_t)1ULL);
v___x_2003_ = lean_usize_add(v_i_1996_, v___x_2002_);
v_i_1996_ = v___x_2003_;
goto _start;
}
else
{
return v_i_1996_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg___boxed(lean_object* v_a_2005_, lean_object* v_i_2006_, lean_object* v_stop_2007_){
_start:
{
size_t v_i_boxed_2008_; size_t v_stop_boxed_2009_; size_t v_res_2010_; lean_object* v_r_2011_; 
v_i_boxed_2008_ = lean_unbox_usize(v_i_2006_);
lean_dec(v_i_2006_);
v_stop_boxed_2009_ = lean_unbox_usize(v_stop_2007_);
lean_dec(v_stop_2007_);
v_res_2010_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2005_, v_i_boxed_2008_, v_stop_boxed_2009_);
lean_dec_ref(v_a_2005_);
v_r_2011_ = lean_box_usize(v_res_2010_);
return v_r_2011_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(lean_object* v_a_2012_, lean_object* v_i_2013_, lean_object* v_e_2014_, lean_object* v_acc_2015_){
_start:
{
lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v_value_2019_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2053_; lean_object* v___y_2057_; lean_object* v___x_2065_; uint8_t v___x_2066_; 
v___x_2065_ = lean_byte_array_size(v_a_2012_);
v___x_2066_ = lean_nat_dec_le(v_e_2014_, v___x_2065_);
if (v___x_2066_ == 0)
{
v___y_2057_ = v___x_2065_;
goto v___jp_2056_;
}
else
{
lean_inc(v_e_2014_);
v___y_2057_ = v_e_2014_;
goto v___jp_2056_;
}
v___jp_2016_:
{
lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = l_Std_Http_URI_Query_insertEncoded(v_acc_2015_, v___y_2017_, v_value_2019_);
v___x_2021_ = lean_nat_dec_le(v_i_2013_, v___y_2018_);
lean_dec(v_i_2013_);
if (v___x_2021_ == 0)
{
lean_object* v___x_2022_; 
lean_dec(v___y_2018_);
lean_dec(v_e_2014_);
v___x_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2020_);
return v___x_2022_;
}
else
{
uint8_t v___x_2023_; 
v___x_2023_ = lean_nat_dec_lt(v___y_2018_, v_e_2014_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; 
lean_dec(v___y_2018_);
lean_dec(v_e_2014_);
v___x_2024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2020_);
return v___x_2024_;
}
else
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = lean_unsigned_to_nat(1u);
v___x_2026_ = lean_nat_add(v___y_2018_, v___x_2025_);
lean_dec(v___y_2018_);
v_i_2013_ = v___x_2026_;
v_acc_2015_ = v___x_2020_;
goto _start;
}
}
}
v___jp_2028_:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = l_ByteArray_extract(v_a_2012_, v_i_2013_, v___y_2030_);
v___x_2032_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2031_);
if (lean_obj_tag(v___x_2032_) == 0)
{
lean_object* v___x_2033_; 
lean_dec(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec_ref(v_acc_2015_);
lean_dec(v_e_2014_);
lean_dec(v_i_2013_);
v___x_2033_ = lean_box(0);
return v___x_2033_;
}
else
{
lean_object* v_val_2034_; uint8_t v___x_2035_; 
v_val_2034_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_val_2034_);
lean_dec_ref_known(v___x_2032_, 1);
v___x_2035_ = lean_nat_dec_lt(v___y_2030_, v___y_2029_);
if (v___x_2035_ == 0)
{
lean_object* v___x_2036_; 
lean_dec(v___y_2030_);
v___x_2036_ = lean_box(0);
v___y_2017_ = v_val_2034_;
v___y_2018_ = v___y_2029_;
v_value_2019_ = v___x_2036_;
goto v___jp_2016_;
}
else
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2037_ = lean_unsigned_to_nat(1u);
v___x_2038_ = lean_nat_add(v___y_2030_, v___x_2037_);
lean_dec(v___y_2030_);
v___x_2039_ = l_ByteArray_extract(v_a_2012_, v___x_2038_, v___y_2029_);
lean_dec(v___x_2038_);
v___x_2040_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2039_);
if (lean_obj_tag(v___x_2040_) == 0)
{
lean_object* v___x_2041_; 
lean_dec(v_val_2034_);
lean_dec(v___y_2029_);
lean_dec_ref(v_acc_2015_);
lean_dec(v_e_2014_);
lean_dec(v_i_2013_);
v___x_2041_ = lean_box(0);
return v___x_2041_;
}
else
{
v___y_2017_ = v_val_2034_;
v___y_2018_ = v___y_2029_;
v_value_2019_ = v___x_2040_;
goto v___jp_2016_;
}
}
}
}
v___jp_2042_:
{
uint8_t v___x_2045_; 
v___x_2045_ = lean_nat_dec_le(v_i_2013_, v___y_2044_);
if (v___x_2045_ == 0)
{
lean_dec(v___y_2044_);
lean_inc(v_i_2013_);
v___y_2029_ = v___y_2043_;
v___y_2030_ = v_i_2013_;
goto v___jp_2028_;
}
else
{
lean_object* v___x_2046_; uint8_t v___x_2047_; 
v___x_2046_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2047_ = lean_nat_dec_lt(v___y_2044_, v___x_2046_);
if (v___x_2047_ == 0)
{
lean_dec(v___y_2044_);
lean_inc(v_i_2013_);
v___y_2029_ = v___y_2043_;
v___y_2030_ = v_i_2013_;
goto v___jp_2028_;
}
else
{
size_t v___x_2048_; size_t v___x_2049_; size_t v___x_2050_; lean_object* v___x_2051_; 
v___x_2048_ = lean_usize_of_nat(v_i_2013_);
v___x_2049_ = lean_usize_of_nat(v___y_2044_);
lean_dec(v___y_2044_);
v___x_2050_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2012_, v___x_2048_, v___x_2049_);
v___x_2051_ = lean_usize_to_nat(v___x_2050_);
v___y_2029_ = v___y_2043_;
v___y_2030_ = v___x_2051_;
goto v___jp_2028_;
}
}
}
v___jp_2052_:
{
lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = lean_byte_array_size(v_a_2012_);
v___x_2055_ = lean_nat_dec_le(v___y_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
v___y_2043_ = v___y_2053_;
v___y_2044_ = v___x_2054_;
goto v___jp_2042_;
}
else
{
lean_inc(v___y_2053_);
v___y_2043_ = v___y_2053_;
v___y_2044_ = v___y_2053_;
goto v___jp_2042_;
}
}
v___jp_2056_:
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_nat_dec_le(v_i_2013_, v___y_2057_);
if (v___x_2058_ == 0)
{
lean_dec(v___y_2057_);
lean_inc(v_i_2013_);
v___y_2053_ = v_i_2013_;
goto v___jp_2052_;
}
else
{
lean_object* v___x_2059_; uint8_t v___x_2060_; 
v___x_2059_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2060_ = lean_nat_dec_lt(v___y_2057_, v___x_2059_);
if (v___x_2060_ == 0)
{
lean_dec(v___y_2057_);
lean_inc(v_i_2013_);
v___y_2053_ = v_i_2013_;
goto v___jp_2052_;
}
else
{
size_t v___x_2061_; size_t v___x_2062_; size_t v___x_2063_; lean_object* v___x_2064_; 
v___x_2061_ = lean_usize_of_nat(v_i_2013_);
v___x_2062_ = lean_usize_of_nat(v___y_2057_);
lean_dec(v___y_2057_);
v___x_2063_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_2012_, v___x_2061_, v___x_2062_);
v___x_2064_ = lean_usize_to_nat(v___x_2063_);
v___y_2053_ = v___x_2064_;
goto v___jp_2052_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom___boxed(lean_object* v_a_2067_, lean_object* v_i_2068_, lean_object* v_e_2069_, lean_object* v_acc_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2067_, v_i_2068_, v_e_2069_, v_acc_2070_);
lean_dec_ref(v_a_2067_);
return v_res_2071_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(lean_object* v_a_2072_, size_t v_i_2073_, size_t v_stop_2074_, lean_object* v_hs_2075_){
_start:
{
size_t v___x_2076_; 
v___x_2076_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2072_, v_i_2073_, v_stop_2074_);
return v___x_2076_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___boxed(lean_object* v_a_2077_, lean_object* v_i_2078_, lean_object* v_stop_2079_, lean_object* v_hs_2080_){
_start:
{
size_t v_i_boxed_2081_; size_t v_stop_boxed_2082_; size_t v_res_2083_; lean_object* v_r_2084_; 
v_i_boxed_2081_ = lean_unbox_usize(v_i_2078_);
lean_dec(v_i_2078_);
v_stop_boxed_2082_ = lean_unbox_usize(v_stop_2079_);
lean_dec(v_stop_2079_);
v_res_2083_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(v_a_2077_, v_i_boxed_2081_, v_stop_boxed_2082_, v_hs_2080_);
lean_dec_ref(v_a_2077_);
v_r_2084_ = lean_box_usize(v_res_2083_);
return v_r_2084_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(lean_object* v_a_2085_, size_t v_i_2086_, size_t v_stop_2087_, lean_object* v_hs_2088_){
_start:
{
size_t v___x_2089_; 
v___x_2089_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_2085_, v_i_2086_, v_stop_2087_);
return v___x_2089_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___boxed(lean_object* v_a_2090_, lean_object* v_i_2091_, lean_object* v_stop_2092_, lean_object* v_hs_2093_){
_start:
{
size_t v_i_boxed_2094_; size_t v_stop_boxed_2095_; size_t v_res_2096_; lean_object* v_r_2097_; 
v_i_boxed_2094_ = lean_unbox_usize(v_i_2091_);
lean_dec(v_i_2091_);
v_stop_boxed_2095_ = lean_unbox_usize(v_stop_2092_);
lean_dec(v_stop_2092_);
v_res_2096_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(v_a_2090_, v_i_boxed_2094_, v_stop_boxed_2095_, v_hs_2093_);
lean_dec_ref(v_a_2090_);
v_r_2097_ = lean_box_usize(v_res_2096_);
return v_r_2097_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(lean_object* v_xs_2098_, lean_object* v_i_2099_){
_start:
{
lean_object* v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = lean_byte_array_size(v_xs_2098_);
v___x_2101_ = lean_nat_dec_lt(v_i_2099_, v___x_2100_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0___boxed(lean_object* v_xs_2102_, lean_object* v_i_2103_){
_start:
{
uint8_t v_res_2104_; lean_object* v_r_2105_; 
v_res_2104_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_xs_2102_, v_i_2103_);
lean_dec(v_i_2103_);
lean_dec_ref(v_xs_2102_);
v_r_2105_ = lean_box(v_res_2104_);
return v_r_2105_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(lean_object* v_a_2106_, size_t v_i_2107_, size_t v_stop_2108_){
_start:
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_usize_dec_lt(v_i_2107_, v_stop_2108_);
if (v___x_2113_ == 0)
{
return v_i_2107_;
}
else
{
uint8_t v___x_2114_; uint8_t v___x_2166_; uint8_t v___x_2167_; 
v___x_2114_ = lean_byte_array_uget(v_a_2106_, v_i_2107_);
v___x_2166_ = 48;
v___x_2167_ = lean_uint8_dec_le(v___x_2166_, v___x_2114_);
if (v___x_2167_ == 0)
{
goto v___jp_2161_;
}
else
{
uint8_t v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = 57;
v___x_2169_ = lean_uint8_dec_le(v___x_2114_, v___x_2168_);
if (v___x_2169_ == 0)
{
goto v___jp_2161_;
}
else
{
goto v___jp_2109_;
}
}
v___jp_2115_:
{
uint8_t v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = 45;
v___x_2117_ = lean_uint8_dec_eq(v___x_2114_, v___x_2116_);
if (v___x_2117_ == 0)
{
uint8_t v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = 46;
v___x_2119_ = lean_uint8_dec_eq(v___x_2114_, v___x_2118_);
if (v___x_2119_ == 0)
{
uint8_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2120_ = 95;
v___x_2121_ = lean_uint8_dec_eq(v___x_2114_, v___x_2120_);
if (v___x_2121_ == 0)
{
uint8_t v___x_2122_; uint8_t v___x_2123_; 
v___x_2122_ = 126;
v___x_2123_ = lean_uint8_dec_eq(v___x_2114_, v___x_2122_);
if (v___x_2123_ == 0)
{
uint8_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2124_ = 33;
v___x_2125_ = lean_uint8_dec_eq(v___x_2114_, v___x_2124_);
if (v___x_2125_ == 0)
{
uint8_t v___x_2126_; uint8_t v___x_2127_; 
v___x_2126_ = 36;
v___x_2127_ = lean_uint8_dec_eq(v___x_2114_, v___x_2126_);
if (v___x_2127_ == 0)
{
uint8_t v___x_2128_; uint8_t v___x_2129_; 
v___x_2128_ = 38;
v___x_2129_ = lean_uint8_dec_eq(v___x_2114_, v___x_2128_);
if (v___x_2129_ == 0)
{
uint8_t v___x_2130_; uint8_t v___x_2131_; 
v___x_2130_ = 39;
v___x_2131_ = lean_uint8_dec_eq(v___x_2114_, v___x_2130_);
if (v___x_2131_ == 0)
{
uint8_t v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = 40;
v___x_2133_ = lean_uint8_dec_eq(v___x_2114_, v___x_2132_);
if (v___x_2133_ == 0)
{
uint8_t v___x_2134_; uint8_t v___x_2135_; 
v___x_2134_ = 41;
v___x_2135_ = lean_uint8_dec_eq(v___x_2114_, v___x_2134_);
if (v___x_2135_ == 0)
{
uint8_t v___x_2136_; uint8_t v___x_2137_; 
v___x_2136_ = 42;
v___x_2137_ = lean_uint8_dec_eq(v___x_2114_, v___x_2136_);
if (v___x_2137_ == 0)
{
uint8_t v___x_2138_; uint8_t v___x_2139_; 
v___x_2138_ = 43;
v___x_2139_ = lean_uint8_dec_eq(v___x_2114_, v___x_2138_);
if (v___x_2139_ == 0)
{
uint8_t v___x_2140_; uint8_t v___x_2141_; 
v___x_2140_ = 44;
v___x_2141_ = lean_uint8_dec_eq(v___x_2114_, v___x_2140_);
if (v___x_2141_ == 0)
{
uint8_t v___x_2142_; uint8_t v___x_2143_; 
v___x_2142_ = 59;
v___x_2143_ = lean_uint8_dec_eq(v___x_2114_, v___x_2142_);
if (v___x_2143_ == 0)
{
uint8_t v___x_2144_; uint8_t v___x_2145_; 
v___x_2144_ = 61;
v___x_2145_ = lean_uint8_dec_eq(v___x_2114_, v___x_2144_);
if (v___x_2145_ == 0)
{
uint8_t v___x_2146_; uint8_t v___x_2147_; 
v___x_2146_ = 58;
v___x_2147_ = lean_uint8_dec_eq(v___x_2114_, v___x_2146_);
if (v___x_2147_ == 0)
{
uint8_t v___x_2148_; uint8_t v___x_2149_; 
v___x_2148_ = 64;
v___x_2149_ = lean_uint8_dec_eq(v___x_2114_, v___x_2148_);
if (v___x_2149_ == 0)
{
uint8_t v___x_2150_; uint8_t v___x_2151_; 
v___x_2150_ = 47;
v___x_2151_ = lean_uint8_dec_eq(v___x_2114_, v___x_2150_);
if (v___x_2151_ == 0)
{
uint8_t v___x_2152_; uint8_t v___x_2153_; 
v___x_2152_ = 63;
v___x_2153_ = lean_uint8_dec_eq(v___x_2114_, v___x_2152_);
if (v___x_2153_ == 0)
{
uint8_t v___x_2154_; uint8_t v___x_2155_; 
v___x_2154_ = 37;
v___x_2155_ = lean_uint8_dec_eq(v___x_2114_, v___x_2154_);
if (v___x_2155_ == 0)
{
return v_i_2107_;
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
else
{
goto v___jp_2109_;
}
}
v___jp_2156_:
{
uint8_t v___x_2157_; uint8_t v___x_2158_; 
v___x_2157_ = 65;
v___x_2158_ = lean_uint8_dec_le(v___x_2157_, v___x_2114_);
if (v___x_2158_ == 0)
{
goto v___jp_2115_;
}
else
{
uint8_t v___x_2159_; uint8_t v___x_2160_; 
v___x_2159_ = 90;
v___x_2160_ = lean_uint8_dec_le(v___x_2114_, v___x_2159_);
if (v___x_2160_ == 0)
{
goto v___jp_2115_;
}
else
{
goto v___jp_2109_;
}
}
}
v___jp_2161_:
{
uint8_t v___x_2162_; uint8_t v___x_2163_; 
v___x_2162_ = 97;
v___x_2163_ = lean_uint8_dec_le(v___x_2162_, v___x_2114_);
if (v___x_2163_ == 0)
{
goto v___jp_2156_;
}
else
{
uint8_t v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = 122;
v___x_2165_ = lean_uint8_dec_le(v___x_2114_, v___x_2164_);
if (v___x_2165_ == 0)
{
goto v___jp_2156_;
}
else
{
goto v___jp_2109_;
}
}
}
}
v___jp_2109_:
{
size_t v___x_2110_; size_t v___x_2111_; 
v___x_2110_ = ((size_t)1ULL);
v___x_2111_ = lean_usize_add(v_i_2107_, v___x_2110_);
v_i_2107_ = v___x_2111_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg___boxed(lean_object* v_a_2170_, lean_object* v_i_2171_, lean_object* v_stop_2172_){
_start:
{
size_t v_i_boxed_2173_; size_t v_stop_boxed_2174_; size_t v_res_2175_; lean_object* v_r_2176_; 
v_i_boxed_2173_ = lean_unbox_usize(v_i_2171_);
lean_dec(v_i_2171_);
v_stop_boxed_2174_ = lean_unbox_usize(v_stop_2172_);
lean_dec(v_stop_2172_);
v_res_2175_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2170_, v_i_boxed_2173_, v_stop_boxed_2174_);
lean_dec_ref(v_a_2170_);
v_r_2176_ = lean_box_usize(v_res_2175_);
return v_r_2176_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(lean_object* v_a_2177_, size_t v_i_2178_, size_t v_stop_2179_){
_start:
{
uint8_t v___x_2184_; 
v___x_2184_ = lean_usize_dec_lt(v_i_2178_, v_stop_2179_);
if (v___x_2184_ == 0)
{
return v_i_2178_;
}
else
{
uint8_t v___x_2185_; uint8_t v___x_2235_; uint8_t v___x_2236_; 
v___x_2185_ = lean_byte_array_uget(v_a_2177_, v_i_2178_);
v___x_2235_ = 48;
v___x_2236_ = lean_uint8_dec_le(v___x_2235_, v___x_2185_);
if (v___x_2236_ == 0)
{
goto v___jp_2230_;
}
else
{
uint8_t v___x_2237_; uint8_t v___x_2238_; 
v___x_2237_ = 57;
v___x_2238_ = lean_uint8_dec_le(v___x_2185_, v___x_2237_);
if (v___x_2238_ == 0)
{
goto v___jp_2230_;
}
else
{
goto v___jp_2180_;
}
}
v___jp_2186_:
{
uint8_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2187_ = 45;
v___x_2188_ = lean_uint8_dec_eq(v___x_2185_, v___x_2187_);
if (v___x_2188_ == 0)
{
uint8_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = 46;
v___x_2190_ = lean_uint8_dec_eq(v___x_2185_, v___x_2189_);
if (v___x_2190_ == 0)
{
uint8_t v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = 95;
v___x_2192_ = lean_uint8_dec_eq(v___x_2185_, v___x_2191_);
if (v___x_2192_ == 0)
{
uint8_t v___x_2193_; uint8_t v___x_2194_; 
v___x_2193_ = 126;
v___x_2194_ = lean_uint8_dec_eq(v___x_2185_, v___x_2193_);
if (v___x_2194_ == 0)
{
uint8_t v___x_2195_; uint8_t v___x_2196_; 
v___x_2195_ = 33;
v___x_2196_ = lean_uint8_dec_eq(v___x_2185_, v___x_2195_);
if (v___x_2196_ == 0)
{
uint8_t v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = 36;
v___x_2198_ = lean_uint8_dec_eq(v___x_2185_, v___x_2197_);
if (v___x_2198_ == 0)
{
uint8_t v___x_2199_; uint8_t v___x_2200_; 
v___x_2199_ = 38;
v___x_2200_ = lean_uint8_dec_eq(v___x_2185_, v___x_2199_);
if (v___x_2200_ == 0)
{
uint8_t v___x_2201_; uint8_t v___x_2202_; 
v___x_2201_ = 39;
v___x_2202_ = lean_uint8_dec_eq(v___x_2185_, v___x_2201_);
if (v___x_2202_ == 0)
{
uint8_t v___x_2203_; uint8_t v___x_2204_; 
v___x_2203_ = 40;
v___x_2204_ = lean_uint8_dec_eq(v___x_2185_, v___x_2203_);
if (v___x_2204_ == 0)
{
uint8_t v___x_2205_; uint8_t v___x_2206_; 
v___x_2205_ = 41;
v___x_2206_ = lean_uint8_dec_eq(v___x_2185_, v___x_2205_);
if (v___x_2206_ == 0)
{
uint8_t v___x_2207_; uint8_t v___x_2208_; 
v___x_2207_ = 42;
v___x_2208_ = lean_uint8_dec_eq(v___x_2185_, v___x_2207_);
if (v___x_2208_ == 0)
{
uint8_t v___x_2209_; uint8_t v___x_2210_; 
v___x_2209_ = 43;
v___x_2210_ = lean_uint8_dec_eq(v___x_2185_, v___x_2209_);
if (v___x_2210_ == 0)
{
uint8_t v___x_2211_; uint8_t v___x_2212_; 
v___x_2211_ = 44;
v___x_2212_ = lean_uint8_dec_eq(v___x_2185_, v___x_2211_);
if (v___x_2212_ == 0)
{
uint8_t v___x_2213_; uint8_t v___x_2214_; 
v___x_2213_ = 59;
v___x_2214_ = lean_uint8_dec_eq(v___x_2185_, v___x_2213_);
if (v___x_2214_ == 0)
{
uint8_t v___x_2215_; uint8_t v___x_2216_; 
v___x_2215_ = 61;
v___x_2216_ = lean_uint8_dec_eq(v___x_2185_, v___x_2215_);
if (v___x_2216_ == 0)
{
uint8_t v___x_2217_; uint8_t v___x_2218_; 
v___x_2217_ = 58;
v___x_2218_ = lean_uint8_dec_eq(v___x_2185_, v___x_2217_);
if (v___x_2218_ == 0)
{
uint8_t v___x_2219_; uint8_t v___x_2220_; 
v___x_2219_ = 64;
v___x_2220_ = lean_uint8_dec_eq(v___x_2185_, v___x_2219_);
if (v___x_2220_ == 0)
{
uint8_t v___x_2221_; uint8_t v___x_2222_; 
v___x_2221_ = 37;
v___x_2222_ = lean_uint8_dec_eq(v___x_2185_, v___x_2221_);
if (v___x_2222_ == 0)
{
uint8_t v___x_2223_; uint8_t v___x_2224_; 
v___x_2223_ = 47;
v___x_2224_ = lean_uint8_dec_eq(v___x_2185_, v___x_2223_);
if (v___x_2224_ == 0)
{
return v_i_2178_;
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
else
{
goto v___jp_2180_;
}
}
v___jp_2225_:
{
uint8_t v___x_2226_; uint8_t v___x_2227_; 
v___x_2226_ = 65;
v___x_2227_ = lean_uint8_dec_le(v___x_2226_, v___x_2185_);
if (v___x_2227_ == 0)
{
goto v___jp_2186_;
}
else
{
uint8_t v___x_2228_; uint8_t v___x_2229_; 
v___x_2228_ = 90;
v___x_2229_ = lean_uint8_dec_le(v___x_2185_, v___x_2228_);
if (v___x_2229_ == 0)
{
goto v___jp_2186_;
}
else
{
goto v___jp_2180_;
}
}
}
v___jp_2230_:
{
uint8_t v___x_2231_; uint8_t v___x_2232_; 
v___x_2231_ = 97;
v___x_2232_ = lean_uint8_dec_le(v___x_2231_, v___x_2185_);
if (v___x_2232_ == 0)
{
goto v___jp_2225_;
}
else
{
uint8_t v___x_2233_; uint8_t v___x_2234_; 
v___x_2233_ = 122;
v___x_2234_ = lean_uint8_dec_le(v___x_2185_, v___x_2233_);
if (v___x_2234_ == 0)
{
goto v___jp_2225_;
}
else
{
goto v___jp_2180_;
}
}
}
}
v___jp_2180_:
{
size_t v___x_2181_; size_t v___x_2182_; 
v___x_2181_ = ((size_t)1ULL);
v___x_2182_ = lean_usize_add(v_i_2178_, v___x_2181_);
v_i_2178_ = v___x_2182_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg___boxed(lean_object* v_a_2239_, lean_object* v_i_2240_, lean_object* v_stop_2241_){
_start:
{
size_t v_i_boxed_2242_; size_t v_stop_boxed_2243_; size_t v_res_2244_; lean_object* v_r_2245_; 
v_i_boxed_2242_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
v_stop_boxed_2243_ = lean_unbox_usize(v_stop_2241_);
lean_dec(v_stop_2241_);
v_res_2244_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2239_, v_i_boxed_2242_, v_stop_boxed_2243_);
lean_dec_ref(v_a_2239_);
v_r_2245_ = lean_box_usize(v_res_2244_);
return v_r_2245_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2246_ = l_Std_Http_URI_Query_empty;
v___x_2247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(lean_object* v_a_2256_, lean_object* v_start_2257_, lean_object* v_stop_2258_){
_start:
{
lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; uint8_t v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v_segments_2304_; lean_object* v___y_2316_; uint8_t v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2327_; uint8_t v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2339_; uint8_t v___x_2347_; 
v___x_2347_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2256_, v_start_2257_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; 
v___x_2348_ = lean_box(0);
v___y_2339_ = v___x_2348_;
goto v___jp_2338_;
}
else
{
uint8_t v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
v___x_2349_ = lean_byte_array_fget(v_a_2256_, v_start_2257_);
v___x_2350_ = lean_box(v___x_2349_);
v___x_2351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2350_);
v___y_2339_ = v___x_2351_;
goto v___jp_2338_;
}
v___jp_2259_:
{
uint8_t v___x_2264_; 
v___x_2264_ = lean_nat_dec_eq(v___y_2263_, v_stop_2258_);
lean_dec(v___y_2263_);
if (v___x_2264_ == 0)
{
lean_object* v___x_2265_; 
lean_dec(v___y_2262_);
lean_dec_ref(v___y_2260_);
lean_dec(v_stop_2258_);
v___x_2265_ = lean_box(0);
return v___x_2265_;
}
else
{
lean_object* v___x_2266_; uint8_t v___x_2267_; 
v___x_2266_ = lean_nat_add(v___y_2262_, v___y_2261_);
lean_dec(v___y_2262_);
v___x_2267_ = lean_nat_dec_eq(v___x_2266_, v_stop_2258_);
if (v___x_2267_ == 0)
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2268_ = l_Std_Http_URI_Query_empty;
v___x_2269_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2256_, v___x_2266_, v_stop_2258_, v___x_2268_);
if (lean_obj_tag(v___x_2269_) == 0)
{
lean_object* v___x_2270_; 
lean_dec_ref(v___y_2260_);
v___x_2270_ = lean_box(0);
return v___x_2270_;
}
else
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2271_, 0, v___y_2260_);
lean_ctor_set(v___x_2271_, 1, v___x_2269_);
v___x_2272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2272_, 0, v___x_2271_);
return v___x_2272_;
}
}
else
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
lean_dec(v___x_2266_);
lean_dec(v_stop_2258_);
v___x_2273_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0);
v___x_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2274_, 0, v___y_2260_);
lean_ctor_set(v___x_2274_, 1, v___x_2273_);
v___x_2275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
return v___x_2275_;
}
}
}
v___jp_2276_:
{
uint8_t v___x_2282_; 
v___x_2282_ = lean_nat_dec_le(v___y_2278_, v___y_2281_);
if (v___x_2282_ == 0)
{
lean_dec(v___y_2281_);
v___y_2260_ = v___y_2277_;
v___y_2261_ = v___y_2280_;
v___y_2262_ = v___y_2279_;
v___y_2263_ = v___y_2278_;
goto v___jp_2259_;
}
else
{
lean_object* v___x_2283_; uint8_t v___x_2284_; 
v___x_2283_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2284_ = lean_nat_dec_lt(v___y_2281_, v___x_2283_);
if (v___x_2284_ == 0)
{
lean_dec(v___y_2281_);
v___y_2260_ = v___y_2277_;
v___y_2261_ = v___y_2280_;
v___y_2262_ = v___y_2279_;
v___y_2263_ = v___y_2278_;
goto v___jp_2259_;
}
else
{
size_t v___x_2285_; size_t v___x_2286_; size_t v___x_2287_; lean_object* v___x_2288_; 
v___x_2285_ = lean_usize_of_nat(v___y_2278_);
lean_dec(v___y_2278_);
v___x_2286_ = lean_usize_of_nat(v___y_2281_);
lean_dec(v___y_2281_);
v___x_2287_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2256_, v___x_2285_, v___x_2286_);
v___x_2288_ = lean_usize_to_nat(v___x_2287_);
v___y_2260_ = v___y_2277_;
v___y_2261_ = v___y_2280_;
v___y_2262_ = v___y_2279_;
v___y_2263_ = v___x_2288_;
goto v___jp_2259_;
}
}
}
v___jp_2289_:
{
lean_object* v___x_2294_; uint8_t v___x_2295_; 
v___x_2294_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1));
v___x_2295_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2293_, v___x_2294_);
lean_dec(v___y_2293_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; 
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2290_);
lean_dec(v_stop_2258_);
v___x_2296_ = lean_box(0);
return v___x_2296_;
}
else
{
lean_object* v___x_2297_; lean_object* v___x_2298_; uint8_t v___x_2299_; 
v___x_2297_ = lean_nat_add(v___y_2292_, v___y_2291_);
v___x_2298_ = lean_byte_array_size(v_a_2256_);
v___x_2299_ = lean_nat_dec_le(v_stop_2258_, v___x_2298_);
if (v___x_2299_ == 0)
{
v___y_2277_ = v___y_2290_;
v___y_2278_ = v___x_2297_;
v___y_2279_ = v___y_2292_;
v___y_2280_ = v___y_2291_;
v___y_2281_ = v___x_2298_;
goto v___jp_2276_;
}
else
{
lean_inc(v_stop_2258_);
v___y_2277_ = v___y_2290_;
v___y_2278_ = v___x_2297_;
v___y_2279_ = v___y_2292_;
v___y_2280_ = v___y_2291_;
v___y_2281_ = v_stop_2258_;
goto v___jp_2276_;
}
}
}
v___jp_2300_:
{
lean_object* v___x_2305_; uint8_t v___x_2306_; 
v___x_2305_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2305_, 0, v_segments_2304_);
lean_ctor_set_uint8(v___x_2305_, sizeof(void*)*1, v___y_2301_);
v___x_2306_ = lean_nat_dec_eq(v___y_2302_, v_stop_2258_);
if (v___x_2306_ == 0)
{
uint8_t v___x_2307_; 
v___x_2307_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2256_, v___y_2302_);
if (v___x_2307_ == 0)
{
lean_object* v___x_2308_; 
v___x_2308_ = lean_box(0);
v___y_2290_ = v___x_2305_;
v___y_2291_ = v___y_2303_;
v___y_2292_ = v___y_2302_;
v___y_2293_ = v___x_2308_;
goto v___jp_2289_;
}
else
{
uint8_t v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2309_ = lean_byte_array_fget(v_a_2256_, v___y_2302_);
v___x_2310_ = lean_box(v___x_2309_);
v___x_2311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
v___y_2290_ = v___x_2305_;
v___y_2291_ = v___y_2303_;
v___y_2292_ = v___y_2302_;
v___y_2293_ = v___x_2311_;
goto v___jp_2289_;
}
}
else
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
lean_dec(v___y_2302_);
lean_dec(v_stop_2258_);
v___x_2312_ = lean_box(0);
v___x_2313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2305_);
lean_ctor_set(v___x_2313_, 1, v___x_2312_);
v___x_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
return v___x_2314_;
}
}
v___jp_2315_:
{
uint8_t v___x_2320_; 
v___x_2320_ = lean_nat_dec_eq(v___y_2319_, v___y_2316_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2321_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
lean_inc(v___y_2319_);
v___x_2322_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_2256_, v___y_2316_, v___y_2319_, v___x_2321_);
if (lean_obj_tag(v___x_2322_) == 0)
{
lean_object* v___x_2323_; 
lean_dec(v___y_2319_);
lean_dec(v_stop_2258_);
v___x_2323_ = lean_box(0);
return v___x_2323_;
}
else
{
lean_object* v_val_2324_; 
v_val_2324_ = lean_ctor_get(v___x_2322_, 0);
lean_inc(v_val_2324_);
lean_dec_ref_known(v___x_2322_, 1);
v___y_2301_ = v___y_2317_;
v___y_2302_ = v___y_2319_;
v___y_2303_ = v___y_2318_;
v_segments_2304_ = v_val_2324_;
goto v___jp_2300_;
}
}
else
{
lean_object* v___x_2325_; 
lean_dec(v___y_2316_);
v___x_2325_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
v___y_2301_ = v___y_2317_;
v___y_2302_ = v___y_2319_;
v___y_2303_ = v___y_2318_;
v_segments_2304_ = v___x_2325_;
goto v___jp_2300_;
}
}
v___jp_2326_:
{
uint8_t v___x_2331_; 
v___x_2331_ = lean_nat_dec_le(v___y_2327_, v___y_2330_);
if (v___x_2331_ == 0)
{
lean_dec(v___y_2330_);
lean_inc(v___y_2327_);
v___y_2316_ = v___y_2327_;
v___y_2317_ = v___y_2328_;
v___y_2318_ = v___y_2329_;
v___y_2319_ = v___y_2327_;
goto v___jp_2315_;
}
else
{
lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2332_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2333_ = lean_nat_dec_lt(v___y_2330_, v___x_2332_);
if (v___x_2333_ == 0)
{
lean_dec(v___y_2330_);
lean_inc(v___y_2327_);
v___y_2316_ = v___y_2327_;
v___y_2317_ = v___y_2328_;
v___y_2318_ = v___y_2329_;
v___y_2319_ = v___y_2327_;
goto v___jp_2315_;
}
else
{
size_t v___x_2334_; size_t v___x_2335_; size_t v___x_2336_; lean_object* v___x_2337_; 
v___x_2334_ = lean_usize_of_nat(v___y_2327_);
v___x_2335_ = lean_usize_of_nat(v___y_2330_);
lean_dec(v___y_2330_);
v___x_2336_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2256_, v___x_2334_, v___x_2335_);
v___x_2337_ = lean_usize_to_nat(v___x_2336_);
v___y_2316_ = v___y_2327_;
v___y_2317_ = v___y_2328_;
v___y_2318_ = v___y_2329_;
v___y_2319_ = v___x_2337_;
goto v___jp_2315_;
}
}
}
v___jp_2338_:
{
lean_object* v___x_2340_; uint8_t v___x_2341_; 
v___x_2340_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3));
v___x_2341_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2339_, v___x_2340_);
lean_dec(v___y_2339_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; 
lean_dec(v_stop_2258_);
v___x_2342_ = lean_box(0);
return v___x_2342_;
}
else
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
v___x_2343_ = lean_unsigned_to_nat(1u);
v___x_2344_ = lean_nat_add(v_start_2257_, v___x_2343_);
v___x_2345_ = lean_byte_array_size(v_a_2256_);
v___x_2346_ = lean_nat_dec_le(v_stop_2258_, v___x_2345_);
if (v___x_2346_ == 0)
{
v___y_2327_ = v___x_2344_;
v___y_2328_ = v___x_2341_;
v___y_2329_ = v___x_2343_;
v___y_2330_ = v___x_2345_;
goto v___jp_2326_;
}
else
{
lean_inc(v_stop_2258_);
v___y_2327_ = v___x_2344_;
v___y_2328_ = v___x_2341_;
v___y_2329_ = v___x_2343_;
v___y_2330_ = v_stop_2258_;
goto v___jp_2326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___boxed(lean_object* v_a_2352_, lean_object* v_start_2353_, lean_object* v_stop_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_a_2352_, v_start_2353_, v_stop_2354_);
lean_dec(v_start_2353_);
lean_dec_ref(v_a_2352_);
return v_res_2355_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(lean_object* v_a_2356_, size_t v_i_2357_, size_t v_stop_2358_, lean_object* v_hs_2359_){
_start:
{
size_t v___x_2360_; 
v___x_2360_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2356_, v_i_2357_, v_stop_2358_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___boxed(lean_object* v_a_2361_, lean_object* v_i_2362_, lean_object* v_stop_2363_, lean_object* v_hs_2364_){
_start:
{
size_t v_i_boxed_2365_; size_t v_stop_boxed_2366_; size_t v_res_2367_; lean_object* v_r_2368_; 
v_i_boxed_2365_ = lean_unbox_usize(v_i_2362_);
lean_dec(v_i_2362_);
v_stop_boxed_2366_ = lean_unbox_usize(v_stop_2363_);
lean_dec(v_stop_2363_);
v_res_2367_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(v_a_2361_, v_i_boxed_2365_, v_stop_boxed_2366_, v_hs_2364_);
lean_dec_ref(v_a_2361_);
v_r_2368_ = lean_box_usize(v_res_2367_);
return v_r_2368_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(lean_object* v_a_2369_, size_t v_i_2370_, size_t v_stop_2371_, lean_object* v_hs_2372_){
_start:
{
size_t v___x_2373_; 
v___x_2373_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2369_, v_i_2370_, v_stop_2371_);
return v___x_2373_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___boxed(lean_object* v_a_2374_, lean_object* v_i_2375_, lean_object* v_stop_2376_, lean_object* v_hs_2377_){
_start:
{
size_t v_i_boxed_2378_; size_t v_stop_boxed_2379_; size_t v_res_2380_; lean_object* v_r_2381_; 
v_i_boxed_2378_ = lean_unbox_usize(v_i_2375_);
lean_dec(v_i_2375_);
v_stop_boxed_2379_ = lean_unbox_usize(v_stop_2376_);
lean_dec(v_stop_2376_);
v_res_2380_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(v_a_2374_, v_i_boxed_2378_, v_stop_boxed_2379_, v_hs_2377_);
lean_dec_ref(v_a_2374_);
v_r_2381_ = lean_box_usize(v_res_2380_);
return v_r_2381_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(lean_object* v_limits_2382_){
_start:
{
lean_object* v_maxUriLength_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_maxUriLength_2383_ = lean_ctor_get(v_limits_2382_, 4);
v___x_2384_ = lean_unsigned_to_nat(253u);
lean_inc_n(v_maxUriLength_2383_, 8);
v___x_2385_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2385_, 0, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
lean_ctor_set(v___x_2385_, 2, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 3, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 4, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 5, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 6, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 7, v_maxUriLength_2383_);
lean_ctor_set(v___x_2385_, 8, v_maxUriLength_2383_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig___boxed(lean_object* v_limits_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2386_);
lean_dec_ref(v_limits_2386_);
return v_res_2387_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(lean_object* v_limits_2388_, lean_object* v_target_2389_){
_start:
{
lean_object* v___y_2391_; lean_object* v_path_2402_; lean_object* v_query_2403_; 
switch(lean_obj_tag(v_target_2389_))
{
case 0:
{
lean_object* v_path_2409_; lean_object* v_query_2410_; 
v_path_2409_ = lean_ctor_get(v_target_2389_, 0);
v_query_2410_ = lean_ctor_get(v_target_2389_, 1);
v_path_2402_ = v_path_2409_;
v_query_2403_ = v_query_2410_;
goto v___jp_2401_;
}
case 1:
{
lean_object* v_uri_2411_; lean_object* v_path_2412_; lean_object* v_query_2413_; 
v_uri_2411_ = lean_ctor_get(v_target_2389_, 0);
v_path_2412_ = lean_ctor_get(v_uri_2411_, 2);
v_query_2413_ = lean_ctor_get(v_uri_2411_, 3);
v_path_2402_ = v_path_2412_;
v_query_2403_ = v_query_2413_;
goto v___jp_2401_;
}
default: 
{
uint8_t v___x_2414_; 
v___x_2414_ = 0;
return v___x_2414_;
}
}
v___jp_2390_:
{
lean_object* v_maxQueryParams_2392_; 
v_maxQueryParams_2392_ = lean_ctor_get(v_limits_2388_, 7);
if (lean_obj_tag(v_maxQueryParams_2392_) == 0)
{
uint8_t v___x_2393_; 
v___x_2393_ = 0;
return v___x_2393_;
}
else
{
if (lean_obj_tag(v___y_2391_) == 0)
{
lean_object* v_val_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; 
v_val_2394_ = lean_ctor_get(v_maxQueryParams_2392_, 0);
v___x_2395_ = lean_unsigned_to_nat(0u);
v___x_2396_ = lean_nat_dec_lt(v_val_2394_, v___x_2395_);
return v___x_2396_;
}
else
{
lean_object* v_val_2397_; lean_object* v_val_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; 
v_val_2397_ = lean_ctor_get(v_maxQueryParams_2392_, 0);
v_val_2398_ = lean_ctor_get(v___y_2391_, 0);
v___x_2399_ = lean_array_get_size(v_val_2398_);
v___x_2400_ = lean_nat_dec_lt(v_val_2397_, v___x_2399_);
return v___x_2400_;
}
}
}
v___jp_2401_:
{
lean_object* v_maxPathSegments_2404_; 
v_maxPathSegments_2404_ = lean_ctor_get(v_limits_2388_, 6);
if (lean_obj_tag(v_maxPathSegments_2404_) == 0)
{
v___y_2391_ = v_query_2403_;
goto v___jp_2390_;
}
else
{
lean_object* v_val_2405_; lean_object* v_segments_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; 
v_val_2405_ = lean_ctor_get(v_maxPathSegments_2404_, 0);
v_segments_2406_ = lean_ctor_get(v_path_2402_, 0);
v___x_2407_ = lean_array_get_size(v_segments_2406_);
v___x_2408_ = lean_nat_dec_lt(v_val_2405_, v___x_2407_);
if (v___x_2408_ == 0)
{
v___y_2391_ = v_query_2403_;
goto v___jp_2390_;
}
else
{
return v___x_2408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits___boxed(lean_object* v_limits_2415_, lean_object* v_target_2416_){
_start:
{
uint8_t v_res_2417_; lean_object* v_r_2418_; 
v_res_2417_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2415_, v_target_2416_);
lean_dec(v_target_2416_);
lean_dec_ref(v_limits_2415_);
v_r_2418_ = lean_box(v_res_2417_);
return v_r_2418_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(lean_object* v___x_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Std_Http_URI_Parser_parseRequestTarget(v___x_2422_, v___y_2423_);
if (lean_obj_tag(v___x_2424_) == 0)
{
lean_object* v_pos_2425_; lean_object* v_array_2426_; lean_object* v_idx_2427_; lean_object* v___x_2428_; uint8_t v___x_2429_; 
v_pos_2425_ = lean_ctor_get(v___x_2424_, 0);
v_array_2426_ = lean_ctor_get(v_pos_2425_, 0);
v_idx_2427_ = lean_ctor_get(v_pos_2425_, 1);
v___x_2428_ = lean_byte_array_size(v_array_2426_);
v___x_2429_ = lean_nat_dec_lt(v_idx_2427_, v___x_2428_);
if (v___x_2429_ == 0)
{
return v___x_2424_;
}
else
{
lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2437_; 
lean_inc(v_pos_2425_);
v_isSharedCheck_2437_ = !lean_is_exclusive(v___x_2424_);
if (v_isSharedCheck_2437_ == 0)
{
lean_object* v_unused_2438_; lean_object* v_unused_2439_; 
v_unused_2438_ = lean_ctor_get(v___x_2424_, 1);
lean_dec(v_unused_2438_);
v_unused_2439_ = lean_ctor_get(v___x_2424_, 0);
lean_dec(v_unused_2439_);
v___x_2431_ = v___x_2424_;
v_isShared_2432_ = v_isSharedCheck_2437_;
goto v_resetjp_2430_;
}
else
{
lean_dec(v___x_2424_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2437_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2433_; lean_object* v___x_2435_; 
v___x_2433_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1));
if (v_isShared_2432_ == 0)
{
lean_ctor_set_tag(v___x_2431_, 1);
lean_ctor_set(v___x_2431_, 1, v___x_2433_);
v___x_2435_ = v___x_2431_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v_pos_2425_);
lean_ctor_set(v_reuseFailAlloc_2436_, 1, v___x_2433_);
v___x_2435_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
return v___x_2435_;
}
}
}
}
else
{
return v___x_2424_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed(lean_object* v___x_2440_, lean_object* v___y_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(v___x_2440_, v___y_2441_);
lean_dec_ref(v___x_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(lean_object* v_limits_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v_target_2446_; lean_object* v___y_2447_; lean_object* v___x_2484_; 
v___x_2484_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_2443_, v_a_2444_);
if (lean_obj_tag(v___x_2484_) == 0)
{
lean_object* v_pos_2485_; lean_object* v_res_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2537_; 
v_pos_2485_ = lean_ctor_get(v___x_2484_, 0);
v_res_2486_ = lean_ctor_get(v___x_2484_, 1);
v_isSharedCheck_2537_ = !lean_is_exclusive(v___x_2484_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2488_ = v___x_2484_;
v_isShared_2489_ = v_isSharedCheck_2537_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_res_2486_);
lean_inc(v_pos_2485_);
lean_dec(v___x_2484_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2537_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v_array_2490_; lean_object* v_idx_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; 
v_array_2490_ = lean_ctor_get(v_pos_2485_, 0);
v_idx_2491_ = lean_ctor_get(v_pos_2485_, 1);
v___x_2492_ = lean_byte_array_size(v_array_2490_);
v___x_2493_ = lean_nat_dec_lt(v_idx_2491_, v___x_2492_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2494_; lean_object* v___x_2496_; 
lean_dec(v_res_2486_);
v___x_2494_ = lean_box(0);
if (v_isShared_2489_ == 0)
{
lean_ctor_set_tag(v___x_2488_, 1);
lean_ctor_set(v___x_2488_, 1, v___x_2494_);
v___x_2496_ = v___x_2488_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_pos_2485_);
lean_ctor_set(v_reuseFailAlloc_2497_, 1, v___x_2494_);
v___x_2496_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
return v___x_2496_;
}
}
else
{
uint8_t v___x_2498_; uint8_t v_got_2499_; uint8_t v___x_2500_; 
v___x_2498_ = 32;
v_got_2499_ = lean_byte_array_fget(v_array_2490_, v_idx_2491_);
v___x_2500_ = lean_uint8_dec_eq(v_got_2499_, v___x_2498_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; lean_object* v___x_2503_; 
lean_dec(v_res_2486_);
v___x_2501_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2489_ == 0)
{
lean_ctor_set_tag(v___x_2488_, 1);
lean_ctor_set(v___x_2488_, 1, v___x_2501_);
v___x_2503_ = v___x_2488_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v_pos_2485_);
lean_ctor_set(v_reuseFailAlloc_2504_, 1, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
else
{
lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2534_; 
lean_inc(v_idx_2491_);
lean_inc_ref(v_array_2490_);
v_isSharedCheck_2534_ = !lean_is_exclusive(v_pos_2485_);
if (v_isSharedCheck_2534_ == 0)
{
lean_object* v_unused_2535_; lean_object* v_unused_2536_; 
v_unused_2535_ = lean_ctor_get(v_pos_2485_, 1);
lean_dec(v_unused_2535_);
v_unused_2536_ = lean_ctor_get(v_pos_2485_, 0);
lean_dec(v_unused_2536_);
v___x_2506_ = v_pos_2485_;
v_isShared_2507_ = v_isSharedCheck_2534_;
goto v_resetjp_2505_;
}
else
{
lean_dec(v_pos_2485_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2534_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v_byteArray_2508_; lean_object* v_start_2509_; lean_object* v_stop_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2514_; 
v_byteArray_2508_ = lean_ctor_get(v_res_2486_, 0);
v_start_2509_ = lean_ctor_get(v_res_2486_, 1);
v_stop_2510_ = lean_ctor_get(v_res_2486_, 2);
v___x_2511_ = lean_unsigned_to_nat(1u);
v___x_2512_ = lean_nat_add(v_idx_2491_, v___x_2511_);
lean_dec(v_idx_2491_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 1, v___x_2512_);
v___x_2514_ = v___x_2506_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_array_2490_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v___x_2512_);
v___x_2514_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
lean_object* v___x_2515_; 
lean_inc(v_stop_2510_);
v___x_2515_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_byteArray_2508_, v_start_2509_, v_stop_2510_);
if (lean_obj_tag(v___x_2515_) == 0)
{
lean_object* v___x_2516_; lean_object* v___f_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2516_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2443_);
v___f_2517_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2517_, 0, v___x_2516_);
v___x_2518_ = l_ByteSlice_toByteArray(v_res_2486_);
lean_dec(v_res_2486_);
v___x_2519_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_2517_, v___x_2518_);
if (lean_obj_tag(v___x_2519_) == 0)
{
lean_object* v_a_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2530_; 
v_a_2520_ = lean_ctor_get(v___x_2519_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2519_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2522_ = v___x_2519_;
v_isShared_2523_ = v_isSharedCheck_2530_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_a_2520_);
lean_dec(v___x_2519_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2530_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v___x_2525_; 
if (v_isShared_2523_ == 0)
{
lean_ctor_set_tag(v___x_2522_, 1);
v___x_2525_ = v___x_2522_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v_a_2520_);
v___x_2525_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2527_; 
if (v_isShared_2489_ == 0)
{
lean_ctor_set_tag(v___x_2488_, 1);
lean_ctor_set(v___x_2488_, 1, v___x_2525_);
lean_ctor_set(v___x_2488_, 0, v___x_2514_);
v___x_2527_ = v___x_2488_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2514_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v___x_2525_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
return v___x_2527_;
}
}
}
}
else
{
lean_object* v_a_2531_; 
lean_del_object(v___x_2488_);
v_a_2531_ = lean_ctor_get(v___x_2519_, 0);
lean_inc(v_a_2531_);
lean_dec_ref_known(v___x_2519_, 1);
v_target_2446_ = v_a_2531_;
v___y_2447_ = v___x_2514_;
goto v___jp_2445_;
}
}
else
{
lean_object* v_val_2532_; 
lean_del_object(v___x_2488_);
lean_dec(v_res_2486_);
v_val_2532_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_val_2532_);
lean_dec_ref_known(v___x_2515_, 1);
v_target_2446_ = v_val_2532_;
v___y_2447_ = v___x_2514_;
goto v___jp_2445_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_2538_; lean_object* v_err_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
v_pos_2538_ = lean_ctor_get(v___x_2484_, 0);
v_err_2539_ = lean_ctor_get(v___x_2484_, 1);
v_isSharedCheck_2546_ = !lean_is_exclusive(v___x_2484_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v___x_2484_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_err_2539_);
lean_inc(v_pos_2538_);
lean_dec(v___x_2484_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_pos_2538_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_err_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
v___jp_2445_:
{
uint8_t v___x_2448_; 
v___x_2448_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2443_, v_target_2446_);
if (v___x_2448_ == 0)
{
lean_object* v___x_2449_; 
v___x_2449_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v___y_2447_);
if (lean_obj_tag(v___x_2449_) == 0)
{
lean_object* v_pos_2450_; lean_object* v_res_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v_pos_2450_ = lean_ctor_get(v___x_2449_, 0);
lean_inc(v_pos_2450_);
v_res_2451_ = lean_ctor_get(v___x_2449_, 1);
lean_inc(v_res_2451_);
lean_dec_ref_known(v___x_2449_, 2);
v___x_2452_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2453_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2452_, v_pos_2450_);
if (lean_obj_tag(v___x_2453_) == 0)
{
lean_object* v_pos_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2462_; 
v_pos_2454_ = lean_ctor_get(v___x_2453_, 0);
v_isSharedCheck_2462_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2462_ == 0)
{
lean_object* v_unused_2463_; 
v_unused_2463_ = lean_ctor_get(v___x_2453_, 1);
lean_dec(v_unused_2463_);
v___x_2456_ = v___x_2453_;
v_isShared_2457_ = v_isSharedCheck_2462_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_pos_2454_);
lean_dec(v___x_2453_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2462_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v___x_2458_; lean_object* v___x_2460_; 
v___x_2458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2458_, 0, v_target_2446_);
lean_ctor_set(v___x_2458_, 1, v_res_2451_);
if (v_isShared_2457_ == 0)
{
lean_ctor_set(v___x_2456_, 1, v___x_2458_);
v___x_2460_ = v___x_2456_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v_pos_2454_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v___x_2458_);
v___x_2460_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
return v___x_2460_;
}
}
}
else
{
lean_object* v_pos_2464_; lean_object* v_err_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2472_; 
lean_dec(v_res_2451_);
lean_dec(v_target_2446_);
v_pos_2464_ = lean_ctor_get(v___x_2453_, 0);
v_err_2465_ = lean_ctor_get(v___x_2453_, 1);
v_isSharedCheck_2472_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2472_ == 0)
{
v___x_2467_ = v___x_2453_;
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_err_2465_);
lean_inc(v_pos_2464_);
lean_dec(v___x_2453_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v___x_2470_; 
if (v_isShared_2468_ == 0)
{
v___x_2470_ = v___x_2467_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v_pos_2464_);
lean_ctor_set(v_reuseFailAlloc_2471_, 1, v_err_2465_);
v___x_2470_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
return v___x_2470_;
}
}
}
}
else
{
lean_object* v_pos_2473_; lean_object* v_err_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2481_; 
lean_dec(v_target_2446_);
v_pos_2473_ = lean_ctor_get(v___x_2449_, 0);
v_err_2474_ = lean_ctor_get(v___x_2449_, 1);
v_isSharedCheck_2481_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2476_ = v___x_2449_;
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_err_2474_);
lean_inc(v_pos_2473_);
lean_dec(v___x_2449_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2479_; 
if (v_isShared_2477_ == 0)
{
v___x_2479_ = v___x_2476_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_pos_2473_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_err_2474_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
}
else
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
lean_dec(v_target_2446_);
v___x_2482_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_2483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___y_2447_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
return v___x_2483_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object* v_limits_2547_, lean_object* v_a_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2547_, v_a_2548_);
lean_dec_ref(v_limits_2547_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object* v_limits_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v___x_2552_; 
v___x_2552_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_2550_, v_a_2551_);
if (lean_obj_tag(v___x_2552_) == 0)
{
lean_object* v_pos_2553_; lean_object* v___x_2554_; 
v_pos_2553_ = lean_ctor_get(v___x_2552_, 0);
lean_inc(v_pos_2553_);
lean_dec_ref_known(v___x_2552_, 2);
v___x_2554_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_2550_, v_pos_2553_);
if (lean_obj_tag(v___x_2554_) == 0)
{
lean_object* v_pos_2555_; lean_object* v_res_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2617_; 
v_pos_2555_ = lean_ctor_get(v___x_2554_, 0);
v_res_2556_ = lean_ctor_get(v___x_2554_, 1);
v_isSharedCheck_2617_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2558_ = v___x_2554_;
v_isShared_2559_ = v_isSharedCheck_2617_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_res_2556_);
lean_inc(v_pos_2555_);
lean_dec(v___x_2554_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2617_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v_array_2560_; lean_object* v_idx_2561_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v_array_2560_ = lean_ctor_get(v_pos_2555_, 0);
v_idx_2561_ = lean_ctor_get(v_pos_2555_, 1);
v___x_2562_ = lean_byte_array_size(v_array_2560_);
v___x_2563_ = lean_nat_dec_lt(v_idx_2561_, v___x_2562_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; lean_object* v___x_2566_; 
lean_dec(v_res_2556_);
v___x_2564_ = lean_box(0);
if (v_isShared_2559_ == 0)
{
lean_ctor_set_tag(v___x_2558_, 1);
lean_ctor_set(v___x_2558_, 1, v___x_2564_);
v___x_2566_ = v___x_2558_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v_pos_2555_);
lean_ctor_set(v_reuseFailAlloc_2567_, 1, v___x_2564_);
v___x_2566_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
return v___x_2566_;
}
}
else
{
uint8_t v___x_2568_; uint8_t v_got_2569_; uint8_t v___x_2570_; 
v___x_2568_ = 32;
v_got_2569_ = lean_byte_array_fget(v_array_2560_, v_idx_2561_);
v___x_2570_ = lean_uint8_dec_eq(v_got_2569_, v___x_2568_);
if (v___x_2570_ == 0)
{
lean_object* v___x_2571_; lean_object* v___x_2573_; 
lean_dec(v_res_2556_);
v___x_2571_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2559_ == 0)
{
lean_ctor_set_tag(v___x_2558_, 1);
lean_ctor_set(v___x_2558_, 1, v___x_2571_);
v___x_2573_ = v___x_2558_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_pos_2555_);
lean_ctor_set(v_reuseFailAlloc_2574_, 1, v___x_2571_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
return v___x_2573_;
}
}
else
{
lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2614_; 
lean_inc(v_idx_2561_);
lean_inc_ref(v_array_2560_);
lean_del_object(v___x_2558_);
v_isSharedCheck_2614_ = !lean_is_exclusive(v_pos_2555_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; lean_object* v_unused_2616_; 
v_unused_2615_ = lean_ctor_get(v_pos_2555_, 1);
lean_dec(v_unused_2615_);
v_unused_2616_ = lean_ctor_get(v_pos_2555_, 0);
lean_dec(v_unused_2616_);
v___x_2576_ = v_pos_2555_;
v_isShared_2577_ = v_isSharedCheck_2614_;
goto v_resetjp_2575_;
}
else
{
lean_dec(v_pos_2555_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2614_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2581_; 
v___x_2578_ = lean_unsigned_to_nat(1u);
v___x_2579_ = lean_nat_add(v_idx_2561_, v___x_2578_);
lean_dec(v_idx_2561_);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 1, v___x_2579_);
v___x_2581_ = v___x_2576_;
goto v_reusejp_2580_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v_array_2560_);
lean_ctor_set(v_reuseFailAlloc_2613_, 1, v___x_2579_);
v___x_2581_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2580_;
}
v_reusejp_2580_:
{
lean_object* v___x_2582_; 
v___x_2582_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2550_, v___x_2581_);
if (lean_obj_tag(v___x_2582_) == 0)
{
if (lean_obj_tag(v_res_2556_) == 1)
{
lean_object* v_pos_2583_; lean_object* v_res_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2593_; 
v_pos_2583_ = lean_ctor_get(v___x_2582_, 0);
v_res_2584_ = lean_ctor_get(v___x_2582_, 1);
v_isSharedCheck_2593_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_2593_ == 0)
{
v___x_2586_ = v___x_2582_;
v_isShared_2587_ = v_isSharedCheck_2593_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_res_2584_);
lean_inc(v_pos_2583_);
lean_dec(v___x_2582_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2593_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v_val_2588_; lean_object* v___x_2589_; lean_object* v___x_2591_; 
v_val_2588_ = lean_ctor_get(v_res_2556_, 0);
lean_inc(v_val_2588_);
lean_dec_ref_known(v_res_2556_, 1);
v___x_2589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2589_, 0, v_val_2588_);
lean_ctor_set(v___x_2589_, 1, v_res_2584_);
if (v_isShared_2587_ == 0)
{
lean_ctor_set(v___x_2586_, 1, v___x_2589_);
v___x_2591_ = v___x_2586_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2592_; 
v_reuseFailAlloc_2592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2592_, 0, v_pos_2583_);
lean_ctor_set(v_reuseFailAlloc_2592_, 1, v___x_2589_);
v___x_2591_ = v_reuseFailAlloc_2592_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
return v___x_2591_;
}
}
}
else
{
lean_object* v_pos_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2602_; 
lean_dec(v_res_2556_);
v_pos_2594_ = lean_ctor_get(v___x_2582_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_2602_ == 0)
{
lean_object* v_unused_2603_; 
v_unused_2603_ = lean_ctor_get(v___x_2582_, 1);
lean_dec(v_unused_2603_);
v___x_2596_ = v___x_2582_;
v_isShared_2597_ = v_isSharedCheck_2602_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_pos_2594_);
lean_dec(v___x_2582_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2602_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2598_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
if (v_isShared_2597_ == 0)
{
lean_ctor_set_tag(v___x_2596_, 1);
lean_ctor_set(v___x_2596_, 1, v___x_2598_);
v___x_2600_ = v___x_2596_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v_pos_2594_);
lean_ctor_set(v_reuseFailAlloc_2601_, 1, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
return v___x_2600_;
}
}
}
}
else
{
lean_object* v_pos_2604_; lean_object* v_err_2605_; lean_object* v___x_2607_; uint8_t v_isShared_2608_; uint8_t v_isSharedCheck_2612_; 
lean_dec(v_res_2556_);
v_pos_2604_ = lean_ctor_get(v___x_2582_, 0);
v_err_2605_ = lean_ctor_get(v___x_2582_, 1);
v_isSharedCheck_2612_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_2612_ == 0)
{
v___x_2607_ = v___x_2582_;
v_isShared_2608_ = v_isSharedCheck_2612_;
goto v_resetjp_2606_;
}
else
{
lean_inc(v_err_2605_);
lean_inc(v_pos_2604_);
lean_dec(v___x_2582_);
v___x_2607_ = lean_box(0);
v_isShared_2608_ = v_isSharedCheck_2612_;
goto v_resetjp_2606_;
}
v_resetjp_2606_:
{
lean_object* v___x_2610_; 
if (v_isShared_2608_ == 0)
{
v___x_2610_ = v___x_2607_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2611_; 
v_reuseFailAlloc_2611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2611_, 0, v_pos_2604_);
lean_ctor_set(v_reuseFailAlloc_2611_, 1, v_err_2605_);
v___x_2610_ = v_reuseFailAlloc_2611_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
return v___x_2610_;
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
lean_object* v_pos_2618_; lean_object* v_err_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2626_; 
v_pos_2618_ = lean_ctor_get(v___x_2554_, 0);
v_err_2619_ = lean_ctor_get(v___x_2554_, 1);
v_isSharedCheck_2626_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2626_ == 0)
{
v___x_2621_ = v___x_2554_;
v_isShared_2622_ = v_isSharedCheck_2626_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_err_2619_);
lean_inc(v_pos_2618_);
lean_dec(v___x_2554_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2626_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
lean_object* v___x_2624_; 
if (v_isShared_2622_ == 0)
{
v___x_2624_ = v___x_2621_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v_pos_2618_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_err_2619_);
v___x_2624_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
return v___x_2624_;
}
}
}
}
else
{
lean_object* v_pos_2627_; lean_object* v_err_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
v_pos_2627_ = lean_ctor_get(v___x_2552_, 0);
v_err_2628_ = lean_ctor_get(v___x_2552_, 1);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2630_ = v___x_2552_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_err_2628_);
lean_inc(v_pos_2627_);
lean_dec(v___x_2552_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_pos_2627_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_err_2628_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object* v_limits_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2636_, v_a_2637_);
lean_dec_ref(v_limits_2636_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object* v_limits_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v___x_2644_; 
v___x_2644_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2642_, v_a_2643_);
if (lean_obj_tag(v___x_2644_) == 0)
{
lean_object* v_pos_2645_; lean_object* v_res_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2690_; 
v_pos_2645_ = lean_ctor_get(v___x_2644_, 0);
v_res_2646_ = lean_ctor_get(v___x_2644_, 1);
v_isSharedCheck_2690_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2690_ == 0)
{
v___x_2648_ = v___x_2644_;
v_isShared_2649_ = v_isSharedCheck_2690_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_res_2646_);
lean_inc(v_pos_2645_);
lean_dec(v___x_2644_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2690_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v_snd_2655_; lean_object* v_snd_2656_; lean_object* v_fst_2657_; lean_object* v_fst_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2688_; 
v_snd_2655_ = lean_ctor_get(v_res_2646_, 1);
lean_inc(v_snd_2655_);
v_snd_2656_ = lean_ctor_get(v_snd_2655_, 1);
lean_inc(v_snd_2656_);
v_fst_2657_ = lean_ctor_get(v_res_2646_, 0);
lean_inc(v_fst_2657_);
lean_dec(v_res_2646_);
v_fst_2658_ = lean_ctor_get(v_snd_2655_, 0);
v_isSharedCheck_2688_ = !lean_is_exclusive(v_snd_2655_);
if (v_isSharedCheck_2688_ == 0)
{
lean_object* v_unused_2689_; 
v_unused_2689_ = lean_ctor_get(v_snd_2655_, 1);
lean_dec(v_unused_2689_);
v___x_2660_ = v_snd_2655_;
v_isShared_2661_ = v_isSharedCheck_2688_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_fst_2658_);
lean_dec(v_snd_2655_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2688_;
goto v_resetjp_2659_;
}
v___jp_2650_:
{
lean_object* v___x_2651_; lean_object* v___x_2653_; 
v___x_2651_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_2649_ == 0)
{
lean_ctor_set_tag(v___x_2648_, 1);
lean_ctor_set(v___x_2648_, 1, v___x_2651_);
v___x_2653_ = v___x_2648_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v_pos_2645_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v___x_2651_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
v_resetjp_2659_:
{
lean_object* v_fst_2662_; lean_object* v_snd_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2687_; 
v_fst_2662_ = lean_ctor_get(v_snd_2656_, 0);
v_snd_2663_ = lean_ctor_get(v_snd_2656_, 1);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_snd_2656_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2665_ = v_snd_2656_;
v_isShared_2666_ = v_isSharedCheck_2687_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_snd_2663_);
lean_inc(v_fst_2662_);
lean_dec(v_snd_2656_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2687_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2667_; uint8_t v___x_2668_; 
v___x_2667_ = lean_unsigned_to_nat(1u);
v___x_2668_ = lean_nat_dec_eq(v_fst_2662_, v___x_2667_);
lean_dec(v_fst_2662_);
if (v___x_2668_ == 0)
{
lean_del_object(v___x_2660_);
goto v___jp_2669_;
}
else
{
uint8_t v___x_2679_; 
v___x_2679_ = lean_nat_dec_le(v___x_2667_, v_snd_2663_);
if (v___x_2679_ == 0)
{
lean_del_object(v___x_2660_);
goto v___jp_2669_;
}
else
{
uint8_t v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; uint8_t v___x_2683_; lean_object* v___x_2685_; 
lean_del_object(v___x_2665_);
lean_dec(v_snd_2663_);
lean_del_object(v___x_2648_);
v___x_2680_ = 1;
v___x_2681_ = l_Std_Http_Headers_empty;
v___x_2682_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2682_, 0, v_fst_2658_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
v___x_2683_ = lean_unbox(v_fst_2657_);
lean_dec(v_fst_2657_);
lean_ctor_set_uint8(v___x_2682_, sizeof(void*)*2, v___x_2683_);
lean_ctor_set_uint8(v___x_2682_, sizeof(void*)*2 + 1, v___x_2680_);
if (v_isShared_2661_ == 0)
{
lean_ctor_set(v___x_2660_, 1, v___x_2682_);
lean_ctor_set(v___x_2660_, 0, v_pos_2645_);
v___x_2685_ = v___x_2660_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_pos_2645_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v___x_2682_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
}
v___jp_2669_:
{
if (v___x_2668_ == 0)
{
lean_del_object(v___x_2665_);
lean_dec(v_snd_2663_);
lean_dec(v_fst_2658_);
lean_dec(v_fst_2657_);
goto v___jp_2650_;
}
else
{
lean_object* v___x_2670_; uint8_t v___x_2671_; 
v___x_2670_ = lean_unsigned_to_nat(0u);
v___x_2671_ = lean_nat_dec_eq(v_snd_2663_, v___x_2670_);
lean_dec(v_snd_2663_);
if (v___x_2671_ == 0)
{
lean_del_object(v___x_2665_);
lean_dec(v_fst_2658_);
lean_dec(v_fst_2657_);
goto v___jp_2650_;
}
else
{
uint8_t v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; uint8_t v___x_2675_; lean_object* v___x_2677_; 
lean_del_object(v___x_2648_);
v___x_2672_ = 0;
v___x_2673_ = l_Std_Http_Headers_empty;
v___x_2674_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2674_, 0, v_fst_2658_);
lean_ctor_set(v___x_2674_, 1, v___x_2673_);
v___x_2675_ = lean_unbox(v_fst_2657_);
lean_dec(v_fst_2657_);
lean_ctor_set_uint8(v___x_2674_, sizeof(void*)*2, v___x_2675_);
lean_ctor_set_uint8(v___x_2674_, sizeof(void*)*2 + 1, v___x_2672_);
if (v_isShared_2666_ == 0)
{
lean_ctor_set(v___x_2665_, 1, v___x_2674_);
lean_ctor_set(v___x_2665_, 0, v_pos_2645_);
v___x_2677_ = v___x_2665_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_pos_2645_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v___x_2674_);
v___x_2677_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
return v___x_2677_;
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
lean_object* v_pos_2691_; lean_object* v_err_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2699_; 
v_pos_2691_ = lean_ctor_get(v___x_2644_, 0);
v_err_2692_ = lean_ctor_get(v___x_2644_, 1);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2694_ = v___x_2644_;
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_err_2692_);
lean_inc(v_pos_2691_);
lean_dec(v___x_2644_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2697_; 
if (v_isShared_2695_ == 0)
{
v___x_2697_ = v___x_2694_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_pos_2691_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_err_2692_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
return v___x_2697_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object* v_limits_2700_, lean_object* v_a_2701_){
_start:
{
lean_object* v_res_2702_; 
v_res_2702_ = l_Std_Http_Protocol_H1_parseRequestLine(v_limits_2700_, v_a_2701_);
lean_dec_ref(v_limits_2700_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object* v_limits_2703_, lean_object* v_a_2704_){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2703_, v_a_2704_);
if (lean_obj_tag(v___x_2705_) == 0)
{
lean_object* v_res_2706_; lean_object* v_snd_2707_; lean_object* v_snd_2708_; lean_object* v_pos_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2741_; 
v_res_2706_ = lean_ctor_get(v___x_2705_, 1);
lean_inc(v_res_2706_);
v_snd_2707_ = lean_ctor_get(v_res_2706_, 1);
lean_inc(v_snd_2707_);
v_snd_2708_ = lean_ctor_get(v_snd_2707_, 1);
lean_inc(v_snd_2708_);
v_pos_2709_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2741_ == 0)
{
lean_object* v_unused_2742_; 
v_unused_2742_ = lean_ctor_get(v___x_2705_, 1);
lean_dec(v_unused_2742_);
v___x_2711_ = v___x_2705_;
v_isShared_2712_ = v_isSharedCheck_2741_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_pos_2709_);
lean_dec(v___x_2705_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2741_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v_fst_2713_; lean_object* v_fst_2714_; lean_object* v___x_2716_; uint8_t v_isShared_2717_; uint8_t v_isSharedCheck_2739_; 
v_fst_2713_ = lean_ctor_get(v_res_2706_, 0);
lean_inc(v_fst_2713_);
lean_dec(v_res_2706_);
v_fst_2714_ = lean_ctor_get(v_snd_2707_, 0);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_snd_2707_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; 
v_unused_2740_ = lean_ctor_get(v_snd_2707_, 1);
lean_dec(v_unused_2740_);
v___x_2716_ = v_snd_2707_;
v_isShared_2717_ = v_isSharedCheck_2739_;
goto v_resetjp_2715_;
}
else
{
lean_inc(v_fst_2714_);
lean_dec(v_snd_2707_);
v___x_2716_ = lean_box(0);
v_isShared_2717_ = v_isSharedCheck_2739_;
goto v_resetjp_2715_;
}
v_resetjp_2715_:
{
lean_object* v_fst_2718_; lean_object* v_snd_2719_; lean_object* v___x_2721_; uint8_t v_isShared_2722_; uint8_t v_isSharedCheck_2738_; 
v_fst_2718_ = lean_ctor_get(v_snd_2708_, 0);
v_snd_2719_ = lean_ctor_get(v_snd_2708_, 1);
v_isSharedCheck_2738_ = !lean_is_exclusive(v_snd_2708_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2721_ = v_snd_2708_;
v_isShared_2722_ = v_isSharedCheck_2738_;
goto v_resetjp_2720_;
}
else
{
lean_inc(v_snd_2719_);
lean_inc(v_fst_2718_);
lean_dec(v_snd_2708_);
v___x_2721_ = lean_box(0);
v_isShared_2722_ = v_isSharedCheck_2738_;
goto v_resetjp_2720_;
}
v_resetjp_2720_:
{
lean_object* v___y_2724_; lean_object* v___x_2735_; uint8_t v___x_2736_; 
v___x_2735_ = lean_unsigned_to_nat(1u);
v___x_2736_ = lean_nat_dec_eq(v_fst_2718_, v___x_2735_);
if (v___x_2736_ == 0)
{
v___y_2724_ = v_snd_2719_;
goto v___jp_2723_;
}
else
{
uint8_t v___x_2737_; 
v___x_2737_ = lean_nat_dec_le(v_snd_2719_, v___x_2735_);
if (v___x_2737_ == 0)
{
lean_dec(v_snd_2719_);
v___y_2724_ = v___x_2735_;
goto v___jp_2723_;
}
else
{
v___y_2724_ = v_snd_2719_;
goto v___jp_2723_;
}
}
v___jp_2723_:
{
lean_object* v___x_2725_; lean_object* v___x_2727_; 
v___x_2725_ = l_Std_Http_Version_ofNumber_x3f(v_fst_2718_, v___y_2724_);
lean_dec(v___y_2724_);
lean_dec(v_fst_2718_);
if (v_isShared_2722_ == 0)
{
lean_ctor_set(v___x_2721_, 1, v___x_2725_);
lean_ctor_set(v___x_2721_, 0, v_fst_2714_);
v___x_2727_ = v___x_2721_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_fst_2714_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v___x_2725_);
v___x_2727_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2729_; 
if (v_isShared_2717_ == 0)
{
lean_ctor_set(v___x_2716_, 1, v___x_2727_);
lean_ctor_set(v___x_2716_, 0, v_fst_2713_);
v___x_2729_ = v___x_2716_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v_fst_2713_);
lean_ctor_set(v_reuseFailAlloc_2733_, 1, v___x_2727_);
v___x_2729_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
lean_object* v___x_2731_; 
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 1, v___x_2729_);
v___x_2731_ = v___x_2711_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v_pos_2709_);
lean_ctor_set(v_reuseFailAlloc_2732_, 1, v___x_2729_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
return v___x_2731_;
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
lean_object* v_pos_2743_; lean_object* v_err_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2751_; 
v_pos_2743_ = lean_ctor_get(v___x_2705_, 0);
v_err_2744_ = lean_ctor_get(v___x_2705_, 1);
v_isSharedCheck_2751_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2751_ == 0)
{
v___x_2746_ = v___x_2705_;
v_isShared_2747_ = v_isSharedCheck_2751_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_err_2744_);
lean_inc(v_pos_2743_);
lean_dec(v___x_2705_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2751_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2749_; 
if (v_isShared_2747_ == 0)
{
v___x_2749_ = v___x_2746_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v_pos_2743_);
lean_ctor_set(v_reuseFailAlloc_2750_, 1, v_err_2744_);
v___x_2749_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
return v___x_2749_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object* v_limits_2752_, lean_object* v_a_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_limits_2752_, v_a_2753_);
lean_dec_ref(v_limits_2752_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object* v_limits_2758_, lean_object* v_value_2759_, lean_object* v_a_2760_){
_start:
{
lean_object* v_pos_2762_; lean_object* v_pos_2766_; 
if (lean_obj_tag(v_value_2759_) == 1)
{
lean_object* v_val_2769_; lean_object* v_maxHeaderValueLength_2770_; lean_object* v___x_2771_; uint8_t v___x_2772_; 
v_val_2769_ = lean_ctor_get(v_value_2759_, 0);
v_maxHeaderValueLength_2770_ = lean_ctor_get(v_limits_2758_, 9);
v___x_2771_ = l_ByteSlice_size(v_val_2769_);
v___x_2772_ = lean_nat_dec_eq(v___x_2771_, v_maxHeaderValueLength_2770_);
lean_dec(v___x_2771_);
if (v___x_2772_ == 0)
{
lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2773_ = lean_box(0);
v___x_2774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2774_, 0, v_a_2760_);
lean_ctor_set(v___x_2774_, 1, v___x_2773_);
return v___x_2774_;
}
else
{
lean_object* v_array_2775_; lean_object* v_idx_2776_; lean_object* v___x_2777_; uint8_t v___x_2778_; 
v_array_2775_ = lean_ctor_get(v_a_2760_, 0);
v_idx_2776_ = lean_ctor_get(v_a_2760_, 1);
v___x_2777_ = lean_byte_array_size(v_array_2775_);
v___x_2778_ = lean_nat_dec_lt(v_idx_2776_, v___x_2777_);
if (v___x_2778_ == 0)
{
v_pos_2766_ = v_a_2760_;
goto v___jp_2765_;
}
else
{
uint8_t v___x_2779_; uint32_t v___x_2780_; uint32_t v___x_2788_; uint8_t v___x_2789_; 
v___x_2779_ = lean_byte_array_fget(v_array_2775_, v_idx_2776_);
v___x_2780_ = lean_uint8_to_uint32(v___x_2779_);
v___x_2788_ = 33;
v___x_2789_ = lean_uint32_dec_le(v___x_2788_, v___x_2780_);
if (v___x_2789_ == 0)
{
goto v___jp_2781_;
}
else
{
uint32_t v___x_2790_; uint8_t v___x_2791_; 
v___x_2790_ = 126;
v___x_2791_ = lean_uint32_dec_le(v___x_2780_, v___x_2790_);
if (v___x_2791_ == 0)
{
goto v___jp_2781_;
}
else
{
v_pos_2762_ = v_a_2760_;
goto v___jp_2761_;
}
}
v___jp_2781_:
{
uint32_t v___x_2782_; uint8_t v___x_2783_; 
v___x_2782_ = 128;
v___x_2783_ = lean_uint32_dec_le(v___x_2782_, v___x_2780_);
if (v___x_2783_ == 0)
{
uint32_t v___x_2784_; uint8_t v___x_2785_; 
v___x_2784_ = 32;
v___x_2785_ = lean_uint32_dec_eq(v___x_2780_, v___x_2784_);
if (v___x_2785_ == 0)
{
uint32_t v___x_2786_; uint8_t v___x_2787_; 
v___x_2786_ = 9;
v___x_2787_ = lean_uint32_dec_eq(v___x_2780_, v___x_2786_);
if (v___x_2787_ == 0)
{
v_pos_2766_ = v_a_2760_;
goto v___jp_2765_;
}
else
{
v_pos_2762_ = v_a_2760_;
goto v___jp_2761_;
}
}
else
{
v_pos_2762_ = v_a_2760_;
goto v___jp_2761_;
}
}
else
{
v_pos_2762_ = v_a_2760_;
goto v___jp_2761_;
}
}
}
}
}
else
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = lean_box(0);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v_a_2760_);
lean_ctor_set(v___x_2793_, 1, v___x_2792_);
return v___x_2793_;
}
v___jp_2761_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1));
v___x_2764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2764_, 0, v_pos_2762_);
lean_ctor_set(v___x_2764_, 1, v___x_2763_);
return v___x_2764_;
}
v___jp_2765_:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
v___x_2767_ = lean_box(0);
v___x_2768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2768_, 0, v_pos_2766_);
lean_ctor_set(v___x_2768_, 1, v___x_2767_);
return v___x_2768_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object* v_limits_2794_, lean_object* v_value_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v_res_2797_; 
v_res_2797_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2794_, v_value_2795_, v_a_2796_);
lean_dec(v_value_2795_);
lean_dec_ref(v_limits_2794_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object* v_a_2798_, lean_object* v_start_2799_, lean_object* v_j_2800_){
_start:
{
uint8_t v___x_2801_; 
v___x_2801_ = lean_nat_dec_lt(v_start_2799_, v_j_2800_);
if (v___x_2801_ == 0)
{
return v_j_2800_;
}
else
{
lean_object* v___x_2802_; uint8_t v___x_2803_; 
v___x_2802_ = lean_byte_array_size(v_a_2798_);
v___x_2803_ = lean_nat_dec_le(v_j_2800_, v___x_2802_);
if (v___x_2803_ == 0)
{
return v_j_2800_;
}
else
{
lean_object* v___x_2804_; lean_object* v___x_2805_; uint8_t v___x_2806_; uint32_t v___x_2807_; uint32_t v___x_2808_; uint8_t v___x_2809_; 
v___x_2804_ = lean_unsigned_to_nat(1u);
v___x_2805_ = lean_nat_sub(v_j_2800_, v___x_2804_);
v___x_2806_ = lean_byte_array_fget(v_a_2798_, v___x_2805_);
v___x_2807_ = lean_uint8_to_uint32(v___x_2806_);
v___x_2808_ = 32;
v___x_2809_ = lean_uint32_dec_eq(v___x_2807_, v___x_2808_);
if (v___x_2809_ == 0)
{
uint32_t v___x_2810_; uint8_t v___x_2811_; 
v___x_2810_ = 9;
v___x_2811_ = lean_uint32_dec_eq(v___x_2807_, v___x_2810_);
if (v___x_2811_ == 0)
{
uint32_t v___x_2812_; uint8_t v___x_2813_; 
v___x_2812_ = 13;
v___x_2813_ = lean_uint32_dec_eq(v___x_2807_, v___x_2812_);
if (v___x_2813_ == 0)
{
uint32_t v___x_2814_; uint8_t v___x_2815_; 
v___x_2814_ = 10;
v___x_2815_ = lean_uint32_dec_eq(v___x_2807_, v___x_2814_);
if (v___x_2815_ == 0)
{
lean_dec(v___x_2805_);
return v_j_2800_;
}
else
{
lean_dec(v_j_2800_);
v_j_2800_ = v___x_2805_;
goto _start;
}
}
else
{
lean_dec(v_j_2800_);
v_j_2800_ = v___x_2805_;
goto _start;
}
}
else
{
lean_dec(v_j_2800_);
v_j_2800_ = v___x_2805_;
goto _start;
}
}
else
{
lean_dec(v_j_2800_);
v_j_2800_ = v___x_2805_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object* v_a_2820_, lean_object* v_start_2821_, lean_object* v_j_2822_){
_start:
{
lean_object* v_res_2823_; 
v_res_2823_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_2820_, v_start_2821_, v_j_2822_);
lean_dec(v_start_2821_);
lean_dec_ref(v_a_2820_);
return v_res_2823_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object* v_limits_2834_, lean_object* v_mk_2835_, lean_object* v_a_2836_){
_start:
{
lean_object* v_pos_2838_; lean_object* v_pos_2842_; lean_object* v_pos_2846_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v_pos_2852_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2925_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v_lower_2941_; lean_object* v_upper_2942_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v_array_2997_; lean_object* v_idx_2998_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v_array_3053_; lean_object* v_idx_3054_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; uint32_t v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; uint32_t v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v_lower_3100_; lean_object* v_upper_3101_; lean_object* v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v_pos_3201_; lean_object* v_pos_3212_; lean_object* v_array_3234_; lean_object* v_idx_3235_; lean_object* v___x_3236_; uint8_t v___x_3237_; 
v_array_3234_ = lean_ctor_get(v_a_2836_, 0);
v_idx_3235_ = lean_ctor_get(v_a_2836_, 1);
v___x_3236_ = lean_byte_array_size(v_array_3234_);
v___x_3237_ = lean_nat_dec_lt(v_idx_3235_, v___x_3236_);
if (v___x_3237_ == 0)
{
v_pos_3201_ = v_a_2836_;
goto v___jp_3200_;
}
else
{
uint8_t v___x_3238_; uint8_t v___x_3239_; uint8_t v___x_3240_; 
v___x_3238_ = lean_byte_array_fget(v_array_3234_, v_idx_3235_);
v___x_3239_ = 13;
v___x_3240_ = lean_uint8_dec_eq(v___x_3238_, v___x_3239_);
if (v___x_3240_ == 0)
{
uint8_t v___x_3241_; uint8_t v___x_3242_; 
v___x_3241_ = 10;
v___x_3242_ = lean_uint8_dec_eq(v___x_3238_, v___x_3241_);
if (v___x_3242_ == 0)
{
v_pos_3201_ = v_a_2836_;
goto v___jp_3200_;
}
else
{
lean_dec_ref(v_mk_2835_);
v_pos_3212_ = v_a_2836_;
goto v___jp_3211_;
}
}
else
{
lean_dec_ref(v_mk_2835_);
v_pos_3212_ = v_a_2836_;
goto v___jp_3211_;
}
}
v___jp_2837_:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2839_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_2840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2840_, 0, v_pos_2838_);
lean_ctor_set(v___x_2840_, 1, v___x_2839_);
return v___x_2840_;
}
v___jp_2841_:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2844_, 0, v_pos_2842_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
return v___x_2844_;
}
v___jp_2845_:
{
lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2847_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2848_, 0, v_pos_2846_);
lean_ctor_set(v___x_2848_, 1, v___x_2847_);
return v___x_2848_;
}
v___jp_2849_:
{
lean_object* v___x_2853_; lean_object* v___x_2854_; 
lean_inc_ref(v___y_2851_);
v___x_2853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2853_, 0, v___y_2851_);
v___x_2854_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2834_, v___x_2853_, v_pos_2852_);
lean_dec_ref_known(v___x_2853_, 1);
if (lean_obj_tag(v___x_2854_) == 0)
{
lean_object* v_pos_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v_pos_2855_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_pos_2855_);
lean_dec_ref_known(v___x_2854_, 2);
v___x_2856_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2857_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2856_, v_pos_2855_);
if (lean_obj_tag(v___x_2857_) == 0)
{
lean_object* v_pos_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2875_; 
v_pos_2858_ = lean_ctor_get(v___x_2857_, 0);
v_isSharedCheck_2875_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2875_ == 0)
{
lean_object* v_unused_2876_; 
v_unused_2876_ = lean_ctor_get(v___x_2857_, 1);
lean_dec(v_unused_2876_);
v___x_2860_ = v___x_2857_;
v_isShared_2861_ = v_isSharedCheck_2875_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_pos_2858_);
lean_dec(v___x_2857_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2875_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v_byteArray_2862_; lean_object* v_start_2863_; lean_object* v_stop_2864_; lean_object* v_start_2865_; lean_object* v_stop_2866_; lean_object* v___x_2867_; 
v_byteArray_2862_ = lean_ctor_get(v___y_2850_, 0);
lean_inc_ref(v_byteArray_2862_);
v_start_2863_ = lean_ctor_get(v___y_2850_, 1);
lean_inc(v_start_2863_);
v_stop_2864_ = lean_ctor_get(v___y_2850_, 2);
lean_inc(v_stop_2864_);
lean_dec_ref(v___y_2850_);
v_start_2865_ = lean_ctor_get(v___y_2851_, 1);
lean_inc(v_start_2865_);
v_stop_2866_ = lean_ctor_get(v___y_2851_, 2);
lean_inc(v_stop_2866_);
lean_dec_ref(v___y_2851_);
v___x_2867_ = lean_apply_5(v_mk_2835_, v_byteArray_2862_, v_start_2863_, v_stop_2864_, v_start_2865_, v_stop_2866_);
if (lean_obj_tag(v___x_2867_) == 0)
{
lean_object* v___x_2868_; lean_object* v___x_2870_; 
v___x_2868_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_2861_ == 0)
{
lean_ctor_set_tag(v___x_2860_, 1);
lean_ctor_set(v___x_2860_, 1, v___x_2868_);
v___x_2870_ = v___x_2860_;
goto v_reusejp_2869_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v_pos_2858_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v___x_2868_);
v___x_2870_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2869_;
}
v_reusejp_2869_:
{
return v___x_2870_;
}
}
else
{
lean_object* v___x_2873_; 
if (v_isShared_2861_ == 0)
{
lean_ctor_set(v___x_2860_, 1, v___x_2867_);
v___x_2873_ = v___x_2860_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v_pos_2858_);
lean_ctor_set(v_reuseFailAlloc_2874_, 1, v___x_2867_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
}
}
else
{
lean_object* v_pos_2877_; lean_object* v_err_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2885_; 
lean_dec_ref(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec_ref(v_mk_2835_);
v_pos_2877_ = lean_ctor_get(v___x_2857_, 0);
v_err_2878_ = lean_ctor_get(v___x_2857_, 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2880_ = v___x_2857_;
v_isShared_2881_ = v_isSharedCheck_2885_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_err_2878_);
lean_inc(v_pos_2877_);
lean_dec(v___x_2857_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2885_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2883_; 
if (v_isShared_2881_ == 0)
{
v___x_2883_ = v___x_2880_;
goto v_reusejp_2882_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_pos_2877_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v_err_2878_);
v___x_2883_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2882_;
}
v_reusejp_2882_:
{
return v___x_2883_;
}
}
}
}
else
{
lean_object* v_pos_2886_; lean_object* v_err_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2894_; 
lean_dec_ref(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec_ref(v_mk_2835_);
v_pos_2886_ = lean_ctor_get(v___x_2854_, 0);
v_err_2887_ = lean_ctor_get(v___x_2854_, 1);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2854_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2889_ = v___x_2854_;
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_err_2887_);
lean_inc(v_pos_2886_);
lean_dec(v___x_2854_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2892_; 
if (v_isShared_2890_ == 0)
{
v___x_2892_ = v___x_2889_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v_pos_2886_);
lean_ctor_set(v_reuseFailAlloc_2893_, 1, v_err_2887_);
v___x_2892_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
return v___x_2892_;
}
}
}
}
v___jp_2895_:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v___x_2902_; 
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2899_);
v___x_2900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2900_, 0, v___y_2899_);
lean_ctor_set(v___x_2900_, 1, v___y_2898_);
v___x_2901_ = lean_byte_array_size(v___y_2899_);
v___x_2902_ = lean_nat_dec_lt(v___y_2898_, v___x_2901_);
if (v___x_2902_ == 0)
{
lean_dec_ref(v___y_2899_);
lean_dec(v___y_2898_);
v___y_2850_ = v___y_2897_;
v___y_2851_ = v___y_2896_;
v_pos_2852_ = v___x_2900_;
goto v___jp_2849_;
}
else
{
uint8_t v___x_2903_; uint32_t v___x_2904_; uint32_t v___x_2905_; uint8_t v___x_2906_; 
v___x_2903_ = lean_byte_array_fget(v___y_2899_, v___y_2898_);
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2899_);
v___x_2904_ = lean_uint8_to_uint32(v___x_2903_);
v___x_2905_ = 32;
v___x_2906_ = lean_uint32_dec_eq(v___x_2904_, v___x_2905_);
if (v___x_2906_ == 0)
{
uint32_t v___x_2907_; uint8_t v___x_2908_; 
v___x_2907_ = 9;
v___x_2908_ = lean_uint32_dec_eq(v___x_2904_, v___x_2907_);
if (v___x_2908_ == 0)
{
v___y_2850_ = v___y_2897_;
v___y_2851_ = v___y_2896_;
v_pos_2852_ = v___x_2900_;
goto v___jp_2849_;
}
else
{
lean_dec_ref(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec_ref(v_mk_2835_);
v_pos_2846_ = v___x_2900_;
goto v___jp_2845_;
}
}
else
{
lean_dec_ref(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec_ref(v_mk_2835_);
v_pos_2846_ = v___x_2900_;
goto v___jp_2845_;
}
}
}
v___jp_2909_:
{
lean_object* v___x_2915_; uint8_t v___x_2916_; 
v___x_2915_ = lean_byte_array_size(v___y_2913_);
v___x_2916_ = lean_nat_dec_le(v___x_2915_, v___y_2914_);
if (v___x_2916_ == 0)
{
lean_dec(v___y_2910_);
v___y_2896_ = v___y_2912_;
v___y_2897_ = v___y_2911_;
v___y_2898_ = v___y_2914_;
v___y_2899_ = v___y_2913_;
goto v___jp_2895_;
}
else
{
uint8_t v___x_2917_; 
v___x_2917_ = lean_nat_dec_lt(v___y_2914_, v___y_2910_);
lean_dec(v___y_2910_);
if (v___x_2917_ == 0)
{
v___y_2896_ = v___y_2912_;
v___y_2897_ = v___y_2911_;
v___y_2898_ = v___y_2914_;
v___y_2899_ = v___y_2913_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; 
lean_dec_ref(v___y_2912_);
lean_dec_ref(v___y_2911_);
lean_dec_ref(v_mk_2835_);
v___x_2918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2918_, 0, v___y_2913_);
lean_ctor_set(v___x_2918_, 1, v___y_2914_);
v___x_2919_ = lean_box(0);
v___x_2920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2920_, 0, v___x_2918_);
lean_ctor_set(v___x_2920_, 1, v___x_2919_);
return v___x_2920_;
}
}
}
v___jp_2921_:
{
uint8_t v___x_2929_; 
v___x_2929_ = lean_nat_dec_le(v___y_2926_, v___y_2928_);
if (v___x_2929_ == 0)
{
lean_dec(v___y_2928_);
v___y_2910_ = v___y_2922_;
v___y_2911_ = v___y_2925_;
v___y_2912_ = v___y_2924_;
v___y_2913_ = v___y_2927_;
v___y_2914_ = v___y_2926_;
goto v___jp_2909_;
}
else
{
lean_object* v___x_2930_; uint8_t v___x_2931_; 
v___x_2930_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2931_ = lean_nat_dec_lt(v___y_2928_, v___x_2930_);
if (v___x_2931_ == 0)
{
lean_dec(v___y_2928_);
v___y_2910_ = v___y_2922_;
v___y_2911_ = v___y_2925_;
v___y_2912_ = v___y_2924_;
v___y_2913_ = v___y_2927_;
v___y_2914_ = v___y_2926_;
goto v___jp_2909_;
}
else
{
size_t v___x_2932_; size_t v___x_2933_; size_t v___x_2934_; lean_object* v___x_2935_; 
v___x_2932_ = lean_usize_of_nat(v___y_2926_);
lean_dec(v___y_2926_);
v___x_2933_ = lean_usize_of_nat(v___y_2928_);
lean_dec(v___y_2928_);
lean_inc_ref(v___y_2923_);
v___x_2934_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2923_, v___y_2927_, v___x_2932_, v___x_2933_);
v___x_2935_ = lean_usize_to_nat(v___x_2934_);
v___y_2910_ = v___y_2922_;
v___y_2911_ = v___y_2925_;
v___y_2912_ = v___y_2924_;
v___y_2913_ = v___y_2927_;
v___y_2914_ = v___x_2935_;
goto v___jp_2909_;
}
}
}
v___jp_2936_:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v_stop_2945_; lean_object* v___x_2946_; uint8_t v___x_2947_; 
lean_inc_ref(v___y_2940_);
v___x_2943_ = l_ByteArray_toByteSlice(v___y_2940_, v_lower_2941_, v_upper_2942_);
v___x_2944_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_2945_ = lean_nat_add(v___y_2939_, v___y_2937_);
v___x_2946_ = lean_byte_array_size(v___y_2940_);
v___x_2947_ = lean_nat_dec_le(v_stop_2945_, v___x_2946_);
if (v___x_2947_ == 0)
{
v___y_2922_ = v_stop_2945_;
v___y_2923_ = v___x_2944_;
v___y_2924_ = v___x_2943_;
v___y_2925_ = v___y_2938_;
v___y_2926_ = v___y_2939_;
v___y_2927_ = v___y_2940_;
v___y_2928_ = v___x_2946_;
goto v___jp_2921_;
}
else
{
lean_inc(v_stop_2945_);
v___y_2922_ = v_stop_2945_;
v___y_2923_ = v___x_2944_;
v___y_2924_ = v___x_2943_;
v___y_2925_ = v___y_2938_;
v___y_2926_ = v___y_2939_;
v___y_2927_ = v___y_2940_;
v___y_2928_ = v_stop_2945_;
goto v___jp_2921_;
}
}
v___jp_2948_:
{
uint8_t v___x_2955_; 
v___x_2955_ = lean_nat_dec_le(v___y_2952_, v___y_2951_);
if (v___x_2955_ == 0)
{
v___y_2937_ = v___y_2949_;
v___y_2938_ = v___y_2950_;
v___y_2939_ = v___y_2952_;
v___y_2940_ = v___y_2953_;
v_lower_2941_ = v___y_2954_;
v_upper_2942_ = v___y_2951_;
goto v___jp_2936_;
}
else
{
lean_dec(v___y_2951_);
lean_inc(v___y_2952_);
v___y_2937_ = v___y_2949_;
v___y_2938_ = v___y_2950_;
v___y_2939_ = v___y_2952_;
v___y_2940_ = v___y_2953_;
v_lower_2941_ = v___y_2954_;
v_upper_2942_ = v___y_2952_;
goto v___jp_2936_;
}
}
v___jp_2956_:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; uint8_t v___x_2964_; 
v___x_2962_ = lean_unsigned_to_nat(0u);
v___x_2963_ = lean_byte_array_size(v___y_2961_);
v___x_2964_ = lean_nat_dec_le(v___y_2958_, v___x_2962_);
if (v___x_2964_ == 0)
{
v___y_2949_ = v___y_2957_;
v___y_2950_ = v___y_2959_;
v___y_2951_ = v___x_2963_;
v___y_2952_ = v___y_2960_;
v___y_2953_ = v___y_2961_;
v___y_2954_ = v___y_2958_;
goto v___jp_2948_;
}
else
{
lean_dec(v___y_2958_);
v___y_2949_ = v___y_2957_;
v___y_2950_ = v___y_2959_;
v___y_2951_ = v___x_2963_;
v___y_2952_ = v___y_2960_;
v___y_2953_ = v___y_2961_;
v___y_2954_ = v___x_2962_;
goto v___jp_2948_;
}
}
v___jp_2965_:
{
lean_object* v___x_2972_; uint8_t v___x_2973_; 
v___x_2972_ = lean_byte_array_size(v___y_2970_);
v___x_2973_ = lean_nat_dec_le(v___x_2972_, v___y_2971_);
if (v___x_2973_ == 0)
{
lean_dec(v___y_2969_);
v___y_2957_ = v___y_2966_;
v___y_2958_ = v___y_2967_;
v___y_2959_ = v___y_2968_;
v___y_2960_ = v___y_2971_;
v___y_2961_ = v___y_2970_;
goto v___jp_2956_;
}
else
{
uint8_t v___x_2974_; 
v___x_2974_ = lean_nat_dec_lt(v___y_2971_, v___y_2969_);
lean_dec(v___y_2969_);
if (v___x_2974_ == 0)
{
v___y_2957_ = v___y_2966_;
v___y_2958_ = v___y_2967_;
v___y_2959_ = v___y_2968_;
v___y_2960_ = v___y_2971_;
v___y_2961_ = v___y_2970_;
goto v___jp_2956_;
}
else
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
lean_dec_ref(v___y_2968_);
lean_dec(v___y_2967_);
lean_dec_ref(v_mk_2835_);
v___x_2975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2975_, 0, v___y_2970_);
lean_ctor_set(v___x_2975_, 1, v___y_2971_);
v___x_2976_ = lean_box(0);
v___x_2977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2975_);
lean_ctor_set(v___x_2977_, 1, v___x_2976_);
return v___x_2977_;
}
}
}
v___jp_2978_:
{
uint8_t v___x_2986_; 
v___x_2986_ = lean_nat_dec_le(v___y_2981_, v___y_2985_);
if (v___x_2986_ == 0)
{
lean_dec(v___y_2985_);
lean_inc(v___y_2981_);
v___y_2966_ = v___y_2979_;
v___y_2967_ = v___y_2981_;
v___y_2968_ = v___y_2980_;
v___y_2969_ = v___y_2984_;
v___y_2970_ = v___y_2983_;
v___y_2971_ = v___y_2981_;
goto v___jp_2965_;
}
else
{
lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2987_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2988_ = lean_nat_dec_lt(v___y_2985_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_dec(v___y_2985_);
lean_inc(v___y_2981_);
v___y_2966_ = v___y_2979_;
v___y_2967_ = v___y_2981_;
v___y_2968_ = v___y_2980_;
v___y_2969_ = v___y_2984_;
v___y_2970_ = v___y_2983_;
v___y_2971_ = v___y_2981_;
goto v___jp_2965_;
}
else
{
size_t v___x_2989_; size_t v___x_2990_; size_t v___x_2991_; lean_object* v___x_2992_; 
v___x_2989_ = lean_usize_of_nat(v___y_2981_);
v___x_2990_ = lean_usize_of_nat(v___y_2985_);
lean_dec(v___y_2985_);
lean_inc_ref(v___y_2982_);
v___x_2991_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2982_, v___y_2983_, v___x_2989_, v___x_2990_);
v___x_2992_ = lean_usize_to_nat(v___x_2991_);
v___y_2966_ = v___y_2979_;
v___y_2967_ = v___y_2981_;
v___y_2968_ = v___y_2980_;
v___y_2969_ = v___y_2984_;
v___y_2970_ = v___y_2983_;
v___y_2971_ = v___x_2992_;
goto v___jp_2965_;
}
}
}
v___jp_2993_:
{
lean_object* v___x_2999_; lean_object* v_stop_3000_; lean_object* v___x_3001_; uint8_t v___x_3002_; 
v___x_2999_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3000_ = lean_nat_add(v_idx_2998_, v___y_2996_);
v___x_3001_ = lean_byte_array_size(v_array_2997_);
v___x_3002_ = lean_nat_dec_le(v_stop_3000_, v___x_3001_);
if (v___x_3002_ == 0)
{
v___y_2979_ = v___y_2994_;
v___y_2980_ = v___y_2995_;
v___y_2981_ = v_idx_2998_;
v___y_2982_ = v___x_2999_;
v___y_2983_ = v_array_2997_;
v___y_2984_ = v_stop_3000_;
v___y_2985_ = v___x_3001_;
goto v___jp_2978_;
}
else
{
lean_inc(v_stop_3000_);
v___y_2979_ = v___y_2994_;
v___y_2980_ = v___y_2995_;
v___y_2981_ = v_idx_2998_;
v___y_2982_ = v___x_2999_;
v___y_2983_ = v_array_2997_;
v___y_2984_ = v_stop_3000_;
v___y_2985_ = v_stop_3000_;
goto v___jp_2978_;
}
}
v___jp_3003_:
{
uint8_t v___x_3010_; 
v___x_3010_ = lean_nat_dec_lt(v___y_3005_, v___y_3006_);
lean_dec(v___y_3006_);
if (v___x_3010_ == 0)
{
v___y_2994_ = v___y_3004_;
v___y_2995_ = v___y_3007_;
v___y_2996_ = v___y_3009_;
v_array_2997_ = v___y_3008_;
v_idx_2998_ = v___y_3005_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3011_; uint8_t v___x_3012_; uint32_t v___x_3013_; uint32_t v___x_3014_; uint8_t v___x_3015_; 
lean_inc(v___y_3005_);
lean_inc_ref(v___y_3008_);
v___x_3011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___y_3008_);
lean_ctor_set(v___x_3011_, 1, v___y_3005_);
v___x_3012_ = lean_byte_array_fget(v___y_3008_, v___y_3005_);
v___x_3013_ = lean_uint8_to_uint32(v___x_3012_);
v___x_3014_ = 32;
v___x_3015_ = lean_uint32_dec_eq(v___x_3013_, v___x_3014_);
if (v___x_3015_ == 0)
{
uint32_t v___x_3016_; uint8_t v___x_3017_; 
v___x_3016_ = 9;
v___x_3017_ = lean_uint32_dec_eq(v___x_3013_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_dec_ref_known(v___x_3011_, 2);
v___y_2994_ = v___y_3004_;
v___y_2995_ = v___y_3007_;
v___y_2996_ = v___y_3009_;
v_array_2997_ = v___y_3008_;
v_idx_2998_ = v___y_3005_;
goto v___jp_2993_;
}
else
{
lean_dec_ref(v___y_3008_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3005_);
lean_dec_ref(v_mk_2835_);
v_pos_2842_ = v___x_3011_;
goto v___jp_2841_;
}
}
else
{
lean_dec_ref(v___y_3008_);
lean_dec_ref(v___y_3007_);
lean_dec(v___y_3005_);
lean_dec_ref(v_mk_2835_);
v_pos_2842_ = v___x_3011_;
goto v___jp_2841_;
}
}
}
v___jp_3018_:
{
uint8_t v___x_3026_; 
v___x_3026_ = lean_nat_dec_le(v___y_3020_, v___y_3025_);
if (v___x_3026_ == 0)
{
lean_dec(v___y_3021_);
v___y_3004_ = v___y_3019_;
v___y_3005_ = v___y_3025_;
v___y_3006_ = v___y_3020_;
v___y_3007_ = v___y_3022_;
v___y_3008_ = v___y_3023_;
v___y_3009_ = v___y_3024_;
goto v___jp_3003_;
}
else
{
uint8_t v___x_3027_; 
v___x_3027_ = lean_nat_dec_lt(v___y_3025_, v___y_3021_);
lean_dec(v___y_3021_);
if (v___x_3027_ == 0)
{
v___y_3004_ = v___y_3019_;
v___y_3005_ = v___y_3025_;
v___y_3006_ = v___y_3020_;
v___y_3007_ = v___y_3022_;
v___y_3008_ = v___y_3023_;
v___y_3009_ = v___y_3024_;
goto v___jp_3003_;
}
else
{
lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; 
lean_dec_ref(v___y_3022_);
lean_dec(v___y_3020_);
lean_dec_ref(v_mk_2835_);
v___x_3028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3028_, 0, v___y_3023_);
lean_ctor_set(v___x_3028_, 1, v___y_3025_);
v___x_3029_ = lean_box(0);
v___x_3030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3028_);
lean_ctor_set(v___x_3030_, 1, v___x_3029_);
return v___x_3030_;
}
}
}
v___jp_3031_:
{
uint8_t v___x_3041_; 
v___x_3041_ = lean_nat_dec_le(v___y_3038_, v___y_3040_);
if (v___x_3041_ == 0)
{
lean_dec(v___y_3040_);
v___y_3019_ = v___y_3032_;
v___y_3020_ = v___y_3033_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3034_;
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3039_;
v___y_3025_ = v___y_3038_;
goto v___jp_3018_;
}
else
{
lean_object* v___x_3042_; uint8_t v___x_3043_; 
v___x_3042_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3043_ = lean_nat_dec_lt(v___y_3040_, v___x_3042_);
if (v___x_3043_ == 0)
{
lean_dec(v___y_3040_);
v___y_3019_ = v___y_3032_;
v___y_3020_ = v___y_3033_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3034_;
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3039_;
v___y_3025_ = v___y_3038_;
goto v___jp_3018_;
}
else
{
size_t v___x_3044_; size_t v___x_3045_; size_t v___x_3046_; lean_object* v___x_3047_; 
v___x_3044_ = lean_usize_of_nat(v___y_3038_);
lean_dec(v___y_3038_);
v___x_3045_ = lean_usize_of_nat(v___y_3040_);
lean_dec(v___y_3040_);
lean_inc_ref(v___y_3037_);
v___x_3046_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3037_, v___y_3036_, v___x_3044_, v___x_3045_);
v___x_3047_ = lean_usize_to_nat(v___x_3046_);
v___y_3019_ = v___y_3032_;
v___y_3020_ = v___y_3033_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3034_;
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3039_;
v___y_3025_ = v___x_3047_;
goto v___jp_3018_;
}
}
}
v___jp_3048_:
{
lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = lean_byte_array_size(v_array_3053_);
v___x_3056_ = lean_nat_dec_lt(v_idx_3054_, v___x_3055_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
lean_dec(v_idx_3054_);
lean_dec_ref(v_array_3053_);
lean_dec_ref(v___y_3050_);
lean_dec_ref(v_mk_2835_);
v___x_3057_ = lean_box(0);
v___x_3058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3058_, 0, v___y_3052_);
lean_ctor_set(v___x_3058_, 1, v___x_3057_);
return v___x_3058_;
}
else
{
uint8_t v___x_3059_; uint8_t v_got_3060_; uint8_t v___x_3061_; 
v___x_3059_ = 58;
v_got_3060_ = lean_byte_array_fget(v_array_3053_, v_idx_3054_);
v___x_3061_ = lean_uint8_dec_eq(v_got_3060_, v___x_3059_);
if (v___x_3061_ == 0)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; 
lean_dec(v_idx_3054_);
lean_dec_ref(v_array_3053_);
lean_dec_ref(v___y_3050_);
lean_dec_ref(v_mk_2835_);
v___x_3062_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3063_, 0, v___y_3052_);
lean_ctor_set(v___x_3063_, 1, v___x_3062_);
return v___x_3063_;
}
else
{
lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v_stop_3067_; uint8_t v___x_3068_; 
lean_dec_ref(v___y_3052_);
v___x_3064_ = lean_unsigned_to_nat(1u);
v___x_3065_ = lean_nat_add(v_idx_3054_, v___x_3064_);
lean_dec(v_idx_3054_);
v___x_3066_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3067_ = lean_nat_add(v___x_3065_, v___y_3049_);
v___x_3068_ = lean_nat_dec_le(v_stop_3067_, v___x_3055_);
if (v___x_3068_ == 0)
{
v___y_3032_ = v___y_3049_;
v___y_3033_ = v___x_3055_;
v___y_3034_ = v___y_3050_;
v___y_3035_ = v_stop_3067_;
v___y_3036_ = v_array_3053_;
v___y_3037_ = v___x_3066_;
v___y_3038_ = v___x_3065_;
v___y_3039_ = v___y_3051_;
v___y_3040_ = v___x_3055_;
goto v___jp_3031_;
}
else
{
lean_inc(v_stop_3067_);
v___y_3032_ = v___y_3049_;
v___y_3033_ = v___x_3055_;
v___y_3034_ = v___y_3050_;
v___y_3035_ = v_stop_3067_;
v___y_3036_ = v_array_3053_;
v___y_3037_ = v___x_3066_;
v___y_3038_ = v___x_3065_;
v___y_3039_ = v___y_3051_;
v___y_3040_ = v_stop_3067_;
goto v___jp_3031_;
}
}
}
}
v___jp_3069_:
{
uint32_t v___x_3077_; uint8_t v___x_3078_; 
v___x_3077_ = 97;
v___x_3078_ = lean_uint32_dec_le(v___x_3077_, v___y_3075_);
if (v___x_3078_ == 0)
{
v___y_3049_ = v___y_3070_;
v___y_3050_ = v___y_3072_;
v___y_3051_ = v___y_3076_;
v___y_3052_ = v___y_3074_;
v_array_3053_ = v___y_3071_;
v_idx_3054_ = v___y_3073_;
goto v___jp_3048_;
}
else
{
uint32_t v___x_3079_; uint8_t v___x_3080_; 
v___x_3079_ = 122;
v___x_3080_ = lean_uint32_dec_le(v___y_3075_, v___x_3079_);
if (v___x_3080_ == 0)
{
v___y_3049_ = v___y_3070_;
v___y_3050_ = v___y_3072_;
v___y_3051_ = v___y_3076_;
v___y_3052_ = v___y_3074_;
v_array_3053_ = v___y_3071_;
v_idx_3054_ = v___y_3073_;
goto v___jp_3048_;
}
else
{
lean_dec(v___y_3073_);
lean_dec_ref(v___y_3072_);
lean_dec_ref(v___y_3071_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3074_;
goto v___jp_2837_;
}
}
}
v___jp_3081_:
{
uint32_t v___x_3089_; uint8_t v___x_3090_; 
v___x_3089_ = 65;
v___x_3090_ = lean_uint32_dec_le(v___x_3089_, v___y_3087_);
if (v___x_3090_ == 0)
{
v___y_3070_ = v___y_3082_;
v___y_3071_ = v___y_3083_;
v___y_3072_ = v___y_3084_;
v___y_3073_ = v___y_3085_;
v___y_3074_ = v___y_3086_;
v___y_3075_ = v___y_3087_;
v___y_3076_ = v___y_3088_;
goto v___jp_3069_;
}
else
{
uint32_t v___x_3091_; uint8_t v___x_3092_; 
v___x_3091_ = 90;
v___x_3092_ = lean_uint32_dec_le(v___y_3087_, v___x_3091_);
if (v___x_3092_ == 0)
{
v___y_3070_ = v___y_3082_;
v___y_3071_ = v___y_3083_;
v___y_3072_ = v___y_3084_;
v___y_3073_ = v___y_3085_;
v___y_3074_ = v___y_3086_;
v___y_3075_ = v___y_3087_;
v___y_3076_ = v___y_3088_;
goto v___jp_3069_;
}
else
{
lean_dec(v___y_3085_);
lean_dec_ref(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3086_;
goto v___jp_2837_;
}
}
}
v___jp_3093_:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; uint8_t v___x_3104_; 
lean_inc_ref(v___y_3096_);
v___x_3102_ = l_ByteArray_toByteSlice(v___y_3096_, v_lower_3100_, v_upper_3101_);
v___x_3103_ = l_ByteSlice_size(v___x_3102_);
v___x_3104_ = lean_nat_dec_eq(v___x_3103_, v___y_3094_);
lean_dec(v___x_3103_);
if (v___x_3104_ == 0)
{
v___y_3049_ = v___y_3095_;
v___y_3050_ = v___x_3102_;
v___y_3051_ = v___y_3099_;
v___y_3052_ = v___y_3098_;
v_array_3053_ = v___y_3096_;
v_idx_3054_ = v___y_3097_;
goto v___jp_3048_;
}
else
{
lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3105_ = lean_byte_array_size(v___y_3096_);
v___x_3106_ = lean_nat_dec_lt(v___y_3097_, v___x_3105_);
if (v___x_3106_ == 0)
{
v___y_3049_ = v___y_3095_;
v___y_3050_ = v___x_3102_;
v___y_3051_ = v___y_3099_;
v___y_3052_ = v___y_3098_;
v_array_3053_ = v___y_3096_;
v_idx_3054_ = v___y_3097_;
goto v___jp_3048_;
}
else
{
uint8_t v___x_3107_; uint32_t v___x_3108_; uint32_t v___x_3109_; uint8_t v___x_3110_; 
v___x_3107_ = lean_byte_array_fget(v___y_3096_, v___y_3097_);
v___x_3108_ = lean_uint8_to_uint32(v___x_3107_);
v___x_3109_ = 33;
v___x_3110_ = lean_uint32_dec_eq(v___x_3108_, v___x_3109_);
if (v___x_3110_ == 0)
{
uint32_t v___x_3111_; uint8_t v___x_3112_; 
v___x_3111_ = 35;
v___x_3112_ = lean_uint32_dec_eq(v___x_3108_, v___x_3111_);
if (v___x_3112_ == 0)
{
uint32_t v___x_3113_; uint8_t v___x_3114_; 
v___x_3113_ = 36;
v___x_3114_ = lean_uint32_dec_eq(v___x_3108_, v___x_3113_);
if (v___x_3114_ == 0)
{
uint32_t v___x_3115_; uint8_t v___x_3116_; 
v___x_3115_ = 37;
v___x_3116_ = lean_uint32_dec_eq(v___x_3108_, v___x_3115_);
if (v___x_3116_ == 0)
{
uint32_t v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = 38;
v___x_3118_ = lean_uint32_dec_eq(v___x_3108_, v___x_3117_);
if (v___x_3118_ == 0)
{
uint32_t v___x_3119_; uint8_t v___x_3120_; 
v___x_3119_ = 39;
v___x_3120_ = lean_uint32_dec_eq(v___x_3108_, v___x_3119_);
if (v___x_3120_ == 0)
{
uint32_t v___x_3121_; uint8_t v___x_3122_; 
v___x_3121_ = 42;
v___x_3122_ = lean_uint32_dec_eq(v___x_3108_, v___x_3121_);
if (v___x_3122_ == 0)
{
uint32_t v___x_3123_; uint8_t v___x_3124_; 
v___x_3123_ = 43;
v___x_3124_ = lean_uint32_dec_eq(v___x_3108_, v___x_3123_);
if (v___x_3124_ == 0)
{
uint32_t v___x_3125_; uint8_t v___x_3126_; 
v___x_3125_ = 45;
v___x_3126_ = lean_uint32_dec_eq(v___x_3108_, v___x_3125_);
if (v___x_3126_ == 0)
{
uint32_t v___x_3127_; uint8_t v___x_3128_; 
v___x_3127_ = 46;
v___x_3128_ = lean_uint32_dec_eq(v___x_3108_, v___x_3127_);
if (v___x_3128_ == 0)
{
uint32_t v___x_3129_; uint8_t v___x_3130_; 
v___x_3129_ = 94;
v___x_3130_ = lean_uint32_dec_eq(v___x_3108_, v___x_3129_);
if (v___x_3130_ == 0)
{
uint32_t v___x_3131_; uint8_t v___x_3132_; 
v___x_3131_ = 95;
v___x_3132_ = lean_uint32_dec_eq(v___x_3108_, v___x_3131_);
if (v___x_3132_ == 0)
{
uint32_t v___x_3133_; uint8_t v___x_3134_; 
v___x_3133_ = 96;
v___x_3134_ = lean_uint32_dec_eq(v___x_3108_, v___x_3133_);
if (v___x_3134_ == 0)
{
uint32_t v___x_3135_; uint8_t v___x_3136_; 
v___x_3135_ = 124;
v___x_3136_ = lean_uint32_dec_eq(v___x_3108_, v___x_3135_);
if (v___x_3136_ == 0)
{
uint32_t v___x_3137_; uint8_t v___x_3138_; 
v___x_3137_ = 126;
v___x_3138_ = lean_uint32_dec_eq(v___x_3108_, v___x_3137_);
if (v___x_3138_ == 0)
{
uint32_t v___x_3139_; uint8_t v___x_3140_; 
v___x_3139_ = 48;
v___x_3140_ = lean_uint32_dec_le(v___x_3139_, v___x_3108_);
if (v___x_3140_ == 0)
{
v___y_3082_ = v___y_3095_;
v___y_3083_ = v___y_3096_;
v___y_3084_ = v___x_3102_;
v___y_3085_ = v___y_3097_;
v___y_3086_ = v___y_3098_;
v___y_3087_ = v___x_3108_;
v___y_3088_ = v___y_3099_;
goto v___jp_3081_;
}
else
{
uint32_t v___x_3141_; uint8_t v___x_3142_; 
v___x_3141_ = 57;
v___x_3142_ = lean_uint32_dec_le(v___x_3108_, v___x_3141_);
if (v___x_3142_ == 0)
{
v___y_3082_ = v___y_3095_;
v___y_3083_ = v___y_3096_;
v___y_3084_ = v___x_3102_;
v___y_3085_ = v___y_3097_;
v___y_3086_ = v___y_3098_;
v___y_3087_ = v___x_3108_;
v___y_3088_ = v___y_3099_;
goto v___jp_3081_;
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
else
{
lean_dec_ref(v___x_3102_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec_ref(v_mk_2835_);
v_pos_2838_ = v___y_3098_;
goto v___jp_2837_;
}
}
}
}
v___jp_3143_:
{
uint8_t v___x_3152_; 
v___x_3152_ = lean_nat_dec_le(v___y_3147_, v___y_3148_);
if (v___x_3152_ == 0)
{
v___y_3094_ = v___y_3145_;
v___y_3095_ = v___y_3144_;
v___y_3096_ = v___y_3146_;
v___y_3097_ = v___y_3147_;
v___y_3098_ = v___y_3149_;
v___y_3099_ = v___y_3150_;
v_lower_3100_ = v___y_3151_;
v_upper_3101_ = v___y_3148_;
goto v___jp_3093_;
}
else
{
lean_dec(v___y_3148_);
lean_inc(v___y_3147_);
v___y_3094_ = v___y_3145_;
v___y_3095_ = v___y_3144_;
v___y_3096_ = v___y_3146_;
v___y_3097_ = v___y_3147_;
v___y_3098_ = v___y_3149_;
v___y_3099_ = v___y_3150_;
v_lower_3100_ = v___y_3151_;
v_upper_3101_ = v___y_3147_;
goto v___jp_3093_;
}
}
v___jp_3153_:
{
uint8_t v___x_3161_; 
v___x_3161_ = lean_nat_dec_eq(v___y_3158_, v___y_3160_);
if (v___x_3161_ == 0)
{
lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; uint8_t v___x_3165_; 
lean_dec_ref(v___y_3157_);
lean_inc(v___y_3158_);
lean_inc_ref(v___y_3156_);
v___x_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3162_, 0, v___y_3156_);
lean_ctor_set(v___x_3162_, 1, v___y_3158_);
v___x_3163_ = lean_unsigned_to_nat(0u);
v___x_3164_ = lean_byte_array_size(v___y_3156_);
v___x_3165_ = lean_nat_dec_le(v___y_3160_, v___x_3163_);
if (v___x_3165_ == 0)
{
v___y_3144_ = v___y_3154_;
v___y_3145_ = v___y_3155_;
v___y_3146_ = v___y_3156_;
v___y_3147_ = v___y_3158_;
v___y_3148_ = v___x_3164_;
v___y_3149_ = v___x_3162_;
v___y_3150_ = v___y_3159_;
v___y_3151_ = v___y_3160_;
goto v___jp_3143_;
}
else
{
lean_dec(v___y_3160_);
v___y_3144_ = v___y_3154_;
v___y_3145_ = v___y_3155_;
v___y_3146_ = v___y_3156_;
v___y_3147_ = v___y_3158_;
v___y_3148_ = v___x_3164_;
v___y_3149_ = v___x_3162_;
v___y_3150_ = v___y_3159_;
v___y_3151_ = v___x_3163_;
goto v___jp_3143_;
}
}
else
{
lean_object* v___x_3166_; lean_object* v___x_3167_; 
lean_dec(v___y_3160_);
lean_dec(v___y_3158_);
lean_dec_ref(v___y_3156_);
lean_dec_ref(v_mk_2835_);
v___x_3166_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3167_, 0, v___y_3157_);
lean_ctor_set(v___x_3167_, 1, v___x_3166_);
return v___x_3167_;
}
}
v___jp_3168_:
{
lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3177_ = lean_byte_array_size(v___y_3171_);
v___x_3178_ = lean_nat_dec_le(v___x_3177_, v___y_3176_);
if (v___x_3178_ == 0)
{
lean_dec(v___y_3173_);
v___y_3154_ = v___y_3170_;
v___y_3155_ = v___y_3169_;
v___y_3156_ = v___y_3171_;
v___y_3157_ = v___y_3172_;
v___y_3158_ = v___y_3176_;
v___y_3159_ = v___y_3175_;
v___y_3160_ = v___y_3174_;
goto v___jp_3153_;
}
else
{
uint8_t v___x_3179_; 
v___x_3179_ = lean_nat_dec_lt(v___y_3176_, v___y_3173_);
lean_dec(v___y_3173_);
if (v___x_3179_ == 0)
{
v___y_3154_ = v___y_3170_;
v___y_3155_ = v___y_3169_;
v___y_3156_ = v___y_3171_;
v___y_3157_ = v___y_3172_;
v___y_3158_ = v___y_3176_;
v___y_3159_ = v___y_3175_;
v___y_3160_ = v___y_3174_;
goto v___jp_3153_;
}
else
{
lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; 
lean_dec(v___y_3174_);
lean_dec_ref(v___y_3172_);
lean_dec_ref(v_mk_2835_);
v___x_3180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3180_, 0, v___y_3171_);
lean_ctor_set(v___x_3180_, 1, v___y_3176_);
v___x_3181_ = lean_box(0);
v___x_3182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3182_, 0, v___x_3180_);
lean_ctor_set(v___x_3182_, 1, v___x_3181_);
return v___x_3182_;
}
}
}
v___jp_3183_:
{
uint8_t v___x_3193_; 
v___x_3193_ = lean_nat_dec_le(v___y_3191_, v___y_3192_);
if (v___x_3193_ == 0)
{
lean_dec(v___y_3192_);
lean_inc(v___y_3191_);
v___y_3169_ = v___y_3185_;
v___y_3170_ = v___y_3184_;
v___y_3171_ = v___y_3186_;
v___y_3172_ = v___y_3187_;
v___y_3173_ = v___y_3188_;
v___y_3174_ = v___y_3191_;
v___y_3175_ = v___y_3190_;
v___y_3176_ = v___y_3191_;
goto v___jp_3168_;
}
else
{
lean_object* v___x_3194_; uint8_t v___x_3195_; 
v___x_3194_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3195_ = lean_nat_dec_lt(v___y_3192_, v___x_3194_);
if (v___x_3195_ == 0)
{
lean_dec(v___y_3192_);
lean_inc(v___y_3191_);
v___y_3169_ = v___y_3185_;
v___y_3170_ = v___y_3184_;
v___y_3171_ = v___y_3186_;
v___y_3172_ = v___y_3187_;
v___y_3173_ = v___y_3188_;
v___y_3174_ = v___y_3191_;
v___y_3175_ = v___y_3190_;
v___y_3176_ = v___y_3191_;
goto v___jp_3168_;
}
else
{
size_t v___x_3196_; size_t v___x_3197_; size_t v___x_3198_; lean_object* v___x_3199_; 
v___x_3196_ = lean_usize_of_nat(v___y_3191_);
v___x_3197_ = lean_usize_of_nat(v___y_3192_);
lean_dec(v___y_3192_);
lean_inc_ref(v___y_3189_);
v___x_3198_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3189_, v___y_3186_, v___x_3196_, v___x_3197_);
v___x_3199_ = lean_usize_to_nat(v___x_3198_);
v___y_3169_ = v___y_3185_;
v___y_3170_ = v___y_3184_;
v___y_3171_ = v___y_3186_;
v___y_3172_ = v___y_3187_;
v___y_3173_ = v___y_3188_;
v___y_3174_ = v___y_3191_;
v___y_3175_ = v___y_3190_;
v___y_3176_ = v___x_3199_;
goto v___jp_3168_;
}
}
}
v___jp_3200_:
{
lean_object* v_maxHeaderNameLength_3202_; lean_object* v_maxHeaderValueLength_3203_; lean_object* v_maxSpaceSequence_3204_; lean_object* v_array_3205_; lean_object* v_idx_3206_; lean_object* v___x_3207_; lean_object* v_stop_3208_; lean_object* v___x_3209_; uint8_t v___x_3210_; 
v_maxHeaderNameLength_3202_ = lean_ctor_get(v_limits_2834_, 8);
v_maxHeaderValueLength_3203_ = lean_ctor_get(v_limits_2834_, 9);
v_maxSpaceSequence_3204_ = lean_ctor_get(v_limits_2834_, 10);
v_array_3205_ = lean_ctor_get(v_pos_3201_, 0);
lean_inc_ref(v_array_3205_);
v_idx_3206_ = lean_ctor_get(v_pos_3201_, 1);
lean_inc(v_idx_3206_);
v___x_3207_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3208_ = lean_nat_add(v_idx_3206_, v_maxHeaderNameLength_3202_);
v___x_3209_ = lean_byte_array_size(v_array_3205_);
v___x_3210_ = lean_nat_dec_le(v_stop_3208_, v___x_3209_);
if (v___x_3210_ == 0)
{
v___y_3184_ = v_maxSpaceSequence_3204_;
v___y_3185_ = v_maxHeaderNameLength_3202_;
v___y_3186_ = v_array_3205_;
v___y_3187_ = v_pos_3201_;
v___y_3188_ = v_stop_3208_;
v___y_3189_ = v___x_3207_;
v___y_3190_ = v_maxHeaderValueLength_3203_;
v___y_3191_ = v_idx_3206_;
v___y_3192_ = v___x_3209_;
goto v___jp_3183_;
}
else
{
lean_inc(v_stop_3208_);
v___y_3184_ = v_maxSpaceSequence_3204_;
v___y_3185_ = v_maxHeaderNameLength_3202_;
v___y_3186_ = v_array_3205_;
v___y_3187_ = v_pos_3201_;
v___y_3188_ = v_stop_3208_;
v___y_3189_ = v___x_3207_;
v___y_3190_ = v_maxHeaderValueLength_3203_;
v___y_3191_ = v_idx_3206_;
v___y_3192_ = v_stop_3208_;
goto v___jp_3183_;
}
}
v___jp_3211_:
{
lean_object* v___x_3213_; lean_object* v___x_3214_; 
v___x_3213_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3214_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3213_, v_pos_3212_);
if (lean_obj_tag(v___x_3214_) == 0)
{
lean_object* v_pos_3215_; lean_object* v___x_3217_; uint8_t v_isShared_3218_; uint8_t v_isSharedCheck_3223_; 
v_pos_3215_ = lean_ctor_get(v___x_3214_, 0);
v_isSharedCheck_3223_ = !lean_is_exclusive(v___x_3214_);
if (v_isSharedCheck_3223_ == 0)
{
lean_object* v_unused_3224_; 
v_unused_3224_ = lean_ctor_get(v___x_3214_, 1);
lean_dec(v_unused_3224_);
v___x_3217_ = v___x_3214_;
v_isShared_3218_ = v_isSharedCheck_3223_;
goto v_resetjp_3216_;
}
else
{
lean_inc(v_pos_3215_);
lean_dec(v___x_3214_);
v___x_3217_ = lean_box(0);
v_isShared_3218_ = v_isSharedCheck_3223_;
goto v_resetjp_3216_;
}
v_resetjp_3216_:
{
lean_object* v___x_3219_; lean_object* v___x_3221_; 
v___x_3219_ = lean_box(0);
if (v_isShared_3218_ == 0)
{
lean_ctor_set(v___x_3217_, 1, v___x_3219_);
v___x_3221_ = v___x_3217_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v_pos_3215_);
lean_ctor_set(v_reuseFailAlloc_3222_, 1, v___x_3219_);
v___x_3221_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
return v___x_3221_;
}
}
}
else
{
lean_object* v_pos_3225_; lean_object* v_err_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3233_; 
v_pos_3225_ = lean_ctor_get(v___x_3214_, 0);
v_err_3226_ = lean_ctor_get(v___x_3214_, 1);
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3214_);
if (v_isSharedCheck_3233_ == 0)
{
v___x_3228_ = v___x_3214_;
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_err_3226_);
lean_inc(v_pos_3225_);
lean_dec(v___x_3214_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3231_; 
if (v_isShared_3229_ == 0)
{
v___x_3231_ = v___x_3228_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_pos_3225_);
lean_ctor_set(v_reuseFailAlloc_3232_, 1, v_err_3226_);
v___x_3231_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
return v___x_3231_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object* v_limits_3243_, lean_object* v_mk_3244_, lean_object* v_a_3245_){
_start:
{
lean_object* v_res_3246_; 
v_res_3246_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(v_limits_3243_, v_mk_3244_, v_a_3245_);
lean_dec_ref(v_limits_3243_);
return v_res_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object* v_00_u03b2_3247_, lean_object* v_limits_3248_, lean_object* v_mk_3249_, lean_object* v_a_3250_){
_start:
{
lean_object* v_pos_3252_; lean_object* v_pos_3256_; lean_object* v_pos_3260_; lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v_pos_3266_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3324_; lean_object* v___y_3325_; lean_object* v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v_lower_3355_; lean_object* v_upper_3356_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3385_; lean_object* v___y_3393_; lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v___y_3398_; lean_object* v___y_3399_; lean_object* v___y_3408_; lean_object* v___y_3409_; lean_object* v___y_3410_; lean_object* v_array_3411_; lean_object* v_idx_3412_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3420_; lean_object* v___y_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3433_; lean_object* v___y_3434_; lean_object* v___y_3435_; lean_object* v___y_3436_; lean_object* v___y_3437_; lean_object* v___y_3438_; lean_object* v___y_3439_; lean_object* v___y_3446_; lean_object* v___y_3447_; lean_object* v___y_3448_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v_array_3467_; lean_object* v_idx_3468_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v___y_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; uint32_t v___y_3489_; lean_object* v___y_3490_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; uint32_t v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; lean_object* v___y_3513_; lean_object* v_lower_3514_; lean_object* v_upper_3515_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3583_; lean_object* v___y_3584_; lean_object* v___y_3585_; lean_object* v___y_3586_; lean_object* v___y_3587_; lean_object* v___y_3588_; lean_object* v___y_3589_; lean_object* v___y_3590_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v_pos_3615_; lean_object* v_pos_3626_; lean_object* v_array_3648_; lean_object* v_idx_3649_; lean_object* v___x_3650_; uint8_t v___x_3651_; 
v_array_3648_ = lean_ctor_get(v_a_3250_, 0);
v_idx_3649_ = lean_ctor_get(v_a_3250_, 1);
v___x_3650_ = lean_byte_array_size(v_array_3648_);
v___x_3651_ = lean_nat_dec_lt(v_idx_3649_, v___x_3650_);
if (v___x_3651_ == 0)
{
v_pos_3615_ = v_a_3250_;
goto v___jp_3614_;
}
else
{
uint8_t v___x_3652_; uint8_t v___x_3653_; uint8_t v___x_3654_; 
v___x_3652_ = lean_byte_array_fget(v_array_3648_, v_idx_3649_);
v___x_3653_ = 13;
v___x_3654_ = lean_uint8_dec_eq(v___x_3652_, v___x_3653_);
if (v___x_3654_ == 0)
{
uint8_t v___x_3655_; uint8_t v___x_3656_; 
v___x_3655_ = 10;
v___x_3656_ = lean_uint8_dec_eq(v___x_3652_, v___x_3655_);
if (v___x_3656_ == 0)
{
v_pos_3615_ = v_a_3250_;
goto v___jp_3614_;
}
else
{
lean_dec_ref(v_mk_3249_);
v_pos_3626_ = v_a_3250_;
goto v___jp_3625_;
}
}
else
{
lean_dec_ref(v_mk_3249_);
v_pos_3626_ = v_a_3250_;
goto v___jp_3625_;
}
}
v___jp_3251_:
{
lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3253_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3254_, 0, v_pos_3252_);
lean_ctor_set(v___x_3254_, 1, v___x_3253_);
return v___x_3254_;
}
v___jp_3255_:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3257_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3258_, 0, v_pos_3256_);
lean_ctor_set(v___x_3258_, 1, v___x_3257_);
return v___x_3258_;
}
v___jp_3259_:
{
lean_object* v___x_3261_; lean_object* v___x_3262_; 
v___x_3261_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3262_, 0, v_pos_3260_);
lean_ctor_set(v___x_3262_, 1, v___x_3261_);
return v___x_3262_;
}
v___jp_3263_:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
lean_inc_ref(v___y_3265_);
v___x_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3267_, 0, v___y_3265_);
v___x_3268_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3248_, v___x_3267_, v_pos_3266_);
lean_dec_ref_known(v___x_3267_, 1);
if (lean_obj_tag(v___x_3268_) == 0)
{
lean_object* v_pos_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
v_pos_3269_ = lean_ctor_get(v___x_3268_, 0);
lean_inc(v_pos_3269_);
lean_dec_ref_known(v___x_3268_, 2);
v___x_3270_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3271_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3270_, v_pos_3269_);
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_object* v_pos_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3289_; 
v_pos_3272_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3289_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3289_ == 0)
{
lean_object* v_unused_3290_; 
v_unused_3290_ = lean_ctor_get(v___x_3271_, 1);
lean_dec(v_unused_3290_);
v___x_3274_ = v___x_3271_;
v_isShared_3275_ = v_isSharedCheck_3289_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_pos_3272_);
lean_dec(v___x_3271_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3289_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v_byteArray_3276_; lean_object* v_start_3277_; lean_object* v_stop_3278_; lean_object* v_start_3279_; lean_object* v_stop_3280_; lean_object* v___x_3281_; 
v_byteArray_3276_ = lean_ctor_get(v___y_3264_, 0);
lean_inc_ref(v_byteArray_3276_);
v_start_3277_ = lean_ctor_get(v___y_3264_, 1);
lean_inc(v_start_3277_);
v_stop_3278_ = lean_ctor_get(v___y_3264_, 2);
lean_inc(v_stop_3278_);
lean_dec_ref(v___y_3264_);
v_start_3279_ = lean_ctor_get(v___y_3265_, 1);
lean_inc(v_start_3279_);
v_stop_3280_ = lean_ctor_get(v___y_3265_, 2);
lean_inc(v_stop_3280_);
lean_dec_ref(v___y_3265_);
v___x_3281_ = lean_apply_5(v_mk_3249_, v_byteArray_3276_, v_start_3277_, v_stop_3278_, v_start_3279_, v_stop_3280_);
if (lean_obj_tag(v___x_3281_) == 0)
{
lean_object* v___x_3282_; lean_object* v___x_3284_; 
v___x_3282_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3275_ == 0)
{
lean_ctor_set_tag(v___x_3274_, 1);
lean_ctor_set(v___x_3274_, 1, v___x_3282_);
v___x_3284_ = v___x_3274_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v_pos_3272_);
lean_ctor_set(v_reuseFailAlloc_3285_, 1, v___x_3282_);
v___x_3284_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
return v___x_3284_;
}
}
else
{
lean_object* v___x_3287_; 
if (v_isShared_3275_ == 0)
{
lean_ctor_set(v___x_3274_, 1, v___x_3281_);
v___x_3287_ = v___x_3274_;
goto v_reusejp_3286_;
}
else
{
lean_object* v_reuseFailAlloc_3288_; 
v_reuseFailAlloc_3288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3288_, 0, v_pos_3272_);
lean_ctor_set(v_reuseFailAlloc_3288_, 1, v___x_3281_);
v___x_3287_ = v_reuseFailAlloc_3288_;
goto v_reusejp_3286_;
}
v_reusejp_3286_:
{
return v___x_3287_;
}
}
}
}
else
{
lean_object* v_pos_3291_; lean_object* v_err_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3299_; 
lean_dec_ref(v___y_3265_);
lean_dec_ref(v___y_3264_);
lean_dec_ref(v_mk_3249_);
v_pos_3291_ = lean_ctor_get(v___x_3271_, 0);
v_err_3292_ = lean_ctor_get(v___x_3271_, 1);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3294_ = v___x_3271_;
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_err_3292_);
lean_inc(v_pos_3291_);
lean_dec(v___x_3271_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3297_; 
if (v_isShared_3295_ == 0)
{
v___x_3297_ = v___x_3294_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_pos_3291_);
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
}
else
{
lean_object* v_pos_3300_; lean_object* v_err_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3308_; 
lean_dec_ref(v___y_3265_);
lean_dec_ref(v___y_3264_);
lean_dec_ref(v_mk_3249_);
v_pos_3300_ = lean_ctor_get(v___x_3268_, 0);
v_err_3301_ = lean_ctor_get(v___x_3268_, 1);
v_isSharedCheck_3308_ = !lean_is_exclusive(v___x_3268_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3303_ = v___x_3268_;
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_err_3301_);
lean_inc(v_pos_3300_);
lean_dec(v___x_3268_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3306_; 
if (v_isShared_3304_ == 0)
{
v___x_3306_ = v___x_3303_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_pos_3300_);
lean_ctor_set(v_reuseFailAlloc_3307_, 1, v_err_3301_);
v___x_3306_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
return v___x_3306_;
}
}
}
}
v___jp_3309_:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; uint8_t v___x_3316_; 
lean_inc(v___y_3312_);
lean_inc_ref(v___y_3313_);
v___x_3314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3314_, 0, v___y_3313_);
lean_ctor_set(v___x_3314_, 1, v___y_3312_);
v___x_3315_ = lean_byte_array_size(v___y_3313_);
v___x_3316_ = lean_nat_dec_lt(v___y_3312_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_dec_ref(v___y_3313_);
lean_dec(v___y_3312_);
v___y_3264_ = v___y_3311_;
v___y_3265_ = v___y_3310_;
v_pos_3266_ = v___x_3314_;
goto v___jp_3263_;
}
else
{
uint8_t v___x_3317_; uint32_t v___x_3318_; uint32_t v___x_3319_; uint8_t v___x_3320_; 
v___x_3317_ = lean_byte_array_fget(v___y_3313_, v___y_3312_);
lean_dec(v___y_3312_);
lean_dec_ref(v___y_3313_);
v___x_3318_ = lean_uint8_to_uint32(v___x_3317_);
v___x_3319_ = 32;
v___x_3320_ = lean_uint32_dec_eq(v___x_3318_, v___x_3319_);
if (v___x_3320_ == 0)
{
uint32_t v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = 9;
v___x_3322_ = lean_uint32_dec_eq(v___x_3318_, v___x_3321_);
if (v___x_3322_ == 0)
{
v___y_3264_ = v___y_3311_;
v___y_3265_ = v___y_3310_;
v_pos_3266_ = v___x_3314_;
goto v___jp_3263_;
}
else
{
lean_dec_ref(v___y_3311_);
lean_dec_ref(v___y_3310_);
lean_dec_ref(v_mk_3249_);
v_pos_3260_ = v___x_3314_;
goto v___jp_3259_;
}
}
else
{
lean_dec_ref(v___y_3311_);
lean_dec_ref(v___y_3310_);
lean_dec_ref(v_mk_3249_);
v_pos_3260_ = v___x_3314_;
goto v___jp_3259_;
}
}
}
v___jp_3323_:
{
lean_object* v___x_3329_; uint8_t v___x_3330_; 
v___x_3329_ = lean_byte_array_size(v___y_3327_);
v___x_3330_ = lean_nat_dec_le(v___x_3329_, v___y_3328_);
if (v___x_3330_ == 0)
{
lean_dec(v___y_3324_);
v___y_3310_ = v___y_3326_;
v___y_3311_ = v___y_3325_;
v___y_3312_ = v___y_3328_;
v___y_3313_ = v___y_3327_;
goto v___jp_3309_;
}
else
{
uint8_t v___x_3331_; 
v___x_3331_ = lean_nat_dec_lt(v___y_3328_, v___y_3324_);
lean_dec(v___y_3324_);
if (v___x_3331_ == 0)
{
v___y_3310_ = v___y_3326_;
v___y_3311_ = v___y_3325_;
v___y_3312_ = v___y_3328_;
v___y_3313_ = v___y_3327_;
goto v___jp_3309_;
}
else
{
lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; 
lean_dec_ref(v___y_3326_);
lean_dec_ref(v___y_3325_);
lean_dec_ref(v_mk_3249_);
v___x_3332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3332_, 0, v___y_3327_);
lean_ctor_set(v___x_3332_, 1, v___y_3328_);
v___x_3333_ = lean_box(0);
v___x_3334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3334_, 0, v___x_3332_);
lean_ctor_set(v___x_3334_, 1, v___x_3333_);
return v___x_3334_;
}
}
}
v___jp_3335_:
{
uint8_t v___x_3343_; 
v___x_3343_ = lean_nat_dec_le(v___y_3340_, v___y_3342_);
if (v___x_3343_ == 0)
{
lean_dec(v___y_3342_);
v___y_3324_ = v___y_3336_;
v___y_3325_ = v___y_3339_;
v___y_3326_ = v___y_3338_;
v___y_3327_ = v___y_3341_;
v___y_3328_ = v___y_3340_;
goto v___jp_3323_;
}
else
{
lean_object* v___x_3344_; uint8_t v___x_3345_; 
v___x_3344_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3345_ = lean_nat_dec_lt(v___y_3342_, v___x_3344_);
if (v___x_3345_ == 0)
{
lean_dec(v___y_3342_);
v___y_3324_ = v___y_3336_;
v___y_3325_ = v___y_3339_;
v___y_3326_ = v___y_3338_;
v___y_3327_ = v___y_3341_;
v___y_3328_ = v___y_3340_;
goto v___jp_3323_;
}
else
{
size_t v___x_3346_; size_t v___x_3347_; size_t v___x_3348_; lean_object* v___x_3349_; 
v___x_3346_ = lean_usize_of_nat(v___y_3340_);
lean_dec(v___y_3340_);
v___x_3347_ = lean_usize_of_nat(v___y_3342_);
lean_dec(v___y_3342_);
lean_inc_ref(v___y_3337_);
v___x_3348_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3337_, v___y_3341_, v___x_3346_, v___x_3347_);
v___x_3349_ = lean_usize_to_nat(v___x_3348_);
v___y_3324_ = v___y_3336_;
v___y_3325_ = v___y_3339_;
v___y_3326_ = v___y_3338_;
v___y_3327_ = v___y_3341_;
v___y_3328_ = v___x_3349_;
goto v___jp_3323_;
}
}
}
v___jp_3350_:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v_stop_3359_; lean_object* v___x_3360_; uint8_t v___x_3361_; 
lean_inc_ref(v___y_3354_);
v___x_3357_ = l_ByteArray_toByteSlice(v___y_3354_, v_lower_3355_, v_upper_3356_);
v___x_3358_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3359_ = lean_nat_add(v___y_3353_, v___y_3351_);
v___x_3360_ = lean_byte_array_size(v___y_3354_);
v___x_3361_ = lean_nat_dec_le(v_stop_3359_, v___x_3360_);
if (v___x_3361_ == 0)
{
v___y_3336_ = v_stop_3359_;
v___y_3337_ = v___x_3358_;
v___y_3338_ = v___x_3357_;
v___y_3339_ = v___y_3352_;
v___y_3340_ = v___y_3353_;
v___y_3341_ = v___y_3354_;
v___y_3342_ = v___x_3360_;
goto v___jp_3335_;
}
else
{
lean_inc(v_stop_3359_);
v___y_3336_ = v_stop_3359_;
v___y_3337_ = v___x_3358_;
v___y_3338_ = v___x_3357_;
v___y_3339_ = v___y_3352_;
v___y_3340_ = v___y_3353_;
v___y_3341_ = v___y_3354_;
v___y_3342_ = v_stop_3359_;
goto v___jp_3335_;
}
}
v___jp_3362_:
{
uint8_t v___x_3369_; 
v___x_3369_ = lean_nat_dec_le(v___y_3366_, v___y_3365_);
if (v___x_3369_ == 0)
{
v___y_3351_ = v___y_3363_;
v___y_3352_ = v___y_3364_;
v___y_3353_ = v___y_3366_;
v___y_3354_ = v___y_3367_;
v_lower_3355_ = v___y_3368_;
v_upper_3356_ = v___y_3365_;
goto v___jp_3350_;
}
else
{
lean_dec(v___y_3365_);
lean_inc(v___y_3366_);
v___y_3351_ = v___y_3363_;
v___y_3352_ = v___y_3364_;
v___y_3353_ = v___y_3366_;
v___y_3354_ = v___y_3367_;
v_lower_3355_ = v___y_3368_;
v_upper_3356_ = v___y_3366_;
goto v___jp_3350_;
}
}
v___jp_3370_:
{
lean_object* v___x_3376_; lean_object* v___x_3377_; uint8_t v___x_3378_; 
v___x_3376_ = lean_unsigned_to_nat(0u);
v___x_3377_ = lean_byte_array_size(v___y_3375_);
v___x_3378_ = lean_nat_dec_le(v___y_3372_, v___x_3376_);
if (v___x_3378_ == 0)
{
v___y_3363_ = v___y_3371_;
v___y_3364_ = v___y_3373_;
v___y_3365_ = v___x_3377_;
v___y_3366_ = v___y_3374_;
v___y_3367_ = v___y_3375_;
v___y_3368_ = v___y_3372_;
goto v___jp_3362_;
}
else
{
lean_dec(v___y_3372_);
v___y_3363_ = v___y_3371_;
v___y_3364_ = v___y_3373_;
v___y_3365_ = v___x_3377_;
v___y_3366_ = v___y_3374_;
v___y_3367_ = v___y_3375_;
v___y_3368_ = v___x_3376_;
goto v___jp_3362_;
}
}
v___jp_3379_:
{
lean_object* v___x_3386_; uint8_t v___x_3387_; 
v___x_3386_ = lean_byte_array_size(v___y_3384_);
v___x_3387_ = lean_nat_dec_le(v___x_3386_, v___y_3385_);
if (v___x_3387_ == 0)
{
lean_dec(v___y_3383_);
v___y_3371_ = v___y_3380_;
v___y_3372_ = v___y_3381_;
v___y_3373_ = v___y_3382_;
v___y_3374_ = v___y_3385_;
v___y_3375_ = v___y_3384_;
goto v___jp_3370_;
}
else
{
uint8_t v___x_3388_; 
v___x_3388_ = lean_nat_dec_lt(v___y_3385_, v___y_3383_);
lean_dec(v___y_3383_);
if (v___x_3388_ == 0)
{
v___y_3371_ = v___y_3380_;
v___y_3372_ = v___y_3381_;
v___y_3373_ = v___y_3382_;
v___y_3374_ = v___y_3385_;
v___y_3375_ = v___y_3384_;
goto v___jp_3370_;
}
else
{
lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; 
lean_dec_ref(v___y_3382_);
lean_dec(v___y_3381_);
lean_dec_ref(v_mk_3249_);
v___x_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___y_3384_);
lean_ctor_set(v___x_3389_, 1, v___y_3385_);
v___x_3390_ = lean_box(0);
v___x_3391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3391_, 0, v___x_3389_);
lean_ctor_set(v___x_3391_, 1, v___x_3390_);
return v___x_3391_;
}
}
}
v___jp_3392_:
{
uint8_t v___x_3400_; 
v___x_3400_ = lean_nat_dec_le(v___y_3395_, v___y_3399_);
if (v___x_3400_ == 0)
{
lean_dec(v___y_3399_);
lean_inc(v___y_3395_);
v___y_3380_ = v___y_3393_;
v___y_3381_ = v___y_3395_;
v___y_3382_ = v___y_3394_;
v___y_3383_ = v___y_3398_;
v___y_3384_ = v___y_3397_;
v___y_3385_ = v___y_3395_;
goto v___jp_3379_;
}
else
{
lean_object* v___x_3401_; uint8_t v___x_3402_; 
v___x_3401_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3402_ = lean_nat_dec_lt(v___y_3399_, v___x_3401_);
if (v___x_3402_ == 0)
{
lean_dec(v___y_3399_);
lean_inc(v___y_3395_);
v___y_3380_ = v___y_3393_;
v___y_3381_ = v___y_3395_;
v___y_3382_ = v___y_3394_;
v___y_3383_ = v___y_3398_;
v___y_3384_ = v___y_3397_;
v___y_3385_ = v___y_3395_;
goto v___jp_3379_;
}
else
{
size_t v___x_3403_; size_t v___x_3404_; size_t v___x_3405_; lean_object* v___x_3406_; 
v___x_3403_ = lean_usize_of_nat(v___y_3395_);
v___x_3404_ = lean_usize_of_nat(v___y_3399_);
lean_dec(v___y_3399_);
lean_inc_ref(v___y_3396_);
v___x_3405_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3396_, v___y_3397_, v___x_3403_, v___x_3404_);
v___x_3406_ = lean_usize_to_nat(v___x_3405_);
v___y_3380_ = v___y_3393_;
v___y_3381_ = v___y_3395_;
v___y_3382_ = v___y_3394_;
v___y_3383_ = v___y_3398_;
v___y_3384_ = v___y_3397_;
v___y_3385_ = v___x_3406_;
goto v___jp_3379_;
}
}
}
v___jp_3407_:
{
lean_object* v___x_3413_; lean_object* v_stop_3414_; lean_object* v___x_3415_; uint8_t v___x_3416_; 
v___x_3413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3414_ = lean_nat_add(v_idx_3412_, v___y_3410_);
v___x_3415_ = lean_byte_array_size(v_array_3411_);
v___x_3416_ = lean_nat_dec_le(v_stop_3414_, v___x_3415_);
if (v___x_3416_ == 0)
{
v___y_3393_ = v___y_3408_;
v___y_3394_ = v___y_3409_;
v___y_3395_ = v_idx_3412_;
v___y_3396_ = v___x_3413_;
v___y_3397_ = v_array_3411_;
v___y_3398_ = v_stop_3414_;
v___y_3399_ = v___x_3415_;
goto v___jp_3392_;
}
else
{
lean_inc(v_stop_3414_);
v___y_3393_ = v___y_3408_;
v___y_3394_ = v___y_3409_;
v___y_3395_ = v_idx_3412_;
v___y_3396_ = v___x_3413_;
v___y_3397_ = v_array_3411_;
v___y_3398_ = v_stop_3414_;
v___y_3399_ = v_stop_3414_;
goto v___jp_3392_;
}
}
v___jp_3417_:
{
uint8_t v___x_3424_; 
v___x_3424_ = lean_nat_dec_lt(v___y_3419_, v___y_3420_);
lean_dec(v___y_3420_);
if (v___x_3424_ == 0)
{
v___y_3408_ = v___y_3418_;
v___y_3409_ = v___y_3421_;
v___y_3410_ = v___y_3423_;
v_array_3411_ = v___y_3422_;
v_idx_3412_ = v___y_3419_;
goto v___jp_3407_;
}
else
{
lean_object* v___x_3425_; uint8_t v___x_3426_; uint32_t v___x_3427_; uint32_t v___x_3428_; uint8_t v___x_3429_; 
lean_inc(v___y_3419_);
lean_inc_ref(v___y_3422_);
v___x_3425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3425_, 0, v___y_3422_);
lean_ctor_set(v___x_3425_, 1, v___y_3419_);
v___x_3426_ = lean_byte_array_fget(v___y_3422_, v___y_3419_);
v___x_3427_ = lean_uint8_to_uint32(v___x_3426_);
v___x_3428_ = 32;
v___x_3429_ = lean_uint32_dec_eq(v___x_3427_, v___x_3428_);
if (v___x_3429_ == 0)
{
uint32_t v___x_3430_; uint8_t v___x_3431_; 
v___x_3430_ = 9;
v___x_3431_ = lean_uint32_dec_eq(v___x_3427_, v___x_3430_);
if (v___x_3431_ == 0)
{
lean_dec_ref_known(v___x_3425_, 2);
v___y_3408_ = v___y_3418_;
v___y_3409_ = v___y_3421_;
v___y_3410_ = v___y_3423_;
v_array_3411_ = v___y_3422_;
v_idx_3412_ = v___y_3419_;
goto v___jp_3407_;
}
else
{
lean_dec_ref(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec(v___y_3419_);
lean_dec_ref(v_mk_3249_);
v_pos_3256_ = v___x_3425_;
goto v___jp_3255_;
}
}
else
{
lean_dec_ref(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec(v___y_3419_);
lean_dec_ref(v_mk_3249_);
v_pos_3256_ = v___x_3425_;
goto v___jp_3255_;
}
}
}
v___jp_3432_:
{
uint8_t v___x_3440_; 
v___x_3440_ = lean_nat_dec_le(v___y_3434_, v___y_3439_);
if (v___x_3440_ == 0)
{
lean_dec(v___y_3435_);
v___y_3418_ = v___y_3433_;
v___y_3419_ = v___y_3439_;
v___y_3420_ = v___y_3434_;
v___y_3421_ = v___y_3436_;
v___y_3422_ = v___y_3437_;
v___y_3423_ = v___y_3438_;
goto v___jp_3417_;
}
else
{
uint8_t v___x_3441_; 
v___x_3441_ = lean_nat_dec_lt(v___y_3439_, v___y_3435_);
lean_dec(v___y_3435_);
if (v___x_3441_ == 0)
{
v___y_3418_ = v___y_3433_;
v___y_3419_ = v___y_3439_;
v___y_3420_ = v___y_3434_;
v___y_3421_ = v___y_3436_;
v___y_3422_ = v___y_3437_;
v___y_3423_ = v___y_3438_;
goto v___jp_3417_;
}
else
{
lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; 
lean_dec_ref(v___y_3436_);
lean_dec(v___y_3434_);
lean_dec_ref(v_mk_3249_);
v___x_3442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3442_, 0, v___y_3437_);
lean_ctor_set(v___x_3442_, 1, v___y_3439_);
v___x_3443_ = lean_box(0);
v___x_3444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3444_, 0, v___x_3442_);
lean_ctor_set(v___x_3444_, 1, v___x_3443_);
return v___x_3444_;
}
}
}
v___jp_3445_:
{
uint8_t v___x_3455_; 
v___x_3455_ = lean_nat_dec_le(v___y_3452_, v___y_3454_);
if (v___x_3455_ == 0)
{
lean_dec(v___y_3454_);
v___y_3433_ = v___y_3446_;
v___y_3434_ = v___y_3447_;
v___y_3435_ = v___y_3449_;
v___y_3436_ = v___y_3448_;
v___y_3437_ = v___y_3450_;
v___y_3438_ = v___y_3453_;
v___y_3439_ = v___y_3452_;
goto v___jp_3432_;
}
else
{
lean_object* v___x_3456_; uint8_t v___x_3457_; 
v___x_3456_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3457_ = lean_nat_dec_lt(v___y_3454_, v___x_3456_);
if (v___x_3457_ == 0)
{
lean_dec(v___y_3454_);
v___y_3433_ = v___y_3446_;
v___y_3434_ = v___y_3447_;
v___y_3435_ = v___y_3449_;
v___y_3436_ = v___y_3448_;
v___y_3437_ = v___y_3450_;
v___y_3438_ = v___y_3453_;
v___y_3439_ = v___y_3452_;
goto v___jp_3432_;
}
else
{
size_t v___x_3458_; size_t v___x_3459_; size_t v___x_3460_; lean_object* v___x_3461_; 
v___x_3458_ = lean_usize_of_nat(v___y_3452_);
lean_dec(v___y_3452_);
v___x_3459_ = lean_usize_of_nat(v___y_3454_);
lean_dec(v___y_3454_);
lean_inc_ref(v___y_3451_);
v___x_3460_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3451_, v___y_3450_, v___x_3458_, v___x_3459_);
v___x_3461_ = lean_usize_to_nat(v___x_3460_);
v___y_3433_ = v___y_3446_;
v___y_3434_ = v___y_3447_;
v___y_3435_ = v___y_3449_;
v___y_3436_ = v___y_3448_;
v___y_3437_ = v___y_3450_;
v___y_3438_ = v___y_3453_;
v___y_3439_ = v___x_3461_;
goto v___jp_3432_;
}
}
}
v___jp_3462_:
{
lean_object* v___x_3469_; uint8_t v___x_3470_; 
v___x_3469_ = lean_byte_array_size(v_array_3467_);
v___x_3470_ = lean_nat_dec_lt(v_idx_3468_, v___x_3469_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___x_3472_; 
lean_dec(v_idx_3468_);
lean_dec_ref(v_array_3467_);
lean_dec_ref(v___y_3464_);
lean_dec_ref(v_mk_3249_);
v___x_3471_ = lean_box(0);
v___x_3472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3472_, 0, v___y_3466_);
lean_ctor_set(v___x_3472_, 1, v___x_3471_);
return v___x_3472_;
}
else
{
uint8_t v___x_3473_; uint8_t v_got_3474_; uint8_t v___x_3475_; 
v___x_3473_ = 58;
v_got_3474_ = lean_byte_array_fget(v_array_3467_, v_idx_3468_);
v___x_3475_ = lean_uint8_dec_eq(v_got_3474_, v___x_3473_);
if (v___x_3475_ == 0)
{
lean_object* v___x_3476_; lean_object* v___x_3477_; 
lean_dec(v_idx_3468_);
lean_dec_ref(v_array_3467_);
lean_dec_ref(v___y_3464_);
lean_dec_ref(v_mk_3249_);
v___x_3476_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3477_, 0, v___y_3466_);
lean_ctor_set(v___x_3477_, 1, v___x_3476_);
return v___x_3477_;
}
else
{
lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v_stop_3481_; uint8_t v___x_3482_; 
lean_dec_ref(v___y_3466_);
v___x_3478_ = lean_unsigned_to_nat(1u);
v___x_3479_ = lean_nat_add(v_idx_3468_, v___x_3478_);
lean_dec(v_idx_3468_);
v___x_3480_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3481_ = lean_nat_add(v___x_3479_, v___y_3463_);
v___x_3482_ = lean_nat_dec_le(v_stop_3481_, v___x_3469_);
if (v___x_3482_ == 0)
{
v___y_3446_ = v___y_3463_;
v___y_3447_ = v___x_3469_;
v___y_3448_ = v___y_3464_;
v___y_3449_ = v_stop_3481_;
v___y_3450_ = v_array_3467_;
v___y_3451_ = v___x_3480_;
v___y_3452_ = v___x_3479_;
v___y_3453_ = v___y_3465_;
v___y_3454_ = v___x_3469_;
goto v___jp_3445_;
}
else
{
lean_inc(v_stop_3481_);
v___y_3446_ = v___y_3463_;
v___y_3447_ = v___x_3469_;
v___y_3448_ = v___y_3464_;
v___y_3449_ = v_stop_3481_;
v___y_3450_ = v_array_3467_;
v___y_3451_ = v___x_3480_;
v___y_3452_ = v___x_3479_;
v___y_3453_ = v___y_3465_;
v___y_3454_ = v_stop_3481_;
goto v___jp_3445_;
}
}
}
}
v___jp_3483_:
{
uint32_t v___x_3491_; uint8_t v___x_3492_; 
v___x_3491_ = 97;
v___x_3492_ = lean_uint32_dec_le(v___x_3491_, v___y_3489_);
if (v___x_3492_ == 0)
{
v___y_3463_ = v___y_3484_;
v___y_3464_ = v___y_3486_;
v___y_3465_ = v___y_3490_;
v___y_3466_ = v___y_3488_;
v_array_3467_ = v___y_3485_;
v_idx_3468_ = v___y_3487_;
goto v___jp_3462_;
}
else
{
uint32_t v___x_3493_; uint8_t v___x_3494_; 
v___x_3493_ = 122;
v___x_3494_ = lean_uint32_dec_le(v___y_3489_, v___x_3493_);
if (v___x_3494_ == 0)
{
v___y_3463_ = v___y_3484_;
v___y_3464_ = v___y_3486_;
v___y_3465_ = v___y_3490_;
v___y_3466_ = v___y_3488_;
v_array_3467_ = v___y_3485_;
v_idx_3468_ = v___y_3487_;
goto v___jp_3462_;
}
else
{
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3488_;
goto v___jp_3251_;
}
}
}
v___jp_3495_:
{
uint32_t v___x_3503_; uint8_t v___x_3504_; 
v___x_3503_ = 65;
v___x_3504_ = lean_uint32_dec_le(v___x_3503_, v___y_3501_);
if (v___x_3504_ == 0)
{
v___y_3484_ = v___y_3496_;
v___y_3485_ = v___y_3497_;
v___y_3486_ = v___y_3498_;
v___y_3487_ = v___y_3499_;
v___y_3488_ = v___y_3500_;
v___y_3489_ = v___y_3501_;
v___y_3490_ = v___y_3502_;
goto v___jp_3483_;
}
else
{
uint32_t v___x_3505_; uint8_t v___x_3506_; 
v___x_3505_ = 90;
v___x_3506_ = lean_uint32_dec_le(v___y_3501_, v___x_3505_);
if (v___x_3506_ == 0)
{
v___y_3484_ = v___y_3496_;
v___y_3485_ = v___y_3497_;
v___y_3486_ = v___y_3498_;
v___y_3487_ = v___y_3499_;
v___y_3488_ = v___y_3500_;
v___y_3489_ = v___y_3501_;
v___y_3490_ = v___y_3502_;
goto v___jp_3483_;
}
else
{
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec_ref(v___y_3497_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3500_;
goto v___jp_3251_;
}
}
}
v___jp_3507_:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; uint8_t v___x_3518_; 
lean_inc_ref(v___y_3510_);
v___x_3516_ = l_ByteArray_toByteSlice(v___y_3510_, v_lower_3514_, v_upper_3515_);
v___x_3517_ = l_ByteSlice_size(v___x_3516_);
v___x_3518_ = lean_nat_dec_eq(v___x_3517_, v___y_3508_);
lean_dec(v___x_3517_);
if (v___x_3518_ == 0)
{
v___y_3463_ = v___y_3509_;
v___y_3464_ = v___x_3516_;
v___y_3465_ = v___y_3513_;
v___y_3466_ = v___y_3512_;
v_array_3467_ = v___y_3510_;
v_idx_3468_ = v___y_3511_;
goto v___jp_3462_;
}
else
{
lean_object* v___x_3519_; uint8_t v___x_3520_; 
v___x_3519_ = lean_byte_array_size(v___y_3510_);
v___x_3520_ = lean_nat_dec_lt(v___y_3511_, v___x_3519_);
if (v___x_3520_ == 0)
{
v___y_3463_ = v___y_3509_;
v___y_3464_ = v___x_3516_;
v___y_3465_ = v___y_3513_;
v___y_3466_ = v___y_3512_;
v_array_3467_ = v___y_3510_;
v_idx_3468_ = v___y_3511_;
goto v___jp_3462_;
}
else
{
uint8_t v___x_3521_; uint32_t v___x_3522_; uint32_t v___x_3523_; uint8_t v___x_3524_; 
v___x_3521_ = lean_byte_array_fget(v___y_3510_, v___y_3511_);
v___x_3522_ = lean_uint8_to_uint32(v___x_3521_);
v___x_3523_ = 33;
v___x_3524_ = lean_uint32_dec_eq(v___x_3522_, v___x_3523_);
if (v___x_3524_ == 0)
{
uint32_t v___x_3525_; uint8_t v___x_3526_; 
v___x_3525_ = 35;
v___x_3526_ = lean_uint32_dec_eq(v___x_3522_, v___x_3525_);
if (v___x_3526_ == 0)
{
uint32_t v___x_3527_; uint8_t v___x_3528_; 
v___x_3527_ = 36;
v___x_3528_ = lean_uint32_dec_eq(v___x_3522_, v___x_3527_);
if (v___x_3528_ == 0)
{
uint32_t v___x_3529_; uint8_t v___x_3530_; 
v___x_3529_ = 37;
v___x_3530_ = lean_uint32_dec_eq(v___x_3522_, v___x_3529_);
if (v___x_3530_ == 0)
{
uint32_t v___x_3531_; uint8_t v___x_3532_; 
v___x_3531_ = 38;
v___x_3532_ = lean_uint32_dec_eq(v___x_3522_, v___x_3531_);
if (v___x_3532_ == 0)
{
uint32_t v___x_3533_; uint8_t v___x_3534_; 
v___x_3533_ = 39;
v___x_3534_ = lean_uint32_dec_eq(v___x_3522_, v___x_3533_);
if (v___x_3534_ == 0)
{
uint32_t v___x_3535_; uint8_t v___x_3536_; 
v___x_3535_ = 42;
v___x_3536_ = lean_uint32_dec_eq(v___x_3522_, v___x_3535_);
if (v___x_3536_ == 0)
{
uint32_t v___x_3537_; uint8_t v___x_3538_; 
v___x_3537_ = 43;
v___x_3538_ = lean_uint32_dec_eq(v___x_3522_, v___x_3537_);
if (v___x_3538_ == 0)
{
uint32_t v___x_3539_; uint8_t v___x_3540_; 
v___x_3539_ = 45;
v___x_3540_ = lean_uint32_dec_eq(v___x_3522_, v___x_3539_);
if (v___x_3540_ == 0)
{
uint32_t v___x_3541_; uint8_t v___x_3542_; 
v___x_3541_ = 46;
v___x_3542_ = lean_uint32_dec_eq(v___x_3522_, v___x_3541_);
if (v___x_3542_ == 0)
{
uint32_t v___x_3543_; uint8_t v___x_3544_; 
v___x_3543_ = 94;
v___x_3544_ = lean_uint32_dec_eq(v___x_3522_, v___x_3543_);
if (v___x_3544_ == 0)
{
uint32_t v___x_3545_; uint8_t v___x_3546_; 
v___x_3545_ = 95;
v___x_3546_ = lean_uint32_dec_eq(v___x_3522_, v___x_3545_);
if (v___x_3546_ == 0)
{
uint32_t v___x_3547_; uint8_t v___x_3548_; 
v___x_3547_ = 96;
v___x_3548_ = lean_uint32_dec_eq(v___x_3522_, v___x_3547_);
if (v___x_3548_ == 0)
{
uint32_t v___x_3549_; uint8_t v___x_3550_; 
v___x_3549_ = 124;
v___x_3550_ = lean_uint32_dec_eq(v___x_3522_, v___x_3549_);
if (v___x_3550_ == 0)
{
uint32_t v___x_3551_; uint8_t v___x_3552_; 
v___x_3551_ = 126;
v___x_3552_ = lean_uint32_dec_eq(v___x_3522_, v___x_3551_);
if (v___x_3552_ == 0)
{
uint32_t v___x_3553_; uint8_t v___x_3554_; 
v___x_3553_ = 48;
v___x_3554_ = lean_uint32_dec_le(v___x_3553_, v___x_3522_);
if (v___x_3554_ == 0)
{
v___y_3496_ = v___y_3509_;
v___y_3497_ = v___y_3510_;
v___y_3498_ = v___x_3516_;
v___y_3499_ = v___y_3511_;
v___y_3500_ = v___y_3512_;
v___y_3501_ = v___x_3522_;
v___y_3502_ = v___y_3513_;
goto v___jp_3495_;
}
else
{
uint32_t v___x_3555_; uint8_t v___x_3556_; 
v___x_3555_ = 57;
v___x_3556_ = lean_uint32_dec_le(v___x_3522_, v___x_3555_);
if (v___x_3556_ == 0)
{
v___y_3496_ = v___y_3509_;
v___y_3497_ = v___y_3510_;
v___y_3498_ = v___x_3516_;
v___y_3499_ = v___y_3511_;
v___y_3500_ = v___y_3512_;
v___y_3501_ = v___x_3522_;
v___y_3502_ = v___y_3513_;
goto v___jp_3495_;
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
else
{
lean_dec_ref(v___x_3516_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_mk_3249_);
v_pos_3252_ = v___y_3512_;
goto v___jp_3251_;
}
}
}
}
v___jp_3557_:
{
uint8_t v___x_3566_; 
v___x_3566_ = lean_nat_dec_le(v___y_3561_, v___y_3562_);
if (v___x_3566_ == 0)
{
v___y_3508_ = v___y_3559_;
v___y_3509_ = v___y_3558_;
v___y_3510_ = v___y_3560_;
v___y_3511_ = v___y_3561_;
v___y_3512_ = v___y_3563_;
v___y_3513_ = v___y_3564_;
v_lower_3514_ = v___y_3565_;
v_upper_3515_ = v___y_3562_;
goto v___jp_3507_;
}
else
{
lean_dec(v___y_3562_);
lean_inc(v___y_3561_);
v___y_3508_ = v___y_3559_;
v___y_3509_ = v___y_3558_;
v___y_3510_ = v___y_3560_;
v___y_3511_ = v___y_3561_;
v___y_3512_ = v___y_3563_;
v___y_3513_ = v___y_3564_;
v_lower_3514_ = v___y_3565_;
v_upper_3515_ = v___y_3561_;
goto v___jp_3507_;
}
}
v___jp_3567_:
{
uint8_t v___x_3575_; 
v___x_3575_ = lean_nat_dec_eq(v___y_3572_, v___y_3574_);
if (v___x_3575_ == 0)
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; uint8_t v___x_3579_; 
lean_dec_ref(v___y_3571_);
lean_inc(v___y_3572_);
lean_inc_ref(v___y_3570_);
v___x_3576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3576_, 0, v___y_3570_);
lean_ctor_set(v___x_3576_, 1, v___y_3572_);
v___x_3577_ = lean_unsigned_to_nat(0u);
v___x_3578_ = lean_byte_array_size(v___y_3570_);
v___x_3579_ = lean_nat_dec_le(v___y_3574_, v___x_3577_);
if (v___x_3579_ == 0)
{
v___y_3558_ = v___y_3568_;
v___y_3559_ = v___y_3569_;
v___y_3560_ = v___y_3570_;
v___y_3561_ = v___y_3572_;
v___y_3562_ = v___x_3578_;
v___y_3563_ = v___x_3576_;
v___y_3564_ = v___y_3573_;
v___y_3565_ = v___y_3574_;
goto v___jp_3557_;
}
else
{
lean_dec(v___y_3574_);
v___y_3558_ = v___y_3568_;
v___y_3559_ = v___y_3569_;
v___y_3560_ = v___y_3570_;
v___y_3561_ = v___y_3572_;
v___y_3562_ = v___x_3578_;
v___y_3563_ = v___x_3576_;
v___y_3564_ = v___y_3573_;
v___y_3565_ = v___x_3577_;
goto v___jp_3557_;
}
}
else
{
lean_object* v___x_3580_; lean_object* v___x_3581_; 
lean_dec(v___y_3574_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3570_);
lean_dec_ref(v_mk_3249_);
v___x_3580_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3581_, 0, v___y_3571_);
lean_ctor_set(v___x_3581_, 1, v___x_3580_);
return v___x_3581_;
}
}
v___jp_3582_:
{
lean_object* v___x_3591_; uint8_t v___x_3592_; 
v___x_3591_ = lean_byte_array_size(v___y_3585_);
v___x_3592_ = lean_nat_dec_le(v___x_3591_, v___y_3590_);
if (v___x_3592_ == 0)
{
lean_dec(v___y_3587_);
v___y_3568_ = v___y_3584_;
v___y_3569_ = v___y_3583_;
v___y_3570_ = v___y_3585_;
v___y_3571_ = v___y_3586_;
v___y_3572_ = v___y_3590_;
v___y_3573_ = v___y_3589_;
v___y_3574_ = v___y_3588_;
goto v___jp_3567_;
}
else
{
uint8_t v___x_3593_; 
v___x_3593_ = lean_nat_dec_lt(v___y_3590_, v___y_3587_);
lean_dec(v___y_3587_);
if (v___x_3593_ == 0)
{
v___y_3568_ = v___y_3584_;
v___y_3569_ = v___y_3583_;
v___y_3570_ = v___y_3585_;
v___y_3571_ = v___y_3586_;
v___y_3572_ = v___y_3590_;
v___y_3573_ = v___y_3589_;
v___y_3574_ = v___y_3588_;
goto v___jp_3567_;
}
else
{
lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3586_);
lean_dec_ref(v_mk_3249_);
v___x_3594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3594_, 0, v___y_3585_);
lean_ctor_set(v___x_3594_, 1, v___y_3590_);
v___x_3595_ = lean_box(0);
v___x_3596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3594_);
lean_ctor_set(v___x_3596_, 1, v___x_3595_);
return v___x_3596_;
}
}
}
v___jp_3597_:
{
uint8_t v___x_3607_; 
v___x_3607_ = lean_nat_dec_le(v___y_3605_, v___y_3606_);
if (v___x_3607_ == 0)
{
lean_dec(v___y_3606_);
lean_inc(v___y_3605_);
v___y_3583_ = v___y_3599_;
v___y_3584_ = v___y_3598_;
v___y_3585_ = v___y_3600_;
v___y_3586_ = v___y_3601_;
v___y_3587_ = v___y_3602_;
v___y_3588_ = v___y_3605_;
v___y_3589_ = v___y_3604_;
v___y_3590_ = v___y_3605_;
goto v___jp_3582_;
}
else
{
lean_object* v___x_3608_; uint8_t v___x_3609_; 
v___x_3608_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3609_ = lean_nat_dec_lt(v___y_3606_, v___x_3608_);
if (v___x_3609_ == 0)
{
lean_dec(v___y_3606_);
lean_inc(v___y_3605_);
v___y_3583_ = v___y_3599_;
v___y_3584_ = v___y_3598_;
v___y_3585_ = v___y_3600_;
v___y_3586_ = v___y_3601_;
v___y_3587_ = v___y_3602_;
v___y_3588_ = v___y_3605_;
v___y_3589_ = v___y_3604_;
v___y_3590_ = v___y_3605_;
goto v___jp_3582_;
}
else
{
size_t v___x_3610_; size_t v___x_3611_; size_t v___x_3612_; lean_object* v___x_3613_; 
v___x_3610_ = lean_usize_of_nat(v___y_3605_);
v___x_3611_ = lean_usize_of_nat(v___y_3606_);
lean_dec(v___y_3606_);
lean_inc_ref(v___y_3603_);
v___x_3612_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3603_, v___y_3600_, v___x_3610_, v___x_3611_);
v___x_3613_ = lean_usize_to_nat(v___x_3612_);
v___y_3583_ = v___y_3599_;
v___y_3584_ = v___y_3598_;
v___y_3585_ = v___y_3600_;
v___y_3586_ = v___y_3601_;
v___y_3587_ = v___y_3602_;
v___y_3588_ = v___y_3605_;
v___y_3589_ = v___y_3604_;
v___y_3590_ = v___x_3613_;
goto v___jp_3582_;
}
}
}
v___jp_3614_:
{
lean_object* v_maxHeaderNameLength_3616_; lean_object* v_maxHeaderValueLength_3617_; lean_object* v_maxSpaceSequence_3618_; lean_object* v_array_3619_; lean_object* v_idx_3620_; lean_object* v___x_3621_; lean_object* v_stop_3622_; lean_object* v___x_3623_; uint8_t v___x_3624_; 
v_maxHeaderNameLength_3616_ = lean_ctor_get(v_limits_3248_, 8);
v_maxHeaderValueLength_3617_ = lean_ctor_get(v_limits_3248_, 9);
v_maxSpaceSequence_3618_ = lean_ctor_get(v_limits_3248_, 10);
v_array_3619_ = lean_ctor_get(v_pos_3615_, 0);
lean_inc_ref(v_array_3619_);
v_idx_3620_ = lean_ctor_get(v_pos_3615_, 1);
lean_inc(v_idx_3620_);
v___x_3621_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3622_ = lean_nat_add(v_idx_3620_, v_maxHeaderNameLength_3616_);
v___x_3623_ = lean_byte_array_size(v_array_3619_);
v___x_3624_ = lean_nat_dec_le(v_stop_3622_, v___x_3623_);
if (v___x_3624_ == 0)
{
v___y_3598_ = v_maxSpaceSequence_3618_;
v___y_3599_ = v_maxHeaderNameLength_3616_;
v___y_3600_ = v_array_3619_;
v___y_3601_ = v_pos_3615_;
v___y_3602_ = v_stop_3622_;
v___y_3603_ = v___x_3621_;
v___y_3604_ = v_maxHeaderValueLength_3617_;
v___y_3605_ = v_idx_3620_;
v___y_3606_ = v___x_3623_;
goto v___jp_3597_;
}
else
{
lean_inc(v_stop_3622_);
v___y_3598_ = v_maxSpaceSequence_3618_;
v___y_3599_ = v_maxHeaderNameLength_3616_;
v___y_3600_ = v_array_3619_;
v___y_3601_ = v_pos_3615_;
v___y_3602_ = v_stop_3622_;
v___y_3603_ = v___x_3621_;
v___y_3604_ = v_maxHeaderValueLength_3617_;
v___y_3605_ = v_idx_3620_;
v___y_3606_ = v_stop_3622_;
goto v___jp_3597_;
}
}
v___jp_3625_:
{
lean_object* v___x_3627_; lean_object* v___x_3628_; 
v___x_3627_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3628_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3627_, v_pos_3626_);
if (lean_obj_tag(v___x_3628_) == 0)
{
lean_object* v_pos_3629_; lean_object* v___x_3631_; uint8_t v_isShared_3632_; uint8_t v_isSharedCheck_3637_; 
v_pos_3629_ = lean_ctor_get(v___x_3628_, 0);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___x_3628_);
if (v_isSharedCheck_3637_ == 0)
{
lean_object* v_unused_3638_; 
v_unused_3638_ = lean_ctor_get(v___x_3628_, 1);
lean_dec(v_unused_3638_);
v___x_3631_ = v___x_3628_;
v_isShared_3632_ = v_isSharedCheck_3637_;
goto v_resetjp_3630_;
}
else
{
lean_inc(v_pos_3629_);
lean_dec(v___x_3628_);
v___x_3631_ = lean_box(0);
v_isShared_3632_ = v_isSharedCheck_3637_;
goto v_resetjp_3630_;
}
v_resetjp_3630_:
{
lean_object* v___x_3633_; lean_object* v___x_3635_; 
v___x_3633_ = lean_box(0);
if (v_isShared_3632_ == 0)
{
lean_ctor_set(v___x_3631_, 1, v___x_3633_);
v___x_3635_ = v___x_3631_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v_pos_3629_);
lean_ctor_set(v_reuseFailAlloc_3636_, 1, v___x_3633_);
v___x_3635_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
return v___x_3635_;
}
}
}
else
{
lean_object* v_pos_3639_; lean_object* v_err_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3647_; 
v_pos_3639_ = lean_ctor_get(v___x_3628_, 0);
v_err_3640_ = lean_ctor_get(v___x_3628_, 1);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3628_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3642_ = v___x_3628_;
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_err_3640_);
lean_inc(v_pos_3639_);
lean_dec(v___x_3628_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3647_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3645_; 
if (v_isShared_3643_ == 0)
{
v___x_3645_ = v___x_3642_;
goto v_reusejp_3644_;
}
else
{
lean_object* v_reuseFailAlloc_3646_; 
v_reuseFailAlloc_3646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3646_, 0, v_pos_3639_);
lean_ctor_set(v_reuseFailAlloc_3646_, 1, v_err_3640_);
v___x_3645_ = v_reuseFailAlloc_3646_;
goto v_reusejp_3644_;
}
v_reusejp_3644_:
{
return v___x_3645_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object* v_00_u03b2_3657_, lean_object* v_limits_3658_, lean_object* v_mk_3659_, lean_object* v_a_3660_){
_start:
{
lean_object* v_res_3661_; 
v_res_3661_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(v_00_u03b2_3657_, v_limits_3658_, v_mk_3659_, v_a_3660_);
lean_dec_ref(v_limits_3658_);
return v_res_3661_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object* v_a_3662_, size_t v_i_3663_, size_t v_stop_3664_){
_start:
{
uint8_t v___x_3669_; 
v___x_3669_ = lean_usize_dec_lt(v_i_3663_, v_stop_3664_);
if (v___x_3669_ == 0)
{
return v_i_3663_;
}
else
{
uint8_t v___x_3670_; uint32_t v___x_3671_; uint32_t v___x_3672_; uint8_t v___x_3673_; 
v___x_3670_ = lean_byte_array_uget(v_a_3662_, v_i_3663_);
v___x_3671_ = lean_uint8_to_uint32(v___x_3670_);
v___x_3672_ = 32;
v___x_3673_ = lean_uint32_dec_eq(v___x_3671_, v___x_3672_);
if (v___x_3673_ == 0)
{
uint32_t v___x_3674_; uint8_t v___x_3675_; 
v___x_3674_ = 9;
v___x_3675_ = lean_uint32_dec_eq(v___x_3671_, v___x_3674_);
if (v___x_3675_ == 0)
{
return v_i_3663_;
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
v___jp_3665_:
{
size_t v___x_3666_; size_t v___x_3667_; 
v___x_3666_ = ((size_t)1ULL);
v___x_3667_ = lean_usize_add(v_i_3663_, v___x_3666_);
v_i_3663_ = v___x_3667_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object* v_a_3676_, lean_object* v_i_3677_, lean_object* v_stop_3678_){
_start:
{
size_t v_i_boxed_3679_; size_t v_stop_boxed_3680_; size_t v_res_3681_; lean_object* v_r_3682_; 
v_i_boxed_3679_ = lean_unbox_usize(v_i_3677_);
lean_dec(v_i_3677_);
v_stop_boxed_3680_ = lean_unbox_usize(v_stop_3678_);
lean_dec(v_stop_3678_);
v_res_3681_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_3676_, v_i_boxed_3679_, v_stop_boxed_3680_);
lean_dec_ref(v_a_3676_);
v_r_3682_ = lean_box_usize(v_res_3681_);
return v_r_3682_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object* v_s_3683_, lean_object* v_pos_3684_){
_start:
{
lean_object* v_str_3685_; lean_object* v_startInclusive_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; uint8_t v_decide_3690_; 
v_str_3685_ = lean_ctor_get(v_s_3683_, 0);
v_startInclusive_3686_ = lean_ctor_get(v_s_3683_, 1);
v___x_3687_ = lean_nat_add(v_startInclusive_3686_, v_pos_3684_);
v___x_3688_ = lean_nat_sub(v___x_3687_, v_startInclusive_3686_);
v___x_3689_ = lean_unsigned_to_nat(0u);
v_decide_3690_ = lean_nat_dec_eq(v___x_3688_, v___x_3689_);
if (v_decide_3690_ == 0)
{
lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3699_; uint32_t v___x_3700_; uint32_t v___x_3701_; uint8_t v___x_3702_; 
lean_inc(v_startInclusive_3686_);
lean_inc_ref(v_str_3685_);
v___x_3691_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3691_, 0, v_str_3685_);
lean_ctor_set(v___x_3691_, 1, v_startInclusive_3686_);
lean_ctor_set(v___x_3691_, 2, v___x_3687_);
v___x_3692_ = lean_unsigned_to_nat(1u);
v___x_3693_ = lean_nat_sub(v___x_3688_, v___x_3692_);
lean_dec(v___x_3688_);
v___x_3694_ = l_String_Slice_posLE(v___x_3691_, v___x_3693_);
lean_dec_ref_known(v___x_3691_, 3);
v___x_3699_ = lean_nat_add(v_startInclusive_3686_, v___x_3694_);
v___x_3700_ = lean_string_utf8_get_fast(v_str_3685_, v___x_3699_);
lean_dec(v___x_3699_);
v___x_3701_ = 32;
v___x_3702_ = lean_uint32_dec_eq(v___x_3700_, v___x_3701_);
if (v___x_3702_ == 0)
{
uint32_t v___x_3703_; uint8_t v___x_3704_; 
v___x_3703_ = 9;
v___x_3704_ = lean_uint32_dec_eq(v___x_3700_, v___x_3703_);
if (v___x_3704_ == 0)
{
uint32_t v___x_3705_; uint8_t v___x_3706_; 
v___x_3705_ = 13;
v___x_3706_ = lean_uint32_dec_eq(v___x_3700_, v___x_3705_);
if (v___x_3706_ == 0)
{
uint32_t v___x_3707_; uint8_t v___x_3708_; 
v___x_3707_ = 10;
v___x_3708_ = lean_uint32_dec_eq(v___x_3700_, v___x_3707_);
if (v___x_3708_ == 0)
{
lean_dec(v___x_3694_);
return v_pos_3684_;
}
else
{
goto v___jp_3695_;
}
}
else
{
goto v___jp_3695_;
}
}
else
{
goto v___jp_3695_;
}
}
else
{
goto v___jp_3695_;
}
v___jp_3695_:
{
lean_object* v___x_3696_; uint8_t v___x_3697_; 
v___x_3696_ = lean_nat_add(v___x_3694_, v___x_3692_);
v___x_3697_ = lean_nat_dec_le(v___x_3696_, v_pos_3684_);
lean_dec(v___x_3696_);
if (v___x_3697_ == 0)
{
lean_dec(v___x_3694_);
return v_pos_3684_;
}
else
{
lean_dec(v_pos_3684_);
v_pos_3684_ = v___x_3694_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3688_);
lean_dec(v___x_3687_);
return v_pos_3684_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object* v_s_3709_, lean_object* v_pos_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v_s_3709_, v_pos_3710_);
lean_dec_ref(v_s_3709_);
return v_res_3711_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object* v_a_3712_, size_t v_i_3713_, size_t v_stop_3714_){
_start:
{
uint8_t v___x_3719_; 
v___x_3719_ = lean_usize_dec_lt(v_i_3713_, v_stop_3714_);
if (v___x_3719_ == 0)
{
return v_i_3713_;
}
else
{
uint8_t v___x_3720_; uint32_t v___x_3721_; uint32_t v___x_3729_; uint8_t v___x_3730_; 
v___x_3720_ = lean_byte_array_uget(v_a_3712_, v_i_3713_);
v___x_3721_ = lean_uint8_to_uint32(v___x_3720_);
v___x_3729_ = 33;
v___x_3730_ = lean_uint32_dec_le(v___x_3729_, v___x_3721_);
if (v___x_3730_ == 0)
{
goto v___jp_3722_;
}
else
{
uint32_t v___x_3731_; uint8_t v___x_3732_; 
v___x_3731_ = 126;
v___x_3732_ = lean_uint32_dec_le(v___x_3721_, v___x_3731_);
if (v___x_3732_ == 0)
{
goto v___jp_3722_;
}
else
{
goto v___jp_3715_;
}
}
v___jp_3722_:
{
uint32_t v___x_3723_; uint8_t v___x_3724_; 
v___x_3723_ = 128;
v___x_3724_ = lean_uint32_dec_le(v___x_3723_, v___x_3721_);
if (v___x_3724_ == 0)
{
uint32_t v___x_3725_; uint8_t v___x_3726_; 
v___x_3725_ = 32;
v___x_3726_ = lean_uint32_dec_eq(v___x_3721_, v___x_3725_);
if (v___x_3726_ == 0)
{
uint32_t v___x_3727_; uint8_t v___x_3728_; 
v___x_3727_ = 9;
v___x_3728_ = lean_uint32_dec_eq(v___x_3721_, v___x_3727_);
if (v___x_3728_ == 0)
{
return v_i_3713_;
}
else
{
goto v___jp_3715_;
}
}
else
{
goto v___jp_3715_;
}
}
else
{
goto v___jp_3715_;
}
}
}
v___jp_3715_:
{
size_t v___x_3716_; size_t v___x_3717_; 
v___x_3716_ = ((size_t)1ULL);
v___x_3717_ = lean_usize_add(v_i_3713_, v___x_3716_);
v_i_3713_ = v___x_3717_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object* v_a_3733_, lean_object* v_i_3734_, lean_object* v_stop_3735_){
_start:
{
size_t v_i_boxed_3736_; size_t v_stop_boxed_3737_; size_t v_res_3738_; lean_object* v_r_3739_; 
v_i_boxed_3736_ = lean_unbox_usize(v_i_3734_);
lean_dec(v_i_3734_);
v_stop_boxed_3737_ = lean_unbox_usize(v_stop_3735_);
lean_dec(v_stop_3735_);
v_res_3738_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_3733_, v_i_boxed_3736_, v_stop_boxed_3737_);
lean_dec_ref(v_a_3733_);
v_r_3739_ = lean_box_usize(v_res_3738_);
return v_r_3739_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object* v_limits_3741_, lean_object* v_a_3742_){
_start:
{
lean_object* v_pos_3744_; lean_object* v_pos_3748_; lean_object* v_pos_3752_; lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v_pos_3758_; lean_object* v___y_3828_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v_lower_3872_; lean_object* v_upper_3873_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___y_3889_; lean_object* v___y_3890_; lean_object* v___y_3891_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3923_; lean_object* v___y_3924_; lean_object* v___y_3925_; lean_object* v_array_3926_; lean_object* v_idx_3927_; lean_object* v___y_3932_; lean_object* v___y_3933_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3947_; lean_object* v___y_3948_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___y_3951_; lean_object* v___y_3952_; lean_object* v___y_3953_; lean_object* v___y_3960_; lean_object* v___y_3961_; lean_object* v___y_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3976_; lean_object* v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v_array_3980_; lean_object* v_idx_3981_; lean_object* v___y_3996_; uint32_t v___y_3997_; lean_object* v___y_3998_; lean_object* v___y_3999_; lean_object* v___y_4000_; lean_object* v___y_4001_; lean_object* v___y_4002_; lean_object* v___y_4008_; uint32_t v___y_4009_; lean_object* v___y_4010_; lean_object* v___y_4011_; lean_object* v___y_4012_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v___y_4020_; lean_object* v___y_4021_; lean_object* v___y_4022_; lean_object* v___y_4023_; lean_object* v___y_4024_; lean_object* v___y_4025_; lean_object* v_lower_4026_; lean_object* v_upper_4027_; lean_object* v___y_4070_; lean_object* v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___y_4077_; lean_object* v___y_4080_; lean_object* v___y_4081_; lean_object* v___y_4082_; lean_object* v___y_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4095_; lean_object* v___y_4096_; lean_object* v___y_4097_; lean_object* v___y_4098_; lean_object* v___y_4099_; lean_object* v___y_4100_; lean_object* v___y_4101_; lean_object* v___y_4102_; lean_object* v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; lean_object* v___y_4114_; lean_object* v___y_4115_; lean_object* v___y_4116_; lean_object* v___y_4117_; lean_object* v_pos_4126_; lean_object* v_pos_4136_; lean_object* v_array_4158_; lean_object* v_idx_4159_; lean_object* v___x_4160_; uint8_t v___x_4161_; 
v_array_4158_ = lean_ctor_get(v_a_3742_, 0);
v_idx_4159_ = lean_ctor_get(v_a_3742_, 1);
v___x_4160_ = lean_byte_array_size(v_array_4158_);
v___x_4161_ = lean_nat_dec_lt(v_idx_4159_, v___x_4160_);
if (v___x_4161_ == 0)
{
v_pos_4126_ = v_a_3742_;
goto v___jp_4125_;
}
else
{
uint8_t v___x_4162_; uint8_t v___x_4163_; uint8_t v___x_4164_; 
v___x_4162_ = lean_byte_array_fget(v_array_4158_, v_idx_4159_);
v___x_4163_ = 13;
v___x_4164_ = lean_uint8_dec_eq(v___x_4162_, v___x_4163_);
if (v___x_4164_ == 0)
{
uint8_t v___x_4165_; uint8_t v___x_4166_; 
v___x_4165_ = 10;
v___x_4166_ = lean_uint8_dec_eq(v___x_4162_, v___x_4165_);
if (v___x_4166_ == 0)
{
v_pos_4126_ = v_a_3742_;
goto v___jp_4125_;
}
else
{
v_pos_4136_ = v_a_3742_;
goto v___jp_4135_;
}
}
else
{
v_pos_4136_ = v_a_3742_;
goto v___jp_4135_;
}
}
v___jp_3743_:
{
lean_object* v___x_3745_; lean_object* v___x_3746_; 
v___x_3745_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3746_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3746_, 0, v_pos_3744_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
return v___x_3746_;
}
v___jp_3747_:
{
lean_object* v___x_3749_; lean_object* v___x_3750_; 
v___x_3749_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3750_, 0, v_pos_3748_);
lean_ctor_set(v___x_3750_, 1, v___x_3749_);
return v___x_3750_;
}
v___jp_3751_:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3753_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3754_, 0, v_pos_3752_);
lean_ctor_set(v___x_3754_, 1, v___x_3753_);
return v___x_3754_;
}
v___jp_3755_:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; 
lean_inc_ref(v___y_3756_);
v___x_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3759_, 0, v___y_3756_);
v___x_3760_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3741_, v___x_3759_, v_pos_3758_);
lean_dec_ref_known(v___x_3759_, 1);
if (lean_obj_tag(v___x_3760_) == 0)
{
lean_object* v_pos_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; 
v_pos_3761_ = lean_ctor_get(v___x_3760_, 0);
lean_inc(v_pos_3761_);
lean_dec_ref_known(v___x_3760_, 2);
v___x_3762_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3763_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3762_, v_pos_3761_);
if (lean_obj_tag(v___x_3763_) == 0)
{
lean_object* v_pos_3764_; lean_object* v___x_3766_; uint8_t v_isShared_3767_; uint8_t v_isSharedCheck_3807_; 
v_pos_3764_ = lean_ctor_get(v___x_3763_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v___x_3763_);
if (v_isSharedCheck_3807_ == 0)
{
lean_object* v_unused_3808_; 
v_unused_3808_ = lean_ctor_get(v___x_3763_, 1);
lean_dec(v_unused_3808_);
v___x_3766_ = v___x_3763_;
v_isShared_3767_ = v_isSharedCheck_3807_;
goto v_resetjp_3765_;
}
else
{
lean_inc(v_pos_3764_);
lean_dec(v___x_3763_);
v___x_3766_ = lean_box(0);
v_isShared_3767_ = v_isSharedCheck_3807_;
goto v_resetjp_3765_;
}
v_resetjp_3765_:
{
lean_object* v_byteArray_3768_; lean_object* v_start_3769_; lean_object* v_stop_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3806_; 
v_byteArray_3768_ = lean_ctor_get(v___y_3757_, 0);
v_start_3769_ = lean_ctor_get(v___y_3757_, 1);
v_stop_3770_ = lean_ctor_get(v___y_3757_, 2);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___y_3757_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3772_ = v___y_3757_;
v_isShared_3773_ = v_isSharedCheck_3806_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_stop_3770_);
lean_inc(v_start_3769_);
lean_inc(v_byteArray_3768_);
lean_dec(v___y_3757_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3806_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3774_; uint8_t v___x_3775_; 
v___x_3774_ = l_ByteArray_extract(v_byteArray_3768_, v_start_3769_, v_stop_3770_);
lean_dec(v_stop_3770_);
lean_dec(v_start_3769_);
v___x_3775_ = lean_string_validate_utf8(v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; lean_object* v___x_3778_; 
lean_dec_ref(v___x_3774_);
lean_del_object(v___x_3772_);
lean_dec_ref(v_byteArray_3768_);
lean_dec_ref(v___y_3756_);
v___x_3776_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3767_ == 0)
{
lean_ctor_set_tag(v___x_3766_, 1);
lean_ctor_set(v___x_3766_, 1, v___x_3776_);
v___x_3778_ = v___x_3766_;
goto v_reusejp_3777_;
}
else
{
lean_object* v_reuseFailAlloc_3779_; 
v_reuseFailAlloc_3779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3779_, 0, v_pos_3764_);
lean_ctor_set(v_reuseFailAlloc_3779_, 1, v___x_3776_);
v___x_3778_ = v_reuseFailAlloc_3779_;
goto v_reusejp_3777_;
}
v_reusejp_3777_:
{
return v___x_3778_;
}
}
else
{
lean_object* v_start_3780_; lean_object* v_stop_3781_; lean_object* v___x_3783_; uint8_t v_isShared_3784_; uint8_t v_isSharedCheck_3804_; 
v_start_3780_ = lean_ctor_get(v___y_3756_, 1);
v_stop_3781_ = lean_ctor_get(v___y_3756_, 2);
v_isSharedCheck_3804_ = !lean_is_exclusive(v___y_3756_);
if (v_isSharedCheck_3804_ == 0)
{
lean_object* v_unused_3805_; 
v_unused_3805_ = lean_ctor_get(v___y_3756_, 0);
lean_dec(v_unused_3805_);
v___x_3783_ = v___y_3756_;
v_isShared_3784_ = v_isSharedCheck_3804_;
goto v_resetjp_3782_;
}
else
{
lean_inc(v_stop_3781_);
lean_inc(v_start_3780_);
lean_dec(v___y_3756_);
v___x_3783_ = lean_box(0);
v_isShared_3784_ = v_isSharedCheck_3804_;
goto v_resetjp_3782_;
}
v_resetjp_3782_:
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3792_; 
v___x_3785_ = lean_string_from_utf8_unchecked(v___x_3774_);
v___x_3786_ = l_ByteArray_extract(v_byteArray_3768_, v_start_3780_, v_stop_3781_);
lean_dec(v_stop_3781_);
lean_dec(v_start_3780_);
lean_dec_ref(v_byteArray_3768_);
v___x_3787_ = lean_unsigned_to_nat(0u);
v___x_3788_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_3789_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_3786_, v___x_3787_, v___x_3788_);
lean_dec_ref(v___x_3786_);
v___x_3790_ = lean_string_utf8_byte_size(v___x_3789_);
lean_inc_ref(v___x_3789_);
if (v_isShared_3784_ == 0)
{
lean_ctor_set(v___x_3783_, 2, v___x_3790_);
lean_ctor_set(v___x_3783_, 1, v___x_3787_);
lean_ctor_set(v___x_3783_, 0, v___x_3789_);
v___x_3792_ = v___x_3783_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v___x_3789_);
lean_ctor_set(v_reuseFailAlloc_3803_, 1, v___x_3787_);
lean_ctor_set(v_reuseFailAlloc_3803_, 2, v___x_3790_);
v___x_3792_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
lean_object* v___x_3793_; lean_object* v___x_3795_; 
v___x_3793_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_3792_, v___x_3790_);
lean_dec_ref(v___x_3792_);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 2, v___x_3793_);
lean_ctor_set(v___x_3772_, 1, v___x_3787_);
lean_ctor_set(v___x_3772_, 0, v___x_3789_);
v___x_3795_ = v___x_3772_;
goto v_reusejp_3794_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v___x_3789_);
lean_ctor_set(v_reuseFailAlloc_3802_, 1, v___x_3787_);
lean_ctor_set(v_reuseFailAlloc_3802_, 2, v___x_3793_);
v___x_3795_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3794_;
}
v_reusejp_3794_:
{
lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3800_; 
v___x_3796_ = l_String_Slice_toString(v___x_3795_);
lean_dec_ref(v___x_3795_);
v___x_3797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3797_, 0, v___x_3785_);
lean_ctor_set(v___x_3797_, 1, v___x_3796_);
v___x_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3797_);
if (v_isShared_3767_ == 0)
{
lean_ctor_set(v___x_3766_, 1, v___x_3798_);
v___x_3800_ = v___x_3766_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_pos_3764_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v___x_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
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
lean_object* v_pos_3809_; lean_object* v_err_3810_; lean_object* v___x_3812_; uint8_t v_isShared_3813_; uint8_t v_isSharedCheck_3817_; 
lean_dec_ref(v___y_3757_);
lean_dec_ref(v___y_3756_);
v_pos_3809_ = lean_ctor_get(v___x_3763_, 0);
v_err_3810_ = lean_ctor_get(v___x_3763_, 1);
v_isSharedCheck_3817_ = !lean_is_exclusive(v___x_3763_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3812_ = v___x_3763_;
v_isShared_3813_ = v_isSharedCheck_3817_;
goto v_resetjp_3811_;
}
else
{
lean_inc(v_err_3810_);
lean_inc(v_pos_3809_);
lean_dec(v___x_3763_);
v___x_3812_ = lean_box(0);
v_isShared_3813_ = v_isSharedCheck_3817_;
goto v_resetjp_3811_;
}
v_resetjp_3811_:
{
lean_object* v___x_3815_; 
if (v_isShared_3813_ == 0)
{
v___x_3815_ = v___x_3812_;
goto v_reusejp_3814_;
}
else
{
lean_object* v_reuseFailAlloc_3816_; 
v_reuseFailAlloc_3816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3816_, 0, v_pos_3809_);
lean_ctor_set(v_reuseFailAlloc_3816_, 1, v_err_3810_);
v___x_3815_ = v_reuseFailAlloc_3816_;
goto v_reusejp_3814_;
}
v_reusejp_3814_:
{
return v___x_3815_;
}
}
}
}
else
{
lean_object* v_pos_3818_; lean_object* v_err_3819_; lean_object* v___x_3821_; uint8_t v_isShared_3822_; uint8_t v_isSharedCheck_3826_; 
lean_dec_ref(v___y_3757_);
lean_dec_ref(v___y_3756_);
v_pos_3818_ = lean_ctor_get(v___x_3760_, 0);
v_err_3819_ = lean_ctor_get(v___x_3760_, 1);
v_isSharedCheck_3826_ = !lean_is_exclusive(v___x_3760_);
if (v_isSharedCheck_3826_ == 0)
{
v___x_3821_ = v___x_3760_;
v_isShared_3822_ = v_isSharedCheck_3826_;
goto v_resetjp_3820_;
}
else
{
lean_inc(v_err_3819_);
lean_inc(v_pos_3818_);
lean_dec(v___x_3760_);
v___x_3821_ = lean_box(0);
v_isShared_3822_ = v_isSharedCheck_3826_;
goto v_resetjp_3820_;
}
v_resetjp_3820_:
{
lean_object* v___x_3824_; 
if (v_isShared_3822_ == 0)
{
v___x_3824_ = v___x_3821_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v_pos_3818_);
lean_ctor_set(v_reuseFailAlloc_3825_, 1, v_err_3819_);
v___x_3824_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
return v___x_3824_;
}
}
}
}
v___jp_3827_:
{
lean_object* v___x_3832_; lean_object* v___x_3833_; uint8_t v___x_3834_; 
lean_inc(v___y_3829_);
lean_inc_ref(v___y_3828_);
v___x_3832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___y_3828_);
lean_ctor_set(v___x_3832_, 1, v___y_3829_);
v___x_3833_ = lean_byte_array_size(v___y_3828_);
v___x_3834_ = lean_nat_dec_lt(v___y_3829_, v___x_3833_);
if (v___x_3834_ == 0)
{
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
v___y_3756_ = v___y_3830_;
v___y_3757_ = v___y_3831_;
v_pos_3758_ = v___x_3832_;
goto v___jp_3755_;
}
else
{
uint8_t v___x_3835_; uint32_t v___x_3836_; uint32_t v___x_3837_; uint8_t v___x_3838_; 
v___x_3835_ = lean_byte_array_fget(v___y_3828_, v___y_3829_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
v___x_3836_ = lean_uint8_to_uint32(v___x_3835_);
v___x_3837_ = 32;
v___x_3838_ = lean_uint32_dec_eq(v___x_3836_, v___x_3837_);
if (v___x_3838_ == 0)
{
uint32_t v___x_3839_; uint8_t v___x_3840_; 
v___x_3839_ = 9;
v___x_3840_ = lean_uint32_dec_eq(v___x_3836_, v___x_3839_);
if (v___x_3840_ == 0)
{
v___y_3756_ = v___y_3830_;
v___y_3757_ = v___y_3831_;
v_pos_3758_ = v___x_3832_;
goto v___jp_3755_;
}
else
{
lean_dec_ref(v___y_3831_);
lean_dec_ref(v___y_3830_);
v_pos_3752_ = v___x_3832_;
goto v___jp_3751_;
}
}
else
{
lean_dec_ref(v___y_3831_);
lean_dec_ref(v___y_3830_);
v_pos_3752_ = v___x_3832_;
goto v___jp_3751_;
}
}
}
v___jp_3841_:
{
lean_object* v___x_3847_; uint8_t v___x_3848_; 
v___x_3847_ = lean_byte_array_size(v___y_3842_);
v___x_3848_ = lean_nat_dec_le(v___x_3847_, v___y_3846_);
if (v___x_3848_ == 0)
{
lean_dec(v___y_3843_);
v___y_3828_ = v___y_3842_;
v___y_3829_ = v___y_3846_;
v___y_3830_ = v___y_3844_;
v___y_3831_ = v___y_3845_;
goto v___jp_3827_;
}
else
{
uint8_t v___x_3849_; 
v___x_3849_ = lean_nat_dec_lt(v___y_3846_, v___y_3843_);
lean_dec(v___y_3843_);
if (v___x_3849_ == 0)
{
v___y_3828_ = v___y_3842_;
v___y_3829_ = v___y_3846_;
v___y_3830_ = v___y_3844_;
v___y_3831_ = v___y_3845_;
goto v___jp_3827_;
}
else
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; 
lean_dec_ref(v___y_3845_);
lean_dec_ref(v___y_3844_);
v___x_3850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3850_, 0, v___y_3842_);
lean_ctor_set(v___x_3850_, 1, v___y_3846_);
v___x_3851_ = lean_box(0);
v___x_3852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3852_, 0, v___x_3850_);
lean_ctor_set(v___x_3852_, 1, v___x_3851_);
return v___x_3852_;
}
}
}
v___jp_3853_:
{
uint8_t v___x_3860_; 
v___x_3860_ = lean_nat_dec_le(v___y_3854_, v___y_3859_);
if (v___x_3860_ == 0)
{
lean_dec(v___y_3859_);
v___y_3842_ = v___y_3855_;
v___y_3843_ = v___y_3856_;
v___y_3844_ = v___y_3857_;
v___y_3845_ = v___y_3858_;
v___y_3846_ = v___y_3854_;
goto v___jp_3841_;
}
else
{
lean_object* v___x_3861_; uint8_t v___x_3862_; 
v___x_3861_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3862_ = lean_nat_dec_lt(v___y_3859_, v___x_3861_);
if (v___x_3862_ == 0)
{
lean_dec(v___y_3859_);
v___y_3842_ = v___y_3855_;
v___y_3843_ = v___y_3856_;
v___y_3844_ = v___y_3857_;
v___y_3845_ = v___y_3858_;
v___y_3846_ = v___y_3854_;
goto v___jp_3841_;
}
else
{
size_t v___x_3863_; size_t v___x_3864_; size_t v___x_3865_; lean_object* v___x_3866_; 
v___x_3863_ = lean_usize_of_nat(v___y_3854_);
lean_dec(v___y_3854_);
v___x_3864_ = lean_usize_of_nat(v___y_3859_);
lean_dec(v___y_3859_);
v___x_3865_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3855_, v___x_3863_, v___x_3864_);
v___x_3866_ = lean_usize_to_nat(v___x_3865_);
v___y_3842_ = v___y_3855_;
v___y_3843_ = v___y_3856_;
v___y_3844_ = v___y_3857_;
v___y_3845_ = v___y_3858_;
v___y_3846_ = v___x_3866_;
goto v___jp_3841_;
}
}
}
v___jp_3867_:
{
lean_object* v___x_3874_; lean_object* v_stop_3875_; lean_object* v___x_3876_; uint8_t v___x_3877_; 
lean_inc_ref(v___y_3870_);
v___x_3874_ = l_ByteArray_toByteSlice(v___y_3870_, v_lower_3872_, v_upper_3873_);
v_stop_3875_ = lean_nat_add(v___y_3869_, v___y_3868_);
v___x_3876_ = lean_byte_array_size(v___y_3870_);
v___x_3877_ = lean_nat_dec_le(v_stop_3875_, v___x_3876_);
if (v___x_3877_ == 0)
{
v___y_3854_ = v___y_3869_;
v___y_3855_ = v___y_3870_;
v___y_3856_ = v_stop_3875_;
v___y_3857_ = v___x_3874_;
v___y_3858_ = v___y_3871_;
v___y_3859_ = v___x_3876_;
goto v___jp_3853_;
}
else
{
lean_inc(v_stop_3875_);
v___y_3854_ = v___y_3869_;
v___y_3855_ = v___y_3870_;
v___y_3856_ = v_stop_3875_;
v___y_3857_ = v___x_3874_;
v___y_3858_ = v___y_3871_;
v___y_3859_ = v_stop_3875_;
goto v___jp_3853_;
}
}
v___jp_3878_:
{
uint8_t v___x_3885_; 
v___x_3885_ = lean_nat_dec_le(v___y_3880_, v___y_3883_);
if (v___x_3885_ == 0)
{
v___y_3868_ = v___y_3879_;
v___y_3869_ = v___y_3880_;
v___y_3870_ = v___y_3881_;
v___y_3871_ = v___y_3882_;
v_lower_3872_ = v___y_3884_;
v_upper_3873_ = v___y_3883_;
goto v___jp_3867_;
}
else
{
lean_dec(v___y_3883_);
lean_inc(v___y_3880_);
v___y_3868_ = v___y_3879_;
v___y_3869_ = v___y_3880_;
v___y_3870_ = v___y_3881_;
v___y_3871_ = v___y_3882_;
v_lower_3872_ = v___y_3884_;
v_upper_3873_ = v___y_3880_;
goto v___jp_3867_;
}
}
v___jp_3886_:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; uint8_t v___x_3894_; 
v___x_3892_ = lean_unsigned_to_nat(0u);
v___x_3893_ = lean_byte_array_size(v___y_3889_);
v___x_3894_ = lean_nat_dec_le(v___y_3890_, v___x_3892_);
if (v___x_3894_ == 0)
{
v___y_3879_ = v___y_3887_;
v___y_3880_ = v___y_3888_;
v___y_3881_ = v___y_3889_;
v___y_3882_ = v___y_3891_;
v___y_3883_ = v___x_3893_;
v___y_3884_ = v___y_3890_;
goto v___jp_3878_;
}
else
{
lean_dec(v___y_3890_);
v___y_3879_ = v___y_3887_;
v___y_3880_ = v___y_3888_;
v___y_3881_ = v___y_3889_;
v___y_3882_ = v___y_3891_;
v___y_3883_ = v___x_3893_;
v___y_3884_ = v___x_3892_;
goto v___jp_3878_;
}
}
v___jp_3895_:
{
lean_object* v___x_3902_; uint8_t v___x_3903_; 
v___x_3902_ = lean_byte_array_size(v___y_3897_);
v___x_3903_ = lean_nat_dec_le(v___x_3902_, v___y_3901_);
if (v___x_3903_ == 0)
{
lean_dec(v___y_3898_);
v___y_3887_ = v___y_3896_;
v___y_3888_ = v___y_3901_;
v___y_3889_ = v___y_3897_;
v___y_3890_ = v___y_3899_;
v___y_3891_ = v___y_3900_;
goto v___jp_3886_;
}
else
{
uint8_t v___x_3904_; 
v___x_3904_ = lean_nat_dec_lt(v___y_3901_, v___y_3898_);
lean_dec(v___y_3898_);
if (v___x_3904_ == 0)
{
v___y_3887_ = v___y_3896_;
v___y_3888_ = v___y_3901_;
v___y_3889_ = v___y_3897_;
v___y_3890_ = v___y_3899_;
v___y_3891_ = v___y_3900_;
goto v___jp_3886_;
}
else
{
lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; 
lean_dec_ref(v___y_3900_);
lean_dec(v___y_3899_);
v___x_3905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3905_, 0, v___y_3897_);
lean_ctor_set(v___x_3905_, 1, v___y_3901_);
v___x_3906_ = lean_box(0);
v___x_3907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3907_, 0, v___x_3905_);
lean_ctor_set(v___x_3907_, 1, v___x_3906_);
return v___x_3907_;
}
}
}
v___jp_3908_:
{
uint8_t v___x_3915_; 
v___x_3915_ = lean_nat_dec_le(v___y_3912_, v___y_3914_);
if (v___x_3915_ == 0)
{
lean_dec(v___y_3914_);
lean_inc(v___y_3912_);
v___y_3896_ = v___y_3909_;
v___y_3897_ = v___y_3910_;
v___y_3898_ = v___y_3911_;
v___y_3899_ = v___y_3912_;
v___y_3900_ = v___y_3913_;
v___y_3901_ = v___y_3912_;
goto v___jp_3895_;
}
else
{
lean_object* v___x_3916_; uint8_t v___x_3917_; 
v___x_3916_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3917_ = lean_nat_dec_lt(v___y_3914_, v___x_3916_);
if (v___x_3917_ == 0)
{
lean_dec(v___y_3914_);
lean_inc(v___y_3912_);
v___y_3896_ = v___y_3909_;
v___y_3897_ = v___y_3910_;
v___y_3898_ = v___y_3911_;
v___y_3899_ = v___y_3912_;
v___y_3900_ = v___y_3913_;
v___y_3901_ = v___y_3912_;
goto v___jp_3895_;
}
else
{
size_t v___x_3918_; size_t v___x_3919_; size_t v___x_3920_; lean_object* v___x_3921_; 
v___x_3918_ = lean_usize_of_nat(v___y_3912_);
v___x_3919_ = lean_usize_of_nat(v___y_3914_);
lean_dec(v___y_3914_);
v___x_3920_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_3910_, v___x_3918_, v___x_3919_);
v___x_3921_ = lean_usize_to_nat(v___x_3920_);
v___y_3896_ = v___y_3909_;
v___y_3897_ = v___y_3910_;
v___y_3898_ = v___y_3911_;
v___y_3899_ = v___y_3912_;
v___y_3900_ = v___y_3913_;
v___y_3901_ = v___x_3921_;
goto v___jp_3895_;
}
}
}
v___jp_3922_:
{
lean_object* v_stop_3928_; lean_object* v___x_3929_; uint8_t v___x_3930_; 
v_stop_3928_ = lean_nat_add(v_idx_3927_, v___y_3924_);
v___x_3929_ = lean_byte_array_size(v_array_3926_);
v___x_3930_ = lean_nat_dec_le(v_stop_3928_, v___x_3929_);
if (v___x_3930_ == 0)
{
v___y_3909_ = v___y_3923_;
v___y_3910_ = v_array_3926_;
v___y_3911_ = v_stop_3928_;
v___y_3912_ = v_idx_3927_;
v___y_3913_ = v___y_3925_;
v___y_3914_ = v___x_3929_;
goto v___jp_3908_;
}
else
{
lean_inc(v_stop_3928_);
v___y_3909_ = v___y_3923_;
v___y_3910_ = v_array_3926_;
v___y_3911_ = v_stop_3928_;
v___y_3912_ = v_idx_3927_;
v___y_3913_ = v___y_3925_;
v___y_3914_ = v_stop_3928_;
goto v___jp_3908_;
}
}
v___jp_3931_:
{
uint8_t v___x_3938_; 
v___x_3938_ = lean_nat_dec_lt(v___y_3934_, v___y_3936_);
lean_dec(v___y_3936_);
if (v___x_3938_ == 0)
{
v___y_3923_ = v___y_3932_;
v___y_3924_ = v___y_3935_;
v___y_3925_ = v___y_3937_;
v_array_3926_ = v___y_3933_;
v_idx_3927_ = v___y_3934_;
goto v___jp_3922_;
}
else
{
lean_object* v___x_3939_; uint8_t v___x_3940_; uint32_t v___x_3941_; uint32_t v___x_3942_; uint8_t v___x_3943_; 
lean_inc(v___y_3934_);
lean_inc_ref(v___y_3933_);
v___x_3939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3939_, 0, v___y_3933_);
lean_ctor_set(v___x_3939_, 1, v___y_3934_);
v___x_3940_ = lean_byte_array_fget(v___y_3933_, v___y_3934_);
v___x_3941_ = lean_uint8_to_uint32(v___x_3940_);
v___x_3942_ = 32;
v___x_3943_ = lean_uint32_dec_eq(v___x_3941_, v___x_3942_);
if (v___x_3943_ == 0)
{
uint32_t v___x_3944_; uint8_t v___x_3945_; 
v___x_3944_ = 9;
v___x_3945_ = lean_uint32_dec_eq(v___x_3941_, v___x_3944_);
if (v___x_3945_ == 0)
{
lean_dec_ref_known(v___x_3939_, 2);
v___y_3923_ = v___y_3932_;
v___y_3924_ = v___y_3935_;
v___y_3925_ = v___y_3937_;
v_array_3926_ = v___y_3933_;
v_idx_3927_ = v___y_3934_;
goto v___jp_3922_;
}
else
{
lean_dec_ref(v___y_3937_);
lean_dec(v___y_3934_);
lean_dec_ref(v___y_3933_);
v_pos_3748_ = v___x_3939_;
goto v___jp_3747_;
}
}
else
{
lean_dec_ref(v___y_3937_);
lean_dec(v___y_3934_);
lean_dec_ref(v___y_3933_);
v_pos_3748_ = v___x_3939_;
goto v___jp_3747_;
}
}
}
v___jp_3946_:
{
uint8_t v___x_3954_; 
v___x_3954_ = lean_nat_dec_le(v___y_3951_, v___y_3953_);
if (v___x_3954_ == 0)
{
lean_dec(v___y_3947_);
v___y_3932_ = v___y_3948_;
v___y_3933_ = v___y_3949_;
v___y_3934_ = v___y_3953_;
v___y_3935_ = v___y_3950_;
v___y_3936_ = v___y_3951_;
v___y_3937_ = v___y_3952_;
goto v___jp_3931_;
}
else
{
uint8_t v___x_3955_; 
v___x_3955_ = lean_nat_dec_lt(v___y_3953_, v___y_3947_);
lean_dec(v___y_3947_);
if (v___x_3955_ == 0)
{
v___y_3932_ = v___y_3948_;
v___y_3933_ = v___y_3949_;
v___y_3934_ = v___y_3953_;
v___y_3935_ = v___y_3950_;
v___y_3936_ = v___y_3951_;
v___y_3937_ = v___y_3952_;
goto v___jp_3931_;
}
else
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
lean_dec_ref(v___y_3952_);
lean_dec(v___y_3951_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v___y_3949_);
lean_ctor_set(v___x_3956_, 1, v___y_3953_);
v___x_3957_ = lean_box(0);
v___x_3958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3956_);
lean_ctor_set(v___x_3958_, 1, v___x_3957_);
return v___x_3958_;
}
}
}
v___jp_3959_:
{
uint8_t v___x_3968_; 
v___x_3968_ = lean_nat_dec_le(v___y_3963_, v___y_3967_);
if (v___x_3968_ == 0)
{
lean_dec(v___y_3967_);
v___y_3947_ = v___y_3960_;
v___y_3948_ = v___y_3961_;
v___y_3949_ = v___y_3962_;
v___y_3950_ = v___y_3964_;
v___y_3951_ = v___y_3965_;
v___y_3952_ = v___y_3966_;
v___y_3953_ = v___y_3963_;
goto v___jp_3946_;
}
else
{
lean_object* v___x_3969_; uint8_t v___x_3970_; 
v___x_3969_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3970_ = lean_nat_dec_lt(v___y_3967_, v___x_3969_);
if (v___x_3970_ == 0)
{
lean_dec(v___y_3967_);
v___y_3947_ = v___y_3960_;
v___y_3948_ = v___y_3961_;
v___y_3949_ = v___y_3962_;
v___y_3950_ = v___y_3964_;
v___y_3951_ = v___y_3965_;
v___y_3952_ = v___y_3966_;
v___y_3953_ = v___y_3963_;
goto v___jp_3946_;
}
else
{
size_t v___x_3971_; size_t v___x_3972_; size_t v___x_3973_; lean_object* v___x_3974_; 
v___x_3971_ = lean_usize_of_nat(v___y_3963_);
lean_dec(v___y_3963_);
v___x_3972_ = lean_usize_of_nat(v___y_3967_);
lean_dec(v___y_3967_);
v___x_3973_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3962_, v___x_3971_, v___x_3972_);
v___x_3974_ = lean_usize_to_nat(v___x_3973_);
v___y_3947_ = v___y_3960_;
v___y_3948_ = v___y_3961_;
v___y_3949_ = v___y_3962_;
v___y_3950_ = v___y_3964_;
v___y_3951_ = v___y_3965_;
v___y_3952_ = v___y_3966_;
v___y_3953_ = v___x_3974_;
goto v___jp_3946_;
}
}
}
v___jp_3975_:
{
lean_object* v___x_3982_; uint8_t v___x_3983_; 
v___x_3982_ = lean_byte_array_size(v_array_3980_);
v___x_3983_ = lean_nat_dec_lt(v_idx_3981_, v___x_3982_);
if (v___x_3983_ == 0)
{
lean_object* v___x_3984_; lean_object* v___x_3985_; 
lean_dec(v_idx_3981_);
lean_dec_ref(v_array_3980_);
lean_dec_ref(v___y_3978_);
v___x_3984_ = lean_box(0);
v___x_3985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3985_, 0, v___y_3979_);
lean_ctor_set(v___x_3985_, 1, v___x_3984_);
return v___x_3985_;
}
else
{
uint8_t v___x_3986_; uint8_t v_got_3987_; uint8_t v___x_3988_; 
v___x_3986_ = 58;
v_got_3987_ = lean_byte_array_fget(v_array_3980_, v_idx_3981_);
v___x_3988_ = lean_uint8_dec_eq(v_got_3987_, v___x_3986_);
if (v___x_3988_ == 0)
{
lean_object* v___x_3989_; lean_object* v___x_3990_; 
lean_dec(v_idx_3981_);
lean_dec_ref(v_array_3980_);
lean_dec_ref(v___y_3978_);
v___x_3989_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___y_3979_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
return v___x_3990_;
}
else
{
lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v_stop_3993_; uint8_t v___x_3994_; 
lean_dec_ref(v___y_3979_);
v___x_3991_ = lean_unsigned_to_nat(1u);
v___x_3992_ = lean_nat_add(v_idx_3981_, v___x_3991_);
lean_dec(v_idx_3981_);
v_stop_3993_ = lean_nat_add(v___x_3992_, v___y_3976_);
v___x_3994_ = lean_nat_dec_le(v_stop_3993_, v___x_3982_);
if (v___x_3994_ == 0)
{
v___y_3960_ = v_stop_3993_;
v___y_3961_ = v___y_3976_;
v___y_3962_ = v_array_3980_;
v___y_3963_ = v___x_3992_;
v___y_3964_ = v___y_3977_;
v___y_3965_ = v___x_3982_;
v___y_3966_ = v___y_3978_;
v___y_3967_ = v___x_3982_;
goto v___jp_3959_;
}
else
{
lean_inc(v_stop_3993_);
v___y_3960_ = v_stop_3993_;
v___y_3961_ = v___y_3976_;
v___y_3962_ = v_array_3980_;
v___y_3963_ = v___x_3992_;
v___y_3964_ = v___y_3977_;
v___y_3965_ = v___x_3982_;
v___y_3966_ = v___y_3978_;
v___y_3967_ = v_stop_3993_;
goto v___jp_3959_;
}
}
}
}
v___jp_3995_:
{
uint32_t v___x_4003_; uint8_t v___x_4004_; 
v___x_4003_ = 97;
v___x_4004_ = lean_uint32_dec_le(v___x_4003_, v___y_3997_);
if (v___x_4004_ == 0)
{
v___y_3976_ = v___y_3996_;
v___y_3977_ = v___y_4000_;
v___y_3978_ = v___y_4002_;
v___y_3979_ = v___y_3999_;
v_array_3980_ = v___y_3998_;
v_idx_3981_ = v___y_4001_;
goto v___jp_3975_;
}
else
{
uint32_t v___x_4005_; uint8_t v___x_4006_; 
v___x_4005_ = 122;
v___x_4006_ = lean_uint32_dec_le(v___y_3997_, v___x_4005_);
if (v___x_4006_ == 0)
{
v___y_3976_ = v___y_3996_;
v___y_3977_ = v___y_4000_;
v___y_3978_ = v___y_4002_;
v___y_3979_ = v___y_3999_;
v_array_3980_ = v___y_3998_;
v_idx_3981_ = v___y_4001_;
goto v___jp_3975_;
}
else
{
lean_dec_ref(v___y_4002_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3744_ = v___y_3999_;
goto v___jp_3743_;
}
}
}
v___jp_4007_:
{
uint32_t v___x_4015_; uint8_t v___x_4016_; 
v___x_4015_ = 65;
v___x_4016_ = lean_uint32_dec_le(v___x_4015_, v___y_4009_);
if (v___x_4016_ == 0)
{
v___y_3996_ = v___y_4008_;
v___y_3997_ = v___y_4009_;
v___y_3998_ = v___y_4010_;
v___y_3999_ = v___y_4011_;
v___y_4000_ = v___y_4012_;
v___y_4001_ = v___y_4013_;
v___y_4002_ = v___y_4014_;
goto v___jp_3995_;
}
else
{
uint32_t v___x_4017_; uint8_t v___x_4018_; 
v___x_4017_ = 90;
v___x_4018_ = lean_uint32_dec_le(v___y_4009_, v___x_4017_);
if (v___x_4018_ == 0)
{
v___y_3996_ = v___y_4008_;
v___y_3997_ = v___y_4009_;
v___y_3998_ = v___y_4010_;
v___y_3999_ = v___y_4011_;
v___y_4000_ = v___y_4012_;
v___y_4001_ = v___y_4013_;
v___y_4002_ = v___y_4014_;
goto v___jp_3995_;
}
else
{
lean_dec_ref(v___y_4014_);
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4010_);
v_pos_3744_ = v___y_4011_;
goto v___jp_3743_;
}
}
}
v___jp_4019_:
{
lean_object* v___x_4028_; lean_object* v___x_4029_; uint8_t v___x_4030_; 
lean_inc_ref(v___y_4021_);
v___x_4028_ = l_ByteArray_toByteSlice(v___y_4021_, v_lower_4026_, v_upper_4027_);
v___x_4029_ = l_ByteSlice_size(v___x_4028_);
v___x_4030_ = lean_nat_dec_eq(v___x_4029_, v___y_4025_);
lean_dec(v___x_4029_);
if (v___x_4030_ == 0)
{
v___y_3976_ = v___y_4020_;
v___y_3977_ = v___y_4023_;
v___y_3978_ = v___x_4028_;
v___y_3979_ = v___y_4022_;
v_array_3980_ = v___y_4021_;
v_idx_3981_ = v___y_4024_;
goto v___jp_3975_;
}
else
{
lean_object* v___x_4031_; uint8_t v___x_4032_; 
v___x_4031_ = lean_byte_array_size(v___y_4021_);
v___x_4032_ = lean_nat_dec_lt(v___y_4024_, v___x_4031_);
if (v___x_4032_ == 0)
{
v___y_3976_ = v___y_4020_;
v___y_3977_ = v___y_4023_;
v___y_3978_ = v___x_4028_;
v___y_3979_ = v___y_4022_;
v_array_3980_ = v___y_4021_;
v_idx_3981_ = v___y_4024_;
goto v___jp_3975_;
}
else
{
uint8_t v___x_4033_; uint32_t v___x_4034_; uint32_t v___x_4035_; uint8_t v___x_4036_; 
v___x_4033_ = lean_byte_array_fget(v___y_4021_, v___y_4024_);
v___x_4034_ = lean_uint8_to_uint32(v___x_4033_);
v___x_4035_ = 33;
v___x_4036_ = lean_uint32_dec_eq(v___x_4034_, v___x_4035_);
if (v___x_4036_ == 0)
{
uint32_t v___x_4037_; uint8_t v___x_4038_; 
v___x_4037_ = 35;
v___x_4038_ = lean_uint32_dec_eq(v___x_4034_, v___x_4037_);
if (v___x_4038_ == 0)
{
uint32_t v___x_4039_; uint8_t v___x_4040_; 
v___x_4039_ = 36;
v___x_4040_ = lean_uint32_dec_eq(v___x_4034_, v___x_4039_);
if (v___x_4040_ == 0)
{
uint32_t v___x_4041_; uint8_t v___x_4042_; 
v___x_4041_ = 37;
v___x_4042_ = lean_uint32_dec_eq(v___x_4034_, v___x_4041_);
if (v___x_4042_ == 0)
{
uint32_t v___x_4043_; uint8_t v___x_4044_; 
v___x_4043_ = 38;
v___x_4044_ = lean_uint32_dec_eq(v___x_4034_, v___x_4043_);
if (v___x_4044_ == 0)
{
uint32_t v___x_4045_; uint8_t v___x_4046_; 
v___x_4045_ = 39;
v___x_4046_ = lean_uint32_dec_eq(v___x_4034_, v___x_4045_);
if (v___x_4046_ == 0)
{
uint32_t v___x_4047_; uint8_t v___x_4048_; 
v___x_4047_ = 42;
v___x_4048_ = lean_uint32_dec_eq(v___x_4034_, v___x_4047_);
if (v___x_4048_ == 0)
{
uint32_t v___x_4049_; uint8_t v___x_4050_; 
v___x_4049_ = 43;
v___x_4050_ = lean_uint32_dec_eq(v___x_4034_, v___x_4049_);
if (v___x_4050_ == 0)
{
uint32_t v___x_4051_; uint8_t v___x_4052_; 
v___x_4051_ = 45;
v___x_4052_ = lean_uint32_dec_eq(v___x_4034_, v___x_4051_);
if (v___x_4052_ == 0)
{
uint32_t v___x_4053_; uint8_t v___x_4054_; 
v___x_4053_ = 46;
v___x_4054_ = lean_uint32_dec_eq(v___x_4034_, v___x_4053_);
if (v___x_4054_ == 0)
{
uint32_t v___x_4055_; uint8_t v___x_4056_; 
v___x_4055_ = 94;
v___x_4056_ = lean_uint32_dec_eq(v___x_4034_, v___x_4055_);
if (v___x_4056_ == 0)
{
uint32_t v___x_4057_; uint8_t v___x_4058_; 
v___x_4057_ = 95;
v___x_4058_ = lean_uint32_dec_eq(v___x_4034_, v___x_4057_);
if (v___x_4058_ == 0)
{
uint32_t v___x_4059_; uint8_t v___x_4060_; 
v___x_4059_ = 96;
v___x_4060_ = lean_uint32_dec_eq(v___x_4034_, v___x_4059_);
if (v___x_4060_ == 0)
{
uint32_t v___x_4061_; uint8_t v___x_4062_; 
v___x_4061_ = 124;
v___x_4062_ = lean_uint32_dec_eq(v___x_4034_, v___x_4061_);
if (v___x_4062_ == 0)
{
uint32_t v___x_4063_; uint8_t v___x_4064_; 
v___x_4063_ = 126;
v___x_4064_ = lean_uint32_dec_eq(v___x_4034_, v___x_4063_);
if (v___x_4064_ == 0)
{
uint32_t v___x_4065_; uint8_t v___x_4066_; 
v___x_4065_ = 48;
v___x_4066_ = lean_uint32_dec_le(v___x_4065_, v___x_4034_);
if (v___x_4066_ == 0)
{
v___y_4008_ = v___y_4020_;
v___y_4009_ = v___x_4034_;
v___y_4010_ = v___y_4021_;
v___y_4011_ = v___y_4022_;
v___y_4012_ = v___y_4023_;
v___y_4013_ = v___y_4024_;
v___y_4014_ = v___x_4028_;
goto v___jp_4007_;
}
else
{
uint32_t v___x_4067_; uint8_t v___x_4068_; 
v___x_4067_ = 57;
v___x_4068_ = lean_uint32_dec_le(v___x_4034_, v___x_4067_);
if (v___x_4068_ == 0)
{
v___y_4008_ = v___y_4020_;
v___y_4009_ = v___x_4034_;
v___y_4010_ = v___y_4021_;
v___y_4011_ = v___y_4022_;
v___y_4012_ = v___y_4023_;
v___y_4013_ = v___y_4024_;
v___y_4014_ = v___x_4028_;
goto v___jp_4007_;
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4021_);
v_pos_3744_ = v___y_4022_;
goto v___jp_3743_;
}
}
}
}
v___jp_4069_:
{
uint8_t v___x_4078_; 
v___x_4078_ = lean_nat_dec_le(v___y_4075_, v___y_4070_);
if (v___x_4078_ == 0)
{
v___y_4020_ = v___y_4071_;
v___y_4021_ = v___y_4072_;
v___y_4022_ = v___y_4073_;
v___y_4023_ = v___y_4074_;
v___y_4024_ = v___y_4075_;
v___y_4025_ = v___y_4076_;
v_lower_4026_ = v___y_4077_;
v_upper_4027_ = v___y_4070_;
goto v___jp_4019_;
}
else
{
lean_dec(v___y_4070_);
lean_inc(v___y_4075_);
v___y_4020_ = v___y_4071_;
v___y_4021_ = v___y_4072_;
v___y_4022_ = v___y_4073_;
v___y_4023_ = v___y_4074_;
v___y_4024_ = v___y_4075_;
v___y_4025_ = v___y_4076_;
v_lower_4026_ = v___y_4077_;
v_upper_4027_ = v___y_4075_;
goto v___jp_4019_;
}
}
v___jp_4079_:
{
uint8_t v___x_4087_; 
v___x_4087_ = lean_nat_dec_eq(v___y_4085_, v___y_4082_);
if (v___x_4087_ == 0)
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; uint8_t v___x_4091_; 
lean_dec_ref(v___y_4083_);
lean_inc(v___y_4085_);
lean_inc_ref(v___y_4081_);
v___x_4088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4088_, 0, v___y_4081_);
lean_ctor_set(v___x_4088_, 1, v___y_4085_);
v___x_4089_ = lean_unsigned_to_nat(0u);
v___x_4090_ = lean_byte_array_size(v___y_4081_);
v___x_4091_ = lean_nat_dec_le(v___y_4082_, v___x_4089_);
if (v___x_4091_ == 0)
{
v___y_4070_ = v___x_4090_;
v___y_4071_ = v___y_4080_;
v___y_4072_ = v___y_4081_;
v___y_4073_ = v___x_4088_;
v___y_4074_ = v___y_4084_;
v___y_4075_ = v___y_4085_;
v___y_4076_ = v___y_4086_;
v___y_4077_ = v___y_4082_;
goto v___jp_4069_;
}
else
{
lean_dec(v___y_4082_);
v___y_4070_ = v___x_4090_;
v___y_4071_ = v___y_4080_;
v___y_4072_ = v___y_4081_;
v___y_4073_ = v___x_4088_;
v___y_4074_ = v___y_4084_;
v___y_4075_ = v___y_4085_;
v___y_4076_ = v___y_4086_;
v___y_4077_ = v___x_4089_;
goto v___jp_4069_;
}
}
else
{
lean_object* v___x_4092_; lean_object* v___x_4093_; 
lean_dec(v___y_4085_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
v___x_4092_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4093_, 0, v___y_4083_);
lean_ctor_set(v___x_4093_, 1, v___x_4092_);
return v___x_4093_;
}
}
v___jp_4094_:
{
lean_object* v___x_4103_; uint8_t v___x_4104_; 
v___x_4103_ = lean_byte_array_size(v___y_4097_);
v___x_4104_ = lean_nat_dec_le(v___x_4103_, v___y_4102_);
if (v___x_4104_ == 0)
{
lean_dec(v___y_4096_);
v___y_4080_ = v___y_4095_;
v___y_4081_ = v___y_4097_;
v___y_4082_ = v___y_4098_;
v___y_4083_ = v___y_4100_;
v___y_4084_ = v___y_4099_;
v___y_4085_ = v___y_4102_;
v___y_4086_ = v___y_4101_;
goto v___jp_4079_;
}
else
{
uint8_t v___x_4105_; 
v___x_4105_ = lean_nat_dec_lt(v___y_4102_, v___y_4096_);
lean_dec(v___y_4096_);
if (v___x_4105_ == 0)
{
v___y_4080_ = v___y_4095_;
v___y_4081_ = v___y_4097_;
v___y_4082_ = v___y_4098_;
v___y_4083_ = v___y_4100_;
v___y_4084_ = v___y_4099_;
v___y_4085_ = v___y_4102_;
v___y_4086_ = v___y_4101_;
goto v___jp_4079_;
}
else
{
lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; 
lean_dec_ref(v___y_4100_);
lean_dec(v___y_4098_);
v___x_4106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4106_, 0, v___y_4097_);
lean_ctor_set(v___x_4106_, 1, v___y_4102_);
v___x_4107_ = lean_box(0);
v___x_4108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4108_, 0, v___x_4106_);
lean_ctor_set(v___x_4108_, 1, v___x_4107_);
return v___x_4108_;
}
}
}
v___jp_4109_:
{
uint8_t v___x_4118_; 
v___x_4118_ = lean_nat_dec_le(v___y_4113_, v___y_4117_);
if (v___x_4118_ == 0)
{
lean_dec(v___y_4117_);
lean_inc(v___y_4113_);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v___y_4097_ = v___y_4112_;
v___y_4098_ = v___y_4113_;
v___y_4099_ = v___y_4115_;
v___y_4100_ = v___y_4114_;
v___y_4101_ = v___y_4116_;
v___y_4102_ = v___y_4113_;
goto v___jp_4094_;
}
else
{
lean_object* v___x_4119_; uint8_t v___x_4120_; 
v___x_4119_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4120_ = lean_nat_dec_lt(v___y_4117_, v___x_4119_);
if (v___x_4120_ == 0)
{
lean_dec(v___y_4117_);
lean_inc(v___y_4113_);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v___y_4097_ = v___y_4112_;
v___y_4098_ = v___y_4113_;
v___y_4099_ = v___y_4115_;
v___y_4100_ = v___y_4114_;
v___y_4101_ = v___y_4116_;
v___y_4102_ = v___y_4113_;
goto v___jp_4094_;
}
else
{
size_t v___x_4121_; size_t v___x_4122_; size_t v___x_4123_; lean_object* v___x_4124_; 
v___x_4121_ = lean_usize_of_nat(v___y_4113_);
v___x_4122_ = lean_usize_of_nat(v___y_4117_);
lean_dec(v___y_4117_);
v___x_4123_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4112_, v___x_4121_, v___x_4122_);
v___x_4124_ = lean_usize_to_nat(v___x_4123_);
v___y_4095_ = v___y_4110_;
v___y_4096_ = v___y_4111_;
v___y_4097_ = v___y_4112_;
v___y_4098_ = v___y_4113_;
v___y_4099_ = v___y_4115_;
v___y_4100_ = v___y_4114_;
v___y_4101_ = v___y_4116_;
v___y_4102_ = v___x_4124_;
goto v___jp_4094_;
}
}
}
v___jp_4125_:
{
lean_object* v_maxHeaderNameLength_4127_; lean_object* v_maxHeaderValueLength_4128_; lean_object* v_maxSpaceSequence_4129_; lean_object* v_array_4130_; lean_object* v_idx_4131_; lean_object* v_stop_4132_; lean_object* v___x_4133_; uint8_t v___x_4134_; 
v_maxHeaderNameLength_4127_ = lean_ctor_get(v_limits_3741_, 8);
v_maxHeaderValueLength_4128_ = lean_ctor_get(v_limits_3741_, 9);
v_maxSpaceSequence_4129_ = lean_ctor_get(v_limits_3741_, 10);
v_array_4130_ = lean_ctor_get(v_pos_4126_, 0);
lean_inc_ref(v_array_4130_);
v_idx_4131_ = lean_ctor_get(v_pos_4126_, 1);
lean_inc(v_idx_4131_);
v_stop_4132_ = lean_nat_add(v_idx_4131_, v_maxHeaderNameLength_4127_);
v___x_4133_ = lean_byte_array_size(v_array_4130_);
v___x_4134_ = lean_nat_dec_le(v_stop_4132_, v___x_4133_);
if (v___x_4134_ == 0)
{
v___y_4110_ = v_maxSpaceSequence_4129_;
v___y_4111_ = v_stop_4132_;
v___y_4112_ = v_array_4130_;
v___y_4113_ = v_idx_4131_;
v___y_4114_ = v_pos_4126_;
v___y_4115_ = v_maxHeaderValueLength_4128_;
v___y_4116_ = v_maxHeaderNameLength_4127_;
v___y_4117_ = v___x_4133_;
goto v___jp_4109_;
}
else
{
lean_inc(v_stop_4132_);
v___y_4110_ = v_maxSpaceSequence_4129_;
v___y_4111_ = v_stop_4132_;
v___y_4112_ = v_array_4130_;
v___y_4113_ = v_idx_4131_;
v___y_4114_ = v_pos_4126_;
v___y_4115_ = v_maxHeaderValueLength_4128_;
v___y_4116_ = v_maxHeaderNameLength_4127_;
v___y_4117_ = v_stop_4132_;
goto v___jp_4109_;
}
}
v___jp_4135_:
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
v___x_4137_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4138_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4137_, v_pos_4136_);
if (lean_obj_tag(v___x_4138_) == 0)
{
lean_object* v_pos_4139_; lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4147_; 
v_pos_4139_ = lean_ctor_get(v___x_4138_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4138_);
if (v_isSharedCheck_4147_ == 0)
{
lean_object* v_unused_4148_; 
v_unused_4148_ = lean_ctor_get(v___x_4138_, 1);
lean_dec(v_unused_4148_);
v___x_4141_ = v___x_4138_;
v_isShared_4142_ = v_isSharedCheck_4147_;
goto v_resetjp_4140_;
}
else
{
lean_inc(v_pos_4139_);
lean_dec(v___x_4138_);
v___x_4141_ = lean_box(0);
v_isShared_4142_ = v_isSharedCheck_4147_;
goto v_resetjp_4140_;
}
v_resetjp_4140_:
{
lean_object* v___x_4143_; lean_object* v___x_4145_; 
v___x_4143_ = lean_box(0);
if (v_isShared_4142_ == 0)
{
lean_ctor_set(v___x_4141_, 1, v___x_4143_);
v___x_4145_ = v___x_4141_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_pos_4139_);
lean_ctor_set(v_reuseFailAlloc_4146_, 1, v___x_4143_);
v___x_4145_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
return v___x_4145_;
}
}
}
else
{
lean_object* v_pos_4149_; lean_object* v_err_4150_; lean_object* v___x_4152_; uint8_t v_isShared_4153_; uint8_t v_isSharedCheck_4157_; 
v_pos_4149_ = lean_ctor_get(v___x_4138_, 0);
v_err_4150_ = lean_ctor_get(v___x_4138_, 1);
v_isSharedCheck_4157_ = !lean_is_exclusive(v___x_4138_);
if (v_isSharedCheck_4157_ == 0)
{
v___x_4152_ = v___x_4138_;
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
else
{
lean_inc(v_err_4150_);
lean_inc(v_pos_4149_);
lean_dec(v___x_4138_);
v___x_4152_ = lean_box(0);
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
v_resetjp_4151_:
{
lean_object* v___x_4155_; 
if (v_isShared_4153_ == 0)
{
v___x_4155_ = v___x_4152_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v_pos_4149_);
lean_ctor_set(v_reuseFailAlloc_4156_, 1, v_err_4150_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object* v_limits_4167_, lean_object* v_a_4168_){
_start:
{
lean_object* v_res_4169_; 
v_res_4169_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_4167_, v_a_4168_);
lean_dec_ref(v_limits_4167_);
return v_res_4169_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object* v_a_4170_, size_t v_i_4171_, size_t v_stop_4172_, lean_object* v_hs_4173_){
_start:
{
size_t v___x_4174_; 
v___x_4174_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_4170_, v_i_4171_, v_stop_4172_);
return v___x_4174_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object* v_a_4175_, lean_object* v_i_4176_, lean_object* v_stop_4177_, lean_object* v_hs_4178_){
_start:
{
size_t v_i_boxed_4179_; size_t v_stop_boxed_4180_; size_t v_res_4181_; lean_object* v_r_4182_; 
v_i_boxed_4179_ = lean_unbox_usize(v_i_4176_);
lean_dec(v_i_4176_);
v_stop_boxed_4180_ = lean_unbox_usize(v_stop_4177_);
lean_dec(v_stop_4177_);
v_res_4181_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(v_a_4175_, v_i_boxed_4179_, v_stop_boxed_4180_, v_hs_4178_);
lean_dec_ref(v_a_4175_);
v_r_4182_ = lean_box_usize(v_res_4181_);
return v_r_4182_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object* v_a_4183_, size_t v_i_4184_, size_t v_stop_4185_, lean_object* v_hs_4186_){
_start:
{
size_t v___x_4187_; 
v___x_4187_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_4183_, v_i_4184_, v_stop_4185_);
return v___x_4187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object* v_a_4188_, lean_object* v_i_4189_, lean_object* v_stop_4190_, lean_object* v_hs_4191_){
_start:
{
size_t v_i_boxed_4192_; size_t v_stop_boxed_4193_; size_t v_res_4194_; lean_object* v_r_4195_; 
v_i_boxed_4192_ = lean_unbox_usize(v_i_4189_);
lean_dec(v_i_4189_);
v_stop_boxed_4193_ = lean_unbox_usize(v_stop_4190_);
lean_dec(v_stop_4190_);
v_res_4194_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(v_a_4188_, v_i_boxed_4192_, v_stop_boxed_4193_, v_hs_4191_);
lean_dec_ref(v_a_4188_);
v_r_4195_ = lean_box_usize(v_res_4194_);
return v_r_4195_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object* v_a_4196_, lean_object* v_start_4197_, lean_object* v_lower_4198_, lean_object* v_i_4199_){
_start:
{
uint8_t v___y_4201_; lean_object* v___x_4207_; uint8_t v___x_4208_; 
v___x_4207_ = lean_string_utf8_byte_size(v_lower_4198_);
v___x_4208_ = lean_nat_dec_lt(v_i_4199_, v___x_4207_);
if (v___x_4208_ == 0)
{
uint8_t v___x_4209_; 
lean_dec(v_i_4199_);
v___x_4209_ = 1;
return v___x_4209_;
}
else
{
lean_object* v___x_4210_; lean_object* v___x_4211_; uint8_t v___x_4212_; 
v___x_4210_ = lean_nat_add(v_start_4197_, v_i_4199_);
v___x_4211_ = lean_byte_array_size(v_a_4196_);
v___x_4212_ = lean_nat_dec_lt(v___x_4210_, v___x_4211_);
if (v___x_4212_ == 0)
{
lean_dec(v___x_4210_);
lean_dec(v_i_4199_);
return v___x_4212_;
}
else
{
uint8_t v_b_4213_; uint8_t v___x_4214_; uint8_t v___x_4215_; 
v_b_4213_ = lean_byte_array_fget(v_a_4196_, v___x_4210_);
lean_dec(v___x_4210_);
v___x_4214_ = 65;
v___x_4215_ = lean_uint8_dec_le(v___x_4214_, v_b_4213_);
if (v___x_4215_ == 0)
{
v___y_4201_ = v_b_4213_;
goto v___jp_4200_;
}
else
{
uint8_t v___x_4216_; uint8_t v___x_4217_; 
v___x_4216_ = 90;
v___x_4217_ = lean_uint8_dec_le(v_b_4213_, v___x_4216_);
if (v___x_4217_ == 0)
{
v___y_4201_ = v_b_4213_;
goto v___jp_4200_;
}
else
{
uint8_t v___x_4218_; uint8_t v___x_4219_; 
v___x_4218_ = 32;
v___x_4219_ = lean_uint8_add(v_b_4213_, v___x_4218_);
v___y_4201_ = v___x_4219_;
goto v___jp_4200_;
}
}
}
}
v___jp_4200_:
{
uint8_t v___x_4202_; uint8_t v___x_4203_; 
lean_inc(v_i_4199_);
v___x_4202_ = lean_string_get_byte_fast(v_lower_4198_, v_i_4199_);
v___x_4203_ = lean_uint8_dec_eq(v___y_4201_, v___x_4202_);
if (v___x_4203_ == 0)
{
lean_dec(v_i_4199_);
return v___x_4203_;
}
else
{
lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4204_ = lean_unsigned_to_nat(1u);
v___x_4205_ = lean_nat_add(v_i_4199_, v___x_4204_);
lean_dec(v_i_4199_);
v_i_4199_ = v___x_4205_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object* v_a_4220_, lean_object* v_start_4221_, lean_object* v_lower_4222_, lean_object* v_i_4223_){
_start:
{
uint8_t v_res_4224_; lean_object* v_r_4225_; 
v_res_4224_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4220_, v_start_4221_, v_lower_4222_, v_i_4223_);
lean_dec_ref(v_lower_4222_);
lean_dec(v_start_4221_);
lean_dec_ref(v_a_4220_);
v_r_4225_ = lean_box(v_res_4224_);
return v_r_4225_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object* v_a_4268_, lean_object* v_start_4269_, lean_object* v_name_4270_){
_start:
{
lean_object* v___x_4271_; uint8_t v___x_4272_; 
v___x_4271_ = lean_unsigned_to_nat(0u);
v___x_4272_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4268_, v_start_4269_, v_name_4270_, v___x_4271_);
return v___x_4272_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object* v_a_4273_, lean_object* v_start_4274_, lean_object* v_name_4275_){
_start:
{
uint8_t v_res_4276_; lean_object* v_r_4277_; 
v_res_4276_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4273_, v_start_4274_, v_name_4275_);
lean_dec_ref(v_name_4275_);
lean_dec(v_start_4274_);
lean_dec_ref(v_a_4273_);
v_r_4277_ = lean_box(v_res_4276_);
return v_r_4277_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2(void){
_start:
{
lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4282_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4283_, 0, v___x_4282_);
return v___x_4283_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3(void){
_start:
{
lean_object* v___x_4284_; lean_object* v___x_4285_; 
v___x_4284_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4285_, 0, v___x_4284_);
return v___x_4285_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4(void){
_start:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4286_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4287_, 0, v___x_4286_);
return v___x_4287_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5(void){
_start:
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4288_ = l_Std_Http_Header_Name_contentLocation;
v___x_4289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4288_);
return v___x_4289_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6(void){
_start:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; 
v___x_4290_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4291_, 0, v___x_4290_);
return v___x_4291_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7(void){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; 
v___x_4292_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4292_);
return v___x_4293_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15(void){
_start:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; 
v___x_4308_ = l_Std_Http_Header_Name_contentLength;
v___x_4309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4308_);
return v___x_4309_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18(void){
_start:
{
lean_object* v___x_4314_; lean_object* v___x_4315_; 
v___x_4314_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4314_);
return v___x_4315_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4316_ = l_Std_Http_Header_Name_lastModified;
v___x_4317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4316_);
return v___x_4317_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20(void){
_start:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
v___x_4318_ = l_Std_Http_Header_Name_authorization;
v___x_4319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4318_);
return v___x_4319_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21(void){
_start:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; 
v___x_4320_ = l_Std_Http_Header_Name_contentType;
v___x_4321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4320_);
return v___x_4321_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22(void){
_start:
{
lean_object* v___x_4322_; lean_object* v___x_4323_; 
v___x_4322_ = l_Std_Http_Header_Name_keepAlive;
v___x_4323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4322_);
return v___x_4323_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23(void){
_start:
{
lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4324_ = l_Std_Http_Header_Name_setCookie;
v___x_4325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4324_);
return v___x_4325_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24(void){
_start:
{
lean_object* v___x_4326_; lean_object* v___x_4327_; 
v___x_4326_ = l_Std_Http_Header_Name_connection;
v___x_4327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4327_, 0, v___x_4326_);
return v___x_4327_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25(void){
_start:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; 
v___x_4328_ = l_Std_Http_Header_Name_userAgent;
v___x_4329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4329_, 0, v___x_4328_);
return v___x_4329_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27(void){
_start:
{
lean_object* v___x_4332_; lean_object* v___x_4333_; 
v___x_4332_ = l_Std_Http_Header_Name_location;
v___x_4333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4333_, 0, v___x_4332_);
return v___x_4333_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31(void){
_start:
{
lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4340_ = l_Std_Http_Header_Name_referer;
v___x_4341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4341_, 0, v___x_4340_);
return v___x_4341_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33(void){
_start:
{
lean_object* v___x_4344_; lean_object* v___x_4345_; 
v___x_4344_ = l_Std_Http_Header_Name_expect;
v___x_4345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4345_, 0, v___x_4344_);
return v___x_4345_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34(void){
_start:
{
lean_object* v___x_4346_; lean_object* v___x_4347_; 
v___x_4346_ = l_Std_Http_Header_Name_server;
v___x_4347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4347_, 0, v___x_4346_);
return v___x_4347_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35(void){
_start:
{
lean_object* v___x_4348_; lean_object* v___x_4349_; 
v___x_4348_ = l_Std_Http_Header_Name_origin;
v___x_4349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4349_, 0, v___x_4348_);
return v___x_4349_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36(void){
_start:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4350_ = l_Std_Http_Header_Name_cookie;
v___x_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4351_, 0, v___x_4350_);
return v___x_4351_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37(void){
_start:
{
lean_object* v___x_4352_; lean_object* v___x_4353_; 
v___x_4352_ = l_Std_Http_Header_Name_accept;
v___x_4353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4353_, 0, v___x_4352_);
return v___x_4353_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41(void){
_start:
{
lean_object* v___x_4360_; lean_object* v___x_4361_; 
v___x_4360_ = l_Std_Http_Header_Name_date;
v___x_4361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4361_, 0, v___x_4360_);
return v___x_4361_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42(void){
_start:
{
lean_object* v___x_4362_; lean_object* v___x_4363_; 
v___x_4362_ = l_Std_Http_Header_Name_host;
v___x_4363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4363_, 0, v___x_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object* v_a_4368_, lean_object* v_start_4369_, lean_object* v_n_4370_){
_start:
{
lean_object* v___x_4371_; uint8_t v___x_4372_; 
v___x_4371_ = lean_unsigned_to_nat(2u);
v___x_4372_ = lean_nat_dec_eq(v_n_4370_, v___x_4371_);
if (v___x_4372_ == 0)
{
lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4373_ = lean_unsigned_to_nat(3u);
v___x_4374_ = lean_nat_dec_eq(v_n_4370_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; uint8_t v___x_4376_; 
v___x_4375_ = lean_unsigned_to_nat(4u);
v___x_4376_ = lean_nat_dec_eq(v_n_4370_, v___x_4375_);
if (v___x_4376_ == 0)
{
lean_object* v___x_4377_; uint8_t v___x_4378_; 
v___x_4377_ = lean_unsigned_to_nat(5u);
v___x_4378_ = lean_nat_dec_eq(v_n_4370_, v___x_4377_);
if (v___x_4378_ == 0)
{
lean_object* v___x_4379_; uint8_t v___x_4380_; 
v___x_4379_ = lean_unsigned_to_nat(6u);
v___x_4380_ = lean_nat_dec_eq(v_n_4370_, v___x_4379_);
if (v___x_4380_ == 0)
{
lean_object* v___x_4381_; uint8_t v___x_4382_; 
v___x_4381_ = lean_unsigned_to_nat(7u);
v___x_4382_ = lean_nat_dec_eq(v_n_4370_, v___x_4381_);
if (v___x_4382_ == 0)
{
lean_object* v___x_4383_; uint8_t v___x_4384_; 
v___x_4383_ = lean_unsigned_to_nat(8u);
v___x_4384_ = lean_nat_dec_eq(v_n_4370_, v___x_4383_);
if (v___x_4384_ == 0)
{
lean_object* v___x_4385_; uint8_t v___x_4386_; 
v___x_4385_ = lean_unsigned_to_nat(10u);
v___x_4386_ = lean_nat_dec_eq(v_n_4370_, v___x_4385_);
if (v___x_4386_ == 0)
{
lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4387_ = lean_unsigned_to_nat(12u);
v___x_4388_ = lean_nat_dec_eq(v_n_4370_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4389_ = lean_unsigned_to_nat(13u);
v___x_4390_ = lean_nat_dec_eq(v_n_4370_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; uint8_t v___x_4392_; 
v___x_4391_ = lean_unsigned_to_nat(14u);
v___x_4392_ = lean_nat_dec_eq(v_n_4370_, v___x_4391_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4393_; uint8_t v___x_4394_; 
v___x_4393_ = lean_unsigned_to_nat(15u);
v___x_4394_ = lean_nat_dec_eq(v_n_4370_, v___x_4393_);
if (v___x_4394_ == 0)
{
lean_object* v___x_4395_; uint8_t v___x_4396_; 
v___x_4395_ = lean_unsigned_to_nat(16u);
v___x_4396_ = lean_nat_dec_eq(v_n_4370_, v___x_4395_);
if (v___x_4396_ == 0)
{
lean_object* v___x_4397_; uint8_t v___x_4398_; 
v___x_4397_ = lean_unsigned_to_nat(17u);
v___x_4398_ = lean_nat_dec_eq(v_n_4370_, v___x_4397_);
if (v___x_4398_ == 0)
{
lean_object* v___x_4399_; uint8_t v___x_4400_; 
v___x_4399_ = lean_unsigned_to_nat(19u);
v___x_4400_ = lean_nat_dec_eq(v_n_4370_, v___x_4399_);
if (v___x_4400_ == 0)
{
lean_object* v___x_4401_; uint8_t v___x_4402_; 
v___x_4401_ = lean_unsigned_to_nat(25u);
v___x_4402_ = lean_nat_dec_eq(v_n_4370_, v___x_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_box(0);
return v___x_4403_;
}
else
{
lean_object* v___x_4404_; uint8_t v___x_4405_; 
v___x_4404_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0));
v___x_4405_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4404_);
if (v___x_4405_ == 0)
{
lean_object* v___x_4406_; 
v___x_4406_ = lean_box(0);
return v___x_4406_;
}
else
{
lean_object* v___x_4407_; 
v___x_4407_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0));
return v___x_4407_;
}
}
}
else
{
lean_object* v___x_4408_; uint8_t v___x_4409_; 
v___x_4408_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4409_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4408_);
if (v___x_4409_ == 0)
{
lean_object* v___x_4410_; uint8_t v___x_4411_; 
v___x_4410_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0));
v___x_4411_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4410_);
if (v___x_4411_ == 0)
{
lean_object* v___x_4412_; 
v___x_4412_ = lean_box(0);
return v___x_4412_;
}
else
{
lean_object* v___x_4413_; 
v___x_4413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1));
return v___x_4413_;
}
}
else
{
lean_object* v___x_4414_; 
v___x_4414_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2);
return v___x_4414_;
}
}
}
else
{
lean_object* v___x_4415_; uint8_t v___x_4416_; 
v___x_4415_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4416_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; uint8_t v___x_4418_; 
v___x_4417_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4418_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4417_);
if (v___x_4418_ == 0)
{
lean_object* v___x_4419_; 
v___x_4419_ = lean_box(0);
return v___x_4419_;
}
else
{
lean_object* v___x_4420_; 
v___x_4420_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3);
return v___x_4420_;
}
}
else
{
lean_object* v___x_4421_; 
v___x_4421_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4);
return v___x_4421_;
}
}
}
else
{
lean_object* v___x_4422_; uint8_t v___x_4423_; 
v___x_4422_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4423_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4422_);
if (v___x_4423_ == 0)
{
lean_object* v___x_4424_; uint8_t v___x_4425_; 
v___x_4424_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4425_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4424_);
if (v___x_4425_ == 0)
{
lean_object* v___x_4426_; uint8_t v___x_4427_; 
v___x_4426_ = l_Std_Http_Header_Name_contentLocation;
v___x_4427_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4426_);
if (v___x_4427_ == 0)
{
lean_object* v___x_4428_; 
v___x_4428_ = lean_box(0);
return v___x_4428_;
}
else
{
lean_object* v___x_4429_; 
v___x_4429_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5);
return v___x_4429_;
}
}
else
{
lean_object* v___x_4430_; 
v___x_4430_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6);
return v___x_4430_;
}
}
else
{
lean_object* v___x_4431_; 
v___x_4431_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7);
return v___x_4431_;
}
}
}
else
{
lean_object* v___x_4432_; uint8_t v___x_4433_; 
v___x_4432_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0));
v___x_4433_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4432_);
if (v___x_4433_ == 0)
{
lean_object* v___x_4434_; uint8_t v___x_4435_; 
v___x_4434_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0));
v___x_4435_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4434_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; uint8_t v___x_4437_; 
v___x_4436_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0));
v___x_4437_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4436_);
if (v___x_4437_ == 0)
{
lean_object* v___x_4438_; 
v___x_4438_ = lean_box(0);
return v___x_4438_;
}
else
{
lean_object* v___x_4439_; 
v___x_4439_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8));
return v___x_4439_;
}
}
else
{
lean_object* v___x_4440_; 
v___x_4440_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9));
return v___x_4440_;
}
}
else
{
lean_object* v___x_4441_; 
v___x_4441_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10));
return v___x_4441_;
}
}
}
else
{
lean_object* v___x_4442_; uint8_t v___x_4443_; 
v___x_4442_ = l_Std_Http_Header_Name_contentLength;
v___x_4443_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4442_);
if (v___x_4443_ == 0)
{
lean_object* v___x_4444_; uint8_t v___x_4445_; 
v___x_4444_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0));
v___x_4445_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4444_);
if (v___x_4445_ == 0)
{
lean_object* v___x_4446_; uint8_t v___x_4447_; 
v___x_4446_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0));
v___x_4447_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4446_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; uint8_t v___x_4449_; 
v___x_4448_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0));
v___x_4449_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4448_);
if (v___x_4449_ == 0)
{
lean_object* v___x_4450_; uint8_t v___x_4451_; 
v___x_4450_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0));
v___x_4451_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4450_);
if (v___x_4451_ == 0)
{
lean_object* v___x_4452_; 
v___x_4452_ = lean_box(0);
return v___x_4452_;
}
else
{
lean_object* v___x_4453_; 
v___x_4453_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11));
return v___x_4453_;
}
}
else
{
lean_object* v___x_4454_; 
v___x_4454_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12));
return v___x_4454_;
}
}
else
{
lean_object* v___x_4455_; 
v___x_4455_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13));
return v___x_4455_;
}
}
else
{
lean_object* v___x_4456_; 
v___x_4456_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14));
return v___x_4456_;
}
}
else
{
lean_object* v___x_4457_; 
v___x_4457_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15);
return v___x_4457_;
}
}
}
else
{
lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4458_ = l_Std_Http_Header_Name_authorization;
v___x_4459_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4458_);
if (v___x_4459_ == 0)
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = l_Std_Http_Header_Name_lastModified;
v___x_4461_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; uint8_t v___x_4463_; 
v___x_4462_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4463_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4462_);
if (v___x_4463_ == 0)
{
lean_object* v___x_4464_; uint8_t v___x_4465_; 
v___x_4464_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_4465_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4464_);
if (v___x_4465_ == 0)
{
lean_object* v___x_4466_; uint8_t v___x_4467_; 
v___x_4466_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0));
v___x_4467_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4466_);
if (v___x_4467_ == 0)
{
lean_object* v___x_4468_; 
v___x_4468_ = lean_box(0);
return v___x_4468_;
}
else
{
lean_object* v___x_4469_; 
v___x_4469_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16));
return v___x_4469_;
}
}
else
{
lean_object* v___x_4470_; 
v___x_4470_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17));
return v___x_4470_;
}
}
else
{
lean_object* v___x_4471_; 
v___x_4471_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18);
return v___x_4471_;
}
}
else
{
lean_object* v___x_4472_; 
v___x_4472_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19);
return v___x_4472_;
}
}
else
{
lean_object* v___x_4473_; 
v___x_4473_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20);
return v___x_4473_;
}
}
}
else
{
lean_object* v___x_4474_; uint8_t v___x_4475_; 
v___x_4474_ = l_Std_Http_Header_Name_contentType;
v___x_4475_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4474_);
if (v___x_4475_ == 0)
{
lean_object* v___x_4476_; 
v___x_4476_ = lean_box(0);
return v___x_4476_;
}
else
{
lean_object* v___x_4477_; 
v___x_4477_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21);
return v___x_4477_;
}
}
}
else
{
lean_object* v___x_4478_; uint8_t v___x_4479_; 
v___x_4478_ = l_Std_Http_Header_Name_userAgent;
v___x_4479_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4478_);
if (v___x_4479_ == 0)
{
lean_object* v___x_4480_; uint8_t v___x_4481_; 
v___x_4480_ = l_Std_Http_Header_Name_connection;
v___x_4481_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4480_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = l_Std_Http_Header_Name_setCookie;
v___x_4483_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; uint8_t v___x_4485_; 
v___x_4484_ = l_Std_Http_Header_Name_keepAlive;
v___x_4485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4486_; 
v___x_4486_ = lean_box(0);
return v___x_4486_;
}
else
{
lean_object* v___x_4487_; 
v___x_4487_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22);
return v___x_4487_;
}
}
else
{
lean_object* v___x_4488_; 
v___x_4488_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23);
return v___x_4488_;
}
}
else
{
lean_object* v___x_4489_; 
v___x_4489_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24);
return v___x_4489_;
}
}
else
{
lean_object* v___x_4490_; 
v___x_4490_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25);
return v___x_4490_;
}
}
}
else
{
lean_object* v___x_4491_; uint8_t v___x_4492_; 
v___x_4491_ = l_Std_Http_Header_Name_location;
v___x_4492_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4491_);
if (v___x_4492_ == 0)
{
lean_object* v___x_4493_; uint8_t v___x_4494_; 
v___x_4493_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0));
v___x_4494_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4493_);
if (v___x_4494_ == 0)
{
lean_object* v___x_4495_; 
v___x_4495_ = lean_box(0);
return v___x_4495_;
}
else
{
lean_object* v___x_4496_; 
v___x_4496_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26));
return v___x_4496_;
}
}
else
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27);
return v___x_4497_;
}
}
}
else
{
lean_object* v___x_4498_; uint8_t v___x_4499_; 
v___x_4498_ = l_Std_Http_Header_Name_referer;
v___x_4499_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4498_);
if (v___x_4499_ == 0)
{
lean_object* v___x_4500_; uint8_t v___x_4501_; 
v___x_4500_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_4501_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4500_);
if (v___x_4501_ == 0)
{
lean_object* v___x_4502_; uint8_t v___x_4503_; 
v___x_4502_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_4503_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4502_);
if (v___x_4503_ == 0)
{
lean_object* v___x_4504_; uint8_t v___x_4505_; 
v___x_4504_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0));
v___x_4505_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4504_);
if (v___x_4505_ == 0)
{
lean_object* v___x_4506_; 
v___x_4506_ = lean_box(0);
return v___x_4506_;
}
else
{
lean_object* v___x_4507_; 
v___x_4507_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28));
return v___x_4507_;
}
}
else
{
lean_object* v___x_4508_; 
v___x_4508_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29));
return v___x_4508_;
}
}
else
{
lean_object* v___x_4509_; 
v___x_4509_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30));
return v___x_4509_;
}
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31);
return v___x_4510_;
}
}
}
else
{
lean_object* v___x_4511_; uint8_t v___x_4512_; 
v___x_4511_ = l_Std_Http_Header_Name_accept;
v___x_4512_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4511_);
if (v___x_4512_ == 0)
{
lean_object* v___x_4513_; uint8_t v___x_4514_; 
v___x_4513_ = l_Std_Http_Header_Name_cookie;
v___x_4514_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4513_);
if (v___x_4514_ == 0)
{
lean_object* v___x_4515_; uint8_t v___x_4516_; 
v___x_4515_ = l_Std_Http_Header_Name_origin;
v___x_4516_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4515_);
if (v___x_4516_ == 0)
{
lean_object* v___x_4517_; uint8_t v___x_4518_; 
v___x_4517_ = l_Std_Http_Header_Name_server;
v___x_4518_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4517_);
if (v___x_4518_ == 0)
{
lean_object* v___x_4519_; uint8_t v___x_4520_; 
v___x_4519_ = l_Std_Http_Header_Name_expect;
v___x_4520_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4519_);
if (v___x_4520_ == 0)
{
lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4521_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0));
v___x_4522_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4521_);
if (v___x_4522_ == 0)
{
lean_object* v___x_4523_; 
v___x_4523_ = lean_box(0);
return v___x_4523_;
}
else
{
lean_object* v___x_4524_; 
v___x_4524_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32));
return v___x_4524_;
}
}
else
{
lean_object* v___x_4525_; 
v___x_4525_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33);
return v___x_4525_;
}
}
else
{
lean_object* v___x_4526_; 
v___x_4526_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34);
return v___x_4526_;
}
}
else
{
lean_object* v___x_4527_; 
v___x_4527_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35);
return v___x_4527_;
}
}
else
{
lean_object* v___x_4528_; 
v___x_4528_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36);
return v___x_4528_;
}
}
else
{
lean_object* v___x_4529_; 
v___x_4529_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37);
return v___x_4529_;
}
}
}
else
{
lean_object* v___x_4530_; uint8_t v___x_4531_; 
v___x_4530_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0));
v___x_4531_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4530_);
if (v___x_4531_ == 0)
{
lean_object* v___x_4532_; 
v___x_4532_ = lean_box(0);
return v___x_4532_;
}
else
{
lean_object* v___x_4533_; 
v___x_4533_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38));
return v___x_4533_;
}
}
}
else
{
lean_object* v___x_4534_; uint8_t v___x_4535_; 
v___x_4534_ = l_Std_Http_Header_Name_host;
v___x_4535_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4534_);
if (v___x_4535_ == 0)
{
lean_object* v___x_4536_; uint8_t v___x_4537_; 
v___x_4536_ = l_Std_Http_Header_Name_date;
v___x_4537_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4536_);
if (v___x_4537_ == 0)
{
lean_object* v___x_4538_; uint8_t v___x_4539_; 
v___x_4538_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0));
v___x_4539_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4538_);
if (v___x_4539_ == 0)
{
lean_object* v___x_4540_; uint8_t v___x_4541_; 
v___x_4540_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0));
v___x_4541_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4540_);
if (v___x_4541_ == 0)
{
lean_object* v___x_4542_; 
v___x_4542_ = lean_box(0);
return v___x_4542_;
}
else
{
lean_object* v___x_4543_; 
v___x_4543_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39));
return v___x_4543_;
}
}
else
{
lean_object* v___x_4544_; 
v___x_4544_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40));
return v___x_4544_;
}
}
else
{
lean_object* v___x_4545_; 
v___x_4545_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41);
return v___x_4545_;
}
}
else
{
lean_object* v___x_4546_; 
v___x_4546_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42);
return v___x_4546_;
}
}
}
else
{
lean_object* v___x_4547_; uint8_t v___x_4548_; 
v___x_4547_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0));
v___x_4548_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4547_);
if (v___x_4548_ == 0)
{
lean_object* v___x_4549_; 
v___x_4549_ = lean_box(0);
return v___x_4549_;
}
else
{
lean_object* v___x_4550_; 
v___x_4550_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43));
return v___x_4550_;
}
}
}
else
{
lean_object* v___x_4551_; uint8_t v___x_4552_; 
v___x_4551_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_4552_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4368_, v_start_4369_, v___x_4551_);
if (v___x_4552_ == 0)
{
lean_object* v___x_4553_; 
v___x_4553_ = lean_box(0);
return v___x_4553_;
}
else
{
lean_object* v___x_4554_; 
v___x_4554_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44));
return v___x_4554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object* v_a_4555_, lean_object* v_start_4556_, lean_object* v_n_4557_){
_start:
{
lean_object* v_res_4558_; 
v_res_4558_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4555_, v_start_4556_, v_n_4557_);
lean_dec(v_n_4557_);
lean_dec(v_start_4556_);
lean_dec_ref(v_a_4555_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object* v_a_4559_, lean_object* v_start_4560_, lean_object* v_stop_4561_){
_start:
{
lean_object* v_n_4562_; lean_object* v___x_4563_; 
v_n_4562_ = lean_nat_sub(v_stop_4561_, v_start_4560_);
v___x_4563_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4559_, v_start_4560_, v_n_4562_);
lean_dec(v_n_4562_);
if (lean_obj_tag(v___x_4563_) == 0)
{
lean_object* v___x_4564_; lean_object* v___x_4565_; 
v___x_4564_ = l_ByteArray_extract(v_a_4559_, v_start_4560_, v_stop_4561_);
v___x_4565_ = l_Std_Http_Header_Name_ofAsciiBytes_x3f(v___x_4564_);
return v___x_4565_;
}
else
{
return v___x_4563_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object* v_a_4566_, lean_object* v_start_4567_, lean_object* v_stop_4568_){
_start:
{
lean_object* v_res_4569_; 
v_res_4569_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_a_4566_, v_start_4567_, v_stop_4568_);
lean_dec(v_stop_4568_);
lean_dec(v_start_4567_);
lean_dec_ref(v_a_4566_);
return v_res_4569_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object* v_a_4572_, lean_object* v_start_4573_, lean_object* v_stop_4574_){
_start:
{
lean_object* v_stop_x27_4575_; uint8_t v___x_4576_; 
lean_inc(v_stop_4574_);
v_stop_x27_4575_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_4572_, v_start_4573_, v_stop_4574_);
v___x_4576_ = lean_nat_dec_eq(v_stop_x27_4575_, v_start_4573_);
if (v___x_4576_ == 0)
{
lean_object* v___x_4577_; lean_object* v___x_4578_; 
v___x_4577_ = l_ByteArray_extract(v_a_4572_, v_start_4573_, v_stop_x27_4575_);
lean_dec(v_stop_x27_4575_);
lean_inc_ref(v___x_4577_);
v___x_4578_ = l_Std_Http_Header_Value_ofAsciiBytes_x3f(v___x_4577_);
if (lean_obj_tag(v___x_4578_) == 0)
{
uint8_t v___x_4579_; 
v___x_4579_ = lean_string_validate_utf8(v___x_4577_);
if (v___x_4579_ == 0)
{
lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; 
lean_dec_ref(v___x_4577_);
v___x_4580_ = l_ByteArray_extract(v_a_4572_, v_start_4573_, v_stop_4574_);
lean_dec(v_stop_4574_);
v___x_4581_ = lean_unsigned_to_nat(0u);
v___x_4582_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4583_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_4580_, v___x_4581_, v___x_4582_);
lean_dec_ref(v___x_4580_);
v___x_4584_ = lean_string_utf8_byte_size(v___x_4583_);
lean_inc_ref(v___x_4583_);
v___x_4585_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4583_);
lean_ctor_set(v___x_4585_, 1, v___x_4581_);
lean_ctor_set(v___x_4585_, 2, v___x_4584_);
v___x_4586_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_4585_, v___x_4584_);
lean_dec_ref_known(v___x_4585_, 3);
v___x_4587_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4587_, 0, v___x_4583_);
lean_ctor_set(v___x_4587_, 1, v___x_4581_);
lean_ctor_set(v___x_4587_, 2, v___x_4586_);
v___x_4588_ = l_String_Slice_toString(v___x_4587_);
lean_dec_ref_known(v___x_4587_, 3);
v___x_4589_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4588_);
return v___x_4589_;
}
else
{
lean_object* v___x_4590_; lean_object* v___x_4591_; 
lean_dec(v_stop_4574_);
v___x_4590_ = lean_string_from_utf8_unchecked(v___x_4577_);
v___x_4591_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4590_);
return v___x_4591_;
}
}
else
{
lean_dec_ref(v___x_4577_);
lean_dec(v_stop_4574_);
return v___x_4578_;
}
}
else
{
lean_object* v___x_4592_; 
lean_dec(v_stop_x27_4575_);
lean_dec(v_stop_4574_);
v___x_4592_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0));
return v___x_4592_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object* v_a_4593_, lean_object* v_start_4594_, lean_object* v_stop_4595_){
_start:
{
lean_object* v_res_4596_; 
v_res_4596_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_a_4593_, v_start_4594_, v_stop_4595_);
lean_dec(v_start_4594_);
lean_dec_ref(v_a_4593_);
return v_res_4596_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object* v_limits_4597_, lean_object* v_a_4598_){
_start:
{
lean_object* v_pos_4600_; lean_object* v_pos_4604_; lean_object* v_pos_4608_; lean_object* v___y_4612_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v_pos_4618_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___y_4672_; lean_object* v___y_4683_; lean_object* v___y_4684_; lean_object* v___y_4685_; lean_object* v___y_4686_; lean_object* v___y_4687_; lean_object* v___y_4695_; lean_object* v___y_4696_; lean_object* v___y_4697_; lean_object* v___y_4698_; lean_object* v___y_4699_; lean_object* v___y_4700_; lean_object* v___y_4709_; lean_object* v___y_4710_; lean_object* v___y_4711_; lean_object* v___y_4712_; lean_object* v_lower_4713_; lean_object* v_upper_4714_; lean_object* v___y_4720_; lean_object* v___y_4721_; lean_object* v___y_4722_; lean_object* v___y_4723_; lean_object* v___y_4724_; lean_object* v___y_4725_; lean_object* v___y_4728_; lean_object* v___y_4729_; lean_object* v___y_4730_; lean_object* v___y_4731_; lean_object* v___y_4732_; lean_object* v___y_4737_; lean_object* v___y_4738_; lean_object* v___y_4739_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4750_; lean_object* v___y_4751_; lean_object* v___y_4752_; lean_object* v___y_4753_; lean_object* v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4764_; lean_object* v___y_4765_; lean_object* v___y_4766_; lean_object* v_array_4767_; lean_object* v_idx_4768_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4775_; lean_object* v___y_4776_; lean_object* v___y_4777_; lean_object* v___y_4778_; lean_object* v___y_4788_; lean_object* v___y_4789_; lean_object* v___y_4790_; lean_object* v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; lean_object* v___y_4794_; lean_object* v___y_4801_; lean_object* v___y_4802_; lean_object* v___y_4803_; lean_object* v___y_4804_; lean_object* v___y_4805_; lean_object* v___y_4806_; lean_object* v___y_4807_; lean_object* v___y_4808_; lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4820_; lean_object* v_array_4821_; lean_object* v_idx_4822_; lean_object* v___y_4837_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v___y_4840_; lean_object* v___y_4841_; uint32_t v___y_4842_; lean_object* v___y_4843_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; lean_object* v___y_4852_; lean_object* v___y_4853_; uint32_t v___y_4854_; lean_object* v___y_4855_; lean_object* v___y_4861_; lean_object* v___y_4862_; lean_object* v___y_4863_; lean_object* v___y_4864_; lean_object* v___y_4865_; lean_object* v___y_4866_; lean_object* v_lower_4867_; lean_object* v_upper_4868_; lean_object* v___y_4911_; lean_object* v___y_4912_; lean_object* v___y_4913_; lean_object* v___y_4914_; lean_object* v___y_4915_; lean_object* v___y_4916_; lean_object* v___y_4917_; lean_object* v___y_4918_; lean_object* v___y_4921_; lean_object* v___y_4922_; lean_object* v___y_4923_; lean_object* v___y_4924_; lean_object* v___y_4925_; lean_object* v___y_4926_; lean_object* v___y_4927_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; lean_object* v___y_4943_; lean_object* v___y_4951_; lean_object* v___y_4952_; lean_object* v___y_4953_; lean_object* v___y_4954_; lean_object* v___y_4955_; lean_object* v___y_4956_; lean_object* v___y_4957_; lean_object* v___y_4958_; lean_object* v_pos_4967_; lean_object* v_pos_4977_; lean_object* v_array_4999_; lean_object* v_idx_5000_; lean_object* v___x_5001_; uint8_t v___x_5002_; 
v_array_4999_ = lean_ctor_get(v_a_4598_, 0);
v_idx_5000_ = lean_ctor_get(v_a_4598_, 1);
v___x_5001_ = lean_byte_array_size(v_array_4999_);
v___x_5002_ = lean_nat_dec_lt(v_idx_5000_, v___x_5001_);
if (v___x_5002_ == 0)
{
v_pos_4967_ = v_a_4598_;
goto v___jp_4966_;
}
else
{
uint8_t v___x_5003_; uint8_t v___x_5004_; uint8_t v___x_5005_; 
v___x_5003_ = lean_byte_array_fget(v_array_4999_, v_idx_5000_);
v___x_5004_ = 13;
v___x_5005_ = lean_uint8_dec_eq(v___x_5003_, v___x_5004_);
if (v___x_5005_ == 0)
{
uint8_t v___x_5006_; uint8_t v___x_5007_; 
v___x_5006_ = 10;
v___x_5007_ = lean_uint8_dec_eq(v___x_5003_, v___x_5006_);
if (v___x_5007_ == 0)
{
v_pos_4967_ = v_a_4598_;
goto v___jp_4966_;
}
else
{
v_pos_4977_ = v_a_4598_;
goto v___jp_4976_;
}
}
else
{
v_pos_4977_ = v_a_4598_;
goto v___jp_4976_;
}
}
v___jp_4599_:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; 
v___x_4601_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_4602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4602_, 0, v_pos_4600_);
lean_ctor_set(v___x_4602_, 1, v___x_4601_);
return v___x_4602_;
}
v___jp_4603_:
{
lean_object* v___x_4605_; lean_object* v___x_4606_; 
v___x_4605_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4606_, 0, v_pos_4604_);
lean_ctor_set(v___x_4606_, 1, v___x_4605_);
return v___x_4606_;
}
v___jp_4607_:
{
lean_object* v___x_4609_; lean_object* v___x_4610_; 
v___x_4609_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4610_, 0, v_pos_4608_);
lean_ctor_set(v___x_4610_, 1, v___x_4609_);
return v___x_4610_;
}
v___jp_4611_:
{
lean_object* v___x_4613_; lean_object* v___x_4614_; 
v___x_4613_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
v___x_4614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4614_, 0, v___y_4612_);
lean_ctor_set(v___x_4614_, 1, v___x_4613_);
return v___x_4614_;
}
v___jp_4615_:
{
lean_object* v___x_4619_; lean_object* v___x_4620_; 
lean_inc_ref(v___y_4617_);
v___x_4619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4619_, 0, v___y_4617_);
v___x_4620_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4597_, v___x_4619_, v_pos_4618_);
lean_dec_ref_known(v___x_4619_, 1);
if (lean_obj_tag(v___x_4620_) == 0)
{
lean_object* v_pos_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; 
v_pos_4621_ = lean_ctor_get(v___x_4620_, 0);
lean_inc(v_pos_4621_);
lean_dec_ref_known(v___x_4620_, 2);
v___x_4622_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4623_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4622_, v_pos_4621_);
if (lean_obj_tag(v___x_4623_) == 0)
{
lean_object* v_pos_4624_; lean_object* v___x_4626_; uint8_t v_isShared_4627_; uint8_t v_isSharedCheck_4648_; 
v_pos_4624_ = lean_ctor_get(v___x_4623_, 0);
v_isSharedCheck_4648_ = !lean_is_exclusive(v___x_4623_);
if (v_isSharedCheck_4648_ == 0)
{
lean_object* v_unused_4649_; 
v_unused_4649_ = lean_ctor_get(v___x_4623_, 1);
lean_dec(v_unused_4649_);
v___x_4626_ = v___x_4623_;
v_isShared_4627_ = v_isSharedCheck_4648_;
goto v_resetjp_4625_;
}
else
{
lean_inc(v_pos_4624_);
lean_dec(v___x_4623_);
v___x_4626_ = lean_box(0);
v_isShared_4627_ = v_isSharedCheck_4648_;
goto v_resetjp_4625_;
}
v_resetjp_4625_:
{
lean_object* v_byteArray_4628_; lean_object* v_start_4629_; lean_object* v_stop_4630_; lean_object* v___x_4631_; 
v_byteArray_4628_ = lean_ctor_get(v___y_4616_, 0);
lean_inc_ref(v_byteArray_4628_);
v_start_4629_ = lean_ctor_get(v___y_4616_, 1);
lean_inc(v_start_4629_);
v_stop_4630_ = lean_ctor_get(v___y_4616_, 2);
lean_inc(v_stop_4630_);
lean_dec_ref(v___y_4616_);
v___x_4631_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_byteArray_4628_, v_start_4629_, v_stop_4630_);
lean_dec(v_stop_4630_);
lean_dec(v_start_4629_);
if (lean_obj_tag(v___x_4631_) == 0)
{
lean_dec_ref(v_byteArray_4628_);
lean_del_object(v___x_4626_);
lean_dec_ref(v___y_4617_);
v___y_4612_ = v_pos_4624_;
goto v___jp_4611_;
}
else
{
lean_object* v_val_4632_; lean_object* v_start_4633_; lean_object* v_stop_4634_; lean_object* v___x_4635_; 
v_val_4632_ = lean_ctor_get(v___x_4631_, 0);
lean_inc(v_val_4632_);
lean_dec_ref_known(v___x_4631_, 1);
v_start_4633_ = lean_ctor_get(v___y_4617_, 1);
lean_inc(v_start_4633_);
v_stop_4634_ = lean_ctor_get(v___y_4617_, 2);
lean_inc(v_stop_4634_);
lean_dec_ref(v___y_4617_);
v___x_4635_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_byteArray_4628_, v_start_4633_, v_stop_4634_);
lean_dec(v_start_4633_);
lean_dec_ref(v_byteArray_4628_);
if (lean_obj_tag(v___x_4635_) == 0)
{
lean_dec(v_val_4632_);
lean_del_object(v___x_4626_);
v___y_4612_ = v_pos_4624_;
goto v___jp_4611_;
}
else
{
lean_object* v_val_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4647_; 
v_val_4636_ = lean_ctor_get(v___x_4635_, 0);
v_isSharedCheck_4647_ = !lean_is_exclusive(v___x_4635_);
if (v_isSharedCheck_4647_ == 0)
{
v___x_4638_ = v___x_4635_;
v_isShared_4639_ = v_isSharedCheck_4647_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_val_4636_);
lean_dec(v___x_4635_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4647_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v___x_4640_; lean_object* v___x_4642_; 
v___x_4640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4640_, 0, v_val_4632_);
lean_ctor_set(v___x_4640_, 1, v_val_4636_);
if (v_isShared_4639_ == 0)
{
lean_ctor_set(v___x_4638_, 0, v___x_4640_);
v___x_4642_ = v___x_4638_;
goto v_reusejp_4641_;
}
else
{
lean_object* v_reuseFailAlloc_4646_; 
v_reuseFailAlloc_4646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4646_, 0, v___x_4640_);
v___x_4642_ = v_reuseFailAlloc_4646_;
goto v_reusejp_4641_;
}
v_reusejp_4641_:
{
lean_object* v___x_4644_; 
if (v_isShared_4627_ == 0)
{
lean_ctor_set(v___x_4626_, 1, v___x_4642_);
v___x_4644_ = v___x_4626_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v_pos_4624_);
lean_ctor_set(v_reuseFailAlloc_4645_, 1, v___x_4642_);
v___x_4644_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
return v___x_4644_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_4650_; lean_object* v_err_4651_; lean_object* v___x_4653_; uint8_t v_isShared_4654_; uint8_t v_isSharedCheck_4658_; 
lean_dec_ref(v___y_4617_);
lean_dec_ref(v___y_4616_);
v_pos_4650_ = lean_ctor_get(v___x_4623_, 0);
v_err_4651_ = lean_ctor_get(v___x_4623_, 1);
v_isSharedCheck_4658_ = !lean_is_exclusive(v___x_4623_);
if (v_isSharedCheck_4658_ == 0)
{
v___x_4653_ = v___x_4623_;
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
else
{
lean_inc(v_err_4651_);
lean_inc(v_pos_4650_);
lean_dec(v___x_4623_);
v___x_4653_ = lean_box(0);
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
v_resetjp_4652_:
{
lean_object* v___x_4656_; 
if (v_isShared_4654_ == 0)
{
v___x_4656_ = v___x_4653_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4657_; 
v_reuseFailAlloc_4657_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4657_, 0, v_pos_4650_);
lean_ctor_set(v_reuseFailAlloc_4657_, 1, v_err_4651_);
v___x_4656_ = v_reuseFailAlloc_4657_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
return v___x_4656_;
}
}
}
}
else
{
lean_object* v_pos_4659_; lean_object* v_err_4660_; lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4667_; 
lean_dec_ref(v___y_4617_);
lean_dec_ref(v___y_4616_);
v_pos_4659_ = lean_ctor_get(v___x_4620_, 0);
v_err_4660_ = lean_ctor_get(v___x_4620_, 1);
v_isSharedCheck_4667_ = !lean_is_exclusive(v___x_4620_);
if (v_isSharedCheck_4667_ == 0)
{
v___x_4662_ = v___x_4620_;
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
else
{
lean_inc(v_err_4660_);
lean_inc(v_pos_4659_);
lean_dec(v___x_4620_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4667_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v___x_4665_; 
if (v_isShared_4663_ == 0)
{
v___x_4665_ = v___x_4662_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4666_; 
v_reuseFailAlloc_4666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4666_, 0, v_pos_4659_);
lean_ctor_set(v_reuseFailAlloc_4666_, 1, v_err_4660_);
v___x_4665_ = v_reuseFailAlloc_4666_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
return v___x_4665_;
}
}
}
}
v___jp_4668_:
{
lean_object* v___x_4673_; lean_object* v___x_4674_; uint8_t v___x_4675_; 
lean_inc(v___y_4669_);
lean_inc_ref(v___y_4670_);
v___x_4673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4673_, 0, v___y_4670_);
lean_ctor_set(v___x_4673_, 1, v___y_4669_);
v___x_4674_ = lean_byte_array_size(v___y_4670_);
v___x_4675_ = lean_nat_dec_lt(v___y_4669_, v___x_4674_);
if (v___x_4675_ == 0)
{
lean_dec_ref(v___y_4670_);
lean_dec(v___y_4669_);
v___y_4616_ = v___y_4671_;
v___y_4617_ = v___y_4672_;
v_pos_4618_ = v___x_4673_;
goto v___jp_4615_;
}
else
{
uint8_t v___x_4676_; uint32_t v___x_4677_; uint32_t v___x_4678_; uint8_t v___x_4679_; 
v___x_4676_ = lean_byte_array_fget(v___y_4670_, v___y_4669_);
lean_dec(v___y_4669_);
lean_dec_ref(v___y_4670_);
v___x_4677_ = lean_uint8_to_uint32(v___x_4676_);
v___x_4678_ = 32;
v___x_4679_ = lean_uint32_dec_eq(v___x_4677_, v___x_4678_);
if (v___x_4679_ == 0)
{
uint32_t v___x_4680_; uint8_t v___x_4681_; 
v___x_4680_ = 9;
v___x_4681_ = lean_uint32_dec_eq(v___x_4677_, v___x_4680_);
if (v___x_4681_ == 0)
{
v___y_4616_ = v___y_4671_;
v___y_4617_ = v___y_4672_;
v_pos_4618_ = v___x_4673_;
goto v___jp_4615_;
}
else
{
lean_dec_ref(v___y_4672_);
lean_dec_ref(v___y_4671_);
v_pos_4608_ = v___x_4673_;
goto v___jp_4607_;
}
}
else
{
lean_dec_ref(v___y_4672_);
lean_dec_ref(v___y_4671_);
v_pos_4608_ = v___x_4673_;
goto v___jp_4607_;
}
}
}
v___jp_4682_:
{
lean_object* v___x_4688_; uint8_t v___x_4689_; 
v___x_4688_ = lean_byte_array_size(v___y_4684_);
v___x_4689_ = lean_nat_dec_le(v___x_4688_, v___y_4687_);
if (v___x_4689_ == 0)
{
lean_dec(v___y_4683_);
v___y_4669_ = v___y_4687_;
v___y_4670_ = v___y_4684_;
v___y_4671_ = v___y_4685_;
v___y_4672_ = v___y_4686_;
goto v___jp_4668_;
}
else
{
uint8_t v___x_4690_; 
v___x_4690_ = lean_nat_dec_lt(v___y_4687_, v___y_4683_);
lean_dec(v___y_4683_);
if (v___x_4690_ == 0)
{
v___y_4669_ = v___y_4687_;
v___y_4670_ = v___y_4684_;
v___y_4671_ = v___y_4685_;
v___y_4672_ = v___y_4686_;
goto v___jp_4668_;
}
else
{
lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; 
lean_dec_ref(v___y_4686_);
lean_dec_ref(v___y_4685_);
v___x_4691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4691_, 0, v___y_4684_);
lean_ctor_set(v___x_4691_, 1, v___y_4687_);
v___x_4692_ = lean_box(0);
v___x_4693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4693_, 0, v___x_4691_);
lean_ctor_set(v___x_4693_, 1, v___x_4692_);
return v___x_4693_;
}
}
}
v___jp_4694_:
{
uint8_t v___x_4701_; 
v___x_4701_ = lean_nat_dec_le(v___y_4695_, v___y_4700_);
if (v___x_4701_ == 0)
{
lean_dec(v___y_4700_);
v___y_4683_ = v___y_4697_;
v___y_4684_ = v___y_4696_;
v___y_4685_ = v___y_4698_;
v___y_4686_ = v___y_4699_;
v___y_4687_ = v___y_4695_;
goto v___jp_4682_;
}
else
{
lean_object* v___x_4702_; uint8_t v___x_4703_; 
v___x_4702_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4703_ = lean_nat_dec_lt(v___y_4700_, v___x_4702_);
if (v___x_4703_ == 0)
{
lean_dec(v___y_4700_);
v___y_4683_ = v___y_4697_;
v___y_4684_ = v___y_4696_;
v___y_4685_ = v___y_4698_;
v___y_4686_ = v___y_4699_;
v___y_4687_ = v___y_4695_;
goto v___jp_4682_;
}
else
{
size_t v___x_4704_; size_t v___x_4705_; size_t v___x_4706_; lean_object* v___x_4707_; 
v___x_4704_ = lean_usize_of_nat(v___y_4695_);
lean_dec(v___y_4695_);
v___x_4705_ = lean_usize_of_nat(v___y_4700_);
lean_dec(v___y_4700_);
v___x_4706_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4696_, v___x_4704_, v___x_4705_);
v___x_4707_ = lean_usize_to_nat(v___x_4706_);
v___y_4683_ = v___y_4697_;
v___y_4684_ = v___y_4696_;
v___y_4685_ = v___y_4698_;
v___y_4686_ = v___y_4699_;
v___y_4687_ = v___x_4707_;
goto v___jp_4682_;
}
}
}
v___jp_4708_:
{
lean_object* v___x_4715_; lean_object* v_stop_4716_; lean_object* v___x_4717_; uint8_t v___x_4718_; 
lean_inc_ref(v___y_4710_);
v___x_4715_ = l_ByteArray_toByteSlice(v___y_4710_, v_lower_4713_, v_upper_4714_);
v_stop_4716_ = lean_nat_add(v___y_4709_, v___y_4711_);
v___x_4717_ = lean_byte_array_size(v___y_4710_);
v___x_4718_ = lean_nat_dec_le(v_stop_4716_, v___x_4717_);
if (v___x_4718_ == 0)
{
v___y_4695_ = v___y_4709_;
v___y_4696_ = v___y_4710_;
v___y_4697_ = v_stop_4716_;
v___y_4698_ = v___y_4712_;
v___y_4699_ = v___x_4715_;
v___y_4700_ = v___x_4717_;
goto v___jp_4694_;
}
else
{
lean_inc(v_stop_4716_);
v___y_4695_ = v___y_4709_;
v___y_4696_ = v___y_4710_;
v___y_4697_ = v_stop_4716_;
v___y_4698_ = v___y_4712_;
v___y_4699_ = v___x_4715_;
v___y_4700_ = v_stop_4716_;
goto v___jp_4694_;
}
}
v___jp_4719_:
{
uint8_t v___x_4726_; 
v___x_4726_ = lean_nat_dec_le(v___y_4720_, v___y_4723_);
if (v___x_4726_ == 0)
{
v___y_4709_ = v___y_4720_;
v___y_4710_ = v___y_4721_;
v___y_4711_ = v___y_4722_;
v___y_4712_ = v___y_4724_;
v_lower_4713_ = v___y_4725_;
v_upper_4714_ = v___y_4723_;
goto v___jp_4708_;
}
else
{
lean_dec(v___y_4723_);
lean_inc(v___y_4720_);
v___y_4709_ = v___y_4720_;
v___y_4710_ = v___y_4721_;
v___y_4711_ = v___y_4722_;
v___y_4712_ = v___y_4724_;
v_lower_4713_ = v___y_4725_;
v_upper_4714_ = v___y_4720_;
goto v___jp_4708_;
}
}
v___jp_4727_:
{
lean_object* v___x_4733_; lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4733_ = lean_unsigned_to_nat(0u);
v___x_4734_ = lean_byte_array_size(v___y_4729_);
v___x_4735_ = lean_nat_dec_le(v___y_4732_, v___x_4733_);
if (v___x_4735_ == 0)
{
v___y_4720_ = v___y_4728_;
v___y_4721_ = v___y_4729_;
v___y_4722_ = v___y_4730_;
v___y_4723_ = v___x_4734_;
v___y_4724_ = v___y_4731_;
v___y_4725_ = v___y_4732_;
goto v___jp_4719_;
}
else
{
lean_dec(v___y_4732_);
v___y_4720_ = v___y_4728_;
v___y_4721_ = v___y_4729_;
v___y_4722_ = v___y_4730_;
v___y_4723_ = v___x_4734_;
v___y_4724_ = v___y_4731_;
v___y_4725_ = v___x_4733_;
goto v___jp_4719_;
}
}
v___jp_4736_:
{
lean_object* v___x_4743_; uint8_t v___x_4744_; 
v___x_4743_ = lean_byte_array_size(v___y_4737_);
v___x_4744_ = lean_nat_dec_le(v___x_4743_, v___y_4742_);
if (v___x_4744_ == 0)
{
lean_dec(v___y_4739_);
v___y_4728_ = v___y_4742_;
v___y_4729_ = v___y_4737_;
v___y_4730_ = v___y_4738_;
v___y_4731_ = v___y_4740_;
v___y_4732_ = v___y_4741_;
goto v___jp_4727_;
}
else
{
uint8_t v___x_4745_; 
v___x_4745_ = lean_nat_dec_lt(v___y_4742_, v___y_4739_);
lean_dec(v___y_4739_);
if (v___x_4745_ == 0)
{
v___y_4728_ = v___y_4742_;
v___y_4729_ = v___y_4737_;
v___y_4730_ = v___y_4738_;
v___y_4731_ = v___y_4740_;
v___y_4732_ = v___y_4741_;
goto v___jp_4727_;
}
else
{
lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; 
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
v___x_4746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4746_, 0, v___y_4737_);
lean_ctor_set(v___x_4746_, 1, v___y_4742_);
v___x_4747_ = lean_box(0);
v___x_4748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4748_, 0, v___x_4746_);
lean_ctor_set(v___x_4748_, 1, v___x_4747_);
return v___x_4748_;
}
}
}
v___jp_4749_:
{
uint8_t v___x_4756_; 
v___x_4756_ = lean_nat_dec_le(v___y_4754_, v___y_4755_);
if (v___x_4756_ == 0)
{
lean_dec(v___y_4755_);
lean_inc(v___y_4754_);
v___y_4737_ = v___y_4750_;
v___y_4738_ = v___y_4751_;
v___y_4739_ = v___y_4752_;
v___y_4740_ = v___y_4753_;
v___y_4741_ = v___y_4754_;
v___y_4742_ = v___y_4754_;
goto v___jp_4736_;
}
else
{
lean_object* v___x_4757_; uint8_t v___x_4758_; 
v___x_4757_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4758_ = lean_nat_dec_lt(v___y_4755_, v___x_4757_);
if (v___x_4758_ == 0)
{
lean_dec(v___y_4755_);
lean_inc(v___y_4754_);
v___y_4737_ = v___y_4750_;
v___y_4738_ = v___y_4751_;
v___y_4739_ = v___y_4752_;
v___y_4740_ = v___y_4753_;
v___y_4741_ = v___y_4754_;
v___y_4742_ = v___y_4754_;
goto v___jp_4736_;
}
else
{
size_t v___x_4759_; size_t v___x_4760_; size_t v___x_4761_; lean_object* v___x_4762_; 
v___x_4759_ = lean_usize_of_nat(v___y_4754_);
v___x_4760_ = lean_usize_of_nat(v___y_4755_);
lean_dec(v___y_4755_);
v___x_4761_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_4750_, v___x_4759_, v___x_4760_);
v___x_4762_ = lean_usize_to_nat(v___x_4761_);
v___y_4737_ = v___y_4750_;
v___y_4738_ = v___y_4751_;
v___y_4739_ = v___y_4752_;
v___y_4740_ = v___y_4753_;
v___y_4741_ = v___y_4754_;
v___y_4742_ = v___x_4762_;
goto v___jp_4736_;
}
}
}
v___jp_4763_:
{
lean_object* v_stop_4769_; lean_object* v___x_4770_; uint8_t v___x_4771_; 
v_stop_4769_ = lean_nat_add(v_idx_4768_, v___y_4766_);
v___x_4770_ = lean_byte_array_size(v_array_4767_);
v___x_4771_ = lean_nat_dec_le(v_stop_4769_, v___x_4770_);
if (v___x_4771_ == 0)
{
v___y_4750_ = v_array_4767_;
v___y_4751_ = v___y_4764_;
v___y_4752_ = v_stop_4769_;
v___y_4753_ = v___y_4765_;
v___y_4754_ = v_idx_4768_;
v___y_4755_ = v___x_4770_;
goto v___jp_4749_;
}
else
{
lean_inc(v_stop_4769_);
v___y_4750_ = v_array_4767_;
v___y_4751_ = v___y_4764_;
v___y_4752_ = v_stop_4769_;
v___y_4753_ = v___y_4765_;
v___y_4754_ = v_idx_4768_;
v___y_4755_ = v_stop_4769_;
goto v___jp_4749_;
}
}
v___jp_4772_:
{
uint8_t v___x_4779_; 
v___x_4779_ = lean_nat_dec_lt(v___y_4776_, v___y_4775_);
lean_dec(v___y_4775_);
if (v___x_4779_ == 0)
{
v___y_4764_ = v___y_4774_;
v___y_4765_ = v___y_4777_;
v___y_4766_ = v___y_4778_;
v_array_4767_ = v___y_4773_;
v_idx_4768_ = v___y_4776_;
goto v___jp_4763_;
}
else
{
lean_object* v___x_4780_; uint8_t v___x_4781_; uint32_t v___x_4782_; uint32_t v___x_4783_; uint8_t v___x_4784_; 
lean_inc(v___y_4776_);
lean_inc_ref(v___y_4773_);
v___x_4780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4780_, 0, v___y_4773_);
lean_ctor_set(v___x_4780_, 1, v___y_4776_);
v___x_4781_ = lean_byte_array_fget(v___y_4773_, v___y_4776_);
v___x_4782_ = lean_uint8_to_uint32(v___x_4781_);
v___x_4783_ = 32;
v___x_4784_ = lean_uint32_dec_eq(v___x_4782_, v___x_4783_);
if (v___x_4784_ == 0)
{
uint32_t v___x_4785_; uint8_t v___x_4786_; 
v___x_4785_ = 9;
v___x_4786_ = lean_uint32_dec_eq(v___x_4782_, v___x_4785_);
if (v___x_4786_ == 0)
{
lean_dec_ref_known(v___x_4780_, 2);
v___y_4764_ = v___y_4774_;
v___y_4765_ = v___y_4777_;
v___y_4766_ = v___y_4778_;
v_array_4767_ = v___y_4773_;
v_idx_4768_ = v___y_4776_;
goto v___jp_4763_;
}
else
{
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4773_);
v_pos_4604_ = v___x_4780_;
goto v___jp_4603_;
}
}
else
{
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4773_);
v_pos_4604_ = v___x_4780_;
goto v___jp_4603_;
}
}
}
v___jp_4787_:
{
uint8_t v___x_4795_; 
v___x_4795_ = lean_nat_dec_le(v___y_4790_, v___y_4794_);
if (v___x_4795_ == 0)
{
lean_dec(v___y_4792_);
v___y_4773_ = v___y_4788_;
v___y_4774_ = v___y_4789_;
v___y_4775_ = v___y_4790_;
v___y_4776_ = v___y_4794_;
v___y_4777_ = v___y_4791_;
v___y_4778_ = v___y_4793_;
goto v___jp_4772_;
}
else
{
uint8_t v___x_4796_; 
v___x_4796_ = lean_nat_dec_lt(v___y_4794_, v___y_4792_);
lean_dec(v___y_4792_);
if (v___x_4796_ == 0)
{
v___y_4773_ = v___y_4788_;
v___y_4774_ = v___y_4789_;
v___y_4775_ = v___y_4790_;
v___y_4776_ = v___y_4794_;
v___y_4777_ = v___y_4791_;
v___y_4778_ = v___y_4793_;
goto v___jp_4772_;
}
else
{
lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; 
lean_dec_ref(v___y_4791_);
lean_dec(v___y_4790_);
v___x_4797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4797_, 0, v___y_4788_);
lean_ctor_set(v___x_4797_, 1, v___y_4794_);
v___x_4798_ = lean_box(0);
v___x_4799_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4799_, 0, v___x_4797_);
lean_ctor_set(v___x_4799_, 1, v___x_4798_);
return v___x_4799_;
}
}
}
v___jp_4800_:
{
uint8_t v___x_4809_; 
v___x_4809_ = lean_nat_dec_le(v___y_4806_, v___y_4808_);
if (v___x_4809_ == 0)
{
lean_dec(v___y_4808_);
v___y_4788_ = v___y_4801_;
v___y_4789_ = v___y_4802_;
v___y_4790_ = v___y_4803_;
v___y_4791_ = v___y_4804_;
v___y_4792_ = v___y_4805_;
v___y_4793_ = v___y_4807_;
v___y_4794_ = v___y_4806_;
goto v___jp_4787_;
}
else
{
lean_object* v___x_4810_; uint8_t v___x_4811_; 
v___x_4810_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4811_ = lean_nat_dec_lt(v___y_4808_, v___x_4810_);
if (v___x_4811_ == 0)
{
lean_dec(v___y_4808_);
v___y_4788_ = v___y_4801_;
v___y_4789_ = v___y_4802_;
v___y_4790_ = v___y_4803_;
v___y_4791_ = v___y_4804_;
v___y_4792_ = v___y_4805_;
v___y_4793_ = v___y_4807_;
v___y_4794_ = v___y_4806_;
goto v___jp_4787_;
}
else
{
size_t v___x_4812_; size_t v___x_4813_; size_t v___x_4814_; lean_object* v___x_4815_; 
v___x_4812_ = lean_usize_of_nat(v___y_4806_);
lean_dec(v___y_4806_);
v___x_4813_ = lean_usize_of_nat(v___y_4808_);
lean_dec(v___y_4808_);
v___x_4814_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4801_, v___x_4812_, v___x_4813_);
v___x_4815_ = lean_usize_to_nat(v___x_4814_);
v___y_4788_ = v___y_4801_;
v___y_4789_ = v___y_4802_;
v___y_4790_ = v___y_4803_;
v___y_4791_ = v___y_4804_;
v___y_4792_ = v___y_4805_;
v___y_4793_ = v___y_4807_;
v___y_4794_ = v___x_4815_;
goto v___jp_4787_;
}
}
}
v___jp_4816_:
{
lean_object* v___x_4823_; uint8_t v___x_4824_; 
v___x_4823_ = lean_byte_array_size(v_array_4821_);
v___x_4824_ = lean_nat_dec_lt(v_idx_4822_, v___x_4823_);
if (v___x_4824_ == 0)
{
lean_object* v___x_4825_; lean_object* v___x_4826_; 
lean_dec(v_idx_4822_);
lean_dec_ref(v_array_4821_);
lean_dec_ref(v___y_4818_);
v___x_4825_ = lean_box(0);
v___x_4826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4826_, 0, v___y_4820_);
lean_ctor_set(v___x_4826_, 1, v___x_4825_);
return v___x_4826_;
}
else
{
uint8_t v___x_4827_; uint8_t v_got_4828_; uint8_t v___x_4829_; 
v___x_4827_ = 58;
v_got_4828_ = lean_byte_array_fget(v_array_4821_, v_idx_4822_);
v___x_4829_ = lean_uint8_dec_eq(v_got_4828_, v___x_4827_);
if (v___x_4829_ == 0)
{
lean_object* v___x_4830_; lean_object* v___x_4831_; 
lean_dec(v_idx_4822_);
lean_dec_ref(v_array_4821_);
lean_dec_ref(v___y_4818_);
v___x_4830_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_4831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4831_, 0, v___y_4820_);
lean_ctor_set(v___x_4831_, 1, v___x_4830_);
return v___x_4831_;
}
else
{
lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v_stop_4834_; uint8_t v___x_4835_; 
lean_dec_ref(v___y_4820_);
v___x_4832_ = lean_unsigned_to_nat(1u);
v___x_4833_ = lean_nat_add(v_idx_4822_, v___x_4832_);
lean_dec(v_idx_4822_);
v_stop_4834_ = lean_nat_add(v___x_4833_, v___y_4817_);
v___x_4835_ = lean_nat_dec_le(v_stop_4834_, v___x_4823_);
if (v___x_4835_ == 0)
{
v___y_4801_ = v_array_4821_;
v___y_4802_ = v___y_4817_;
v___y_4803_ = v___x_4823_;
v___y_4804_ = v___y_4818_;
v___y_4805_ = v_stop_4834_;
v___y_4806_ = v___x_4833_;
v___y_4807_ = v___y_4819_;
v___y_4808_ = v___x_4823_;
goto v___jp_4800_;
}
else
{
lean_inc(v_stop_4834_);
v___y_4801_ = v_array_4821_;
v___y_4802_ = v___y_4817_;
v___y_4803_ = v___x_4823_;
v___y_4804_ = v___y_4818_;
v___y_4805_ = v_stop_4834_;
v___y_4806_ = v___x_4833_;
v___y_4807_ = v___y_4819_;
v___y_4808_ = v_stop_4834_;
goto v___jp_4800_;
}
}
}
}
v___jp_4836_:
{
uint32_t v___x_4844_; uint8_t v___x_4845_; 
v___x_4844_ = 97;
v___x_4845_ = lean_uint32_dec_le(v___x_4844_, v___y_4842_);
if (v___x_4845_ == 0)
{
v___y_4817_ = v___y_4839_;
v___y_4818_ = v___y_4841_;
v___y_4819_ = v___y_4843_;
v___y_4820_ = v___y_4838_;
v_array_4821_ = v___y_4837_;
v_idx_4822_ = v___y_4840_;
goto v___jp_4816_;
}
else
{
uint32_t v___x_4846_; uint8_t v___x_4847_; 
v___x_4846_ = 122;
v___x_4847_ = lean_uint32_dec_le(v___y_4842_, v___x_4846_);
if (v___x_4847_ == 0)
{
v___y_4817_ = v___y_4839_;
v___y_4818_ = v___y_4841_;
v___y_4819_ = v___y_4843_;
v___y_4820_ = v___y_4838_;
v_array_4821_ = v___y_4837_;
v_idx_4822_ = v___y_4840_;
goto v___jp_4816_;
}
else
{
lean_dec_ref(v___y_4841_);
lean_dec(v___y_4840_);
lean_dec_ref(v___y_4837_);
v_pos_4600_ = v___y_4838_;
goto v___jp_4599_;
}
}
}
v___jp_4848_:
{
uint32_t v___x_4856_; uint8_t v___x_4857_; 
v___x_4856_ = 65;
v___x_4857_ = lean_uint32_dec_le(v___x_4856_, v___y_4854_);
if (v___x_4857_ == 0)
{
v___y_4837_ = v___y_4849_;
v___y_4838_ = v___y_4850_;
v___y_4839_ = v___y_4852_;
v___y_4840_ = v___y_4851_;
v___y_4841_ = v___y_4853_;
v___y_4842_ = v___y_4854_;
v___y_4843_ = v___y_4855_;
goto v___jp_4836_;
}
else
{
uint32_t v___x_4858_; uint8_t v___x_4859_; 
v___x_4858_ = 90;
v___x_4859_ = lean_uint32_dec_le(v___y_4854_, v___x_4858_);
if (v___x_4859_ == 0)
{
v___y_4837_ = v___y_4849_;
v___y_4838_ = v___y_4850_;
v___y_4839_ = v___y_4852_;
v___y_4840_ = v___y_4851_;
v___y_4841_ = v___y_4853_;
v___y_4842_ = v___y_4854_;
v___y_4843_ = v___y_4855_;
goto v___jp_4836_;
}
else
{
lean_dec_ref(v___y_4853_);
lean_dec(v___y_4851_);
lean_dec_ref(v___y_4849_);
v_pos_4600_ = v___y_4850_;
goto v___jp_4599_;
}
}
}
v___jp_4860_:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; uint8_t v___x_4871_; 
lean_inc_ref(v___y_4861_);
v___x_4869_ = l_ByteArray_toByteSlice(v___y_4861_, v_lower_4867_, v_upper_4868_);
v___x_4870_ = l_ByteSlice_size(v___x_4869_);
v___x_4871_ = lean_nat_dec_eq(v___x_4870_, v___y_4862_);
lean_dec(v___x_4870_);
if (v___x_4871_ == 0)
{
v___y_4817_ = v___y_4865_;
v___y_4818_ = v___x_4869_;
v___y_4819_ = v___y_4866_;
v___y_4820_ = v___y_4863_;
v_array_4821_ = v___y_4861_;
v_idx_4822_ = v___y_4864_;
goto v___jp_4816_;
}
else
{
lean_object* v___x_4872_; uint8_t v___x_4873_; 
v___x_4872_ = lean_byte_array_size(v___y_4861_);
v___x_4873_ = lean_nat_dec_lt(v___y_4864_, v___x_4872_);
if (v___x_4873_ == 0)
{
v___y_4817_ = v___y_4865_;
v___y_4818_ = v___x_4869_;
v___y_4819_ = v___y_4866_;
v___y_4820_ = v___y_4863_;
v_array_4821_ = v___y_4861_;
v_idx_4822_ = v___y_4864_;
goto v___jp_4816_;
}
else
{
uint8_t v___x_4874_; uint32_t v___x_4875_; uint32_t v___x_4876_; uint8_t v___x_4877_; 
v___x_4874_ = lean_byte_array_fget(v___y_4861_, v___y_4864_);
v___x_4875_ = lean_uint8_to_uint32(v___x_4874_);
v___x_4876_ = 33;
v___x_4877_ = lean_uint32_dec_eq(v___x_4875_, v___x_4876_);
if (v___x_4877_ == 0)
{
uint32_t v___x_4878_; uint8_t v___x_4879_; 
v___x_4878_ = 35;
v___x_4879_ = lean_uint32_dec_eq(v___x_4875_, v___x_4878_);
if (v___x_4879_ == 0)
{
uint32_t v___x_4880_; uint8_t v___x_4881_; 
v___x_4880_ = 36;
v___x_4881_ = lean_uint32_dec_eq(v___x_4875_, v___x_4880_);
if (v___x_4881_ == 0)
{
uint32_t v___x_4882_; uint8_t v___x_4883_; 
v___x_4882_ = 37;
v___x_4883_ = lean_uint32_dec_eq(v___x_4875_, v___x_4882_);
if (v___x_4883_ == 0)
{
uint32_t v___x_4884_; uint8_t v___x_4885_; 
v___x_4884_ = 38;
v___x_4885_ = lean_uint32_dec_eq(v___x_4875_, v___x_4884_);
if (v___x_4885_ == 0)
{
uint32_t v___x_4886_; uint8_t v___x_4887_; 
v___x_4886_ = 39;
v___x_4887_ = lean_uint32_dec_eq(v___x_4875_, v___x_4886_);
if (v___x_4887_ == 0)
{
uint32_t v___x_4888_; uint8_t v___x_4889_; 
v___x_4888_ = 42;
v___x_4889_ = lean_uint32_dec_eq(v___x_4875_, v___x_4888_);
if (v___x_4889_ == 0)
{
uint32_t v___x_4890_; uint8_t v___x_4891_; 
v___x_4890_ = 43;
v___x_4891_ = lean_uint32_dec_eq(v___x_4875_, v___x_4890_);
if (v___x_4891_ == 0)
{
uint32_t v___x_4892_; uint8_t v___x_4893_; 
v___x_4892_ = 45;
v___x_4893_ = lean_uint32_dec_eq(v___x_4875_, v___x_4892_);
if (v___x_4893_ == 0)
{
uint32_t v___x_4894_; uint8_t v___x_4895_; 
v___x_4894_ = 46;
v___x_4895_ = lean_uint32_dec_eq(v___x_4875_, v___x_4894_);
if (v___x_4895_ == 0)
{
uint32_t v___x_4896_; uint8_t v___x_4897_; 
v___x_4896_ = 94;
v___x_4897_ = lean_uint32_dec_eq(v___x_4875_, v___x_4896_);
if (v___x_4897_ == 0)
{
uint32_t v___x_4898_; uint8_t v___x_4899_; 
v___x_4898_ = 95;
v___x_4899_ = lean_uint32_dec_eq(v___x_4875_, v___x_4898_);
if (v___x_4899_ == 0)
{
uint32_t v___x_4900_; uint8_t v___x_4901_; 
v___x_4900_ = 96;
v___x_4901_ = lean_uint32_dec_eq(v___x_4875_, v___x_4900_);
if (v___x_4901_ == 0)
{
uint32_t v___x_4902_; uint8_t v___x_4903_; 
v___x_4902_ = 124;
v___x_4903_ = lean_uint32_dec_eq(v___x_4875_, v___x_4902_);
if (v___x_4903_ == 0)
{
uint32_t v___x_4904_; uint8_t v___x_4905_; 
v___x_4904_ = 126;
v___x_4905_ = lean_uint32_dec_eq(v___x_4875_, v___x_4904_);
if (v___x_4905_ == 0)
{
uint32_t v___x_4906_; uint8_t v___x_4907_; 
v___x_4906_ = 48;
v___x_4907_ = lean_uint32_dec_le(v___x_4906_, v___x_4875_);
if (v___x_4907_ == 0)
{
v___y_4849_ = v___y_4861_;
v___y_4850_ = v___y_4863_;
v___y_4851_ = v___y_4864_;
v___y_4852_ = v___y_4865_;
v___y_4853_ = v___x_4869_;
v___y_4854_ = v___x_4875_;
v___y_4855_ = v___y_4866_;
goto v___jp_4848_;
}
else
{
uint32_t v___x_4908_; uint8_t v___x_4909_; 
v___x_4908_ = 57;
v___x_4909_ = lean_uint32_dec_le(v___x_4875_, v___x_4908_);
if (v___x_4909_ == 0)
{
v___y_4849_ = v___y_4861_;
v___y_4850_ = v___y_4863_;
v___y_4851_ = v___y_4864_;
v___y_4852_ = v___y_4865_;
v___y_4853_ = v___x_4869_;
v___y_4854_ = v___x_4875_;
v___y_4855_ = v___y_4866_;
goto v___jp_4848_;
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
else
{
lean_dec_ref(v___x_4869_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4861_);
v_pos_4600_ = v___y_4863_;
goto v___jp_4599_;
}
}
}
}
v___jp_4910_:
{
uint8_t v___x_4919_; 
v___x_4919_ = lean_nat_dec_le(v___y_4915_, v___y_4916_);
if (v___x_4919_ == 0)
{
v___y_4861_ = v___y_4911_;
v___y_4862_ = v___y_4912_;
v___y_4863_ = v___y_4913_;
v___y_4864_ = v___y_4915_;
v___y_4865_ = v___y_4914_;
v___y_4866_ = v___y_4917_;
v_lower_4867_ = v___y_4918_;
v_upper_4868_ = v___y_4916_;
goto v___jp_4860_;
}
else
{
lean_dec(v___y_4916_);
lean_inc(v___y_4915_);
v___y_4861_ = v___y_4911_;
v___y_4862_ = v___y_4912_;
v___y_4863_ = v___y_4913_;
v___y_4864_ = v___y_4915_;
v___y_4865_ = v___y_4914_;
v___y_4866_ = v___y_4917_;
v_lower_4867_ = v___y_4918_;
v_upper_4868_ = v___y_4915_;
goto v___jp_4860_;
}
}
v___jp_4920_:
{
uint8_t v___x_4928_; 
v___x_4928_ = lean_nat_dec_eq(v___y_4924_, v___y_4925_);
if (v___x_4928_ == 0)
{
lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; uint8_t v___x_4932_; 
lean_dec_ref(v___y_4926_);
lean_inc(v___y_4924_);
lean_inc_ref(v___y_4921_);
v___x_4929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4929_, 0, v___y_4921_);
lean_ctor_set(v___x_4929_, 1, v___y_4924_);
v___x_4930_ = lean_unsigned_to_nat(0u);
v___x_4931_ = lean_byte_array_size(v___y_4921_);
v___x_4932_ = lean_nat_dec_le(v___y_4925_, v___x_4930_);
if (v___x_4932_ == 0)
{
v___y_4911_ = v___y_4921_;
v___y_4912_ = v___y_4922_;
v___y_4913_ = v___x_4929_;
v___y_4914_ = v___y_4923_;
v___y_4915_ = v___y_4924_;
v___y_4916_ = v___x_4931_;
v___y_4917_ = v___y_4927_;
v___y_4918_ = v___y_4925_;
goto v___jp_4910_;
}
else
{
lean_dec(v___y_4925_);
v___y_4911_ = v___y_4921_;
v___y_4912_ = v___y_4922_;
v___y_4913_ = v___x_4929_;
v___y_4914_ = v___y_4923_;
v___y_4915_ = v___y_4924_;
v___y_4916_ = v___x_4931_;
v___y_4917_ = v___y_4927_;
v___y_4918_ = v___x_4930_;
goto v___jp_4910_;
}
}
else
{
lean_object* v___x_4933_; lean_object* v___x_4934_; 
lean_dec(v___y_4925_);
lean_dec(v___y_4924_);
lean_dec_ref(v___y_4921_);
v___x_4933_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4934_, 0, v___y_4926_);
lean_ctor_set(v___x_4934_, 1, v___x_4933_);
return v___x_4934_;
}
}
v___jp_4935_:
{
lean_object* v___x_4944_; uint8_t v___x_4945_; 
v___x_4944_ = lean_byte_array_size(v___y_4937_);
v___x_4945_ = lean_nat_dec_le(v___x_4944_, v___y_4943_);
if (v___x_4945_ == 0)
{
lean_dec(v___y_4936_);
v___y_4921_ = v___y_4937_;
v___y_4922_ = v___y_4938_;
v___y_4923_ = v___y_4939_;
v___y_4924_ = v___y_4943_;
v___y_4925_ = v___y_4940_;
v___y_4926_ = v___y_4942_;
v___y_4927_ = v___y_4941_;
goto v___jp_4920_;
}
else
{
uint8_t v___x_4946_; 
v___x_4946_ = lean_nat_dec_lt(v___y_4943_, v___y_4936_);
lean_dec(v___y_4936_);
if (v___x_4946_ == 0)
{
v___y_4921_ = v___y_4937_;
v___y_4922_ = v___y_4938_;
v___y_4923_ = v___y_4939_;
v___y_4924_ = v___y_4943_;
v___y_4925_ = v___y_4940_;
v___y_4926_ = v___y_4942_;
v___y_4927_ = v___y_4941_;
goto v___jp_4920_;
}
else
{
lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; 
lean_dec_ref(v___y_4942_);
lean_dec(v___y_4940_);
v___x_4947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4947_, 0, v___y_4937_);
lean_ctor_set(v___x_4947_, 1, v___y_4943_);
v___x_4948_ = lean_box(0);
v___x_4949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4949_, 0, v___x_4947_);
lean_ctor_set(v___x_4949_, 1, v___x_4948_);
return v___x_4949_;
}
}
}
v___jp_4950_:
{
uint8_t v___x_4959_; 
v___x_4959_ = lean_nat_dec_le(v___y_4955_, v___y_4958_);
if (v___x_4959_ == 0)
{
lean_dec(v___y_4958_);
lean_inc(v___y_4955_);
v___y_4936_ = v___y_4952_;
v___y_4937_ = v___y_4951_;
v___y_4938_ = v___y_4953_;
v___y_4939_ = v___y_4954_;
v___y_4940_ = v___y_4955_;
v___y_4941_ = v___y_4957_;
v___y_4942_ = v___y_4956_;
v___y_4943_ = v___y_4955_;
goto v___jp_4935_;
}
else
{
lean_object* v___x_4960_; uint8_t v___x_4961_; 
v___x_4960_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4961_ = lean_nat_dec_lt(v___y_4958_, v___x_4960_);
if (v___x_4961_ == 0)
{
lean_dec(v___y_4958_);
lean_inc(v___y_4955_);
v___y_4936_ = v___y_4952_;
v___y_4937_ = v___y_4951_;
v___y_4938_ = v___y_4953_;
v___y_4939_ = v___y_4954_;
v___y_4940_ = v___y_4955_;
v___y_4941_ = v___y_4957_;
v___y_4942_ = v___y_4956_;
v___y_4943_ = v___y_4955_;
goto v___jp_4935_;
}
else
{
size_t v___x_4962_; size_t v___x_4963_; size_t v___x_4964_; lean_object* v___x_4965_; 
v___x_4962_ = lean_usize_of_nat(v___y_4955_);
v___x_4963_ = lean_usize_of_nat(v___y_4958_);
lean_dec(v___y_4958_);
v___x_4964_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4951_, v___x_4962_, v___x_4963_);
v___x_4965_ = lean_usize_to_nat(v___x_4964_);
v___y_4936_ = v___y_4952_;
v___y_4937_ = v___y_4951_;
v___y_4938_ = v___y_4953_;
v___y_4939_ = v___y_4954_;
v___y_4940_ = v___y_4955_;
v___y_4941_ = v___y_4957_;
v___y_4942_ = v___y_4956_;
v___y_4943_ = v___x_4965_;
goto v___jp_4935_;
}
}
}
v___jp_4966_:
{
lean_object* v_maxHeaderNameLength_4968_; lean_object* v_maxHeaderValueLength_4969_; lean_object* v_maxSpaceSequence_4970_; lean_object* v_array_4971_; lean_object* v_idx_4972_; lean_object* v_stop_4973_; lean_object* v___x_4974_; uint8_t v___x_4975_; 
v_maxHeaderNameLength_4968_ = lean_ctor_get(v_limits_4597_, 8);
v_maxHeaderValueLength_4969_ = lean_ctor_get(v_limits_4597_, 9);
v_maxSpaceSequence_4970_ = lean_ctor_get(v_limits_4597_, 10);
v_array_4971_ = lean_ctor_get(v_pos_4967_, 0);
lean_inc_ref(v_array_4971_);
v_idx_4972_ = lean_ctor_get(v_pos_4967_, 1);
lean_inc(v_idx_4972_);
v_stop_4973_ = lean_nat_add(v_idx_4972_, v_maxHeaderNameLength_4968_);
v___x_4974_ = lean_byte_array_size(v_array_4971_);
v___x_4975_ = lean_nat_dec_le(v_stop_4973_, v___x_4974_);
if (v___x_4975_ == 0)
{
v___y_4951_ = v_array_4971_;
v___y_4952_ = v_stop_4973_;
v___y_4953_ = v_maxHeaderNameLength_4968_;
v___y_4954_ = v_maxSpaceSequence_4970_;
v___y_4955_ = v_idx_4972_;
v___y_4956_ = v_pos_4967_;
v___y_4957_ = v_maxHeaderValueLength_4969_;
v___y_4958_ = v___x_4974_;
goto v___jp_4950_;
}
else
{
lean_inc(v_stop_4973_);
v___y_4951_ = v_array_4971_;
v___y_4952_ = v_stop_4973_;
v___y_4953_ = v_maxHeaderNameLength_4968_;
v___y_4954_ = v_maxSpaceSequence_4970_;
v___y_4955_ = v_idx_4972_;
v___y_4956_ = v_pos_4967_;
v___y_4957_ = v_maxHeaderValueLength_4969_;
v___y_4958_ = v_stop_4973_;
goto v___jp_4950_;
}
}
v___jp_4976_:
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
v___x_4978_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4979_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4978_, v_pos_4977_);
if (lean_obj_tag(v___x_4979_) == 0)
{
lean_object* v_pos_4980_; lean_object* v___x_4982_; uint8_t v_isShared_4983_; uint8_t v_isSharedCheck_4988_; 
v_pos_4980_ = lean_ctor_get(v___x_4979_, 0);
v_isSharedCheck_4988_ = !lean_is_exclusive(v___x_4979_);
if (v_isSharedCheck_4988_ == 0)
{
lean_object* v_unused_4989_; 
v_unused_4989_ = lean_ctor_get(v___x_4979_, 1);
lean_dec(v_unused_4989_);
v___x_4982_ = v___x_4979_;
v_isShared_4983_ = v_isSharedCheck_4988_;
goto v_resetjp_4981_;
}
else
{
lean_inc(v_pos_4980_);
lean_dec(v___x_4979_);
v___x_4982_ = lean_box(0);
v_isShared_4983_ = v_isSharedCheck_4988_;
goto v_resetjp_4981_;
}
v_resetjp_4981_:
{
lean_object* v___x_4984_; lean_object* v___x_4986_; 
v___x_4984_ = lean_box(0);
if (v_isShared_4983_ == 0)
{
lean_ctor_set(v___x_4982_, 1, v___x_4984_);
v___x_4986_ = v___x_4982_;
goto v_reusejp_4985_;
}
else
{
lean_object* v_reuseFailAlloc_4987_; 
v_reuseFailAlloc_4987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4987_, 0, v_pos_4980_);
lean_ctor_set(v_reuseFailAlloc_4987_, 1, v___x_4984_);
v___x_4986_ = v_reuseFailAlloc_4987_;
goto v_reusejp_4985_;
}
v_reusejp_4985_:
{
return v___x_4986_;
}
}
}
else
{
lean_object* v_pos_4990_; lean_object* v_err_4991_; lean_object* v___x_4993_; uint8_t v_isShared_4994_; uint8_t v_isSharedCheck_4998_; 
v_pos_4990_ = lean_ctor_get(v___x_4979_, 0);
v_err_4991_ = lean_ctor_get(v___x_4979_, 1);
v_isSharedCheck_4998_ = !lean_is_exclusive(v___x_4979_);
if (v_isSharedCheck_4998_ == 0)
{
v___x_4993_ = v___x_4979_;
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
else
{
lean_inc(v_err_4991_);
lean_inc(v_pos_4990_);
lean_dec(v___x_4979_);
v___x_4993_ = lean_box(0);
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
v_resetjp_4992_:
{
lean_object* v___x_4996_; 
if (v_isShared_4994_ == 0)
{
v___x_4996_ = v___x_4993_;
goto v_reusejp_4995_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v_pos_4990_);
lean_ctor_set(v_reuseFailAlloc_4997_, 1, v_err_4991_);
v___x_4996_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4995_;
}
v_reusejp_4995_:
{
return v___x_4996_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object* v_limits_5008_, lean_object* v_a_5009_){
_start:
{
lean_object* v_res_5010_; 
v_res_5010_ = l_Std_Http_Protocol_H1_parseHeaderField(v_limits_5008_, v_a_5009_);
lean_dec_ref(v_limits_5008_);
return v_res_5010_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object* v_limits_5011_, lean_object* v_a_5012_){
_start:
{
lean_object* v___y_5014_; lean_object* v___y_5015_; lean_object* v_pos_5025_; lean_object* v_res_5026_; lean_object* v_pos_5055_; lean_object* v___y_5059_; lean_object* v___y_5060_; lean_object* v___y_5061_; lean_object* v___y_5072_; lean_object* v___y_5073_; lean_object* v___y_5074_; lean_object* v___y_5075_; lean_object* v___y_5083_; lean_object* v___y_5084_; lean_object* v___y_5085_; lean_object* v___y_5086_; lean_object* v___y_5087_; lean_object* v_pos_5096_; lean_object* v_maxHeaderValueLength_5099_; lean_object* v_maxSpaceSequence_5100_; lean_object* v_array_5102_; lean_object* v_idx_5103_; lean_object* v_res_5104_; lean_object* v___y_5109_; lean_object* v___y_5110_; lean_object* v_lower_5111_; lean_object* v_upper_5112_; lean_object* v___y_5118_; lean_object* v___y_5119_; lean_object* v___y_5120_; lean_object* v___y_5121_; lean_object* v___y_5122_; lean_object* v___y_5125_; lean_object* v___y_5126_; lean_object* v___y_5127_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___y_5135_; lean_object* v___y_5136_; lean_object* v___y_5146_; lean_object* v___y_5147_; lean_object* v___y_5148_; lean_object* v___y_5149_; lean_object* v_array_5158_; lean_object* v_idx_5159_; lean_object* v_array_5163_; lean_object* v_idx_5164_; lean_object* v___x_5166_; uint8_t v_isShared_5167_; uint8_t v_isSharedCheck_5201_; 
v_maxHeaderValueLength_5099_ = lean_ctor_get(v_limits_5011_, 9);
v_maxSpaceSequence_5100_ = lean_ctor_get(v_limits_5011_, 10);
v_array_5163_ = lean_ctor_get(v_a_5012_, 0);
v_idx_5164_ = lean_ctor_get(v_a_5012_, 1);
v_isSharedCheck_5201_ = !lean_is_exclusive(v_a_5012_);
if (v_isSharedCheck_5201_ == 0)
{
v___x_5166_ = v_a_5012_;
v_isShared_5167_ = v_isSharedCheck_5201_;
goto v_resetjp_5165_;
}
else
{
lean_inc(v_idx_5164_);
lean_inc(v_array_5163_);
lean_dec(v_a_5012_);
v___x_5166_ = lean_box(0);
v_isShared_5167_ = v_isSharedCheck_5201_;
goto v_resetjp_5165_;
}
v___jp_5013_:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
v___x_5016_ = lean_unsigned_to_nat(0u);
v___x_5017_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_5018_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___y_5015_, v___x_5016_, v___x_5017_);
lean_dec_ref(v___y_5015_);
v___x_5019_ = lean_string_utf8_byte_size(v___x_5018_);
v___x_5020_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5020_, 0, v___x_5018_);
lean_ctor_set(v___x_5020_, 1, v___x_5016_);
lean_ctor_set(v___x_5020_, 2, v___x_5019_);
v___x_5021_ = l_String_Slice_trimAscii(v___x_5020_);
v___x_5022_ = l_String_Slice_toString(v___x_5021_);
lean_dec_ref(v___x_5021_);
v___x_5023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5023_, 0, v___y_5014_);
lean_ctor_set(v___x_5023_, 1, v___x_5022_);
return v___x_5023_;
}
v___jp_5024_:
{
lean_object* v___x_5027_; 
v___x_5027_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_5011_, v_res_5026_, v_pos_5025_);
if (lean_obj_tag(v___x_5027_) == 0)
{
lean_object* v_pos_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; 
v_pos_5028_ = lean_ctor_get(v___x_5027_, 0);
lean_inc(v_pos_5028_);
lean_dec_ref_known(v___x_5027_, 2);
v___x_5029_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5030_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5029_, v_pos_5028_);
if (lean_obj_tag(v___x_5030_) == 0)
{
if (lean_obj_tag(v_res_5026_) == 0)
{
lean_object* v_pos_5031_; lean_object* v___x_5032_; 
v_pos_5031_ = lean_ctor_get(v___x_5030_, 0);
lean_inc(v_pos_5031_);
lean_dec_ref_known(v___x_5030_, 2);
v___x_5032_ = l_ByteArray_empty;
v___y_5014_ = v_pos_5031_;
v___y_5015_ = v___x_5032_;
goto v___jp_5013_;
}
else
{
lean_object* v_pos_5033_; lean_object* v_val_5034_; lean_object* v___x_5035_; 
v_pos_5033_ = lean_ctor_get(v___x_5030_, 0);
lean_inc(v_pos_5033_);
lean_dec_ref_known(v___x_5030_, 2);
v_val_5034_ = lean_ctor_get(v_res_5026_, 0);
lean_inc(v_val_5034_);
lean_dec_ref_known(v_res_5026_, 1);
v___x_5035_ = l_ByteSlice_toByteArray(v_val_5034_);
lean_dec(v_val_5034_);
v___y_5014_ = v_pos_5033_;
v___y_5015_ = v___x_5035_;
goto v___jp_5013_;
}
}
else
{
lean_object* v_pos_5036_; lean_object* v_err_5037_; lean_object* v___x_5039_; uint8_t v_isShared_5040_; uint8_t v_isSharedCheck_5044_; 
lean_dec(v_res_5026_);
v_pos_5036_ = lean_ctor_get(v___x_5030_, 0);
v_err_5037_ = lean_ctor_get(v___x_5030_, 1);
v_isSharedCheck_5044_ = !lean_is_exclusive(v___x_5030_);
if (v_isSharedCheck_5044_ == 0)
{
v___x_5039_ = v___x_5030_;
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
else
{
lean_inc(v_err_5037_);
lean_inc(v_pos_5036_);
lean_dec(v___x_5030_);
v___x_5039_ = lean_box(0);
v_isShared_5040_ = v_isSharedCheck_5044_;
goto v_resetjp_5038_;
}
v_resetjp_5038_:
{
lean_object* v___x_5042_; 
if (v_isShared_5040_ == 0)
{
v___x_5042_ = v___x_5039_;
goto v_reusejp_5041_;
}
else
{
lean_object* v_reuseFailAlloc_5043_; 
v_reuseFailAlloc_5043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5043_, 0, v_pos_5036_);
lean_ctor_set(v_reuseFailAlloc_5043_, 1, v_err_5037_);
v___x_5042_ = v_reuseFailAlloc_5043_;
goto v_reusejp_5041_;
}
v_reusejp_5041_:
{
return v___x_5042_;
}
}
}
}
else
{
lean_object* v_pos_5045_; lean_object* v_err_5046_; lean_object* v___x_5048_; uint8_t v_isShared_5049_; uint8_t v_isSharedCheck_5053_; 
lean_dec(v_res_5026_);
v_pos_5045_ = lean_ctor_get(v___x_5027_, 0);
v_err_5046_ = lean_ctor_get(v___x_5027_, 1);
v_isSharedCheck_5053_ = !lean_is_exclusive(v___x_5027_);
if (v_isSharedCheck_5053_ == 0)
{
v___x_5048_ = v___x_5027_;
v_isShared_5049_ = v_isSharedCheck_5053_;
goto v_resetjp_5047_;
}
else
{
lean_inc(v_err_5046_);
lean_inc(v_pos_5045_);
lean_dec(v___x_5027_);
v___x_5048_ = lean_box(0);
v_isShared_5049_ = v_isSharedCheck_5053_;
goto v_resetjp_5047_;
}
v_resetjp_5047_:
{
lean_object* v___x_5051_; 
if (v_isShared_5049_ == 0)
{
v___x_5051_ = v___x_5048_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5052_; 
v_reuseFailAlloc_5052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5052_, 0, v_pos_5045_);
lean_ctor_set(v_reuseFailAlloc_5052_, 1, v_err_5046_);
v___x_5051_ = v_reuseFailAlloc_5052_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
return v___x_5051_;
}
}
}
}
v___jp_5054_:
{
lean_object* v___x_5056_; lean_object* v___x_5057_; 
v___x_5056_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5057_, 0, v_pos_5055_);
lean_ctor_set(v___x_5057_, 1, v___x_5056_);
return v___x_5057_;
}
v___jp_5058_:
{
lean_object* v___x_5062_; lean_object* v___x_5063_; uint8_t v___x_5064_; 
lean_inc(v___y_5061_);
lean_inc_ref(v___y_5060_);
v___x_5062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5062_, 0, v___y_5060_);
lean_ctor_set(v___x_5062_, 1, v___y_5061_);
v___x_5063_ = lean_byte_array_size(v___y_5060_);
v___x_5064_ = lean_nat_dec_lt(v___y_5061_, v___x_5063_);
if (v___x_5064_ == 0)
{
lean_dec(v___y_5061_);
lean_dec_ref(v___y_5060_);
v_pos_5025_ = v___x_5062_;
v_res_5026_ = v___y_5059_;
goto v___jp_5024_;
}
else
{
uint8_t v___x_5065_; uint32_t v___x_5066_; uint32_t v___x_5067_; uint8_t v___x_5068_; 
v___x_5065_ = lean_byte_array_fget(v___y_5060_, v___y_5061_);
lean_dec(v___y_5061_);
lean_dec_ref(v___y_5060_);
v___x_5066_ = lean_uint8_to_uint32(v___x_5065_);
v___x_5067_ = 32;
v___x_5068_ = lean_uint32_dec_eq(v___x_5066_, v___x_5067_);
if (v___x_5068_ == 0)
{
uint32_t v___x_5069_; uint8_t v___x_5070_; 
v___x_5069_ = 9;
v___x_5070_ = lean_uint32_dec_eq(v___x_5066_, v___x_5069_);
if (v___x_5070_ == 0)
{
v_pos_5025_ = v___x_5062_;
v_res_5026_ = v___y_5059_;
goto v___jp_5024_;
}
else
{
lean_dec(v___y_5059_);
v_pos_5055_ = v___x_5062_;
goto v___jp_5054_;
}
}
else
{
lean_dec(v___y_5059_);
v_pos_5055_ = v___x_5062_;
goto v___jp_5054_;
}
}
}
v___jp_5071_:
{
lean_object* v___x_5076_; uint8_t v___x_5077_; 
v___x_5076_ = lean_byte_array_size(v___y_5074_);
v___x_5077_ = lean_nat_dec_le(v___x_5076_, v___y_5075_);
if (v___x_5077_ == 0)
{
lean_dec(v___y_5073_);
v___y_5059_ = v___y_5072_;
v___y_5060_ = v___y_5074_;
v___y_5061_ = v___y_5075_;
goto v___jp_5058_;
}
else
{
uint8_t v___x_5078_; 
v___x_5078_ = lean_nat_dec_lt(v___y_5075_, v___y_5073_);
lean_dec(v___y_5073_);
if (v___x_5078_ == 0)
{
v___y_5059_ = v___y_5072_;
v___y_5060_ = v___y_5074_;
v___y_5061_ = v___y_5075_;
goto v___jp_5058_;
}
else
{
lean_object* v___x_5079_; lean_object* v___x_5080_; lean_object* v___x_5081_; 
lean_dec(v___y_5072_);
v___x_5079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5079_, 0, v___y_5074_);
lean_ctor_set(v___x_5079_, 1, v___y_5075_);
v___x_5080_ = lean_box(0);
v___x_5081_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5081_, 0, v___x_5079_);
lean_ctor_set(v___x_5081_, 1, v___x_5080_);
return v___x_5081_;
}
}
}
v___jp_5082_:
{
uint8_t v___x_5088_; 
v___x_5088_ = lean_nat_dec_le(v___y_5086_, v___y_5087_);
if (v___x_5088_ == 0)
{
lean_dec(v___y_5087_);
v___y_5072_ = v___y_5083_;
v___y_5073_ = v___y_5084_;
v___y_5074_ = v___y_5085_;
v___y_5075_ = v___y_5086_;
goto v___jp_5071_;
}
else
{
lean_object* v___x_5089_; uint8_t v___x_5090_; 
v___x_5089_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5090_ = lean_nat_dec_lt(v___y_5087_, v___x_5089_);
if (v___x_5090_ == 0)
{
lean_dec(v___y_5087_);
v___y_5072_ = v___y_5083_;
v___y_5073_ = v___y_5084_;
v___y_5074_ = v___y_5085_;
v___y_5075_ = v___y_5086_;
goto v___jp_5071_;
}
else
{
size_t v___x_5091_; size_t v___x_5092_; size_t v___x_5093_; lean_object* v___x_5094_; 
v___x_5091_ = lean_usize_of_nat(v___y_5086_);
lean_dec(v___y_5086_);
v___x_5092_ = lean_usize_of_nat(v___y_5087_);
lean_dec(v___y_5087_);
v___x_5093_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5085_, v___x_5091_, v___x_5092_);
v___x_5094_ = lean_usize_to_nat(v___x_5093_);
v___y_5072_ = v___y_5083_;
v___y_5073_ = v___y_5084_;
v___y_5074_ = v___y_5085_;
v___y_5075_ = v___x_5094_;
goto v___jp_5071_;
}
}
}
v___jp_5095_:
{
lean_object* v___x_5097_; lean_object* v___x_5098_; 
v___x_5097_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5098_, 0, v_pos_5096_);
lean_ctor_set(v___x_5098_, 1, v___x_5097_);
return v___x_5098_;
}
v___jp_5101_:
{
lean_object* v_stop_5105_; lean_object* v___x_5106_; uint8_t v___x_5107_; 
v_stop_5105_ = lean_nat_add(v_idx_5103_, v_maxSpaceSequence_5100_);
v___x_5106_ = lean_byte_array_size(v_array_5102_);
v___x_5107_ = lean_nat_dec_le(v_stop_5105_, v___x_5106_);
if (v___x_5107_ == 0)
{
v___y_5083_ = v_res_5104_;
v___y_5084_ = v_stop_5105_;
v___y_5085_ = v_array_5102_;
v___y_5086_ = v_idx_5103_;
v___y_5087_ = v___x_5106_;
goto v___jp_5082_;
}
else
{
lean_inc(v_stop_5105_);
v___y_5083_ = v_res_5104_;
v___y_5084_ = v_stop_5105_;
v___y_5085_ = v_array_5102_;
v___y_5086_ = v_idx_5103_;
v___y_5087_ = v_stop_5105_;
goto v___jp_5082_;
}
}
v___jp_5108_:
{
lean_object* v_array_5113_; lean_object* v_idx_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v_array_5113_ = lean_ctor_get(v___y_5109_, 0);
lean_inc_ref(v_array_5113_);
v_idx_5114_ = lean_ctor_get(v___y_5109_, 1);
lean_inc(v_idx_5114_);
lean_dec_ref(v___y_5109_);
v___x_5115_ = l_ByteArray_toByteSlice(v___y_5110_, v_lower_5111_, v_upper_5112_);
v___x_5116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5116_, 0, v___x_5115_);
v_array_5102_ = v_array_5113_;
v_idx_5103_ = v_idx_5114_;
v_res_5104_ = v___x_5116_;
goto v___jp_5101_;
}
v___jp_5117_:
{
uint8_t v___x_5123_; 
v___x_5123_ = lean_nat_dec_le(v___y_5121_, v___y_5120_);
if (v___x_5123_ == 0)
{
lean_dec(v___y_5121_);
v___y_5109_ = v___y_5119_;
v___y_5110_ = v___y_5118_;
v_lower_5111_ = v___y_5122_;
v_upper_5112_ = v___y_5120_;
goto v___jp_5108_;
}
else
{
lean_dec(v___y_5120_);
v___y_5109_ = v___y_5119_;
v___y_5110_ = v___y_5118_;
v_lower_5111_ = v___y_5122_;
v_upper_5112_ = v___y_5121_;
goto v___jp_5108_;
}
}
v___jp_5124_:
{
lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; uint8_t v___x_5131_; 
lean_inc(v___y_5127_);
lean_inc_ref(v___y_5126_);
v___x_5128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5128_, 0, v___y_5126_);
lean_ctor_set(v___x_5128_, 1, v___y_5127_);
v___x_5129_ = lean_unsigned_to_nat(0u);
v___x_5130_ = lean_byte_array_size(v___y_5126_);
v___x_5131_ = lean_nat_dec_le(v___y_5125_, v___x_5129_);
if (v___x_5131_ == 0)
{
v___y_5118_ = v___y_5126_;
v___y_5119_ = v___x_5128_;
v___y_5120_ = v___x_5130_;
v___y_5121_ = v___y_5127_;
v___y_5122_ = v___y_5125_;
goto v___jp_5117_;
}
else
{
lean_dec(v___y_5125_);
v___y_5118_ = v___y_5126_;
v___y_5119_ = v___x_5128_;
v___y_5120_ = v___x_5130_;
v___y_5121_ = v___y_5127_;
v___y_5122_ = v___x_5129_;
goto v___jp_5117_;
}
}
v___jp_5132_:
{
lean_object* v___x_5137_; uint8_t v___x_5138_; 
v___x_5137_ = lean_byte_array_size(v___y_5134_);
v___x_5138_ = lean_nat_dec_le(v___x_5137_, v___y_5136_);
if (v___x_5138_ == 0)
{
lean_dec(v___y_5135_);
v___y_5125_ = v___y_5133_;
v___y_5126_ = v___y_5134_;
v___y_5127_ = v___y_5136_;
goto v___jp_5124_;
}
else
{
uint8_t v___x_5139_; 
v___x_5139_ = lean_nat_dec_lt(v___y_5136_, v___y_5135_);
lean_dec(v___y_5135_);
if (v___x_5139_ == 0)
{
v___y_5125_ = v___y_5133_;
v___y_5126_ = v___y_5134_;
v___y_5127_ = v___y_5136_;
goto v___jp_5124_;
}
else
{
uint8_t v___x_5140_; 
v___x_5140_ = lean_nat_dec_eq(v___y_5133_, v___y_5136_);
lean_dec(v___y_5133_);
if (v___x_5140_ == 0)
{
lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; 
v___x_5141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5141_, 0, v___y_5134_);
lean_ctor_set(v___x_5141_, 1, v___y_5136_);
v___x_5142_ = lean_box(0);
v___x_5143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5143_, 0, v___x_5141_);
lean_ctor_set(v___x_5143_, 1, v___x_5142_);
return v___x_5143_;
}
else
{
lean_object* v___x_5144_; 
v___x_5144_ = lean_box(0);
v_array_5102_ = v___y_5134_;
v_idx_5103_ = v___y_5136_;
v_res_5104_ = v___x_5144_;
goto v___jp_5101_;
}
}
}
}
v___jp_5145_:
{
uint8_t v___x_5150_; 
v___x_5150_ = lean_nat_dec_le(v___y_5146_, v___y_5149_);
if (v___x_5150_ == 0)
{
lean_dec(v___y_5149_);
lean_inc(v___y_5146_);
v___y_5133_ = v___y_5146_;
v___y_5134_ = v___y_5147_;
v___y_5135_ = v___y_5148_;
v___y_5136_ = v___y_5146_;
goto v___jp_5132_;
}
else
{
lean_object* v___x_5151_; uint8_t v___x_5152_; 
v___x_5151_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5152_ = lean_nat_dec_lt(v___y_5149_, v___x_5151_);
if (v___x_5152_ == 0)
{
lean_dec(v___y_5149_);
lean_inc(v___y_5146_);
v___y_5133_ = v___y_5146_;
v___y_5134_ = v___y_5147_;
v___y_5135_ = v___y_5148_;
v___y_5136_ = v___y_5146_;
goto v___jp_5132_;
}
else
{
size_t v___x_5153_; size_t v___x_5154_; size_t v___x_5155_; lean_object* v___x_5156_; 
v___x_5153_ = lean_usize_of_nat(v___y_5146_);
v___x_5154_ = lean_usize_of_nat(v___y_5149_);
lean_dec(v___y_5149_);
v___x_5155_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_5147_, v___x_5153_, v___x_5154_);
v___x_5156_ = lean_usize_to_nat(v___x_5155_);
v___y_5133_ = v___y_5146_;
v___y_5134_ = v___y_5147_;
v___y_5135_ = v___y_5148_;
v___y_5136_ = v___x_5156_;
goto v___jp_5132_;
}
}
}
v___jp_5157_:
{
lean_object* v_stop_5160_; lean_object* v___x_5161_; uint8_t v___x_5162_; 
v_stop_5160_ = lean_nat_add(v_idx_5159_, v_maxHeaderValueLength_5099_);
v___x_5161_ = lean_byte_array_size(v_array_5158_);
v___x_5162_ = lean_nat_dec_le(v_stop_5160_, v___x_5161_);
if (v___x_5162_ == 0)
{
v___y_5146_ = v_idx_5159_;
v___y_5147_ = v_array_5158_;
v___y_5148_ = v_stop_5160_;
v___y_5149_ = v___x_5161_;
goto v___jp_5145_;
}
else
{
lean_inc(v_stop_5160_);
v___y_5146_ = v_idx_5159_;
v___y_5147_ = v_array_5158_;
v___y_5148_ = v_stop_5160_;
v___y_5149_ = v_stop_5160_;
goto v___jp_5145_;
}
}
v_resetjp_5165_:
{
lean_object* v___y_5169_; lean_object* v_stop_5181_; lean_object* v___y_5183_; lean_object* v___y_5191_; lean_object* v___x_5199_; uint8_t v___x_5200_; 
v_stop_5181_ = lean_nat_add(v_idx_5164_, v_maxSpaceSequence_5100_);
v___x_5199_ = lean_byte_array_size(v_array_5163_);
v___x_5200_ = lean_nat_dec_le(v_stop_5181_, v___x_5199_);
if (v___x_5200_ == 0)
{
v___y_5191_ = v___x_5199_;
goto v___jp_5190_;
}
else
{
lean_inc(v_stop_5181_);
v___y_5191_ = v_stop_5181_;
goto v___jp_5190_;
}
v___jp_5168_:
{
lean_object* v___x_5170_; uint8_t v___x_5171_; 
v___x_5170_ = lean_byte_array_size(v_array_5163_);
v___x_5171_ = lean_nat_dec_lt(v___y_5169_, v___x_5170_);
if (v___x_5171_ == 0)
{
lean_del_object(v___x_5166_);
v_array_5158_ = v_array_5163_;
v_idx_5159_ = v___y_5169_;
goto v___jp_5157_;
}
else
{
lean_object* v___x_5173_; 
lean_inc(v___y_5169_);
lean_inc_ref(v_array_5163_);
if (v_isShared_5167_ == 0)
{
lean_ctor_set(v___x_5166_, 1, v___y_5169_);
v___x_5173_ = v___x_5166_;
goto v_reusejp_5172_;
}
else
{
lean_object* v_reuseFailAlloc_5180_; 
v_reuseFailAlloc_5180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5180_, 0, v_array_5163_);
lean_ctor_set(v_reuseFailAlloc_5180_, 1, v___y_5169_);
v___x_5173_ = v_reuseFailAlloc_5180_;
goto v_reusejp_5172_;
}
v_reusejp_5172_:
{
uint8_t v___x_5174_; uint32_t v___x_5175_; uint32_t v___x_5176_; uint8_t v___x_5177_; 
v___x_5174_ = lean_byte_array_fget(v_array_5163_, v___y_5169_);
v___x_5175_ = lean_uint8_to_uint32(v___x_5174_);
v___x_5176_ = 32;
v___x_5177_ = lean_uint32_dec_eq(v___x_5175_, v___x_5176_);
if (v___x_5177_ == 0)
{
uint32_t v___x_5178_; uint8_t v___x_5179_; 
v___x_5178_ = 9;
v___x_5179_ = lean_uint32_dec_eq(v___x_5175_, v___x_5178_);
if (v___x_5179_ == 0)
{
lean_dec_ref(v___x_5173_);
v_array_5158_ = v_array_5163_;
v_idx_5159_ = v___y_5169_;
goto v___jp_5157_;
}
else
{
lean_dec(v___y_5169_);
lean_dec_ref(v_array_5163_);
v_pos_5096_ = v___x_5173_;
goto v___jp_5095_;
}
}
else
{
lean_dec(v___y_5169_);
lean_dec_ref(v_array_5163_);
v_pos_5096_ = v___x_5173_;
goto v___jp_5095_;
}
}
}
}
v___jp_5182_:
{
lean_object* v___x_5184_; uint8_t v___x_5185_; 
v___x_5184_ = lean_byte_array_size(v_array_5163_);
v___x_5185_ = lean_nat_dec_le(v___x_5184_, v___y_5183_);
if (v___x_5185_ == 0)
{
lean_dec(v_stop_5181_);
v___y_5169_ = v___y_5183_;
goto v___jp_5168_;
}
else
{
uint8_t v___x_5186_; 
v___x_5186_ = lean_nat_dec_lt(v___y_5183_, v_stop_5181_);
lean_dec(v_stop_5181_);
if (v___x_5186_ == 0)
{
v___y_5169_ = v___y_5183_;
goto v___jp_5168_;
}
else
{
lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; 
lean_del_object(v___x_5166_);
v___x_5187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5187_, 0, v_array_5163_);
lean_ctor_set(v___x_5187_, 1, v___y_5183_);
v___x_5188_ = lean_box(0);
v___x_5189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5189_, 0, v___x_5187_);
lean_ctor_set(v___x_5189_, 1, v___x_5188_);
return v___x_5189_;
}
}
}
v___jp_5190_:
{
uint8_t v___x_5192_; 
v___x_5192_ = lean_nat_dec_le(v_idx_5164_, v___y_5191_);
if (v___x_5192_ == 0)
{
lean_dec(v___y_5191_);
v___y_5183_ = v_idx_5164_;
goto v___jp_5182_;
}
else
{
lean_object* v___x_5193_; uint8_t v___x_5194_; 
v___x_5193_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5194_ = lean_nat_dec_lt(v___y_5191_, v___x_5193_);
if (v___x_5194_ == 0)
{
lean_dec(v___y_5191_);
v___y_5183_ = v_idx_5164_;
goto v___jp_5182_;
}
else
{
size_t v___x_5195_; size_t v___x_5196_; size_t v___x_5197_; lean_object* v___x_5198_; 
v___x_5195_ = lean_usize_of_nat(v_idx_5164_);
lean_dec(v_idx_5164_);
v___x_5196_ = lean_usize_of_nat(v___y_5191_);
lean_dec(v___y_5191_);
v___x_5197_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5163_, v___x_5195_, v___x_5196_);
v___x_5198_ = lean_usize_to_nat(v___x_5197_);
v___y_5183_ = v___x_5198_;
goto v___jp_5182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object* v_limits_5202_, lean_object* v_a_5203_){
_start:
{
lean_object* v_res_5204_; 
v_res_5204_ = l_Std_Http_Protocol_H1_parseObsFoldContinuation(v_limits_5202_, v_a_5203_);
lean_dec_ref(v_limits_5202_);
return v_res_5204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object* v_a_5209_){
_start:
{
lean_object* v_array_5210_; lean_object* v_idx_5211_; lean_object* v___x_5212_; uint8_t v___x_5213_; 
v_array_5210_ = lean_ctor_get(v_a_5209_, 0);
v_idx_5211_ = lean_ctor_get(v_a_5209_, 1);
v___x_5212_ = lean_byte_array_size(v_array_5210_);
v___x_5213_ = lean_nat_dec_lt(v_idx_5211_, v___x_5212_);
if (v___x_5213_ == 0)
{
lean_object* v___x_5214_; lean_object* v___x_5215_; 
v___x_5214_ = lean_box(0);
v___x_5215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5215_, 0, v_a_5209_);
lean_ctor_set(v___x_5215_, 1, v___x_5214_);
return v___x_5215_;
}
else
{
uint8_t v___x_5216_; uint8_t v_got_5217_; uint8_t v___x_5218_; 
v___x_5216_ = 92;
v_got_5217_ = lean_byte_array_fget(v_array_5210_, v_idx_5211_);
v___x_5218_ = lean_uint8_dec_eq(v_got_5217_, v___x_5216_);
if (v___x_5218_ == 0)
{
lean_object* v___x_5219_; lean_object* v___x_5220_; 
v___x_5219_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1));
v___x_5220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5220_, 0, v_a_5209_);
lean_ctor_set(v___x_5220_, 1, v___x_5219_);
return v___x_5220_;
}
else
{
lean_object* v___x_5222_; uint8_t v_isShared_5223_; uint8_t v_isSharedCheck_5254_; 
lean_inc(v_idx_5211_);
lean_inc_ref(v_array_5210_);
v_isSharedCheck_5254_ = !lean_is_exclusive(v_a_5209_);
if (v_isSharedCheck_5254_ == 0)
{
lean_object* v_unused_5255_; lean_object* v_unused_5256_; 
v_unused_5255_ = lean_ctor_get(v_a_5209_, 1);
lean_dec(v_unused_5255_);
v_unused_5256_ = lean_ctor_get(v_a_5209_, 0);
lean_dec(v_unused_5256_);
v___x_5222_ = v_a_5209_;
v_isShared_5223_ = v_isSharedCheck_5254_;
goto v_resetjp_5221_;
}
else
{
lean_dec(v_a_5209_);
v___x_5222_ = lean_box(0);
v_isShared_5223_ = v_isSharedCheck_5254_;
goto v_resetjp_5221_;
}
v_resetjp_5221_:
{
lean_object* v___x_5224_; lean_object* v___x_5225_; uint8_t v___x_5226_; 
v___x_5224_ = lean_unsigned_to_nat(1u);
v___x_5225_ = lean_nat_add(v_idx_5211_, v___x_5224_);
lean_dec(v_idx_5211_);
v___x_5226_ = lean_nat_dec_lt(v___x_5225_, v___x_5212_);
if (v___x_5226_ == 0)
{
lean_object* v___x_5228_; 
if (v_isShared_5223_ == 0)
{
lean_ctor_set(v___x_5222_, 1, v___x_5225_);
v___x_5228_ = v___x_5222_;
goto v_reusejp_5227_;
}
else
{
lean_object* v_reuseFailAlloc_5231_; 
v_reuseFailAlloc_5231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5231_, 0, v_array_5210_);
lean_ctor_set(v_reuseFailAlloc_5231_, 1, v___x_5225_);
v___x_5228_ = v_reuseFailAlloc_5231_;
goto v_reusejp_5227_;
}
v_reusejp_5227_:
{
lean_object* v___x_5229_; lean_object* v___x_5230_; 
v___x_5229_ = lean_box(0);
v___x_5230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5230_, 0, v___x_5228_);
lean_ctor_set(v___x_5230_, 1, v___x_5229_);
return v___x_5230_;
}
}
else
{
uint8_t v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5235_; 
v___x_5232_ = lean_byte_array_fget(v_array_5210_, v___x_5225_);
v___x_5233_ = lean_nat_add(v___x_5225_, v___x_5224_);
lean_dec(v___x_5225_);
if (v_isShared_5223_ == 0)
{
lean_ctor_set(v___x_5222_, 1, v___x_5233_);
v___x_5235_ = v___x_5222_;
goto v_reusejp_5234_;
}
else
{
lean_object* v_reuseFailAlloc_5253_; 
v_reuseFailAlloc_5253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5253_, 0, v_array_5210_);
lean_ctor_set(v_reuseFailAlloc_5253_, 1, v___x_5233_);
v___x_5235_ = v_reuseFailAlloc_5253_;
goto v_reusejp_5234_;
}
v_reusejp_5234_:
{
lean_object* v___x_5236_; lean_object* v___x_5237_; uint32_t v___x_5238_; uint32_t v___x_5245_; uint8_t v___x_5246_; 
v___x_5236_ = lean_box(v___x_5232_);
lean_inc_ref(v___x_5235_);
v___x_5237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5237_, 0, v___x_5235_);
lean_ctor_set(v___x_5237_, 1, v___x_5236_);
v___x_5238_ = lean_uint8_to_uint32(v___x_5232_);
v___x_5245_ = 9;
v___x_5246_ = lean_uint32_dec_eq(v___x_5238_, v___x_5245_);
if (v___x_5246_ == 0)
{
uint32_t v___x_5247_; uint8_t v___x_5248_; 
v___x_5247_ = 32;
v___x_5248_ = lean_uint32_dec_eq(v___x_5238_, v___x_5247_);
if (v___x_5248_ == 0)
{
uint32_t v___x_5249_; uint8_t v___x_5250_; 
v___x_5249_ = 33;
v___x_5250_ = lean_uint32_dec_le(v___x_5249_, v___x_5238_);
if (v___x_5250_ == 0)
{
lean_dec_ref_known(v___x_5237_, 2);
goto v___jp_5239_;
}
else
{
uint32_t v___x_5251_; uint8_t v___x_5252_; 
v___x_5251_ = 126;
v___x_5252_ = lean_uint32_dec_le(v___x_5238_, v___x_5251_);
if (v___x_5252_ == 0)
{
lean_dec_ref_known(v___x_5237_, 2);
goto v___jp_5239_;
}
else
{
lean_dec_ref(v___x_5235_);
return v___x_5237_;
}
}
}
else
{
lean_dec_ref(v___x_5235_);
return v___x_5237_;
}
}
else
{
lean_dec_ref(v___x_5235_);
return v___x_5237_;
}
v___jp_5239_:
{
lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; 
v___x_5240_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5241_ = l_Char_quote(v___x_5238_);
v___x_5242_ = lean_string_append(v___x_5240_, v___x_5241_);
lean_dec_ref(v___x_5241_);
v___x_5243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5243_, 0, v___x_5242_);
v___x_5244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5244_, 0, v___x_5235_);
lean_ctor_set(v___x_5244_, 1, v___x_5243_);
return v___x_5244_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object* v_maxLength_5261_, lean_object* v_buf_5262_, lean_object* v_length_5263_, lean_object* v_a_5264_){
_start:
{
lean_object* v_array_5265_; lean_object* v_idx_5266_; lean_object* v___x_5267_; uint8_t v___x_5268_; 
v_array_5265_ = lean_ctor_get(v_a_5264_, 0);
v_idx_5266_ = lean_ctor_get(v_a_5264_, 1);
v___x_5267_ = lean_byte_array_size(v_array_5265_);
v___x_5268_ = lean_nat_dec_lt(v_idx_5266_, v___x_5267_);
if (v___x_5268_ == 0)
{
lean_object* v___x_5269_; lean_object* v___x_5270_; 
lean_dec(v_length_5263_);
lean_dec_ref(v_buf_5262_);
v___x_5269_ = lean_box(0);
v___x_5270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5270_, 0, v_a_5264_);
lean_ctor_set(v___x_5270_, 1, v___x_5269_);
return v___x_5270_;
}
else
{
lean_object* v___x_5272_; uint8_t v_isShared_5273_; uint8_t v_isSharedCheck_5347_; 
lean_inc(v_idx_5266_);
lean_inc_ref(v_array_5265_);
v_isSharedCheck_5347_ = !lean_is_exclusive(v_a_5264_);
if (v_isSharedCheck_5347_ == 0)
{
lean_object* v_unused_5348_; lean_object* v_unused_5349_; 
v_unused_5348_ = lean_ctor_get(v_a_5264_, 1);
lean_dec(v_unused_5348_);
v_unused_5349_ = lean_ctor_get(v_a_5264_, 0);
lean_dec(v_unused_5349_);
v___x_5272_ = v_a_5264_;
v_isShared_5273_ = v_isSharedCheck_5347_;
goto v_resetjp_5271_;
}
else
{
lean_dec(v_a_5264_);
v___x_5272_ = lean_box(0);
v_isShared_5273_ = v_isSharedCheck_5347_;
goto v_resetjp_5271_;
}
v_resetjp_5271_:
{
uint8_t v_c_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v_it_x27_5278_; 
v_c_5274_ = lean_byte_array_fget(v_array_5265_, v_idx_5266_);
v___x_5275_ = lean_unsigned_to_nat(1u);
v___x_5276_ = lean_nat_add(v_idx_5266_, v___x_5275_);
lean_dec(v_idx_5266_);
lean_inc(v___x_5276_);
lean_inc_ref(v_array_5265_);
if (v_isShared_5273_ == 0)
{
lean_ctor_set(v___x_5272_, 1, v___x_5276_);
v_it_x27_5278_ = v___x_5272_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5346_; 
v_reuseFailAlloc_5346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5346_, 0, v_array_5265_);
lean_ctor_set(v_reuseFailAlloc_5346_, 1, v___x_5276_);
v_it_x27_5278_ = v_reuseFailAlloc_5346_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
uint8_t v___x_5295_; uint8_t v___x_5296_; 
v___x_5295_ = 34;
v___x_5296_ = lean_uint8_dec_eq(v_c_5274_, v___x_5295_);
if (v___x_5296_ == 0)
{
uint8_t v___x_5297_; uint8_t v___x_5298_; 
v___x_5297_ = 92;
v___x_5298_ = lean_uint8_dec_eq(v_c_5274_, v___x_5297_);
if (v___x_5298_ == 0)
{
uint32_t v___x_5299_; uint32_t v___x_5305_; uint8_t v___x_5306_; 
lean_dec(v___x_5276_);
lean_dec_ref(v_array_5265_);
v___x_5299_ = lean_uint8_to_uint32(v_c_5274_);
v___x_5305_ = 9;
v___x_5306_ = lean_uint32_dec_eq(v___x_5299_, v___x_5305_);
if (v___x_5306_ == 0)
{
uint32_t v___x_5307_; uint8_t v___x_5308_; 
v___x_5307_ = 32;
v___x_5308_ = lean_uint32_dec_eq(v___x_5299_, v___x_5307_);
if (v___x_5308_ == 0)
{
uint32_t v___x_5309_; uint8_t v___x_5310_; 
v___x_5309_ = 33;
v___x_5310_ = lean_uint32_dec_eq(v___x_5299_, v___x_5309_);
if (v___x_5310_ == 0)
{
uint32_t v___x_5311_; uint8_t v___x_5312_; 
v___x_5311_ = 35;
v___x_5312_ = lean_uint32_dec_le(v___x_5311_, v___x_5299_);
if (v___x_5312_ == 0)
{
goto v___jp_5300_;
}
else
{
uint32_t v___x_5313_; uint8_t v___x_5314_; 
v___x_5313_ = 91;
v___x_5314_ = lean_uint32_dec_le(v___x_5299_, v___x_5313_);
if (v___x_5314_ == 0)
{
goto v___jp_5300_;
}
else
{
goto v___jp_5279_;
}
}
}
else
{
goto v___jp_5279_;
}
}
else
{
goto v___jp_5279_;
}
}
else
{
goto v___jp_5279_;
}
v___jp_5300_:
{
uint32_t v___x_5301_; uint8_t v___x_5302_; 
v___x_5301_ = 93;
v___x_5302_ = lean_uint32_dec_le(v___x_5301_, v___x_5299_);
if (v___x_5302_ == 0)
{
goto v___jp_5286_;
}
else
{
uint32_t v___x_5303_; uint8_t v___x_5304_; 
v___x_5303_ = 126;
v___x_5304_ = lean_uint32_dec_le(v___x_5299_, v___x_5303_);
if (v___x_5304_ == 0)
{
goto v___jp_5286_;
}
else
{
goto v___jp_5279_;
}
}
}
}
else
{
uint8_t v___x_5315_; 
v___x_5315_ = lean_nat_dec_lt(v___x_5276_, v___x_5267_);
if (v___x_5315_ == 0)
{
lean_object* v___x_5316_; lean_object* v___x_5317_; 
lean_dec(v___x_5276_);
lean_dec_ref(v_array_5265_);
lean_dec(v_length_5263_);
lean_dec_ref(v_buf_5262_);
v___x_5316_ = lean_box(0);
v___x_5317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5317_, 0, v_it_x27_5278_);
lean_ctor_set(v___x_5317_, 1, v___x_5316_);
return v___x_5317_;
}
else
{
uint8_t v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; uint32_t v___x_5328_; uint32_t v___x_5337_; uint8_t v___x_5338_; 
lean_dec_ref(v_it_x27_5278_);
v___x_5318_ = lean_byte_array_fget(v_array_5265_, v___x_5276_);
v___x_5319_ = lean_nat_add(v___x_5276_, v___x_5275_);
lean_dec(v___x_5276_);
v___x_5320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5320_, 0, v_array_5265_);
lean_ctor_set(v___x_5320_, 1, v___x_5319_);
v___x_5328_ = lean_uint8_to_uint32(v___x_5318_);
v___x_5337_ = 9;
v___x_5338_ = lean_uint32_dec_eq(v___x_5328_, v___x_5337_);
if (v___x_5338_ == 0)
{
uint32_t v___x_5339_; uint8_t v___x_5340_; 
v___x_5339_ = 32;
v___x_5340_ = lean_uint32_dec_eq(v___x_5328_, v___x_5339_);
if (v___x_5340_ == 0)
{
uint32_t v___x_5341_; uint8_t v___x_5342_; 
v___x_5341_ = 33;
v___x_5342_ = lean_uint32_dec_le(v___x_5341_, v___x_5328_);
if (v___x_5342_ == 0)
{
goto v___jp_5329_;
}
else
{
uint32_t v___x_5343_; uint8_t v___x_5344_; 
v___x_5343_ = 126;
v___x_5344_ = lean_uint32_dec_le(v___x_5328_, v___x_5343_);
if (v___x_5344_ == 0)
{
goto v___jp_5329_;
}
else
{
goto v___jp_5321_;
}
}
}
else
{
goto v___jp_5321_;
}
}
else
{
goto v___jp_5321_;
}
v___jp_5321_:
{
lean_object* v___x_5322_; uint8_t v___x_5323_; 
v___x_5322_ = lean_nat_add(v_length_5263_, v___x_5275_);
lean_dec(v_length_5263_);
v___x_5323_ = lean_nat_dec_lt(v_maxLength_5261_, v___x_5322_);
if (v___x_5323_ == 0)
{
lean_object* v___x_5324_; 
v___x_5324_ = lean_byte_array_push(v_buf_5262_, v___x_5318_);
v_buf_5262_ = v___x_5324_;
v_length_5263_ = v___x_5322_;
v_a_5264_ = v___x_5320_;
goto _start;
}
else
{
lean_object* v___x_5326_; lean_object* v___x_5327_; 
lean_dec(v___x_5322_);
lean_dec_ref(v_buf_5262_);
v___x_5326_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5327_, 0, v___x_5320_);
lean_ctor_set(v___x_5327_, 1, v___x_5326_);
return v___x_5327_;
}
}
v___jp_5329_:
{
uint8_t v___x_5330_; uint8_t v___x_5331_; 
v___x_5330_ = 128;
v___x_5331_ = lean_uint8_dec_le(v___x_5330_, v___x_5318_);
if (v___x_5331_ == 0)
{
lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; lean_object* v___x_5336_; 
lean_dec(v_length_5263_);
lean_dec_ref(v_buf_5262_);
v___x_5332_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5333_ = l_Char_quote(v___x_5328_);
v___x_5334_ = lean_string_append(v___x_5332_, v___x_5333_);
lean_dec_ref(v___x_5333_);
v___x_5335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5335_, 0, v___x_5334_);
v___x_5336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5336_, 0, v___x_5320_);
lean_ctor_set(v___x_5336_, 1, v___x_5335_);
return v___x_5336_;
}
else
{
goto v___jp_5321_;
}
}
}
}
}
else
{
lean_object* v___x_5345_; 
lean_dec(v___x_5276_);
lean_dec_ref(v_array_5265_);
lean_dec(v_length_5263_);
v___x_5345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5345_, 0, v_it_x27_5278_);
lean_ctor_set(v___x_5345_, 1, v_buf_5262_);
return v___x_5345_;
}
v___jp_5279_:
{
lean_object* v___x_5280_; uint8_t v___x_5281_; 
v___x_5280_ = lean_nat_add(v_length_5263_, v___x_5275_);
lean_dec(v_length_5263_);
v___x_5281_ = lean_nat_dec_lt(v_maxLength_5261_, v___x_5280_);
if (v___x_5281_ == 0)
{
lean_object* v___x_5282_; 
v___x_5282_ = lean_byte_array_push(v_buf_5262_, v_c_5274_);
v_buf_5262_ = v___x_5282_;
v_length_5263_ = v___x_5280_;
v_a_5264_ = v_it_x27_5278_;
goto _start;
}
else
{
lean_object* v___x_5284_; lean_object* v___x_5285_; 
lean_dec(v___x_5280_);
lean_dec_ref(v_buf_5262_);
v___x_5284_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5285_, 0, v_it_x27_5278_);
lean_ctor_set(v___x_5285_, 1, v___x_5284_);
return v___x_5285_;
}
}
v___jp_5286_:
{
uint8_t v___x_5287_; uint8_t v___x_5288_; 
v___x_5287_ = 128;
v___x_5288_ = lean_uint8_dec_le(v___x_5287_, v_c_5274_);
if (v___x_5288_ == 0)
{
lean_object* v___x_5289_; uint32_t v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; lean_object* v___x_5294_; 
lean_dec(v_length_5263_);
lean_dec_ref(v_buf_5262_);
v___x_5289_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2));
v___x_5290_ = lean_uint8_to_uint32(v_c_5274_);
v___x_5291_ = l_Char_quote(v___x_5290_);
v___x_5292_ = lean_string_append(v___x_5289_, v___x_5291_);
lean_dec_ref(v___x_5291_);
v___x_5293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5292_);
v___x_5294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5294_, 0, v_it_x27_5278_);
lean_ctor_set(v___x_5294_, 1, v___x_5293_);
return v___x_5294_;
}
else
{
goto v___jp_5279_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object* v_maxLength_5350_, lean_object* v_buf_5351_, lean_object* v_length_5352_, lean_object* v_a_5353_){
_start:
{
lean_object* v_res_5354_; 
v_res_5354_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5350_, v_buf_5351_, v_length_5352_, v_a_5353_);
lean_dec(v_maxLength_5350_);
return v_res_5354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object* v_maxLength_5358_, lean_object* v_a_5359_){
_start:
{
lean_object* v_array_5360_; lean_object* v_idx_5361_; lean_object* v___x_5362_; uint8_t v___x_5363_; 
v_array_5360_ = lean_ctor_get(v_a_5359_, 0);
v_idx_5361_ = lean_ctor_get(v_a_5359_, 1);
v___x_5362_ = lean_byte_array_size(v_array_5360_);
v___x_5363_ = lean_nat_dec_lt(v_idx_5361_, v___x_5362_);
if (v___x_5363_ == 0)
{
lean_object* v___x_5364_; lean_object* v___x_5365_; 
v___x_5364_ = lean_box(0);
v___x_5365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5365_, 0, v_a_5359_);
lean_ctor_set(v___x_5365_, 1, v___x_5364_);
return v___x_5365_;
}
else
{
uint8_t v___x_5366_; uint8_t v_got_5367_; uint8_t v___x_5368_; 
v___x_5366_ = 34;
v_got_5367_ = lean_byte_array_fget(v_array_5360_, v_idx_5361_);
v___x_5368_ = lean_uint8_dec_eq(v_got_5367_, v___x_5366_);
if (v___x_5368_ == 0)
{
lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___x_5369_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1));
v___x_5370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5370_, 0, v_a_5359_);
lean_ctor_set(v___x_5370_, 1, v___x_5369_);
return v___x_5370_;
}
else
{
lean_object* v___x_5372_; uint8_t v_isShared_5373_; uint8_t v_isSharedCheck_5382_; 
lean_inc(v_idx_5361_);
lean_inc_ref(v_array_5360_);
v_isSharedCheck_5382_ = !lean_is_exclusive(v_a_5359_);
if (v_isSharedCheck_5382_ == 0)
{
lean_object* v_unused_5383_; lean_object* v_unused_5384_; 
v_unused_5383_ = lean_ctor_get(v_a_5359_, 1);
lean_dec(v_unused_5383_);
v_unused_5384_ = lean_ctor_get(v_a_5359_, 0);
lean_dec(v_unused_5384_);
v___x_5372_ = v_a_5359_;
v_isShared_5373_ = v_isSharedCheck_5382_;
goto v_resetjp_5371_;
}
else
{
lean_dec(v_a_5359_);
v___x_5372_ = lean_box(0);
v_isShared_5373_ = v_isSharedCheck_5382_;
goto v_resetjp_5371_;
}
v_resetjp_5371_:
{
lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v___x_5377_; 
v___x_5374_ = lean_unsigned_to_nat(1u);
v___x_5375_ = lean_nat_add(v_idx_5361_, v___x_5374_);
lean_dec(v_idx_5361_);
if (v_isShared_5373_ == 0)
{
lean_ctor_set(v___x_5372_, 1, v___x_5375_);
v___x_5377_ = v___x_5372_;
goto v_reusejp_5376_;
}
else
{
lean_object* v_reuseFailAlloc_5381_; 
v_reuseFailAlloc_5381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5381_, 0, v_array_5360_);
lean_ctor_set(v_reuseFailAlloc_5381_, 1, v___x_5375_);
v___x_5377_ = v_reuseFailAlloc_5381_;
goto v_reusejp_5376_;
}
v_reusejp_5376_:
{
lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; 
v___x_5378_ = l_ByteArray_empty;
v___x_5379_ = lean_unsigned_to_nat(0u);
v___x_5380_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5358_, v___x_5378_, v___x_5379_, v___x_5377_);
return v___x_5380_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object* v_maxLength_5385_, lean_object* v_a_5386_){
_start:
{
lean_object* v_res_5387_; 
v_res_5387_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxLength_5385_, v_a_5386_);
lean_dec(v_maxLength_5385_);
return v_res_5387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object* v_limits_5397_, lean_object* v_a_5398_){
_start:
{
lean_object* v_pos_5400_; lean_object* v_pos_5404_; lean_object* v___y_5408_; lean_object* v_pos_5409_; lean_object* v___y_5415_; lean_object* v___y_5419_; lean_object* v_pos_5420_; lean_object* v_res_5421_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v_lower_5452_; lean_object* v_upper_5453_; lean_object* v___y_5461_; lean_object* v___y_5462_; lean_object* v___y_5463_; lean_object* v___y_5464_; lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v___y_5469_; lean_object* v___y_5470_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5482_; lean_object* v___y_5483_; lean_object* v___y_5484_; lean_object* v___y_5485_; lean_object* v___y_5486_; lean_object* v___y_5487_; lean_object* v___y_5495_; lean_object* v___y_5496_; lean_object* v___y_5497_; lean_object* v___y_5498_; lean_object* v___y_5499_; lean_object* v___y_5500_; lean_object* v_pos_5509_; lean_object* v_maxSpaceSequence_5512_; lean_object* v_maxChunkExtNameLength_5513_; lean_object* v_maxChunkExtValueLength_5514_; lean_object* v___y_5516_; lean_object* v_pos_5517_; lean_object* v___y_5524_; lean_object* v_pos_5525_; lean_object* v_array_5526_; lean_object* v_idx_5527_; lean_object* v___y_5558_; lean_object* v___y_5559_; lean_object* v___y_5560_; lean_object* v___y_5561_; lean_object* v___y_5571_; lean_object* v___y_5572_; lean_object* v___y_5573_; lean_object* v___y_5574_; lean_object* v___y_5575_; lean_object* v___y_5582_; lean_object* v___y_5583_; lean_object* v___y_5584_; lean_object* v___y_5585_; lean_object* v___y_5586_; lean_object* v___y_5587_; lean_object* v___y_5596_; lean_object* v___y_5597_; lean_object* v_pos_5598_; lean_object* v_array_5599_; lean_object* v_idx_5600_; lean_object* v___y_5613_; lean_object* v___y_5614_; lean_object* v___y_5615_; lean_object* v___y_5616_; lean_object* v___y_5627_; lean_object* v___y_5628_; lean_object* v___y_5629_; lean_object* v___y_5630_; lean_object* v___y_5631_; lean_object* v___y_5639_; lean_object* v___y_5640_; lean_object* v___y_5641_; lean_object* v___y_5642_; lean_object* v___y_5643_; lean_object* v___y_5644_; lean_object* v_pos_5653_; lean_object* v_res_5654_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v_lower_5685_; lean_object* v_upper_5686_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; lean_object* v___y_5697_; lean_object* v___y_5698_; lean_object* v___y_5701_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; lean_object* v___y_5713_; lean_object* v___y_5714_; lean_object* v___y_5715_; lean_object* v___y_5716_; lean_object* v___y_5717_; lean_object* v___y_5725_; lean_object* v___y_5726_; lean_object* v___y_5727_; lean_object* v___y_5728_; lean_object* v___y_5729_; lean_object* v_pos_5738_; lean_object* v_array_5739_; lean_object* v_idx_5740_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5757_; lean_object* v___y_5758_; lean_object* v___y_5759_; lean_object* v___y_5760_; lean_object* v___y_5767_; lean_object* v___y_5768_; lean_object* v___y_5769_; lean_object* v___y_5770_; lean_object* v___y_5771_; lean_object* v_array_5779_; lean_object* v_idx_5780_; lean_object* v___x_5782_; uint8_t v_isShared_5783_; uint8_t v_isSharedCheck_5833_; 
v_maxSpaceSequence_5512_ = lean_ctor_get(v_limits_5397_, 10);
v_maxChunkExtNameLength_5513_ = lean_ctor_get(v_limits_5397_, 13);
v_maxChunkExtValueLength_5514_ = lean_ctor_get(v_limits_5397_, 14);
v_array_5779_ = lean_ctor_get(v_a_5398_, 0);
v_idx_5780_ = lean_ctor_get(v_a_5398_, 1);
v_isSharedCheck_5833_ = !lean_is_exclusive(v_a_5398_);
if (v_isSharedCheck_5833_ == 0)
{
v___x_5782_ = v_a_5398_;
v_isShared_5783_ = v_isSharedCheck_5833_;
goto v_resetjp_5781_;
}
else
{
lean_inc(v_idx_5780_);
lean_inc(v_array_5779_);
lean_dec(v_a_5398_);
v___x_5782_ = lean_box(0);
v_isShared_5783_ = v_isSharedCheck_5833_;
goto v_resetjp_5781_;
}
v___jp_5399_:
{
lean_object* v___x_5401_; lean_object* v___x_5402_; 
v___x_5401_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5402_, 0, v_pos_5400_);
lean_ctor_set(v___x_5402_, 1, v___x_5401_);
return v___x_5402_;
}
v___jp_5403_:
{
lean_object* v___x_5405_; lean_object* v___x_5406_; 
v___x_5405_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5406_, 0, v_pos_5404_);
lean_ctor_set(v___x_5406_, 1, v___x_5405_);
return v___x_5406_;
}
v___jp_5407_:
{
lean_object* v___x_5410_; lean_object* v___x_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; 
v___x_5410_ = lean_box(0);
v___x_5411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5411_, 0, v___y_5408_);
lean_ctor_set(v___x_5411_, 1, v___x_5410_);
v___x_5412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5412_, 0, v___x_5411_);
v___x_5413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5413_, 0, v_pos_5409_);
lean_ctor_set(v___x_5413_, 1, v___x_5412_);
return v___x_5413_;
}
v___jp_5414_:
{
lean_object* v___x_5416_; lean_object* v___x_5417_; 
v___x_5416_ = lean_box(0);
v___x_5417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5417_, 0, v___y_5415_);
lean_ctor_set(v___x_5417_, 1, v___x_5416_);
return v___x_5417_;
}
v___jp_5418_:
{
lean_object* v___x_5422_; 
v___x_5422_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5421_, v_pos_5420_);
lean_dec(v_res_5421_);
if (lean_obj_tag(v___x_5422_) == 0)
{
lean_object* v_pos_5423_; lean_object* v_res_5424_; lean_object* v___x_5426_; uint8_t v_isShared_5427_; uint8_t v_isSharedCheck_5438_; 
v_pos_5423_ = lean_ctor_get(v___x_5422_, 0);
v_res_5424_ = lean_ctor_get(v___x_5422_, 1);
v_isSharedCheck_5438_ = !lean_is_exclusive(v___x_5422_);
if (v_isSharedCheck_5438_ == 0)
{
v___x_5426_ = v___x_5422_;
v_isShared_5427_ = v_isSharedCheck_5438_;
goto v_resetjp_5425_;
}
else
{
lean_inc(v_res_5424_);
lean_inc(v_pos_5423_);
lean_dec(v___x_5422_);
v___x_5426_ = lean_box(0);
v_isShared_5427_ = v_isSharedCheck_5438_;
goto v_resetjp_5425_;
}
v_resetjp_5425_:
{
lean_object* v___x_5428_; 
v___x_5428_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v_res_5424_);
if (lean_obj_tag(v___x_5428_) == 1)
{
lean_object* v___x_5429_; lean_object* v___x_5430_; lean_object* v___x_5432_; 
v___x_5429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5429_, 0, v___y_5419_);
lean_ctor_set(v___x_5429_, 1, v___x_5428_);
v___x_5430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5430_, 0, v___x_5429_);
if (v_isShared_5427_ == 0)
{
lean_ctor_set(v___x_5426_, 1, v___x_5430_);
v___x_5432_ = v___x_5426_;
goto v_reusejp_5431_;
}
else
{
lean_object* v_reuseFailAlloc_5433_; 
v_reuseFailAlloc_5433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5433_, 0, v_pos_5423_);
lean_ctor_set(v_reuseFailAlloc_5433_, 1, v___x_5430_);
v___x_5432_ = v_reuseFailAlloc_5433_;
goto v_reusejp_5431_;
}
v_reusejp_5431_:
{
return v___x_5432_;
}
}
else
{
lean_object* v___x_5434_; lean_object* v___x_5436_; 
lean_dec(v___x_5428_);
lean_dec_ref(v___y_5419_);
v___x_5434_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1));
if (v_isShared_5427_ == 0)
{
lean_ctor_set_tag(v___x_5426_, 1);
lean_ctor_set(v___x_5426_, 1, v___x_5434_);
v___x_5436_ = v___x_5426_;
goto v_reusejp_5435_;
}
else
{
lean_object* v_reuseFailAlloc_5437_; 
v_reuseFailAlloc_5437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5437_, 0, v_pos_5423_);
lean_ctor_set(v_reuseFailAlloc_5437_, 1, v___x_5434_);
v___x_5436_ = v_reuseFailAlloc_5437_;
goto v_reusejp_5435_;
}
v_reusejp_5435_:
{
return v___x_5436_;
}
}
}
}
else
{
lean_object* v_pos_5439_; lean_object* v_err_5440_; lean_object* v___x_5442_; uint8_t v_isShared_5443_; uint8_t v_isSharedCheck_5447_; 
lean_dec_ref(v___y_5419_);
v_pos_5439_ = lean_ctor_get(v___x_5422_, 0);
v_err_5440_ = lean_ctor_get(v___x_5422_, 1);
v_isSharedCheck_5447_ = !lean_is_exclusive(v___x_5422_);
if (v_isSharedCheck_5447_ == 0)
{
v___x_5442_ = v___x_5422_;
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
else
{
lean_inc(v_err_5440_);
lean_inc(v_pos_5439_);
lean_dec(v___x_5422_);
v___x_5442_ = lean_box(0);
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
v_resetjp_5441_:
{
lean_object* v___x_5445_; 
if (v_isShared_5443_ == 0)
{
v___x_5445_ = v___x_5442_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5446_; 
v_reuseFailAlloc_5446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5446_, 0, v_pos_5439_);
lean_ctor_set(v_reuseFailAlloc_5446_, 1, v_err_5440_);
v___x_5445_ = v_reuseFailAlloc_5446_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
return v___x_5445_;
}
}
}
}
v___jp_5448_:
{
lean_object* v___x_5454_; lean_object* v___x_5455_; uint8_t v___x_5456_; 
v___x_5454_ = l_ByteArray_toByteSlice(v___y_5449_, v_lower_5452_, v_upper_5453_);
v___x_5455_ = l_ByteSlice_toByteArray(v___x_5454_);
lean_dec_ref(v___x_5454_);
v___x_5456_ = lean_string_validate_utf8(v___x_5455_);
if (v___x_5456_ == 0)
{
lean_object* v___x_5457_; 
lean_dec_ref(v___x_5455_);
v___x_5457_ = lean_box(0);
v___y_5419_ = v___y_5451_;
v_pos_5420_ = v___y_5450_;
v_res_5421_ = v___x_5457_;
goto v___jp_5418_;
}
else
{
lean_object* v___x_5458_; lean_object* v___x_5459_; 
v___x_5458_ = lean_string_from_utf8_unchecked(v___x_5455_);
v___x_5459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5459_, 0, v___x_5458_);
v___y_5419_ = v___y_5451_;
v_pos_5420_ = v___y_5450_;
v_res_5421_ = v___x_5459_;
goto v___jp_5418_;
}
}
v___jp_5460_:
{
uint8_t v___x_5467_; 
v___x_5467_ = lean_nat_dec_le(v___y_5463_, v___y_5461_);
if (v___x_5467_ == 0)
{
lean_dec(v___y_5463_);
v___y_5449_ = v___y_5462_;
v___y_5450_ = v___y_5464_;
v___y_5451_ = v___y_5465_;
v_lower_5452_ = v___y_5466_;
v_upper_5453_ = v___y_5461_;
goto v___jp_5448_;
}
else
{
lean_dec(v___y_5461_);
v___y_5449_ = v___y_5462_;
v___y_5450_ = v___y_5464_;
v___y_5451_ = v___y_5465_;
v_lower_5452_ = v___y_5466_;
v_upper_5453_ = v___y_5463_;
goto v___jp_5448_;
}
}
v___jp_5468_:
{
uint8_t v___x_5474_; 
v___x_5474_ = lean_nat_dec_eq(v___y_5470_, v___y_5473_);
if (v___x_5474_ == 0)
{
lean_object* v___x_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; uint8_t v___x_5478_; 
lean_dec_ref(v___y_5472_);
lean_inc(v___y_5470_);
lean_inc_ref(v___y_5469_);
v___x_5475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5475_, 0, v___y_5469_);
lean_ctor_set(v___x_5475_, 1, v___y_5470_);
v___x_5476_ = lean_unsigned_to_nat(0u);
v___x_5477_ = lean_byte_array_size(v___y_5469_);
v___x_5478_ = lean_nat_dec_le(v___y_5473_, v___x_5476_);
if (v___x_5478_ == 0)
{
v___y_5461_ = v___x_5477_;
v___y_5462_ = v___y_5469_;
v___y_5463_ = v___y_5470_;
v___y_5464_ = v___x_5475_;
v___y_5465_ = v___y_5471_;
v___y_5466_ = v___y_5473_;
goto v___jp_5460_;
}
else
{
lean_dec(v___y_5473_);
v___y_5461_ = v___x_5477_;
v___y_5462_ = v___y_5469_;
v___y_5463_ = v___y_5470_;
v___y_5464_ = v___x_5475_;
v___y_5465_ = v___y_5471_;
v___y_5466_ = v___x_5476_;
goto v___jp_5460_;
}
}
else
{
lean_object* v___x_5479_; lean_object* v___x_5480_; 
lean_dec(v___y_5473_);
lean_dec_ref(v___y_5471_);
lean_dec(v___y_5470_);
lean_dec_ref(v___y_5469_);
v___x_5479_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5480_, 0, v___y_5472_);
lean_ctor_set(v___x_5480_, 1, v___x_5479_);
return v___x_5480_;
}
}
v___jp_5481_:
{
lean_object* v___x_5488_; uint8_t v___x_5489_; 
v___x_5488_ = lean_byte_array_size(v___y_5482_);
v___x_5489_ = lean_nat_dec_le(v___x_5488_, v___y_5487_);
if (v___x_5489_ == 0)
{
lean_dec(v___y_5484_);
v___y_5469_ = v___y_5482_;
v___y_5470_ = v___y_5487_;
v___y_5471_ = v___y_5483_;
v___y_5472_ = v___y_5486_;
v___y_5473_ = v___y_5485_;
goto v___jp_5468_;
}
else
{
uint8_t v___x_5490_; 
v___x_5490_ = lean_nat_dec_lt(v___y_5487_, v___y_5484_);
lean_dec(v___y_5484_);
if (v___x_5490_ == 0)
{
v___y_5469_ = v___y_5482_;
v___y_5470_ = v___y_5487_;
v___y_5471_ = v___y_5483_;
v___y_5472_ = v___y_5486_;
v___y_5473_ = v___y_5485_;
goto v___jp_5468_;
}
else
{
lean_object* v___x_5491_; lean_object* v___x_5492_; lean_object* v___x_5493_; 
lean_dec_ref(v___y_5486_);
lean_dec(v___y_5485_);
lean_dec_ref(v___y_5483_);
v___x_5491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5491_, 0, v___y_5482_);
lean_ctor_set(v___x_5491_, 1, v___y_5487_);
v___x_5492_ = lean_box(0);
v___x_5493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5493_, 0, v___x_5491_);
lean_ctor_set(v___x_5493_, 1, v___x_5492_);
return v___x_5493_;
}
}
}
v___jp_5494_:
{
uint8_t v___x_5501_; 
v___x_5501_ = lean_nat_dec_le(v___y_5499_, v___y_5500_);
if (v___x_5501_ == 0)
{
lean_dec(v___y_5500_);
lean_inc(v___y_5499_);
v___y_5482_ = v___y_5495_;
v___y_5483_ = v___y_5496_;
v___y_5484_ = v___y_5498_;
v___y_5485_ = v___y_5499_;
v___y_5486_ = v___y_5497_;
v___y_5487_ = v___y_5499_;
goto v___jp_5481_;
}
else
{
lean_object* v___x_5502_; uint8_t v___x_5503_; 
v___x_5502_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5503_ = lean_nat_dec_lt(v___y_5500_, v___x_5502_);
if (v___x_5503_ == 0)
{
lean_dec(v___y_5500_);
lean_inc(v___y_5499_);
v___y_5482_ = v___y_5495_;
v___y_5483_ = v___y_5496_;
v___y_5484_ = v___y_5498_;
v___y_5485_ = v___y_5499_;
v___y_5486_ = v___y_5497_;
v___y_5487_ = v___y_5499_;
goto v___jp_5481_;
}
else
{
size_t v___x_5504_; size_t v___x_5505_; size_t v___x_5506_; lean_object* v___x_5507_; 
v___x_5504_ = lean_usize_of_nat(v___y_5499_);
v___x_5505_ = lean_usize_of_nat(v___y_5500_);
lean_dec(v___y_5500_);
v___x_5506_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5495_, v___x_5504_, v___x_5505_);
v___x_5507_ = lean_usize_to_nat(v___x_5506_);
v___y_5482_ = v___y_5495_;
v___y_5483_ = v___y_5496_;
v___y_5484_ = v___y_5498_;
v___y_5485_ = v___y_5499_;
v___y_5486_ = v___y_5497_;
v___y_5487_ = v___x_5507_;
goto v___jp_5481_;
}
}
}
v___jp_5508_:
{
lean_object* v___x_5510_; lean_object* v___x_5511_; 
v___x_5510_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5511_, 0, v_pos_5509_);
lean_ctor_set(v___x_5511_, 1, v___x_5510_);
return v___x_5511_;
}
v___jp_5515_:
{
lean_object* v_array_5518_; lean_object* v_idx_5519_; lean_object* v_stop_5520_; lean_object* v___x_5521_; uint8_t v___x_5522_; 
v_array_5518_ = lean_ctor_get(v_pos_5517_, 0);
lean_inc_ref(v_array_5518_);
v_idx_5519_ = lean_ctor_get(v_pos_5517_, 1);
lean_inc(v_idx_5519_);
v_stop_5520_ = lean_nat_add(v_idx_5519_, v_maxChunkExtValueLength_5514_);
v___x_5521_ = lean_byte_array_size(v_array_5518_);
v___x_5522_ = lean_nat_dec_le(v_stop_5520_, v___x_5521_);
if (v___x_5522_ == 0)
{
v___y_5495_ = v_array_5518_;
v___y_5496_ = v___y_5516_;
v___y_5497_ = v_pos_5517_;
v___y_5498_ = v_stop_5520_;
v___y_5499_ = v_idx_5519_;
v___y_5500_ = v___x_5521_;
goto v___jp_5494_;
}
else
{
lean_inc(v_stop_5520_);
v___y_5495_ = v_array_5518_;
v___y_5496_ = v___y_5516_;
v___y_5497_ = v_pos_5517_;
v___y_5498_ = v_stop_5520_;
v___y_5499_ = v_idx_5519_;
v___y_5500_ = v_stop_5520_;
goto v___jp_5494_;
}
}
v___jp_5523_:
{
lean_object* v___x_5528_; uint8_t v___x_5529_; 
v___x_5528_ = lean_byte_array_size(v_array_5526_);
v___x_5529_ = lean_nat_dec_lt(v_idx_5527_, v___x_5528_);
if (v___x_5529_ == 0)
{
lean_dec(v_idx_5527_);
lean_dec_ref(v_array_5526_);
v___y_5516_ = v___y_5524_;
v_pos_5517_ = v_pos_5525_;
goto v___jp_5515_;
}
else
{
uint8_t v___x_5530_; uint8_t v___x_5531_; uint8_t v___x_5532_; 
v___x_5530_ = lean_byte_array_fget(v_array_5526_, v_idx_5527_);
lean_dec(v_idx_5527_);
lean_dec_ref(v_array_5526_);
v___x_5531_ = 34;
v___x_5532_ = lean_uint8_dec_eq(v___x_5530_, v___x_5531_);
if (v___x_5532_ == 0)
{
v___y_5516_ = v___y_5524_;
v_pos_5517_ = v_pos_5525_;
goto v___jp_5515_;
}
else
{
lean_object* v___x_5533_; 
v___x_5533_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxChunkExtValueLength_5514_, v_pos_5525_);
if (lean_obj_tag(v___x_5533_) == 0)
{
lean_object* v_pos_5534_; lean_object* v_res_5535_; lean_object* v___x_5537_; uint8_t v_isShared_5538_; uint8_t v_isSharedCheck_5547_; 
v_pos_5534_ = lean_ctor_get(v___x_5533_, 0);
v_res_5535_ = lean_ctor_get(v___x_5533_, 1);
v_isSharedCheck_5547_ = !lean_is_exclusive(v___x_5533_);
if (v_isSharedCheck_5547_ == 0)
{
v___x_5537_ = v___x_5533_;
v_isShared_5538_ = v_isSharedCheck_5547_;
goto v_resetjp_5536_;
}
else
{
lean_inc(v_res_5535_);
lean_inc(v_pos_5534_);
lean_dec(v___x_5533_);
v___x_5537_ = lean_box(0);
v_isShared_5538_ = v_isSharedCheck_5547_;
goto v_resetjp_5536_;
}
v_resetjp_5536_:
{
uint8_t v___x_5539_; 
v___x_5539_ = lean_string_validate_utf8(v_res_5535_);
if (v___x_5539_ == 0)
{
lean_del_object(v___x_5537_);
lean_dec(v_res_5535_);
lean_dec_ref(v___y_5524_);
v___y_5415_ = v_pos_5534_;
goto v___jp_5414_;
}
else
{
lean_object* v___x_5540_; lean_object* v___x_5541_; 
v___x_5540_ = lean_string_from_utf8_unchecked(v_res_5535_);
v___x_5541_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v___x_5540_);
if (lean_obj_tag(v___x_5541_) == 0)
{
lean_del_object(v___x_5537_);
lean_dec_ref(v___y_5524_);
v___y_5415_ = v_pos_5534_;
goto v___jp_5414_;
}
else
{
lean_object* v___x_5542_; lean_object* v___x_5543_; lean_object* v___x_5545_; 
v___x_5542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5542_, 0, v___y_5524_);
lean_ctor_set(v___x_5542_, 1, v___x_5541_);
v___x_5543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5543_, 0, v___x_5542_);
if (v_isShared_5538_ == 0)
{
lean_ctor_set(v___x_5537_, 1, v___x_5543_);
v___x_5545_ = v___x_5537_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_pos_5534_);
lean_ctor_set(v_reuseFailAlloc_5546_, 1, v___x_5543_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
return v___x_5545_;
}
}
}
}
}
else
{
lean_object* v_pos_5548_; lean_object* v_err_5549_; lean_object* v___x_5551_; uint8_t v_isShared_5552_; uint8_t v_isSharedCheck_5556_; 
lean_dec_ref(v___y_5524_);
v_pos_5548_ = lean_ctor_get(v___x_5533_, 0);
v_err_5549_ = lean_ctor_get(v___x_5533_, 1);
v_isSharedCheck_5556_ = !lean_is_exclusive(v___x_5533_);
if (v_isSharedCheck_5556_ == 0)
{
v___x_5551_ = v___x_5533_;
v_isShared_5552_ = v_isSharedCheck_5556_;
goto v_resetjp_5550_;
}
else
{
lean_inc(v_err_5549_);
lean_inc(v_pos_5548_);
lean_dec(v___x_5533_);
v___x_5551_ = lean_box(0);
v_isShared_5552_ = v_isSharedCheck_5556_;
goto v_resetjp_5550_;
}
v_resetjp_5550_:
{
lean_object* v___x_5554_; 
if (v_isShared_5552_ == 0)
{
v___x_5554_ = v___x_5551_;
goto v_reusejp_5553_;
}
else
{
lean_object* v_reuseFailAlloc_5555_; 
v_reuseFailAlloc_5555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5555_, 0, v_pos_5548_);
lean_ctor_set(v_reuseFailAlloc_5555_, 1, v_err_5549_);
v___x_5554_ = v_reuseFailAlloc_5555_;
goto v_reusejp_5553_;
}
v_reusejp_5553_:
{
return v___x_5554_;
}
}
}
}
}
}
v___jp_5557_:
{
lean_object* v___x_5562_; uint8_t v___x_5563_; 
lean_inc(v___y_5559_);
lean_inc_ref(v___y_5558_);
v___x_5562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5562_, 0, v___y_5558_);
lean_ctor_set(v___x_5562_, 1, v___y_5559_);
v___x_5563_ = lean_nat_dec_lt(v___y_5559_, v___y_5560_);
lean_dec(v___y_5560_);
if (v___x_5563_ == 0)
{
v___y_5524_ = v___y_5561_;
v_pos_5525_ = v___x_5562_;
v_array_5526_ = v___y_5558_;
v_idx_5527_ = v___y_5559_;
goto v___jp_5523_;
}
else
{
uint8_t v___x_5564_; uint32_t v___x_5565_; uint32_t v___x_5566_; uint8_t v___x_5567_; 
v___x_5564_ = lean_byte_array_fget(v___y_5558_, v___y_5559_);
v___x_5565_ = lean_uint8_to_uint32(v___x_5564_);
v___x_5566_ = 32;
v___x_5567_ = lean_uint32_dec_eq(v___x_5565_, v___x_5566_);
if (v___x_5567_ == 0)
{
uint32_t v___x_5568_; uint8_t v___x_5569_; 
v___x_5568_ = 9;
v___x_5569_ = lean_uint32_dec_eq(v___x_5565_, v___x_5568_);
if (v___x_5569_ == 0)
{
v___y_5524_ = v___y_5561_;
v_pos_5525_ = v___x_5562_;
v_array_5526_ = v___y_5558_;
v_idx_5527_ = v___y_5559_;
goto v___jp_5523_;
}
else
{
lean_dec_ref(v___y_5561_);
lean_dec(v___y_5559_);
lean_dec_ref(v___y_5558_);
v_pos_5509_ = v___x_5562_;
goto v___jp_5508_;
}
}
else
{
lean_dec_ref(v___y_5561_);
lean_dec(v___y_5559_);
lean_dec_ref(v___y_5558_);
v_pos_5509_ = v___x_5562_;
goto v___jp_5508_;
}
}
}
v___jp_5570_:
{
uint8_t v___x_5576_; 
v___x_5576_ = lean_nat_dec_le(v___y_5572_, v___y_5575_);
if (v___x_5576_ == 0)
{
lean_dec(v___y_5573_);
v___y_5558_ = v___y_5571_;
v___y_5559_ = v___y_5575_;
v___y_5560_ = v___y_5572_;
v___y_5561_ = v___y_5574_;
goto v___jp_5557_;
}
else
{
uint8_t v___x_5577_; 
v___x_5577_ = lean_nat_dec_lt(v___y_5575_, v___y_5573_);
lean_dec(v___y_5573_);
if (v___x_5577_ == 0)
{
v___y_5558_ = v___y_5571_;
v___y_5559_ = v___y_5575_;
v___y_5560_ = v___y_5572_;
v___y_5561_ = v___y_5574_;
goto v___jp_5557_;
}
else
{
lean_object* v___x_5578_; lean_object* v___x_5579_; lean_object* v___x_5580_; 
lean_dec_ref(v___y_5574_);
lean_dec(v___y_5572_);
v___x_5578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5578_, 0, v___y_5571_);
lean_ctor_set(v___x_5578_, 1, v___y_5575_);
v___x_5579_ = lean_box(0);
v___x_5580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5580_, 0, v___x_5578_);
lean_ctor_set(v___x_5580_, 1, v___x_5579_);
return v___x_5580_;
}
}
}
v___jp_5581_:
{
uint8_t v___x_5588_; 
v___x_5588_ = lean_nat_dec_le(v___y_5583_, v___y_5587_);
if (v___x_5588_ == 0)
{
lean_dec(v___y_5587_);
v___y_5571_ = v___y_5582_;
v___y_5572_ = v___y_5584_;
v___y_5573_ = v___y_5586_;
v___y_5574_ = v___y_5585_;
v___y_5575_ = v___y_5583_;
goto v___jp_5570_;
}
else
{
lean_object* v___x_5589_; uint8_t v___x_5590_; 
v___x_5589_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5590_ = lean_nat_dec_lt(v___y_5587_, v___x_5589_);
if (v___x_5590_ == 0)
{
lean_dec(v___y_5587_);
v___y_5571_ = v___y_5582_;
v___y_5572_ = v___y_5584_;
v___y_5573_ = v___y_5586_;
v___y_5574_ = v___y_5585_;
v___y_5575_ = v___y_5583_;
goto v___jp_5570_;
}
else
{
size_t v___x_5591_; size_t v___x_5592_; size_t v___x_5593_; lean_object* v___x_5594_; 
v___x_5591_ = lean_usize_of_nat(v___y_5583_);
lean_dec(v___y_5583_);
v___x_5592_ = lean_usize_of_nat(v___y_5587_);
lean_dec(v___y_5587_);
v___x_5593_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5582_, v___x_5591_, v___x_5592_);
v___x_5594_ = lean_usize_to_nat(v___x_5593_);
v___y_5571_ = v___y_5582_;
v___y_5572_ = v___y_5584_;
v___y_5573_ = v___y_5586_;
v___y_5574_ = v___y_5585_;
v___y_5575_ = v___x_5594_;
goto v___jp_5570_;
}
}
}
v___jp_5595_:
{
lean_object* v___x_5601_; uint8_t v___x_5602_; 
v___x_5601_ = lean_byte_array_size(v_array_5599_);
v___x_5602_ = lean_nat_dec_lt(v_idx_5600_, v___x_5601_);
if (v___x_5602_ == 0)
{
lean_object* v___x_5603_; lean_object* v___x_5604_; 
lean_dec(v_idx_5600_);
lean_dec_ref(v_array_5599_);
lean_dec_ref(v___y_5597_);
lean_dec_ref(v___y_5596_);
v___x_5603_ = lean_box(0);
v___x_5604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5604_, 0, v_pos_5598_);
lean_ctor_set(v___x_5604_, 1, v___x_5603_);
return v___x_5604_;
}
else
{
uint8_t v___x_5605_; uint8_t v_got_5606_; uint8_t v___x_5607_; 
lean_dec_ref(v_pos_5598_);
v___x_5605_ = 61;
v_got_5606_ = lean_byte_array_fget(v_array_5599_, v_idx_5600_);
v___x_5607_ = lean_uint8_dec_eq(v_got_5606_, v___x_5605_);
if (v___x_5607_ == 0)
{
lean_dec(v_idx_5600_);
lean_dec_ref(v_array_5599_);
v___y_5408_ = v___y_5597_;
v_pos_5409_ = v___y_5596_;
goto v___jp_5407_;
}
else
{
lean_object* v___x_5608_; lean_object* v___x_5609_; lean_object* v_stop_5610_; uint8_t v___x_5611_; 
lean_dec_ref(v___y_5596_);
v___x_5608_ = lean_unsigned_to_nat(1u);
v___x_5609_ = lean_nat_add(v_idx_5600_, v___x_5608_);
lean_dec(v_idx_5600_);
v_stop_5610_ = lean_nat_add(v___x_5609_, v_maxSpaceSequence_5512_);
v___x_5611_ = lean_nat_dec_le(v_stop_5610_, v___x_5601_);
if (v___x_5611_ == 0)
{
v___y_5582_ = v_array_5599_;
v___y_5583_ = v___x_5609_;
v___y_5584_ = v___x_5601_;
v___y_5585_ = v___y_5597_;
v___y_5586_ = v_stop_5610_;
v___y_5587_ = v___x_5601_;
goto v___jp_5581_;
}
else
{
lean_inc(v_stop_5610_);
v___y_5582_ = v_array_5599_;
v___y_5583_ = v___x_5609_;
v___y_5584_ = v___x_5601_;
v___y_5585_ = v___y_5597_;
v___y_5586_ = v_stop_5610_;
v___y_5587_ = v_stop_5610_;
goto v___jp_5581_;
}
}
}
}
v___jp_5612_:
{
lean_object* v___x_5617_; lean_object* v___x_5618_; uint8_t v___x_5619_; 
lean_inc(v___y_5613_);
lean_inc_ref(v___y_5615_);
v___x_5617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5617_, 0, v___y_5615_);
lean_ctor_set(v___x_5617_, 1, v___y_5613_);
v___x_5618_ = lean_byte_array_size(v___y_5615_);
v___x_5619_ = lean_nat_dec_lt(v___y_5613_, v___x_5618_);
if (v___x_5619_ == 0)
{
v___y_5596_ = v___y_5614_;
v___y_5597_ = v___y_5616_;
v_pos_5598_ = v___x_5617_;
v_array_5599_ = v___y_5615_;
v_idx_5600_ = v___y_5613_;
goto v___jp_5595_;
}
else
{
uint8_t v___x_5620_; uint32_t v___x_5621_; uint32_t v___x_5622_; uint8_t v___x_5623_; 
v___x_5620_ = lean_byte_array_fget(v___y_5615_, v___y_5613_);
v___x_5621_ = lean_uint8_to_uint32(v___x_5620_);
v___x_5622_ = 32;
v___x_5623_ = lean_uint32_dec_eq(v___x_5621_, v___x_5622_);
if (v___x_5623_ == 0)
{
uint32_t v___x_5624_; uint8_t v___x_5625_; 
v___x_5624_ = 9;
v___x_5625_ = lean_uint32_dec_eq(v___x_5621_, v___x_5624_);
if (v___x_5625_ == 0)
{
v___y_5596_ = v___y_5614_;
v___y_5597_ = v___y_5616_;
v_pos_5598_ = v___x_5617_;
v_array_5599_ = v___y_5615_;
v_idx_5600_ = v___y_5613_;
goto v___jp_5595_;
}
else
{
lean_dec_ref_known(v___x_5617_, 2);
lean_dec_ref(v___y_5615_);
lean_dec(v___y_5613_);
v___y_5408_ = v___y_5616_;
v_pos_5409_ = v___y_5614_;
goto v___jp_5407_;
}
}
else
{
lean_dec_ref_known(v___x_5617_, 2);
lean_dec_ref(v___y_5615_);
lean_dec(v___y_5613_);
v___y_5408_ = v___y_5616_;
v_pos_5409_ = v___y_5614_;
goto v___jp_5407_;
}
}
}
v___jp_5626_:
{
lean_object* v___x_5632_; uint8_t v___x_5633_; 
v___x_5632_ = lean_byte_array_size(v___y_5628_);
v___x_5633_ = lean_nat_dec_le(v___x_5632_, v___y_5631_);
if (v___x_5633_ == 0)
{
lean_dec(v___y_5629_);
v___y_5613_ = v___y_5631_;
v___y_5614_ = v___y_5627_;
v___y_5615_ = v___y_5628_;
v___y_5616_ = v___y_5630_;
goto v___jp_5612_;
}
else
{
uint8_t v___x_5634_; 
v___x_5634_ = lean_nat_dec_lt(v___y_5631_, v___y_5629_);
lean_dec(v___y_5629_);
if (v___x_5634_ == 0)
{
v___y_5613_ = v___y_5631_;
v___y_5614_ = v___y_5627_;
v___y_5615_ = v___y_5628_;
v___y_5616_ = v___y_5630_;
goto v___jp_5612_;
}
else
{
lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; 
lean_dec_ref(v___y_5630_);
lean_dec_ref(v___y_5627_);
v___x_5635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5635_, 0, v___y_5628_);
lean_ctor_set(v___x_5635_, 1, v___y_5631_);
v___x_5636_ = lean_box(0);
v___x_5637_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5637_, 0, v___x_5635_);
lean_ctor_set(v___x_5637_, 1, v___x_5636_);
return v___x_5637_;
}
}
}
v___jp_5638_:
{
uint8_t v___x_5645_; 
v___x_5645_ = lean_nat_dec_le(v___y_5639_, v___y_5644_);
if (v___x_5645_ == 0)
{
lean_dec(v___y_5644_);
v___y_5627_ = v___y_5640_;
v___y_5628_ = v___y_5641_;
v___y_5629_ = v___y_5642_;
v___y_5630_ = v___y_5643_;
v___y_5631_ = v___y_5639_;
goto v___jp_5626_;
}
else
{
lean_object* v___x_5646_; uint8_t v___x_5647_; 
v___x_5646_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5647_ = lean_nat_dec_lt(v___y_5644_, v___x_5646_);
if (v___x_5647_ == 0)
{
lean_dec(v___y_5644_);
v___y_5627_ = v___y_5640_;
v___y_5628_ = v___y_5641_;
v___y_5629_ = v___y_5642_;
v___y_5630_ = v___y_5643_;
v___y_5631_ = v___y_5639_;
goto v___jp_5626_;
}
else
{
size_t v___x_5648_; size_t v___x_5649_; size_t v___x_5650_; lean_object* v___x_5651_; 
v___x_5648_ = lean_usize_of_nat(v___y_5639_);
lean_dec(v___y_5639_);
v___x_5649_ = lean_usize_of_nat(v___y_5644_);
lean_dec(v___y_5644_);
v___x_5650_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5641_, v___x_5648_, v___x_5649_);
v___x_5651_ = lean_usize_to_nat(v___x_5650_);
v___y_5627_ = v___y_5640_;
v___y_5628_ = v___y_5641_;
v___y_5629_ = v___y_5642_;
v___y_5630_ = v___y_5643_;
v___y_5631_ = v___x_5651_;
goto v___jp_5626_;
}
}
}
v___jp_5652_:
{
lean_object* v___x_5655_; 
v___x_5655_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5654_, v_pos_5653_);
lean_dec(v_res_5654_);
if (lean_obj_tag(v___x_5655_) == 0)
{
lean_object* v_pos_5656_; lean_object* v_res_5657_; lean_object* v___x_5659_; uint8_t v_isShared_5660_; uint8_t v_isSharedCheck_5672_; 
v_pos_5656_ = lean_ctor_get(v___x_5655_, 0);
v_res_5657_ = lean_ctor_get(v___x_5655_, 1);
v_isSharedCheck_5672_ = !lean_is_exclusive(v___x_5655_);
if (v_isSharedCheck_5672_ == 0)
{
v___x_5659_ = v___x_5655_;
v_isShared_5660_ = v_isSharedCheck_5672_;
goto v_resetjp_5658_;
}
else
{
lean_inc(v_res_5657_);
lean_inc(v_pos_5656_);
lean_dec(v___x_5655_);
v___x_5659_ = lean_box(0);
v_isShared_5660_ = v_isSharedCheck_5672_;
goto v_resetjp_5658_;
}
v_resetjp_5658_:
{
lean_object* v___x_5661_; 
v___x_5661_ = l_Std_Http_Chunk_ExtensionName_ofString_x3f(v_res_5657_);
if (lean_obj_tag(v___x_5661_) == 1)
{
lean_object* v_val_5662_; lean_object* v_array_5663_; lean_object* v_idx_5664_; lean_object* v_stop_5665_; lean_object* v___x_5666_; uint8_t v___x_5667_; 
lean_del_object(v___x_5659_);
v_val_5662_ = lean_ctor_get(v___x_5661_, 0);
lean_inc(v_val_5662_);
lean_dec_ref_known(v___x_5661_, 1);
v_array_5663_ = lean_ctor_get(v_pos_5656_, 0);
lean_inc_ref(v_array_5663_);
v_idx_5664_ = lean_ctor_get(v_pos_5656_, 1);
lean_inc(v_idx_5664_);
v_stop_5665_ = lean_nat_add(v_idx_5664_, v_maxSpaceSequence_5512_);
v___x_5666_ = lean_byte_array_size(v_array_5663_);
v___x_5667_ = lean_nat_dec_le(v_stop_5665_, v___x_5666_);
if (v___x_5667_ == 0)
{
v___y_5639_ = v_idx_5664_;
v___y_5640_ = v_pos_5656_;
v___y_5641_ = v_array_5663_;
v___y_5642_ = v_stop_5665_;
v___y_5643_ = v_val_5662_;
v___y_5644_ = v___x_5666_;
goto v___jp_5638_;
}
else
{
lean_inc(v_stop_5665_);
v___y_5639_ = v_idx_5664_;
v___y_5640_ = v_pos_5656_;
v___y_5641_ = v_array_5663_;
v___y_5642_ = v_stop_5665_;
v___y_5643_ = v_val_5662_;
v___y_5644_ = v_stop_5665_;
goto v___jp_5638_;
}
}
else
{
lean_object* v___x_5668_; lean_object* v___x_5670_; 
lean_dec(v___x_5661_);
v___x_5668_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3));
if (v_isShared_5660_ == 0)
{
lean_ctor_set_tag(v___x_5659_, 1);
lean_ctor_set(v___x_5659_, 1, v___x_5668_);
v___x_5670_ = v___x_5659_;
goto v_reusejp_5669_;
}
else
{
lean_object* v_reuseFailAlloc_5671_; 
v_reuseFailAlloc_5671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5671_, 0, v_pos_5656_);
lean_ctor_set(v_reuseFailAlloc_5671_, 1, v___x_5668_);
v___x_5670_ = v_reuseFailAlloc_5671_;
goto v_reusejp_5669_;
}
v_reusejp_5669_:
{
return v___x_5670_;
}
}
}
}
else
{
lean_object* v_pos_5673_; lean_object* v_err_5674_; lean_object* v___x_5676_; uint8_t v_isShared_5677_; uint8_t v_isSharedCheck_5681_; 
v_pos_5673_ = lean_ctor_get(v___x_5655_, 0);
v_err_5674_ = lean_ctor_get(v___x_5655_, 1);
v_isSharedCheck_5681_ = !lean_is_exclusive(v___x_5655_);
if (v_isSharedCheck_5681_ == 0)
{
v___x_5676_ = v___x_5655_;
v_isShared_5677_ = v_isSharedCheck_5681_;
goto v_resetjp_5675_;
}
else
{
lean_inc(v_err_5674_);
lean_inc(v_pos_5673_);
lean_dec(v___x_5655_);
v___x_5676_ = lean_box(0);
v_isShared_5677_ = v_isSharedCheck_5681_;
goto v_resetjp_5675_;
}
v_resetjp_5675_:
{
lean_object* v___x_5679_; 
if (v_isShared_5677_ == 0)
{
v___x_5679_ = v___x_5676_;
goto v_reusejp_5678_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v_pos_5673_);
lean_ctor_set(v_reuseFailAlloc_5680_, 1, v_err_5674_);
v___x_5679_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5678_;
}
v_reusejp_5678_:
{
return v___x_5679_;
}
}
}
}
v___jp_5682_:
{
lean_object* v___x_5687_; lean_object* v___x_5688_; uint8_t v___x_5689_; 
v___x_5687_ = l_ByteArray_toByteSlice(v___y_5683_, v_lower_5685_, v_upper_5686_);
v___x_5688_ = l_ByteSlice_toByteArray(v___x_5687_);
lean_dec_ref(v___x_5687_);
v___x_5689_ = lean_string_validate_utf8(v___x_5688_);
if (v___x_5689_ == 0)
{
lean_object* v___x_5690_; 
lean_dec_ref(v___x_5688_);
v___x_5690_ = lean_box(0);
v_pos_5653_ = v___y_5684_;
v_res_5654_ = v___x_5690_;
goto v___jp_5652_;
}
else
{
lean_object* v___x_5691_; lean_object* v___x_5692_; 
v___x_5691_ = lean_string_from_utf8_unchecked(v___x_5688_);
v___x_5692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5692_, 0, v___x_5691_);
v_pos_5653_ = v___y_5684_;
v_res_5654_ = v___x_5692_;
goto v___jp_5652_;
}
}
v___jp_5693_:
{
uint8_t v___x_5699_; 
v___x_5699_ = lean_nat_dec_le(v___y_5696_, v___y_5697_);
if (v___x_5699_ == 0)
{
lean_dec(v___y_5696_);
v___y_5683_ = v___y_5694_;
v___y_5684_ = v___y_5695_;
v_lower_5685_ = v___y_5698_;
v_upper_5686_ = v___y_5697_;
goto v___jp_5682_;
}
else
{
lean_dec(v___y_5697_);
v___y_5683_ = v___y_5694_;
v___y_5684_ = v___y_5695_;
v_lower_5685_ = v___y_5698_;
v_upper_5686_ = v___y_5696_;
goto v___jp_5682_;
}
}
v___jp_5700_:
{
uint8_t v___x_5705_; 
v___x_5705_ = lean_nat_dec_eq(v___y_5704_, v___y_5703_);
if (v___x_5705_ == 0)
{
lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; uint8_t v___x_5709_; 
lean_dec_ref(v___y_5702_);
lean_inc(v___y_5704_);
lean_inc_ref(v___y_5701_);
v___x_5706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___y_5701_);
lean_ctor_set(v___x_5706_, 1, v___y_5704_);
v___x_5707_ = lean_unsigned_to_nat(0u);
v___x_5708_ = lean_byte_array_size(v___y_5701_);
v___x_5709_ = lean_nat_dec_le(v___y_5703_, v___x_5707_);
if (v___x_5709_ == 0)
{
v___y_5694_ = v___y_5701_;
v___y_5695_ = v___x_5706_;
v___y_5696_ = v___y_5704_;
v___y_5697_ = v___x_5708_;
v___y_5698_ = v___y_5703_;
goto v___jp_5693_;
}
else
{
lean_dec(v___y_5703_);
v___y_5694_ = v___y_5701_;
v___y_5695_ = v___x_5706_;
v___y_5696_ = v___y_5704_;
v___y_5697_ = v___x_5708_;
v___y_5698_ = v___x_5707_;
goto v___jp_5693_;
}
}
else
{
lean_object* v___x_5710_; lean_object* v___x_5711_; 
lean_dec(v___y_5704_);
lean_dec(v___y_5703_);
lean_dec_ref(v___y_5701_);
v___x_5710_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5711_, 0, v___y_5702_);
lean_ctor_set(v___x_5711_, 1, v___x_5710_);
return v___x_5711_;
}
}
v___jp_5712_:
{
lean_object* v___x_5718_; uint8_t v___x_5719_; 
v___x_5718_ = lean_byte_array_size(v___y_5713_);
v___x_5719_ = lean_nat_dec_le(v___x_5718_, v___y_5717_);
if (v___x_5719_ == 0)
{
lean_dec(v___y_5715_);
v___y_5701_ = v___y_5713_;
v___y_5702_ = v___y_5714_;
v___y_5703_ = v___y_5716_;
v___y_5704_ = v___y_5717_;
goto v___jp_5700_;
}
else
{
uint8_t v___x_5720_; 
v___x_5720_ = lean_nat_dec_lt(v___y_5717_, v___y_5715_);
lean_dec(v___y_5715_);
if (v___x_5720_ == 0)
{
v___y_5701_ = v___y_5713_;
v___y_5702_ = v___y_5714_;
v___y_5703_ = v___y_5716_;
v___y_5704_ = v___y_5717_;
goto v___jp_5700_;
}
else
{
lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; 
lean_dec(v___y_5716_);
lean_dec_ref(v___y_5714_);
v___x_5721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5721_, 0, v___y_5713_);
lean_ctor_set(v___x_5721_, 1, v___y_5717_);
v___x_5722_ = lean_box(0);
v___x_5723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5723_, 0, v___x_5721_);
lean_ctor_set(v___x_5723_, 1, v___x_5722_);
return v___x_5723_;
}
}
}
v___jp_5724_:
{
uint8_t v___x_5730_; 
v___x_5730_ = lean_nat_dec_le(v___y_5728_, v___y_5729_);
if (v___x_5730_ == 0)
{
lean_dec(v___y_5729_);
lean_inc(v___y_5728_);
v___y_5713_ = v___y_5725_;
v___y_5714_ = v___y_5726_;
v___y_5715_ = v___y_5727_;
v___y_5716_ = v___y_5728_;
v___y_5717_ = v___y_5728_;
goto v___jp_5712_;
}
else
{
lean_object* v___x_5731_; uint8_t v___x_5732_; 
v___x_5731_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5732_ = lean_nat_dec_lt(v___y_5729_, v___x_5731_);
if (v___x_5732_ == 0)
{
lean_dec(v___y_5729_);
lean_inc(v___y_5728_);
v___y_5713_ = v___y_5725_;
v___y_5714_ = v___y_5726_;
v___y_5715_ = v___y_5727_;
v___y_5716_ = v___y_5728_;
v___y_5717_ = v___y_5728_;
goto v___jp_5712_;
}
else
{
size_t v___x_5733_; size_t v___x_5734_; size_t v___x_5735_; lean_object* v___x_5736_; 
v___x_5733_ = lean_usize_of_nat(v___y_5728_);
v___x_5734_ = lean_usize_of_nat(v___y_5729_);
lean_dec(v___y_5729_);
v___x_5735_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5725_, v___x_5733_, v___x_5734_);
v___x_5736_ = lean_usize_to_nat(v___x_5735_);
v___y_5713_ = v___y_5725_;
v___y_5714_ = v___y_5726_;
v___y_5715_ = v___y_5727_;
v___y_5716_ = v___y_5728_;
v___y_5717_ = v___x_5736_;
goto v___jp_5712_;
}
}
}
v___jp_5737_:
{
lean_object* v_stop_5741_; lean_object* v___x_5742_; uint8_t v___x_5743_; 
v_stop_5741_ = lean_nat_add(v_idx_5740_, v_maxChunkExtNameLength_5513_);
v___x_5742_ = lean_byte_array_size(v_array_5739_);
v___x_5743_ = lean_nat_dec_le(v_stop_5741_, v___x_5742_);
if (v___x_5743_ == 0)
{
v___y_5725_ = v_array_5739_;
v___y_5726_ = v_pos_5738_;
v___y_5727_ = v_stop_5741_;
v___y_5728_ = v_idx_5740_;
v___y_5729_ = v___x_5742_;
goto v___jp_5724_;
}
else
{
lean_inc(v_stop_5741_);
v___y_5725_ = v_array_5739_;
v___y_5726_ = v_pos_5738_;
v___y_5727_ = v_stop_5741_;
v___y_5728_ = v_idx_5740_;
v___y_5729_ = v_stop_5741_;
goto v___jp_5724_;
}
}
v___jp_5744_:
{
lean_object* v___x_5748_; uint8_t v___x_5749_; 
lean_inc(v___y_5746_);
lean_inc_ref(v___y_5747_);
v___x_5748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5748_, 0, v___y_5747_);
lean_ctor_set(v___x_5748_, 1, v___y_5746_);
v___x_5749_ = lean_nat_dec_lt(v___y_5746_, v___y_5745_);
lean_dec(v___y_5745_);
if (v___x_5749_ == 0)
{
v_pos_5738_ = v___x_5748_;
v_array_5739_ = v___y_5747_;
v_idx_5740_ = v___y_5746_;
goto v___jp_5737_;
}
else
{
uint8_t v___x_5750_; uint32_t v___x_5751_; uint32_t v___x_5752_; uint8_t v___x_5753_; 
v___x_5750_ = lean_byte_array_fget(v___y_5747_, v___y_5746_);
v___x_5751_ = lean_uint8_to_uint32(v___x_5750_);
v___x_5752_ = 32;
v___x_5753_ = lean_uint32_dec_eq(v___x_5751_, v___x_5752_);
if (v___x_5753_ == 0)
{
uint32_t v___x_5754_; uint8_t v___x_5755_; 
v___x_5754_ = 9;
v___x_5755_ = lean_uint32_dec_eq(v___x_5751_, v___x_5754_);
if (v___x_5755_ == 0)
{
v_pos_5738_ = v___x_5748_;
v_array_5739_ = v___y_5747_;
v_idx_5740_ = v___y_5746_;
goto v___jp_5737_;
}
else
{
lean_dec_ref(v___y_5747_);
lean_dec(v___y_5746_);
v_pos_5404_ = v___x_5748_;
goto v___jp_5403_;
}
}
else
{
lean_dec_ref(v___y_5747_);
lean_dec(v___y_5746_);
v_pos_5404_ = v___x_5748_;
goto v___jp_5403_;
}
}
}
v___jp_5756_:
{
uint8_t v___x_5761_; 
v___x_5761_ = lean_nat_dec_le(v___y_5757_, v___y_5760_);
if (v___x_5761_ == 0)
{
lean_dec(v___y_5758_);
v___y_5745_ = v___y_5757_;
v___y_5746_ = v___y_5760_;
v___y_5747_ = v___y_5759_;
goto v___jp_5744_;
}
else
{
uint8_t v___x_5762_; 
v___x_5762_ = lean_nat_dec_lt(v___y_5760_, v___y_5758_);
lean_dec(v___y_5758_);
if (v___x_5762_ == 0)
{
v___y_5745_ = v___y_5757_;
v___y_5746_ = v___y_5760_;
v___y_5747_ = v___y_5759_;
goto v___jp_5744_;
}
else
{
lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; 
lean_dec(v___y_5757_);
v___x_5763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5763_, 0, v___y_5759_);
lean_ctor_set(v___x_5763_, 1, v___y_5760_);
v___x_5764_ = lean_box(0);
v___x_5765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5765_, 0, v___x_5763_);
lean_ctor_set(v___x_5765_, 1, v___x_5764_);
return v___x_5765_;
}
}
}
v___jp_5766_:
{
uint8_t v___x_5772_; 
v___x_5772_ = lean_nat_dec_le(v___y_5768_, v___y_5771_);
if (v___x_5772_ == 0)
{
lean_dec(v___y_5771_);
v___y_5757_ = v___y_5767_;
v___y_5758_ = v___y_5769_;
v___y_5759_ = v___y_5770_;
v___y_5760_ = v___y_5768_;
goto v___jp_5756_;
}
else
{
lean_object* v___x_5773_; uint8_t v___x_5774_; 
v___x_5773_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5774_ = lean_nat_dec_lt(v___y_5771_, v___x_5773_);
if (v___x_5774_ == 0)
{
lean_dec(v___y_5771_);
v___y_5757_ = v___y_5767_;
v___y_5758_ = v___y_5769_;
v___y_5759_ = v___y_5770_;
v___y_5760_ = v___y_5768_;
goto v___jp_5756_;
}
else
{
size_t v___x_5775_; size_t v___x_5776_; size_t v___x_5777_; lean_object* v___x_5778_; 
v___x_5775_ = lean_usize_of_nat(v___y_5768_);
lean_dec(v___y_5768_);
v___x_5776_ = lean_usize_of_nat(v___y_5771_);
lean_dec(v___y_5771_);
v___x_5777_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5770_, v___x_5775_, v___x_5776_);
v___x_5778_ = lean_usize_to_nat(v___x_5777_);
v___y_5757_ = v___y_5767_;
v___y_5758_ = v___y_5769_;
v___y_5759_ = v___y_5770_;
v___y_5760_ = v___x_5778_;
goto v___jp_5756_;
}
}
}
v_resetjp_5781_:
{
lean_object* v_pos_5785_; lean_object* v_idx_5786_; lean_object* v___y_5801_; lean_object* v_stop_5813_; lean_object* v___y_5815_; lean_object* v___y_5823_; lean_object* v___x_5831_; uint8_t v___x_5832_; 
v_stop_5813_ = lean_nat_add(v_idx_5780_, v_maxSpaceSequence_5512_);
v___x_5831_ = lean_byte_array_size(v_array_5779_);
v___x_5832_ = lean_nat_dec_le(v_stop_5813_, v___x_5831_);
if (v___x_5832_ == 0)
{
v___y_5823_ = v___x_5831_;
goto v___jp_5822_;
}
else
{
lean_inc(v_stop_5813_);
v___y_5823_ = v_stop_5813_;
goto v___jp_5822_;
}
v___jp_5784_:
{
lean_object* v___x_5787_; uint8_t v___x_5788_; 
v___x_5787_ = lean_byte_array_size(v_array_5779_);
v___x_5788_ = lean_nat_dec_lt(v_idx_5786_, v___x_5787_);
if (v___x_5788_ == 0)
{
lean_object* v___x_5789_; lean_object* v___x_5790_; 
lean_dec(v_idx_5786_);
lean_dec_ref(v_array_5779_);
v___x_5789_ = lean_box(0);
v___x_5790_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5790_, 0, v_pos_5785_);
lean_ctor_set(v___x_5790_, 1, v___x_5789_);
return v___x_5790_;
}
else
{
uint8_t v___x_5791_; uint8_t v_got_5792_; uint8_t v___x_5793_; 
v___x_5791_ = 59;
v_got_5792_ = lean_byte_array_fget(v_array_5779_, v_idx_5786_);
v___x_5793_ = lean_uint8_dec_eq(v_got_5792_, v___x_5791_);
if (v___x_5793_ == 0)
{
lean_object* v___x_5794_; lean_object* v___x_5795_; 
lean_dec(v_idx_5786_);
lean_dec_ref(v_array_5779_);
v___x_5794_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5));
v___x_5795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5795_, 0, v_pos_5785_);
lean_ctor_set(v___x_5795_, 1, v___x_5794_);
return v___x_5795_;
}
else
{
lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v_stop_5798_; uint8_t v___x_5799_; 
lean_dec_ref(v_pos_5785_);
v___x_5796_ = lean_unsigned_to_nat(1u);
v___x_5797_ = lean_nat_add(v_idx_5786_, v___x_5796_);
lean_dec(v_idx_5786_);
v_stop_5798_ = lean_nat_add(v___x_5797_, v_maxSpaceSequence_5512_);
v___x_5799_ = lean_nat_dec_le(v_stop_5798_, v___x_5787_);
if (v___x_5799_ == 0)
{
v___y_5767_ = v___x_5787_;
v___y_5768_ = v___x_5797_;
v___y_5769_ = v_stop_5798_;
v___y_5770_ = v_array_5779_;
v___y_5771_ = v___x_5787_;
goto v___jp_5766_;
}
else
{
lean_inc(v_stop_5798_);
v___y_5767_ = v___x_5787_;
v___y_5768_ = v___x_5797_;
v___y_5769_ = v_stop_5798_;
v___y_5770_ = v_array_5779_;
v___y_5771_ = v_stop_5798_;
goto v___jp_5766_;
}
}
}
}
v___jp_5800_:
{
lean_object* v___x_5803_; 
lean_inc(v___y_5801_);
lean_inc_ref(v_array_5779_);
if (v_isShared_5783_ == 0)
{
lean_ctor_set(v___x_5782_, 1, v___y_5801_);
v___x_5803_ = v___x_5782_;
goto v_reusejp_5802_;
}
else
{
lean_object* v_reuseFailAlloc_5812_; 
v_reuseFailAlloc_5812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5812_, 0, v_array_5779_);
lean_ctor_set(v_reuseFailAlloc_5812_, 1, v___y_5801_);
v___x_5803_ = v_reuseFailAlloc_5812_;
goto v_reusejp_5802_;
}
v_reusejp_5802_:
{
lean_object* v___x_5804_; uint8_t v___x_5805_; 
v___x_5804_ = lean_byte_array_size(v_array_5779_);
v___x_5805_ = lean_nat_dec_lt(v___y_5801_, v___x_5804_);
if (v___x_5805_ == 0)
{
v_pos_5785_ = v___x_5803_;
v_idx_5786_ = v___y_5801_;
goto v___jp_5784_;
}
else
{
uint8_t v___x_5806_; uint32_t v___x_5807_; uint32_t v___x_5808_; uint8_t v___x_5809_; 
v___x_5806_ = lean_byte_array_fget(v_array_5779_, v___y_5801_);
v___x_5807_ = lean_uint8_to_uint32(v___x_5806_);
v___x_5808_ = 32;
v___x_5809_ = lean_uint32_dec_eq(v___x_5807_, v___x_5808_);
if (v___x_5809_ == 0)
{
uint32_t v___x_5810_; uint8_t v___x_5811_; 
v___x_5810_ = 9;
v___x_5811_ = lean_uint32_dec_eq(v___x_5807_, v___x_5810_);
if (v___x_5811_ == 0)
{
v_pos_5785_ = v___x_5803_;
v_idx_5786_ = v___y_5801_;
goto v___jp_5784_;
}
else
{
lean_dec(v___y_5801_);
lean_dec_ref(v_array_5779_);
v_pos_5400_ = v___x_5803_;
goto v___jp_5399_;
}
}
else
{
lean_dec(v___y_5801_);
lean_dec_ref(v_array_5779_);
v_pos_5400_ = v___x_5803_;
goto v___jp_5399_;
}
}
}
}
v___jp_5814_:
{
lean_object* v___x_5816_; uint8_t v___x_5817_; 
v___x_5816_ = lean_byte_array_size(v_array_5779_);
v___x_5817_ = lean_nat_dec_le(v___x_5816_, v___y_5815_);
if (v___x_5817_ == 0)
{
lean_dec(v_stop_5813_);
v___y_5801_ = v___y_5815_;
goto v___jp_5800_;
}
else
{
uint8_t v___x_5818_; 
v___x_5818_ = lean_nat_dec_lt(v___y_5815_, v_stop_5813_);
lean_dec(v_stop_5813_);
if (v___x_5818_ == 0)
{
v___y_5801_ = v___y_5815_;
goto v___jp_5800_;
}
else
{
lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; 
lean_del_object(v___x_5782_);
v___x_5819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5819_, 0, v_array_5779_);
lean_ctor_set(v___x_5819_, 1, v___y_5815_);
v___x_5820_ = lean_box(0);
v___x_5821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5821_, 0, v___x_5819_);
lean_ctor_set(v___x_5821_, 1, v___x_5820_);
return v___x_5821_;
}
}
}
v___jp_5822_:
{
uint8_t v___x_5824_; 
v___x_5824_ = lean_nat_dec_le(v_idx_5780_, v___y_5823_);
if (v___x_5824_ == 0)
{
lean_dec(v___y_5823_);
v___y_5815_ = v_idx_5780_;
goto v___jp_5814_;
}
else
{
lean_object* v___x_5825_; uint8_t v___x_5826_; 
v___x_5825_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5826_ = lean_nat_dec_lt(v___y_5823_, v___x_5825_);
if (v___x_5826_ == 0)
{
lean_dec(v___y_5823_);
v___y_5815_ = v_idx_5780_;
goto v___jp_5814_;
}
else
{
size_t v___x_5827_; size_t v___x_5828_; size_t v___x_5829_; lean_object* v___x_5830_; 
v___x_5827_ = lean_usize_of_nat(v_idx_5780_);
lean_dec(v_idx_5780_);
v___x_5828_ = lean_usize_of_nat(v___y_5823_);
lean_dec(v___y_5823_);
v___x_5829_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5779_, v___x_5827_, v___x_5828_);
v___x_5830_ = lean_usize_to_nat(v___x_5829_);
v___y_5815_ = v___x_5830_;
goto v___jp_5814_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object* v_limits_5834_, lean_object* v_a_5835_){
_start:
{
lean_object* v_res_5836_; 
v_res_5836_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5834_, v_a_5835_);
lean_dec_ref(v_limits_5834_);
return v_res_5836_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object* v_limits_5837_, lean_object* v___y_5838_){
_start:
{
lean_object* v___x_5839_; 
v___x_5839_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5837_, v___y_5838_);
if (lean_obj_tag(v___x_5839_) == 0)
{
lean_object* v_pos_5840_; lean_object* v_res_5841_; lean_object* v___x_5843_; uint8_t v_isShared_5844_; uint8_t v_isSharedCheck_5849_; 
v_pos_5840_ = lean_ctor_get(v___x_5839_, 0);
v_res_5841_ = lean_ctor_get(v___x_5839_, 1);
v_isSharedCheck_5849_ = !lean_is_exclusive(v___x_5839_);
if (v_isSharedCheck_5849_ == 0)
{
v___x_5843_ = v___x_5839_;
v_isShared_5844_ = v_isSharedCheck_5849_;
goto v_resetjp_5842_;
}
else
{
lean_inc(v_res_5841_);
lean_inc(v_pos_5840_);
lean_dec(v___x_5839_);
v___x_5843_ = lean_box(0);
v_isShared_5844_ = v_isSharedCheck_5849_;
goto v_resetjp_5842_;
}
v_resetjp_5842_:
{
lean_object* v___x_5845_; lean_object* v___x_5847_; 
v___x_5845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5845_, 0, v_res_5841_);
if (v_isShared_5844_ == 0)
{
lean_ctor_set(v___x_5843_, 1, v___x_5845_);
v___x_5847_ = v___x_5843_;
goto v_reusejp_5846_;
}
else
{
lean_object* v_reuseFailAlloc_5848_; 
v_reuseFailAlloc_5848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5848_, 0, v_pos_5840_);
lean_ctor_set(v_reuseFailAlloc_5848_, 1, v___x_5845_);
v___x_5847_ = v_reuseFailAlloc_5848_;
goto v_reusejp_5846_;
}
v_reusejp_5846_:
{
return v___x_5847_;
}
}
}
else
{
lean_object* v_pos_5850_; lean_object* v_err_5851_; lean_object* v___x_5853_; uint8_t v_isShared_5854_; uint8_t v_isSharedCheck_5858_; 
v_pos_5850_ = lean_ctor_get(v___x_5839_, 0);
v_err_5851_ = lean_ctor_get(v___x_5839_, 1);
v_isSharedCheck_5858_ = !lean_is_exclusive(v___x_5839_);
if (v_isSharedCheck_5858_ == 0)
{
v___x_5853_ = v___x_5839_;
v_isShared_5854_ = v_isSharedCheck_5858_;
goto v_resetjp_5852_;
}
else
{
lean_inc(v_err_5851_);
lean_inc(v_pos_5850_);
lean_dec(v___x_5839_);
v___x_5853_ = lean_box(0);
v_isShared_5854_ = v_isSharedCheck_5858_;
goto v_resetjp_5852_;
}
v_resetjp_5852_:
{
lean_object* v___x_5856_; 
if (v_isShared_5854_ == 0)
{
v___x_5856_ = v___x_5853_;
goto v_reusejp_5855_;
}
else
{
lean_object* v_reuseFailAlloc_5857_; 
v_reuseFailAlloc_5857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5857_, 0, v_pos_5850_);
lean_ctor_set(v_reuseFailAlloc_5857_, 1, v_err_5851_);
v___x_5856_ = v_reuseFailAlloc_5857_;
goto v_reusejp_5855_;
}
v_reusejp_5855_:
{
return v___x_5856_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object* v_limits_5859_, lean_object* v___y_5860_){
_start:
{
lean_object* v_res_5861_; 
v_res_5861_ = l_Std_Http_Protocol_H1_parseChunkSize___lam__0(v_limits_5859_, v___y_5860_);
lean_dec_ref(v_limits_5859_);
return v_res_5861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object* v_as_5862_, size_t v_i_5863_, size_t v_stop_5864_, lean_object* v_b_5865_){
_start:
{
lean_object* v___y_5867_; uint8_t v___x_5871_; 
v___x_5871_ = lean_usize_dec_eq(v_i_5863_, v_stop_5864_);
if (v___x_5871_ == 0)
{
lean_object* v___x_5872_; 
v___x_5872_ = lean_array_uget_borrowed(v_as_5862_, v_i_5863_);
if (lean_obj_tag(v___x_5872_) == 0)
{
v___y_5867_ = v_b_5865_;
goto v___jp_5866_;
}
else
{
lean_object* v_val_5873_; lean_object* v___x_5874_; 
v_val_5873_ = lean_ctor_get(v___x_5872_, 0);
lean_inc(v_val_5873_);
v___x_5874_ = lean_array_push(v_b_5865_, v_val_5873_);
v___y_5867_ = v___x_5874_;
goto v___jp_5866_;
}
}
else
{
return v_b_5865_;
}
v___jp_5866_:
{
size_t v___x_5868_; size_t v___x_5869_; 
v___x_5868_ = ((size_t)1ULL);
v___x_5869_ = lean_usize_add(v_i_5863_, v___x_5868_);
v_i_5863_ = v___x_5869_;
v_b_5865_ = v___y_5867_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object* v_as_5875_, lean_object* v_i_5876_, lean_object* v_stop_5877_, lean_object* v_b_5878_){
_start:
{
size_t v_i_boxed_5879_; size_t v_stop_boxed_5880_; lean_object* v_res_5881_; 
v_i_boxed_5879_ = lean_unbox_usize(v_i_5876_);
lean_dec(v_i_5876_);
v_stop_boxed_5880_ = lean_unbox_usize(v_stop_5877_);
lean_dec(v_stop_5877_);
v_res_5881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5875_, v_i_boxed_5879_, v_stop_boxed_5880_, v_b_5878_);
lean_dec_ref(v_as_5875_);
return v_res_5881_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object* v_as_5884_, lean_object* v_start_5885_, lean_object* v_stop_5886_){
_start:
{
lean_object* v___x_5887_; uint8_t v___x_5888_; 
v___x_5887_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0));
v___x_5888_ = lean_nat_dec_lt(v_start_5885_, v_stop_5886_);
if (v___x_5888_ == 0)
{
return v___x_5887_;
}
else
{
lean_object* v___x_5889_; uint8_t v___x_5890_; 
v___x_5889_ = lean_array_get_size(v_as_5884_);
v___x_5890_ = lean_nat_dec_le(v_stop_5886_, v___x_5889_);
if (v___x_5890_ == 0)
{
uint8_t v___x_5891_; 
v___x_5891_ = lean_nat_dec_lt(v_start_5885_, v___x_5889_);
if (v___x_5891_ == 0)
{
return v___x_5887_;
}
else
{
size_t v___x_5892_; size_t v___x_5893_; lean_object* v___x_5894_; 
v___x_5892_ = lean_usize_of_nat(v_start_5885_);
v___x_5893_ = lean_usize_of_nat(v___x_5889_);
v___x_5894_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5884_, v___x_5892_, v___x_5893_, v___x_5887_);
return v___x_5894_;
}
}
else
{
size_t v___x_5895_; size_t v___x_5896_; lean_object* v___x_5897_; 
v___x_5895_ = lean_usize_of_nat(v_start_5885_);
v___x_5896_ = lean_usize_of_nat(v_stop_5886_);
v___x_5897_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5884_, v___x_5895_, v___x_5896_, v___x_5887_);
return v___x_5897_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object* v_as_5898_, lean_object* v_start_5899_, lean_object* v_stop_5900_){
_start:
{
lean_object* v_res_5901_; 
v_res_5901_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_as_5898_, v_start_5899_, v_stop_5900_);
lean_dec(v_stop_5900_);
lean_dec(v_start_5899_);
lean_dec_ref(v_as_5898_);
return v_res_5901_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object* v_limits_5902_, lean_object* v_a_5903_){
_start:
{
lean_object* v___x_5904_; 
v___x_5904_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(v_a_5903_);
if (lean_obj_tag(v___x_5904_) == 0)
{
lean_object* v_pos_5905_; lean_object* v_res_5906_; lean_object* v_maxChunkExtensions_5907_; lean_object* v___f_5908_; lean_object* v___x_5909_; 
v_pos_5905_ = lean_ctor_get(v___x_5904_, 0);
lean_inc(v_pos_5905_);
v_res_5906_ = lean_ctor_get(v___x_5904_, 1);
lean_inc(v_res_5906_);
lean_dec_ref_known(v___x_5904_, 2);
v_maxChunkExtensions_5907_ = lean_ctor_get(v_limits_5902_, 12);
lean_inc(v_maxChunkExtensions_5907_);
v___f_5908_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5908_, 0, v_limits_5902_);
v___x_5909_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___f_5908_, v_maxChunkExtensions_5907_, v_pos_5905_);
lean_dec(v_maxChunkExtensions_5907_);
if (lean_obj_tag(v___x_5909_) == 0)
{
lean_object* v_pos_5910_; lean_object* v_res_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; 
v_pos_5910_ = lean_ctor_get(v___x_5909_, 0);
lean_inc(v_pos_5910_);
v_res_5911_ = lean_ctor_get(v___x_5909_, 1);
lean_inc(v_res_5911_);
lean_dec_ref_known(v___x_5909_, 2);
v___x_5912_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5913_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5912_, v_pos_5910_);
if (lean_obj_tag(v___x_5913_) == 0)
{
lean_object* v_pos_5914_; lean_object* v___x_5916_; uint8_t v_isShared_5917_; uint8_t v_isSharedCheck_5925_; 
v_pos_5914_ = lean_ctor_get(v___x_5913_, 0);
v_isSharedCheck_5925_ = !lean_is_exclusive(v___x_5913_);
if (v_isSharedCheck_5925_ == 0)
{
lean_object* v_unused_5926_; 
v_unused_5926_ = lean_ctor_get(v___x_5913_, 1);
lean_dec(v_unused_5926_);
v___x_5916_ = v___x_5913_;
v_isShared_5917_ = v_isSharedCheck_5925_;
goto v_resetjp_5915_;
}
else
{
lean_inc(v_pos_5914_);
lean_dec(v___x_5913_);
v___x_5916_ = lean_box(0);
v_isShared_5917_ = v_isSharedCheck_5925_;
goto v_resetjp_5915_;
}
v_resetjp_5915_:
{
lean_object* v___x_5918_; lean_object* v___x_5919_; lean_object* v___x_5920_; lean_object* v___x_5921_; lean_object* v___x_5923_; 
v___x_5918_ = lean_unsigned_to_nat(0u);
v___x_5919_ = lean_array_get_size(v_res_5911_);
v___x_5920_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_res_5911_, v___x_5918_, v___x_5919_);
lean_dec(v_res_5911_);
v___x_5921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5921_, 0, v_res_5906_);
lean_ctor_set(v___x_5921_, 1, v___x_5920_);
if (v_isShared_5917_ == 0)
{
lean_ctor_set(v___x_5916_, 1, v___x_5921_);
v___x_5923_ = v___x_5916_;
goto v_reusejp_5922_;
}
else
{
lean_object* v_reuseFailAlloc_5924_; 
v_reuseFailAlloc_5924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5924_, 0, v_pos_5914_);
lean_ctor_set(v_reuseFailAlloc_5924_, 1, v___x_5921_);
v___x_5923_ = v_reuseFailAlloc_5924_;
goto v_reusejp_5922_;
}
v_reusejp_5922_:
{
return v___x_5923_;
}
}
}
else
{
lean_object* v_pos_5927_; lean_object* v_err_5928_; lean_object* v___x_5930_; uint8_t v_isShared_5931_; uint8_t v_isSharedCheck_5935_; 
lean_dec(v_res_5911_);
lean_dec(v_res_5906_);
v_pos_5927_ = lean_ctor_get(v___x_5913_, 0);
v_err_5928_ = lean_ctor_get(v___x_5913_, 1);
v_isSharedCheck_5935_ = !lean_is_exclusive(v___x_5913_);
if (v_isSharedCheck_5935_ == 0)
{
v___x_5930_ = v___x_5913_;
v_isShared_5931_ = v_isSharedCheck_5935_;
goto v_resetjp_5929_;
}
else
{
lean_inc(v_err_5928_);
lean_inc(v_pos_5927_);
lean_dec(v___x_5913_);
v___x_5930_ = lean_box(0);
v_isShared_5931_ = v_isSharedCheck_5935_;
goto v_resetjp_5929_;
}
v_resetjp_5929_:
{
lean_object* v___x_5933_; 
if (v_isShared_5931_ == 0)
{
v___x_5933_ = v___x_5930_;
goto v_reusejp_5932_;
}
else
{
lean_object* v_reuseFailAlloc_5934_; 
v_reuseFailAlloc_5934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5934_, 0, v_pos_5927_);
lean_ctor_set(v_reuseFailAlloc_5934_, 1, v_err_5928_);
v___x_5933_ = v_reuseFailAlloc_5934_;
goto v_reusejp_5932_;
}
v_reusejp_5932_:
{
return v___x_5933_;
}
}
}
}
else
{
lean_object* v_pos_5936_; lean_object* v_err_5937_; lean_object* v___x_5939_; uint8_t v_isShared_5940_; uint8_t v_isSharedCheck_5944_; 
lean_dec(v_res_5906_);
v_pos_5936_ = lean_ctor_get(v___x_5909_, 0);
v_err_5937_ = lean_ctor_get(v___x_5909_, 1);
v_isSharedCheck_5944_ = !lean_is_exclusive(v___x_5909_);
if (v_isSharedCheck_5944_ == 0)
{
v___x_5939_ = v___x_5909_;
v_isShared_5940_ = v_isSharedCheck_5944_;
goto v_resetjp_5938_;
}
else
{
lean_inc(v_err_5937_);
lean_inc(v_pos_5936_);
lean_dec(v___x_5909_);
v___x_5939_ = lean_box(0);
v_isShared_5940_ = v_isSharedCheck_5944_;
goto v_resetjp_5938_;
}
v_resetjp_5938_:
{
lean_object* v___x_5942_; 
if (v_isShared_5940_ == 0)
{
v___x_5942_ = v___x_5939_;
goto v_reusejp_5941_;
}
else
{
lean_object* v_reuseFailAlloc_5943_; 
v_reuseFailAlloc_5943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5943_, 0, v_pos_5936_);
lean_ctor_set(v_reuseFailAlloc_5943_, 1, v_err_5937_);
v___x_5942_ = v_reuseFailAlloc_5943_;
goto v_reusejp_5941_;
}
v_reusejp_5941_:
{
return v___x_5942_;
}
}
}
}
else
{
lean_object* v_pos_5945_; lean_object* v_err_5946_; lean_object* v___x_5948_; uint8_t v_isShared_5949_; uint8_t v_isSharedCheck_5953_; 
lean_dec_ref(v_limits_5902_);
v_pos_5945_ = lean_ctor_get(v___x_5904_, 0);
v_err_5946_ = lean_ctor_get(v___x_5904_, 1);
v_isSharedCheck_5953_ = !lean_is_exclusive(v___x_5904_);
if (v_isSharedCheck_5953_ == 0)
{
v___x_5948_ = v___x_5904_;
v_isShared_5949_ = v_isSharedCheck_5953_;
goto v_resetjp_5947_;
}
else
{
lean_inc(v_err_5946_);
lean_inc(v_pos_5945_);
lean_dec(v___x_5904_);
v___x_5948_ = lean_box(0);
v_isShared_5949_ = v_isSharedCheck_5953_;
goto v_resetjp_5947_;
}
v_resetjp_5947_:
{
lean_object* v___x_5951_; 
if (v_isShared_5949_ == 0)
{
v___x_5951_ = v___x_5948_;
goto v_reusejp_5950_;
}
else
{
lean_object* v_reuseFailAlloc_5952_; 
v_reuseFailAlloc_5952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5952_, 0, v_pos_5945_);
lean_ctor_set(v_reuseFailAlloc_5952_, 1, v_err_5946_);
v___x_5951_ = v_reuseFailAlloc_5952_;
goto v_reusejp_5950_;
}
v_reusejp_5950_:
{
return v___x_5951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object* v_x_5954_){
_start:
{
lean_object* v___x_5955_; 
v___x_5955_ = lean_obj_tag_nat(v_x_5954_);
return v___x_5955_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object* v_x_5956_){
_start:
{
lean_object* v_res_5957_; 
v_res_5957_ = l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(v_x_5956_);
lean_dec_ref(v_x_5956_);
return v_res_5957_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object* v_t_5958_, lean_object* v_k_5959_){
_start:
{
if (lean_obj_tag(v_t_5958_) == 0)
{
lean_object* v_data_5960_; lean_object* v___x_5961_; 
v_data_5960_ = lean_ctor_get(v_t_5958_, 0);
lean_inc_ref(v_data_5960_);
lean_dec_ref_known(v_t_5958_, 1);
v___x_5961_ = lean_apply_1(v_k_5959_, v_data_5960_);
return v___x_5961_;
}
else
{
lean_object* v_data_5962_; lean_object* v_remaining_5963_; lean_object* v___x_5964_; 
v_data_5962_ = lean_ctor_get(v_t_5958_, 0);
lean_inc_ref(v_data_5962_);
v_remaining_5963_ = lean_ctor_get(v_t_5958_, 1);
lean_inc(v_remaining_5963_);
lean_dec_ref_known(v_t_5958_, 2);
v___x_5964_ = lean_apply_2(v_k_5959_, v_data_5962_, v_remaining_5963_);
return v___x_5964_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object* v_motive_5965_, lean_object* v_ctorIdx_5966_, lean_object* v_t_5967_, lean_object* v_h_5968_, lean_object* v_k_5969_){
_start:
{
lean_object* v___x_5970_; 
v___x_5970_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5967_, v_k_5969_);
return v___x_5970_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object* v_motive_5971_, lean_object* v_ctorIdx_5972_, lean_object* v_t_5973_, lean_object* v_h_5974_, lean_object* v_k_5975_){
_start:
{
lean_object* v_res_5976_; 
v_res_5976_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim(v_motive_5971_, v_ctorIdx_5972_, v_t_5973_, v_h_5974_, v_k_5975_);
lean_dec(v_ctorIdx_5972_);
return v_res_5976_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object* v_t_5977_, lean_object* v_complete_5978_){
_start:
{
lean_object* v___x_5979_; 
v___x_5979_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5977_, v_complete_5978_);
return v___x_5979_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object* v_motive_5980_, lean_object* v_t_5981_, lean_object* v_h_5982_, lean_object* v_complete_5983_){
_start:
{
lean_object* v___x_5984_; 
v___x_5984_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5981_, v_complete_5983_);
return v___x_5984_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object* v_t_5985_, lean_object* v_incomplete_5986_){
_start:
{
lean_object* v___x_5987_; 
v___x_5987_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5985_, v_incomplete_5986_);
return v___x_5987_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object* v_motive_5988_, lean_object* v_t_5989_, lean_object* v_h_5990_, lean_object* v_incomplete_5991_){
_start:
{
lean_object* v___x_5992_; 
v___x_5992_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5989_, v_incomplete_5991_);
return v___x_5992_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object* v_limits_5993_, lean_object* v_a_5994_){
_start:
{
lean_object* v___x_5995_; 
v___x_5995_ = l_Std_Http_Protocol_H1_parseChunkSize(v_limits_5993_, v_a_5994_);
if (lean_obj_tag(v___x_5995_) == 0)
{
lean_object* v_res_5996_; lean_object* v_pos_5997_; lean_object* v___x_5999_; uint8_t v_isShared_6000_; uint8_t v_isSharedCheck_6037_; 
v_res_5996_ = lean_ctor_get(v___x_5995_, 1);
v_pos_5997_ = lean_ctor_get(v___x_5995_, 0);
v_isSharedCheck_6037_ = !lean_is_exclusive(v___x_5995_);
if (v_isSharedCheck_6037_ == 0)
{
v___x_5999_ = v___x_5995_;
v_isShared_6000_ = v_isSharedCheck_6037_;
goto v_resetjp_5998_;
}
else
{
lean_inc(v_res_5996_);
lean_inc(v_pos_5997_);
lean_dec(v___x_5995_);
v___x_5999_ = lean_box(0);
v_isShared_6000_ = v_isSharedCheck_6037_;
goto v_resetjp_5998_;
}
v_resetjp_5998_:
{
lean_object* v_fst_6001_; lean_object* v_snd_6002_; lean_object* v___x_6004_; uint8_t v_isShared_6005_; uint8_t v_isSharedCheck_6036_; 
v_fst_6001_ = lean_ctor_get(v_res_5996_, 0);
v_snd_6002_ = lean_ctor_get(v_res_5996_, 1);
v_isSharedCheck_6036_ = !lean_is_exclusive(v_res_5996_);
if (v_isSharedCheck_6036_ == 0)
{
v___x_6004_ = v_res_5996_;
v_isShared_6005_ = v_isSharedCheck_6036_;
goto v_resetjp_6003_;
}
else
{
lean_inc(v_snd_6002_);
lean_inc(v_fst_6001_);
lean_dec(v_res_5996_);
v___x_6004_ = lean_box(0);
v_isShared_6005_ = v_isSharedCheck_6036_;
goto v_resetjp_6003_;
}
v_resetjp_6003_:
{
lean_object* v___x_6006_; uint8_t v___x_6007_; 
v___x_6006_ = lean_unsigned_to_nat(0u);
v___x_6007_ = lean_nat_dec_eq(v_fst_6001_, v___x_6006_);
if (v___x_6007_ == 0)
{
lean_object* v___x_6008_; 
lean_del_object(v___x_5999_);
v___x_6008_ = l_Std_Internal_Parsec_ByteArray_take(v_fst_6001_, v_pos_5997_);
if (lean_obj_tag(v___x_6008_) == 0)
{
lean_object* v_pos_6009_; lean_object* v_res_6010_; lean_object* v___x_6012_; uint8_t v_isShared_6013_; uint8_t v_isSharedCheck_6022_; 
v_pos_6009_ = lean_ctor_get(v___x_6008_, 0);
v_res_6010_ = lean_ctor_get(v___x_6008_, 1);
v_isSharedCheck_6022_ = !lean_is_exclusive(v___x_6008_);
if (v_isSharedCheck_6022_ == 0)
{
v___x_6012_ = v___x_6008_;
v_isShared_6013_ = v_isSharedCheck_6022_;
goto v_resetjp_6011_;
}
else
{
lean_inc(v_res_6010_);
lean_inc(v_pos_6009_);
lean_dec(v___x_6008_);
v___x_6012_ = lean_box(0);
v_isShared_6013_ = v_isSharedCheck_6022_;
goto v_resetjp_6011_;
}
v_resetjp_6011_:
{
lean_object* v___x_6015_; 
if (v_isShared_6005_ == 0)
{
lean_ctor_set(v___x_6004_, 1, v_res_6010_);
lean_ctor_set(v___x_6004_, 0, v_snd_6002_);
v___x_6015_ = v___x_6004_;
goto v_reusejp_6014_;
}
else
{
lean_object* v_reuseFailAlloc_6021_; 
v_reuseFailAlloc_6021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6021_, 0, v_snd_6002_);
lean_ctor_set(v_reuseFailAlloc_6021_, 1, v_res_6010_);
v___x_6015_ = v_reuseFailAlloc_6021_;
goto v_reusejp_6014_;
}
v_reusejp_6014_:
{
lean_object* v___x_6016_; lean_object* v___x_6017_; lean_object* v___x_6019_; 
v___x_6016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6016_, 0, v_fst_6001_);
lean_ctor_set(v___x_6016_, 1, v___x_6015_);
v___x_6017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6017_, 0, v___x_6016_);
if (v_isShared_6013_ == 0)
{
lean_ctor_set(v___x_6012_, 1, v___x_6017_);
v___x_6019_ = v___x_6012_;
goto v_reusejp_6018_;
}
else
{
lean_object* v_reuseFailAlloc_6020_; 
v_reuseFailAlloc_6020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6020_, 0, v_pos_6009_);
lean_ctor_set(v_reuseFailAlloc_6020_, 1, v___x_6017_);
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
else
{
lean_object* v_pos_6023_; lean_object* v_err_6024_; lean_object* v___x_6026_; uint8_t v_isShared_6027_; uint8_t v_isSharedCheck_6031_; 
lean_del_object(v___x_6004_);
lean_dec(v_snd_6002_);
lean_dec(v_fst_6001_);
v_pos_6023_ = lean_ctor_get(v___x_6008_, 0);
v_err_6024_ = lean_ctor_get(v___x_6008_, 1);
v_isSharedCheck_6031_ = !lean_is_exclusive(v___x_6008_);
if (v_isSharedCheck_6031_ == 0)
{
v___x_6026_ = v___x_6008_;
v_isShared_6027_ = v_isSharedCheck_6031_;
goto v_resetjp_6025_;
}
else
{
lean_inc(v_err_6024_);
lean_inc(v_pos_6023_);
lean_dec(v___x_6008_);
v___x_6026_ = lean_box(0);
v_isShared_6027_ = v_isSharedCheck_6031_;
goto v_resetjp_6025_;
}
v_resetjp_6025_:
{
lean_object* v___x_6029_; 
if (v_isShared_6027_ == 0)
{
v___x_6029_ = v___x_6026_;
goto v_reusejp_6028_;
}
else
{
lean_object* v_reuseFailAlloc_6030_; 
v_reuseFailAlloc_6030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6030_, 0, v_pos_6023_);
lean_ctor_set(v_reuseFailAlloc_6030_, 1, v_err_6024_);
v___x_6029_ = v_reuseFailAlloc_6030_;
goto v_reusejp_6028_;
}
v_reusejp_6028_:
{
return v___x_6029_;
}
}
}
}
else
{
lean_object* v___x_6032_; lean_object* v___x_6034_; 
lean_del_object(v___x_6004_);
lean_dec(v_snd_6002_);
lean_dec(v_fst_6001_);
v___x_6032_ = lean_box(0);
if (v_isShared_6000_ == 0)
{
lean_ctor_set(v___x_5999_, 1, v___x_6032_);
v___x_6034_ = v___x_5999_;
goto v_reusejp_6033_;
}
else
{
lean_object* v_reuseFailAlloc_6035_; 
v_reuseFailAlloc_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6035_, 0, v_pos_5997_);
lean_ctor_set(v_reuseFailAlloc_6035_, 1, v___x_6032_);
v___x_6034_ = v_reuseFailAlloc_6035_;
goto v_reusejp_6033_;
}
v_reusejp_6033_:
{
return v___x_6034_;
}
}
}
}
}
else
{
lean_object* v_pos_6038_; lean_object* v_err_6039_; lean_object* v___x_6041_; uint8_t v_isShared_6042_; uint8_t v_isSharedCheck_6046_; 
v_pos_6038_ = lean_ctor_get(v___x_5995_, 0);
v_err_6039_ = lean_ctor_get(v___x_5995_, 1);
v_isSharedCheck_6046_ = !lean_is_exclusive(v___x_5995_);
if (v_isSharedCheck_6046_ == 0)
{
v___x_6041_ = v___x_5995_;
v_isShared_6042_ = v_isSharedCheck_6046_;
goto v_resetjp_6040_;
}
else
{
lean_inc(v_err_6039_);
lean_inc(v_pos_6038_);
lean_dec(v___x_5995_);
v___x_6041_ = lean_box(0);
v_isShared_6042_ = v_isSharedCheck_6046_;
goto v_resetjp_6040_;
}
v_resetjp_6040_:
{
lean_object* v___x_6044_; 
if (v_isShared_6042_ == 0)
{
v___x_6044_ = v___x_6041_;
goto v_reusejp_6043_;
}
else
{
lean_object* v_reuseFailAlloc_6045_; 
v_reuseFailAlloc_6045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6045_, 0, v_pos_6038_);
lean_ctor_set(v_reuseFailAlloc_6045_, 1, v_err_6039_);
v___x_6044_ = v_reuseFailAlloc_6045_;
goto v_reusejp_6043_;
}
v_reusejp_6043_:
{
return v___x_6044_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object* v_size_6047_, lean_object* v_it_6048_){
_start:
{
lean_object* v___x_6049_; lean_object* v___x_6050_; uint8_t v___x_6051_; 
v___x_6049_ = l_ByteArray_Iterator_remainingBytes(v_it_6048_);
v___x_6050_ = lean_unsigned_to_nat(0u);
v___x_6051_ = lean_nat_dec_eq(v___x_6049_, v___x_6050_);
if (v___x_6051_ == 0)
{
uint8_t v___x_6052_; 
v___x_6052_ = lean_nat_dec_lt(v___x_6049_, v_size_6047_);
if (v___x_6052_ == 0)
{
lean_object* v_array_6053_; lean_object* v_idx_6054_; lean_object* v___x_6056_; uint8_t v_isShared_6057_; uint8_t v_isSharedCheck_6073_; 
lean_dec(v___x_6049_);
v_array_6053_ = lean_ctor_get(v_it_6048_, 0);
v_idx_6054_ = lean_ctor_get(v_it_6048_, 1);
v_isSharedCheck_6073_ = !lean_is_exclusive(v_it_6048_);
if (v_isSharedCheck_6073_ == 0)
{
v___x_6056_ = v_it_6048_;
v_isShared_6057_ = v_isSharedCheck_6073_;
goto v_resetjp_6055_;
}
else
{
lean_inc(v_idx_6054_);
lean_inc(v_array_6053_);
lean_dec(v_it_6048_);
v___x_6056_ = lean_box(0);
v_isShared_6057_ = v_isSharedCheck_6073_;
goto v_resetjp_6055_;
}
v_resetjp_6055_:
{
lean_object* v___x_6058_; lean_object* v___x_6060_; 
v___x_6058_ = lean_nat_add(v_idx_6054_, v_size_6047_);
lean_inc(v___x_6058_);
lean_inc_ref(v_array_6053_);
if (v_isShared_6057_ == 0)
{
lean_ctor_set(v___x_6056_, 1, v___x_6058_);
v___x_6060_ = v___x_6056_;
goto v_reusejp_6059_;
}
else
{
lean_object* v_reuseFailAlloc_6072_; 
v_reuseFailAlloc_6072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6072_, 0, v_array_6053_);
lean_ctor_set(v_reuseFailAlloc_6072_, 1, v___x_6058_);
v___x_6060_ = v_reuseFailAlloc_6072_;
goto v_reusejp_6059_;
}
v_reusejp_6059_:
{
lean_object* v_lower_6062_; lean_object* v_upper_6063_; lean_object* v___x_6067_; lean_object* v___y_6069_; uint8_t v___x_6071_; 
v___x_6067_ = lean_byte_array_size(v_array_6053_);
v___x_6071_ = lean_nat_dec_le(v_idx_6054_, v___x_6050_);
if (v___x_6071_ == 0)
{
v___y_6069_ = v_idx_6054_;
goto v___jp_6068_;
}
else
{
lean_dec(v_idx_6054_);
v___y_6069_ = v___x_6050_;
goto v___jp_6068_;
}
v___jp_6061_:
{
lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6066_; 
v___x_6064_ = l_ByteArray_toByteSlice(v_array_6053_, v_lower_6062_, v_upper_6063_);
v___x_6065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
v___x_6066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6066_, 0, v___x_6060_);
lean_ctor_set(v___x_6066_, 1, v___x_6065_);
return v___x_6066_;
}
v___jp_6068_:
{
uint8_t v___x_6070_; 
v___x_6070_ = lean_nat_dec_le(v___x_6058_, v___x_6067_);
if (v___x_6070_ == 0)
{
lean_dec(v___x_6058_);
v_lower_6062_ = v___y_6069_;
v_upper_6063_ = v___x_6067_;
goto v___jp_6061_;
}
else
{
v_lower_6062_ = v___y_6069_;
v_upper_6063_ = v___x_6058_;
goto v___jp_6061_;
}
}
}
}
}
else
{
lean_object* v_array_6074_; lean_object* v_idx_6075_; lean_object* v___x_6077_; uint8_t v_isShared_6078_; uint8_t v_isSharedCheck_6095_; 
v_array_6074_ = lean_ctor_get(v_it_6048_, 0);
v_idx_6075_ = lean_ctor_get(v_it_6048_, 1);
v_isSharedCheck_6095_ = !lean_is_exclusive(v_it_6048_);
if (v_isSharedCheck_6095_ == 0)
{
v___x_6077_ = v_it_6048_;
v_isShared_6078_ = v_isSharedCheck_6095_;
goto v_resetjp_6076_;
}
else
{
lean_inc(v_idx_6075_);
lean_inc(v_array_6074_);
lean_dec(v_it_6048_);
v___x_6077_ = lean_box(0);
v_isShared_6078_ = v_isSharedCheck_6095_;
goto v_resetjp_6076_;
}
v_resetjp_6076_:
{
lean_object* v___x_6079_; lean_object* v___x_6081_; 
v___x_6079_ = lean_nat_add(v_idx_6075_, v___x_6049_);
lean_inc(v___x_6079_);
lean_inc_ref(v_array_6074_);
if (v_isShared_6078_ == 0)
{
lean_ctor_set(v___x_6077_, 1, v___x_6079_);
v___x_6081_ = v___x_6077_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6094_; 
v_reuseFailAlloc_6094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6094_, 0, v_array_6074_);
lean_ctor_set(v_reuseFailAlloc_6094_, 1, v___x_6079_);
v___x_6081_ = v_reuseFailAlloc_6094_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
lean_object* v_lower_6083_; lean_object* v_upper_6084_; lean_object* v___x_6089_; lean_object* v___y_6091_; uint8_t v___x_6093_; 
v___x_6089_ = lean_byte_array_size(v_array_6074_);
v___x_6093_ = lean_nat_dec_le(v_idx_6075_, v___x_6050_);
if (v___x_6093_ == 0)
{
v___y_6091_ = v_idx_6075_;
goto v___jp_6090_;
}
else
{
lean_dec(v_idx_6075_);
v___y_6091_ = v___x_6050_;
goto v___jp_6090_;
}
v___jp_6082_:
{
lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; 
v___x_6085_ = l_ByteArray_toByteSlice(v_array_6074_, v_lower_6083_, v_upper_6084_);
v___x_6086_ = lean_nat_sub(v_size_6047_, v___x_6049_);
lean_dec(v___x_6049_);
v___x_6087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6087_, 0, v___x_6085_);
lean_ctor_set(v___x_6087_, 1, v___x_6086_);
v___x_6088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6088_, 0, v___x_6081_);
lean_ctor_set(v___x_6088_, 1, v___x_6087_);
return v___x_6088_;
}
v___jp_6090_:
{
uint8_t v___x_6092_; 
v___x_6092_ = lean_nat_dec_le(v___x_6079_, v___x_6089_);
if (v___x_6092_ == 0)
{
lean_dec(v___x_6079_);
v_lower_6083_ = v___y_6091_;
v_upper_6084_ = v___x_6089_;
goto v___jp_6082_;
}
else
{
v_lower_6083_ = v___y_6091_;
v_upper_6084_ = v___x_6079_;
goto v___jp_6082_;
}
}
}
}
}
}
else
{
lean_object* v___x_6096_; lean_object* v___x_6097_; 
lean_dec(v___x_6049_);
v___x_6096_ = lean_box(0);
v___x_6097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6097_, 0, v_it_6048_);
lean_ctor_set(v___x_6097_, 1, v___x_6096_);
return v___x_6097_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object* v_size_6098_, lean_object* v_it_6099_){
_start:
{
lean_object* v_res_6100_; 
v_res_6100_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6098_, v_it_6099_);
lean_dec(v_size_6098_);
return v_res_6100_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object* v_size_6101_, lean_object* v_a_6102_){
_start:
{
lean_object* v___x_6103_; 
v___x_6103_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6101_, v_a_6102_);
if (lean_obj_tag(v___x_6103_) == 0)
{
lean_object* v_res_6104_; 
v_res_6104_ = lean_ctor_get(v___x_6103_, 1);
if (lean_obj_tag(v_res_6104_) == 0)
{
lean_object* v_pos_6105_; lean_object* v___x_6106_; lean_object* v___x_6107_; 
lean_inc_ref(v_res_6104_);
v_pos_6105_ = lean_ctor_get(v___x_6103_, 0);
lean_inc(v_pos_6105_);
lean_dec_ref_known(v___x_6103_, 2);
v___x_6106_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6107_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6106_, v_pos_6105_);
if (lean_obj_tag(v___x_6107_) == 0)
{
lean_object* v_pos_6108_; lean_object* v___x_6110_; uint8_t v_isShared_6111_; uint8_t v_isSharedCheck_6115_; 
v_pos_6108_ = lean_ctor_get(v___x_6107_, 0);
v_isSharedCheck_6115_ = !lean_is_exclusive(v___x_6107_);
if (v_isSharedCheck_6115_ == 0)
{
lean_object* v_unused_6116_; 
v_unused_6116_ = lean_ctor_get(v___x_6107_, 1);
lean_dec(v_unused_6116_);
v___x_6110_ = v___x_6107_;
v_isShared_6111_ = v_isSharedCheck_6115_;
goto v_resetjp_6109_;
}
else
{
lean_inc(v_pos_6108_);
lean_dec(v___x_6107_);
v___x_6110_ = lean_box(0);
v_isShared_6111_ = v_isSharedCheck_6115_;
goto v_resetjp_6109_;
}
v_resetjp_6109_:
{
lean_object* v___x_6113_; 
if (v_isShared_6111_ == 0)
{
lean_ctor_set(v___x_6110_, 1, v_res_6104_);
v___x_6113_ = v___x_6110_;
goto v_reusejp_6112_;
}
else
{
lean_object* v_reuseFailAlloc_6114_; 
v_reuseFailAlloc_6114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6114_, 0, v_pos_6108_);
lean_ctor_set(v_reuseFailAlloc_6114_, 1, v_res_6104_);
v___x_6113_ = v_reuseFailAlloc_6114_;
goto v_reusejp_6112_;
}
v_reusejp_6112_:
{
return v___x_6113_;
}
}
}
else
{
lean_object* v_pos_6117_; lean_object* v_err_6118_; lean_object* v___x_6120_; uint8_t v_isShared_6121_; uint8_t v_isSharedCheck_6125_; 
lean_dec_ref_known(v_res_6104_, 1);
v_pos_6117_ = lean_ctor_get(v___x_6107_, 0);
v_err_6118_ = lean_ctor_get(v___x_6107_, 1);
v_isSharedCheck_6125_ = !lean_is_exclusive(v___x_6107_);
if (v_isSharedCheck_6125_ == 0)
{
v___x_6120_ = v___x_6107_;
v_isShared_6121_ = v_isSharedCheck_6125_;
goto v_resetjp_6119_;
}
else
{
lean_inc(v_err_6118_);
lean_inc(v_pos_6117_);
lean_dec(v___x_6107_);
v___x_6120_ = lean_box(0);
v_isShared_6121_ = v_isSharedCheck_6125_;
goto v_resetjp_6119_;
}
v_resetjp_6119_:
{
lean_object* v___x_6123_; 
if (v_isShared_6121_ == 0)
{
v___x_6123_ = v___x_6120_;
goto v_reusejp_6122_;
}
else
{
lean_object* v_reuseFailAlloc_6124_; 
v_reuseFailAlloc_6124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6124_, 0, v_pos_6117_);
lean_ctor_set(v_reuseFailAlloc_6124_, 1, v_err_6118_);
v___x_6123_ = v_reuseFailAlloc_6124_;
goto v_reusejp_6122_;
}
v_reusejp_6122_:
{
return v___x_6123_;
}
}
}
}
else
{
return v___x_6103_;
}
}
else
{
return v___x_6103_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object* v_size_6126_, lean_object* v_a_6127_){
_start:
{
lean_object* v_res_6128_; 
v_res_6128_ = l_Std_Http_Protocol_H1_parseChunkSizedData(v_size_6126_, v_a_6127_);
lean_dec(v_size_6126_);
return v_res_6128_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object* v_s_6129_, lean_object* v_p_6130_){
_start:
{
lean_object* v___y_6132_; lean_object* v___y_6133_; uint32_t v___y_6137_; lean_object* v___x_6149_; uint8_t v_decide_6150_; 
v___x_6149_ = lean_string_utf8_byte_size(v_s_6129_);
v_decide_6150_ = lean_nat_dec_eq(v_p_6130_, v___x_6149_);
if (v_decide_6150_ == 0)
{
uint32_t v___x_6151_; uint32_t v___x_6152_; uint8_t v___x_6153_; 
v___x_6151_ = lean_string_utf8_get_fast(v_s_6129_, v_p_6130_);
v___x_6152_ = 65;
v___x_6153_ = lean_uint32_dec_le(v___x_6152_, v___x_6151_);
if (v___x_6153_ == 0)
{
v___y_6137_ = v___x_6151_;
goto v___jp_6136_;
}
else
{
uint32_t v___x_6154_; uint8_t v___x_6155_; 
v___x_6154_ = 90;
v___x_6155_ = lean_uint32_dec_le(v___x_6151_, v___x_6154_);
if (v___x_6155_ == 0)
{
v___y_6137_ = v___x_6151_;
goto v___jp_6136_;
}
else
{
uint32_t v___x_6156_; uint32_t v___x_6157_; 
v___x_6156_ = 32;
v___x_6157_ = lean_uint32_add(v___x_6151_, v___x_6156_);
v___y_6137_ = v___x_6157_;
goto v___jp_6136_;
}
}
}
else
{
lean_dec(v_p_6130_);
return v_s_6129_;
}
v___jp_6131_:
{
lean_object* v___x_6134_; 
v___x_6134_ = lean_nat_add(v_p_6130_, v___y_6133_);
lean_dec(v_p_6130_);
v_s_6129_ = v___y_6132_;
v_p_6130_ = v___x_6134_;
goto _start;
}
v___jp_6136_:
{
lean_object* v___x_6138_; uint32_t v___x_6139_; uint8_t v___x_6140_; 
lean_inc(v_p_6130_);
v___x_6138_ = lean_string_utf8_set(v_s_6129_, v_p_6130_, v___y_6137_);
v___x_6139_ = 127;
v___x_6140_ = lean_uint32_dec_le(v___y_6137_, v___x_6139_);
if (v___x_6140_ == 0)
{
uint32_t v___x_6141_; uint8_t v___x_6142_; 
v___x_6141_ = 2047;
v___x_6142_ = lean_uint32_dec_le(v___y_6137_, v___x_6141_);
if (v___x_6142_ == 0)
{
uint32_t v___x_6143_; uint8_t v___x_6144_; 
v___x_6143_ = 65535;
v___x_6144_ = lean_uint32_dec_le(v___y_6137_, v___x_6143_);
if (v___x_6144_ == 0)
{
lean_object* v___x_6145_; 
v___x_6145_ = lean_unsigned_to_nat(4u);
v___y_6132_ = v___x_6138_;
v___y_6133_ = v___x_6145_;
goto v___jp_6131_;
}
else
{
lean_object* v___x_6146_; 
v___x_6146_ = lean_unsigned_to_nat(3u);
v___y_6132_ = v___x_6138_;
v___y_6133_ = v___x_6146_;
goto v___jp_6131_;
}
}
else
{
lean_object* v___x_6147_; 
v___x_6147_ = lean_unsigned_to_nat(2u);
v___y_6132_ = v___x_6138_;
v___y_6133_ = v___x_6147_;
goto v___jp_6131_;
}
}
else
{
lean_object* v___x_6148_; 
v___x_6148_ = lean_unsigned_to_nat(1u);
v___y_6132_ = v___x_6138_;
v___y_6133_ = v___x_6148_;
goto v___jp_6131_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(lean_object* v_name_6162_){
_start:
{
lean_object* v___x_6163_; lean_object* v_n_6164_; lean_object* v___x_6165_; uint8_t v___x_6166_; 
v___x_6163_ = lean_unsigned_to_nat(0u);
v_n_6164_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6162_, v___x_6163_);
v___x_6165_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0));
v___x_6166_ = lean_string_dec_eq(v_n_6164_, v___x_6165_);
if (v___x_6166_ == 0)
{
lean_object* v___x_6167_; uint8_t v___x_6168_; 
v___x_6167_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1));
v___x_6168_ = lean_string_dec_eq(v_n_6164_, v___x_6167_);
if (v___x_6168_ == 0)
{
lean_object* v___x_6169_; uint8_t v___x_6170_; 
v___x_6169_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2));
v___x_6170_ = lean_string_dec_eq(v_n_6164_, v___x_6169_);
if (v___x_6170_ == 0)
{
lean_object* v___x_6171_; uint8_t v___x_6172_; 
v___x_6171_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3));
v___x_6172_ = lean_string_dec_eq(v_n_6164_, v___x_6171_);
if (v___x_6172_ == 0)
{
lean_object* v___x_6173_; uint8_t v___x_6174_; 
v___x_6173_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_6174_ = lean_string_dec_eq(v_n_6164_, v___x_6173_);
if (v___x_6174_ == 0)
{
lean_object* v___x_6175_; uint8_t v___x_6176_; 
v___x_6175_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_6176_ = lean_string_dec_eq(v_n_6164_, v___x_6175_);
if (v___x_6176_ == 0)
{
lean_object* v___x_6177_; uint8_t v___x_6178_; 
v___x_6177_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_6178_ = lean_string_dec_eq(v_n_6164_, v___x_6177_);
lean_dec_ref(v_n_6164_);
return v___x_6178_;
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6176_;
}
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6174_;
}
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6172_;
}
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6170_;
}
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6168_;
}
}
else
{
lean_dec_ref(v_n_6164_);
return v___x_6166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object* v_name_6179_){
_start:
{
uint8_t v_res_6180_; lean_object* v_r_6181_; 
v_res_6180_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6179_);
v_r_6181_ = lean_box(v_res_6180_);
return v_r_6181_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object* v_name_6186_){
_start:
{
lean_object* v___x_6187_; lean_object* v_n_6188_; uint8_t v___x_6189_; 
v___x_6187_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_name_6186_);
v_n_6188_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6186_, v___x_6187_);
v___x_6189_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6186_);
if (v___x_6189_ == 0)
{
lean_object* v___x_6190_; uint8_t v___x_6191_; 
v___x_6190_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0));
v___x_6191_ = lean_string_dec_eq(v_n_6188_, v___x_6190_);
if (v___x_6191_ == 0)
{
lean_object* v___x_6192_; uint8_t v___x_6193_; 
v___x_6192_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1));
v___x_6193_ = lean_string_dec_eq(v_n_6188_, v___x_6192_);
if (v___x_6193_ == 0)
{
lean_object* v___x_6194_; uint8_t v___x_6195_; 
v___x_6194_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2));
v___x_6195_ = lean_string_dec_eq(v_n_6188_, v___x_6194_);
if (v___x_6195_ == 0)
{
lean_object* v___x_6196_; uint8_t v___x_6197_; 
v___x_6196_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_6197_ = lean_string_dec_eq(v_n_6188_, v___x_6196_);
if (v___x_6197_ == 0)
{
lean_object* v___x_6198_; uint8_t v___x_6199_; 
v___x_6198_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3));
v___x_6199_ = lean_string_dec_eq(v_n_6188_, v___x_6198_);
lean_dec_ref(v_n_6188_);
return v___x_6199_;
}
else
{
lean_dec_ref(v_n_6188_);
return v___x_6197_;
}
}
else
{
lean_dec_ref(v_n_6188_);
return v___x_6195_;
}
}
else
{
lean_dec_ref(v_n_6188_);
return v___x_6193_;
}
}
else
{
lean_dec_ref(v_n_6188_);
return v___x_6191_;
}
}
else
{
lean_dec_ref(v_n_6188_);
return v___x_6189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object* v_name_6200_){
_start:
{
uint8_t v_res_6201_; lean_object* v_r_6202_; 
v_res_6201_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_name_6200_);
v_r_6202_ = lean_box(v_res_6201_);
return v_r_6202_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object* v_limits_6204_, uint8_t v_strict_6205_, lean_object* v_a_6206_){
_start:
{
lean_object* v___x_6207_; 
v___x_6207_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_6204_, v_a_6206_);
if (lean_obj_tag(v___x_6207_) == 0)
{
lean_object* v_res_6208_; 
v_res_6208_ = lean_ctor_get(v___x_6207_, 1);
lean_inc(v_res_6208_);
if (lean_obj_tag(v_res_6208_) == 1)
{
lean_object* v_val_6209_; lean_object* v___x_6211_; uint8_t v_isShared_6212_; uint8_t v_isSharedCheck_6230_; 
v_val_6209_ = lean_ctor_get(v_res_6208_, 0);
v_isSharedCheck_6230_ = !lean_is_exclusive(v_res_6208_);
if (v_isSharedCheck_6230_ == 0)
{
v___x_6211_ = v_res_6208_;
v_isShared_6212_ = v_isSharedCheck_6230_;
goto v_resetjp_6210_;
}
else
{
lean_inc(v_val_6209_);
lean_dec(v_res_6208_);
v___x_6211_ = lean_box(0);
v_isShared_6212_ = v_isSharedCheck_6230_;
goto v_resetjp_6210_;
}
v_resetjp_6210_:
{
if (v_strict_6205_ == 0)
{
lean_del_object(v___x_6211_);
lean_dec(v_val_6209_);
return v___x_6207_;
}
else
{
lean_object* v_pos_6213_; lean_object* v_fst_6214_; uint8_t v___x_6215_; 
v_pos_6213_ = lean_ctor_get(v___x_6207_, 0);
v_fst_6214_ = lean_ctor_get(v_val_6209_, 0);
lean_inc_n(v_fst_6214_, 2);
lean_dec(v_val_6209_);
v___x_6215_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_fst_6214_);
if (v___x_6215_ == 0)
{
lean_dec(v_fst_6214_);
lean_del_object(v___x_6211_);
return v___x_6207_;
}
else
{
lean_object* v___x_6217_; uint8_t v_isShared_6218_; uint8_t v_isSharedCheck_6227_; 
lean_inc(v_pos_6213_);
v_isSharedCheck_6227_ = !lean_is_exclusive(v___x_6207_);
if (v_isSharedCheck_6227_ == 0)
{
lean_object* v_unused_6228_; lean_object* v_unused_6229_; 
v_unused_6228_ = lean_ctor_get(v___x_6207_, 1);
lean_dec(v_unused_6228_);
v_unused_6229_ = lean_ctor_get(v___x_6207_, 0);
lean_dec(v_unused_6229_);
v___x_6217_ = v___x_6207_;
v_isShared_6218_ = v_isSharedCheck_6227_;
goto v_resetjp_6216_;
}
else
{
lean_dec(v___x_6207_);
v___x_6217_ = lean_box(0);
v_isShared_6218_ = v_isSharedCheck_6227_;
goto v_resetjp_6216_;
}
v_resetjp_6216_:
{
lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6222_; 
v___x_6219_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0));
v___x_6220_ = lean_string_append(v___x_6219_, v_fst_6214_);
lean_dec(v_fst_6214_);
if (v_isShared_6212_ == 0)
{
lean_ctor_set(v___x_6211_, 0, v___x_6220_);
v___x_6222_ = v___x_6211_;
goto v_reusejp_6221_;
}
else
{
lean_object* v_reuseFailAlloc_6226_; 
v_reuseFailAlloc_6226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6226_, 0, v___x_6220_);
v___x_6222_ = v_reuseFailAlloc_6226_;
goto v_reusejp_6221_;
}
v_reusejp_6221_:
{
lean_object* v___x_6224_; 
if (v_isShared_6218_ == 0)
{
lean_ctor_set_tag(v___x_6217_, 1);
lean_ctor_set(v___x_6217_, 1, v___x_6222_);
v___x_6224_ = v___x_6217_;
goto v_reusejp_6223_;
}
else
{
lean_object* v_reuseFailAlloc_6225_; 
v_reuseFailAlloc_6225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6225_, 0, v_pos_6213_);
lean_ctor_set(v_reuseFailAlloc_6225_, 1, v___x_6222_);
v___x_6224_ = v_reuseFailAlloc_6225_;
goto v_reusejp_6223_;
}
v_reusejp_6223_:
{
return v___x_6224_;
}
}
}
}
}
}
}
else
{
lean_dec(v_res_6208_);
return v___x_6207_;
}
}
else
{
return v___x_6207_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object* v_limits_6231_, lean_object* v_strict_6232_, lean_object* v_a_6233_){
_start:
{
uint8_t v_strict_boxed_6234_; lean_object* v_res_6235_; 
v_strict_boxed_6234_ = lean_unbox(v_strict_6232_);
v_res_6235_ = l_Std_Http_Protocol_H1_parseTrailerHeader(v_limits_6231_, v_strict_boxed_6234_, v_a_6233_);
lean_dec_ref(v_limits_6231_);
return v_res_6235_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object* v_limits_6236_, lean_object* v_a_6237_){
_start:
{
lean_object* v_maxTrailerHeaders_6238_; uint8_t v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; 
v_maxTrailerHeaders_6238_ = lean_ctor_get(v_limits_6236_, 20);
lean_inc(v_maxTrailerHeaders_6238_);
v___x_6239_ = 1;
v___x_6240_ = lean_box(v___x_6239_);
v___x_6241_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseTrailerHeader___boxed), 3, 2);
lean_closure_set(v___x_6241_, 0, v_limits_6236_);
lean_closure_set(v___x_6241_, 1, v___x_6240_);
v___x_6242_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___x_6241_, v_maxTrailerHeaders_6238_, v_a_6237_);
lean_dec(v_maxTrailerHeaders_6238_);
if (lean_obj_tag(v___x_6242_) == 0)
{
lean_object* v_pos_6243_; lean_object* v_res_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; 
v_pos_6243_ = lean_ctor_get(v___x_6242_, 0);
lean_inc(v_pos_6243_);
v_res_6244_ = lean_ctor_get(v___x_6242_, 1);
lean_inc(v_res_6244_);
lean_dec_ref_known(v___x_6242_, 2);
v___x_6245_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6246_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6245_, v_pos_6243_);
if (lean_obj_tag(v___x_6246_) == 0)
{
lean_object* v_pos_6247_; lean_object* v___x_6249_; uint8_t v_isShared_6250_; uint8_t v_isSharedCheck_6254_; 
v_pos_6247_ = lean_ctor_get(v___x_6246_, 0);
v_isSharedCheck_6254_ = !lean_is_exclusive(v___x_6246_);
if (v_isSharedCheck_6254_ == 0)
{
lean_object* v_unused_6255_; 
v_unused_6255_ = lean_ctor_get(v___x_6246_, 1);
lean_dec(v_unused_6255_);
v___x_6249_ = v___x_6246_;
v_isShared_6250_ = v_isSharedCheck_6254_;
goto v_resetjp_6248_;
}
else
{
lean_inc(v_pos_6247_);
lean_dec(v___x_6246_);
v___x_6249_ = lean_box(0);
v_isShared_6250_ = v_isSharedCheck_6254_;
goto v_resetjp_6248_;
}
v_resetjp_6248_:
{
lean_object* v___x_6252_; 
if (v_isShared_6250_ == 0)
{
lean_ctor_set(v___x_6249_, 1, v_res_6244_);
v___x_6252_ = v___x_6249_;
goto v_reusejp_6251_;
}
else
{
lean_object* v_reuseFailAlloc_6253_; 
v_reuseFailAlloc_6253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6253_, 0, v_pos_6247_);
lean_ctor_set(v_reuseFailAlloc_6253_, 1, v_res_6244_);
v___x_6252_ = v_reuseFailAlloc_6253_;
goto v_reusejp_6251_;
}
v_reusejp_6251_:
{
return v___x_6252_;
}
}
}
else
{
lean_object* v_pos_6256_; lean_object* v_err_6257_; lean_object* v___x_6259_; uint8_t v_isShared_6260_; uint8_t v_isSharedCheck_6264_; 
lean_dec(v_res_6244_);
v_pos_6256_ = lean_ctor_get(v___x_6246_, 0);
v_err_6257_ = lean_ctor_get(v___x_6246_, 1);
v_isSharedCheck_6264_ = !lean_is_exclusive(v___x_6246_);
if (v_isSharedCheck_6264_ == 0)
{
v___x_6259_ = v___x_6246_;
v_isShared_6260_ = v_isSharedCheck_6264_;
goto v_resetjp_6258_;
}
else
{
lean_inc(v_err_6257_);
lean_inc(v_pos_6256_);
lean_dec(v___x_6246_);
v___x_6259_ = lean_box(0);
v_isShared_6260_ = v_isSharedCheck_6264_;
goto v_resetjp_6258_;
}
v_resetjp_6258_:
{
lean_object* v___x_6262_; 
if (v_isShared_6260_ == 0)
{
v___x_6262_ = v___x_6259_;
goto v_reusejp_6261_;
}
else
{
lean_object* v_reuseFailAlloc_6263_; 
v_reuseFailAlloc_6263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6263_, 0, v_pos_6256_);
lean_ctor_set(v_reuseFailAlloc_6263_, 1, v_err_6257_);
v___x_6262_ = v_reuseFailAlloc_6263_;
goto v_reusejp_6261_;
}
v_reusejp_6261_:
{
return v___x_6262_;
}
}
}
}
else
{
return v___x_6242_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t v_c_6265_){
_start:
{
uint32_t v___x_6266_; uint32_t v___x_6274_; uint8_t v___x_6275_; 
v___x_6266_ = lean_uint8_to_uint32(v_c_6265_);
v___x_6274_ = 33;
v___x_6275_ = lean_uint32_dec_le(v___x_6274_, v___x_6266_);
if (v___x_6275_ == 0)
{
goto v___jp_6267_;
}
else
{
uint32_t v___x_6276_; uint8_t v___x_6277_; 
v___x_6276_ = 126;
v___x_6277_ = lean_uint32_dec_le(v___x_6266_, v___x_6276_);
if (v___x_6277_ == 0)
{
goto v___jp_6267_;
}
else
{
return v___x_6277_;
}
}
v___jp_6267_:
{
uint32_t v___x_6268_; uint8_t v___x_6269_; 
v___x_6268_ = 128;
v___x_6269_ = lean_uint32_dec_le(v___x_6268_, v___x_6266_);
if (v___x_6269_ == 0)
{
uint32_t v___x_6270_; uint8_t v___x_6271_; 
v___x_6270_ = 32;
v___x_6271_ = lean_uint32_dec_eq(v___x_6266_, v___x_6270_);
if (v___x_6271_ == 0)
{
uint32_t v___x_6272_; uint8_t v___x_6273_; 
v___x_6272_ = 9;
v___x_6273_ = lean_uint32_dec_eq(v___x_6266_, v___x_6272_);
return v___x_6273_;
}
else
{
return v___x_6271_;
}
}
else
{
return v___x_6269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object* v_c_6278_){
_start:
{
uint8_t v_c_boxed_6279_; uint8_t v_res_6280_; lean_object* v_r_6281_; 
v_c_boxed_6279_ = lean_unbox(v_c_6278_);
v_res_6280_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(v_c_boxed_6279_);
v_r_6281_ = lean_box(v_res_6280_);
return v_r_6281_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t v___y_6282_){
_start:
{
uint32_t v___x_6283_; uint32_t v___x_6291_; uint8_t v___x_6292_; 
v___x_6283_ = lean_uint8_to_uint32(v___y_6282_);
v___x_6291_ = 33;
v___x_6292_ = lean_uint32_dec_le(v___x_6291_, v___x_6283_);
if (v___x_6292_ == 0)
{
goto v___jp_6284_;
}
else
{
uint32_t v___x_6293_; uint8_t v___x_6294_; 
v___x_6293_ = 126;
v___x_6294_ = lean_uint32_dec_le(v___x_6283_, v___x_6293_);
if (v___x_6294_ == 0)
{
goto v___jp_6284_;
}
else
{
return v___x_6294_;
}
}
v___jp_6284_:
{
uint32_t v___x_6285_; uint8_t v___x_6286_; 
v___x_6285_ = 128;
v___x_6286_ = lean_uint32_dec_le(v___x_6285_, v___x_6283_);
if (v___x_6286_ == 0)
{
uint32_t v___x_6287_; uint8_t v___x_6288_; 
v___x_6287_ = 32;
v___x_6288_ = lean_uint32_dec_eq(v___x_6283_, v___x_6287_);
if (v___x_6288_ == 0)
{
uint32_t v___x_6289_; uint8_t v___x_6290_; 
v___x_6289_ = 9;
v___x_6290_ = lean_uint32_dec_eq(v___x_6283_, v___x_6289_);
return v___x_6290_;
}
else
{
return v___x_6288_;
}
}
else
{
return v___x_6286_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object* v___y_6295_){
_start:
{
uint8_t v___y_559__boxed_6296_; uint8_t v_res_6297_; lean_object* v_r_6298_; 
v___y_559__boxed_6296_ = lean_unbox(v___y_6295_);
v_res_6297_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(v___y_559__boxed_6296_);
v_r_6298_ = lean_box(v_res_6297_);
return v_r_6298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object* v_limits_6300_, lean_object* v_a_6301_){
_start:
{
lean_object* v___y_6303_; lean_object* v___y_6304_; lean_object* v_maxReasonPhraseLength_6310_; lean_object* v_array_6311_; lean_object* v_idx_6312_; lean_object* v___x_6314_; uint8_t v_isShared_6315_; uint8_t v_isSharedCheck_6374_; 
v_maxReasonPhraseLength_6310_ = lean_ctor_get(v_limits_6300_, 19);
v_array_6311_ = lean_ctor_get(v_a_6301_, 0);
v_idx_6312_ = lean_ctor_get(v_a_6301_, 1);
v_isSharedCheck_6374_ = !lean_is_exclusive(v_a_6301_);
if (v_isSharedCheck_6374_ == 0)
{
v___x_6314_ = v_a_6301_;
v_isShared_6315_ = v_isSharedCheck_6374_;
goto v_resetjp_6313_;
}
else
{
lean_inc(v_idx_6312_);
lean_inc(v_array_6311_);
lean_dec(v_a_6301_);
v___x_6314_ = lean_box(0);
v_isShared_6315_ = v_isSharedCheck_6374_;
goto v_resetjp_6313_;
}
v___jp_6302_:
{
lean_object* v___x_6305_; lean_object* v___x_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; lean_object* v___x_6309_; 
v___x_6305_ = l_ByteSlice_toByteArray(v___y_6303_);
lean_dec_ref(v___y_6303_);
v___x_6306_ = lean_unsigned_to_nat(0u);
v___x_6307_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_6308_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_6305_, v___x_6306_, v___x_6307_);
lean_dec_ref(v___x_6305_);
v___x_6309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6309_, 0, v___y_6304_);
lean_ctor_set(v___x_6309_, 1, v___x_6308_);
return v___x_6309_;
}
v_resetjp_6313_:
{
lean_object* v___f_6316_; lean_object* v___y_6318_; lean_object* v_lower_6319_; lean_object* v_upper_6320_; lean_object* v___y_6341_; lean_object* v___y_6342_; lean_object* v___y_6343_; lean_object* v___y_6344_; lean_object* v___y_6347_; lean_object* v_stop_6354_; lean_object* v___y_6356_; lean_object* v___y_6364_; lean_object* v___x_6372_; uint8_t v___x_6373_; 
v___f_6316_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0));
v_stop_6354_ = lean_nat_add(v_idx_6312_, v_maxReasonPhraseLength_6310_);
v___x_6372_ = lean_byte_array_size(v_array_6311_);
v___x_6373_ = lean_nat_dec_le(v_stop_6354_, v___x_6372_);
if (v___x_6373_ == 0)
{
v___y_6364_ = v___x_6372_;
goto v___jp_6363_;
}
else
{
lean_inc(v_stop_6354_);
v___y_6364_ = v_stop_6354_;
goto v___jp_6363_;
}
v___jp_6317_:
{
lean_object* v___x_6321_; lean_object* v___x_6322_; uint8_t v___x_6323_; 
v___x_6321_ = l_ByteArray_toByteSlice(v_array_6311_, v_lower_6319_, v_upper_6320_);
v___x_6322_ = l_ByteSlice_size(v___x_6321_);
v___x_6323_ = lean_nat_dec_eq(v___x_6322_, v_maxReasonPhraseLength_6310_);
lean_dec(v___x_6322_);
if (v___x_6323_ == 0)
{
v___y_6303_ = v___x_6321_;
v___y_6304_ = v___y_6318_;
goto v___jp_6302_;
}
else
{
lean_object* v___x_6324_; lean_object* v___x_6325_; lean_object* v_snd_6326_; lean_object* v_snd_6327_; uint8_t v___x_6328_; 
v___x_6324_ = lean_unsigned_to_nat(0u);
v___x_6325_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_6316_, v___x_6324_, v___y_6318_);
v_snd_6326_ = lean_ctor_get(v___x_6325_, 1);
lean_inc(v_snd_6326_);
lean_dec_ref(v___x_6325_);
v_snd_6327_ = lean_ctor_get(v_snd_6326_, 1);
v___x_6328_ = lean_unbox(v_snd_6327_);
if (v___x_6328_ == 0)
{
lean_object* v_fst_6329_; 
v_fst_6329_ = lean_ctor_get(v_snd_6326_, 0);
lean_inc(v_fst_6329_);
lean_dec(v_snd_6326_);
v___y_6303_ = v___x_6321_;
v___y_6304_ = v_fst_6329_;
goto v___jp_6302_;
}
else
{
lean_object* v_fst_6330_; lean_object* v___x_6332_; uint8_t v_isShared_6333_; uint8_t v_isSharedCheck_6338_; 
lean_dec_ref(v___x_6321_);
v_fst_6330_ = lean_ctor_get(v_snd_6326_, 0);
v_isSharedCheck_6338_ = !lean_is_exclusive(v_snd_6326_);
if (v_isSharedCheck_6338_ == 0)
{
lean_object* v_unused_6339_; 
v_unused_6339_ = lean_ctor_get(v_snd_6326_, 1);
lean_dec(v_unused_6339_);
v___x_6332_ = v_snd_6326_;
v_isShared_6333_ = v_isSharedCheck_6338_;
goto v_resetjp_6331_;
}
else
{
lean_inc(v_fst_6330_);
lean_dec(v_snd_6326_);
v___x_6332_ = lean_box(0);
v_isShared_6333_ = v_isSharedCheck_6338_;
goto v_resetjp_6331_;
}
v_resetjp_6331_:
{
lean_object* v___x_6334_; lean_object* v___x_6336_; 
v___x_6334_ = lean_box(0);
if (v_isShared_6333_ == 0)
{
lean_ctor_set_tag(v___x_6332_, 1);
lean_ctor_set(v___x_6332_, 1, v___x_6334_);
v___x_6336_ = v___x_6332_;
goto v_reusejp_6335_;
}
else
{
lean_object* v_reuseFailAlloc_6337_; 
v_reuseFailAlloc_6337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6337_, 0, v_fst_6330_);
lean_ctor_set(v_reuseFailAlloc_6337_, 1, v___x_6334_);
v___x_6336_ = v_reuseFailAlloc_6337_;
goto v_reusejp_6335_;
}
v_reusejp_6335_:
{
return v___x_6336_;
}
}
}
}
}
v___jp_6340_:
{
uint8_t v___x_6345_; 
v___x_6345_ = lean_nat_dec_le(v___y_6342_, v___y_6343_);
if (v___x_6345_ == 0)
{
lean_dec(v___y_6342_);
v___y_6318_ = v___y_6341_;
v_lower_6319_ = v___y_6344_;
v_upper_6320_ = v___y_6343_;
goto v___jp_6317_;
}
else
{
lean_dec(v___y_6343_);
v___y_6318_ = v___y_6341_;
v_lower_6319_ = v___y_6344_;
v_upper_6320_ = v___y_6342_;
goto v___jp_6317_;
}
}
v___jp_6346_:
{
lean_object* v___x_6349_; 
lean_inc(v___y_6347_);
lean_inc_ref(v_array_6311_);
if (v_isShared_6315_ == 0)
{
lean_ctor_set(v___x_6314_, 1, v___y_6347_);
v___x_6349_ = v___x_6314_;
goto v_reusejp_6348_;
}
else
{
lean_object* v_reuseFailAlloc_6353_; 
v_reuseFailAlloc_6353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6353_, 0, v_array_6311_);
lean_ctor_set(v_reuseFailAlloc_6353_, 1, v___y_6347_);
v___x_6349_ = v_reuseFailAlloc_6353_;
goto v_reusejp_6348_;
}
v_reusejp_6348_:
{
lean_object* v___x_6350_; lean_object* v___x_6351_; uint8_t v___x_6352_; 
v___x_6350_ = lean_unsigned_to_nat(0u);
v___x_6351_ = lean_byte_array_size(v_array_6311_);
v___x_6352_ = lean_nat_dec_le(v_idx_6312_, v___x_6350_);
if (v___x_6352_ == 0)
{
v___y_6341_ = v___x_6349_;
v___y_6342_ = v___y_6347_;
v___y_6343_ = v___x_6351_;
v___y_6344_ = v_idx_6312_;
goto v___jp_6340_;
}
else
{
lean_dec(v_idx_6312_);
v___y_6341_ = v___x_6349_;
v___y_6342_ = v___y_6347_;
v___y_6343_ = v___x_6351_;
v___y_6344_ = v___x_6350_;
goto v___jp_6340_;
}
}
}
v___jp_6355_:
{
lean_object* v___x_6357_; uint8_t v___x_6358_; 
v___x_6357_ = lean_byte_array_size(v_array_6311_);
v___x_6358_ = lean_nat_dec_le(v___x_6357_, v___y_6356_);
if (v___x_6358_ == 0)
{
lean_dec(v_stop_6354_);
v___y_6347_ = v___y_6356_;
goto v___jp_6346_;
}
else
{
uint8_t v___x_6359_; 
v___x_6359_ = lean_nat_dec_lt(v___y_6356_, v_stop_6354_);
lean_dec(v_stop_6354_);
if (v___x_6359_ == 0)
{
v___y_6347_ = v___y_6356_;
goto v___jp_6346_;
}
else
{
lean_object* v___x_6360_; lean_object* v___x_6361_; lean_object* v___x_6362_; 
lean_del_object(v___x_6314_);
lean_dec(v_idx_6312_);
v___x_6360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6360_, 0, v_array_6311_);
lean_ctor_set(v___x_6360_, 1, v___y_6356_);
v___x_6361_ = lean_box(0);
v___x_6362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6362_, 0, v___x_6360_);
lean_ctor_set(v___x_6362_, 1, v___x_6361_);
return v___x_6362_;
}
}
}
v___jp_6363_:
{
uint8_t v___x_6365_; 
v___x_6365_ = lean_nat_dec_le(v_idx_6312_, v___y_6364_);
if (v___x_6365_ == 0)
{
lean_dec(v___y_6364_);
lean_inc(v_idx_6312_);
v___y_6356_ = v_idx_6312_;
goto v___jp_6355_;
}
else
{
lean_object* v___x_6366_; uint8_t v___x_6367_; 
v___x_6366_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_6367_ = lean_nat_dec_lt(v___y_6364_, v___x_6366_);
if (v___x_6367_ == 0)
{
lean_dec(v___y_6364_);
lean_inc(v_idx_6312_);
v___y_6356_ = v_idx_6312_;
goto v___jp_6355_;
}
else
{
size_t v___x_6368_; size_t v___x_6369_; size_t v___x_6370_; lean_object* v___x_6371_; 
v___x_6368_ = lean_usize_of_nat(v_idx_6312_);
v___x_6369_ = lean_usize_of_nat(v___y_6364_);
lean_dec(v___y_6364_);
v___x_6370_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_array_6311_, v___x_6368_, v___x_6369_);
v___x_6371_ = lean_usize_to_nat(v___x_6370_);
v___y_6356_ = v___x_6371_;
goto v___jp_6355_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object* v_limits_6375_, lean_object* v_a_6376_){
_start:
{
lean_object* v_res_6377_; 
v_res_6377_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6375_, v_a_6376_);
lean_dec_ref(v_limits_6375_);
return v_res_6377_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object* v_x_6378_){
_start:
{
if (lean_obj_tag(v_x_6378_) == 0)
{
uint8_t v___x_6379_; 
v___x_6379_ = 1;
return v___x_6379_;
}
else
{
lean_object* v_head_6380_; lean_object* v_tail_6381_; uint32_t v___x_6387_; uint32_t v___x_6388_; uint8_t v___x_6389_; 
v_head_6380_ = lean_ctor_get(v_x_6378_, 0);
v_tail_6381_ = lean_ctor_get(v_x_6378_, 1);
v___x_6387_ = 9;
v___x_6388_ = lean_unbox_uint32(v_head_6380_);
v___x_6389_ = lean_uint32_dec_eq(v___x_6388_, v___x_6387_);
if (v___x_6389_ == 0)
{
uint32_t v___x_6390_; uint32_t v___x_6391_; uint8_t v___x_6392_; 
v___x_6390_ = 32;
v___x_6391_ = lean_unbox_uint32(v_head_6380_);
v___x_6392_ = lean_uint32_dec_eq(v___x_6391_, v___x_6390_);
if (v___x_6392_ == 0)
{
uint32_t v___x_6393_; uint32_t v___x_6394_; uint8_t v___x_6395_; 
v___x_6393_ = 33;
v___x_6394_ = lean_unbox_uint32(v_head_6380_);
v___x_6395_ = lean_uint32_dec_le(v___x_6393_, v___x_6394_);
if (v___x_6395_ == 0)
{
goto v___jp_6382_;
}
else
{
uint32_t v___x_6396_; uint32_t v___x_6397_; uint8_t v___x_6398_; 
v___x_6396_ = 126;
v___x_6397_ = lean_unbox_uint32(v_head_6380_);
v___x_6398_ = lean_uint32_dec_le(v___x_6397_, v___x_6396_);
if (v___x_6398_ == 0)
{
goto v___jp_6382_;
}
else
{
v_x_6378_ = v_tail_6381_;
goto _start;
}
}
}
else
{
v_x_6378_ = v_tail_6381_;
goto _start;
}
}
else
{
v_x_6378_ = v_tail_6381_;
goto _start;
}
v___jp_6382_:
{
uint32_t v___x_6383_; uint32_t v___x_6384_; uint8_t v___x_6385_; 
v___x_6383_ = 128;
v___x_6384_ = lean_unbox_uint32(v_head_6380_);
v___x_6385_ = lean_uint32_dec_le(v___x_6383_, v___x_6384_);
if (v___x_6385_ == 0)
{
return v___x_6385_;
}
else
{
v_x_6378_ = v_tail_6381_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object* v_x_6402_){
_start:
{
uint8_t v_res_6403_; lean_object* v_r_6404_; 
v_res_6403_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v_x_6402_);
lean_dec(v_x_6402_);
v_r_6404_ = lean_box(v_res_6403_);
return v_r_6404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object* v_limits_6408_, lean_object* v_a_6409_){
_start:
{
lean_object* v___y_6414_; lean_object* v___y_6418_; lean_object* v_array_6421_; lean_object* v_idx_6422_; lean_object* v___x_6423_; uint8_t v___x_6424_; 
v_array_6421_ = lean_ctor_get(v_a_6409_, 0);
v_idx_6422_ = lean_ctor_get(v_a_6409_, 1);
v___x_6423_ = lean_byte_array_size(v_array_6421_);
v___x_6424_ = lean_nat_dec_lt(v_idx_6422_, v___x_6423_);
if (v___x_6424_ == 0)
{
lean_object* v___x_6425_; lean_object* v___x_6426_; 
v___x_6425_ = lean_box(0);
v___x_6426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6426_, 0, v_a_6409_);
lean_ctor_set(v___x_6426_, 1, v___x_6425_);
return v___x_6426_;
}
else
{
uint8_t v_c_6427_; uint8_t v___x_6428_; uint8_t v___x_6429_; 
v_c_6427_ = lean_byte_array_fget(v_array_6421_, v_idx_6422_);
v___x_6428_ = 48;
v___x_6429_ = lean_uint8_dec_le(v___x_6428_, v_c_6427_);
if (v___x_6429_ == 0)
{
goto v___jp_6410_;
}
else
{
uint8_t v___x_6430_; uint8_t v___x_6431_; 
v___x_6430_ = 57;
v___x_6431_ = lean_uint8_dec_le(v_c_6427_, v___x_6430_);
if (v___x_6431_ == 0)
{
goto v___jp_6410_;
}
else
{
lean_object* v___x_6433_; uint8_t v_isShared_6434_; uint8_t v_isSharedCheck_6531_; 
lean_inc(v_idx_6422_);
lean_inc_ref(v_array_6421_);
v_isSharedCheck_6531_ = !lean_is_exclusive(v_a_6409_);
if (v_isSharedCheck_6531_ == 0)
{
lean_object* v_unused_6532_; lean_object* v_unused_6533_; 
v_unused_6532_ = lean_ctor_get(v_a_6409_, 1);
lean_dec(v_unused_6532_);
v_unused_6533_ = lean_ctor_get(v_a_6409_, 0);
lean_dec(v_unused_6533_);
v___x_6433_ = v_a_6409_;
v_isShared_6434_ = v_isSharedCheck_6531_;
goto v_resetjp_6432_;
}
else
{
lean_dec(v_a_6409_);
v___x_6433_ = lean_box(0);
v_isShared_6434_ = v_isSharedCheck_6531_;
goto v_resetjp_6432_;
}
v_resetjp_6432_:
{
lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v_it_x27_6438_; 
v___x_6435_ = lean_unsigned_to_nat(1u);
v___x_6436_ = lean_nat_add(v_idx_6422_, v___x_6435_);
lean_dec(v_idx_6422_);
lean_inc(v___x_6436_);
lean_inc_ref(v_array_6421_);
if (v_isShared_6434_ == 0)
{
lean_ctor_set(v___x_6433_, 1, v___x_6436_);
v_it_x27_6438_ = v___x_6433_;
goto v_reusejp_6437_;
}
else
{
lean_object* v_reuseFailAlloc_6530_; 
v_reuseFailAlloc_6530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6530_, 0, v_array_6421_);
lean_ctor_set(v_reuseFailAlloc_6530_, 1, v___x_6436_);
v_it_x27_6438_ = v_reuseFailAlloc_6530_;
goto v_reusejp_6437_;
}
v_reusejp_6437_:
{
uint8_t v___x_6442_; 
v___x_6442_ = lean_nat_dec_lt(v___x_6436_, v___x_6423_);
if (v___x_6442_ == 0)
{
lean_object* v___x_6443_; lean_object* v___x_6444_; 
lean_dec(v___x_6436_);
lean_dec_ref(v_array_6421_);
v___x_6443_ = lean_box(0);
v___x_6444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6444_, 0, v_it_x27_6438_);
lean_ctor_set(v___x_6444_, 1, v___x_6443_);
return v___x_6444_;
}
else
{
uint8_t v_c_6445_; uint8_t v___x_6446_; 
v_c_6445_ = lean_byte_array_fget(v_array_6421_, v___x_6436_);
v___x_6446_ = lean_uint8_dec_le(v___x_6428_, v_c_6445_);
if (v___x_6446_ == 0)
{
lean_dec(v___x_6436_);
lean_dec_ref(v_array_6421_);
goto v___jp_6439_;
}
else
{
uint8_t v___x_6447_; 
v___x_6447_ = lean_uint8_dec_le(v_c_6445_, v___x_6430_);
if (v___x_6447_ == 0)
{
lean_dec(v___x_6436_);
lean_dec_ref(v_array_6421_);
goto v___jp_6439_;
}
else
{
lean_object* v___x_6448_; lean_object* v_it_x27_6449_; uint8_t v___x_6453_; 
lean_dec_ref(v_it_x27_6438_);
v___x_6448_ = lean_nat_add(v___x_6436_, v___x_6435_);
lean_dec(v___x_6436_);
lean_inc(v___x_6448_);
lean_inc_ref(v_array_6421_);
v_it_x27_6449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6449_, 0, v_array_6421_);
lean_ctor_set(v_it_x27_6449_, 1, v___x_6448_);
v___x_6453_ = lean_nat_dec_lt(v___x_6448_, v___x_6423_);
if (v___x_6453_ == 0)
{
lean_object* v___x_6454_; lean_object* v___x_6455_; 
lean_dec(v___x_6448_);
lean_dec_ref(v_array_6421_);
v___x_6454_ = lean_box(0);
v___x_6455_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6455_, 0, v_it_x27_6449_);
lean_ctor_set(v___x_6455_, 1, v___x_6454_);
return v___x_6455_;
}
else
{
uint8_t v_c_6456_; uint8_t v___x_6457_; 
v_c_6456_ = lean_byte_array_fget(v_array_6421_, v___x_6448_);
v___x_6457_ = lean_uint8_dec_le(v___x_6428_, v_c_6456_);
if (v___x_6457_ == 0)
{
lean_dec(v___x_6448_);
lean_dec_ref(v_array_6421_);
goto v___jp_6450_;
}
else
{
uint8_t v___x_6458_; 
v___x_6458_ = lean_uint8_dec_le(v_c_6456_, v___x_6430_);
if (v___x_6458_ == 0)
{
lean_dec(v___x_6448_);
lean_dec_ref(v_array_6421_);
goto v___jp_6450_;
}
else
{
lean_object* v___x_6459_; uint32_t v___x_6460_; uint32_t v___x_6461_; lean_object* v___x_6462_; lean_object* v_it_x27_6463_; uint32_t v___x_6464_; lean_object* v___x_6465_; lean_object* v___x_6466_; lean_object* v___x_6467_; lean_object* v___x_6468_; lean_object* v___x_6469_; lean_object* v___x_6470_; lean_object* v___x_6471_; lean_object* v___x_6472_; lean_object* v___x_6473_; lean_object* v___x_6474_; lean_object* v___x_6475_; lean_object* v___x_6476_; lean_object* v___y_6478_; lean_object* v___y_6479_; lean_object* v_pos_6510_; lean_object* v_idx_6511_; lean_object* v_err_6512_; uint8_t v___x_6516_; 
lean_dec_ref_known(v_it_x27_6449_, 2);
v___x_6459_ = lean_unsigned_to_nat(48u);
v___x_6460_ = lean_uint8_to_uint32(v_c_6427_);
v___x_6461_ = lean_uint8_to_uint32(v_c_6445_);
v___x_6462_ = lean_nat_add(v___x_6448_, v___x_6435_);
lean_dec(v___x_6448_);
lean_inc(v___x_6462_);
lean_inc_ref(v_array_6421_);
v_it_x27_6463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6463_, 0, v_array_6421_);
lean_ctor_set(v_it_x27_6463_, 1, v___x_6462_);
v___x_6464_ = lean_uint8_to_uint32(v_c_6456_);
v___x_6465_ = lean_uint32_to_nat(v___x_6460_);
v___x_6466_ = lean_nat_sub(v___x_6465_, v___x_6459_);
lean_dec(v___x_6465_);
v___x_6467_ = lean_unsigned_to_nat(100u);
v___x_6468_ = lean_nat_mul(v___x_6466_, v___x_6467_);
lean_dec(v___x_6466_);
v___x_6469_ = lean_uint32_to_nat(v___x_6461_);
v___x_6470_ = lean_nat_sub(v___x_6469_, v___x_6459_);
lean_dec(v___x_6469_);
v___x_6471_ = lean_unsigned_to_nat(10u);
v___x_6472_ = lean_nat_mul(v___x_6470_, v___x_6471_);
lean_dec(v___x_6470_);
v___x_6473_ = lean_nat_add(v___x_6468_, v___x_6472_);
lean_dec(v___x_6472_);
lean_dec(v___x_6468_);
v___x_6474_ = lean_uint32_to_nat(v___x_6464_);
v___x_6475_ = lean_nat_sub(v___x_6474_, v___x_6459_);
lean_dec(v___x_6474_);
v___x_6476_ = lean_nat_add(v___x_6473_, v___x_6475_);
lean_dec(v___x_6475_);
lean_dec(v___x_6473_);
v___x_6516_ = lean_nat_dec_lt(v___x_6462_, v___x_6423_);
if (v___x_6516_ == 0)
{
lean_object* v___x_6517_; 
lean_dec_ref(v_array_6421_);
v___x_6517_ = lean_box(0);
lean_inc(v___x_6462_);
v_pos_6510_ = v_it_x27_6463_;
v_idx_6511_ = v___x_6462_;
v_err_6512_ = v___x_6517_;
goto v___jp_6509_;
}
else
{
uint8_t v___x_6518_; uint8_t v_got_6519_; uint8_t v___x_6520_; 
v___x_6518_ = 32;
v_got_6519_ = lean_byte_array_fget(v_array_6421_, v___x_6462_);
v___x_6520_ = lean_uint8_dec_eq(v_got_6519_, v___x_6518_);
if (v___x_6520_ == 0)
{
lean_object* v___x_6521_; 
lean_dec_ref(v_array_6421_);
v___x_6521_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
lean_inc(v___x_6462_);
v_pos_6510_ = v_it_x27_6463_;
v_idx_6511_ = v___x_6462_;
v_err_6512_ = v___x_6521_;
goto v___jp_6509_;
}
else
{
lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; 
lean_dec_ref_known(v_it_x27_6463_, 2);
v___x_6522_ = lean_nat_add(v___x_6462_, v___x_6435_);
v___x_6523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6523_, 0, v_array_6421_);
lean_ctor_set(v___x_6523_, 1, v___x_6522_);
v___x_6524_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6408_, v___x_6523_);
if (lean_obj_tag(v___x_6524_) == 0)
{
lean_object* v_pos_6525_; lean_object* v_res_6526_; 
lean_dec(v___x_6462_);
v_pos_6525_ = lean_ctor_get(v___x_6524_, 0);
lean_inc(v_pos_6525_);
v_res_6526_ = lean_ctor_get(v___x_6524_, 1);
lean_inc(v_res_6526_);
lean_dec_ref_known(v___x_6524_, 2);
v___y_6478_ = v_pos_6525_;
v___y_6479_ = v_res_6526_;
goto v___jp_6477_;
}
else
{
lean_object* v_pos_6527_; lean_object* v___x_6528_; lean_object* v_idx_6529_; 
v_pos_6527_ = lean_ctor_get(v___x_6524_, 0);
lean_inc(v_pos_6527_);
lean_dec_ref_known(v___x_6524_, 2);
v___x_6528_ = lean_box(0);
v_idx_6529_ = lean_ctor_get(v_pos_6527_, 1);
lean_inc(v_idx_6529_);
v_pos_6510_ = v_pos_6527_;
v_idx_6511_ = v_idx_6529_;
v_err_6512_ = v___x_6528_;
goto v___jp_6509_;
}
}
}
v___jp_6477_:
{
lean_object* v___x_6480_; lean_object* v___x_6481_; 
v___x_6480_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6481_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6480_, v___y_6478_);
if (lean_obj_tag(v___x_6481_) == 0)
{
lean_object* v_pos_6482_; lean_object* v___x_6484_; uint8_t v_isShared_6485_; uint8_t v_isSharedCheck_6498_; 
v_pos_6482_ = lean_ctor_get(v___x_6481_, 0);
v_isSharedCheck_6498_ = !lean_is_exclusive(v___x_6481_);
if (v_isSharedCheck_6498_ == 0)
{
lean_object* v_unused_6499_; 
v_unused_6499_ = lean_ctor_get(v___x_6481_, 1);
lean_dec(v_unused_6499_);
v___x_6484_ = v___x_6481_;
v_isShared_6485_ = v_isSharedCheck_6498_;
goto v_resetjp_6483_;
}
else
{
lean_inc(v_pos_6482_);
lean_dec(v___x_6481_);
v___x_6484_ = lean_box(0);
v_isShared_6485_ = v_isSharedCheck_6498_;
goto v_resetjp_6483_;
}
v_resetjp_6483_:
{
uint8_t v___x_6486_; 
v___x_6486_ = lean_nat_dec_lt(v___x_6476_, v___x_6467_);
if (v___x_6486_ == 0)
{
lean_object* v___x_6487_; uint8_t v___x_6488_; 
v___x_6487_ = lean_unsigned_to_nat(600u);
v___x_6488_ = lean_nat_dec_le(v___x_6487_, v___x_6476_);
if (v___x_6488_ == 0)
{
lean_object* v___x_6489_; uint8_t v___x_6490_; 
lean_inc_ref(v___y_6479_);
v___x_6489_ = l_String_toListImpl(v___y_6479_);
v___x_6490_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v___x_6489_);
lean_dec(v___x_6489_);
if (v___x_6490_ == 0)
{
lean_del_object(v___x_6484_);
lean_dec_ref(v___y_6479_);
lean_dec(v___x_6476_);
v___y_6418_ = v_pos_6482_;
goto v___jp_6417_;
}
else
{
lean_object* v___x_6491_; uint16_t v___x_6492_; lean_object* v___x_6493_; 
v___x_6491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6491_, 0, v___y_6479_);
v___x_6492_ = lean_uint16_of_nat(v___x_6476_);
lean_dec(v___x_6476_);
v___x_6493_ = l_Std_Http_Status_ofCode(v___x_6491_, v___x_6492_);
if (lean_obj_tag(v___x_6493_) == 1)
{
lean_object* v_val_6494_; lean_object* v___x_6496_; 
v_val_6494_ = lean_ctor_get(v___x_6493_, 0);
lean_inc(v_val_6494_);
lean_dec_ref_known(v___x_6493_, 1);
if (v_isShared_6485_ == 0)
{
lean_ctor_set(v___x_6484_, 1, v_val_6494_);
v___x_6496_ = v___x_6484_;
goto v_reusejp_6495_;
}
else
{
lean_object* v_reuseFailAlloc_6497_; 
v_reuseFailAlloc_6497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6497_, 0, v_pos_6482_);
lean_ctor_set(v_reuseFailAlloc_6497_, 1, v_val_6494_);
v___x_6496_ = v_reuseFailAlloc_6497_;
goto v_reusejp_6495_;
}
v_reusejp_6495_:
{
return v___x_6496_;
}
}
else
{
lean_dec(v___x_6493_);
lean_del_object(v___x_6484_);
v___y_6418_ = v_pos_6482_;
goto v___jp_6417_;
}
}
}
else
{
lean_del_object(v___x_6484_);
lean_dec_ref(v___y_6479_);
lean_dec(v___x_6476_);
v___y_6414_ = v_pos_6482_;
goto v___jp_6413_;
}
}
else
{
lean_del_object(v___x_6484_);
lean_dec_ref(v___y_6479_);
lean_dec(v___x_6476_);
v___y_6414_ = v_pos_6482_;
goto v___jp_6413_;
}
}
}
else
{
lean_object* v_pos_6500_; lean_object* v_err_6501_; lean_object* v___x_6503_; uint8_t v_isShared_6504_; uint8_t v_isSharedCheck_6508_; 
lean_dec_ref(v___y_6479_);
lean_dec(v___x_6476_);
v_pos_6500_ = lean_ctor_get(v___x_6481_, 0);
v_err_6501_ = lean_ctor_get(v___x_6481_, 1);
v_isSharedCheck_6508_ = !lean_is_exclusive(v___x_6481_);
if (v_isSharedCheck_6508_ == 0)
{
v___x_6503_ = v___x_6481_;
v_isShared_6504_ = v_isSharedCheck_6508_;
goto v_resetjp_6502_;
}
else
{
lean_inc(v_err_6501_);
lean_inc(v_pos_6500_);
lean_dec(v___x_6481_);
v___x_6503_ = lean_box(0);
v_isShared_6504_ = v_isSharedCheck_6508_;
goto v_resetjp_6502_;
}
v_resetjp_6502_:
{
lean_object* v___x_6506_; 
if (v_isShared_6504_ == 0)
{
v___x_6506_ = v___x_6503_;
goto v_reusejp_6505_;
}
else
{
lean_object* v_reuseFailAlloc_6507_; 
v_reuseFailAlloc_6507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6507_, 0, v_pos_6500_);
lean_ctor_set(v_reuseFailAlloc_6507_, 1, v_err_6501_);
v___x_6506_ = v_reuseFailAlloc_6507_;
goto v_reusejp_6505_;
}
v_reusejp_6505_:
{
return v___x_6506_;
}
}
}
}
v___jp_6509_:
{
uint8_t v___x_6513_; 
v___x_6513_ = lean_nat_dec_eq(v___x_6462_, v_idx_6511_);
lean_dec(v_idx_6511_);
lean_dec(v___x_6462_);
if (v___x_6513_ == 0)
{
lean_object* v___x_6514_; 
lean_dec(v___x_6476_);
lean_inc(v_err_6512_);
v___x_6514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6514_, 0, v_pos_6510_);
lean_ctor_set(v___x_6514_, 1, v_err_6512_);
return v___x_6514_;
}
else
{
lean_object* v___x_6515_; 
v___x_6515_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___y_6478_ = v_pos_6510_;
v___y_6479_ = v___x_6515_;
goto v___jp_6477_;
}
}
}
}
}
v___jp_6450_:
{
lean_object* v___x_6451_; lean_object* v___x_6452_; 
v___x_6451_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6452_, 0, v_it_x27_6449_);
lean_ctor_set(v___x_6452_, 1, v___x_6451_);
return v___x_6452_;
}
}
}
}
v___jp_6439_:
{
lean_object* v___x_6440_; lean_object* v___x_6441_; 
v___x_6440_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6441_, 0, v_it_x27_6438_);
lean_ctor_set(v___x_6441_, 1, v___x_6440_);
return v___x_6441_;
}
}
}
}
}
}
v___jp_6410_:
{
lean_object* v___x_6411_; lean_object* v___x_6412_; 
v___x_6411_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6412_, 0, v_a_6409_);
lean_ctor_set(v___x_6412_, 1, v___x_6411_);
return v___x_6412_;
}
v___jp_6413_:
{
lean_object* v___x_6415_; lean_object* v___x_6416_; 
v___x_6415_ = lean_box(52);
v___x_6416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6416_, 0, v___y_6414_);
lean_ctor_set(v___x_6416_, 1, v___x_6415_);
return v___x_6416_;
}
v___jp_6417_:
{
lean_object* v___x_6419_; lean_object* v___x_6420_; 
v___x_6419_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1));
v___x_6420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6420_, 0, v___y_6418_);
lean_ctor_set(v___x_6420_, 1, v___x_6419_);
return v___x_6420_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object* v_limits_6534_, lean_object* v_a_6535_){
_start:
{
lean_object* v_res_6536_; 
v_res_6536_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6534_, v_a_6535_);
lean_dec_ref(v_limits_6534_);
return v_res_6536_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object* v_limits_6537_, lean_object* v_a_6538_){
_start:
{
lean_object* v___x_6539_; 
v___x_6539_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6538_);
if (lean_obj_tag(v___x_6539_) == 0)
{
lean_object* v_pos_6540_; lean_object* v_res_6541_; lean_object* v___x_6543_; uint8_t v_isShared_6544_; uint8_t v_isSharedCheck_6615_; 
v_pos_6540_ = lean_ctor_get(v___x_6539_, 0);
v_res_6541_ = lean_ctor_get(v___x_6539_, 1);
v_isSharedCheck_6615_ = !lean_is_exclusive(v___x_6539_);
if (v_isSharedCheck_6615_ == 0)
{
v___x_6543_ = v___x_6539_;
v_isShared_6544_ = v_isSharedCheck_6615_;
goto v_resetjp_6542_;
}
else
{
lean_inc(v_res_6541_);
lean_inc(v_pos_6540_);
lean_dec(v___x_6539_);
v___x_6543_ = lean_box(0);
v_isShared_6544_ = v_isSharedCheck_6615_;
goto v_resetjp_6542_;
}
v_resetjp_6542_:
{
lean_object* v_array_6545_; lean_object* v_idx_6546_; lean_object* v___x_6547_; uint8_t v___x_6548_; 
v_array_6545_ = lean_ctor_get(v_pos_6540_, 0);
v_idx_6546_ = lean_ctor_get(v_pos_6540_, 1);
v___x_6547_ = lean_byte_array_size(v_array_6545_);
v___x_6548_ = lean_nat_dec_lt(v_idx_6546_, v___x_6547_);
if (v___x_6548_ == 0)
{
lean_object* v___x_6549_; lean_object* v___x_6551_; 
lean_dec(v_res_6541_);
v___x_6549_ = lean_box(0);
if (v_isShared_6544_ == 0)
{
lean_ctor_set_tag(v___x_6543_, 1);
lean_ctor_set(v___x_6543_, 1, v___x_6549_);
v___x_6551_ = v___x_6543_;
goto v_reusejp_6550_;
}
else
{
lean_object* v_reuseFailAlloc_6552_; 
v_reuseFailAlloc_6552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6552_, 0, v_pos_6540_);
lean_ctor_set(v_reuseFailAlloc_6552_, 1, v___x_6549_);
v___x_6551_ = v_reuseFailAlloc_6552_;
goto v_reusejp_6550_;
}
v_reusejp_6550_:
{
return v___x_6551_;
}
}
else
{
uint8_t v___x_6553_; uint8_t v_got_6554_; uint8_t v___x_6555_; 
v___x_6553_ = 32;
v_got_6554_ = lean_byte_array_fget(v_array_6545_, v_idx_6546_);
v___x_6555_ = lean_uint8_dec_eq(v_got_6554_, v___x_6553_);
if (v___x_6555_ == 0)
{
lean_object* v___x_6556_; lean_object* v___x_6558_; 
lean_dec(v_res_6541_);
v___x_6556_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6544_ == 0)
{
lean_ctor_set_tag(v___x_6543_, 1);
lean_ctor_set(v___x_6543_, 1, v___x_6556_);
v___x_6558_ = v___x_6543_;
goto v_reusejp_6557_;
}
else
{
lean_object* v_reuseFailAlloc_6559_; 
v_reuseFailAlloc_6559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6559_, 0, v_pos_6540_);
lean_ctor_set(v_reuseFailAlloc_6559_, 1, v___x_6556_);
v___x_6558_ = v_reuseFailAlloc_6559_;
goto v_reusejp_6557_;
}
v_reusejp_6557_:
{
return v___x_6558_;
}
}
else
{
lean_object* v___x_6561_; uint8_t v_isShared_6562_; uint8_t v_isSharedCheck_6612_; 
lean_inc(v_idx_6546_);
lean_inc_ref(v_array_6545_);
v_isSharedCheck_6612_ = !lean_is_exclusive(v_pos_6540_);
if (v_isSharedCheck_6612_ == 0)
{
lean_object* v_unused_6613_; lean_object* v_unused_6614_; 
v_unused_6613_ = lean_ctor_get(v_pos_6540_, 1);
lean_dec(v_unused_6613_);
v_unused_6614_ = lean_ctor_get(v_pos_6540_, 0);
lean_dec(v_unused_6614_);
v___x_6561_ = v_pos_6540_;
v_isShared_6562_ = v_isSharedCheck_6612_;
goto v_resetjp_6560_;
}
else
{
lean_dec(v_pos_6540_);
v___x_6561_ = lean_box(0);
v_isShared_6562_ = v_isSharedCheck_6612_;
goto v_resetjp_6560_;
}
v_resetjp_6560_:
{
lean_object* v_fst_6563_; lean_object* v_snd_6564_; lean_object* v___x_6566_; uint8_t v_isShared_6567_; uint8_t v_isSharedCheck_6611_; 
v_fst_6563_ = lean_ctor_get(v_res_6541_, 0);
v_snd_6564_ = lean_ctor_get(v_res_6541_, 1);
v_isSharedCheck_6611_ = !lean_is_exclusive(v_res_6541_);
if (v_isSharedCheck_6611_ == 0)
{
v___x_6566_ = v_res_6541_;
v_isShared_6567_ = v_isSharedCheck_6611_;
goto v_resetjp_6565_;
}
else
{
lean_inc(v_snd_6564_);
lean_inc(v_fst_6563_);
lean_dec(v_res_6541_);
v___x_6566_ = lean_box(0);
v_isShared_6567_ = v_isSharedCheck_6611_;
goto v_resetjp_6565_;
}
v_resetjp_6565_:
{
lean_object* v___x_6568_; lean_object* v___x_6569_; lean_object* v___x_6571_; 
v___x_6568_ = lean_unsigned_to_nat(1u);
v___x_6569_ = lean_nat_add(v_idx_6546_, v___x_6568_);
lean_dec(v_idx_6546_);
if (v_isShared_6562_ == 0)
{
lean_ctor_set(v___x_6561_, 1, v___x_6569_);
v___x_6571_ = v___x_6561_;
goto v_reusejp_6570_;
}
else
{
lean_object* v_reuseFailAlloc_6610_; 
v_reuseFailAlloc_6610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6610_, 0, v_array_6545_);
lean_ctor_set(v_reuseFailAlloc_6610_, 1, v___x_6569_);
v___x_6571_ = v_reuseFailAlloc_6610_;
goto v_reusejp_6570_;
}
v_reusejp_6570_:
{
lean_object* v___x_6572_; 
v___x_6572_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6537_, v___x_6571_);
if (lean_obj_tag(v___x_6572_) == 0)
{
lean_object* v_pos_6573_; lean_object* v_res_6574_; lean_object* v___x_6576_; uint8_t v_isShared_6577_; uint8_t v_isSharedCheck_6600_; 
v_pos_6573_ = lean_ctor_get(v___x_6572_, 0);
v_res_6574_ = lean_ctor_get(v___x_6572_, 1);
v_isSharedCheck_6600_ = !lean_is_exclusive(v___x_6572_);
if (v_isSharedCheck_6600_ == 0)
{
v___x_6576_ = v___x_6572_;
v_isShared_6577_ = v_isSharedCheck_6600_;
goto v_resetjp_6575_;
}
else
{
lean_inc(v_res_6574_);
lean_inc(v_pos_6573_);
lean_dec(v___x_6572_);
v___x_6576_ = lean_box(0);
v_isShared_6577_ = v_isSharedCheck_6600_;
goto v_resetjp_6575_;
}
v_resetjp_6575_:
{
uint8_t v___x_6583_; 
v___x_6583_ = lean_nat_dec_eq(v_fst_6563_, v___x_6568_);
lean_dec(v_fst_6563_);
if (v___x_6583_ == 0)
{
lean_del_object(v___x_6566_);
goto v___jp_6584_;
}
else
{
uint8_t v___x_6593_; 
v___x_6593_ = lean_nat_dec_le(v___x_6568_, v_snd_6564_);
if (v___x_6593_ == 0)
{
lean_del_object(v___x_6566_);
goto v___jp_6584_;
}
else
{
uint8_t v___x_6594_; lean_object* v___x_6595_; lean_object* v___x_6596_; lean_object* v___x_6598_; 
lean_del_object(v___x_6576_);
lean_dec(v_snd_6564_);
lean_del_object(v___x_6543_);
v___x_6594_ = 1;
v___x_6595_ = l_Std_Http_Headers_empty;
v___x_6596_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6596_, 0, v_res_6574_);
lean_ctor_set(v___x_6596_, 1, v___x_6595_);
lean_ctor_set_uint8(v___x_6596_, sizeof(void*)*2, v___x_6594_);
if (v_isShared_6567_ == 0)
{
lean_ctor_set(v___x_6566_, 1, v___x_6596_);
lean_ctor_set(v___x_6566_, 0, v_pos_6573_);
v___x_6598_ = v___x_6566_;
goto v_reusejp_6597_;
}
else
{
lean_object* v_reuseFailAlloc_6599_; 
v_reuseFailAlloc_6599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6599_, 0, v_pos_6573_);
lean_ctor_set(v_reuseFailAlloc_6599_, 1, v___x_6596_);
v___x_6598_ = v_reuseFailAlloc_6599_;
goto v_reusejp_6597_;
}
v_reusejp_6597_:
{
return v___x_6598_;
}
}
}
v___jp_6578_:
{
lean_object* v___x_6579_; lean_object* v___x_6581_; 
v___x_6579_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_6577_ == 0)
{
lean_ctor_set_tag(v___x_6576_, 1);
lean_ctor_set(v___x_6576_, 1, v___x_6579_);
v___x_6581_ = v___x_6576_;
goto v_reusejp_6580_;
}
else
{
lean_object* v_reuseFailAlloc_6582_; 
v_reuseFailAlloc_6582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6582_, 0, v_pos_6573_);
lean_ctor_set(v_reuseFailAlloc_6582_, 1, v___x_6579_);
v___x_6581_ = v_reuseFailAlloc_6582_;
goto v_reusejp_6580_;
}
v_reusejp_6580_:
{
return v___x_6581_;
}
}
v___jp_6584_:
{
if (v___x_6583_ == 0)
{
lean_dec(v_res_6574_);
lean_dec(v_snd_6564_);
lean_del_object(v___x_6543_);
goto v___jp_6578_;
}
else
{
lean_object* v___x_6585_; uint8_t v___x_6586_; 
v___x_6585_ = lean_unsigned_to_nat(0u);
v___x_6586_ = lean_nat_dec_eq(v_snd_6564_, v___x_6585_);
lean_dec(v_snd_6564_);
if (v___x_6586_ == 0)
{
lean_dec(v_res_6574_);
lean_del_object(v___x_6543_);
goto v___jp_6578_;
}
else
{
uint8_t v___x_6587_; lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6591_; 
lean_del_object(v___x_6576_);
v___x_6587_ = 0;
v___x_6588_ = l_Std_Http_Headers_empty;
v___x_6589_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6589_, 0, v_res_6574_);
lean_ctor_set(v___x_6589_, 1, v___x_6588_);
lean_ctor_set_uint8(v___x_6589_, sizeof(void*)*2, v___x_6587_);
if (v_isShared_6544_ == 0)
{
lean_ctor_set(v___x_6543_, 1, v___x_6589_);
lean_ctor_set(v___x_6543_, 0, v_pos_6573_);
v___x_6591_ = v___x_6543_;
goto v_reusejp_6590_;
}
else
{
lean_object* v_reuseFailAlloc_6592_; 
v_reuseFailAlloc_6592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6592_, 0, v_pos_6573_);
lean_ctor_set(v_reuseFailAlloc_6592_, 1, v___x_6589_);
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
}
else
{
lean_object* v_pos_6601_; lean_object* v_err_6602_; lean_object* v___x_6604_; uint8_t v_isShared_6605_; uint8_t v_isSharedCheck_6609_; 
lean_del_object(v___x_6566_);
lean_dec(v_snd_6564_);
lean_dec(v_fst_6563_);
lean_del_object(v___x_6543_);
v_pos_6601_ = lean_ctor_get(v___x_6572_, 0);
v_err_6602_ = lean_ctor_get(v___x_6572_, 1);
v_isSharedCheck_6609_ = !lean_is_exclusive(v___x_6572_);
if (v_isSharedCheck_6609_ == 0)
{
v___x_6604_ = v___x_6572_;
v_isShared_6605_ = v_isSharedCheck_6609_;
goto v_resetjp_6603_;
}
else
{
lean_inc(v_err_6602_);
lean_inc(v_pos_6601_);
lean_dec(v___x_6572_);
v___x_6604_ = lean_box(0);
v_isShared_6605_ = v_isSharedCheck_6609_;
goto v_resetjp_6603_;
}
v_resetjp_6603_:
{
lean_object* v___x_6607_; 
if (v_isShared_6605_ == 0)
{
v___x_6607_ = v___x_6604_;
goto v_reusejp_6606_;
}
else
{
lean_object* v_reuseFailAlloc_6608_; 
v_reuseFailAlloc_6608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6608_, 0, v_pos_6601_);
lean_ctor_set(v_reuseFailAlloc_6608_, 1, v_err_6602_);
v___x_6607_ = v_reuseFailAlloc_6608_;
goto v_reusejp_6606_;
}
v_reusejp_6606_:
{
return v___x_6607_;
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
lean_object* v_pos_6616_; lean_object* v_err_6617_; lean_object* v___x_6619_; uint8_t v_isShared_6620_; uint8_t v_isSharedCheck_6624_; 
v_pos_6616_ = lean_ctor_get(v___x_6539_, 0);
v_err_6617_ = lean_ctor_get(v___x_6539_, 1);
v_isSharedCheck_6624_ = !lean_is_exclusive(v___x_6539_);
if (v_isSharedCheck_6624_ == 0)
{
v___x_6619_ = v___x_6539_;
v_isShared_6620_ = v_isSharedCheck_6624_;
goto v_resetjp_6618_;
}
else
{
lean_inc(v_err_6617_);
lean_inc(v_pos_6616_);
lean_dec(v___x_6539_);
v___x_6619_ = lean_box(0);
v_isShared_6620_ = v_isSharedCheck_6624_;
goto v_resetjp_6618_;
}
v_resetjp_6618_:
{
lean_object* v___x_6622_; 
if (v_isShared_6620_ == 0)
{
v___x_6622_ = v___x_6619_;
goto v_reusejp_6621_;
}
else
{
lean_object* v_reuseFailAlloc_6623_; 
v_reuseFailAlloc_6623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6623_, 0, v_pos_6616_);
lean_ctor_set(v_reuseFailAlloc_6623_, 1, v_err_6617_);
v___x_6622_ = v_reuseFailAlloc_6623_;
goto v_reusejp_6621_;
}
v_reusejp_6621_:
{
return v___x_6622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object* v_limits_6625_, lean_object* v_a_6626_){
_start:
{
lean_object* v_res_6627_; 
v_res_6627_ = l_Std_Http_Protocol_H1_parseStatusLine(v_limits_6625_, v_a_6626_);
lean_dec_ref(v_limits_6625_);
return v_res_6627_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object* v_limits_6628_, lean_object* v_a_6629_){
_start:
{
lean_object* v___x_6630_; 
v___x_6630_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6629_);
if (lean_obj_tag(v___x_6630_) == 0)
{
lean_object* v_pos_6631_; lean_object* v_res_6632_; lean_object* v___x_6634_; uint8_t v_isShared_6635_; uint8_t v_isSharedCheck_6695_; 
v_pos_6631_ = lean_ctor_get(v___x_6630_, 0);
v_res_6632_ = lean_ctor_get(v___x_6630_, 1);
v_isSharedCheck_6695_ = !lean_is_exclusive(v___x_6630_);
if (v_isSharedCheck_6695_ == 0)
{
v___x_6634_ = v___x_6630_;
v_isShared_6635_ = v_isSharedCheck_6695_;
goto v_resetjp_6633_;
}
else
{
lean_inc(v_res_6632_);
lean_inc(v_pos_6631_);
lean_dec(v___x_6630_);
v___x_6634_ = lean_box(0);
v_isShared_6635_ = v_isSharedCheck_6695_;
goto v_resetjp_6633_;
}
v_resetjp_6633_:
{
lean_object* v_array_6636_; lean_object* v_idx_6637_; lean_object* v___x_6638_; uint8_t v___x_6639_; 
v_array_6636_ = lean_ctor_get(v_pos_6631_, 0);
v_idx_6637_ = lean_ctor_get(v_pos_6631_, 1);
v___x_6638_ = lean_byte_array_size(v_array_6636_);
v___x_6639_ = lean_nat_dec_lt(v_idx_6637_, v___x_6638_);
if (v___x_6639_ == 0)
{
lean_object* v___x_6640_; lean_object* v___x_6642_; 
lean_dec(v_res_6632_);
v___x_6640_ = lean_box(0);
if (v_isShared_6635_ == 0)
{
lean_ctor_set_tag(v___x_6634_, 1);
lean_ctor_set(v___x_6634_, 1, v___x_6640_);
v___x_6642_ = v___x_6634_;
goto v_reusejp_6641_;
}
else
{
lean_object* v_reuseFailAlloc_6643_; 
v_reuseFailAlloc_6643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6643_, 0, v_pos_6631_);
lean_ctor_set(v_reuseFailAlloc_6643_, 1, v___x_6640_);
v___x_6642_ = v_reuseFailAlloc_6643_;
goto v_reusejp_6641_;
}
v_reusejp_6641_:
{
return v___x_6642_;
}
}
else
{
uint8_t v___x_6644_; uint8_t v_got_6645_; uint8_t v___x_6646_; 
v___x_6644_ = 32;
v_got_6645_ = lean_byte_array_fget(v_array_6636_, v_idx_6637_);
v___x_6646_ = lean_uint8_dec_eq(v_got_6645_, v___x_6644_);
if (v___x_6646_ == 0)
{
lean_object* v___x_6647_; lean_object* v___x_6649_; 
lean_dec(v_res_6632_);
v___x_6647_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6635_ == 0)
{
lean_ctor_set_tag(v___x_6634_, 1);
lean_ctor_set(v___x_6634_, 1, v___x_6647_);
v___x_6649_ = v___x_6634_;
goto v_reusejp_6648_;
}
else
{
lean_object* v_reuseFailAlloc_6650_; 
v_reuseFailAlloc_6650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6650_, 0, v_pos_6631_);
lean_ctor_set(v_reuseFailAlloc_6650_, 1, v___x_6647_);
v___x_6649_ = v_reuseFailAlloc_6650_;
goto v_reusejp_6648_;
}
v_reusejp_6648_:
{
return v___x_6649_;
}
}
else
{
lean_object* v___x_6652_; uint8_t v_isShared_6653_; uint8_t v_isSharedCheck_6692_; 
lean_inc(v_idx_6637_);
lean_inc_ref(v_array_6636_);
lean_del_object(v___x_6634_);
v_isSharedCheck_6692_ = !lean_is_exclusive(v_pos_6631_);
if (v_isSharedCheck_6692_ == 0)
{
lean_object* v_unused_6693_; lean_object* v_unused_6694_; 
v_unused_6693_ = lean_ctor_get(v_pos_6631_, 1);
lean_dec(v_unused_6693_);
v_unused_6694_ = lean_ctor_get(v_pos_6631_, 0);
lean_dec(v_unused_6694_);
v___x_6652_ = v_pos_6631_;
v_isShared_6653_ = v_isSharedCheck_6692_;
goto v_resetjp_6651_;
}
else
{
lean_dec(v_pos_6631_);
v___x_6652_ = lean_box(0);
v_isShared_6653_ = v_isSharedCheck_6692_;
goto v_resetjp_6651_;
}
v_resetjp_6651_:
{
lean_object* v_fst_6654_; lean_object* v_snd_6655_; lean_object* v___x_6657_; uint8_t v_isShared_6658_; uint8_t v_isSharedCheck_6691_; 
v_fst_6654_ = lean_ctor_get(v_res_6632_, 0);
v_snd_6655_ = lean_ctor_get(v_res_6632_, 1);
v_isSharedCheck_6691_ = !lean_is_exclusive(v_res_6632_);
if (v_isSharedCheck_6691_ == 0)
{
v___x_6657_ = v_res_6632_;
v_isShared_6658_ = v_isSharedCheck_6691_;
goto v_resetjp_6656_;
}
else
{
lean_inc(v_snd_6655_);
lean_inc(v_fst_6654_);
lean_dec(v_res_6632_);
v___x_6657_ = lean_box(0);
v_isShared_6658_ = v_isSharedCheck_6691_;
goto v_resetjp_6656_;
}
v_resetjp_6656_:
{
lean_object* v___x_6659_; lean_object* v___x_6660_; lean_object* v___x_6662_; 
v___x_6659_ = lean_unsigned_to_nat(1u);
v___x_6660_ = lean_nat_add(v_idx_6637_, v___x_6659_);
lean_dec(v_idx_6637_);
if (v_isShared_6653_ == 0)
{
lean_ctor_set(v___x_6652_, 1, v___x_6660_);
v___x_6662_ = v___x_6652_;
goto v_reusejp_6661_;
}
else
{
lean_object* v_reuseFailAlloc_6690_; 
v_reuseFailAlloc_6690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6690_, 0, v_array_6636_);
lean_ctor_set(v_reuseFailAlloc_6690_, 1, v___x_6660_);
v___x_6662_ = v_reuseFailAlloc_6690_;
goto v_reusejp_6661_;
}
v_reusejp_6661_:
{
lean_object* v___x_6663_; 
v___x_6663_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6628_, v___x_6662_);
if (lean_obj_tag(v___x_6663_) == 0)
{
lean_object* v_pos_6664_; lean_object* v_res_6665_; lean_object* v___x_6667_; uint8_t v_isShared_6668_; uint8_t v_isSharedCheck_6680_; 
v_pos_6664_ = lean_ctor_get(v___x_6663_, 0);
v_res_6665_ = lean_ctor_get(v___x_6663_, 1);
v_isSharedCheck_6680_ = !lean_is_exclusive(v___x_6663_);
if (v_isSharedCheck_6680_ == 0)
{
v___x_6667_ = v___x_6663_;
v_isShared_6668_ = v_isSharedCheck_6680_;
goto v_resetjp_6666_;
}
else
{
lean_inc(v_res_6665_);
lean_inc(v_pos_6664_);
lean_dec(v___x_6663_);
v___x_6667_ = lean_box(0);
v_isShared_6668_ = v_isSharedCheck_6680_;
goto v_resetjp_6666_;
}
v_resetjp_6666_:
{
lean_object* v___y_6670_; uint8_t v___x_6678_; 
v___x_6678_ = lean_nat_dec_eq(v_fst_6654_, v___x_6659_);
if (v___x_6678_ == 0)
{
v___y_6670_ = v_snd_6655_;
goto v___jp_6669_;
}
else
{
uint8_t v___x_6679_; 
v___x_6679_ = lean_nat_dec_le(v_snd_6655_, v___x_6659_);
if (v___x_6679_ == 0)
{
lean_dec(v_snd_6655_);
v___y_6670_ = v___x_6659_;
goto v___jp_6669_;
}
else
{
v___y_6670_ = v_snd_6655_;
goto v___jp_6669_;
}
}
v___jp_6669_:
{
lean_object* v___x_6671_; lean_object* v___x_6673_; 
v___x_6671_ = l_Std_Http_Version_ofNumber_x3f(v_fst_6654_, v___y_6670_);
lean_dec(v___y_6670_);
lean_dec(v_fst_6654_);
if (v_isShared_6658_ == 0)
{
lean_ctor_set(v___x_6657_, 1, v___x_6671_);
lean_ctor_set(v___x_6657_, 0, v_res_6665_);
v___x_6673_ = v___x_6657_;
goto v_reusejp_6672_;
}
else
{
lean_object* v_reuseFailAlloc_6677_; 
v_reuseFailAlloc_6677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6677_, 0, v_res_6665_);
lean_ctor_set(v_reuseFailAlloc_6677_, 1, v___x_6671_);
v___x_6673_ = v_reuseFailAlloc_6677_;
goto v_reusejp_6672_;
}
v_reusejp_6672_:
{
lean_object* v___x_6675_; 
if (v_isShared_6668_ == 0)
{
lean_ctor_set(v___x_6667_, 1, v___x_6673_);
v___x_6675_ = v___x_6667_;
goto v_reusejp_6674_;
}
else
{
lean_object* v_reuseFailAlloc_6676_; 
v_reuseFailAlloc_6676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6676_, 0, v_pos_6664_);
lean_ctor_set(v_reuseFailAlloc_6676_, 1, v___x_6673_);
v___x_6675_ = v_reuseFailAlloc_6676_;
goto v_reusejp_6674_;
}
v_reusejp_6674_:
{
return v___x_6675_;
}
}
}
}
}
else
{
lean_object* v_pos_6681_; lean_object* v_err_6682_; lean_object* v___x_6684_; uint8_t v_isShared_6685_; uint8_t v_isSharedCheck_6689_; 
lean_del_object(v___x_6657_);
lean_dec(v_snd_6655_);
lean_dec(v_fst_6654_);
v_pos_6681_ = lean_ctor_get(v___x_6663_, 0);
v_err_6682_ = lean_ctor_get(v___x_6663_, 1);
v_isSharedCheck_6689_ = !lean_is_exclusive(v___x_6663_);
if (v_isSharedCheck_6689_ == 0)
{
v___x_6684_ = v___x_6663_;
v_isShared_6685_ = v_isSharedCheck_6689_;
goto v_resetjp_6683_;
}
else
{
lean_inc(v_err_6682_);
lean_inc(v_pos_6681_);
lean_dec(v___x_6663_);
v___x_6684_ = lean_box(0);
v_isShared_6685_ = v_isSharedCheck_6689_;
goto v_resetjp_6683_;
}
v_resetjp_6683_:
{
lean_object* v___x_6687_; 
if (v_isShared_6685_ == 0)
{
v___x_6687_ = v___x_6684_;
goto v_reusejp_6686_;
}
else
{
lean_object* v_reuseFailAlloc_6688_; 
v_reuseFailAlloc_6688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6688_, 0, v_pos_6681_);
lean_ctor_set(v_reuseFailAlloc_6688_, 1, v_err_6682_);
v___x_6687_ = v_reuseFailAlloc_6688_;
goto v_reusejp_6686_;
}
v_reusejp_6686_:
{
return v___x_6687_;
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
lean_object* v_pos_6696_; lean_object* v_err_6697_; lean_object* v___x_6699_; uint8_t v_isShared_6700_; uint8_t v_isSharedCheck_6704_; 
v_pos_6696_ = lean_ctor_get(v___x_6630_, 0);
v_err_6697_ = lean_ctor_get(v___x_6630_, 1);
v_isSharedCheck_6704_ = !lean_is_exclusive(v___x_6630_);
if (v_isSharedCheck_6704_ == 0)
{
v___x_6699_ = v___x_6630_;
v_isShared_6700_ = v_isSharedCheck_6704_;
goto v_resetjp_6698_;
}
else
{
lean_inc(v_err_6697_);
lean_inc(v_pos_6696_);
lean_dec(v___x_6630_);
v___x_6699_ = lean_box(0);
v_isShared_6700_ = v_isSharedCheck_6704_;
goto v_resetjp_6698_;
}
v_resetjp_6698_:
{
lean_object* v___x_6702_; 
if (v_isShared_6700_ == 0)
{
v___x_6702_ = v___x_6699_;
goto v_reusejp_6701_;
}
else
{
lean_object* v_reuseFailAlloc_6703_; 
v_reuseFailAlloc_6703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6703_, 0, v_pos_6696_);
lean_ctor_set(v_reuseFailAlloc_6703_, 1, v_err_6697_);
v___x_6702_ = v_reuseFailAlloc_6703_;
goto v_reusejp_6701_;
}
v_reusejp_6701_:
{
return v___x_6702_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object* v_limits_6705_, lean_object* v_a_6706_){
_start:
{
lean_object* v_res_6707_; 
v_res_6707_ = l_Std_Http_Protocol_H1_parseStatusLineRawVersion(v_limits_6705_, v_a_6706_);
lean_dec_ref(v_limits_6705_);
return v_res_6707_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object* v_a_6708_, lean_object* v_i_6709_){
_start:
{
lean_object* v___x_6714_; uint8_t v___x_6715_; 
v___x_6714_ = lean_byte_array_size(v_a_6708_);
v___x_6715_ = lean_nat_dec_lt(v_i_6709_, v___x_6714_);
if (v___x_6715_ == 0)
{
lean_object* v___x_6716_; 
lean_dec(v_i_6709_);
v___x_6716_ = lean_box(0);
return v___x_6716_;
}
else
{
uint8_t v___x_6717_; uint8_t v___x_6718_; uint8_t v___x_6719_; 
v___x_6717_ = lean_byte_array_fget(v_a_6708_, v_i_6709_);
v___x_6718_ = 13;
v___x_6719_ = lean_uint8_dec_eq(v___x_6717_, v___x_6718_);
if (v___x_6719_ == 0)
{
uint8_t v___x_6720_; uint8_t v___x_6721_; 
v___x_6720_ = 10;
v___x_6721_ = lean_uint8_dec_eq(v___x_6717_, v___x_6720_);
if (v___x_6721_ == 0)
{
lean_object* v___x_6722_; 
v___x_6722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6722_, 0, v_i_6709_);
return v___x_6722_;
}
else
{
goto v___jp_6710_;
}
}
else
{
goto v___jp_6710_;
}
}
v___jp_6710_:
{
lean_object* v___x_6711_; lean_object* v___x_6712_; 
v___x_6711_ = lean_unsigned_to_nat(1u);
v___x_6712_ = lean_nat_add(v_i_6709_, v___x_6711_);
lean_dec(v_i_6709_);
v_i_6709_ = v___x_6712_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object* v_a_6723_, lean_object* v_i_6724_){
_start:
{
lean_object* v_res_6725_; 
v_res_6725_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_a_6723_, v_i_6724_);
lean_dec_ref(v_a_6723_);
return v_res_6725_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object* v_input_6726_){
_start:
{
lean_object* v_array_6727_; lean_object* v_idx_6728_; lean_object* v___x_6729_; 
v_array_6727_ = lean_ctor_get(v_input_6726_, 0);
lean_inc_ref(v_array_6727_);
v_idx_6728_ = lean_ctor_get(v_input_6726_, 1);
lean_inc(v_idx_6728_);
lean_dec_ref(v_input_6726_);
v___x_6729_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_array_6727_, v_idx_6728_);
lean_dec_ref(v_array_6727_);
if (lean_obj_tag(v___x_6729_) == 0)
{
uint8_t v___x_6730_; 
v___x_6730_ = 1;
return v___x_6730_;
}
else
{
uint8_t v___x_6731_; 
lean_dec_ref_known(v___x_6729_, 1);
v___x_6731_ = 0;
return v___x_6731_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object* v_input_6732_){
_start:
{
uint8_t v_res_6733_; lean_object* v_r_6734_; 
v_res_6733_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6732_);
v_r_6734_ = lean_box(v_res_6733_);
return v_r_6734_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t v_x_6735_){
_start:
{
uint8_t v___x_6736_; uint8_t v___x_6737_; 
v___x_6736_ = 10;
v___x_6737_ = lean_uint8_dec_eq(v_x_6735_, v___x_6736_);
return v___x_6737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object* v_x_6738_){
_start:
{
uint8_t v_x_421__boxed_6739_; uint8_t v_res_6740_; lean_object* v_r_6741_; 
v_x_421__boxed_6739_ = lean_unbox(v_x_6738_);
v_res_6740_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v_x_421__boxed_6739_);
v_r_6741_ = lean_box(v_res_6740_);
return v_r_6741_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object* v_bytes_6742_, lean_object* v_i_6743_, lean_object* v_fuel_6744_){
_start:
{
lean_object* v_zero_6745_; uint8_t v_isZero_6746_; 
v_zero_6745_ = lean_unsigned_to_nat(0u);
v_isZero_6746_ = lean_nat_dec_eq(v_fuel_6744_, v_zero_6745_);
if (v_isZero_6746_ == 1)
{
lean_dec(v_fuel_6744_);
return v_i_6743_;
}
else
{
uint8_t v___x_6747_; 
v___x_6747_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6742_, v_i_6743_);
if (v___x_6747_ == 0)
{
lean_dec(v_fuel_6744_);
return v_i_6743_;
}
else
{
lean_object* v_one_6748_; lean_object* v_n_6749_; uint8_t v___x_6750_; uint8_t v___x_6751_; 
v_one_6748_ = lean_unsigned_to_nat(1u);
v_n_6749_ = lean_nat_sub(v_fuel_6744_, v_one_6748_);
lean_dec(v_fuel_6744_);
v___x_6750_ = lean_byte_array_fget(v_bytes_6742_, v_i_6743_);
v___x_6751_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6750_);
if (v___x_6751_ == 0)
{
uint8_t v___x_6752_; uint8_t v___x_6753_; 
v___x_6752_ = 13;
v___x_6753_ = lean_uint8_dec_eq(v___x_6750_, v___x_6752_);
if (v___x_6753_ == 0)
{
lean_dec(v_n_6749_);
return v_i_6743_;
}
else
{
lean_object* v___x_6754_; uint8_t v___x_6755_; 
v___x_6754_ = lean_nat_add(v_i_6743_, v_one_6748_);
v___x_6755_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6742_, v___x_6754_);
if (v___x_6755_ == 0)
{
lean_dec(v___x_6754_);
lean_dec(v_n_6749_);
return v_i_6743_;
}
else
{
uint8_t v___x_6756_; uint8_t v___x_6757_; 
v___x_6756_ = lean_byte_array_fget(v_bytes_6742_, v___x_6754_);
lean_dec(v___x_6754_);
v___x_6757_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6756_);
if (v___x_6757_ == 0)
{
lean_dec(v_n_6749_);
return v_i_6743_;
}
else
{
lean_object* v___x_6758_; lean_object* v___x_6759_; 
v___x_6758_ = lean_unsigned_to_nat(2u);
v___x_6759_ = lean_nat_add(v_i_6743_, v___x_6758_);
lean_dec(v_i_6743_);
v_i_6743_ = v___x_6759_;
v_fuel_6744_ = v_n_6749_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6761_; 
v___x_6761_ = lean_nat_add(v_i_6743_, v_one_6748_);
lean_dec(v_i_6743_);
v_i_6743_ = v___x_6761_;
v_fuel_6744_ = v_n_6749_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object* v_bytes_6763_, lean_object* v_i_6764_, lean_object* v_fuel_6765_){
_start:
{
lean_object* v_res_6766_; 
v_res_6766_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_bytes_6763_, v_i_6764_, v_fuel_6765_);
lean_dec_ref(v_bytes_6763_);
return v_res_6766_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object* v_input_6767_){
_start:
{
lean_object* v_array_6768_; lean_object* v_idx_6769_; lean_object* v___x_6770_; lean_object* v___x_6772_; uint8_t v_isShared_6773_; uint8_t v_isSharedCheck_6780_; 
v_array_6768_ = lean_ctor_get(v_input_6767_, 0);
lean_inc_ref(v_array_6768_);
v_idx_6769_ = lean_ctor_get(v_input_6767_, 1);
lean_inc(v_idx_6769_);
v___x_6770_ = l_ByteArray_Iterator_remainingBytes(v_input_6767_);
v_isSharedCheck_6780_ = !lean_is_exclusive(v_input_6767_);
if (v_isSharedCheck_6780_ == 0)
{
lean_object* v_unused_6781_; lean_object* v_unused_6782_; 
v_unused_6781_ = lean_ctor_get(v_input_6767_, 1);
lean_dec(v_unused_6781_);
v_unused_6782_ = lean_ctor_get(v_input_6767_, 0);
lean_dec(v_unused_6782_);
v___x_6772_ = v_input_6767_;
v_isShared_6773_ = v_isSharedCheck_6780_;
goto v_resetjp_6771_;
}
else
{
lean_dec(v_input_6767_);
v___x_6772_ = lean_box(0);
v_isShared_6773_ = v_isSharedCheck_6780_;
goto v_resetjp_6771_;
}
v_resetjp_6771_:
{
lean_object* v___x_6774_; lean_object* v___x_6775_; lean_object* v___x_6776_; lean_object* v___x_6778_; 
lean_inc(v_idx_6769_);
v___x_6774_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_array_6768_, v_idx_6769_, v___x_6770_);
v___x_6775_ = lean_nat_sub(v___x_6774_, v_idx_6769_);
lean_dec(v___x_6774_);
v___x_6776_ = lean_nat_add(v_idx_6769_, v___x_6775_);
lean_dec(v___x_6775_);
lean_dec(v_idx_6769_);
if (v_isShared_6773_ == 0)
{
lean_ctor_set(v___x_6772_, 1, v___x_6776_);
v___x_6778_ = v___x_6772_;
goto v_reusejp_6777_;
}
else
{
lean_object* v_reuseFailAlloc_6779_; 
v_reuseFailAlloc_6779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6779_, 0, v_array_6768_);
lean_ctor_set(v_reuseFailAlloc_6779_, 1, v___x_6776_);
v___x_6778_ = v_reuseFailAlloc_6779_;
goto v_reusejp_6777_;
}
v_reusejp_6777_:
{
return v___x_6778_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object* v_input_6783_){
_start:
{
uint8_t v___y_6785_; lean_object* v___x_6788_; lean_object* v___x_6789_; uint8_t v___x_6790_; 
v___x_6788_ = l_ByteArray_Iterator_remainingBytes(v_input_6783_);
v___x_6789_ = lean_unsigned_to_nat(1u);
v___x_6790_ = lean_nat_dec_eq(v___x_6788_, v___x_6789_);
lean_dec(v___x_6788_);
if (v___x_6790_ == 0)
{
return v___x_6790_;
}
else
{
lean_object* v_array_6791_; lean_object* v_idx_6792_; lean_object* v___x_6793_; uint8_t v___x_6794_; 
v_array_6791_ = lean_ctor_get(v_input_6783_, 0);
v_idx_6792_ = lean_ctor_get(v_input_6783_, 1);
v___x_6793_ = lean_byte_array_size(v_array_6791_);
v___x_6794_ = lean_nat_dec_lt(v_idx_6792_, v___x_6793_);
if (v___x_6794_ == 0)
{
uint8_t v___x_6795_; 
v___x_6795_ = 0;
v___y_6785_ = v___x_6795_;
goto v___jp_6784_;
}
else
{
uint8_t v___x_6796_; 
v___x_6796_ = lean_byte_array_fget(v_array_6791_, v_idx_6792_);
v___y_6785_ = v___x_6796_;
goto v___jp_6784_;
}
}
v___jp_6784_:
{
uint8_t v___x_6786_; uint8_t v___x_6787_; 
v___x_6786_ = 13;
v___x_6787_ = lean_uint8_dec_eq(v___y_6785_, v___x_6786_);
return v___x_6787_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object* v_input_6797_){
_start:
{
uint8_t v_res_6798_; lean_object* v_r_6799_; 
v_res_6798_ = l_Std_Http_Protocol_H1_isLoneCR(v_input_6797_);
lean_dec_ref(v_input_6797_);
v_r_6799_ = lean_box(v_res_6798_);
return v_r_6799_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object* v_config_6800_, lean_object* v_input_6801_){
_start:
{
uint8_t v___x_6802_; 
lean_inc_ref(v_input_6801_);
v___x_6802_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6801_);
if (v___x_6802_ == 0)
{
lean_dec_ref(v_input_6801_);
return v___x_6802_;
}
else
{
lean_object* v___x_6803_; 
v___x_6803_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_config_6800_, v_input_6801_);
if (lean_obj_tag(v___x_6803_) == 1)
{
lean_object* v_err_6804_; 
v_err_6804_ = lean_ctor_get(v___x_6803_, 1);
lean_inc(v_err_6804_);
lean_dec_ref_known(v___x_6803_, 2);
if (lean_obj_tag(v_err_6804_) == 0)
{
return v___x_6802_;
}
else
{
uint8_t v___x_6805_; 
lean_dec(v_err_6804_);
v___x_6805_ = 0;
return v___x_6805_;
}
}
else
{
uint8_t v___x_6806_; 
lean_dec_ref(v___x_6803_);
v___x_6806_ = 0;
return v___x_6806_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object* v_config_6807_, lean_object* v_input_6808_){
_start:
{
uint8_t v_res_6809_; lean_object* v_r_6810_; 
v_res_6809_ = l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(v_config_6807_, v_input_6808_);
lean_dec_ref(v_config_6807_);
v_r_6810_ = lean_box(v_res_6809_);
return v_r_6810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object* v_input_6817_, lean_object* v_range_6818_, lean_object* v_b_6819_, lean_object* v_i_6820_){
_start:
{
lean_object* v_stop_6821_; lean_object* v_step_6822_; lean_object* v___y_6824_; uint8_t v___x_6831_; 
v_stop_6821_ = lean_ctor_get(v_range_6818_, 1);
v_step_6822_ = lean_ctor_get(v_range_6818_, 2);
v___x_6831_ = lean_nat_dec_lt(v_i_6820_, v_stop_6821_);
if (v___x_6831_ == 0)
{
lean_dec(v_i_6820_);
return v_b_6819_;
}
else
{
lean_object* v_array_6832_; lean_object* v_idx_6833_; lean_object* v___x_6834_; lean_object* v___y_6836_; lean_object* v___x_6847_; lean_object* v___x_6848_; uint8_t v___x_6849_; 
v_array_6832_ = lean_ctor_get(v_input_6817_, 0);
v_idx_6833_ = lean_ctor_get(v_input_6817_, 1);
v___x_6834_ = lean_unsigned_to_nat(1u);
v___x_6847_ = lean_nat_add(v_idx_6833_, v_b_6819_);
v___x_6848_ = lean_byte_array_size(v_array_6832_);
v___x_6849_ = lean_nat_dec_lt(v___x_6847_, v___x_6848_);
if (v___x_6849_ == 0)
{
lean_object* v___x_6850_; 
lean_dec(v___x_6847_);
v___x_6850_ = lean_box(0);
v___y_6836_ = v___x_6850_;
goto v___jp_6835_;
}
else
{
uint8_t v___x_6851_; lean_object* v___x_6852_; lean_object* v___x_6853_; 
v___x_6851_ = lean_byte_array_fget(v_array_6832_, v___x_6847_);
lean_dec(v___x_6847_);
v___x_6852_ = lean_box(v___x_6851_);
v___x_6853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6853_, 0, v___x_6852_);
v___y_6836_ = v___x_6853_;
goto v___jp_6835_;
}
v___jp_6835_:
{
lean_object* v___x_6837_; uint8_t v___x_6838_; 
v___x_6837_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1));
v___x_6838_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6836_, v___x_6837_);
lean_dec(v___y_6836_);
if (v___x_6838_ == 0)
{
lean_dec(v_i_6820_);
return v_b_6819_;
}
else
{
lean_object* v___x_6839_; lean_object* v___x_6840_; lean_object* v___x_6841_; uint8_t v___x_6842_; 
v___x_6839_ = lean_nat_add(v_idx_6833_, v_b_6819_);
v___x_6840_ = lean_nat_add(v___x_6839_, v___x_6834_);
lean_dec(v___x_6839_);
v___x_6841_ = lean_byte_array_size(v_array_6832_);
v___x_6842_ = lean_nat_dec_lt(v___x_6840_, v___x_6841_);
if (v___x_6842_ == 0)
{
lean_object* v___x_6843_; 
lean_dec(v___x_6840_);
v___x_6843_ = lean_box(0);
v___y_6824_ = v___x_6843_;
goto v___jp_6823_;
}
else
{
uint8_t v___x_6844_; lean_object* v___x_6845_; lean_object* v___x_6846_; 
v___x_6844_ = lean_byte_array_fget(v_array_6832_, v___x_6840_);
lean_dec(v___x_6840_);
v___x_6845_ = lean_box(v___x_6844_);
v___x_6846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6846_, 0, v___x_6845_);
v___y_6824_ = v___x_6846_;
goto v___jp_6823_;
}
}
}
}
v___jp_6823_:
{
lean_object* v___x_6825_; uint8_t v___x_6826_; 
v___x_6825_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0));
v___x_6826_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6824_, v___x_6825_);
lean_dec(v___y_6824_);
if (v___x_6826_ == 0)
{
lean_dec(v_i_6820_);
return v_b_6819_;
}
else
{
lean_object* v___x_6827_; lean_object* v___x_6828_; lean_object* v___x_6829_; 
v___x_6827_ = lean_unsigned_to_nat(2u);
v___x_6828_ = lean_nat_add(v_b_6819_, v___x_6827_);
lean_dec(v_b_6819_);
v___x_6829_ = lean_nat_add(v_i_6820_, v_step_6822_);
lean_dec(v_i_6820_);
v_b_6819_ = v___x_6828_;
v_i_6820_ = v___x_6829_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object* v_input_6854_, lean_object* v_range_6855_, lean_object* v_b_6856_, lean_object* v_i_6857_){
_start:
{
lean_object* v_res_6858_; 
v_res_6858_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6854_, v_range_6855_, v_b_6856_, v_i_6857_);
lean_dec_ref(v_range_6855_);
lean_dec_ref(v_input_6854_);
return v_res_6858_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object* v_config_6859_, lean_object* v_input_6860_){
_start:
{
lean_object* v_maxLeadingEmptyLines_6861_; lean_object* v_n_6862_; lean_object* v___x_6863_; lean_object* v___x_6864_; lean_object* v___x_6865_; 
v_maxLeadingEmptyLines_6861_ = lean_ctor_get(v_config_6859_, 11);
v_n_6862_ = lean_unsigned_to_nat(0u);
v___x_6863_ = lean_unsigned_to_nat(1u);
lean_inc(v_maxLeadingEmptyLines_6861_);
v___x_6864_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6864_, 0, v_n_6862_);
lean_ctor_set(v___x_6864_, 1, v_maxLeadingEmptyLines_6861_);
lean_ctor_set(v___x_6864_, 2, v___x_6863_);
v___x_6865_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6860_, v___x_6864_, v_n_6862_, v_n_6862_);
lean_dec_ref_known(v___x_6864_, 3);
return v___x_6865_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object* v_config_6866_, lean_object* v_input_6867_){
_start:
{
lean_object* v_res_6868_; 
v_res_6868_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6866_, v_input_6867_);
lean_dec_ref(v_input_6867_);
lean_dec_ref(v_config_6866_);
return v_res_6868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object* v_input_6869_, lean_object* v_range_6870_, lean_object* v_b_6871_, lean_object* v_i_6872_, lean_object* v_hs_6873_, lean_object* v_hl_6874_){
_start:
{
lean_object* v___x_6875_; 
v___x_6875_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6869_, v_range_6870_, v_b_6871_, v_i_6872_);
return v___x_6875_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object* v_input_6876_, lean_object* v_range_6877_, lean_object* v_b_6878_, lean_object* v_i_6879_, lean_object* v_hs_6880_, lean_object* v_hl_6881_){
_start:
{
lean_object* v_res_6882_; 
v_res_6882_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(v_input_6876_, v_range_6877_, v_b_6878_, v_i_6879_, v_hs_6880_, v_hl_6881_);
lean_dec_ref(v_range_6877_);
lean_dec_ref(v_input_6876_);
return v_res_6882_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object* v_config_6898_, lean_object* v_input_6899_){
_start:
{
lean_object* v___y_6901_; lean_object* v_array_6904_; lean_object* v_idx_6905_; lean_object* v___x_6906_; lean_object* v_s_6907_; lean_object* v___y_6909_; lean_object* v___y_6921_; lean_object* v___y_6933_; lean_object* v___y_6945_; lean_object* v___x_6956_; uint8_t v___x_6957_; 
v_array_6904_ = lean_ctor_get(v_input_6899_, 0);
v_idx_6905_ = lean_ctor_get(v_input_6899_, 1);
v___x_6906_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6898_, v_input_6899_);
v_s_6907_ = lean_nat_add(v_idx_6905_, v___x_6906_);
lean_dec(v___x_6906_);
v___x_6956_ = lean_byte_array_size(v_array_6904_);
v___x_6957_ = lean_nat_dec_lt(v_s_6907_, v___x_6956_);
if (v___x_6957_ == 0)
{
lean_object* v___x_6958_; 
v___x_6958_ = lean_box(0);
v___y_6945_ = v___x_6958_;
goto v___jp_6944_;
}
else
{
uint8_t v___x_6959_; lean_object* v___x_6960_; lean_object* v___x_6961_; 
v___x_6959_ = lean_byte_array_fget(v_array_6904_, v_s_6907_);
v___x_6960_ = lean_box(v___x_6959_);
v___x_6961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6961_, 0, v___x_6960_);
v___y_6945_ = v___x_6961_;
goto v___jp_6944_;
}
v___jp_6900_:
{
lean_object* v___x_6902_; uint8_t v___x_6903_; 
v___x_6902_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__0));
v___x_6903_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6901_, v___x_6902_);
lean_dec(v___y_6901_);
return v___x_6903_;
}
v___jp_6908_:
{
lean_object* v___x_6910_; uint8_t v___x_6911_; 
v___x_6910_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__1));
v___x_6911_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6909_, v___x_6910_);
lean_dec(v___y_6909_);
if (v___x_6911_ == 0)
{
lean_dec(v_s_6907_);
return v___x_6911_;
}
else
{
lean_object* v___x_6912_; lean_object* v___x_6913_; lean_object* v___x_6914_; uint8_t v___x_6915_; 
v___x_6912_ = lean_unsigned_to_nat(4u);
v___x_6913_ = lean_nat_add(v_s_6907_, v___x_6912_);
lean_dec(v_s_6907_);
v___x_6914_ = lean_byte_array_size(v_array_6904_);
v___x_6915_ = lean_nat_dec_lt(v___x_6913_, v___x_6914_);
if (v___x_6915_ == 0)
{
lean_object* v___x_6916_; 
lean_dec(v___x_6913_);
v___x_6916_ = lean_box(0);
v___y_6901_ = v___x_6916_;
goto v___jp_6900_;
}
else
{
uint8_t v___x_6917_; lean_object* v___x_6918_; lean_object* v___x_6919_; 
v___x_6917_ = lean_byte_array_fget(v_array_6904_, v___x_6913_);
lean_dec(v___x_6913_);
v___x_6918_ = lean_box(v___x_6917_);
v___x_6919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6919_, 0, v___x_6918_);
v___y_6901_ = v___x_6919_;
goto v___jp_6900_;
}
}
}
v___jp_6920_:
{
lean_object* v___x_6922_; uint8_t v___x_6923_; 
v___x_6922_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__2));
v___x_6923_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6921_, v___x_6922_);
lean_dec(v___y_6921_);
if (v___x_6923_ == 0)
{
lean_dec(v_s_6907_);
return v___x_6923_;
}
else
{
lean_object* v___x_6924_; lean_object* v___x_6925_; lean_object* v___x_6926_; uint8_t v___x_6927_; 
v___x_6924_ = lean_unsigned_to_nat(3u);
v___x_6925_ = lean_nat_add(v_s_6907_, v___x_6924_);
v___x_6926_ = lean_byte_array_size(v_array_6904_);
v___x_6927_ = lean_nat_dec_lt(v___x_6925_, v___x_6926_);
if (v___x_6927_ == 0)
{
lean_object* v___x_6928_; 
lean_dec(v___x_6925_);
v___x_6928_ = lean_box(0);
v___y_6909_ = v___x_6928_;
goto v___jp_6908_;
}
else
{
uint8_t v___x_6929_; lean_object* v___x_6930_; lean_object* v___x_6931_; 
v___x_6929_ = lean_byte_array_fget(v_array_6904_, v___x_6925_);
lean_dec(v___x_6925_);
v___x_6930_ = lean_box(v___x_6929_);
v___x_6931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6931_, 0, v___x_6930_);
v___y_6909_ = v___x_6931_;
goto v___jp_6908_;
}
}
}
v___jp_6932_:
{
lean_object* v___x_6934_; uint8_t v___x_6935_; 
v___x_6934_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__3));
v___x_6935_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6933_, v___x_6934_);
lean_dec(v___y_6933_);
if (v___x_6935_ == 0)
{
lean_dec(v_s_6907_);
return v___x_6935_;
}
else
{
lean_object* v___x_6936_; lean_object* v___x_6937_; lean_object* v___x_6938_; uint8_t v___x_6939_; 
v___x_6936_ = lean_unsigned_to_nat(2u);
v___x_6937_ = lean_nat_add(v_s_6907_, v___x_6936_);
v___x_6938_ = lean_byte_array_size(v_array_6904_);
v___x_6939_ = lean_nat_dec_lt(v___x_6937_, v___x_6938_);
if (v___x_6939_ == 0)
{
lean_object* v___x_6940_; 
lean_dec(v___x_6937_);
v___x_6940_ = lean_box(0);
v___y_6921_ = v___x_6940_;
goto v___jp_6920_;
}
else
{
uint8_t v___x_6941_; lean_object* v___x_6942_; lean_object* v___x_6943_; 
v___x_6941_ = lean_byte_array_fget(v_array_6904_, v___x_6937_);
lean_dec(v___x_6937_);
v___x_6942_ = lean_box(v___x_6941_);
v___x_6943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6943_, 0, v___x_6942_);
v___y_6921_ = v___x_6943_;
goto v___jp_6920_;
}
}
}
v___jp_6944_:
{
lean_object* v___x_6946_; uint8_t v___x_6947_; 
v___x_6946_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__4));
v___x_6947_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6945_, v___x_6946_);
lean_dec(v___y_6945_);
if (v___x_6947_ == 0)
{
lean_dec(v_s_6907_);
return v___x_6947_;
}
else
{
lean_object* v___x_6948_; lean_object* v___x_6949_; lean_object* v___x_6950_; uint8_t v___x_6951_; 
v___x_6948_ = lean_unsigned_to_nat(1u);
v___x_6949_ = lean_nat_add(v_s_6907_, v___x_6948_);
v___x_6950_ = lean_byte_array_size(v_array_6904_);
v___x_6951_ = lean_nat_dec_lt(v___x_6949_, v___x_6950_);
if (v___x_6951_ == 0)
{
lean_object* v___x_6952_; 
lean_dec(v___x_6949_);
v___x_6952_ = lean_box(0);
v___y_6933_ = v___x_6952_;
goto v___jp_6932_;
}
else
{
uint8_t v___x_6953_; lean_object* v___x_6954_; lean_object* v___x_6955_; 
v___x_6953_ = lean_byte_array_fget(v_array_6904_, v___x_6949_);
lean_dec(v___x_6949_);
v___x_6954_ = lean_box(v___x_6953_);
v___x_6955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6955_, 0, v___x_6954_);
v___y_6933_ = v___x_6955_;
goto v___jp_6932_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object* v_config_6962_, lean_object* v_input_6963_){
_start:
{
uint8_t v_res_6964_; lean_object* v_r_6965_; 
v_res_6964_ = l_Std_Http_Protocol_H1_startsWithHead(v_config_6962_, v_input_6963_);
lean_dec_ref(v_input_6963_);
lean_dec_ref(v_config_6962_);
v_r_6965_ = lean_box(v_res_6964_);
return v_r_6965_;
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
