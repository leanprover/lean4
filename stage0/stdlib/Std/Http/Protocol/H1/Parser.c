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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_dec(v_maxCount_119_);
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
lean_dec(v_maxCount_119_);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go(lean_object* v_00_u03b1_182_, lean_object* v_parser_183_, lean_object* v_maxCount_184_, lean_object* v_acc_185_, lean_object* v_a_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_183_, v_maxCount_184_, v_acc_185_, v_a_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter___redArg(lean_object* v_____do__lift_188_, lean_object* v_h__1_189_, lean_object* v_h__2_190_){
_start:
{
if (lean_obj_tag(v_____do__lift_188_) == 0)
{
lean_object* v___x_191_; lean_object* v___x_192_; 
lean_dec(v_h__2_190_);
v___x_191_ = lean_box(0);
v___x_192_ = lean_apply_1(v_h__1_189_, v___x_191_);
return v___x_192_;
}
else
{
lean_object* v_val_193_; lean_object* v___x_194_; 
lean_dec(v_h__1_189_);
v_val_193_ = lean_ctor_get(v_____do__lift_188_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v_____do__lift_188_, 1);
v___x_194_ = lean_apply_1(v_h__2_190_, v_val_193_);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go_match__1_splitter(lean_object* v_00_u03b1_195_, lean_object* v_motive_196_, lean_object* v_____do__lift_197_, lean_object* v_h__1_198_, lean_object* v_h__2_199_){
_start:
{
if (lean_obj_tag(v_____do__lift_197_) == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; 
lean_dec(v_h__2_199_);
v___x_200_ = lean_box(0);
v___x_201_ = lean_apply_1(v_h__1_198_, v___x_200_);
return v___x_201_;
}
else
{
lean_object* v_val_202_; lean_object* v___x_203_; 
lean_dec(v_h__1_198_);
v_val_202_ = lean_ctor_get(v_____do__lift_197_, 0);
lean_inc(v_val_202_);
lean_dec_ref_known(v_____do__lift_197_, 1);
v___x_203_ = lean_apply_1(v_h__2_199_, v_val_202_);
return v___x_203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(lean_object* v_parser_206_, lean_object* v_maxCount_207_, lean_object* v_a_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg___closed__0));
v___x_210_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems_go___redArg(v_parser_206_, v_maxCount_207_, v___x_209_, v_a_208_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems(lean_object* v_00_u03b1_211_, lean_object* v_parser_212_, lean_object* v_maxCount_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v_parser_212_, v_maxCount_213_, v_a_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(lean_object* v_x_219_, lean_object* v_a_220_){
_start:
{
if (lean_obj_tag(v_x_219_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_222_; 
v_val_221_ = lean_ctor_get(v_x_219_, 0);
lean_inc(v_val_221_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v_a_220_);
lean_ctor_set(v___x_222_, 1, v_val_221_);
return v___x_222_;
}
else
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___closed__1));
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v_a_220_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg___boxed(lean_object* v_x_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_225_, v_a_226_);
lean_dec(v_x_225_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(lean_object* v_00_u03b1_228_, lean_object* v_x_229_, lean_object* v_a_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_x_229_, v_a_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___boxed(lean_object* v_00_u03b1_232_, lean_object* v_x_233_, lean_object* v_a_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption(v_00_u03b1_232_, v_x_233_, v_a_234_);
lean_dec(v_x_233_);
return v_res_235_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(lean_object* v_p_236_, lean_object* v_a_237_, size_t v_i_238_, size_t v_stop_239_){
_start:
{
uint8_t v___x_240_; 
v___x_240_ = lean_usize_dec_lt(v_i_238_, v_stop_239_);
if (v___x_240_ == 0)
{
lean_dec_ref(v_p_236_);
return v_i_238_;
}
else
{
uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_241_ = lean_byte_array_uget(v_a_237_, v_i_238_);
v___x_242_ = lean_box(v___x_241_);
lean_inc_ref(v_p_236_);
v___x_243_ = lean_apply_1(v_p_236_, v___x_242_);
v___x_244_ = lean_unbox(v___x_243_);
if (v___x_244_ == 0)
{
lean_dec_ref(v_p_236_);
return v_i_238_;
}
else
{
size_t v___x_245_; size_t v___x_246_; 
v___x_245_ = ((size_t)1ULL);
v___x_246_ = lean_usize_add(v_i_238_, v___x_245_);
v_i_238_ = v___x_246_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg___boxed(lean_object* v_p_248_, lean_object* v_a_249_, lean_object* v_i_250_, lean_object* v_stop_251_){
_start:
{
size_t v_i_boxed_252_; size_t v_stop_boxed_253_; size_t v_res_254_; lean_object* v_r_255_; 
v_i_boxed_252_ = lean_unbox_usize(v_i_250_);
lean_dec(v_i_250_);
v_stop_boxed_253_ = lean_unbox_usize(v_stop_251_);
lean_dec(v_stop_251_);
v_res_254_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_248_, v_a_249_, v_i_boxed_252_, v_stop_boxed_253_);
lean_dec_ref(v_a_249_);
v_r_255_ = lean_box_usize(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(lean_object* v_p_256_, lean_object* v_a_257_, size_t v_i_258_, size_t v_stop_259_, lean_object* v_hs_260_){
_start:
{
size_t v___x_261_; 
v___x_261_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_256_, v_a_257_, v_i_258_, v_stop_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___boxed(lean_object* v_p_262_, lean_object* v_a_263_, lean_object* v_i_264_, lean_object* v_stop_265_, lean_object* v_hs_266_){
_start:
{
size_t v_i_boxed_267_; size_t v_stop_boxed_268_; size_t v_res_269_; lean_object* v_r_270_; 
v_i_boxed_267_ = lean_unbox_usize(v_i_264_);
lean_dec(v_i_264_);
v_stop_boxed_268_ = lean_unbox_usize(v_stop_265_);
lean_dec(v_stop_265_);
v_res_269_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize(v_p_262_, v_a_263_, v_i_boxed_267_, v_stop_boxed_268_, v_hs_266_);
lean_dec_ref(v_a_263_);
v_r_270_ = lean_box_usize(v_res_269_);
return v_r_270_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = l_System_Platform_numBits;
v___x_272_ = lean_unsigned_to_nat(2u);
v___x_273_ = lean_nat_pow(v___x_272_, v___x_271_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(lean_object* v_p_274_, lean_object* v_a_275_, lean_object* v_i_276_, lean_object* v_stop_277_){
_start:
{
lean_object* v___y_279_; lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_287_ = lean_byte_array_size(v_a_275_);
v___x_288_ = lean_nat_dec_le(v_stop_277_, v___x_287_);
if (v___x_288_ == 0)
{
lean_dec(v_stop_277_);
v___y_279_ = v___x_287_;
goto v___jp_278_;
}
else
{
v___y_279_ = v_stop_277_;
goto v___jp_278_;
}
v___jp_278_:
{
uint8_t v___x_280_; 
v___x_280_ = lean_nat_dec_le(v_i_276_, v___y_279_);
if (v___x_280_ == 0)
{
lean_dec(v___y_279_);
lean_dec_ref(v_p_274_);
lean_inc(v_i_276_);
return v_i_276_;
}
else
{
lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_281_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_282_ = lean_nat_dec_lt(v___y_279_, v___x_281_);
if (v___x_282_ == 0)
{
lean_dec(v___y_279_);
lean_dec_ref(v_p_274_);
lean_inc(v_i_276_);
return v_i_276_;
}
else
{
size_t v___x_283_; size_t v___x_284_; size_t v___x_285_; lean_object* v___x_286_; 
v___x_283_ = lean_usize_of_nat(v_i_276_);
v___x_284_ = lean_usize_of_nat(v___y_279_);
lean_dec(v___y_279_);
v___x_285_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_274_, v_a_275_, v___x_283_, v___x_284_);
v___x_286_ = lean_usize_to_nat(v___x_285_);
return v___x_286_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___boxed(lean_object* v_p_289_, lean_object* v_a_290_, lean_object* v_i_291_, lean_object* v_stop_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo(v_p_289_, v_a_290_, v_i_291_, v_stop_292_);
lean_dec(v_i_291_);
lean_dec_ref(v_a_290_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(lean_object* v_p_294_, lean_object* v_limit_295_, lean_object* v_it_296_){
_start:
{
lean_object* v_array_297_; lean_object* v_idx_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_342_; 
v_array_297_ = lean_ctor_get(v_it_296_, 0);
v_idx_298_ = lean_ctor_get(v_it_296_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_it_296_);
if (v_isSharedCheck_342_ == 0)
{
v___x_300_ = v_it_296_;
v_isShared_301_ = v_isSharedCheck_342_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_idx_298_);
lean_inc(v_array_297_);
lean_dec(v_it_296_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_342_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___y_303_; lean_object* v_lower_304_; lean_object* v_upper_305_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_315_; lean_object* v_stop_322_; lean_object* v___y_324_; lean_object* v___y_332_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_stop_322_ = lean_nat_add(v_idx_298_, v_limit_295_);
v___x_340_ = lean_byte_array_size(v_array_297_);
v___x_341_ = lean_nat_dec_le(v_stop_322_, v___x_340_);
if (v___x_341_ == 0)
{
v___y_332_ = v___x_340_;
goto v___jp_331_;
}
else
{
lean_inc(v_stop_322_);
v___y_332_ = v_stop_322_;
goto v___jp_331_;
}
v___jp_302_:
{
lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_306_ = l_ByteArray_toByteSlice(v_array_297_, v_lower_304_, v_upper_305_);
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v___y_303_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
return v___x_307_;
}
v___jp_308_:
{
uint8_t v___x_313_; 
v___x_313_ = lean_nat_dec_le(v___y_309_, v___y_310_);
if (v___x_313_ == 0)
{
lean_dec(v___y_309_);
v___y_303_ = v___y_311_;
v_lower_304_ = v___y_312_;
v_upper_305_ = v___y_310_;
goto v___jp_302_;
}
else
{
lean_dec(v___y_310_);
v___y_303_ = v___y_311_;
v_lower_304_ = v___y_312_;
v_upper_305_ = v___y_309_;
goto v___jp_302_;
}
}
v___jp_314_:
{
lean_object* v___x_317_; 
lean_inc(v___y_315_);
lean_inc_ref(v_array_297_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v___y_315_);
v___x_317_ = v___x_300_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_array_297_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v___y_315_);
v___x_317_ = v_reuseFailAlloc_321_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_318_ = lean_unsigned_to_nat(0u);
v___x_319_ = lean_byte_array_size(v_array_297_);
v___x_320_ = lean_nat_dec_le(v_idx_298_, v___x_318_);
if (v___x_320_ == 0)
{
v___y_309_ = v___y_315_;
v___y_310_ = v___x_319_;
v___y_311_ = v___x_317_;
v___y_312_ = v_idx_298_;
goto v___jp_308_;
}
else
{
lean_dec(v_idx_298_);
v___y_309_ = v___y_315_;
v___y_310_ = v___x_319_;
v___y_311_ = v___x_317_;
v___y_312_ = v___x_318_;
goto v___jp_308_;
}
}
}
v___jp_323_:
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = lean_byte_array_size(v_array_297_);
v___x_326_ = lean_nat_dec_le(v___x_325_, v___y_324_);
if (v___x_326_ == 0)
{
lean_dec(v_stop_322_);
v___y_315_ = v___y_324_;
goto v___jp_314_;
}
else
{
uint8_t v___x_327_; 
v___x_327_ = lean_nat_dec_lt(v___y_324_, v_stop_322_);
lean_dec(v_stop_322_);
if (v___x_327_ == 0)
{
v___y_315_ = v___y_324_;
goto v___jp_314_;
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
lean_del_object(v___x_300_);
lean_dec(v_idx_298_);
v___x_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_328_, 0, v_array_297_);
lean_ctor_set(v___x_328_, 1, v___y_324_);
v___x_329_ = lean_box(0);
v___x_330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_328_);
lean_ctor_set(v___x_330_, 1, v___x_329_);
return v___x_330_;
}
}
}
v___jp_331_:
{
uint8_t v___x_333_; 
v___x_333_ = lean_nat_dec_le(v_idx_298_, v___y_332_);
if (v___x_333_ == 0)
{
lean_dec(v___y_332_);
lean_dec_ref(v_p_294_);
lean_inc(v_idx_298_);
v___y_324_ = v_idx_298_;
goto v___jp_323_;
}
else
{
lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_334_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_335_ = lean_nat_dec_lt(v___y_332_, v___x_334_);
if (v___x_335_ == 0)
{
lean_dec(v___y_332_);
lean_dec_ref(v_p_294_);
lean_inc(v_idx_298_);
v___y_324_ = v_idx_298_;
goto v___jp_323_;
}
else
{
size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; lean_object* v___x_339_; 
v___x_336_ = lean_usize_of_nat(v_idx_298_);
v___x_337_ = lean_usize_of_nat(v___y_332_);
lean_dec(v___y_332_);
v___x_338_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_294_, v_array_297_, v___x_336_, v___x_337_);
v___x_339_ = lean_usize_to_nat(v___x_338_);
v___y_324_ = v___x_339_;
goto v___jp_323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo___boxed(lean_object* v_p_343_, lean_object* v_limit_344_, lean_object* v_it_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo(v_p_343_, v_limit_344_, v_it_345_);
lean_dec(v_limit_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(lean_object* v_p_350_, lean_object* v_limit_351_, lean_object* v_it_352_){
_start:
{
lean_object* v_array_353_; lean_object* v_idx_354_; lean_object* v___y_356_; lean_object* v_lower_357_; lean_object* v_upper_358_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_364_; lean_object* v___y_365_; lean_object* v___y_368_; lean_object* v_stop_384_; lean_object* v___y_386_; lean_object* v___y_402_; lean_object* v___x_410_; uint8_t v___x_411_; 
v_array_353_ = lean_ctor_get(v_it_352_, 0);
v_idx_354_ = lean_ctor_get(v_it_352_, 1);
v_stop_384_ = lean_nat_add(v_idx_354_, v_limit_351_);
v___x_410_ = lean_byte_array_size(v_array_353_);
v___x_411_ = lean_nat_dec_le(v_stop_384_, v___x_410_);
if (v___x_411_ == 0)
{
v___y_402_ = v___x_410_;
goto v___jp_401_;
}
else
{
lean_inc(v_stop_384_);
v___y_402_ = v_stop_384_;
goto v___jp_401_;
}
v___jp_355_:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = l_ByteArray_toByteSlice(v_array_353_, v_lower_357_, v_upper_358_);
v___x_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_360_, 0, v___y_356_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
return v___x_360_;
}
v___jp_361_:
{
uint8_t v___x_366_; 
v___x_366_ = lean_nat_dec_le(v___y_362_, v___y_363_);
if (v___x_366_ == 0)
{
lean_dec(v___y_362_);
v___y_356_ = v___y_364_;
v_lower_357_ = v___y_365_;
v_upper_358_ = v___y_363_;
goto v___jp_355_;
}
else
{
lean_dec(v___y_363_);
v___y_356_ = v___y_364_;
v_lower_357_ = v___y_365_;
v_upper_358_ = v___y_362_;
goto v___jp_355_;
}
}
v___jp_367_:
{
uint8_t v___x_369_; 
v___x_369_ = lean_nat_dec_eq(v___y_368_, v_idx_354_);
if (v___x_369_ == 0)
{
lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_379_; 
lean_inc(v_idx_354_);
lean_inc_ref(v_array_353_);
v_isSharedCheck_379_ = !lean_is_exclusive(v_it_352_);
if (v_isSharedCheck_379_ == 0)
{
lean_object* v_unused_380_; lean_object* v_unused_381_; 
v_unused_380_ = lean_ctor_get(v_it_352_, 1);
lean_dec(v_unused_380_);
v_unused_381_ = lean_ctor_get(v_it_352_, 0);
lean_dec(v_unused_381_);
v___x_371_ = v_it_352_;
v_isShared_372_ = v_isSharedCheck_379_;
goto v_resetjp_370_;
}
else
{
lean_dec(v_it_352_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_379_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_374_; 
lean_inc(v___y_368_);
lean_inc_ref(v_array_353_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v___y_368_);
v___x_374_ = v___x_371_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_array_353_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v___y_368_);
v___x_374_ = v_reuseFailAlloc_378_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v___x_377_; 
v___x_375_ = lean_unsigned_to_nat(0u);
v___x_376_ = lean_byte_array_size(v_array_353_);
v___x_377_ = lean_nat_dec_le(v_idx_354_, v___x_375_);
if (v___x_377_ == 0)
{
v___y_362_ = v___y_368_;
v___y_363_ = v___x_376_;
v___y_364_ = v___x_374_;
v___y_365_ = v_idx_354_;
goto v___jp_361_;
}
else
{
lean_dec(v_idx_354_);
v___y_362_ = v___y_368_;
v___y_363_ = v___x_376_;
v___y_364_ = v___x_374_;
v___y_365_ = v___x_375_;
goto v___jp_361_;
}
}
}
}
else
{
lean_object* v___x_382_; lean_object* v___x_383_; 
lean_dec(v___y_368_);
v___x_382_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_383_, 0, v_it_352_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
return v___x_383_;
}
}
v___jp_385_:
{
lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_387_ = lean_byte_array_size(v_array_353_);
v___x_388_ = lean_nat_dec_le(v___x_387_, v___y_386_);
if (v___x_388_ == 0)
{
lean_dec(v_stop_384_);
v___y_368_ = v___y_386_;
goto v___jp_367_;
}
else
{
uint8_t v___x_389_; 
v___x_389_ = lean_nat_dec_lt(v___y_386_, v_stop_384_);
lean_dec(v_stop_384_);
if (v___x_389_ == 0)
{
v___y_368_ = v___y_386_;
goto v___jp_367_;
}
else
{
lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_398_; 
lean_inc_ref(v_array_353_);
v_isSharedCheck_398_ = !lean_is_exclusive(v_it_352_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_399_ = lean_ctor_get(v_it_352_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_it_352_, 0);
lean_dec(v_unused_400_);
v___x_391_ = v_it_352_;
v_isShared_392_ = v_isSharedCheck_398_;
goto v_resetjp_390_;
}
else
{
lean_dec(v_it_352_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_398_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v___y_386_);
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_array_353_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v___y_386_);
v___x_394_ = v_reuseFailAlloc_397_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_box(0);
v___x_396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_396_, 0, v___x_394_);
lean_ctor_set(v___x_396_, 1, v___x_395_);
return v___x_396_;
}
}
}
}
}
v___jp_401_:
{
uint8_t v___x_403_; 
v___x_403_ = lean_nat_dec_le(v_idx_354_, v___y_402_);
if (v___x_403_ == 0)
{
lean_dec(v___y_402_);
lean_dec_ref(v_p_350_);
lean_inc(v_idx_354_);
v___y_386_ = v_idx_354_;
goto v___jp_385_;
}
else
{
lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_404_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_405_ = lean_nat_dec_lt(v___y_402_, v___x_404_);
if (v___x_405_ == 0)
{
lean_dec(v___y_402_);
lean_dec_ref(v_p_350_);
lean_inc(v_idx_354_);
v___y_386_ = v_idx_354_;
goto v___jp_385_;
}
else
{
size_t v___x_406_; size_t v___x_407_; size_t v___x_408_; lean_object* v___x_409_; 
v___x_406_ = lean_usize_of_nat(v_idx_354_);
v___x_407_ = lean_usize_of_nat(v___y_402_);
lean_dec(v___y_402_);
v___x_408_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v_p_350_, v_array_353_, v___x_406_, v___x_407_);
v___x_409_ = lean_usize_to_nat(v___x_408_);
v___y_386_ = v___x_409_;
goto v___jp_385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___boxed(lean_object* v_p_412_, lean_object* v_limit_413_, lean_object* v_it_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1(v_p_412_, v_limit_413_, v_it_414_);
lean_dec(v_limit_413_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(lean_object* v_limit_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_array_419_; lean_object* v_idx_420_; lean_object* v___y_422_; lean_object* v_lower_423_; lean_object* v_upper_424_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_434_; lean_object* v___x_450_; lean_object* v_stop_451_; lean_object* v___y_453_; lean_object* v___y_469_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_array_419_ = lean_ctor_get(v_a_418_, 0);
v_idx_420_ = lean_ctor_get(v_a_418_, 1);
v___x_450_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_451_ = lean_nat_add(v_idx_420_, v_limit_417_);
v___x_477_ = lean_byte_array_size(v_array_419_);
v___x_478_ = lean_nat_dec_le(v_stop_451_, v___x_477_);
if (v___x_478_ == 0)
{
v___y_469_ = v___x_477_;
goto v___jp_468_;
}
else
{
lean_inc(v_stop_451_);
v___y_469_ = v_stop_451_;
goto v___jp_468_;
}
v___jp_421_:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = l_ByteArray_toByteSlice(v_array_419_, v_lower_423_, v_upper_424_);
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v___y_422_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
return v___x_426_;
}
v___jp_427_:
{
uint8_t v___x_432_; 
v___x_432_ = lean_nat_dec_le(v___y_428_, v___y_430_);
if (v___x_432_ == 0)
{
lean_dec(v___y_428_);
v___y_422_ = v___y_429_;
v_lower_423_ = v___y_431_;
v_upper_424_ = v___y_430_;
goto v___jp_421_;
}
else
{
lean_dec(v___y_430_);
v___y_422_ = v___y_429_;
v_lower_423_ = v___y_431_;
v_upper_424_ = v___y_428_;
goto v___jp_421_;
}
}
v___jp_433_:
{
uint8_t v___x_435_; 
v___x_435_ = lean_nat_dec_eq(v___y_434_, v_idx_420_);
if (v___x_435_ == 0)
{
lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_445_; 
lean_inc(v_idx_420_);
lean_inc_ref(v_array_419_);
v_isSharedCheck_445_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_445_ == 0)
{
lean_object* v_unused_446_; lean_object* v_unused_447_; 
v_unused_446_ = lean_ctor_get(v_a_418_, 1);
lean_dec(v_unused_446_);
v_unused_447_ = lean_ctor_get(v_a_418_, 0);
lean_dec(v_unused_447_);
v___x_437_ = v_a_418_;
v_isShared_438_ = v_isSharedCheck_445_;
goto v_resetjp_436_;
}
else
{
lean_dec(v_a_418_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_445_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
lean_inc(v___y_434_);
lean_inc_ref(v_array_419_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 1, v___y_434_);
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_array_419_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v___y_434_);
v___x_440_ = v_reuseFailAlloc_444_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_441_ = lean_unsigned_to_nat(0u);
v___x_442_ = lean_byte_array_size(v_array_419_);
v___x_443_ = lean_nat_dec_le(v_idx_420_, v___x_441_);
if (v___x_443_ == 0)
{
v___y_428_ = v___y_434_;
v___y_429_ = v___x_440_;
v___y_430_ = v___x_442_;
v___y_431_ = v_idx_420_;
goto v___jp_427_;
}
else
{
lean_dec(v_idx_420_);
v___y_428_ = v___y_434_;
v___y_429_ = v___x_440_;
v___y_430_ = v___x_442_;
v___y_431_ = v___x_441_;
goto v___jp_427_;
}
}
}
}
else
{
lean_object* v___x_448_; lean_object* v___x_449_; 
lean_dec(v___y_434_);
v___x_448_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_449_, 0, v_a_418_);
lean_ctor_set(v___x_449_, 1, v___x_448_);
return v___x_449_;
}
}
v___jp_452_:
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = lean_byte_array_size(v_array_419_);
v___x_455_ = lean_nat_dec_le(v___x_454_, v___y_453_);
if (v___x_455_ == 0)
{
lean_dec(v_stop_451_);
v___y_434_ = v___y_453_;
goto v___jp_433_;
}
else
{
uint8_t v___x_456_; 
v___x_456_ = lean_nat_dec_lt(v___y_453_, v_stop_451_);
lean_dec(v_stop_451_);
if (v___x_456_ == 0)
{
v___y_434_ = v___y_453_;
goto v___jp_433_;
}
else
{
lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_465_; 
lean_inc_ref(v_array_419_);
v_isSharedCheck_465_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; lean_object* v_unused_467_; 
v_unused_466_ = lean_ctor_get(v_a_418_, 1);
lean_dec(v_unused_466_);
v_unused_467_ = lean_ctor_get(v_a_418_, 0);
lean_dec(v_unused_467_);
v___x_458_ = v_a_418_;
v_isShared_459_ = v_isSharedCheck_465_;
goto v_resetjp_457_;
}
else
{
lean_dec(v_a_418_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_465_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_461_; 
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 1, v___y_453_);
v___x_461_ = v___x_458_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_array_419_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v___y_453_);
v___x_461_ = v_reuseFailAlloc_464_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = lean_box(0);
v___x_463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_461_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
return v___x_463_;
}
}
}
}
}
v___jp_468_:
{
uint8_t v___x_470_; 
v___x_470_ = lean_nat_dec_le(v_idx_420_, v___y_469_);
if (v___x_470_ == 0)
{
lean_dec(v___y_469_);
lean_inc(v_idx_420_);
v___y_453_ = v_idx_420_;
goto v___jp_452_;
}
else
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_472_ = lean_nat_dec_lt(v___y_469_, v___x_471_);
if (v___x_472_ == 0)
{
lean_dec(v___y_469_);
lean_inc(v_idx_420_);
v___y_453_ = v_idx_420_;
goto v___jp_452_;
}
else
{
size_t v___x_473_; size_t v___x_474_; size_t v___x_475_; lean_object* v___x_476_; 
v___x_473_ = lean_usize_of_nat(v_idx_420_);
v___x_474_ = lean_usize_of_nat(v___y_469_);
lean_dec(v___y_469_);
v___x_475_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_450_, v_array_419_, v___x_473_, v___x_474_);
v___x_476_ = lean_usize_to_nat(v___x_475_);
v___y_453_ = v___x_476_;
goto v___jp_452_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___boxed(lean_object* v_limit_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken(v_limit_479_, v_a_480_);
lean_dec(v_limit_479_);
return v_res_481_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__0));
v___x_484_ = lean_string_to_utf8(v___x_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf(lean_object* v_a_485_){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_487_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_486_, v_a_485_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(lean_object* v_limits_491_, lean_object* v_a_492_, lean_object* v___y_493_){
_start:
{
lean_object* v_array_494_; lean_object* v_idx_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v_array_494_ = lean_ctor_get(v___y_493_, 0);
v_idx_495_ = lean_ctor_get(v___y_493_, 1);
v___x_496_ = lean_byte_array_size(v_array_494_);
v___x_497_ = lean_nat_dec_lt(v_idx_495_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___y_493_);
lean_ctor_set(v___x_498_, 1, v_a_492_);
return v___x_498_;
}
else
{
uint8_t v___x_499_; uint8_t v___x_500_; uint8_t v___x_501_; 
v___x_499_ = lean_byte_array_fget(v_array_494_, v_idx_495_);
v___x_500_ = 13;
v___x_501_ = lean_uint8_dec_eq(v___x_499_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; 
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___y_493_);
lean_ctor_set(v___x_502_, 1, v_a_492_);
return v___x_502_;
}
else
{
lean_object* v_maxLeadingEmptyLines_503_; uint8_t v___x_504_; 
v_maxLeadingEmptyLines_503_ = lean_ctor_get(v_limits_491_, 11);
v___x_504_ = lean_nat_dec_le(v_maxLeadingEmptyLines_503_, v_a_492_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_506_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_505_, v___y_493_);
if (lean_obj_tag(v___x_506_) == 0)
{
lean_object* v_pos_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v_pos_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_pos_507_);
lean_dec_ref_known(v___x_506_, 2);
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = lean_nat_add(v_a_492_, v___x_508_);
lean_dec(v_a_492_);
v_a_492_ = v___x_509_;
v___y_493_ = v_pos_507_;
goto _start;
}
else
{
lean_object* v_pos_511_; lean_object* v_err_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_519_; 
lean_dec(v_a_492_);
v_pos_511_ = lean_ctor_get(v___x_506_, 0);
v_err_512_ = lean_ctor_get(v___x_506_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_506_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_err_512_);
lean_inc(v_pos_511_);
lean_dec(v___x_506_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_pos_511_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_err_512_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; 
lean_dec(v_a_492_);
v___x_520_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___closed__1));
v___x_521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_521_, 0, v___y_493_);
lean_ctor_set(v___x_521_, 1, v___x_520_);
return v___x_521_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg___boxed(lean_object* v_limits_522_, lean_object* v_a_523_, lean_object* v___y_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_522_, v_a_523_, v___y_524_);
lean_dec_ref(v_limits_522_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(lean_object* v_limits_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_count_528_; lean_object* v___x_529_; 
v_count_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_526_, v_count_528_, v_a_527_);
if (lean_obj_tag(v___x_529_) == 0)
{
lean_object* v_pos_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_538_; 
v_pos_530_ = lean_ctor_get(v___x_529_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_538_ == 0)
{
lean_object* v_unused_539_; 
v_unused_539_ = lean_ctor_get(v___x_529_, 1);
lean_dec(v_unused_539_);
v___x_532_ = v___x_529_;
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_pos_530_);
lean_dec(v___x_529_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_534_; lean_object* v___x_536_; 
v___x_534_ = lean_box(0);
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 1, v___x_534_);
v___x_536_ = v___x_532_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_pos_530_);
lean_ctor_set(v_reuseFailAlloc_537_, 1, v___x_534_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
return v___x_536_;
}
}
}
else
{
lean_object* v_pos_540_; lean_object* v_err_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
v_pos_540_ = lean_ctor_get(v___x_529_, 0);
v_err_541_ = lean_ctor_get(v___x_529_, 1);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_548_ == 0)
{
v___x_543_ = v___x_529_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_err_541_);
lean_inc(v_pos_540_);
lean_dec(v___x_529_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_pos_540_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_err_541_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines___boxed(lean_object* v_limits_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_549_, v_a_550_);
lean_dec_ref(v_limits_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(lean_object* v_limits_552_, lean_object* v_inst_553_, lean_object* v_a_554_, lean_object* v___y_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___redArg(v_limits_552_, v_a_554_, v___y_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0___boxed(lean_object* v_limits_557_, lean_object* v_inst_558_, lean_object* v_a_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines_spec__0(v_limits_557_, v_inst_558_, v_a_559_, v___y_560_);
lean_dec_ref(v_limits_557_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp(lean_object* v_a_565_){
_start:
{
lean_object* v_array_566_; lean_object* v_idx_567_; lean_object* v___x_568_; uint8_t v___x_569_; 
v_array_566_ = lean_ctor_get(v_a_565_, 0);
v_idx_567_ = lean_ctor_get(v_a_565_, 1);
v___x_568_ = lean_byte_array_size(v_array_566_);
v___x_569_ = lean_nat_dec_lt(v_idx_567_, v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = lean_box(0);
v___x_571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_571_, 0, v_a_565_);
lean_ctor_set(v___x_571_, 1, v___x_570_);
return v___x_571_;
}
else
{
uint8_t v___x_572_; uint8_t v_got_573_; uint8_t v___x_574_; 
v___x_572_ = 32;
v_got_573_ = lean_byte_array_fget(v_array_566_, v_idx_567_);
v___x_574_ = lean_uint8_dec_eq(v_got_573_, v___x_572_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
v___x_576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_576_, 0, v_a_565_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
return v___x_576_;
}
else
{
lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_587_; 
lean_inc(v_idx_567_);
lean_inc_ref(v_array_566_);
v_isSharedCheck_587_ = !lean_is_exclusive(v_a_565_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; lean_object* v_unused_589_; 
v_unused_588_ = lean_ctor_get(v_a_565_, 1);
lean_dec(v_unused_588_);
v_unused_589_ = lean_ctor_get(v_a_565_, 0);
lean_dec(v_unused_589_);
v___x_578_ = v_a_565_;
v_isShared_579_ = v_isSharedCheck_587_;
goto v_resetjp_577_;
}
else
{
lean_dec(v_a_565_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_587_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_583_; 
v___x_580_ = lean_unsigned_to_nat(1u);
v___x_581_ = lean_nat_add(v_idx_567_, v___x_580_);
lean_dec(v_idx_567_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v___x_581_);
v___x_583_ = v___x_578_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_array_566_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v___x_581_);
v___x_583_ = v_reuseFailAlloc_586_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_box(0);
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_583_);
lean_ctor_set(v___x_585_, 1, v___x_584_);
return v___x_585_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(lean_object* v_limits_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_pos_597_; lean_object* v_pos_601_; lean_object* v_maxSpaceSequence_604_; lean_object* v_array_605_; lean_object* v_idx_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_644_; 
v_maxSpaceSequence_604_ = lean_ctor_get(v_limits_594_, 10);
v_array_605_ = lean_ctor_get(v_a_595_, 0);
v_idx_606_ = lean_ctor_get(v_a_595_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v_a_595_);
if (v_isSharedCheck_644_ == 0)
{
v___x_608_ = v_a_595_;
v_isShared_609_ = v_isSharedCheck_644_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_idx_606_);
lean_inc(v_array_605_);
lean_dec(v_a_595_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_644_;
goto v_resetjp_607_;
}
v___jp_596_:
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_599_, 0, v_pos_597_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
return v___x_599_;
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = lean_box(0);
v___x_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_603_, 0, v_pos_601_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
return v___x_603_;
}
v_resetjp_607_:
{
lean_object* v___y_611_; lean_object* v___x_623_; lean_object* v_stop_624_; lean_object* v___y_626_; lean_object* v___y_634_; lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_623_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_624_ = lean_nat_add(v_idx_606_, v_maxSpaceSequence_604_);
v___x_642_ = lean_byte_array_size(v_array_605_);
v___x_643_ = lean_nat_dec_le(v_stop_624_, v___x_642_);
if (v___x_643_ == 0)
{
v___y_634_ = v___x_642_;
goto v___jp_633_;
}
else
{
lean_inc(v_stop_624_);
v___y_634_ = v_stop_624_;
goto v___jp_633_;
}
v___jp_610_:
{
lean_object* v___x_613_; 
lean_inc(v___y_611_);
lean_inc_ref(v_array_605_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 1, v___y_611_);
v___x_613_ = v___x_608_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_array_605_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___y_611_);
v___x_613_ = v_reuseFailAlloc_622_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_byte_array_size(v_array_605_);
v___x_615_ = lean_nat_dec_lt(v___y_611_, v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v___y_611_);
lean_dec_ref(v_array_605_);
v_pos_601_ = v___x_613_;
goto v___jp_600_;
}
else
{
uint8_t v___x_616_; uint32_t v___x_617_; uint32_t v___x_618_; uint8_t v___x_619_; 
v___x_616_ = lean_byte_array_fget(v_array_605_, v___y_611_);
lean_dec(v___y_611_);
lean_dec_ref(v_array_605_);
v___x_617_ = lean_uint8_to_uint32(v___x_616_);
v___x_618_ = 32;
v___x_619_ = lean_uint32_dec_eq(v___x_617_, v___x_618_);
if (v___x_619_ == 0)
{
uint32_t v___x_620_; uint8_t v___x_621_; 
v___x_620_ = 9;
v___x_621_ = lean_uint32_dec_eq(v___x_617_, v___x_620_);
if (v___x_621_ == 0)
{
v_pos_601_ = v___x_613_;
goto v___jp_600_;
}
else
{
v_pos_597_ = v___x_613_;
goto v___jp_596_;
}
}
else
{
v_pos_597_ = v___x_613_;
goto v___jp_596_;
}
}
}
}
v___jp_625_:
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = lean_byte_array_size(v_array_605_);
v___x_628_ = lean_nat_dec_le(v___x_627_, v___y_626_);
if (v___x_628_ == 0)
{
lean_dec(v_stop_624_);
v___y_611_ = v___y_626_;
goto v___jp_610_;
}
else
{
uint8_t v___x_629_; 
v___x_629_ = lean_nat_dec_lt(v___y_626_, v_stop_624_);
lean_dec(v_stop_624_);
if (v___x_629_ == 0)
{
v___y_611_ = v___y_626_;
goto v___jp_610_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
lean_del_object(v___x_608_);
v___x_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_630_, 0, v_array_605_);
lean_ctor_set(v___x_630_, 1, v___y_626_);
v___x_631_ = lean_box(0);
v___x_632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_630_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
return v___x_632_;
}
}
}
v___jp_633_:
{
uint8_t v___x_635_; 
v___x_635_ = lean_nat_dec_le(v_idx_606_, v___y_634_);
if (v___x_635_ == 0)
{
lean_dec(v___y_634_);
v___y_626_ = v_idx_606_;
goto v___jp_625_;
}
else
{
lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_636_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_637_ = lean_nat_dec_lt(v___y_634_, v___x_636_);
if (v___x_637_ == 0)
{
lean_dec(v___y_634_);
v___y_626_ = v_idx_606_;
goto v___jp_625_;
}
else
{
size_t v___x_638_; size_t v___x_639_; size_t v___x_640_; lean_object* v___x_641_; 
v___x_638_ = lean_usize_of_nat(v_idx_606_);
lean_dec(v_idx_606_);
v___x_639_ = lean_usize_of_nat(v___y_634_);
lean_dec(v___y_634_);
v___x_640_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___x_623_, v_array_605_, v___x_638_, v___x_639_);
v___x_641_ = lean_usize_to_nat(v___x_640_);
v___y_626_ = v___x_641_;
goto v___jp_625_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___boxed(lean_object* v_limits_645_, lean_object* v_a_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows(v_limits_645_, v_a_646_);
lean_dec_ref(v_limits_645_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(lean_object* v_a_649_){
_start:
{
lean_object* v_array_650_; lean_object* v_idx_651_; lean_object* v___x_652_; uint8_t v___x_653_; 
v_array_650_ = lean_ctor_get(v_a_649_, 0);
v_idx_651_ = lean_ctor_get(v_a_649_, 1);
v___x_652_ = lean_byte_array_size(v_array_650_);
v___x_653_ = lean_nat_dec_lt(v_idx_651_, v___x_652_);
if (v___x_653_ == 0)
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = lean_box(0);
v___x_655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_655_, 0, v_a_649_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
return v___x_655_;
}
else
{
lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_711_; 
lean_inc(v_idx_651_);
lean_inc_ref(v_array_650_);
v_isSharedCheck_711_ = !lean_is_exclusive(v_a_649_);
if (v_isSharedCheck_711_ == 0)
{
lean_object* v_unused_712_; lean_object* v_unused_713_; 
v_unused_712_ = lean_ctor_get(v_a_649_, 1);
lean_dec(v_unused_712_);
v_unused_713_ = lean_ctor_get(v_a_649_, 0);
lean_dec(v_unused_713_);
v___x_657_ = v_a_649_;
v_isShared_658_ = v_isSharedCheck_711_;
goto v_resetjp_656_;
}
else
{
lean_dec(v_a_649_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_711_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
uint8_t v_c_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v_it_x27_663_; 
v_c_659_ = lean_byte_array_fget(v_array_650_, v_idx_651_);
v___x_660_ = lean_unsigned_to_nat(1u);
v___x_661_ = lean_nat_add(v_idx_651_, v___x_660_);
lean_dec(v_idx_651_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_661_);
v_it_x27_663_ = v___x_657_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_array_650_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___x_661_);
v_it_x27_663_ = v_reuseFailAlloc_710_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
uint8_t v___x_706_; uint8_t v___x_707_; 
v___x_706_ = 48;
v___x_707_ = lean_uint8_dec_le(v___x_706_, v_c_659_);
if (v___x_707_ == 0)
{
goto v___jp_701_;
}
else
{
uint8_t v___x_708_; uint8_t v___x_709_; 
v___x_708_ = 57;
v___x_709_ = lean_uint8_dec_le(v_c_659_, v___x_708_);
if (v___x_709_ == 0)
{
goto v___jp_701_;
}
else
{
goto v___jp_681_;
}
}
v___jp_664_:
{
uint8_t v___x_665_; uint8_t v___x_666_; uint8_t v___x_667_; uint8_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_665_ = 97;
v___x_666_ = lean_uint8_sub(v_c_659_, v___x_665_);
v___x_667_ = 10;
v___x_668_ = lean_uint8_add(v___x_666_, v___x_667_);
v___x_669_ = lean_box(v___x_668_);
v___x_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_670_, 0, v_it_x27_663_);
lean_ctor_set(v___x_670_, 1, v___x_669_);
return v___x_670_;
}
v___jp_671_:
{
uint8_t v___x_672_; uint8_t v___x_673_; 
v___x_672_ = 65;
v___x_673_ = lean_uint8_dec_le(v___x_672_, v_c_659_);
if (v___x_673_ == 0)
{
goto v___jp_664_;
}
else
{
uint8_t v___x_674_; uint8_t v___x_675_; 
v___x_674_ = 70;
v___x_675_ = lean_uint8_dec_le(v_c_659_, v___x_674_);
if (v___x_675_ == 0)
{
goto v___jp_664_;
}
else
{
uint8_t v___x_676_; uint8_t v___x_677_; uint8_t v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_676_ = lean_uint8_sub(v_c_659_, v___x_672_);
v___x_677_ = 10;
v___x_678_ = lean_uint8_add(v___x_676_, v___x_677_);
v___x_679_ = lean_box(v___x_678_);
v___x_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_680_, 0, v_it_x27_663_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
return v___x_680_;
}
}
}
v___jp_681_:
{
uint8_t v___x_682_; uint8_t v___x_683_; 
v___x_682_ = 48;
v___x_683_ = lean_uint8_dec_le(v___x_682_, v_c_659_);
if (v___x_683_ == 0)
{
goto v___jp_671_;
}
else
{
uint8_t v___x_684_; uint8_t v___x_685_; 
v___x_684_ = 57;
v___x_685_ = lean_uint8_dec_le(v_c_659_, v___x_684_);
if (v___x_685_ == 0)
{
goto v___jp_671_;
}
else
{
uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_686_ = lean_uint8_sub(v_c_659_, v___x_682_);
v___x_687_ = lean_box(v___x_686_);
v___x_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_688_, 0, v_it_x27_663_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
return v___x_688_;
}
}
}
v___jp_689_:
{
lean_object* v___x_690_; uint32_t v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_690_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit___closed__0));
v___x_691_ = lean_uint8_to_uint32(v_c_659_);
v___x_692_ = l_Char_quote(v___x_691_);
v___x_693_ = lean_string_append(v___x_690_, v___x_692_);
lean_dec_ref(v___x_692_);
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
v___x_695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_695_, 0, v_it_x27_663_);
lean_ctor_set(v___x_695_, 1, v___x_694_);
return v___x_695_;
}
v___jp_696_:
{
uint8_t v___x_697_; uint8_t v___x_698_; 
v___x_697_ = 65;
v___x_698_ = lean_uint8_dec_le(v___x_697_, v_c_659_);
if (v___x_698_ == 0)
{
goto v___jp_689_;
}
else
{
uint8_t v___x_699_; uint8_t v___x_700_; 
v___x_699_ = 70;
v___x_700_ = lean_uint8_dec_le(v_c_659_, v___x_699_);
if (v___x_700_ == 0)
{
goto v___jp_689_;
}
else
{
goto v___jp_681_;
}
}
}
v___jp_701_:
{
uint8_t v___x_702_; uint8_t v___x_703_; 
v___x_702_ = 97;
v___x_703_ = lean_uint8_dec_le(v___x_702_, v_c_659_);
if (v___x_703_ == 0)
{
goto v___jp_696_;
}
else
{
uint8_t v___x_704_; uint8_t v___x_705_; 
v___x_704_ = 102;
v___x_705_ = lean_uint8_dec_le(v_c_659_, v___x_704_);
if (v___x_705_ == 0)
{
goto v___jp_696_;
}
else
{
goto v___jp_681_;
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
lean_object* v___x_714_; 
v___x_714_ = lean_unsigned_to_nat(16u);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(lean_object* v_acc_721_, lean_object* v_count_722_, lean_object* v_a_723_){
_start:
{
lean_object* v___x_724_; 
lean_inc_ref(v_a_723_);
v___x_724_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hexDigit(v_a_723_);
if (lean_obj_tag(v___x_724_) == 0)
{
lean_object* v_pos_725_; lean_object* v_res_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_743_; 
lean_dec_ref(v_a_723_);
v_pos_725_ = lean_ctor_get(v___x_724_, 0);
v_res_726_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_743_ == 0)
{
v___x_728_ = v___x_724_;
v_isShared_729_ = v_isSharedCheck_743_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_res_726_);
lean_inc(v_pos_725_);
lean_dec(v___x_724_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_743_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_730_ = lean_unsigned_to_nat(16u);
v___x_731_ = lean_unsigned_to_nat(1u);
v___x_732_ = lean_nat_add(v_count_722_, v___x_731_);
lean_dec(v_count_722_);
v___x_733_ = lean_nat_dec_lt(v___x_730_, v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; uint8_t v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
lean_del_object(v___x_728_);
v___x_734_ = lean_nat_mul(v_acc_721_, v___x_730_);
lean_dec(v_acc_721_);
v___x_735_ = lean_unbox(v_res_726_);
lean_dec(v_res_726_);
v___x_736_ = lean_uint8_to_nat(v___x_735_);
v___x_737_ = lean_nat_add(v___x_734_, v___x_736_);
lean_dec(v___x_734_);
v_acc_721_ = v___x_737_;
v_count_722_ = v___x_732_;
v_a_723_ = v_pos_725_;
goto _start;
}
else
{
lean_object* v___x_739_; lean_object* v___x_741_; 
lean_dec(v___x_732_);
lean_dec(v_res_726_);
lean_dec(v_acc_721_);
v___x_739_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__1));
if (v_isShared_729_ == 0)
{
lean_ctor_set_tag(v___x_728_, 1);
lean_ctor_set(v___x_728_, 1, v___x_739_);
v___x_741_ = v___x_728_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_pos_725_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v___x_739_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
else
{
lean_object* v_err_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_769_; 
v_err_744_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_769_ == 0)
{
lean_object* v_unused_770_; 
v_unused_770_ = lean_ctor_get(v___x_724_, 0);
lean_dec(v_unused_770_);
v___x_746_ = v___x_724_;
v_isShared_747_ = v_isSharedCheck_769_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_err_744_);
lean_dec(v___x_724_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_769_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v_array_748_; lean_object* v_idx_749_; uint8_t v___x_750_; 
v_array_748_ = lean_ctor_get(v_a_723_, 0);
v_idx_749_ = lean_ctor_get(v_a_723_, 1);
v___x_750_ = lean_nat_dec_eq(v_idx_749_, v_idx_749_);
if (v___x_750_ == 0)
{
lean_object* v___x_752_; 
lean_dec(v_count_722_);
lean_dec(v_acc_721_);
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 0, v_a_723_);
v___x_752_ = v___x_746_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_a_723_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_err_744_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
else
{
lean_object* v___x_754_; uint8_t v___x_755_; 
lean_dec(v_err_744_);
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_nat_dec_eq(v_count_722_, v___x_754_);
lean_dec(v_count_722_);
if (v___x_755_ == 0)
{
lean_object* v___x_757_; 
if (v_isShared_747_ == 0)
{
lean_ctor_set_tag(v___x_746_, 0);
lean_ctor_set(v___x_746_, 1, v_acc_721_);
lean_ctor_set(v___x_746_, 0, v_a_723_);
v___x_757_ = v___x_746_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_a_723_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_acc_721_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
else
{
lean_object* v___x_759_; uint8_t v___x_760_; 
lean_dec(v_acc_721_);
v___x_759_ = lean_byte_array_size(v_array_748_);
v___x_760_ = lean_nat_dec_lt(v_idx_749_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = lean_box(0);
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 1, v___x_761_);
lean_ctor_set(v___x_746_, 0, v_a_723_);
v___x_763_ = v___x_746_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_a_723_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
else
{
lean_object* v___x_765_; lean_object* v___x_767_; 
v___x_765_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go___closed__3));
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 1, v___x_765_);
lean_ctor_set(v___x_746_, 0, v_a_723_);
v___x_767_ = v___x_746_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_a_723_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v___x_765_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter___redArg(lean_object* v_____do__lift_771_, lean_object* v_h__1_772_, lean_object* v_h__2_773_){
_start:
{
if (lean_obj_tag(v_____do__lift_771_) == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; 
lean_dec(v_h__1_772_);
v___x_774_ = lean_box(0);
v___x_775_ = lean_apply_1(v_h__2_773_, v___x_774_);
return v___x_775_;
}
else
{
lean_object* v_val_776_; lean_object* v___x_777_; 
lean_dec(v_h__2_773_);
v_val_776_ = lean_ctor_get(v_____do__lift_771_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v_____do__lift_771_, 1);
v___x_777_ = lean_apply_1(v_h__1_772_, v_val_776_);
return v___x_777_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go_match__1_splitter(lean_object* v_motive_778_, lean_object* v_____do__lift_779_, lean_object* v_h__1_780_, lean_object* v_h__2_781_){
_start:
{
if (lean_obj_tag(v_____do__lift_779_) == 0)
{
lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec(v_h__1_780_);
v___x_782_ = lean_box(0);
v___x_783_ = lean_apply_1(v_h__2_781_, v___x_782_);
return v___x_783_;
}
else
{
lean_object* v_val_784_; lean_object* v___x_785_; 
lean_dec(v_h__2_781_);
v_val_784_ = lean_ctor_get(v_____do__lift_779_, 0);
lean_inc(v_val_784_);
lean_dec_ref_known(v_____do__lift_779_, 1);
v___x_785_ = lean_apply_1(v_h__1_780_, v_val_784_);
return v___x_785_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(uint8_t v_x_786_){
_start:
{
uint8_t v___x_787_; uint8_t v___x_788_; 
v___x_787_ = 48;
v___x_788_ = lean_uint8_dec_eq(v_x_786_, v___x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0___boxed(lean_object* v_x_789_){
_start:
{
uint8_t v_x_760__boxed_790_; uint8_t v_res_791_; lean_object* v_r_792_; 
v_x_760__boxed_790_ = lean_unbox(v_x_789_);
v_res_791_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___lam__0(v_x_760__boxed_790_);
v_r_792_ = lean_box(v_res_791_);
return v_r_792_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(lean_object* v_a_794_){
_start:
{
lean_object* v___f_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v_snd_798_; lean_object* v_fst_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_866_; 
v___f_795_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex___closed__0));
v___x_796_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_a_794_);
v___x_797_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_795_, v___x_796_, v_a_794_);
v_snd_798_ = lean_ctor_get(v___x_797_, 1);
v_fst_799_ = lean_ctor_get(v___x_797_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_866_ == 0)
{
v___x_801_ = v___x_797_;
v_isShared_802_ = v_isSharedCheck_866_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_snd_798_);
lean_inc(v_fst_799_);
lean_dec(v___x_797_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_866_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v_fst_803_; lean_object* v_snd_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_865_; 
v_fst_803_ = lean_ctor_get(v_snd_798_, 0);
v_snd_804_ = lean_ctor_get(v_snd_798_, 1);
v_isSharedCheck_865_ = !lean_is_exclusive(v_snd_798_);
if (v_isSharedCheck_865_ == 0)
{
v___x_806_ = v_snd_798_;
v_isShared_807_ = v_isSharedCheck_865_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_snd_804_);
lean_inc(v_fst_803_);
lean_dec(v_snd_798_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_865_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
uint8_t v___y_809_; uint8_t v___y_822_; uint8_t v___x_828_; 
v___x_828_ = lean_unbox(v_snd_804_);
lean_dec(v_snd_804_);
if (v___x_828_ == 0)
{
lean_object* v_array_829_; lean_object* v_idx_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_860_; 
lean_del_object(v___x_801_);
v_array_829_ = lean_ctor_get(v_a_794_, 0);
v_idx_830_ = lean_ctor_get(v_a_794_, 1);
v_isSharedCheck_860_ = !lean_is_exclusive(v_a_794_);
if (v_isSharedCheck_860_ == 0)
{
v___x_832_ = v_a_794_;
v_isShared_833_ = v_isSharedCheck_860_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_idx_830_);
lean_inc(v_array_829_);
lean_dec(v_a_794_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_860_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v_lower_835_; lean_object* v_upper_836_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___y_857_; uint8_t v___x_859_; 
v___x_854_ = lean_nat_add(v_idx_830_, v_fst_799_);
lean_dec(v_fst_799_);
v___x_855_ = lean_byte_array_size(v_array_829_);
v___x_859_ = lean_nat_dec_le(v_idx_830_, v___x_796_);
if (v___x_859_ == 0)
{
v___y_857_ = v_idx_830_;
goto v___jp_856_;
}
else
{
lean_dec(v_idx_830_);
v___y_857_ = v___x_796_;
goto v___jp_856_;
}
v___jp_834_:
{
lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_837_ = l_ByteArray_toByteSlice(v_array_829_, v_lower_835_, v_upper_836_);
v___x_838_ = l_ByteSlice_size(v___x_837_);
lean_dec_ref(v___x_837_);
v___x_839_ = lean_nat_dec_lt(v___x_796_, v___x_838_);
lean_dec(v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
lean_del_object(v___x_832_);
lean_del_object(v___x_806_);
v___x_840_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_796_, v___x_796_, v_fst_803_);
return v___x_840_;
}
else
{
lean_object* v_array_841_; lean_object* v_idx_842_; lean_object* v___x_843_; uint8_t v___x_844_; 
v_array_841_ = lean_ctor_get(v_fst_803_, 0);
v_idx_842_ = lean_ctor_get(v_fst_803_, 1);
v___x_843_ = lean_byte_array_size(v_array_841_);
v___x_844_ = lean_nat_dec_lt(v_idx_842_, v___x_843_);
if (v___x_844_ == 0)
{
lean_object* v___x_846_; 
lean_del_object(v___x_806_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 1, v___x_796_);
lean_ctor_set(v___x_832_, 0, v_fst_803_);
v___x_846_ = v___x_832_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v_fst_803_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v___x_796_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
else
{
uint8_t v___x_848_; uint8_t v___x_849_; uint8_t v___x_850_; 
lean_del_object(v___x_832_);
v___x_848_ = lean_byte_array_fget(v_array_841_, v_idx_842_);
v___x_849_ = 48;
v___x_850_ = lean_uint8_dec_le(v___x_849_, v___x_848_);
if (v___x_850_ == 0)
{
v___y_822_ = v___x_848_;
goto v___jp_821_;
}
else
{
uint8_t v___x_851_; uint8_t v___x_852_; 
v___x_851_ = 57;
v___x_852_ = lean_uint8_dec_le(v___x_848_, v___x_851_);
if (v___x_852_ == 0)
{
v___y_822_ = v___x_848_;
goto v___jp_821_;
}
else
{
lean_object* v___x_853_; 
lean_del_object(v___x_806_);
v___x_853_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_796_, v___x_796_, v_fst_803_);
return v___x_853_;
}
}
}
}
}
v___jp_856_:
{
uint8_t v___x_858_; 
v___x_858_ = lean_nat_dec_le(v___x_854_, v___x_855_);
if (v___x_858_ == 0)
{
lean_dec(v___x_854_);
v_lower_835_ = v___y_857_;
v_upper_836_ = v___x_855_;
goto v___jp_834_;
}
else
{
v_lower_835_ = v___y_857_;
v_upper_836_ = v___x_854_;
goto v___jp_834_;
}
}
}
}
else
{
lean_object* v___x_861_; lean_object* v___x_863_; 
lean_del_object(v___x_806_);
lean_dec(v_fst_799_);
lean_dec_ref(v_a_794_);
v___x_861_ = lean_box(0);
if (v_isShared_802_ == 0)
{
lean_ctor_set_tag(v___x_801_, 1);
lean_ctor_set(v___x_801_, 1, v___x_861_);
lean_ctor_set(v___x_801_, 0, v_fst_803_);
v___x_863_ = v___x_801_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_fst_803_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
v___jp_808_:
{
uint8_t v___x_810_; uint8_t v___x_811_; 
v___x_810_ = 65;
v___x_811_ = lean_uint8_dec_le(v___x_810_, v___y_809_);
if (v___x_811_ == 0)
{
lean_object* v___x_813_; 
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v___x_796_);
v___x_813_ = v___x_806_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_fst_803_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v___x_796_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
else
{
uint8_t v___x_815_; uint8_t v___x_816_; 
v___x_815_ = 70;
v___x_816_ = lean_uint8_dec_le(v___y_809_, v___x_815_);
if (v___x_816_ == 0)
{
lean_object* v___x_818_; 
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v___x_796_);
v___x_818_ = v___x_806_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_fst_803_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v___x_796_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
return v___x_818_;
}
}
else
{
lean_object* v___x_820_; 
lean_del_object(v___x_806_);
v___x_820_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_796_, v___x_796_, v_fst_803_);
return v___x_820_;
}
}
}
v___jp_821_:
{
uint8_t v___x_823_; uint8_t v___x_824_; 
v___x_823_ = 97;
v___x_824_ = lean_uint8_dec_le(v___x_823_, v___y_822_);
if (v___x_824_ == 0)
{
v___y_809_ = v___y_822_;
goto v___jp_808_;
}
else
{
uint8_t v___x_825_; uint8_t v___x_826_; 
v___x_825_ = 102;
v___x_826_ = lean_uint8_dec_le(v___y_822_, v___x_825_);
if (v___x_826_ == 0)
{
v___y_809_ = v___y_822_;
goto v___jp_808_;
}
else
{
lean_object* v___x_827_; 
lean_del_object(v___x_806_);
v___x_827_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex_go(v___x_796_, v___x_796_, v_fst_803_);
return v___x_827_;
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
lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_868_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__0));
v___x_869_ = lean_string_to_utf8(v___x_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(lean_object* v_a_876_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__1);
v___x_878_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_877_, v_a_876_);
if (lean_obj_tag(v___x_878_) == 0)
{
lean_object* v_pos_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_940_; 
v_pos_879_ = lean_ctor_get(v___x_878_, 0);
v_isSharedCheck_940_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_940_ == 0)
{
lean_object* v_unused_941_; 
v_unused_941_ = lean_ctor_get(v___x_878_, 1);
lean_dec(v_unused_941_);
v___x_881_ = v___x_878_;
v_isShared_882_ = v_isSharedCheck_940_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_pos_879_);
lean_dec(v___x_878_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_940_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v_array_888_; lean_object* v_idx_889_; lean_object* v___x_890_; uint8_t v___x_891_; 
v_array_888_ = lean_ctor_get(v_pos_879_, 0);
v_idx_889_ = lean_ctor_get(v_pos_879_, 1);
v___x_890_ = lean_byte_array_size(v_array_888_);
v___x_891_ = lean_nat_dec_lt(v_idx_889_, v___x_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; lean_object* v___x_893_; 
lean_del_object(v___x_881_);
v___x_892_ = lean_box(0);
v___x_893_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_893_, 0, v_pos_879_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
return v___x_893_;
}
else
{
uint8_t v_c_894_; uint8_t v___x_895_; uint8_t v___x_896_; 
v_c_894_ = lean_byte_array_fget(v_array_888_, v_idx_889_);
v___x_895_ = 48;
v___x_896_ = lean_uint8_dec_le(v___x_895_, v_c_894_);
if (v___x_896_ == 0)
{
goto v___jp_883_;
}
else
{
uint8_t v___x_897_; uint8_t v___x_898_; 
v___x_897_ = 57;
v___x_898_ = lean_uint8_dec_le(v_c_894_, v___x_897_);
if (v___x_898_ == 0)
{
goto v___jp_883_;
}
else
{
lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_937_; 
lean_inc(v_idx_889_);
lean_inc_ref(v_array_888_);
lean_del_object(v___x_881_);
v_isSharedCheck_937_ = !lean_is_exclusive(v_pos_879_);
if (v_isSharedCheck_937_ == 0)
{
lean_object* v_unused_938_; lean_object* v_unused_939_; 
v_unused_938_ = lean_ctor_get(v_pos_879_, 1);
lean_dec(v_unused_938_);
v_unused_939_ = lean_ctor_get(v_pos_879_, 0);
lean_dec(v_unused_939_);
v___x_900_ = v_pos_879_;
v_isShared_901_ = v_isSharedCheck_937_;
goto v_resetjp_899_;
}
else
{
lean_dec(v_pos_879_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_937_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v_it_x27_905_; 
v___x_902_ = lean_unsigned_to_nat(1u);
v___x_903_ = lean_nat_add(v_idx_889_, v___x_902_);
lean_dec(v_idx_889_);
lean_inc(v___x_903_);
lean_inc_ref(v_array_888_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v___x_903_);
v_it_x27_905_ = v___x_900_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_array_888_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v___x_903_);
v_it_x27_905_ = v_reuseFailAlloc_936_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
uint8_t v___x_906_; 
v___x_906_ = lean_nat_dec_lt(v___x_903_, v___x_890_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; 
lean_dec(v___x_903_);
lean_dec_ref(v_array_888_);
v___x_907_ = lean_box(0);
v___x_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_908_, 0, v_it_x27_905_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
return v___x_908_;
}
else
{
uint8_t v___x_909_; uint8_t v_got_910_; uint8_t v___x_911_; 
v___x_909_ = 46;
v_got_910_ = lean_byte_array_fget(v_array_888_, v___x_903_);
v___x_911_ = lean_uint8_dec_eq(v_got_910_, v___x_909_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; 
lean_dec(v___x_903_);
lean_dec_ref(v_array_888_);
v___x_912_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__5));
v___x_913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_913_, 0, v_it_x27_905_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
return v___x_913_;
}
else
{
lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_919_; 
lean_dec_ref(v_it_x27_905_);
v___x_914_ = lean_nat_add(v___x_903_, v___x_902_);
lean_dec(v___x_903_);
lean_inc(v___x_914_);
lean_inc_ref(v_array_888_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_array_888_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_919_ = lean_nat_dec_lt(v___x_914_, v___x_890_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec(v___x_914_);
lean_dec_ref(v_array_888_);
v___x_920_ = lean_box(0);
v___x_921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_915_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
return v___x_921_;
}
else
{
uint8_t v_c_922_; uint8_t v___x_923_; 
v_c_922_ = lean_byte_array_fget(v_array_888_, v___x_914_);
v___x_923_ = lean_uint8_dec_le(v___x_895_, v_c_922_);
if (v___x_923_ == 0)
{
lean_dec(v___x_914_);
lean_dec_ref(v_array_888_);
goto v___jp_916_;
}
else
{
uint8_t v___x_924_; 
v___x_924_ = lean_uint8_dec_le(v_c_922_, v___x_897_);
if (v___x_924_ == 0)
{
lean_dec(v___x_914_);
lean_dec_ref(v_array_888_);
goto v___jp_916_;
}
else
{
lean_object* v___x_925_; uint32_t v___x_926_; lean_object* v___x_927_; lean_object* v_it_x27_928_; uint32_t v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
lean_dec_ref_known(v___x_915_, 2);
v___x_925_ = lean_unsigned_to_nat(48u);
v___x_926_ = lean_uint8_to_uint32(v_c_894_);
v___x_927_ = lean_nat_add(v___x_914_, v___x_902_);
lean_dec(v___x_914_);
v_it_x27_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_928_, 0, v_array_888_);
lean_ctor_set(v_it_x27_928_, 1, v___x_927_);
v___x_929_ = lean_uint8_to_uint32(v_c_922_);
v___x_930_ = lean_uint32_to_nat(v___x_926_);
v___x_931_ = lean_nat_sub(v___x_930_, v___x_925_);
lean_dec(v___x_930_);
v___x_932_ = lean_uint32_to_nat(v___x_929_);
v___x_933_ = lean_nat_sub(v___x_932_, v___x_925_);
lean_dec(v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_931_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v_it_x27_928_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
return v___x_935_;
}
}
}
v___jp_916_:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_915_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
return v___x_918_;
}
}
}
}
}
}
}
}
v___jp_883_:
{
lean_object* v___x_884_; lean_object* v___x_886_; 
v___x_884_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
if (v_isShared_882_ == 0)
{
lean_ctor_set_tag(v___x_881_, 1);
lean_ctor_set(v___x_881_, 1, v___x_884_);
v___x_886_ = v___x_881_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_pos_879_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v___x_884_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_pos_942_; lean_object* v_err_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_950_; 
v_pos_942_ = lean_ctor_get(v___x_878_, 0);
v_err_943_ = lean_ctor_get(v___x_878_, 1);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_950_ == 0)
{
v___x_945_ = v___x_878_;
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_err_943_);
lean_inc(v_pos_942_);
lean_dec(v___x_878_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_948_; 
if (v_isShared_946_ == 0)
{
v___x_948_ = v___x_945_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_pos_942_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v_err_943_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersion(lean_object* v_a_951_){
_start:
{
lean_object* v___x_952_; 
v___x_952_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_951_);
if (lean_obj_tag(v___x_952_) == 0)
{
lean_object* v_res_953_; lean_object* v_pos_954_; lean_object* v_fst_955_; lean_object* v_snd_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v_res_953_ = lean_ctor_get(v___x_952_, 1);
lean_inc(v_res_953_);
v_pos_954_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_pos_954_);
lean_dec_ref_known(v___x_952_, 2);
v_fst_955_ = lean_ctor_get(v_res_953_, 0);
lean_inc(v_fst_955_);
v_snd_956_ = lean_ctor_get(v_res_953_, 1);
lean_inc(v_snd_956_);
lean_dec(v_res_953_);
v___x_957_ = l_Std_Http_Version_ofNumber_x3f(v_fst_955_, v_snd_956_);
lean_dec(v_snd_956_);
lean_dec(v_fst_955_);
v___x_958_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v___x_957_, v_pos_954_);
lean_dec(v___x_957_);
return v___x_958_;
}
else
{
lean_object* v_pos_959_; lean_object* v_err_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_967_; 
v_pos_959_ = lean_ctor_get(v___x_952_, 0);
v_err_960_ = lean_ctor_get(v___x_952_, 1);
v_isSharedCheck_967_ = !lean_is_exclusive(v___x_952_);
if (v_isSharedCheck_967_ == 0)
{
v___x_962_ = v___x_952_;
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_err_960_);
lean_inc(v_pos_959_);
lean_dec(v___x_952_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_pos_959_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v_err_960_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_maxMethodLength(void){
_start:
{
lean_object* v___x_968_; 
v___x_968_ = lean_unsigned_to_nat(64u);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(lean_object* v_as_1009_, size_t v_i_1010_, size_t v_stop_1011_, lean_object* v_b_1012_){
_start:
{
lean_object* v___y_1014_; uint8_t v___x_1018_; 
v___x_1018_ = lean_usize_dec_eq(v_i_1010_, v_stop_1011_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; lean_object* v___y_1021_; uint8_t v___x_1032_; 
v___x_1019_ = lean_array_uget_borrowed(v_as_1009_, v_i_1010_);
v___x_1032_ = lean_unbox(v___x_1019_);
switch(v___x_1032_)
{
case 0:
{
lean_object* v___x_1033_; 
v___x_1033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__0));
v___y_1021_ = v___x_1033_;
goto v___jp_1020_;
}
case 1:
{
lean_object* v___x_1034_; 
v___x_1034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__1));
v___y_1021_ = v___x_1034_;
goto v___jp_1020_;
}
case 2:
{
lean_object* v___x_1035_; 
v___x_1035_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__2));
v___y_1021_ = v___x_1035_;
goto v___jp_1020_;
}
case 3:
{
lean_object* v___x_1036_; 
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__3));
v___y_1021_ = v___x_1036_;
goto v___jp_1020_;
}
case 4:
{
lean_object* v___x_1037_; 
v___x_1037_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__4));
v___y_1021_ = v___x_1037_;
goto v___jp_1020_;
}
case 5:
{
lean_object* v___x_1038_; 
v___x_1038_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__5));
v___y_1021_ = v___x_1038_;
goto v___jp_1020_;
}
case 6:
{
lean_object* v___x_1039_; 
v___x_1039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__6));
v___y_1021_ = v___x_1039_;
goto v___jp_1020_;
}
case 7:
{
lean_object* v___x_1040_; 
v___x_1040_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__7));
v___y_1021_ = v___x_1040_;
goto v___jp_1020_;
}
case 8:
{
lean_object* v___x_1041_; 
v___x_1041_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__8));
v___y_1021_ = v___x_1041_;
goto v___jp_1020_;
}
case 9:
{
lean_object* v___x_1042_; 
v___x_1042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__9));
v___y_1021_ = v___x_1042_;
goto v___jp_1020_;
}
case 10:
{
lean_object* v___x_1043_; 
v___x_1043_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__10));
v___y_1021_ = v___x_1043_;
goto v___jp_1020_;
}
case 11:
{
lean_object* v___x_1044_; 
v___x_1044_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__11));
v___y_1021_ = v___x_1044_;
goto v___jp_1020_;
}
case 12:
{
lean_object* v___x_1045_; 
v___x_1045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__12));
v___y_1021_ = v___x_1045_;
goto v___jp_1020_;
}
case 13:
{
lean_object* v___x_1046_; 
v___x_1046_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__13));
v___y_1021_ = v___x_1046_;
goto v___jp_1020_;
}
case 14:
{
lean_object* v___x_1047_; 
v___x_1047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__14));
v___y_1021_ = v___x_1047_;
goto v___jp_1020_;
}
case 15:
{
lean_object* v___x_1048_; 
v___x_1048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__15));
v___y_1021_ = v___x_1048_;
goto v___jp_1020_;
}
case 16:
{
lean_object* v___x_1049_; 
v___x_1049_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__16));
v___y_1021_ = v___x_1049_;
goto v___jp_1020_;
}
case 17:
{
lean_object* v___x_1050_; 
v___x_1050_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__17));
v___y_1021_ = v___x_1050_;
goto v___jp_1020_;
}
case 18:
{
lean_object* v___x_1051_; 
v___x_1051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__18));
v___y_1021_ = v___x_1051_;
goto v___jp_1020_;
}
case 19:
{
lean_object* v___x_1052_; 
v___x_1052_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__19));
v___y_1021_ = v___x_1052_;
goto v___jp_1020_;
}
case 20:
{
lean_object* v___x_1053_; 
v___x_1053_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__20));
v___y_1021_ = v___x_1053_;
goto v___jp_1020_;
}
case 21:
{
lean_object* v___x_1054_; 
v___x_1054_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__21));
v___y_1021_ = v___x_1054_;
goto v___jp_1020_;
}
case 22:
{
lean_object* v___x_1055_; 
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__22));
v___y_1021_ = v___x_1055_;
goto v___jp_1020_;
}
case 23:
{
lean_object* v___x_1056_; 
v___x_1056_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__23));
v___y_1021_ = v___x_1056_;
goto v___jp_1020_;
}
case 24:
{
lean_object* v___x_1057_; 
v___x_1057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__24));
v___y_1021_ = v___x_1057_;
goto v___jp_1020_;
}
case 25:
{
lean_object* v___x_1058_; 
v___x_1058_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__25));
v___y_1021_ = v___x_1058_;
goto v___jp_1020_;
}
case 26:
{
lean_object* v___x_1059_; 
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__26));
v___y_1021_ = v___x_1059_;
goto v___jp_1020_;
}
case 27:
{
lean_object* v___x_1060_; 
v___x_1060_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__27));
v___y_1021_ = v___x_1060_;
goto v___jp_1020_;
}
case 28:
{
lean_object* v___x_1061_; 
v___x_1061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__28));
v___y_1021_ = v___x_1061_;
goto v___jp_1020_;
}
case 29:
{
lean_object* v___x_1062_; 
v___x_1062_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__29));
v___y_1021_ = v___x_1062_;
goto v___jp_1020_;
}
case 30:
{
lean_object* v___x_1063_; 
v___x_1063_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__30));
v___y_1021_ = v___x_1063_;
goto v___jp_1020_;
}
case 31:
{
lean_object* v___x_1064_; 
v___x_1064_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__31));
v___y_1021_ = v___x_1064_;
goto v___jp_1020_;
}
case 32:
{
lean_object* v___x_1065_; 
v___x_1065_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__32));
v___y_1021_ = v___x_1065_;
goto v___jp_1020_;
}
case 33:
{
lean_object* v___x_1066_; 
v___x_1066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__33));
v___y_1021_ = v___x_1066_;
goto v___jp_1020_;
}
case 34:
{
lean_object* v___x_1067_; 
v___x_1067_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__34));
v___y_1021_ = v___x_1067_;
goto v___jp_1020_;
}
case 35:
{
lean_object* v___x_1068_; 
v___x_1068_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__35));
v___y_1021_ = v___x_1068_;
goto v___jp_1020_;
}
case 36:
{
lean_object* v___x_1069_; 
v___x_1069_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__36));
v___y_1021_ = v___x_1069_;
goto v___jp_1020_;
}
case 37:
{
lean_object* v___x_1070_; 
v___x_1070_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__37));
v___y_1021_ = v___x_1070_;
goto v___jp_1020_;
}
case 38:
{
lean_object* v___x_1071_; 
v___x_1071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__38));
v___y_1021_ = v___x_1071_;
goto v___jp_1020_;
}
default: 
{
lean_object* v___x_1072_; 
v___x_1072_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___closed__39));
v___y_1021_ = v___x_1072_;
goto v___jp_1020_;
}
}
v___jp_1020_:
{
lean_object* v_name_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; 
lean_inc_ref(v___y_1021_);
v_name_1022_ = lean_string_to_utf8(v___y_1021_);
v___x_1023_ = lean_byte_array_size(v_name_1022_);
v___x_1024_ = lean_array_get_size(v_b_1012_);
v___x_1025_ = lean_nat_dec_lt(v___x_1023_, v___x_1024_);
if (v___x_1025_ == 0)
{
lean_dec_ref(v_name_1022_);
v___y_1014_ = v_b_1012_;
goto v___jp_1013_;
}
else
{
lean_object* v_v_1026_; lean_object* v___x_1027_; lean_object* v_xs_x27_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v_v_1026_ = lean_array_fget(v_b_1012_, v___x_1023_);
v___x_1027_ = lean_box(0);
v_xs_x27_1028_ = lean_array_fset(v_b_1012_, v___x_1023_, v___x_1027_);
lean_inc(v___x_1019_);
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v_name_1022_);
lean_ctor_set(v___x_1029_, 1, v___x_1019_);
v___x_1030_ = lean_array_push(v_v_1026_, v___x_1029_);
v___x_1031_ = lean_array_fset(v_xs_x27_1028_, v___x_1023_, v___x_1030_);
v___y_1014_ = v___x_1031_;
goto v___jp_1013_;
}
}
}
else
{
return v_b_1012_;
}
v___jp_1013_:
{
size_t v___x_1015_; size_t v___x_1016_; 
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_add(v_i_1010_, v___x_1015_);
v_i_1010_ = v___x_1016_;
v_b_1012_ = v___y_1014_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0___boxed(lean_object* v_as_1073_, lean_object* v_i_1074_, lean_object* v_stop_1075_, lean_object* v_b_1076_){
_start:
{
size_t v_i_boxed_1077_; size_t v_stop_boxed_1078_; lean_object* v_res_1079_; 
v_i_boxed_1077_ = lean_unbox_usize(v_i_1074_);
lean_dec(v_i_1074_);
v_stop_boxed_1078_ = lean_unbox_usize(v_stop_1075_);
lean_dec(v_stop_1075_);
v_res_1079_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v_as_1073_, v_i_boxed_1077_, v_stop_boxed_1078_, v_b_1076_);
lean_dec_ref(v_as_1073_);
return v_res_1079_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__0));
v___x_1083_ = lean_unsigned_to_nat(64u);
v___x_1084_ = lean_mk_array(v___x_1083_, v___x_1082_);
return v___x_1084_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = l_Std_Http_Method_all;
v___x_1086_ = lean_array_get_size(v___x_1085_);
return v___x_1086_;
}
}
static uint8_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3(void){
_start:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1087_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1088_ = lean_unsigned_to_nat(0u);
v___x_1089_ = lean_nat_dec_lt(v___x_1088_, v___x_1087_);
return v___x_1089_;
}
}
static size_t _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4(void){
_start:
{
lean_object* v___x_1090_; size_t v___x_1091_; 
v___x_1090_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__2);
v___x_1091_ = lean_usize_of_nat(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5(void){
_start:
{
lean_object* v___x_1092_; size_t v___x_1093_; size_t v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1092_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1093_ = lean_usize_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__4);
v___x_1094_ = ((size_t)0ULL);
v___x_1095_ = l_Std_Http_Method_all;
v___x_1096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength_spec__0(v___x_1095_, v___x_1094_, v___x_1093_, v___x_1092_);
return v___x_1096_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength(void){
_start:
{
lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1097_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__1);
v___x_1098_ = lean_uint8_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__3);
if (v___x_1098_ == 0)
{
return v___x_1097_;
}
else
{
lean_object* v___x_1099_; 
v___x_1099_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength___closed__5);
return v___x_1099_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
if (lean_obj_tag(v_x_1100_) == 0)
{
if (lean_obj_tag(v_x_1101_) == 0)
{
uint8_t v___x_1102_; 
v___x_1102_ = 1;
return v___x_1102_;
}
else
{
uint8_t v___x_1103_; 
v___x_1103_ = 0;
return v___x_1103_;
}
}
else
{
if (lean_obj_tag(v_x_1101_) == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = 0;
return v___x_1104_;
}
else
{
lean_object* v_val_1105_; lean_object* v_val_1106_; uint8_t v___x_1107_; uint8_t v___x_1108_; uint8_t v___x_1109_; 
v_val_1105_ = lean_ctor_get(v_x_1100_, 0);
v_val_1106_ = lean_ctor_get(v_x_1101_, 0);
v___x_1107_ = lean_unbox(v_val_1105_);
v___x_1108_ = lean_unbox(v_val_1106_);
v___x_1109_ = lean_uint8_dec_eq(v___x_1107_, v___x_1108_);
return v___x_1109_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0___boxed(lean_object* v_x_1110_, lean_object* v_x_1111_){
_start:
{
uint8_t v_res_1112_; lean_object* v_r_1113_; 
v_res_1112_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v_x_1110_, v_x_1111_);
lean_dec(v_x_1111_);
lean_dec(v_x_1110_);
v_r_1113_ = lean_box(v_res_1112_);
return v_r_1113_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(lean_object* v_a_1114_, lean_object* v_start_1115_, lean_object* v_name_1116_, lean_object* v_i_1117_){
_start:
{
lean_object* v___y_1119_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1127_ = lean_byte_array_size(v_name_1116_);
v___x_1128_ = lean_nat_dec_lt(v_i_1117_, v___x_1127_);
if (v___x_1128_ == 0)
{
uint8_t v___x_1129_; 
lean_dec(v_i_1117_);
v___x_1129_ = 1;
return v___x_1129_;
}
else
{
lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1130_ = lean_nat_add(v_start_1115_, v_i_1117_);
v___x_1131_ = lean_byte_array_size(v_a_1114_);
v___x_1132_ = lean_nat_dec_lt(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; 
lean_dec(v___x_1130_);
v___x_1133_ = lean_box(0);
v___y_1119_ = v___x_1133_;
goto v___jp_1118_;
}
else
{
uint8_t v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1134_ = lean_byte_array_fget(v_a_1114_, v___x_1130_);
lean_dec(v___x_1130_);
v___x_1135_ = lean_box(v___x_1134_);
v___x_1136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
v___y_1119_ = v___x_1136_;
goto v___jp_1118_;
}
}
v___jp_1118_:
{
uint8_t v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1120_ = lean_byte_array_fget(v_name_1116_, v_i_1117_);
v___x_1121_ = lean_box(v___x_1120_);
v___x_1122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
v___x_1123_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_1119_, v___x_1122_);
lean_dec_ref_known(v___x_1122_, 1);
lean_dec(v___y_1119_);
if (v___x_1123_ == 0)
{
lean_dec(v_i_1117_);
return v___x_1123_;
}
else
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_unsigned_to_nat(1u);
v___x_1125_ = lean_nat_add(v_i_1117_, v___x_1124_);
lean_dec(v_i_1117_);
v_i_1117_ = v___x_1125_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt___boxed(lean_object* v_a_1137_, lean_object* v_start_1138_, lean_object* v_name_1139_, lean_object* v_i_1140_){
_start:
{
uint8_t v_res_1141_; lean_object* v_r_1142_; 
v_res_1141_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1137_, v_start_1138_, v_name_1139_, v_i_1140_);
lean_dec_ref(v_name_1139_);
lean_dec(v_start_1138_);
lean_dec_ref(v_a_1137_);
v_r_1142_ = lean_box(v_res_1141_);
return v_r_1142_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(lean_object* v_a_1143_, lean_object* v_start_1144_, lean_object* v___x_1145_, lean_object* v___x_1146_, lean_object* v_a_1147_, lean_object* v_x_1148_, lean_object* v___y_1149_){
_start:
{
lean_object* v_fst_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; 
v_fst_1150_ = lean_ctor_get(v_a_1147_, 0);
v___x_1151_ = lean_unsigned_to_nat(0u);
v___x_1152_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1143_, v_start_1144_, v_fst_1150_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; 
lean_dec_ref(v_a_1147_);
v___x_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1145_);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_dec_ref(v___x_1145_);
v___x_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_a_1147_);
v___x_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
v___x_1156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v___x_1146_);
v___x_1157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed(lean_object* v_a_1158_, lean_object* v_start_1159_, lean_object* v___x_1160_, lean_object* v___x_1161_, lean_object* v_a_1162_, lean_object* v_x_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_res_1165_; 
v_res_1165_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0(v_a_1158_, v_start_1159_, v___x_1160_, v___x_1161_, v_a_1162_, v_x_1163_, v___y_1164_);
lean_dec_ref(v___y_1164_);
lean_dec(v_start_1159_);
lean_dec_ref(v_a_1158_);
return v_res_1165_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0(void){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1167_ = lean_array_get_size(v___x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(lean_object* v_a_1190_, lean_object* v_start_1191_, lean_object* v_n_1192_){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1193_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1194_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1195_ = lean_nat_dec_lt(v_n_1192_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; 
lean_dec(v_start_1191_);
lean_dec_ref(v_a_1190_);
v___x_1196_ = lean_box(0);
return v___x_1196_;
}
else
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___f_1202_; size_t v_sz_1203_; size_t v___x_1204_; lean_object* v___x_1205_; lean_object* v_fst_1206_; 
v___x_1197_ = lean_array_fget_borrowed(v___x_1193_, v_n_1192_);
v___x_1198_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__10));
v___x_1199_ = lean_box(0);
v___x_1200_ = lean_box(0);
v___x_1201_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___f_1202_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___lam__0___boxed), 7, 4);
lean_closure_set(v___f_1202_, 0, v_a_1190_);
lean_closure_set(v___f_1202_, 1, v_start_1191_);
lean_closure_set(v___f_1202_, 2, v___x_1201_);
lean_closure_set(v___f_1202_, 3, v___x_1200_);
v_sz_1203_ = lean_array_size(v___x_1197_);
v___x_1204_ = ((size_t)0ULL);
lean_inc(v___x_1197_);
v___x_1205_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1198_, v___x_1197_, v___f_1202_, v_sz_1203_, v___x_1204_, v___x_1201_);
v_fst_1206_ = lean_ctor_get(v___x_1205_, 0);
lean_inc(v_fst_1206_);
lean_dec(v___x_1205_);
if (lean_obj_tag(v_fst_1206_) == 0)
{
return v___x_1199_;
}
else
{
lean_object* v_val_1207_; 
v_val_1207_ = lean_ctor_get(v_fst_1206_, 0);
lean_inc(v_val_1207_);
lean_dec_ref_known(v_fst_1206_, 1);
if (lean_obj_tag(v_val_1207_) == 0)
{
return v___x_1199_;
}
else
{
lean_object* v_val_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1216_; 
v_val_1208_ = lean_ctor_get(v_val_1207_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v_val_1207_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1210_ = v_val_1207_;
v_isShared_1211_ = v_isSharedCheck_1216_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_val_1208_);
lean_dec(v_val_1207_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1216_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v_snd_1212_; lean_object* v___x_1214_; 
v_snd_1212_ = lean_ctor_get(v_val_1208_, 1);
lean_inc(v_snd_1212_);
lean_dec(v_val_1208_);
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 0, v_snd_1212_);
v___x_1214_ = v___x_1210_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_snd_1212_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___boxed(lean_object* v_a_1217_, lean_object* v_start_1218_, lean_object* v_n_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f(v_a_1217_, v_start_1218_, v_n_1219_);
lean_dec(v_n_1219_);
return v_res_1220_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(lean_object* v_a_1221_, size_t v_i_1222_, size_t v_stop_1223_){
_start:
{
uint8_t v___x_1228_; 
v___x_1228_ = lean_usize_dec_lt(v_i_1222_, v_stop_1223_);
if (v___x_1228_ == 0)
{
return v_i_1222_;
}
else
{
uint8_t v___x_1229_; uint32_t v___x_1230_; uint32_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1229_ = lean_byte_array_uget(v_a_1221_, v_i_1222_);
v___x_1230_ = lean_uint8_to_uint32(v___x_1229_);
v___x_1241_ = 33;
v___x_1242_ = lean_uint32_dec_eq(v___x_1230_, v___x_1241_);
if (v___x_1242_ == 0)
{
uint32_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = 35;
v___x_1244_ = lean_uint32_dec_eq(v___x_1230_, v___x_1243_);
if (v___x_1244_ == 0)
{
uint32_t v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = 36;
v___x_1246_ = lean_uint32_dec_eq(v___x_1230_, v___x_1245_);
if (v___x_1246_ == 0)
{
uint32_t v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = 37;
v___x_1248_ = lean_uint32_dec_eq(v___x_1230_, v___x_1247_);
if (v___x_1248_ == 0)
{
uint32_t v___x_1249_; uint8_t v___x_1250_; 
v___x_1249_ = 38;
v___x_1250_ = lean_uint32_dec_eq(v___x_1230_, v___x_1249_);
if (v___x_1250_ == 0)
{
uint32_t v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = 39;
v___x_1252_ = lean_uint32_dec_eq(v___x_1230_, v___x_1251_);
if (v___x_1252_ == 0)
{
uint32_t v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = 42;
v___x_1254_ = lean_uint32_dec_eq(v___x_1230_, v___x_1253_);
if (v___x_1254_ == 0)
{
uint32_t v___x_1255_; uint8_t v___x_1256_; 
v___x_1255_ = 43;
v___x_1256_ = lean_uint32_dec_eq(v___x_1230_, v___x_1255_);
if (v___x_1256_ == 0)
{
uint32_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = 45;
v___x_1258_ = lean_uint32_dec_eq(v___x_1230_, v___x_1257_);
if (v___x_1258_ == 0)
{
uint32_t v___x_1259_; uint8_t v___x_1260_; 
v___x_1259_ = 46;
v___x_1260_ = lean_uint32_dec_eq(v___x_1230_, v___x_1259_);
if (v___x_1260_ == 0)
{
uint32_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1261_ = 94;
v___x_1262_ = lean_uint32_dec_eq(v___x_1230_, v___x_1261_);
if (v___x_1262_ == 0)
{
uint32_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = 95;
v___x_1264_ = lean_uint32_dec_eq(v___x_1230_, v___x_1263_);
if (v___x_1264_ == 0)
{
uint32_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = 96;
v___x_1266_ = lean_uint32_dec_eq(v___x_1230_, v___x_1265_);
if (v___x_1266_ == 0)
{
uint32_t v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = 124;
v___x_1268_ = lean_uint32_dec_eq(v___x_1230_, v___x_1267_);
if (v___x_1268_ == 0)
{
uint32_t v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = 126;
v___x_1270_ = lean_uint32_dec_eq(v___x_1230_, v___x_1269_);
if (v___x_1270_ == 0)
{
uint32_t v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = 48;
v___x_1272_ = lean_uint32_dec_le(v___x_1271_, v___x_1230_);
if (v___x_1272_ == 0)
{
goto v___jp_1236_;
}
else
{
uint32_t v___x_1273_; uint8_t v___x_1274_; 
v___x_1273_ = 57;
v___x_1274_ = lean_uint32_dec_le(v___x_1230_, v___x_1273_);
if (v___x_1274_ == 0)
{
goto v___jp_1236_;
}
else
{
goto v___jp_1224_;
}
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
}
else
{
goto v___jp_1224_;
}
v___jp_1231_:
{
uint32_t v___x_1232_; uint8_t v___x_1233_; 
v___x_1232_ = 97;
v___x_1233_ = lean_uint32_dec_le(v___x_1232_, v___x_1230_);
if (v___x_1233_ == 0)
{
return v_i_1222_;
}
else
{
uint32_t v___x_1234_; uint8_t v___x_1235_; 
v___x_1234_ = 122;
v___x_1235_ = lean_uint32_dec_le(v___x_1230_, v___x_1234_);
if (v___x_1235_ == 0)
{
return v_i_1222_;
}
else
{
goto v___jp_1224_;
}
}
}
v___jp_1236_:
{
uint32_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = 65;
v___x_1238_ = lean_uint32_dec_le(v___x_1237_, v___x_1230_);
if (v___x_1238_ == 0)
{
goto v___jp_1231_;
}
else
{
uint32_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 90;
v___x_1240_ = lean_uint32_dec_le(v___x_1230_, v___x_1239_);
if (v___x_1240_ == 0)
{
goto v___jp_1231_;
}
else
{
goto v___jp_1224_;
}
}
}
}
v___jp_1224_:
{
size_t v___x_1225_; size_t v___x_1226_; 
v___x_1225_ = ((size_t)1ULL);
v___x_1226_ = lean_usize_add(v_i_1222_, v___x_1225_);
v_i_1222_ = v___x_1226_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg___boxed(lean_object* v_a_1275_, lean_object* v_i_1276_, lean_object* v_stop_1277_){
_start:
{
size_t v_i_boxed_1278_; size_t v_stop_boxed_1279_; size_t v_res_1280_; lean_object* v_r_1281_; 
v_i_boxed_1278_ = lean_unbox_usize(v_i_1276_);
lean_dec(v_i_1276_);
v_stop_boxed_1279_ = lean_unbox_usize(v_stop_1277_);
lean_dec(v_stop_1277_);
v_res_1280_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1275_, v_i_boxed_1278_, v_stop_boxed_1279_);
lean_dec_ref(v_a_1275_);
v_r_1281_ = lean_box_usize(v_res_1280_);
return v_r_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(lean_object* v_limits_1288_, uint8_t v_long_1289_, lean_object* v_a_1290_){
_start:
{
lean_object* v_pos_1292_; lean_object* v___y_1296_; lean_object* v_array_1297_; lean_object* v_idx_1298_; 
if (v_long_1289_ == 0)
{
lean_object* v_array_1310_; lean_object* v_idx_1311_; 
v_array_1310_ = lean_ctor_get(v_a_1290_, 0);
lean_inc_ref(v_array_1310_);
v_idx_1311_ = lean_ctor_get(v_a_1290_, 1);
lean_inc(v_idx_1311_);
v___y_1296_ = v_a_1290_;
v_array_1297_ = v_array_1310_;
v_idx_1298_ = v_idx_1311_;
goto v___jp_1295_;
}
else
{
lean_object* v_maxStartLineLength_1312_; lean_object* v_array_1313_; lean_object* v_idx_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1414_; 
v_maxStartLineLength_1312_ = lean_ctor_get(v_limits_1288_, 5);
v_array_1313_ = lean_ctor_get(v_a_1290_, 0);
v_idx_1314_ = lean_ctor_get(v_a_1290_, 1);
v_isSharedCheck_1414_ = !lean_is_exclusive(v_a_1290_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1316_ = v_a_1290_;
v_isShared_1317_ = v_isSharedCheck_1414_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_idx_1314_);
lean_inc(v_array_1313_);
lean_dec(v_a_1290_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1414_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___y_1319_; lean_object* v___y_1320_; uint32_t v___y_1321_; lean_object* v___y_1327_; lean_object* v___y_1328_; uint32_t v___y_1329_; lean_object* v___y_1335_; lean_object* v___y_1336_; lean_object* v_lower_1337_; lean_object* v_upper_1338_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1387_; lean_object* v_stop_1394_; lean_object* v___y_1396_; lean_object* v___y_1404_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v_stop_1394_ = lean_nat_add(v_idx_1314_, v_maxStartLineLength_1312_);
v___x_1412_ = lean_byte_array_size(v_array_1313_);
v___x_1413_ = lean_nat_dec_le(v_stop_1394_, v___x_1412_);
if (v___x_1413_ == 0)
{
v___y_1404_ = v___x_1412_;
goto v___jp_1403_;
}
else
{
lean_inc(v_stop_1394_);
v___y_1404_ = v_stop_1394_;
goto v___jp_1403_;
}
v___jp_1318_:
{
uint32_t v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = 97;
v___x_1323_ = lean_uint32_dec_le(v___x_1322_, v___y_1321_);
if (v___x_1323_ == 0)
{
v___y_1296_ = v___y_1319_;
v_array_1297_ = v_array_1313_;
v_idx_1298_ = v___y_1320_;
goto v___jp_1295_;
}
else
{
uint32_t v___x_1324_; uint8_t v___x_1325_; 
v___x_1324_ = 122;
v___x_1325_ = lean_uint32_dec_le(v___y_1321_, v___x_1324_);
if (v___x_1325_ == 0)
{
v___y_1296_ = v___y_1319_;
v_array_1297_ = v_array_1313_;
v_idx_1298_ = v___y_1320_;
goto v___jp_1295_;
}
else
{
lean_dec(v___y_1320_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1319_;
goto v___jp_1291_;
}
}
}
v___jp_1326_:
{
uint32_t v___x_1330_; uint8_t v___x_1331_; 
v___x_1330_ = 65;
v___x_1331_ = lean_uint32_dec_le(v___x_1330_, v___y_1329_);
if (v___x_1331_ == 0)
{
v___y_1319_ = v___y_1327_;
v___y_1320_ = v___y_1328_;
v___y_1321_ = v___y_1329_;
goto v___jp_1318_;
}
else
{
uint32_t v___x_1332_; uint8_t v___x_1333_; 
v___x_1332_ = 90;
v___x_1333_ = lean_uint32_dec_le(v___y_1329_, v___x_1332_);
if (v___x_1333_ == 0)
{
v___y_1319_ = v___y_1327_;
v___y_1320_ = v___y_1328_;
v___y_1321_ = v___y_1329_;
goto v___jp_1318_;
}
else
{
lean_dec(v___y_1328_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1327_;
goto v___jp_1291_;
}
}
}
v___jp_1334_:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; 
lean_inc_ref(v_array_1313_);
v___x_1339_ = l_ByteArray_toByteSlice(v_array_1313_, v_lower_1337_, v_upper_1338_);
v___x_1340_ = l_ByteSlice_size(v___x_1339_);
lean_dec_ref(v___x_1339_);
v___x_1341_ = lean_nat_dec_eq(v___x_1340_, v_maxStartLineLength_1312_);
lean_dec(v___x_1340_);
if (v___x_1341_ == 0)
{
v___y_1296_ = v___y_1335_;
v_array_1297_ = v_array_1313_;
v_idx_1298_ = v___y_1336_;
goto v___jp_1295_;
}
else
{
lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = lean_byte_array_size(v_array_1313_);
v___x_1343_ = lean_nat_dec_lt(v___y_1336_, v___x_1342_);
if (v___x_1343_ == 0)
{
v___y_1296_ = v___y_1335_;
v_array_1297_ = v_array_1313_;
v_idx_1298_ = v___y_1336_;
goto v___jp_1295_;
}
else
{
uint8_t v___x_1344_; uint32_t v___x_1345_; uint32_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1344_ = lean_byte_array_fget(v_array_1313_, v___y_1336_);
v___x_1345_ = lean_uint8_to_uint32(v___x_1344_);
v___x_1346_ = 33;
v___x_1347_ = lean_uint32_dec_eq(v___x_1345_, v___x_1346_);
if (v___x_1347_ == 0)
{
uint32_t v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = 35;
v___x_1349_ = lean_uint32_dec_eq(v___x_1345_, v___x_1348_);
if (v___x_1349_ == 0)
{
uint32_t v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = 36;
v___x_1351_ = lean_uint32_dec_eq(v___x_1345_, v___x_1350_);
if (v___x_1351_ == 0)
{
uint32_t v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = 37;
v___x_1353_ = lean_uint32_dec_eq(v___x_1345_, v___x_1352_);
if (v___x_1353_ == 0)
{
uint32_t v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = 38;
v___x_1355_ = lean_uint32_dec_eq(v___x_1345_, v___x_1354_);
if (v___x_1355_ == 0)
{
uint32_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1356_ = 39;
v___x_1357_ = lean_uint32_dec_eq(v___x_1345_, v___x_1356_);
if (v___x_1357_ == 0)
{
uint32_t v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = 42;
v___x_1359_ = lean_uint32_dec_eq(v___x_1345_, v___x_1358_);
if (v___x_1359_ == 0)
{
uint32_t v___x_1360_; uint8_t v___x_1361_; 
v___x_1360_ = 43;
v___x_1361_ = lean_uint32_dec_eq(v___x_1345_, v___x_1360_);
if (v___x_1361_ == 0)
{
uint32_t v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = 45;
v___x_1363_ = lean_uint32_dec_eq(v___x_1345_, v___x_1362_);
if (v___x_1363_ == 0)
{
uint32_t v___x_1364_; uint8_t v___x_1365_; 
v___x_1364_ = 46;
v___x_1365_ = lean_uint32_dec_eq(v___x_1345_, v___x_1364_);
if (v___x_1365_ == 0)
{
uint32_t v___x_1366_; uint8_t v___x_1367_; 
v___x_1366_ = 94;
v___x_1367_ = lean_uint32_dec_eq(v___x_1345_, v___x_1366_);
if (v___x_1367_ == 0)
{
uint32_t v___x_1368_; uint8_t v___x_1369_; 
v___x_1368_ = 95;
v___x_1369_ = lean_uint32_dec_eq(v___x_1345_, v___x_1368_);
if (v___x_1369_ == 0)
{
uint32_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = 96;
v___x_1371_ = lean_uint32_dec_eq(v___x_1345_, v___x_1370_);
if (v___x_1371_ == 0)
{
uint32_t v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = 124;
v___x_1373_ = lean_uint32_dec_eq(v___x_1345_, v___x_1372_);
if (v___x_1373_ == 0)
{
uint32_t v___x_1374_; uint8_t v___x_1375_; 
v___x_1374_ = 126;
v___x_1375_ = lean_uint32_dec_eq(v___x_1345_, v___x_1374_);
if (v___x_1375_ == 0)
{
uint32_t v___x_1376_; uint8_t v___x_1377_; 
v___x_1376_ = 48;
v___x_1377_ = lean_uint32_dec_le(v___x_1376_, v___x_1345_);
if (v___x_1377_ == 0)
{
v___y_1327_ = v___y_1335_;
v___y_1328_ = v___y_1336_;
v___y_1329_ = v___x_1345_;
goto v___jp_1326_;
}
else
{
uint32_t v___x_1378_; uint8_t v___x_1379_; 
v___x_1378_ = 57;
v___x_1379_ = lean_uint32_dec_le(v___x_1345_, v___x_1378_);
if (v___x_1379_ == 0)
{
v___y_1327_ = v___y_1335_;
v___y_1328_ = v___y_1336_;
v___y_1329_ = v___x_1345_;
goto v___jp_1326_;
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
else
{
lean_dec(v___y_1336_);
lean_dec_ref(v_array_1313_);
v_pos_1292_ = v___y_1335_;
goto v___jp_1291_;
}
}
}
}
v___jp_1380_:
{
uint8_t v___x_1385_; 
v___x_1385_ = lean_nat_dec_le(v___y_1383_, v___y_1382_);
if (v___x_1385_ == 0)
{
v___y_1335_ = v___y_1381_;
v___y_1336_ = v___y_1383_;
v_lower_1337_ = v___y_1384_;
v_upper_1338_ = v___y_1382_;
goto v___jp_1334_;
}
else
{
lean_dec(v___y_1382_);
lean_inc(v___y_1383_);
v___y_1335_ = v___y_1381_;
v___y_1336_ = v___y_1383_;
v_lower_1337_ = v___y_1384_;
v_upper_1338_ = v___y_1383_;
goto v___jp_1334_;
}
}
v___jp_1386_:
{
lean_object* v___x_1389_; 
lean_inc(v___y_1387_);
lean_inc_ref(v_array_1313_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___y_1387_);
v___x_1389_ = v___x_1316_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_array_1313_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v___y_1387_);
v___x_1389_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1391_ = lean_byte_array_size(v_array_1313_);
v___x_1392_ = lean_nat_dec_le(v_idx_1314_, v___x_1390_);
if (v___x_1392_ == 0)
{
v___y_1381_ = v___x_1389_;
v___y_1382_ = v___x_1391_;
v___y_1383_ = v___y_1387_;
v___y_1384_ = v_idx_1314_;
goto v___jp_1380_;
}
else
{
lean_dec(v_idx_1314_);
v___y_1381_ = v___x_1389_;
v___y_1382_ = v___x_1391_;
v___y_1383_ = v___y_1387_;
v___y_1384_ = v___x_1390_;
goto v___jp_1380_;
}
}
}
v___jp_1395_:
{
lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1397_ = lean_byte_array_size(v_array_1313_);
v___x_1398_ = lean_nat_dec_le(v___x_1397_, v___y_1396_);
if (v___x_1398_ == 0)
{
lean_dec(v_stop_1394_);
v___y_1387_ = v___y_1396_;
goto v___jp_1386_;
}
else
{
uint8_t v___x_1399_; 
v___x_1399_ = lean_nat_dec_lt(v___y_1396_, v_stop_1394_);
lean_dec(v_stop_1394_);
if (v___x_1399_ == 0)
{
v___y_1387_ = v___y_1396_;
goto v___jp_1386_;
}
else
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
lean_del_object(v___x_1316_);
lean_dec(v_idx_1314_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v_array_1313_);
lean_ctor_set(v___x_1400_, 1, v___y_1396_);
v___x_1401_ = lean_box(0);
v___x_1402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1400_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
return v___x_1402_;
}
}
}
v___jp_1403_:
{
uint8_t v___x_1405_; 
v___x_1405_ = lean_nat_dec_le(v_idx_1314_, v___y_1404_);
if (v___x_1405_ == 0)
{
lean_dec(v___y_1404_);
lean_inc(v_idx_1314_);
v___y_1396_ = v_idx_1314_;
goto v___jp_1395_;
}
else
{
lean_object* v___x_1406_; uint8_t v___x_1407_; 
v___x_1406_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1407_ = lean_nat_dec_lt(v___y_1404_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_dec(v___y_1404_);
lean_inc(v_idx_1314_);
v___y_1396_ = v_idx_1314_;
goto v___jp_1395_;
}
else
{
size_t v___x_1408_; size_t v___x_1409_; size_t v___x_1410_; lean_object* v___x_1411_; 
v___x_1408_ = lean_usize_of_nat(v_idx_1314_);
v___x_1409_ = lean_usize_of_nat(v___y_1404_);
lean_dec(v___y_1404_);
v___x_1410_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1313_, v___x_1408_, v___x_1409_);
v___x_1411_ = lean_usize_to_nat(v___x_1410_);
v___y_1396_ = v___x_1411_;
goto v___jp_1395_;
}
}
}
}
}
v___jp_1291_:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
v___x_1294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1294_, 0, v_pos_1292_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
return v___x_1294_;
}
v___jp_1295_:
{
lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = lean_byte_array_size(v_array_1297_);
v___x_1300_ = lean_nat_dec_lt(v_idx_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
lean_dec(v_idx_1298_);
lean_dec_ref(v_array_1297_);
v___x_1301_ = lean_box(0);
v___x_1302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___y_1296_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
return v___x_1302_;
}
else
{
uint8_t v___x_1303_; uint8_t v___x_1304_; uint8_t v___x_1305_; 
v___x_1303_ = lean_byte_array_fget(v_array_1297_, v_idx_1298_);
lean_dec(v_idx_1298_);
lean_dec_ref(v_array_1297_);
v___x_1304_ = 32;
v___x_1305_ = lean_uint8_dec_eq(v___x_1303_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1306_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__3));
v___x_1307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___y_1296_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
return v___x_1307_;
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = lean_box(0);
v___x_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___y_1296_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
return v___x_1309_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___boxed(lean_object* v_limits_1415_, lean_object* v_long_1416_, lean_object* v_a_1417_){
_start:
{
uint8_t v_long_boxed_1418_; lean_object* v_res_1419_; 
v_long_boxed_1418_ = lean_unbox(v_long_1416_);
v_res_1419_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1415_, v_long_boxed_1418_, v_a_1417_);
lean_dec_ref(v_limits_1415_);
return v_res_1419_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(lean_object* v_a_1420_, size_t v_i_1421_, size_t v_stop_1422_, lean_object* v_hs_1423_){
_start:
{
size_t v___x_1424_; 
v___x_1424_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_a_1420_, v_i_1421_, v_stop_1422_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___boxed(lean_object* v_a_1425_, lean_object* v_i_1426_, lean_object* v_stop_1427_, lean_object* v_hs_1428_){
_start:
{
size_t v_i_boxed_1429_; size_t v_stop_boxed_1430_; size_t v_res_1431_; lean_object* v_r_1432_; 
v_i_boxed_1429_ = lean_unbox_usize(v_i_1426_);
lean_dec(v_i_1426_);
v_stop_boxed_1430_ = lean_unbox_usize(v_stop_1427_);
lean_dec(v_stop_1427_);
v_res_1431_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0(v_a_1425_, v_i_boxed_1429_, v_stop_boxed_1430_, v_hs_1428_);
lean_dec_ref(v_a_1425_);
v_r_1432_ = lean_box_usize(v_res_1431_);
return v_r_1432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(lean_object* v_a_1433_, lean_object* v___x_1434_, lean_object* v_as_1435_, size_t v_sz_1436_, size_t v_i_1437_, lean_object* v_b_1438_){
_start:
{
uint8_t v___x_1439_; 
v___x_1439_ = lean_usize_dec_lt(v_i_1437_, v_sz_1436_);
if (v___x_1439_ == 0)
{
lean_inc_ref(v_b_1438_);
return v_b_1438_;
}
else
{
lean_object* v_a_1440_; lean_object* v_fst_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v_a_1440_ = lean_array_uget_borrowed(v_as_1435_, v_i_1437_);
v_fst_1441_ = lean_ctor_get(v_a_1440_, 0);
v___x_1442_ = lean_box(0);
v___x_1443_ = lean_unsigned_to_nat(0u);
v___x_1444_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt(v_a_1433_, v___x_1434_, v_fst_1441_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; 
v___x_1445_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v___x_1446_ = ((size_t)1ULL);
v___x_1447_ = lean_usize_add(v_i_1437_, v___x_1446_);
v_i_1437_ = v___x_1447_;
v_b_1438_ = v___x_1445_;
goto _start;
}
else
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
lean_inc(v_a_1440_);
v___x_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1449_, 0, v_a_1440_);
v___x_1450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1449_);
v___x_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v___x_1442_);
return v___x_1451_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0___boxed(lean_object* v_a_1452_, lean_object* v___x_1453_, lean_object* v_as_1454_, lean_object* v_sz_1455_, lean_object* v_i_1456_, lean_object* v_b_1457_){
_start:
{
size_t v_sz_boxed_1458_; size_t v_i_boxed_1459_; lean_object* v_res_1460_; 
v_sz_boxed_1458_ = lean_unbox_usize(v_sz_1455_);
lean_dec(v_sz_1455_);
v_i_boxed_1459_ = lean_unbox_usize(v_i_1456_);
lean_dec(v_i_1456_);
v_res_1460_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_a_1452_, v___x_1453_, v_as_1454_, v_sz_boxed_1458_, v_i_boxed_1459_, v_b_1457_);
lean_dec_ref(v_b_1457_);
lean_dec_ref(v_as_1454_);
lean_dec(v___x_1453_);
lean_dec_ref(v_a_1452_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(lean_object* v_limits_1461_, lean_object* v_it_1462_){
_start:
{
lean_object* v_array_1463_; lean_object* v_idx_1464_; lean_object* v___x_1465_; lean_object* v___y_1467_; lean_object* v___y_1473_; lean_object* v_stop_1514_; lean_object* v___y_1516_; lean_object* v___y_1532_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v_array_1463_ = lean_ctor_get(v_it_1462_, 0);
v_idx_1464_ = lean_ctor_get(v_it_1462_, 1);
v___x_1465_ = lean_unsigned_to_nat(64u);
v_stop_1514_ = lean_nat_add(v_idx_1464_, v___x_1465_);
v___x_1540_ = lean_byte_array_size(v_array_1463_);
v___x_1541_ = lean_nat_dec_le(v_stop_1514_, v___x_1540_);
if (v___x_1541_ == 0)
{
v___y_1532_ = v___x_1540_;
goto v___jp_1531_;
}
else
{
lean_inc(v_stop_1514_);
v___y_1532_ = v_stop_1514_;
goto v___jp_1531_;
}
v___jp_1466_:
{
lean_object* v___x_1468_; uint8_t v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1468_ = lean_nat_sub(v___y_1467_, v_idx_1464_);
lean_dec(v_idx_1464_);
v___x_1469_ = lean_nat_dec_eq(v___x_1468_, v___x_1465_);
lean_dec(v___x_1468_);
v___x_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1470_, 0, v_array_1463_);
lean_ctor_set(v___x_1470_, 1, v___y_1467_);
v___x_1471_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized(v_limits_1461_, v___x_1469_, v___x_1470_);
return v___x_1471_;
}
v___jp_1472_:
{
uint8_t v___x_1474_; 
v___x_1474_ = lean_nat_dec_eq(v___y_1473_, v_idx_1464_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1509_; 
lean_inc(v_idx_1464_);
lean_inc_ref(v_array_1463_);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_it_1462_);
if (v_isSharedCheck_1509_ == 0)
{
lean_object* v_unused_1510_; lean_object* v_unused_1511_; 
v_unused_1510_ = lean_ctor_get(v_it_1462_, 1);
lean_dec(v_unused_1510_);
v_unused_1511_ = lean_ctor_get(v_it_1462_, 0);
lean_dec(v_unused_1511_);
v___x_1476_ = v_it_1462_;
v_isShared_1477_ = v_isSharedCheck_1509_;
goto v_resetjp_1475_;
}
else
{
lean_dec(v_it_1462_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1509_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; uint8_t v___x_1481_; 
v___x_1478_ = lean_nat_sub(v___y_1473_, v_idx_1464_);
v___x_1479_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength;
v___x_1480_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__0);
v___x_1481_ = lean_nat_dec_lt(v___x_1478_, v___x_1480_);
if (v___x_1481_ == 0)
{
lean_dec(v___x_1478_);
lean_del_object(v___x_1476_);
v___y_1467_ = v___y_1473_;
goto v___jp_1466_;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; size_t v_sz_1484_; size_t v___x_1485_; lean_object* v___x_1486_; lean_object* v_fst_1487_; 
v___x_1482_ = lean_array_fget_borrowed(v___x_1479_, v___x_1478_);
lean_dec(v___x_1478_);
v___x_1483_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownMethod_x3f___closed__11));
v_sz_1484_ = lean_array_size(v___x_1482_);
v___x_1485_ = ((size_t)0ULL);
v___x_1486_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_spec__0(v_array_1463_, v_idx_1464_, v___x_1482_, v_sz_1484_, v___x_1485_, v___x_1483_);
v_fst_1487_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_fst_1487_);
lean_dec_ref(v___x_1486_);
if (lean_obj_tag(v_fst_1487_) == 0)
{
lean_del_object(v___x_1476_);
v___y_1467_ = v___y_1473_;
goto v___jp_1466_;
}
else
{
lean_object* v_val_1488_; 
v_val_1488_ = lean_ctor_get(v_fst_1487_, 0);
lean_inc(v_val_1488_);
lean_dec_ref_known(v_fst_1487_, 1);
if (lean_obj_tag(v_val_1488_) == 0)
{
lean_del_object(v___x_1476_);
v___y_1467_ = v___y_1473_;
goto v___jp_1466_;
}
else
{
lean_object* v_val_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1508_; 
lean_dec(v_idx_1464_);
v_val_1489_ = lean_ctor_get(v_val_1488_, 0);
v_isSharedCheck_1508_ = !lean_is_exclusive(v_val_1488_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1491_ = v_val_1488_;
v_isShared_1492_ = v_isSharedCheck_1508_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_val_1489_);
lean_dec(v_val_1488_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1508_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v_snd_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1506_; 
v_snd_1493_ = lean_ctor_get(v_val_1489_, 1);
v_isSharedCheck_1506_ = !lean_is_exclusive(v_val_1489_);
if (v_isSharedCheck_1506_ == 0)
{
lean_object* v_unused_1507_; 
v_unused_1507_ = lean_ctor_get(v_val_1489_, 0);
lean_dec(v_unused_1507_);
v___x_1495_ = v_val_1489_;
v_isShared_1496_ = v_isSharedCheck_1506_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_snd_1493_);
lean_dec(v_val_1489_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1506_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1498_; 
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 1, v___y_1473_);
v___x_1498_ = v___x_1476_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_array_1463_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v___y_1473_);
v___x_1498_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
lean_object* v___x_1500_; 
if (v_isShared_1492_ == 0)
{
lean_ctor_set(v___x_1491_, 0, v_snd_1493_);
v___x_1500_ = v___x_1491_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_snd_1493_);
v___x_1500_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
lean_object* v___x_1502_; 
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 1, v___x_1500_);
lean_ctor_set(v___x_1495_, 0, v___x_1498_);
v___x_1502_ = v___x_1495_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v___x_1500_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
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
lean_object* v___x_1512_; lean_object* v___x_1513_; 
lean_dec(v___y_1473_);
v___x_1512_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_1513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1513_, 0, v_it_1462_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
return v___x_1513_;
}
}
v___jp_1515_:
{
lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1517_ = lean_byte_array_size(v_array_1463_);
v___x_1518_ = lean_nat_dec_le(v___x_1517_, v___y_1516_);
if (v___x_1518_ == 0)
{
lean_dec(v_stop_1514_);
v___y_1473_ = v___y_1516_;
goto v___jp_1472_;
}
else
{
uint8_t v___x_1519_; 
v___x_1519_ = lean_nat_dec_lt(v___y_1516_, v_stop_1514_);
lean_dec(v_stop_1514_);
if (v___x_1519_ == 0)
{
v___y_1473_ = v___y_1516_;
goto v___jp_1472_;
}
else
{
lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1528_; 
lean_inc_ref(v_array_1463_);
v_isSharedCheck_1528_ = !lean_is_exclusive(v_it_1462_);
if (v_isSharedCheck_1528_ == 0)
{
lean_object* v_unused_1529_; lean_object* v_unused_1530_; 
v_unused_1529_ = lean_ctor_get(v_it_1462_, 1);
lean_dec(v_unused_1529_);
v_unused_1530_ = lean_ctor_get(v_it_1462_, 0);
lean_dec(v_unused_1530_);
v___x_1521_ = v_it_1462_;
v_isShared_1522_ = v_isSharedCheck_1528_;
goto v_resetjp_1520_;
}
else
{
lean_dec(v_it_1462_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1528_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1524_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___y_1516_);
v___x_1524_ = v___x_1521_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_array_1463_);
lean_ctor_set(v_reuseFailAlloc_1527_, 1, v___y_1516_);
v___x_1524_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = lean_box(0);
v___x_1526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1524_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
return v___x_1526_;
}
}
}
}
}
v___jp_1531_:
{
uint8_t v___x_1533_; 
v___x_1533_ = lean_nat_dec_le(v_idx_1464_, v___y_1532_);
if (v___x_1533_ == 0)
{
lean_dec(v___y_1532_);
lean_inc(v_idx_1464_);
v___y_1516_ = v_idx_1464_;
goto v___jp_1515_;
}
else
{
lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1534_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1535_ = lean_nat_dec_lt(v___y_1532_, v___x_1534_);
if (v___x_1535_ == 0)
{
lean_dec(v___y_1532_);
lean_inc(v_idx_1464_);
v___y_1516_ = v_idx_1464_;
goto v___jp_1515_;
}
else
{
size_t v___x_1536_; size_t v___x_1537_; size_t v___x_1538_; lean_object* v___x_1539_; 
v___x_1536_ = lean_usize_of_nat(v_idx_1464_);
v___x_1537_ = lean_usize_of_nat(v___y_1532_);
lean_dec(v___y_1532_);
v___x_1538_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v_array_1463_, v___x_1536_, v___x_1537_);
v___x_1539_ = lean_usize_to_nat(v___x_1538_);
v___y_1516_ = v___x_1539_;
goto v___jp_1515_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod___boxed(lean_object* v_limits_1542_, lean_object* v_it_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_1542_, v_it_1543_);
lean_dec_ref(v_limits_1542_);
return v_res_1544_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(lean_object* v_a_1545_, size_t v_i_1546_, size_t v_stop_1547_){
_start:
{
uint8_t v___x_1552_; 
v___x_1552_ = lean_usize_dec_lt(v_i_1546_, v_stop_1547_);
if (v___x_1552_ == 0)
{
return v_i_1546_;
}
else
{
uint8_t v___x_1553_; uint8_t v___x_1609_; uint8_t v___x_1610_; 
v___x_1553_ = lean_byte_array_uget(v_a_1545_, v_i_1546_);
v___x_1609_ = 48;
v___x_1610_ = lean_uint8_dec_le(v___x_1609_, v___x_1553_);
if (v___x_1610_ == 0)
{
goto v___jp_1604_;
}
else
{
uint8_t v___x_1611_; uint8_t v___x_1612_; 
v___x_1611_ = 57;
v___x_1612_ = lean_uint8_dec_le(v___x_1553_, v___x_1611_);
if (v___x_1612_ == 0)
{
goto v___jp_1604_;
}
else
{
goto v___jp_1548_;
}
}
v___jp_1554_:
{
uint8_t v___x_1555_; uint8_t v___x_1556_; 
v___x_1555_ = 45;
v___x_1556_ = lean_uint8_dec_eq(v___x_1553_, v___x_1555_);
if (v___x_1556_ == 0)
{
uint8_t v___x_1557_; uint8_t v___x_1558_; 
v___x_1557_ = 46;
v___x_1558_ = lean_uint8_dec_eq(v___x_1553_, v___x_1557_);
if (v___x_1558_ == 0)
{
uint8_t v___x_1559_; uint8_t v___x_1560_; 
v___x_1559_ = 95;
v___x_1560_ = lean_uint8_dec_eq(v___x_1553_, v___x_1559_);
if (v___x_1560_ == 0)
{
uint8_t v___x_1561_; uint8_t v___x_1562_; 
v___x_1561_ = 126;
v___x_1562_ = lean_uint8_dec_eq(v___x_1553_, v___x_1561_);
if (v___x_1562_ == 0)
{
uint8_t v___x_1563_; uint8_t v___x_1564_; 
v___x_1563_ = 33;
v___x_1564_ = lean_uint8_dec_eq(v___x_1553_, v___x_1563_);
if (v___x_1564_ == 0)
{
uint8_t v___x_1565_; uint8_t v___x_1566_; 
v___x_1565_ = 36;
v___x_1566_ = lean_uint8_dec_eq(v___x_1553_, v___x_1565_);
if (v___x_1566_ == 0)
{
uint8_t v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = 38;
v___x_1568_ = lean_uint8_dec_eq(v___x_1553_, v___x_1567_);
if (v___x_1568_ == 0)
{
uint8_t v___x_1569_; uint8_t v___x_1570_; 
v___x_1569_ = 39;
v___x_1570_ = lean_uint8_dec_eq(v___x_1553_, v___x_1569_);
if (v___x_1570_ == 0)
{
uint8_t v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = 40;
v___x_1572_ = lean_uint8_dec_eq(v___x_1553_, v___x_1571_);
if (v___x_1572_ == 0)
{
uint8_t v___x_1573_; uint8_t v___x_1574_; 
v___x_1573_ = 41;
v___x_1574_ = lean_uint8_dec_eq(v___x_1553_, v___x_1573_);
if (v___x_1574_ == 0)
{
uint8_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1575_ = 42;
v___x_1576_ = lean_uint8_dec_eq(v___x_1553_, v___x_1575_);
if (v___x_1576_ == 0)
{
uint8_t v___x_1577_; uint8_t v___x_1578_; 
v___x_1577_ = 43;
v___x_1578_ = lean_uint8_dec_eq(v___x_1553_, v___x_1577_);
if (v___x_1578_ == 0)
{
uint8_t v___x_1579_; uint8_t v___x_1580_; 
v___x_1579_ = 44;
v___x_1580_ = lean_uint8_dec_eq(v___x_1553_, v___x_1579_);
if (v___x_1580_ == 0)
{
uint8_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = 59;
v___x_1582_ = lean_uint8_dec_eq(v___x_1553_, v___x_1581_);
if (v___x_1582_ == 0)
{
uint8_t v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = 61;
v___x_1584_ = lean_uint8_dec_eq(v___x_1553_, v___x_1583_);
if (v___x_1584_ == 0)
{
uint8_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1585_ = 58;
v___x_1586_ = lean_uint8_dec_eq(v___x_1553_, v___x_1585_);
if (v___x_1586_ == 0)
{
uint8_t v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = 64;
v___x_1588_ = lean_uint8_dec_eq(v___x_1553_, v___x_1587_);
if (v___x_1588_ == 0)
{
uint8_t v___x_1589_; uint8_t v___x_1590_; 
v___x_1589_ = 47;
v___x_1590_ = lean_uint8_dec_eq(v___x_1553_, v___x_1589_);
if (v___x_1590_ == 0)
{
uint8_t v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = 63;
v___x_1592_ = lean_uint8_dec_eq(v___x_1553_, v___x_1591_);
if (v___x_1592_ == 0)
{
uint8_t v___x_1593_; uint8_t v___x_1594_; 
v___x_1593_ = 37;
v___x_1594_ = lean_uint8_dec_eq(v___x_1553_, v___x_1593_);
if (v___x_1594_ == 0)
{
uint8_t v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = 91;
v___x_1596_ = lean_uint8_dec_eq(v___x_1553_, v___x_1595_);
if (v___x_1596_ == 0)
{
uint8_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = 93;
v___x_1598_ = lean_uint8_dec_eq(v___x_1553_, v___x_1597_);
if (v___x_1598_ == 0)
{
return v_i_1546_;
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
else
{
goto v___jp_1548_;
}
}
v___jp_1599_:
{
uint8_t v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = 65;
v___x_1601_ = lean_uint8_dec_le(v___x_1600_, v___x_1553_);
if (v___x_1601_ == 0)
{
goto v___jp_1554_;
}
else
{
uint8_t v___x_1602_; uint8_t v___x_1603_; 
v___x_1602_ = 90;
v___x_1603_ = lean_uint8_dec_le(v___x_1553_, v___x_1602_);
if (v___x_1603_ == 0)
{
goto v___jp_1554_;
}
else
{
goto v___jp_1548_;
}
}
}
v___jp_1604_:
{
uint8_t v___x_1605_; uint8_t v___x_1606_; 
v___x_1605_ = 97;
v___x_1606_ = lean_uint8_dec_le(v___x_1605_, v___x_1553_);
if (v___x_1606_ == 0)
{
goto v___jp_1599_;
}
else
{
uint8_t v___x_1607_; uint8_t v___x_1608_; 
v___x_1607_ = 122;
v___x_1608_ = lean_uint8_dec_le(v___x_1553_, v___x_1607_);
if (v___x_1608_ == 0)
{
goto v___jp_1599_;
}
else
{
goto v___jp_1548_;
}
}
}
}
v___jp_1548_:
{
size_t v___x_1549_; size_t v___x_1550_; 
v___x_1549_ = ((size_t)1ULL);
v___x_1550_ = lean_usize_add(v_i_1546_, v___x_1549_);
v_i_1546_ = v___x_1550_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg___boxed(lean_object* v_a_1613_, lean_object* v_i_1614_, lean_object* v_stop_1615_){
_start:
{
size_t v_i_boxed_1616_; size_t v_stop_boxed_1617_; size_t v_res_1618_; lean_object* v_r_1619_; 
v_i_boxed_1616_ = lean_unbox_usize(v_i_1614_);
lean_dec(v_i_1614_);
v_stop_boxed_1617_ = lean_unbox_usize(v_stop_1615_);
lean_dec(v_stop_1615_);
v_res_1618_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1613_, v_i_boxed_1616_, v_stop_boxed_1617_);
lean_dec_ref(v_a_1613_);
v_r_1619_ = lean_box_usize(v_res_1618_);
return v_r_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(lean_object* v_limits_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v_pos_1626_; uint8_t v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; uint8_t v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; uint8_t v___y_1687_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v_maxUriLength_1694_; lean_object* v_array_1695_; lean_object* v_idx_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1751_; 
v_maxUriLength_1694_ = lean_ctor_get(v_limits_1623_, 4);
v_array_1695_ = lean_ctor_get(v_a_1624_, 0);
v_idx_1696_ = lean_ctor_get(v_a_1624_, 1);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_a_1624_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1698_ = v_a_1624_;
v_isShared_1699_ = v_isSharedCheck_1751_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_idx_1696_);
lean_inc(v_array_1695_);
lean_dec(v_a_1624_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1751_;
goto v_resetjp_1697_;
}
v___jp_1625_:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_1628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1628_, 0, v_pos_1626_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
return v___x_1628_;
}
v___jp_1629_:
{
uint8_t v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = 45;
v___x_1634_ = lean_uint8_dec_eq(v___y_1630_, v___x_1633_);
if (v___x_1634_ == 0)
{
uint8_t v___x_1635_; uint8_t v___x_1636_; 
v___x_1635_ = 46;
v___x_1636_ = lean_uint8_dec_eq(v___y_1630_, v___x_1635_);
if (v___x_1636_ == 0)
{
uint8_t v___x_1637_; uint8_t v___x_1638_; 
v___x_1637_ = 95;
v___x_1638_ = lean_uint8_dec_eq(v___y_1630_, v___x_1637_);
if (v___x_1638_ == 0)
{
uint8_t v___x_1639_; uint8_t v___x_1640_; 
v___x_1639_ = 126;
v___x_1640_ = lean_uint8_dec_eq(v___y_1630_, v___x_1639_);
if (v___x_1640_ == 0)
{
uint8_t v___x_1641_; uint8_t v___x_1642_; 
v___x_1641_ = 33;
v___x_1642_ = lean_uint8_dec_eq(v___y_1630_, v___x_1641_);
if (v___x_1642_ == 0)
{
uint8_t v___x_1643_; uint8_t v___x_1644_; 
v___x_1643_ = 36;
v___x_1644_ = lean_uint8_dec_eq(v___y_1630_, v___x_1643_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = 38;
v___x_1646_ = lean_uint8_dec_eq(v___y_1630_, v___x_1645_);
if (v___x_1646_ == 0)
{
uint8_t v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = 39;
v___x_1648_ = lean_uint8_dec_eq(v___y_1630_, v___x_1647_);
if (v___x_1648_ == 0)
{
uint8_t v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = 40;
v___x_1650_ = lean_uint8_dec_eq(v___y_1630_, v___x_1649_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = 41;
v___x_1652_ = lean_uint8_dec_eq(v___y_1630_, v___x_1651_);
if (v___x_1652_ == 0)
{
uint8_t v___x_1653_; uint8_t v___x_1654_; 
v___x_1653_ = 42;
v___x_1654_ = lean_uint8_dec_eq(v___y_1630_, v___x_1653_);
if (v___x_1654_ == 0)
{
uint8_t v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = 43;
v___x_1656_ = lean_uint8_dec_eq(v___y_1630_, v___x_1655_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; uint8_t v___x_1658_; 
v___x_1657_ = 44;
v___x_1658_ = lean_uint8_dec_eq(v___y_1630_, v___x_1657_);
if (v___x_1658_ == 0)
{
uint8_t v___x_1659_; uint8_t v___x_1660_; 
v___x_1659_ = 59;
v___x_1660_ = lean_uint8_dec_eq(v___y_1630_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; uint8_t v___x_1662_; 
v___x_1661_ = 61;
v___x_1662_ = lean_uint8_dec_eq(v___y_1630_, v___x_1661_);
if (v___x_1662_ == 0)
{
uint8_t v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = 58;
v___x_1664_ = lean_uint8_dec_eq(v___y_1630_, v___x_1663_);
if (v___x_1664_ == 0)
{
uint8_t v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = 64;
v___x_1666_ = lean_uint8_dec_eq(v___y_1630_, v___x_1665_);
if (v___x_1666_ == 0)
{
uint8_t v___x_1667_; uint8_t v___x_1668_; 
v___x_1667_ = 47;
v___x_1668_ = lean_uint8_dec_eq(v___y_1630_, v___x_1667_);
if (v___x_1668_ == 0)
{
uint8_t v___x_1669_; uint8_t v___x_1670_; 
v___x_1669_ = 63;
v___x_1670_ = lean_uint8_dec_eq(v___y_1630_, v___x_1669_);
if (v___x_1670_ == 0)
{
uint8_t v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = 37;
v___x_1672_ = lean_uint8_dec_eq(v___y_1630_, v___x_1671_);
if (v___x_1672_ == 0)
{
uint8_t v___x_1673_; uint8_t v___x_1674_; 
v___x_1673_ = 91;
v___x_1674_ = lean_uint8_dec_eq(v___y_1630_, v___x_1673_);
if (v___x_1674_ == 0)
{
uint8_t v___x_1675_; uint8_t v___x_1676_; 
v___x_1675_ = 93;
v___x_1676_ = lean_uint8_dec_eq(v___y_1630_, v___x_1675_);
if (v___x_1676_ == 0)
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___y_1631_);
lean_ctor_set(v___x_1677_, 1, v___y_1632_);
return v___x_1677_;
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
else
{
lean_dec_ref(v___y_1632_);
v_pos_1626_ = v___y_1631_;
goto v___jp_1625_;
}
}
v___jp_1678_:
{
uint8_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = 65;
v___x_1683_ = lean_uint8_dec_le(v___x_1682_, v___y_1679_);
if (v___x_1683_ == 0)
{
v___y_1630_ = v___y_1679_;
v___y_1631_ = v___y_1680_;
v___y_1632_ = v___y_1681_;
goto v___jp_1629_;
}
else
{
uint8_t v___x_1684_; uint8_t v___x_1685_; 
v___x_1684_ = 90;
v___x_1685_ = lean_uint8_dec_le(v___y_1679_, v___x_1684_);
if (v___x_1685_ == 0)
{
v___y_1630_ = v___y_1679_;
v___y_1631_ = v___y_1680_;
v___y_1632_ = v___y_1681_;
goto v___jp_1629_;
}
else
{
lean_dec_ref(v___y_1681_);
v_pos_1626_ = v___y_1680_;
goto v___jp_1625_;
}
}
}
v___jp_1686_:
{
uint8_t v___x_1690_; uint8_t v___x_1691_; 
v___x_1690_ = 97;
v___x_1691_ = lean_uint8_dec_le(v___x_1690_, v___y_1687_);
if (v___x_1691_ == 0)
{
v___y_1679_ = v___y_1687_;
v___y_1680_ = v___y_1688_;
v___y_1681_ = v___y_1689_;
goto v___jp_1678_;
}
else
{
uint8_t v___x_1692_; uint8_t v___x_1693_; 
v___x_1692_ = 122;
v___x_1693_ = lean_uint8_dec_le(v___y_1687_, v___x_1692_);
if (v___x_1693_ == 0)
{
v___y_1679_ = v___y_1687_;
v___y_1680_ = v___y_1688_;
v___y_1681_ = v___y_1689_;
goto v___jp_1678_;
}
else
{
lean_dec_ref(v___y_1689_);
v_pos_1626_ = v___y_1688_;
goto v___jp_1625_;
}
}
}
v_resetjp_1697_:
{
lean_object* v___y_1701_; lean_object* v___y_1702_; lean_object* v_lower_1703_; lean_object* v_upper_1704_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___y_1724_; lean_object* v_stop_1731_; lean_object* v___y_1733_; lean_object* v___y_1741_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
v_stop_1731_ = lean_nat_add(v_idx_1696_, v_maxUriLength_1694_);
v___x_1749_ = lean_byte_array_size(v_array_1695_);
v___x_1750_ = lean_nat_dec_le(v_stop_1731_, v___x_1749_);
if (v___x_1750_ == 0)
{
v___y_1741_ = v___x_1749_;
goto v___jp_1740_;
}
else
{
lean_inc(v_stop_1731_);
v___y_1741_ = v_stop_1731_;
goto v___jp_1740_;
}
v___jp_1700_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
lean_inc_ref(v_array_1695_);
v___x_1705_ = l_ByteArray_toByteSlice(v_array_1695_, v_lower_1703_, v_upper_1704_);
v___x_1706_ = l_ByteSlice_size(v___x_1705_);
v___x_1707_ = lean_nat_dec_eq(v___x_1706_, v_maxUriLength_1694_);
lean_dec(v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; 
lean_dec(v___y_1701_);
lean_dec_ref(v_array_1695_);
v___x_1708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___y_1702_);
lean_ctor_set(v___x_1708_, 1, v___x_1705_);
return v___x_1708_;
}
else
{
lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1709_ = lean_byte_array_size(v_array_1695_);
v___x_1710_ = lean_nat_dec_lt(v___y_1701_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; 
lean_dec(v___y_1701_);
lean_dec_ref(v_array_1695_);
v___x_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___y_1702_);
lean_ctor_set(v___x_1711_, 1, v___x_1705_);
return v___x_1711_;
}
else
{
uint8_t v___x_1712_; uint8_t v___x_1713_; uint8_t v___x_1714_; 
v___x_1712_ = lean_byte_array_fget(v_array_1695_, v___y_1701_);
lean_dec(v___y_1701_);
lean_dec_ref(v_array_1695_);
v___x_1713_ = 48;
v___x_1714_ = lean_uint8_dec_le(v___x_1713_, v___x_1712_);
if (v___x_1714_ == 0)
{
v___y_1687_ = v___x_1712_;
v___y_1688_ = v___y_1702_;
v___y_1689_ = v___x_1705_;
goto v___jp_1686_;
}
else
{
uint8_t v___x_1715_; uint8_t v___x_1716_; 
v___x_1715_ = 57;
v___x_1716_ = lean_uint8_dec_le(v___x_1712_, v___x_1715_);
if (v___x_1716_ == 0)
{
v___y_1687_ = v___x_1712_;
v___y_1688_ = v___y_1702_;
v___y_1689_ = v___x_1705_;
goto v___jp_1686_;
}
else
{
lean_dec_ref(v___x_1705_);
v_pos_1626_ = v___y_1702_;
goto v___jp_1625_;
}
}
}
}
}
v___jp_1717_:
{
uint8_t v___x_1722_; 
v___x_1722_ = lean_nat_dec_le(v___y_1718_, v___y_1719_);
if (v___x_1722_ == 0)
{
v___y_1701_ = v___y_1718_;
v___y_1702_ = v___y_1720_;
v_lower_1703_ = v___y_1721_;
v_upper_1704_ = v___y_1719_;
goto v___jp_1700_;
}
else
{
lean_dec(v___y_1719_);
lean_inc(v___y_1718_);
v___y_1701_ = v___y_1718_;
v___y_1702_ = v___y_1720_;
v_lower_1703_ = v___y_1721_;
v_upper_1704_ = v___y_1718_;
goto v___jp_1700_;
}
}
v___jp_1723_:
{
lean_object* v___x_1726_; 
lean_inc(v___y_1724_);
lean_inc_ref(v_array_1695_);
if (v_isShared_1699_ == 0)
{
lean_ctor_set(v___x_1698_, 1, v___y_1724_);
v___x_1726_ = v___x_1698_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_array_1695_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v___y_1724_);
v___x_1726_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
lean_object* v___x_1727_; lean_object* v___x_1728_; uint8_t v___x_1729_; 
v___x_1727_ = lean_unsigned_to_nat(0u);
v___x_1728_ = lean_byte_array_size(v_array_1695_);
v___x_1729_ = lean_nat_dec_le(v_idx_1696_, v___x_1727_);
if (v___x_1729_ == 0)
{
v___y_1718_ = v___y_1724_;
v___y_1719_ = v___x_1728_;
v___y_1720_ = v___x_1726_;
v___y_1721_ = v_idx_1696_;
goto v___jp_1717_;
}
else
{
lean_dec(v_idx_1696_);
v___y_1718_ = v___y_1724_;
v___y_1719_ = v___x_1728_;
v___y_1720_ = v___x_1726_;
v___y_1721_ = v___x_1727_;
goto v___jp_1717_;
}
}
}
v___jp_1732_:
{
lean_object* v___x_1734_; uint8_t v___x_1735_; 
v___x_1734_ = lean_byte_array_size(v_array_1695_);
v___x_1735_ = lean_nat_dec_le(v___x_1734_, v___y_1733_);
if (v___x_1735_ == 0)
{
lean_dec(v_stop_1731_);
v___y_1724_ = v___y_1733_;
goto v___jp_1723_;
}
else
{
uint8_t v___x_1736_; 
v___x_1736_ = lean_nat_dec_lt(v___y_1733_, v_stop_1731_);
lean_dec(v_stop_1731_);
if (v___x_1736_ == 0)
{
v___y_1724_ = v___y_1733_;
goto v___jp_1723_;
}
else
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
lean_del_object(v___x_1698_);
lean_dec(v_idx_1696_);
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v_array_1695_);
lean_ctor_set(v___x_1737_, 1, v___y_1733_);
v___x_1738_ = lean_box(0);
v___x_1739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1737_);
lean_ctor_set(v___x_1739_, 1, v___x_1738_);
return v___x_1739_;
}
}
}
v___jp_1740_:
{
uint8_t v___x_1742_; 
v___x_1742_ = lean_nat_dec_le(v_idx_1696_, v___y_1741_);
if (v___x_1742_ == 0)
{
lean_dec(v___y_1741_);
lean_inc(v_idx_1696_);
v___y_1733_ = v_idx_1696_;
goto v___jp_1732_;
}
else
{
lean_object* v___x_1743_; uint8_t v___x_1744_; 
v___x_1743_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1744_ = lean_nat_dec_lt(v___y_1741_, v___x_1743_);
if (v___x_1744_ == 0)
{
lean_dec(v___y_1741_);
lean_inc(v_idx_1696_);
v___y_1733_ = v_idx_1696_;
goto v___jp_1732_;
}
else
{
size_t v___x_1745_; size_t v___x_1746_; size_t v___x_1747_; lean_object* v___x_1748_; 
v___x_1745_ = lean_usize_of_nat(v_idx_1696_);
v___x_1746_ = lean_usize_of_nat(v___y_1741_);
lean_dec(v___y_1741_);
v___x_1747_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_array_1695_, v___x_1745_, v___x_1746_);
v___x_1748_ = lean_usize_to_nat(v___x_1747_);
v___y_1733_ = v___x_1748_;
goto v___jp_1732_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___boxed(lean_object* v_limits_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_1752_, v_a_1753_);
lean_dec_ref(v_limits_1752_);
return v_res_1754_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(lean_object* v_a_1755_, size_t v_i_1756_, size_t v_stop_1757_, lean_object* v_hs_1758_){
_start:
{
size_t v___x_1759_; 
v___x_1759_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___redArg(v_a_1755_, v_i_1756_, v_stop_1757_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0___boxed(lean_object* v_a_1760_, lean_object* v_i_1761_, lean_object* v_stop_1762_, lean_object* v_hs_1763_){
_start:
{
size_t v_i_boxed_1764_; size_t v_stop_boxed_1765_; size_t v_res_1766_; lean_object* v_r_1767_; 
v_i_boxed_1764_ = lean_unbox_usize(v_i_1761_);
lean_dec(v_i_1761_);
v_stop_boxed_1765_ = lean_unbox_usize(v_stop_1762_);
lean_dec(v_stop_1762_);
v_res_1766_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI_spec__0(v_a_1760_, v_i_boxed_1764_, v_stop_boxed_1765_, v_hs_1763_);
lean_dec_ref(v_a_1760_);
v_r_1767_ = lean_box_usize(v_res_1766_);
return v_r_1767_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(uint8_t v_c_1768_){
_start:
{
uint8_t v___x_1818_; uint8_t v___x_1819_; 
v___x_1818_ = 48;
v___x_1819_ = lean_uint8_dec_le(v___x_1818_, v_c_1768_);
if (v___x_1819_ == 0)
{
goto v___jp_1813_;
}
else
{
uint8_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1820_ = 57;
v___x_1821_ = lean_uint8_dec_le(v_c_1768_, v___x_1820_);
if (v___x_1821_ == 0)
{
goto v___jp_1813_;
}
else
{
return v___x_1821_;
}
}
v___jp_1769_:
{
uint8_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1770_ = 45;
v___x_1771_ = lean_uint8_dec_eq(v_c_1768_, v___x_1770_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1772_ = 46;
v___x_1773_ = lean_uint8_dec_eq(v_c_1768_, v___x_1772_);
if (v___x_1773_ == 0)
{
uint8_t v___x_1774_; uint8_t v___x_1775_; 
v___x_1774_ = 95;
v___x_1775_ = lean_uint8_dec_eq(v_c_1768_, v___x_1774_);
if (v___x_1775_ == 0)
{
uint8_t v___x_1776_; uint8_t v___x_1777_; 
v___x_1776_ = 126;
v___x_1777_ = lean_uint8_dec_eq(v_c_1768_, v___x_1776_);
if (v___x_1777_ == 0)
{
uint8_t v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = 33;
v___x_1779_ = lean_uint8_dec_eq(v_c_1768_, v___x_1778_);
if (v___x_1779_ == 0)
{
uint8_t v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = 36;
v___x_1781_ = lean_uint8_dec_eq(v_c_1768_, v___x_1780_);
if (v___x_1781_ == 0)
{
uint8_t v___x_1782_; uint8_t v___x_1783_; 
v___x_1782_ = 38;
v___x_1783_ = lean_uint8_dec_eq(v_c_1768_, v___x_1782_);
if (v___x_1783_ == 0)
{
uint8_t v___x_1784_; uint8_t v___x_1785_; 
v___x_1784_ = 39;
v___x_1785_ = lean_uint8_dec_eq(v_c_1768_, v___x_1784_);
if (v___x_1785_ == 0)
{
uint8_t v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = 40;
v___x_1787_ = lean_uint8_dec_eq(v_c_1768_, v___x_1786_);
if (v___x_1787_ == 0)
{
uint8_t v___x_1788_; uint8_t v___x_1789_; 
v___x_1788_ = 41;
v___x_1789_ = lean_uint8_dec_eq(v_c_1768_, v___x_1788_);
if (v___x_1789_ == 0)
{
uint8_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1790_ = 42;
v___x_1791_ = lean_uint8_dec_eq(v_c_1768_, v___x_1790_);
if (v___x_1791_ == 0)
{
uint8_t v___x_1792_; uint8_t v___x_1793_; 
v___x_1792_ = 43;
v___x_1793_ = lean_uint8_dec_eq(v_c_1768_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint8_t v___x_1794_; uint8_t v___x_1795_; 
v___x_1794_ = 44;
v___x_1795_ = lean_uint8_dec_eq(v_c_1768_, v___x_1794_);
if (v___x_1795_ == 0)
{
uint8_t v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = 59;
v___x_1797_ = lean_uint8_dec_eq(v_c_1768_, v___x_1796_);
if (v___x_1797_ == 0)
{
uint8_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = 61;
v___x_1799_ = lean_uint8_dec_eq(v_c_1768_, v___x_1798_);
if (v___x_1799_ == 0)
{
uint8_t v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = 58;
v___x_1801_ = lean_uint8_dec_eq(v_c_1768_, v___x_1800_);
if (v___x_1801_ == 0)
{
uint8_t v___x_1802_; uint8_t v___x_1803_; 
v___x_1802_ = 64;
v___x_1803_ = lean_uint8_dec_eq(v_c_1768_, v___x_1802_);
if (v___x_1803_ == 0)
{
uint8_t v___x_1804_; uint8_t v___x_1805_; 
v___x_1804_ = 37;
v___x_1805_ = lean_uint8_dec_eq(v_c_1768_, v___x_1804_);
if (v___x_1805_ == 0)
{
uint8_t v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = 47;
v___x_1807_ = lean_uint8_dec_eq(v_c_1768_, v___x_1806_);
return v___x_1807_;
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
v___jp_1808_:
{
uint8_t v___x_1809_; uint8_t v___x_1810_; 
v___x_1809_ = 65;
v___x_1810_ = lean_uint8_dec_le(v___x_1809_, v_c_1768_);
if (v___x_1810_ == 0)
{
goto v___jp_1769_;
}
else
{
uint8_t v___x_1811_; uint8_t v___x_1812_; 
v___x_1811_ = 90;
v___x_1812_ = lean_uint8_dec_le(v_c_1768_, v___x_1811_);
if (v___x_1812_ == 0)
{
goto v___jp_1769_;
}
else
{
return v___x_1812_;
}
}
}
v___jp_1813_:
{
uint8_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = 97;
v___x_1815_ = lean_uint8_dec_le(v___x_1814_, v_c_1768_);
if (v___x_1815_ == 0)
{
goto v___jp_1808_;
}
else
{
uint8_t v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = 122;
v___x_1817_ = lean_uint8_dec_le(v_c_1768_, v___x_1816_);
if (v___x_1817_ == 0)
{
goto v___jp_1808_;
}
else
{
return v___x_1817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte___boxed(lean_object* v_c_1822_){
_start:
{
uint8_t v_c_boxed_1823_; uint8_t v_res_1824_; lean_object* v_r_1825_; 
v_c_boxed_1823_ = lean_unbox(v_c_1822_);
v_res_1824_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isOriginPathByte(v_c_boxed_1823_);
v_r_1825_ = lean_box(v_res_1824_);
return v_r_1825_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(uint8_t v_c_1826_){
_start:
{
uint8_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = 48;
v___x_1879_ = lean_uint8_dec_le(v___x_1878_, v_c_1826_);
if (v___x_1879_ == 0)
{
goto v___jp_1873_;
}
else
{
uint8_t v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = 57;
v___x_1881_ = lean_uint8_dec_le(v_c_1826_, v___x_1880_);
if (v___x_1881_ == 0)
{
goto v___jp_1873_;
}
else
{
return v___x_1881_;
}
}
v___jp_1827_:
{
uint8_t v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = 45;
v___x_1829_ = lean_uint8_dec_eq(v_c_1826_, v___x_1828_);
if (v___x_1829_ == 0)
{
uint8_t v___x_1830_; uint8_t v___x_1831_; 
v___x_1830_ = 46;
v___x_1831_ = lean_uint8_dec_eq(v_c_1826_, v___x_1830_);
if (v___x_1831_ == 0)
{
uint8_t v___x_1832_; uint8_t v___x_1833_; 
v___x_1832_ = 95;
v___x_1833_ = lean_uint8_dec_eq(v_c_1826_, v___x_1832_);
if (v___x_1833_ == 0)
{
uint8_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = 126;
v___x_1835_ = lean_uint8_dec_eq(v_c_1826_, v___x_1834_);
if (v___x_1835_ == 0)
{
uint8_t v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = 33;
v___x_1837_ = lean_uint8_dec_eq(v_c_1826_, v___x_1836_);
if (v___x_1837_ == 0)
{
uint8_t v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = 36;
v___x_1839_ = lean_uint8_dec_eq(v_c_1826_, v___x_1838_);
if (v___x_1839_ == 0)
{
uint8_t v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = 38;
v___x_1841_ = lean_uint8_dec_eq(v_c_1826_, v___x_1840_);
if (v___x_1841_ == 0)
{
uint8_t v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = 39;
v___x_1843_ = lean_uint8_dec_eq(v_c_1826_, v___x_1842_);
if (v___x_1843_ == 0)
{
uint8_t v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = 40;
v___x_1845_ = lean_uint8_dec_eq(v_c_1826_, v___x_1844_);
if (v___x_1845_ == 0)
{
uint8_t v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = 41;
v___x_1847_ = lean_uint8_dec_eq(v_c_1826_, v___x_1846_);
if (v___x_1847_ == 0)
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 42;
v___x_1849_ = lean_uint8_dec_eq(v_c_1826_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 43;
v___x_1851_ = lean_uint8_dec_eq(v_c_1826_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = 44;
v___x_1853_ = lean_uint8_dec_eq(v_c_1826_, v___x_1852_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = 59;
v___x_1855_ = lean_uint8_dec_eq(v_c_1826_, v___x_1854_);
if (v___x_1855_ == 0)
{
uint8_t v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = 61;
v___x_1857_ = lean_uint8_dec_eq(v_c_1826_, v___x_1856_);
if (v___x_1857_ == 0)
{
uint8_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1858_ = 58;
v___x_1859_ = lean_uint8_dec_eq(v_c_1826_, v___x_1858_);
if (v___x_1859_ == 0)
{
uint8_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 64;
v___x_1861_ = lean_uint8_dec_eq(v_c_1826_, v___x_1860_);
if (v___x_1861_ == 0)
{
uint8_t v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = 47;
v___x_1863_ = lean_uint8_dec_eq(v_c_1826_, v___x_1862_);
if (v___x_1863_ == 0)
{
uint8_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 63;
v___x_1865_ = lean_uint8_dec_eq(v_c_1826_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 37;
v___x_1867_ = lean_uint8_dec_eq(v_c_1826_, v___x_1866_);
return v___x_1867_;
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
v___jp_1868_:
{
uint8_t v___x_1869_; uint8_t v___x_1870_; 
v___x_1869_ = 65;
v___x_1870_ = lean_uint8_dec_le(v___x_1869_, v_c_1826_);
if (v___x_1870_ == 0)
{
goto v___jp_1827_;
}
else
{
uint8_t v___x_1871_; uint8_t v___x_1872_; 
v___x_1871_ = 90;
v___x_1872_ = lean_uint8_dec_le(v_c_1826_, v___x_1871_);
if (v___x_1872_ == 0)
{
goto v___jp_1827_;
}
else
{
return v___x_1872_;
}
}
}
v___jp_1873_:
{
uint8_t v___x_1874_; uint8_t v___x_1875_; 
v___x_1874_ = 97;
v___x_1875_ = lean_uint8_dec_le(v___x_1874_, v_c_1826_);
if (v___x_1875_ == 0)
{
goto v___jp_1868_;
}
else
{
uint8_t v___x_1876_; uint8_t v___x_1877_; 
v___x_1876_ = 122;
v___x_1877_ = lean_uint8_dec_le(v_c_1826_, v___x_1876_);
if (v___x_1877_ == 0)
{
goto v___jp_1868_;
}
else
{
return v___x_1877_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte___boxed(lean_object* v_c_1882_){
_start:
{
uint8_t v_c_boxed_1883_; uint8_t v_res_1884_; lean_object* v_r_1885_; 
v_c_boxed_1883_ = lean_unbox(v_c_1882_);
v_res_1884_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isQueryByte(v_c_boxed_1883_);
v_r_1885_ = lean_box(v_res_1884_);
return v_r_1885_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(lean_object* v_a_1886_, size_t v_i_1887_, size_t v_stop_1888_){
_start:
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_usize_dec_lt(v_i_1887_, v_stop_1888_);
if (v___x_1889_ == 0)
{
return v_i_1887_;
}
else
{
uint8_t v___x_1890_; uint8_t v___x_1891_; uint8_t v___x_1892_; 
v___x_1890_ = lean_byte_array_uget(v_a_1886_, v_i_1887_);
v___x_1891_ = 47;
v___x_1892_ = lean_uint8_dec_eq(v___x_1890_, v___x_1891_);
if (v___x_1892_ == 0)
{
size_t v___x_1893_; size_t v___x_1894_; 
v___x_1893_ = ((size_t)1ULL);
v___x_1894_ = lean_usize_add(v_i_1887_, v___x_1893_);
v_i_1887_ = v___x_1894_;
goto _start;
}
else
{
return v_i_1887_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg___boxed(lean_object* v_a_1896_, lean_object* v_i_1897_, lean_object* v_stop_1898_){
_start:
{
size_t v_i_boxed_1899_; size_t v_stop_boxed_1900_; size_t v_res_1901_; lean_object* v_r_1902_; 
v_i_boxed_1899_ = lean_unbox_usize(v_i_1897_);
lean_dec(v_i_1897_);
v_stop_boxed_1900_ = lean_unbox_usize(v_stop_1898_);
lean_dec(v_stop_1898_);
v_res_1901_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1896_, v_i_boxed_1899_, v_stop_boxed_1900_);
lean_dec_ref(v_a_1896_);
v_r_1902_ = lean_box_usize(v_res_1901_);
return v_r_1902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(lean_object* v_a_1903_, lean_object* v_i_1904_, lean_object* v_e_1905_, lean_object* v_acc_1906_){
_start:
{
lean_object* v___y_1908_; lean_object* v___y_1930_; lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1938_ = lean_byte_array_size(v_a_1903_);
v___x_1939_ = lean_nat_dec_le(v_e_1905_, v___x_1938_);
if (v___x_1939_ == 0)
{
v___y_1930_ = v___x_1938_;
goto v___jp_1929_;
}
else
{
lean_inc(v_e_1905_);
v___y_1930_ = v_e_1905_;
goto v___jp_1929_;
}
v___jp_1907_:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
lean_inc(v_i_1904_);
v___x_1909_ = l_ByteArray_extract(v_a_1903_, v_i_1904_, v___y_1908_);
v___x_1910_ = l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(v___x_1909_);
if (lean_obj_tag(v___x_1910_) == 0)
{
lean_object* v___x_1911_; 
lean_dec(v___y_1908_);
lean_dec_ref(v_acc_1906_);
lean_dec(v_e_1905_);
lean_dec(v_i_1904_);
v___x_1911_ = lean_box(0);
return v___x_1911_;
}
else
{
lean_object* v_val_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1928_; 
v_val_1912_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1928_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1914_ = v___x_1910_;
v_isShared_1915_ = v_isSharedCheck_1928_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_val_1912_);
lean_dec(v___x_1910_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1928_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; uint8_t v___x_1917_; 
v___x_1916_ = lean_array_push(v_acc_1906_, v_val_1912_);
v___x_1917_ = lean_nat_dec_le(v_i_1904_, v___y_1908_);
lean_dec(v_i_1904_);
if (v___x_1917_ == 0)
{
lean_object* v___x_1919_; 
lean_dec(v___y_1908_);
lean_dec(v_e_1905_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1916_);
v___x_1919_ = v___x_1914_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1916_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
else
{
uint8_t v___x_1921_; 
v___x_1921_ = lean_nat_dec_lt(v___y_1908_, v_e_1905_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1923_; 
lean_dec(v___y_1908_);
lean_dec(v_e_1905_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1916_);
v___x_1923_ = v___x_1914_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1916_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
lean_del_object(v___x_1914_);
v___x_1925_ = lean_unsigned_to_nat(1u);
v___x_1926_ = lean_nat_add(v___y_1908_, v___x_1925_);
lean_dec(v___y_1908_);
v_i_1904_ = v___x_1926_;
v_acc_1906_ = v___x_1916_;
goto _start;
}
}
}
}
}
v___jp_1929_:
{
uint8_t v___x_1931_; 
v___x_1931_ = lean_nat_dec_le(v_i_1904_, v___y_1930_);
if (v___x_1931_ == 0)
{
lean_dec(v___y_1930_);
lean_inc(v_i_1904_);
v___y_1908_ = v_i_1904_;
goto v___jp_1907_;
}
else
{
lean_object* v___x_1932_; uint8_t v___x_1933_; 
v___x_1932_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_1933_ = lean_nat_dec_lt(v___y_1930_, v___x_1932_);
if (v___x_1933_ == 0)
{
lean_dec(v___y_1930_);
lean_inc(v_i_1904_);
v___y_1908_ = v_i_1904_;
goto v___jp_1907_;
}
else
{
size_t v___x_1934_; size_t v___x_1935_; size_t v___x_1936_; lean_object* v___x_1937_; 
v___x_1934_ = lean_usize_of_nat(v_i_1904_);
v___x_1935_ = lean_usize_of_nat(v___y_1930_);
lean_dec(v___y_1930_);
v___x_1936_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1903_, v___x_1934_, v___x_1935_);
v___x_1937_ = lean_usize_to_nat(v___x_1936_);
v___y_1908_ = v___x_1937_;
goto v___jp_1907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom___boxed(lean_object* v_a_1940_, lean_object* v_i_1941_, lean_object* v_e_1942_, lean_object* v_acc_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_1940_, v_i_1941_, v_e_1942_, v_acc_1943_);
lean_dec_ref(v_a_1940_);
return v_res_1944_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(lean_object* v_a_1945_, size_t v_i_1946_, size_t v_stop_1947_, lean_object* v_hs_1948_){
_start:
{
size_t v___x_1949_; 
v___x_1949_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___redArg(v_a_1945_, v_i_1946_, v_stop_1947_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0___boxed(lean_object* v_a_1950_, lean_object* v_i_1951_, lean_object* v_stop_1952_, lean_object* v_hs_1953_){
_start:
{
size_t v_i_boxed_1954_; size_t v_stop_boxed_1955_; size_t v_res_1956_; lean_object* v_r_1957_; 
v_i_boxed_1954_ = lean_unbox_usize(v_i_1951_);
lean_dec(v_i_1951_);
v_stop_boxed_1955_ = lean_unbox_usize(v_stop_1952_);
lean_dec(v_stop_1952_);
v_res_1956_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom_spec__0(v_a_1950_, v_i_boxed_1954_, v_stop_boxed_1955_, v_hs_1953_);
lean_dec_ref(v_a_1950_);
v_r_1957_ = lean_box_usize(v_res_1956_);
return v_r_1957_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(lean_object* v_a_1958_, size_t v_i_1959_, size_t v_stop_1960_){
_start:
{
uint8_t v___x_1961_; 
v___x_1961_ = lean_usize_dec_lt(v_i_1959_, v_stop_1960_);
if (v___x_1961_ == 0)
{
return v_i_1959_;
}
else
{
uint8_t v___x_1962_; uint8_t v___x_1963_; uint8_t v___x_1964_; 
v___x_1962_ = lean_byte_array_uget(v_a_1958_, v_i_1959_);
v___x_1963_ = 38;
v___x_1964_ = lean_uint8_dec_eq(v___x_1962_, v___x_1963_);
if (v___x_1964_ == 0)
{
size_t v___x_1965_; size_t v___x_1966_; 
v___x_1965_ = ((size_t)1ULL);
v___x_1966_ = lean_usize_add(v_i_1959_, v___x_1965_);
v_i_1959_ = v___x_1966_;
goto _start;
}
else
{
return v_i_1959_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg___boxed(lean_object* v_a_1968_, lean_object* v_i_1969_, lean_object* v_stop_1970_){
_start:
{
size_t v_i_boxed_1971_; size_t v_stop_boxed_1972_; size_t v_res_1973_; lean_object* v_r_1974_; 
v_i_boxed_1971_ = lean_unbox_usize(v_i_1969_);
lean_dec(v_i_1969_);
v_stop_boxed_1972_ = lean_unbox_usize(v_stop_1970_);
lean_dec(v_stop_1970_);
v_res_1973_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1968_, v_i_boxed_1971_, v_stop_boxed_1972_);
lean_dec_ref(v_a_1968_);
v_r_1974_ = lean_box_usize(v_res_1973_);
return v_r_1974_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(lean_object* v_a_1975_, size_t v_i_1976_, size_t v_stop_1977_){
_start:
{
uint8_t v___x_1978_; 
v___x_1978_ = lean_usize_dec_lt(v_i_1976_, v_stop_1977_);
if (v___x_1978_ == 0)
{
return v_i_1976_;
}
else
{
uint8_t v___x_1979_; uint8_t v___x_1980_; uint8_t v___x_1981_; 
v___x_1979_ = lean_byte_array_uget(v_a_1975_, v_i_1976_);
v___x_1980_ = 61;
v___x_1981_ = lean_uint8_dec_eq(v___x_1979_, v___x_1980_);
if (v___x_1981_ == 0)
{
size_t v___x_1982_; size_t v___x_1983_; 
v___x_1982_ = ((size_t)1ULL);
v___x_1983_ = lean_usize_add(v_i_1976_, v___x_1982_);
v_i_1976_ = v___x_1983_;
goto _start;
}
else
{
return v_i_1976_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg___boxed(lean_object* v_a_1985_, lean_object* v_i_1986_, lean_object* v_stop_1987_){
_start:
{
size_t v_i_boxed_1988_; size_t v_stop_boxed_1989_; size_t v_res_1990_; lean_object* v_r_1991_; 
v_i_boxed_1988_ = lean_unbox_usize(v_i_1986_);
lean_dec(v_i_1986_);
v_stop_boxed_1989_ = lean_unbox_usize(v_stop_1987_);
lean_dec(v_stop_1987_);
v_res_1990_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1985_, v_i_boxed_1988_, v_stop_boxed_1989_);
lean_dec_ref(v_a_1985_);
v_r_1991_ = lean_box_usize(v_res_1990_);
return v_r_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(lean_object* v_a_1992_, lean_object* v_i_1993_, lean_object* v_e_1994_, lean_object* v_acc_1995_){
_start:
{
lean_object* v___y_1997_; lean_object* v___y_1998_; lean_object* v_value_1999_; lean_object* v___y_2009_; lean_object* v___y_2010_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2033_; lean_object* v___y_2037_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = lean_byte_array_size(v_a_1992_);
v___x_2046_ = lean_nat_dec_le(v_e_1994_, v___x_2045_);
if (v___x_2046_ == 0)
{
v___y_2037_ = v___x_2045_;
goto v___jp_2036_;
}
else
{
lean_inc(v_e_1994_);
v___y_2037_ = v_e_1994_;
goto v___jp_2036_;
}
v___jp_1996_:
{
lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_2000_ = l_Std_Http_URI_Query_insertEncoded(v_acc_1995_, v___y_1997_, v_value_1999_);
v___x_2001_ = lean_nat_dec_le(v_i_1993_, v___y_1998_);
lean_dec(v_i_1993_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; 
lean_dec(v___y_1998_);
lean_dec(v_e_1994_);
v___x_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2000_);
return v___x_2002_;
}
else
{
uint8_t v___x_2003_; 
v___x_2003_ = lean_nat_dec_lt(v___y_1998_, v_e_1994_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; 
lean_dec(v___y_1998_);
lean_dec(v_e_1994_);
v___x_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2000_);
return v___x_2004_;
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = lean_unsigned_to_nat(1u);
v___x_2006_ = lean_nat_add(v___y_1998_, v___x_2005_);
lean_dec(v___y_1998_);
v_i_1993_ = v___x_2006_;
v_acc_1995_ = v___x_2000_;
goto _start;
}
}
}
v___jp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; 
lean_inc(v_i_1993_);
v___x_2011_ = l_ByteArray_extract(v_a_1992_, v_i_1993_, v___y_2010_);
v___x_2012_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2011_);
if (lean_obj_tag(v___x_2012_) == 0)
{
lean_object* v___x_2013_; 
lean_dec(v___y_2010_);
lean_dec(v___y_2009_);
lean_dec_ref(v_acc_1995_);
lean_dec(v_e_1994_);
lean_dec(v_i_1993_);
v___x_2013_ = lean_box(0);
return v___x_2013_;
}
else
{
lean_object* v_val_2014_; uint8_t v___x_2015_; 
v_val_2014_ = lean_ctor_get(v___x_2012_, 0);
lean_inc(v_val_2014_);
lean_dec_ref_known(v___x_2012_, 1);
v___x_2015_ = lean_nat_dec_lt(v___y_2010_, v___y_2009_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; 
lean_dec(v___y_2010_);
v___x_2016_ = lean_box(0);
v___y_1997_ = v_val_2014_;
v___y_1998_ = v___y_2009_;
v_value_1999_ = v___x_2016_;
goto v___jp_1996_;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2017_ = lean_unsigned_to_nat(1u);
v___x_2018_ = lean_nat_add(v___y_2010_, v___x_2017_);
lean_dec(v___y_2010_);
v___x_2019_ = l_ByteArray_extract(v_a_1992_, v___x_2018_, v___y_2009_);
v___x_2020_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(v___x_2019_);
if (lean_obj_tag(v___x_2020_) == 0)
{
lean_object* v___x_2021_; 
lean_dec(v_val_2014_);
lean_dec(v___y_2009_);
lean_dec_ref(v_acc_1995_);
lean_dec(v_e_1994_);
lean_dec(v_i_1993_);
v___x_2021_ = lean_box(0);
return v___x_2021_;
}
else
{
v___y_1997_ = v_val_2014_;
v___y_1998_ = v___y_2009_;
v_value_1999_ = v___x_2020_;
goto v___jp_1996_;
}
}
}
}
v___jp_2022_:
{
uint8_t v___x_2025_; 
v___x_2025_ = lean_nat_dec_le(v_i_1993_, v___y_2024_);
if (v___x_2025_ == 0)
{
lean_dec(v___y_2024_);
lean_inc(v_i_1993_);
v___y_2009_ = v___y_2023_;
v___y_2010_ = v_i_1993_;
goto v___jp_2008_;
}
else
{
lean_object* v___x_2026_; uint8_t v___x_2027_; 
v___x_2026_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2027_ = lean_nat_dec_lt(v___y_2024_, v___x_2026_);
if (v___x_2027_ == 0)
{
lean_dec(v___y_2024_);
lean_inc(v_i_1993_);
v___y_2009_ = v___y_2023_;
v___y_2010_ = v_i_1993_;
goto v___jp_2008_;
}
else
{
size_t v___x_2028_; size_t v___x_2029_; size_t v___x_2030_; lean_object* v___x_2031_; 
v___x_2028_ = lean_usize_of_nat(v_i_1993_);
v___x_2029_ = lean_usize_of_nat(v___y_2024_);
lean_dec(v___y_2024_);
v___x_2030_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_1992_, v___x_2028_, v___x_2029_);
v___x_2031_ = lean_usize_to_nat(v___x_2030_);
v___y_2009_ = v___y_2023_;
v___y_2010_ = v___x_2031_;
goto v___jp_2008_;
}
}
}
v___jp_2032_:
{
lean_object* v___x_2034_; uint8_t v___x_2035_; 
v___x_2034_ = lean_byte_array_size(v_a_1992_);
v___x_2035_ = lean_nat_dec_le(v___y_2033_, v___x_2034_);
if (v___x_2035_ == 0)
{
v___y_2023_ = v___y_2033_;
v___y_2024_ = v___x_2034_;
goto v___jp_2022_;
}
else
{
lean_inc(v___y_2033_);
v___y_2023_ = v___y_2033_;
v___y_2024_ = v___y_2033_;
goto v___jp_2022_;
}
}
v___jp_2036_:
{
uint8_t v___x_2038_; 
v___x_2038_ = lean_nat_dec_le(v_i_1993_, v___y_2037_);
if (v___x_2038_ == 0)
{
lean_dec(v___y_2037_);
lean_inc(v_i_1993_);
v___y_2033_ = v_i_1993_;
goto v___jp_2032_;
}
else
{
lean_object* v___x_2039_; uint8_t v___x_2040_; 
v___x_2039_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2040_ = lean_nat_dec_lt(v___y_2037_, v___x_2039_);
if (v___x_2040_ == 0)
{
lean_dec(v___y_2037_);
lean_inc(v_i_1993_);
v___y_2033_ = v_i_1993_;
goto v___jp_2032_;
}
else
{
size_t v___x_2041_; size_t v___x_2042_; size_t v___x_2043_; lean_object* v___x_2044_; 
v___x_2041_ = lean_usize_of_nat(v_i_1993_);
v___x_2042_ = lean_usize_of_nat(v___y_2037_);
lean_dec(v___y_2037_);
v___x_2043_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_1992_, v___x_2041_, v___x_2042_);
v___x_2044_ = lean_usize_to_nat(v___x_2043_);
v___y_2033_ = v___x_2044_;
goto v___jp_2032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom___boxed(lean_object* v_a_2047_, lean_object* v_i_2048_, lean_object* v_e_2049_, lean_object* v_acc_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2047_, v_i_2048_, v_e_2049_, v_acc_2050_);
lean_dec_ref(v_a_2047_);
return v_res_2051_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(lean_object* v_a_2052_, size_t v_i_2053_, size_t v_stop_2054_, lean_object* v_hs_2055_){
_start:
{
size_t v___x_2056_; 
v___x_2056_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___redArg(v_a_2052_, v_i_2053_, v_stop_2054_);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0___boxed(lean_object* v_a_2057_, lean_object* v_i_2058_, lean_object* v_stop_2059_, lean_object* v_hs_2060_){
_start:
{
size_t v_i_boxed_2061_; size_t v_stop_boxed_2062_; size_t v_res_2063_; lean_object* v_r_2064_; 
v_i_boxed_2061_ = lean_unbox_usize(v_i_2058_);
lean_dec(v_i_2058_);
v_stop_boxed_2062_ = lean_unbox_usize(v_stop_2059_);
lean_dec(v_stop_2059_);
v_res_2063_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__0(v_a_2057_, v_i_boxed_2061_, v_stop_boxed_2062_, v_hs_2060_);
lean_dec_ref(v_a_2057_);
v_r_2064_ = lean_box_usize(v_res_2063_);
return v_r_2064_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(lean_object* v_a_2065_, size_t v_i_2066_, size_t v_stop_2067_, lean_object* v_hs_2068_){
_start:
{
size_t v___x_2069_; 
v___x_2069_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___redArg(v_a_2065_, v_i_2066_, v_stop_2067_);
return v___x_2069_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1___boxed(lean_object* v_a_2070_, lean_object* v_i_2071_, lean_object* v_stop_2072_, lean_object* v_hs_2073_){
_start:
{
size_t v_i_boxed_2074_; size_t v_stop_boxed_2075_; size_t v_res_2076_; lean_object* v_r_2077_; 
v_i_boxed_2074_ = lean_unbox_usize(v_i_2071_);
lean_dec(v_i_2071_);
v_stop_boxed_2075_ = lean_unbox_usize(v_stop_2072_);
lean_dec(v_stop_2072_);
v_res_2076_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom_spec__1(v_a_2070_, v_i_boxed_2074_, v_stop_boxed_2075_, v_hs_2073_);
lean_dec_ref(v_a_2070_);
v_r_2077_ = lean_box_usize(v_res_2076_);
return v_r_2077_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(lean_object* v_xs_2078_, lean_object* v_i_2079_){
_start:
{
lean_object* v___x_2080_; uint8_t v___x_2081_; 
v___x_2080_ = lean_byte_array_size(v_xs_2078_);
v___x_2081_ = lean_nat_dec_lt(v_i_2079_, v___x_2080_);
return v___x_2081_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0___boxed(lean_object* v_xs_2082_, lean_object* v_i_2083_){
_start:
{
uint8_t v_res_2084_; lean_object* v_r_2085_; 
v_res_2084_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_xs_2082_, v_i_2083_);
lean_dec(v_i_2083_);
lean_dec_ref(v_xs_2082_);
v_r_2085_ = lean_box(v_res_2084_);
return v_r_2085_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(lean_object* v_a_2086_, size_t v_i_2087_, size_t v_stop_2088_){
_start:
{
uint8_t v___x_2093_; 
v___x_2093_ = lean_usize_dec_lt(v_i_2087_, v_stop_2088_);
if (v___x_2093_ == 0)
{
return v_i_2087_;
}
else
{
uint8_t v___x_2094_; uint8_t v___x_2146_; uint8_t v___x_2147_; 
v___x_2094_ = lean_byte_array_uget(v_a_2086_, v_i_2087_);
v___x_2146_ = 48;
v___x_2147_ = lean_uint8_dec_le(v___x_2146_, v___x_2094_);
if (v___x_2147_ == 0)
{
goto v___jp_2141_;
}
else
{
uint8_t v___x_2148_; uint8_t v___x_2149_; 
v___x_2148_ = 57;
v___x_2149_ = lean_uint8_dec_le(v___x_2094_, v___x_2148_);
if (v___x_2149_ == 0)
{
goto v___jp_2141_;
}
else
{
goto v___jp_2089_;
}
}
v___jp_2095_:
{
uint8_t v___x_2096_; uint8_t v___x_2097_; 
v___x_2096_ = 45;
v___x_2097_ = lean_uint8_dec_eq(v___x_2094_, v___x_2096_);
if (v___x_2097_ == 0)
{
uint8_t v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = 46;
v___x_2099_ = lean_uint8_dec_eq(v___x_2094_, v___x_2098_);
if (v___x_2099_ == 0)
{
uint8_t v___x_2100_; uint8_t v___x_2101_; 
v___x_2100_ = 95;
v___x_2101_ = lean_uint8_dec_eq(v___x_2094_, v___x_2100_);
if (v___x_2101_ == 0)
{
uint8_t v___x_2102_; uint8_t v___x_2103_; 
v___x_2102_ = 126;
v___x_2103_ = lean_uint8_dec_eq(v___x_2094_, v___x_2102_);
if (v___x_2103_ == 0)
{
uint8_t v___x_2104_; uint8_t v___x_2105_; 
v___x_2104_ = 33;
v___x_2105_ = lean_uint8_dec_eq(v___x_2094_, v___x_2104_);
if (v___x_2105_ == 0)
{
uint8_t v___x_2106_; uint8_t v___x_2107_; 
v___x_2106_ = 36;
v___x_2107_ = lean_uint8_dec_eq(v___x_2094_, v___x_2106_);
if (v___x_2107_ == 0)
{
uint8_t v___x_2108_; uint8_t v___x_2109_; 
v___x_2108_ = 38;
v___x_2109_ = lean_uint8_dec_eq(v___x_2094_, v___x_2108_);
if (v___x_2109_ == 0)
{
uint8_t v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = 39;
v___x_2111_ = lean_uint8_dec_eq(v___x_2094_, v___x_2110_);
if (v___x_2111_ == 0)
{
uint8_t v___x_2112_; uint8_t v___x_2113_; 
v___x_2112_ = 40;
v___x_2113_ = lean_uint8_dec_eq(v___x_2094_, v___x_2112_);
if (v___x_2113_ == 0)
{
uint8_t v___x_2114_; uint8_t v___x_2115_; 
v___x_2114_ = 41;
v___x_2115_ = lean_uint8_dec_eq(v___x_2094_, v___x_2114_);
if (v___x_2115_ == 0)
{
uint8_t v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = 42;
v___x_2117_ = lean_uint8_dec_eq(v___x_2094_, v___x_2116_);
if (v___x_2117_ == 0)
{
uint8_t v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = 43;
v___x_2119_ = lean_uint8_dec_eq(v___x_2094_, v___x_2118_);
if (v___x_2119_ == 0)
{
uint8_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2120_ = 44;
v___x_2121_ = lean_uint8_dec_eq(v___x_2094_, v___x_2120_);
if (v___x_2121_ == 0)
{
uint8_t v___x_2122_; uint8_t v___x_2123_; 
v___x_2122_ = 59;
v___x_2123_ = lean_uint8_dec_eq(v___x_2094_, v___x_2122_);
if (v___x_2123_ == 0)
{
uint8_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2124_ = 61;
v___x_2125_ = lean_uint8_dec_eq(v___x_2094_, v___x_2124_);
if (v___x_2125_ == 0)
{
uint8_t v___x_2126_; uint8_t v___x_2127_; 
v___x_2126_ = 58;
v___x_2127_ = lean_uint8_dec_eq(v___x_2094_, v___x_2126_);
if (v___x_2127_ == 0)
{
uint8_t v___x_2128_; uint8_t v___x_2129_; 
v___x_2128_ = 64;
v___x_2129_ = lean_uint8_dec_eq(v___x_2094_, v___x_2128_);
if (v___x_2129_ == 0)
{
uint8_t v___x_2130_; uint8_t v___x_2131_; 
v___x_2130_ = 47;
v___x_2131_ = lean_uint8_dec_eq(v___x_2094_, v___x_2130_);
if (v___x_2131_ == 0)
{
uint8_t v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = 63;
v___x_2133_ = lean_uint8_dec_eq(v___x_2094_, v___x_2132_);
if (v___x_2133_ == 0)
{
uint8_t v___x_2134_; uint8_t v___x_2135_; 
v___x_2134_ = 37;
v___x_2135_ = lean_uint8_dec_eq(v___x_2094_, v___x_2134_);
if (v___x_2135_ == 0)
{
return v_i_2087_;
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
else
{
goto v___jp_2089_;
}
}
v___jp_2136_:
{
uint8_t v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = 65;
v___x_2138_ = lean_uint8_dec_le(v___x_2137_, v___x_2094_);
if (v___x_2138_ == 0)
{
goto v___jp_2095_;
}
else
{
uint8_t v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = 90;
v___x_2140_ = lean_uint8_dec_le(v___x_2094_, v___x_2139_);
if (v___x_2140_ == 0)
{
goto v___jp_2095_;
}
else
{
goto v___jp_2089_;
}
}
}
v___jp_2141_:
{
uint8_t v___x_2142_; uint8_t v___x_2143_; 
v___x_2142_ = 97;
v___x_2143_ = lean_uint8_dec_le(v___x_2142_, v___x_2094_);
if (v___x_2143_ == 0)
{
goto v___jp_2136_;
}
else
{
uint8_t v___x_2144_; uint8_t v___x_2145_; 
v___x_2144_ = 122;
v___x_2145_ = lean_uint8_dec_le(v___x_2094_, v___x_2144_);
if (v___x_2145_ == 0)
{
goto v___jp_2136_;
}
else
{
goto v___jp_2089_;
}
}
}
}
v___jp_2089_:
{
size_t v___x_2090_; size_t v___x_2091_; 
v___x_2090_ = ((size_t)1ULL);
v___x_2091_ = lean_usize_add(v_i_2087_, v___x_2090_);
v_i_2087_ = v___x_2091_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg___boxed(lean_object* v_a_2150_, lean_object* v_i_2151_, lean_object* v_stop_2152_){
_start:
{
size_t v_i_boxed_2153_; size_t v_stop_boxed_2154_; size_t v_res_2155_; lean_object* v_r_2156_; 
v_i_boxed_2153_ = lean_unbox_usize(v_i_2151_);
lean_dec(v_i_2151_);
v_stop_boxed_2154_ = lean_unbox_usize(v_stop_2152_);
lean_dec(v_stop_2152_);
v_res_2155_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2150_, v_i_boxed_2153_, v_stop_boxed_2154_);
lean_dec_ref(v_a_2150_);
v_r_2156_ = lean_box_usize(v_res_2155_);
return v_r_2156_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(lean_object* v_a_2157_, size_t v_i_2158_, size_t v_stop_2159_){
_start:
{
uint8_t v___x_2164_; 
v___x_2164_ = lean_usize_dec_lt(v_i_2158_, v_stop_2159_);
if (v___x_2164_ == 0)
{
return v_i_2158_;
}
else
{
uint8_t v___x_2165_; uint8_t v___x_2215_; uint8_t v___x_2216_; 
v___x_2165_ = lean_byte_array_uget(v_a_2157_, v_i_2158_);
v___x_2215_ = 48;
v___x_2216_ = lean_uint8_dec_le(v___x_2215_, v___x_2165_);
if (v___x_2216_ == 0)
{
goto v___jp_2210_;
}
else
{
uint8_t v___x_2217_; uint8_t v___x_2218_; 
v___x_2217_ = 57;
v___x_2218_ = lean_uint8_dec_le(v___x_2165_, v___x_2217_);
if (v___x_2218_ == 0)
{
goto v___jp_2210_;
}
else
{
goto v___jp_2160_;
}
}
v___jp_2166_:
{
uint8_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = 45;
v___x_2168_ = lean_uint8_dec_eq(v___x_2165_, v___x_2167_);
if (v___x_2168_ == 0)
{
uint8_t v___x_2169_; uint8_t v___x_2170_; 
v___x_2169_ = 46;
v___x_2170_ = lean_uint8_dec_eq(v___x_2165_, v___x_2169_);
if (v___x_2170_ == 0)
{
uint8_t v___x_2171_; uint8_t v___x_2172_; 
v___x_2171_ = 95;
v___x_2172_ = lean_uint8_dec_eq(v___x_2165_, v___x_2171_);
if (v___x_2172_ == 0)
{
uint8_t v___x_2173_; uint8_t v___x_2174_; 
v___x_2173_ = 126;
v___x_2174_ = lean_uint8_dec_eq(v___x_2165_, v___x_2173_);
if (v___x_2174_ == 0)
{
uint8_t v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = 33;
v___x_2176_ = lean_uint8_dec_eq(v___x_2165_, v___x_2175_);
if (v___x_2176_ == 0)
{
uint8_t v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = 36;
v___x_2178_ = lean_uint8_dec_eq(v___x_2165_, v___x_2177_);
if (v___x_2178_ == 0)
{
uint8_t v___x_2179_; uint8_t v___x_2180_; 
v___x_2179_ = 38;
v___x_2180_ = lean_uint8_dec_eq(v___x_2165_, v___x_2179_);
if (v___x_2180_ == 0)
{
uint8_t v___x_2181_; uint8_t v___x_2182_; 
v___x_2181_ = 39;
v___x_2182_ = lean_uint8_dec_eq(v___x_2165_, v___x_2181_);
if (v___x_2182_ == 0)
{
uint8_t v___x_2183_; uint8_t v___x_2184_; 
v___x_2183_ = 40;
v___x_2184_ = lean_uint8_dec_eq(v___x_2165_, v___x_2183_);
if (v___x_2184_ == 0)
{
uint8_t v___x_2185_; uint8_t v___x_2186_; 
v___x_2185_ = 41;
v___x_2186_ = lean_uint8_dec_eq(v___x_2165_, v___x_2185_);
if (v___x_2186_ == 0)
{
uint8_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2187_ = 42;
v___x_2188_ = lean_uint8_dec_eq(v___x_2165_, v___x_2187_);
if (v___x_2188_ == 0)
{
uint8_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = 43;
v___x_2190_ = lean_uint8_dec_eq(v___x_2165_, v___x_2189_);
if (v___x_2190_ == 0)
{
uint8_t v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = 44;
v___x_2192_ = lean_uint8_dec_eq(v___x_2165_, v___x_2191_);
if (v___x_2192_ == 0)
{
uint8_t v___x_2193_; uint8_t v___x_2194_; 
v___x_2193_ = 59;
v___x_2194_ = lean_uint8_dec_eq(v___x_2165_, v___x_2193_);
if (v___x_2194_ == 0)
{
uint8_t v___x_2195_; uint8_t v___x_2196_; 
v___x_2195_ = 61;
v___x_2196_ = lean_uint8_dec_eq(v___x_2165_, v___x_2195_);
if (v___x_2196_ == 0)
{
uint8_t v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = 58;
v___x_2198_ = lean_uint8_dec_eq(v___x_2165_, v___x_2197_);
if (v___x_2198_ == 0)
{
uint8_t v___x_2199_; uint8_t v___x_2200_; 
v___x_2199_ = 64;
v___x_2200_ = lean_uint8_dec_eq(v___x_2165_, v___x_2199_);
if (v___x_2200_ == 0)
{
uint8_t v___x_2201_; uint8_t v___x_2202_; 
v___x_2201_ = 37;
v___x_2202_ = lean_uint8_dec_eq(v___x_2165_, v___x_2201_);
if (v___x_2202_ == 0)
{
uint8_t v___x_2203_; uint8_t v___x_2204_; 
v___x_2203_ = 47;
v___x_2204_ = lean_uint8_dec_eq(v___x_2165_, v___x_2203_);
if (v___x_2204_ == 0)
{
return v_i_2158_;
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
else
{
goto v___jp_2160_;
}
}
v___jp_2205_:
{
uint8_t v___x_2206_; uint8_t v___x_2207_; 
v___x_2206_ = 65;
v___x_2207_ = lean_uint8_dec_le(v___x_2206_, v___x_2165_);
if (v___x_2207_ == 0)
{
goto v___jp_2166_;
}
else
{
uint8_t v___x_2208_; uint8_t v___x_2209_; 
v___x_2208_ = 90;
v___x_2209_ = lean_uint8_dec_le(v___x_2165_, v___x_2208_);
if (v___x_2209_ == 0)
{
goto v___jp_2166_;
}
else
{
goto v___jp_2160_;
}
}
}
v___jp_2210_:
{
uint8_t v___x_2211_; uint8_t v___x_2212_; 
v___x_2211_ = 97;
v___x_2212_ = lean_uint8_dec_le(v___x_2211_, v___x_2165_);
if (v___x_2212_ == 0)
{
goto v___jp_2205_;
}
else
{
uint8_t v___x_2213_; uint8_t v___x_2214_; 
v___x_2213_ = 122;
v___x_2214_ = lean_uint8_dec_le(v___x_2165_, v___x_2213_);
if (v___x_2214_ == 0)
{
goto v___jp_2205_;
}
else
{
goto v___jp_2160_;
}
}
}
}
v___jp_2160_:
{
size_t v___x_2161_; size_t v___x_2162_; 
v___x_2161_ = ((size_t)1ULL);
v___x_2162_ = lean_usize_add(v_i_2158_, v___x_2161_);
v_i_2158_ = v___x_2162_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg___boxed(lean_object* v_a_2219_, lean_object* v_i_2220_, lean_object* v_stop_2221_){
_start:
{
size_t v_i_boxed_2222_; size_t v_stop_boxed_2223_; size_t v_res_2224_; lean_object* v_r_2225_; 
v_i_boxed_2222_ = lean_unbox_usize(v_i_2220_);
lean_dec(v_i_2220_);
v_stop_boxed_2223_ = lean_unbox_usize(v_stop_2221_);
lean_dec(v_stop_2221_);
v_res_2224_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2219_, v_i_boxed_2222_, v_stop_boxed_2223_);
lean_dec_ref(v_a_2219_);
v_r_2225_ = lean_box_usize(v_res_2224_);
return v_r_2225_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0(void){
_start:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2226_ = l_Std_Http_URI_Query_empty;
v___x_2227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2226_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(lean_object* v_a_2236_, lean_object* v_start_2237_, lean_object* v_stop_2238_){
_start:
{
lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; uint8_t v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v_segments_2284_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2307_; uint8_t v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2319_; uint8_t v___x_2327_; 
v___x_2327_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2236_, v_start_2237_);
if (v___x_2327_ == 0)
{
lean_object* v___x_2328_; 
v___x_2328_ = lean_box(0);
v___y_2319_ = v___x_2328_;
goto v___jp_2318_;
}
else
{
uint8_t v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2329_ = lean_byte_array_fget(v_a_2236_, v_start_2237_);
v___x_2330_ = lean_box(v___x_2329_);
v___x_2331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
v___y_2319_ = v___x_2331_;
goto v___jp_2318_;
}
v___jp_2239_:
{
uint8_t v___x_2244_; 
v___x_2244_ = lean_nat_dec_eq(v___y_2243_, v_stop_2238_);
lean_dec(v___y_2243_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2245_; 
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2240_);
lean_dec(v_stop_2238_);
v___x_2245_ = lean_box(0);
return v___x_2245_;
}
else
{
lean_object* v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = lean_nat_add(v___y_2242_, v___y_2241_);
lean_dec(v___y_2242_);
v___x_2247_ = lean_nat_dec_eq(v___x_2246_, v_stop_2238_);
if (v___x_2247_ == 0)
{
lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2248_ = l_Std_Http_URI_Query_empty;
v___x_2249_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_paramsFrom(v_a_2236_, v___x_2246_, v_stop_2238_, v___x_2248_);
if (lean_obj_tag(v___x_2249_) == 0)
{
lean_object* v___x_2250_; 
lean_dec_ref(v___y_2240_);
v___x_2250_ = lean_box(0);
return v___x_2250_;
}
else
{
lean_object* v___x_2251_; lean_object* v___x_2252_; 
v___x_2251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___y_2240_);
lean_ctor_set(v___x_2251_, 1, v___x_2249_);
v___x_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
return v___x_2252_;
}
}
else
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
lean_dec(v___x_2246_);
lean_dec(v_stop_2238_);
v___x_2253_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__0);
v___x_2254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2254_, 0, v___y_2240_);
lean_ctor_set(v___x_2254_, 1, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
return v___x_2255_;
}
}
}
v___jp_2256_:
{
uint8_t v___x_2262_; 
v___x_2262_ = lean_nat_dec_le(v___y_2258_, v___y_2261_);
if (v___x_2262_ == 0)
{
lean_dec(v___y_2261_);
v___y_2240_ = v___y_2257_;
v___y_2241_ = v___y_2260_;
v___y_2242_ = v___y_2259_;
v___y_2243_ = v___y_2258_;
goto v___jp_2239_;
}
else
{
lean_object* v___x_2263_; uint8_t v___x_2264_; 
v___x_2263_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2264_ = lean_nat_dec_lt(v___y_2261_, v___x_2263_);
if (v___x_2264_ == 0)
{
lean_dec(v___y_2261_);
v___y_2240_ = v___y_2257_;
v___y_2241_ = v___y_2260_;
v___y_2242_ = v___y_2259_;
v___y_2243_ = v___y_2258_;
goto v___jp_2239_;
}
else
{
size_t v___x_2265_; size_t v___x_2266_; size_t v___x_2267_; lean_object* v___x_2268_; 
v___x_2265_ = lean_usize_of_nat(v___y_2258_);
lean_dec(v___y_2258_);
v___x_2266_ = lean_usize_of_nat(v___y_2261_);
lean_dec(v___y_2261_);
v___x_2267_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2236_, v___x_2265_, v___x_2266_);
v___x_2268_ = lean_usize_to_nat(v___x_2267_);
v___y_2240_ = v___y_2257_;
v___y_2241_ = v___y_2260_;
v___y_2242_ = v___y_2259_;
v___y_2243_ = v___x_2268_;
goto v___jp_2239_;
}
}
}
v___jp_2269_:
{
lean_object* v___x_2274_; uint8_t v___x_2275_; 
v___x_2274_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__1));
v___x_2275_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2273_, v___x_2274_);
lean_dec(v___y_2273_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; 
lean_dec(v___y_2272_);
lean_dec_ref(v___y_2270_);
lean_dec(v_stop_2238_);
v___x_2276_ = lean_box(0);
return v___x_2276_;
}
else
{
lean_object* v___x_2277_; lean_object* v___x_2278_; uint8_t v___x_2279_; 
v___x_2277_ = lean_nat_add(v___y_2272_, v___y_2271_);
v___x_2278_ = lean_byte_array_size(v_a_2236_);
v___x_2279_ = lean_nat_dec_le(v_stop_2238_, v___x_2278_);
if (v___x_2279_ == 0)
{
v___y_2257_ = v___y_2270_;
v___y_2258_ = v___x_2277_;
v___y_2259_ = v___y_2272_;
v___y_2260_ = v___y_2271_;
v___y_2261_ = v___x_2278_;
goto v___jp_2256_;
}
else
{
lean_inc(v_stop_2238_);
v___y_2257_ = v___y_2270_;
v___y_2258_ = v___x_2277_;
v___y_2259_ = v___y_2272_;
v___y_2260_ = v___y_2271_;
v___y_2261_ = v_stop_2238_;
goto v___jp_2256_;
}
}
}
v___jp_2280_:
{
lean_object* v___x_2285_; uint8_t v___x_2286_; 
v___x_2285_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2285_, 0, v_segments_2284_);
lean_ctor_set_uint8(v___x_2285_, sizeof(void*)*1, v___y_2281_);
v___x_2286_ = lean_nat_dec_eq(v___y_2282_, v_stop_2238_);
if (v___x_2286_ == 0)
{
uint8_t v___x_2287_; 
v___x_2287_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_a_2236_, v___y_2282_);
if (v___x_2287_ == 0)
{
lean_object* v___x_2288_; 
v___x_2288_ = lean_box(0);
v___y_2270_ = v___x_2285_;
v___y_2271_ = v___y_2283_;
v___y_2272_ = v___y_2282_;
v___y_2273_ = v___x_2288_;
goto v___jp_2269_;
}
else
{
uint8_t v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___x_2289_ = lean_byte_array_fget(v_a_2236_, v___y_2282_);
v___x_2290_ = lean_box(v___x_2289_);
v___x_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2290_);
v___y_2270_ = v___x_2285_;
v___y_2271_ = v___y_2283_;
v___y_2272_ = v___y_2282_;
v___y_2273_ = v___x_2291_;
goto v___jp_2269_;
}
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
lean_dec(v___y_2282_);
lean_dec(v_stop_2238_);
v___x_2292_ = lean_box(0);
v___x_2293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2293_, 0, v___x_2285_);
lean_ctor_set(v___x_2293_, 1, v___x_2292_);
v___x_2294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2293_);
return v___x_2294_;
}
}
v___jp_2295_:
{
uint8_t v___x_2300_; 
v___x_2300_ = lean_nat_dec_eq(v___y_2299_, v___y_2296_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2301_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
lean_inc(v___y_2299_);
v___x_2302_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_segmentsFrom(v_a_2236_, v___y_2296_, v___y_2299_, v___x_2301_);
if (lean_obj_tag(v___x_2302_) == 0)
{
lean_object* v___x_2303_; 
lean_dec(v___y_2299_);
lean_dec(v_stop_2238_);
v___x_2303_ = lean_box(0);
return v___x_2303_;
}
else
{
lean_object* v_val_2304_; 
v_val_2304_ = lean_ctor_get(v___x_2302_, 0);
lean_inc(v_val_2304_);
lean_dec_ref_known(v___x_2302_, 1);
v___y_2281_ = v___y_2297_;
v___y_2282_ = v___y_2299_;
v___y_2283_ = v___y_2298_;
v_segments_2284_ = v_val_2304_;
goto v___jp_2280_;
}
}
else
{
lean_object* v___x_2305_; 
lean_dec(v___y_2296_);
v___x_2305_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__2));
v___y_2281_ = v___y_2297_;
v___y_2282_ = v___y_2299_;
v___y_2283_ = v___y_2298_;
v_segments_2284_ = v___x_2305_;
goto v___jp_2280_;
}
}
v___jp_2306_:
{
uint8_t v___x_2311_; 
v___x_2311_ = lean_nat_dec_le(v___y_2307_, v___y_2310_);
if (v___x_2311_ == 0)
{
lean_dec(v___y_2310_);
lean_inc(v___y_2307_);
v___y_2296_ = v___y_2307_;
v___y_2297_ = v___y_2308_;
v___y_2298_ = v___y_2309_;
v___y_2299_ = v___y_2307_;
goto v___jp_2295_;
}
else
{
lean_object* v___x_2312_; uint8_t v___x_2313_; 
v___x_2312_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2313_ = lean_nat_dec_lt(v___y_2310_, v___x_2312_);
if (v___x_2313_ == 0)
{
lean_dec(v___y_2310_);
lean_inc(v___y_2307_);
v___y_2296_ = v___y_2307_;
v___y_2297_ = v___y_2308_;
v___y_2298_ = v___y_2309_;
v___y_2299_ = v___y_2307_;
goto v___jp_2295_;
}
else
{
size_t v___x_2314_; size_t v___x_2315_; size_t v___x_2316_; lean_object* v___x_2317_; 
v___x_2314_ = lean_usize_of_nat(v___y_2307_);
v___x_2315_ = lean_usize_of_nat(v___y_2310_);
lean_dec(v___y_2310_);
v___x_2316_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2236_, v___x_2314_, v___x_2315_);
v___x_2317_ = lean_usize_to_nat(v___x_2316_);
v___y_2296_ = v___y_2307_;
v___y_2297_ = v___y_2308_;
v___y_2298_ = v___y_2309_;
v___y_2299_ = v___x_2317_;
goto v___jp_2295_;
}
}
}
v___jp_2318_:
{
lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2320_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___closed__3));
v___x_2321_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_2319_, v___x_2320_);
lean_dec(v___y_2319_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2322_; 
lean_dec(v_stop_2238_);
v___x_2322_ = lean_box(0);
return v___x_2322_;
}
else
{
lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v___x_2323_ = lean_unsigned_to_nat(1u);
v___x_2324_ = lean_nat_add(v_start_2237_, v___x_2323_);
v___x_2325_ = lean_byte_array_size(v_a_2236_);
v___x_2326_ = lean_nat_dec_le(v_stop_2238_, v___x_2325_);
if (v___x_2326_ == 0)
{
v___y_2307_ = v___x_2324_;
v___y_2308_ = v___x_2321_;
v___y_2309_ = v___x_2323_;
v___y_2310_ = v___x_2325_;
goto v___jp_2306_;
}
else
{
lean_inc(v_stop_2238_);
v___y_2307_ = v___x_2324_;
v___y_2308_ = v___x_2321_;
v___y_2309_ = v___x_2323_;
v___y_2310_ = v_stop_2238_;
goto v___jp_2306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___boxed(lean_object* v_a_2332_, lean_object* v_start_2333_, lean_object* v_stop_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_a_2332_, v_start_2333_, v_stop_2334_);
lean_dec(v_start_2333_);
lean_dec_ref(v_a_2332_);
return v_res_2335_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(lean_object* v_a_2336_, size_t v_i_2337_, size_t v_stop_2338_, lean_object* v_hs_2339_){
_start:
{
size_t v___x_2340_; 
v___x_2340_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___redArg(v_a_2336_, v_i_2337_, v_stop_2338_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0___boxed(lean_object* v_a_2341_, lean_object* v_i_2342_, lean_object* v_stop_2343_, lean_object* v_hs_2344_){
_start:
{
size_t v_i_boxed_2345_; size_t v_stop_boxed_2346_; size_t v_res_2347_; lean_object* v_r_2348_; 
v_i_boxed_2345_ = lean_unbox_usize(v_i_2342_);
lean_dec(v_i_2342_);
v_stop_boxed_2346_ = lean_unbox_usize(v_stop_2343_);
lean_dec(v_stop_2343_);
v_res_2347_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__0(v_a_2341_, v_i_boxed_2345_, v_stop_boxed_2346_, v_hs_2344_);
lean_dec_ref(v_a_2341_);
v_r_2348_ = lean_box_usize(v_res_2347_);
return v_r_2348_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(lean_object* v_a_2349_, size_t v_i_2350_, size_t v_stop_2351_, lean_object* v_hs_2352_){
_start:
{
size_t v___x_2353_; 
v___x_2353_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___redArg(v_a_2349_, v_i_2350_, v_stop_2351_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1___boxed(lean_object* v_a_2354_, lean_object* v_i_2355_, lean_object* v_stop_2356_, lean_object* v_hs_2357_){
_start:
{
size_t v_i_boxed_2358_; size_t v_stop_boxed_2359_; size_t v_res_2360_; lean_object* v_r_2361_; 
v_i_boxed_2358_ = lean_unbox_usize(v_i_2355_);
lean_dec(v_i_2355_);
v_stop_boxed_2359_ = lean_unbox_usize(v_stop_2356_);
lean_dec(v_stop_2356_);
v_res_2360_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f_spec__1(v_a_2354_, v_i_boxed_2358_, v_stop_boxed_2359_, v_hs_2357_);
lean_dec_ref(v_a_2354_);
v_r_2361_ = lean_box_usize(v_res_2360_);
return v_r_2361_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(lean_object* v_limits_2362_){
_start:
{
lean_object* v_maxUriLength_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; 
v_maxUriLength_2363_ = lean_ctor_get(v_limits_2362_, 4);
v___x_2364_ = lean_unsigned_to_nat(253u);
lean_inc_n(v_maxUriLength_2363_, 8);
v___x_2365_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2365_, 0, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
lean_ctor_set(v___x_2365_, 2, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 3, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 4, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 5, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 6, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 7, v_maxUriLength_2363_);
lean_ctor_set(v___x_2365_, 8, v_maxUriLength_2363_);
return v___x_2365_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig___boxed(lean_object* v_limits_2366_){
_start:
{
lean_object* v_res_2367_; 
v_res_2367_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2366_);
lean_dec_ref(v_limits_2366_);
return v_res_2367_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(lean_object* v_limits_2368_, lean_object* v_target_2369_){
_start:
{
lean_object* v___y_2371_; lean_object* v_path_2382_; lean_object* v_query_2383_; 
switch(lean_obj_tag(v_target_2369_))
{
case 0:
{
lean_object* v_path_2389_; lean_object* v_query_2390_; 
v_path_2389_ = lean_ctor_get(v_target_2369_, 0);
v_query_2390_ = lean_ctor_get(v_target_2369_, 1);
v_path_2382_ = v_path_2389_;
v_query_2383_ = v_query_2390_;
goto v___jp_2381_;
}
case 1:
{
lean_object* v_uri_2391_; lean_object* v_path_2392_; lean_object* v_query_2393_; 
v_uri_2391_ = lean_ctor_get(v_target_2369_, 0);
v_path_2392_ = lean_ctor_get(v_uri_2391_, 2);
v_query_2393_ = lean_ctor_get(v_uri_2391_, 3);
v_path_2382_ = v_path_2392_;
v_query_2383_ = v_query_2393_;
goto v___jp_2381_;
}
default: 
{
uint8_t v___x_2394_; 
v___x_2394_ = 0;
return v___x_2394_;
}
}
v___jp_2370_:
{
lean_object* v_maxQueryParams_2372_; 
v_maxQueryParams_2372_ = lean_ctor_get(v_limits_2368_, 7);
if (lean_obj_tag(v_maxQueryParams_2372_) == 0)
{
uint8_t v___x_2373_; 
v___x_2373_ = 0;
return v___x_2373_;
}
else
{
if (lean_obj_tag(v___y_2371_) == 0)
{
lean_object* v_val_2374_; lean_object* v___x_2375_; uint8_t v___x_2376_; 
v_val_2374_ = lean_ctor_get(v_maxQueryParams_2372_, 0);
v___x_2375_ = lean_unsigned_to_nat(0u);
v___x_2376_ = lean_nat_dec_lt(v_val_2374_, v___x_2375_);
return v___x_2376_;
}
else
{
lean_object* v_val_2377_; lean_object* v_val_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v_val_2377_ = lean_ctor_get(v_maxQueryParams_2372_, 0);
v_val_2378_ = lean_ctor_get(v___y_2371_, 0);
v___x_2379_ = lean_array_get_size(v_val_2378_);
v___x_2380_ = lean_nat_dec_lt(v_val_2377_, v___x_2379_);
return v___x_2380_;
}
}
}
v___jp_2381_:
{
lean_object* v_maxPathSegments_2384_; 
v_maxPathSegments_2384_ = lean_ctor_get(v_limits_2368_, 6);
if (lean_obj_tag(v_maxPathSegments_2384_) == 0)
{
v___y_2371_ = v_query_2383_;
goto v___jp_2370_;
}
else
{
lean_object* v_val_2385_; lean_object* v_segments_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v_val_2385_ = lean_ctor_get(v_maxPathSegments_2384_, 0);
v_segments_2386_ = lean_ctor_get(v_path_2382_, 0);
v___x_2387_ = lean_array_get_size(v_segments_2386_);
v___x_2388_ = lean_nat_dec_lt(v_val_2385_, v___x_2387_);
if (v___x_2388_ == 0)
{
v___y_2371_ = v_query_2383_;
goto v___jp_2370_;
}
else
{
return v___x_2388_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits___boxed(lean_object* v_limits_2395_, lean_object* v_target_2396_){
_start:
{
uint8_t v_res_2397_; lean_object* v_r_2398_; 
v_res_2397_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2395_, v_target_2396_);
lean_dec(v_target_2396_);
lean_dec_ref(v_limits_2395_);
v_r_2398_ = lean_box(v_res_2397_);
return v_r_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0(lean_object* v___x_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l_Std_Http_URI_Parser_parseRequestTarget(v___x_2402_, v___y_2403_);
if (lean_obj_tag(v___x_2404_) == 0)
{
lean_object* v_pos_2405_; lean_object* v_array_2406_; lean_object* v_idx_2407_; lean_object* v___x_2408_; uint8_t v___x_2409_; 
v_pos_2405_ = lean_ctor_get(v___x_2404_, 0);
v_array_2406_ = lean_ctor_get(v_pos_2405_, 0);
v_idx_2407_ = lean_ctor_get(v_pos_2405_, 1);
v___x_2408_ = lean_byte_array_size(v_array_2406_);
v___x_2409_ = lean_nat_dec_lt(v_idx_2407_, v___x_2408_);
if (v___x_2409_ == 0)
{
return v___x_2404_;
}
else
{
lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2417_; 
lean_inc(v_pos_2405_);
v_isSharedCheck_2417_ = !lean_is_exclusive(v___x_2404_);
if (v_isSharedCheck_2417_ == 0)
{
lean_object* v_unused_2418_; lean_object* v_unused_2419_; 
v_unused_2418_ = lean_ctor_get(v___x_2404_, 1);
lean_dec(v_unused_2418_);
v_unused_2419_ = lean_ctor_get(v___x_2404_, 0);
lean_dec(v_unused_2419_);
v___x_2411_ = v___x_2404_;
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
else
{
lean_dec(v___x_2404_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2417_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___closed__1));
if (v_isShared_2412_ == 0)
{
lean_ctor_set_tag(v___x_2411_, 1);
lean_ctor_set(v___x_2411_, 1, v___x_2413_);
v___x_2415_ = v___x_2411_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_pos_2405_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
else
{
return v___x_2404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(lean_object* v_limits_2420_, lean_object* v_a_2421_){
_start:
{
lean_object* v_target_2423_; lean_object* v___y_2424_; lean_object* v___x_2461_; 
v___x_2461_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI(v_limits_2420_, v_a_2421_);
if (lean_obj_tag(v___x_2461_) == 0)
{
lean_object* v_pos_2462_; lean_object* v_res_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2514_; 
v_pos_2462_ = lean_ctor_get(v___x_2461_, 0);
v_res_2463_ = lean_ctor_get(v___x_2461_, 1);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2465_ = v___x_2461_;
v_isShared_2466_ = v_isSharedCheck_2514_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_res_2463_);
lean_inc(v_pos_2462_);
lean_dec(v___x_2461_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2514_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v_array_2467_; lean_object* v_idx_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v_array_2467_ = lean_ctor_get(v_pos_2462_, 0);
v_idx_2468_ = lean_ctor_get(v_pos_2462_, 1);
v___x_2469_ = lean_byte_array_size(v_array_2467_);
v___x_2470_ = lean_nat_dec_lt(v_idx_2468_, v___x_2469_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2471_; lean_object* v___x_2473_; 
lean_dec(v_res_2463_);
v___x_2471_ = lean_box(0);
if (v_isShared_2466_ == 0)
{
lean_ctor_set_tag(v___x_2465_, 1);
lean_ctor_set(v___x_2465_, 1, v___x_2471_);
v___x_2473_ = v___x_2465_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_pos_2462_);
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
uint8_t v___x_2475_; uint8_t v_got_2476_; uint8_t v___x_2477_; 
v___x_2475_ = 32;
v_got_2476_ = lean_byte_array_fget(v_array_2467_, v_idx_2468_);
v___x_2477_ = lean_uint8_dec_eq(v_got_2476_, v___x_2475_);
if (v___x_2477_ == 0)
{
lean_object* v___x_2478_; lean_object* v___x_2480_; 
lean_dec(v_res_2463_);
v___x_2478_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2466_ == 0)
{
lean_ctor_set_tag(v___x_2465_, 1);
lean_ctor_set(v___x_2465_, 1, v___x_2478_);
v___x_2480_ = v___x_2465_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_pos_2462_);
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
lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2511_; 
lean_inc(v_idx_2468_);
lean_inc_ref(v_array_2467_);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_pos_2462_);
if (v_isSharedCheck_2511_ == 0)
{
lean_object* v_unused_2512_; lean_object* v_unused_2513_; 
v_unused_2512_ = lean_ctor_get(v_pos_2462_, 1);
lean_dec(v_unused_2512_);
v_unused_2513_ = lean_ctor_get(v_pos_2462_, 0);
lean_dec(v_unused_2513_);
v___x_2483_ = v_pos_2462_;
v_isShared_2484_ = v_isSharedCheck_2511_;
goto v_resetjp_2482_;
}
else
{
lean_dec(v_pos_2462_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2511_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v_byteArray_2485_; lean_object* v_start_2486_; lean_object* v_stop_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2491_; 
v_byteArray_2485_ = lean_ctor_get(v_res_2463_, 0);
v_start_2486_ = lean_ctor_get(v_res_2463_, 1);
v_stop_2487_ = lean_ctor_get(v_res_2463_, 2);
v___x_2488_ = lean_unsigned_to_nat(1u);
v___x_2489_ = lean_nat_add(v_idx_2468_, v___x_2488_);
lean_dec(v_idx_2468_);
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 1, v___x_2489_);
v___x_2491_ = v___x_2483_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_array_2467_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v___x_2489_);
v___x_2491_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2492_; 
lean_inc(v_stop_2487_);
v___x_2492_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_byteArray_2485_, v_start_2486_, v_stop_2487_);
if (lean_obj_tag(v___x_2492_) == 0)
{
lean_object* v___x_2493_; lean_object* v___f_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2493_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2420_);
v___f_2494_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0), 2, 1);
lean_closure_set(v___f_2494_, 0, v___x_2493_);
v___x_2495_ = l_ByteSlice_toByteArray(v_res_2463_);
v___x_2496_ = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_2494_, v___x_2495_);
if (lean_obj_tag(v___x_2496_) == 0)
{
lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2507_; 
v_a_2497_ = lean_ctor_get(v___x_2496_, 0);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2496_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2499_ = v___x_2496_;
v_isShared_2500_ = v_isSharedCheck_2507_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v___x_2496_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2507_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2502_; 
if (v_isShared_2500_ == 0)
{
lean_ctor_set_tag(v___x_2499_, 1);
v___x_2502_ = v___x_2499_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v_a_2497_);
v___x_2502_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___x_2504_; 
if (v_isShared_2466_ == 0)
{
lean_ctor_set_tag(v___x_2465_, 1);
lean_ctor_set(v___x_2465_, 1, v___x_2502_);
lean_ctor_set(v___x_2465_, 0, v___x_2491_);
v___x_2504_ = v___x_2465_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2491_);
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
}
else
{
lean_object* v_a_2508_; 
lean_del_object(v___x_2465_);
v_a_2508_ = lean_ctor_get(v___x_2496_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___x_2496_, 1);
v_target_2423_ = v_a_2508_;
v___y_2424_ = v___x_2491_;
goto v___jp_2422_;
}
}
else
{
lean_object* v_val_2509_; 
lean_del_object(v___x_2465_);
lean_dec(v_res_2463_);
v_val_2509_ = lean_ctor_get(v___x_2492_, 0);
lean_inc(v_val_2509_);
lean_dec_ref_known(v___x_2492_, 1);
v_target_2423_ = v_val_2509_;
v___y_2424_ = v___x_2491_;
goto v___jp_2422_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_2515_; lean_object* v_err_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2523_; 
v_pos_2515_ = lean_ctor_get(v___x_2461_, 0);
v_err_2516_ = lean_ctor_get(v___x_2461_, 1);
v_isSharedCheck_2523_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2518_ = v___x_2461_;
v_isShared_2519_ = v_isSharedCheck_2523_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_err_2516_);
lean_inc(v_pos_2515_);
lean_dec(v___x_2461_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2523_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___x_2521_; 
if (v_isShared_2519_ == 0)
{
v___x_2521_ = v___x_2518_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_pos_2515_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v_err_2516_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
v___jp_2422_:
{
uint8_t v___x_2425_; 
v___x_2425_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_exceedsElementLimits(v_limits_2420_, v_target_2423_);
if (v___x_2425_ == 0)
{
lean_object* v___x_2426_; 
v___x_2426_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v___y_2424_);
if (lean_obj_tag(v___x_2426_) == 0)
{
lean_object* v_pos_2427_; lean_object* v_res_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
v_pos_2427_ = lean_ctor_get(v___x_2426_, 0);
lean_inc(v_pos_2427_);
v_res_2428_ = lean_ctor_get(v___x_2426_, 1);
lean_inc(v_res_2428_);
lean_dec_ref_known(v___x_2426_, 2);
v___x_2429_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2430_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2429_, v_pos_2427_);
if (lean_obj_tag(v___x_2430_) == 0)
{
lean_object* v_pos_2431_; lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2439_; 
v_pos_2431_ = lean_ctor_get(v___x_2430_, 0);
v_isSharedCheck_2439_ = !lean_is_exclusive(v___x_2430_);
if (v_isSharedCheck_2439_ == 0)
{
lean_object* v_unused_2440_; 
v_unused_2440_ = lean_ctor_get(v___x_2430_, 1);
lean_dec(v_unused_2440_);
v___x_2433_ = v___x_2430_;
v_isShared_2434_ = v_isSharedCheck_2439_;
goto v_resetjp_2432_;
}
else
{
lean_inc(v_pos_2431_);
lean_dec(v___x_2430_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2439_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v___x_2435_; lean_object* v___x_2437_; 
v___x_2435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2435_, 0, v_target_2423_);
lean_ctor_set(v___x_2435_, 1, v_res_2428_);
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 1, v___x_2435_);
v___x_2437_ = v___x_2433_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_pos_2431_);
lean_ctor_set(v_reuseFailAlloc_2438_, 1, v___x_2435_);
v___x_2437_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
return v___x_2437_;
}
}
}
else
{
lean_object* v_pos_2441_; lean_object* v_err_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2449_; 
lean_dec(v_res_2428_);
lean_dec(v_target_2423_);
v_pos_2441_ = lean_ctor_get(v___x_2430_, 0);
v_err_2442_ = lean_ctor_get(v___x_2430_, 1);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___x_2430_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2444_ = v___x_2430_;
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_err_2442_);
lean_inc(v_pos_2441_);
lean_dec(v___x_2430_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v___x_2447_; 
if (v_isShared_2445_ == 0)
{
v___x_2447_ = v___x_2444_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v_pos_2441_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_err_2442_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
return v___x_2447_;
}
}
}
}
else
{
lean_object* v_pos_2450_; lean_object* v_err_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2458_; 
lean_dec(v_target_2423_);
v_pos_2450_ = lean_ctor_get(v___x_2426_, 0);
v_err_2451_ = lean_ctor_get(v___x_2426_, 1);
v_isSharedCheck_2458_ = !lean_is_exclusive(v___x_2426_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2453_ = v___x_2426_;
v_isShared_2454_ = v_isSharedCheck_2458_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_err_2451_);
lean_inc(v_pos_2450_);
lean_dec(v___x_2426_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2458_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2456_; 
if (v_isShared_2454_ == 0)
{
v___x_2456_ = v___x_2453_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v_pos_2450_);
lean_ctor_set(v_reuseFailAlloc_2457_, 1, v_err_2451_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
else
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
lean_dec(v_target_2423_);
v___x_2459_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseURI___closed__1));
v___x_2460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___y_2424_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
return v___x_2460_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object* v_limits_2524_, lean_object* v_a_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2524_, v_a_2525_);
lean_dec_ref(v_limits_2524_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object* v_limits_2527_, lean_object* v_a_2528_){
_start:
{
lean_object* v___x_2529_; 
v___x_2529_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_2527_, v_a_2528_);
if (lean_obj_tag(v___x_2529_) == 0)
{
lean_object* v_pos_2530_; lean_object* v___x_2531_; 
v_pos_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc(v_pos_2530_);
lean_dec_ref_known(v___x_2529_, 2);
v___x_2531_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_2527_, v_pos_2530_);
if (lean_obj_tag(v___x_2531_) == 0)
{
lean_object* v_pos_2532_; lean_object* v_res_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2594_; 
v_pos_2532_ = lean_ctor_get(v___x_2531_, 0);
v_res_2533_ = lean_ctor_get(v___x_2531_, 1);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2531_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2535_ = v___x_2531_;
v_isShared_2536_ = v_isSharedCheck_2594_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_res_2533_);
lean_inc(v_pos_2532_);
lean_dec(v___x_2531_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2594_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
lean_object* v_array_2537_; lean_object* v_idx_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v_array_2537_ = lean_ctor_get(v_pos_2532_, 0);
v_idx_2538_ = lean_ctor_get(v_pos_2532_, 1);
v___x_2539_ = lean_byte_array_size(v_array_2537_);
v___x_2540_ = lean_nat_dec_lt(v_idx_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2543_; 
lean_dec(v_res_2533_);
v___x_2541_ = lean_box(0);
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 1, v___x_2541_);
v___x_2543_ = v___x_2535_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v_pos_2532_);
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
uint8_t v___x_2545_; uint8_t v_got_2546_; uint8_t v___x_2547_; 
v___x_2545_ = 32;
v_got_2546_ = lean_byte_array_fget(v_array_2537_, v_idx_2538_);
v___x_2547_ = lean_uint8_dec_eq(v_got_2546_, v___x_2545_);
if (v___x_2547_ == 0)
{
lean_object* v___x_2548_; lean_object* v___x_2550_; 
lean_dec(v_res_2533_);
v___x_2548_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2536_ == 0)
{
lean_ctor_set_tag(v___x_2535_, 1);
lean_ctor_set(v___x_2535_, 1, v___x_2548_);
v___x_2550_ = v___x_2535_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v_pos_2532_);
lean_ctor_set(v_reuseFailAlloc_2551_, 1, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
else
{
lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2591_; 
lean_inc(v_idx_2538_);
lean_inc_ref(v_array_2537_);
lean_del_object(v___x_2535_);
v_isSharedCheck_2591_ = !lean_is_exclusive(v_pos_2532_);
if (v_isSharedCheck_2591_ == 0)
{
lean_object* v_unused_2592_; lean_object* v_unused_2593_; 
v_unused_2592_ = lean_ctor_get(v_pos_2532_, 1);
lean_dec(v_unused_2592_);
v_unused_2593_ = lean_ctor_get(v_pos_2532_, 0);
lean_dec(v_unused_2593_);
v___x_2553_ = v_pos_2532_;
v_isShared_2554_ = v_isSharedCheck_2591_;
goto v_resetjp_2552_;
}
else
{
lean_dec(v_pos_2532_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2591_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
v___x_2555_ = lean_unsigned_to_nat(1u);
v___x_2556_ = lean_nat_add(v_idx_2538_, v___x_2555_);
lean_dec(v_idx_2538_);
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 1, v___x_2556_);
v___x_2558_ = v___x_2553_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v_array_2537_);
lean_ctor_set(v_reuseFailAlloc_2590_, 1, v___x_2556_);
v___x_2558_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2559_; 
v___x_2559_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2527_, v___x_2558_);
if (lean_obj_tag(v___x_2559_) == 0)
{
if (lean_obj_tag(v_res_2533_) == 1)
{
lean_object* v_pos_2560_; lean_object* v_res_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2570_; 
v_pos_2560_ = lean_ctor_get(v___x_2559_, 0);
v_res_2561_ = lean_ctor_get(v___x_2559_, 1);
v_isSharedCheck_2570_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2570_ == 0)
{
v___x_2563_ = v___x_2559_;
v_isShared_2564_ = v_isSharedCheck_2570_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_res_2561_);
lean_inc(v_pos_2560_);
lean_dec(v___x_2559_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2570_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v_val_2565_; lean_object* v___x_2566_; lean_object* v___x_2568_; 
v_val_2565_ = lean_ctor_get(v_res_2533_, 0);
lean_inc(v_val_2565_);
lean_dec_ref_known(v_res_2533_, 1);
v___x_2566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2566_, 0, v_val_2565_);
lean_ctor_set(v___x_2566_, 1, v_res_2561_);
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 1, v___x_2566_);
v___x_2568_ = v___x_2563_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v_pos_2560_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v___x_2566_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
else
{
lean_object* v_pos_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2579_; 
lean_dec(v_res_2533_);
v_pos_2571_ = lean_ctor_get(v___x_2559_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2579_ == 0)
{
lean_object* v_unused_2580_; 
v_unused_2580_ = lean_ctor_get(v___x_2559_, 1);
lean_dec(v_unused_2580_);
v___x_2573_ = v___x_2559_;
v_isShared_2574_ = v_isSharedCheck_2579_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_pos_2571_);
lean_dec(v___x_2559_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2579_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
lean_object* v___x_2575_; lean_object* v___x_2577_; 
v___x_2575_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
if (v_isShared_2574_ == 0)
{
lean_ctor_set_tag(v___x_2573_, 1);
lean_ctor_set(v___x_2573_, 1, v___x_2575_);
v___x_2577_ = v___x_2573_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_pos_2571_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v___x_2575_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
}
else
{
lean_object* v_pos_2581_; lean_object* v_err_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2589_; 
lean_dec(v_res_2533_);
v_pos_2581_ = lean_ctor_get(v___x_2559_, 0);
v_err_2582_ = lean_ctor_get(v___x_2559_, 1);
v_isSharedCheck_2589_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2584_ = v___x_2559_;
v_isShared_2585_ = v_isSharedCheck_2589_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_err_2582_);
lean_inc(v_pos_2581_);
lean_dec(v___x_2559_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2589_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2587_; 
if (v_isShared_2585_ == 0)
{
v___x_2587_ = v___x_2584_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v_pos_2581_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v_err_2582_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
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
lean_object* v_pos_2595_; lean_object* v_err_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2603_; 
v_pos_2595_ = lean_ctor_get(v___x_2531_, 0);
v_err_2596_ = lean_ctor_get(v___x_2531_, 1);
v_isSharedCheck_2603_ = !lean_is_exclusive(v___x_2531_);
if (v_isSharedCheck_2603_ == 0)
{
v___x_2598_ = v___x_2531_;
v_isShared_2599_ = v_isSharedCheck_2603_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_err_2596_);
lean_inc(v_pos_2595_);
lean_dec(v___x_2531_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2603_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___x_2601_; 
if (v_isShared_2599_ == 0)
{
v___x_2601_ = v___x_2598_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v_pos_2595_);
lean_ctor_set(v_reuseFailAlloc_2602_, 1, v_err_2596_);
v___x_2601_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
return v___x_2601_;
}
}
}
}
else
{
lean_object* v_pos_2604_; lean_object* v_err_2605_; lean_object* v___x_2607_; uint8_t v_isShared_2608_; uint8_t v_isSharedCheck_2612_; 
v_pos_2604_ = lean_ctor_get(v___x_2529_, 0);
v_err_2605_ = lean_ctor_get(v___x_2529_, 1);
v_isSharedCheck_2612_ = !lean_is_exclusive(v___x_2529_);
if (v_isSharedCheck_2612_ == 0)
{
v___x_2607_ = v___x_2529_;
v_isShared_2608_ = v_isSharedCheck_2612_;
goto v_resetjp_2606_;
}
else
{
lean_inc(v_err_2605_);
lean_inc(v_pos_2604_);
lean_dec(v___x_2529_);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object* v_limits_2613_, lean_object* v_a_2614_){
_start:
{
lean_object* v_res_2615_; 
v_res_2615_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2613_, v_a_2614_);
lean_dec_ref(v_limits_2613_);
return v_res_2615_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object* v_limits_2619_, lean_object* v_a_2620_){
_start:
{
lean_object* v___x_2621_; 
v___x_2621_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2619_, v_a_2620_);
if (lean_obj_tag(v___x_2621_) == 0)
{
lean_object* v_pos_2622_; lean_object* v_res_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2667_; 
v_pos_2622_ = lean_ctor_get(v___x_2621_, 0);
v_res_2623_ = lean_ctor_get(v___x_2621_, 1);
v_isSharedCheck_2667_ = !lean_is_exclusive(v___x_2621_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2625_ = v___x_2621_;
v_isShared_2626_ = v_isSharedCheck_2667_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_res_2623_);
lean_inc(v_pos_2622_);
lean_dec(v___x_2621_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2667_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v_snd_2632_; lean_object* v_snd_2633_; lean_object* v_fst_2634_; lean_object* v_fst_2635_; lean_object* v___x_2637_; uint8_t v_isShared_2638_; uint8_t v_isSharedCheck_2665_; 
v_snd_2632_ = lean_ctor_get(v_res_2623_, 1);
lean_inc(v_snd_2632_);
v_snd_2633_ = lean_ctor_get(v_snd_2632_, 1);
lean_inc(v_snd_2633_);
v_fst_2634_ = lean_ctor_get(v_res_2623_, 0);
lean_inc(v_fst_2634_);
lean_dec(v_res_2623_);
v_fst_2635_ = lean_ctor_get(v_snd_2632_, 0);
v_isSharedCheck_2665_ = !lean_is_exclusive(v_snd_2632_);
if (v_isSharedCheck_2665_ == 0)
{
lean_object* v_unused_2666_; 
v_unused_2666_ = lean_ctor_get(v_snd_2632_, 1);
lean_dec(v_unused_2666_);
v___x_2637_ = v_snd_2632_;
v_isShared_2638_ = v_isSharedCheck_2665_;
goto v_resetjp_2636_;
}
else
{
lean_inc(v_fst_2635_);
lean_dec(v_snd_2632_);
v___x_2637_ = lean_box(0);
v_isShared_2638_ = v_isSharedCheck_2665_;
goto v_resetjp_2636_;
}
v___jp_2627_:
{
lean_object* v___x_2628_; lean_object* v___x_2630_; 
v___x_2628_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_2626_ == 0)
{
lean_ctor_set_tag(v___x_2625_, 1);
lean_ctor_set(v___x_2625_, 1, v___x_2628_);
v___x_2630_ = v___x_2625_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v_pos_2622_);
lean_ctor_set(v_reuseFailAlloc_2631_, 1, v___x_2628_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
v_resetjp_2636_:
{
lean_object* v_fst_2639_; lean_object* v_snd_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2664_; 
v_fst_2639_ = lean_ctor_get(v_snd_2633_, 0);
v_snd_2640_ = lean_ctor_get(v_snd_2633_, 1);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_snd_2633_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2642_ = v_snd_2633_;
v_isShared_2643_ = v_isSharedCheck_2664_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_snd_2640_);
lean_inc(v_fst_2639_);
lean_dec(v_snd_2633_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2664_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; uint8_t v___x_2645_; 
v___x_2644_ = lean_unsigned_to_nat(1u);
v___x_2645_ = lean_nat_dec_eq(v_fst_2639_, v___x_2644_);
lean_dec(v_fst_2639_);
if (v___x_2645_ == 0)
{
lean_del_object(v___x_2637_);
goto v___jp_2646_;
}
else
{
uint8_t v___x_2656_; 
v___x_2656_ = lean_nat_dec_le(v___x_2644_, v_snd_2640_);
if (v___x_2656_ == 0)
{
lean_del_object(v___x_2637_);
goto v___jp_2646_;
}
else
{
uint8_t v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; uint8_t v___x_2660_; lean_object* v___x_2662_; 
lean_del_object(v___x_2642_);
lean_dec(v_snd_2640_);
lean_del_object(v___x_2625_);
v___x_2657_ = 1;
v___x_2658_ = l_Std_Http_Headers_empty;
v___x_2659_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2659_, 0, v_fst_2635_);
lean_ctor_set(v___x_2659_, 1, v___x_2658_);
v___x_2660_ = lean_unbox(v_fst_2634_);
lean_dec(v_fst_2634_);
lean_ctor_set_uint8(v___x_2659_, sizeof(void*)*2, v___x_2660_);
lean_ctor_set_uint8(v___x_2659_, sizeof(void*)*2 + 1, v___x_2657_);
if (v_isShared_2638_ == 0)
{
lean_ctor_set(v___x_2637_, 1, v___x_2659_);
lean_ctor_set(v___x_2637_, 0, v_pos_2622_);
v___x_2662_ = v___x_2637_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_pos_2622_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v___x_2659_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
}
v___jp_2646_:
{
if (v___x_2645_ == 0)
{
lean_del_object(v___x_2642_);
lean_dec(v_snd_2640_);
lean_dec(v_fst_2635_);
lean_dec(v_fst_2634_);
goto v___jp_2627_;
}
else
{
lean_object* v___x_2647_; uint8_t v___x_2648_; 
v___x_2647_ = lean_unsigned_to_nat(0u);
v___x_2648_ = lean_nat_dec_eq(v_snd_2640_, v___x_2647_);
lean_dec(v_snd_2640_);
if (v___x_2648_ == 0)
{
lean_del_object(v___x_2642_);
lean_dec(v_fst_2635_);
lean_dec(v_fst_2634_);
goto v___jp_2627_;
}
else
{
uint8_t v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; lean_object* v___x_2654_; 
lean_del_object(v___x_2625_);
v___x_2649_ = 0;
v___x_2650_ = l_Std_Http_Headers_empty;
v___x_2651_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2651_, 0, v_fst_2635_);
lean_ctor_set(v___x_2651_, 1, v___x_2650_);
v___x_2652_ = lean_unbox(v_fst_2634_);
lean_dec(v_fst_2634_);
lean_ctor_set_uint8(v___x_2651_, sizeof(void*)*2, v___x_2652_);
lean_ctor_set_uint8(v___x_2651_, sizeof(void*)*2 + 1, v___x_2649_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 1, v___x_2651_);
lean_ctor_set(v___x_2642_, 0, v_pos_2622_);
v___x_2654_ = v___x_2642_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_pos_2622_);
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
}
}
}
}
}
else
{
lean_object* v_pos_2668_; lean_object* v_err_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2676_; 
v_pos_2668_ = lean_ctor_get(v___x_2621_, 0);
v_err_2669_ = lean_ctor_get(v___x_2621_, 1);
v_isSharedCheck_2676_ = !lean_is_exclusive(v___x_2621_);
if (v_isSharedCheck_2676_ == 0)
{
v___x_2671_ = v___x_2621_;
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_err_2669_);
lean_inc(v_pos_2668_);
lean_dec(v___x_2621_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2674_; 
if (v_isShared_2672_ == 0)
{
v___x_2674_ = v___x_2671_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_pos_2668_);
lean_ctor_set(v_reuseFailAlloc_2675_, 1, v_err_2669_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object* v_limits_2677_, lean_object* v_a_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l_Std_Http_Protocol_H1_parseRequestLine(v_limits_2677_, v_a_2678_);
lean_dec_ref(v_limits_2677_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object* v_limits_2680_, lean_object* v_a_2681_){
_start:
{
lean_object* v___x_2682_; 
v___x_2682_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2680_, v_a_2681_);
if (lean_obj_tag(v___x_2682_) == 0)
{
lean_object* v_res_2683_; lean_object* v_snd_2684_; lean_object* v_snd_2685_; lean_object* v_pos_2686_; lean_object* v___x_2688_; uint8_t v_isShared_2689_; uint8_t v_isSharedCheck_2718_; 
v_res_2683_ = lean_ctor_get(v___x_2682_, 1);
lean_inc(v_res_2683_);
v_snd_2684_ = lean_ctor_get(v_res_2683_, 1);
lean_inc(v_snd_2684_);
v_snd_2685_ = lean_ctor_get(v_snd_2684_, 1);
lean_inc(v_snd_2685_);
v_pos_2686_ = lean_ctor_get(v___x_2682_, 0);
v_isSharedCheck_2718_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2718_ == 0)
{
lean_object* v_unused_2719_; 
v_unused_2719_ = lean_ctor_get(v___x_2682_, 1);
lean_dec(v_unused_2719_);
v___x_2688_ = v___x_2682_;
v_isShared_2689_ = v_isSharedCheck_2718_;
goto v_resetjp_2687_;
}
else
{
lean_inc(v_pos_2686_);
lean_dec(v___x_2682_);
v___x_2688_ = lean_box(0);
v_isShared_2689_ = v_isSharedCheck_2718_;
goto v_resetjp_2687_;
}
v_resetjp_2687_:
{
lean_object* v_fst_2690_; lean_object* v_fst_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2716_; 
v_fst_2690_ = lean_ctor_get(v_res_2683_, 0);
lean_inc(v_fst_2690_);
lean_dec(v_res_2683_);
v_fst_2691_ = lean_ctor_get(v_snd_2684_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v_snd_2684_);
if (v_isSharedCheck_2716_ == 0)
{
lean_object* v_unused_2717_; 
v_unused_2717_ = lean_ctor_get(v_snd_2684_, 1);
lean_dec(v_unused_2717_);
v___x_2693_ = v_snd_2684_;
v_isShared_2694_ = v_isSharedCheck_2716_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_fst_2691_);
lean_dec(v_snd_2684_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2716_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v_fst_2695_; lean_object* v_snd_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2715_; 
v_fst_2695_ = lean_ctor_get(v_snd_2685_, 0);
v_snd_2696_ = lean_ctor_get(v_snd_2685_, 1);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_snd_2685_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2698_ = v_snd_2685_;
v_isShared_2699_ = v_isSharedCheck_2715_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_snd_2696_);
lean_inc(v_fst_2695_);
lean_dec(v_snd_2685_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2715_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___y_2701_; lean_object* v___x_2712_; uint8_t v___x_2713_; 
v___x_2712_ = lean_unsigned_to_nat(1u);
v___x_2713_ = lean_nat_dec_eq(v_fst_2695_, v___x_2712_);
if (v___x_2713_ == 0)
{
v___y_2701_ = v_snd_2696_;
goto v___jp_2700_;
}
else
{
uint8_t v___x_2714_; 
v___x_2714_ = lean_nat_dec_le(v_snd_2696_, v___x_2712_);
if (v___x_2714_ == 0)
{
lean_dec(v_snd_2696_);
v___y_2701_ = v___x_2712_;
goto v___jp_2700_;
}
else
{
v___y_2701_ = v_snd_2696_;
goto v___jp_2700_;
}
}
v___jp_2700_:
{
lean_object* v___x_2702_; lean_object* v___x_2704_; 
v___x_2702_ = l_Std_Http_Version_ofNumber_x3f(v_fst_2695_, v___y_2701_);
lean_dec(v___y_2701_);
lean_dec(v_fst_2695_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 1, v___x_2702_);
lean_ctor_set(v___x_2698_, 0, v_fst_2691_);
v___x_2704_ = v___x_2698_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v_fst_2691_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v___x_2702_);
v___x_2704_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2706_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 1, v___x_2704_);
lean_ctor_set(v___x_2693_, 0, v_fst_2690_);
v___x_2706_ = v___x_2693_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v_fst_2690_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v___x_2704_);
v___x_2706_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
lean_object* v___x_2708_; 
if (v_isShared_2689_ == 0)
{
lean_ctor_set(v___x_2688_, 1, v___x_2706_);
v___x_2708_ = v___x_2688_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v_pos_2686_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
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
lean_object* v_pos_2720_; lean_object* v_err_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2728_; 
v_pos_2720_ = lean_ctor_get(v___x_2682_, 0);
v_err_2721_ = lean_ctor_get(v___x_2682_, 1);
v_isSharedCheck_2728_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2728_ == 0)
{
v___x_2723_ = v___x_2682_;
v_isShared_2724_ = v_isSharedCheck_2728_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_err_2721_);
lean_inc(v_pos_2720_);
lean_dec(v___x_2682_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2728_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2726_; 
if (v_isShared_2724_ == 0)
{
v___x_2726_ = v___x_2723_;
goto v_reusejp_2725_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v_pos_2720_);
lean_ctor_set(v_reuseFailAlloc_2727_, 1, v_err_2721_);
v___x_2726_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2725_;
}
v_reusejp_2725_:
{
return v___x_2726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object* v_limits_2729_, lean_object* v_a_2730_){
_start:
{
lean_object* v_res_2731_; 
v_res_2731_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_limits_2729_, v_a_2730_);
lean_dec_ref(v_limits_2729_);
return v_res_2731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object* v_limits_2735_, lean_object* v_value_2736_, lean_object* v_a_2737_){
_start:
{
lean_object* v_pos_2739_; lean_object* v_pos_2743_; 
if (lean_obj_tag(v_value_2736_) == 1)
{
lean_object* v_val_2746_; lean_object* v_maxHeaderValueLength_2747_; lean_object* v___x_2748_; uint8_t v___x_2749_; 
v_val_2746_ = lean_ctor_get(v_value_2736_, 0);
v_maxHeaderValueLength_2747_ = lean_ctor_get(v_limits_2735_, 9);
v___x_2748_ = l_ByteSlice_size(v_val_2746_);
v___x_2749_ = lean_nat_dec_eq(v___x_2748_, v_maxHeaderValueLength_2747_);
lean_dec(v___x_2748_);
if (v___x_2749_ == 0)
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2750_ = lean_box(0);
v___x_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2751_, 0, v_a_2737_);
lean_ctor_set(v___x_2751_, 1, v___x_2750_);
return v___x_2751_;
}
else
{
lean_object* v_array_2752_; lean_object* v_idx_2753_; lean_object* v___x_2754_; uint8_t v___x_2755_; 
v_array_2752_ = lean_ctor_get(v_a_2737_, 0);
v_idx_2753_ = lean_ctor_get(v_a_2737_, 1);
v___x_2754_ = lean_byte_array_size(v_array_2752_);
v___x_2755_ = lean_nat_dec_lt(v_idx_2753_, v___x_2754_);
if (v___x_2755_ == 0)
{
v_pos_2743_ = v_a_2737_;
goto v___jp_2742_;
}
else
{
uint8_t v___x_2756_; uint32_t v___x_2757_; uint32_t v___x_2765_; uint8_t v___x_2766_; 
v___x_2756_ = lean_byte_array_fget(v_array_2752_, v_idx_2753_);
v___x_2757_ = lean_uint8_to_uint32(v___x_2756_);
v___x_2765_ = 33;
v___x_2766_ = lean_uint32_dec_le(v___x_2765_, v___x_2757_);
if (v___x_2766_ == 0)
{
goto v___jp_2758_;
}
else
{
uint32_t v___x_2767_; uint8_t v___x_2768_; 
v___x_2767_ = 126;
v___x_2768_ = lean_uint32_dec_le(v___x_2757_, v___x_2767_);
if (v___x_2768_ == 0)
{
goto v___jp_2758_;
}
else
{
v_pos_2739_ = v_a_2737_;
goto v___jp_2738_;
}
}
v___jp_2758_:
{
uint32_t v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = 128;
v___x_2760_ = lean_uint32_dec_le(v___x_2759_, v___x_2757_);
if (v___x_2760_ == 0)
{
uint32_t v___x_2761_; uint8_t v___x_2762_; 
v___x_2761_ = 32;
v___x_2762_ = lean_uint32_dec_eq(v___x_2757_, v___x_2761_);
if (v___x_2762_ == 0)
{
uint32_t v___x_2763_; uint8_t v___x_2764_; 
v___x_2763_ = 9;
v___x_2764_ = lean_uint32_dec_eq(v___x_2757_, v___x_2763_);
if (v___x_2764_ == 0)
{
v_pos_2743_ = v_a_2737_;
goto v___jp_2742_;
}
else
{
v_pos_2739_ = v_a_2737_;
goto v___jp_2738_;
}
}
else
{
v_pos_2739_ = v_a_2737_;
goto v___jp_2738_;
}
}
else
{
v_pos_2739_ = v_a_2737_;
goto v___jp_2738_;
}
}
}
}
}
else
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = lean_box(0);
v___x_2770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2770_, 0, v_a_2737_);
lean_ctor_set(v___x_2770_, 1, v___x_2769_);
return v___x_2770_;
}
v___jp_2738_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2740_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1));
v___x_2741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2741_, 0, v_pos_2739_);
lean_ctor_set(v___x_2741_, 1, v___x_2740_);
return v___x_2741_;
}
v___jp_2742_:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_box(0);
v___x_2745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2745_, 0, v_pos_2743_);
lean_ctor_set(v___x_2745_, 1, v___x_2744_);
return v___x_2745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object* v_limits_2771_, lean_object* v_value_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2771_, v_value_2772_, v_a_2773_);
lean_dec(v_value_2772_);
lean_dec_ref(v_limits_2771_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object* v_a_2775_, lean_object* v_start_2776_, lean_object* v_j_2777_){
_start:
{
uint8_t v___x_2778_; 
v___x_2778_ = lean_nat_dec_lt(v_start_2776_, v_j_2777_);
if (v___x_2778_ == 0)
{
return v_j_2777_;
}
else
{
lean_object* v___x_2779_; uint8_t v___x_2780_; 
v___x_2779_ = lean_byte_array_size(v_a_2775_);
v___x_2780_ = lean_nat_dec_le(v_j_2777_, v___x_2779_);
if (v___x_2780_ == 0)
{
return v_j_2777_;
}
else
{
lean_object* v___x_2781_; lean_object* v___x_2782_; uint8_t v___x_2783_; uint32_t v___x_2784_; uint32_t v___x_2785_; uint8_t v___x_2786_; 
v___x_2781_ = lean_unsigned_to_nat(1u);
v___x_2782_ = lean_nat_sub(v_j_2777_, v___x_2781_);
v___x_2783_ = lean_byte_array_fget(v_a_2775_, v___x_2782_);
v___x_2784_ = lean_uint8_to_uint32(v___x_2783_);
v___x_2785_ = 32;
v___x_2786_ = lean_uint32_dec_eq(v___x_2784_, v___x_2785_);
if (v___x_2786_ == 0)
{
uint32_t v___x_2787_; uint8_t v___x_2788_; 
v___x_2787_ = 9;
v___x_2788_ = lean_uint32_dec_eq(v___x_2784_, v___x_2787_);
if (v___x_2788_ == 0)
{
uint32_t v___x_2789_; uint8_t v___x_2790_; 
v___x_2789_ = 13;
v___x_2790_ = lean_uint32_dec_eq(v___x_2784_, v___x_2789_);
if (v___x_2790_ == 0)
{
uint32_t v___x_2791_; uint8_t v___x_2792_; 
v___x_2791_ = 10;
v___x_2792_ = lean_uint32_dec_eq(v___x_2784_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_dec(v___x_2782_);
return v_j_2777_;
}
else
{
lean_dec(v_j_2777_);
v_j_2777_ = v___x_2782_;
goto _start;
}
}
else
{
lean_dec(v_j_2777_);
v_j_2777_ = v___x_2782_;
goto _start;
}
}
else
{
lean_dec(v_j_2777_);
v_j_2777_ = v___x_2782_;
goto _start;
}
}
else
{
lean_dec(v_j_2777_);
v_j_2777_ = v___x_2782_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object* v_a_2797_, lean_object* v_start_2798_, lean_object* v_j_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_2797_, v_start_2798_, v_j_2799_);
lean_dec(v_start_2798_);
lean_dec_ref(v_a_2797_);
return v_res_2800_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object* v_limits_2811_, lean_object* v_mk_2812_, lean_object* v_a_2813_){
_start:
{
lean_object* v_pos_2815_; lean_object* v_pos_2819_; lean_object* v_pos_2823_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v_pos_2829_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v_lower_2918_; lean_object* v_upper_2919_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v_array_2974_; lean_object* v_idx_2975_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v_array_3030_; lean_object* v_idx_3031_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; uint32_t v___y_3052_; lean_object* v___y_3053_; lean_object* v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; uint32_t v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v_lower_3077_; lean_object* v_upper_3078_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v___y_3164_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3167_; lean_object* v___y_3168_; lean_object* v___y_3169_; lean_object* v_pos_3178_; lean_object* v_pos_3189_; lean_object* v_array_3211_; lean_object* v_idx_3212_; lean_object* v___x_3213_; uint8_t v___x_3214_; 
v_array_3211_ = lean_ctor_get(v_a_2813_, 0);
v_idx_3212_ = lean_ctor_get(v_a_2813_, 1);
v___x_3213_ = lean_byte_array_size(v_array_3211_);
v___x_3214_ = lean_nat_dec_lt(v_idx_3212_, v___x_3213_);
if (v___x_3214_ == 0)
{
v_pos_3178_ = v_a_2813_;
goto v___jp_3177_;
}
else
{
uint8_t v___x_3215_; uint8_t v___x_3216_; uint8_t v___x_3217_; 
v___x_3215_ = lean_byte_array_fget(v_array_3211_, v_idx_3212_);
v___x_3216_ = 13;
v___x_3217_ = lean_uint8_dec_eq(v___x_3215_, v___x_3216_);
if (v___x_3217_ == 0)
{
uint8_t v___x_3218_; uint8_t v___x_3219_; 
v___x_3218_ = 10;
v___x_3219_ = lean_uint8_dec_eq(v___x_3215_, v___x_3218_);
if (v___x_3219_ == 0)
{
v_pos_3178_ = v_a_2813_;
goto v___jp_3177_;
}
else
{
lean_dec_ref(v_mk_2812_);
v_pos_3189_ = v_a_2813_;
goto v___jp_3188_;
}
}
else
{
lean_dec_ref(v_mk_2812_);
v_pos_3189_ = v_a_2813_;
goto v___jp_3188_;
}
}
v___jp_2814_:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2816_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_2817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2817_, 0, v_pos_2815_);
lean_ctor_set(v___x_2817_, 1, v___x_2816_);
return v___x_2817_;
}
v___jp_2818_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2821_, 0, v_pos_2819_);
lean_ctor_set(v___x_2821_, 1, v___x_2820_);
return v___x_2821_;
}
v___jp_2822_:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2825_, 0, v_pos_2823_);
lean_ctor_set(v___x_2825_, 1, v___x_2824_);
return v___x_2825_;
}
v___jp_2826_:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
lean_inc_ref(v___y_2828_);
v___x_2830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2830_, 0, v___y_2828_);
v___x_2831_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2811_, v___x_2830_, v_pos_2829_);
lean_dec_ref_known(v___x_2830_, 1);
if (lean_obj_tag(v___x_2831_) == 0)
{
lean_object* v_pos_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v_pos_2832_ = lean_ctor_get(v___x_2831_, 0);
lean_inc(v_pos_2832_);
lean_dec_ref_known(v___x_2831_, 2);
v___x_2833_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2834_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2833_, v_pos_2832_);
if (lean_obj_tag(v___x_2834_) == 0)
{
lean_object* v_pos_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2852_; 
v_pos_2835_ = lean_ctor_get(v___x_2834_, 0);
v_isSharedCheck_2852_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2852_ == 0)
{
lean_object* v_unused_2853_; 
v_unused_2853_ = lean_ctor_get(v___x_2834_, 1);
lean_dec(v_unused_2853_);
v___x_2837_ = v___x_2834_;
v_isShared_2838_ = v_isSharedCheck_2852_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_pos_2835_);
lean_dec(v___x_2834_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2852_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
lean_object* v_byteArray_2839_; lean_object* v_start_2840_; lean_object* v_stop_2841_; lean_object* v_start_2842_; lean_object* v_stop_2843_; lean_object* v___x_2844_; 
v_byteArray_2839_ = lean_ctor_get(v___y_2827_, 0);
lean_inc_ref(v_byteArray_2839_);
v_start_2840_ = lean_ctor_get(v___y_2827_, 1);
lean_inc(v_start_2840_);
v_stop_2841_ = lean_ctor_get(v___y_2827_, 2);
lean_inc(v_stop_2841_);
lean_dec_ref(v___y_2827_);
v_start_2842_ = lean_ctor_get(v___y_2828_, 1);
lean_inc(v_start_2842_);
v_stop_2843_ = lean_ctor_get(v___y_2828_, 2);
lean_inc(v_stop_2843_);
lean_dec_ref(v___y_2828_);
v___x_2844_ = lean_apply_5(v_mk_2812_, v_byteArray_2839_, v_start_2840_, v_stop_2841_, v_start_2842_, v_stop_2843_);
if (lean_obj_tag(v___x_2844_) == 0)
{
lean_object* v___x_2845_; lean_object* v___x_2847_; 
v___x_2845_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_2838_ == 0)
{
lean_ctor_set_tag(v___x_2837_, 1);
lean_ctor_set(v___x_2837_, 1, v___x_2845_);
v___x_2847_ = v___x_2837_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_pos_2835_);
lean_ctor_set(v_reuseFailAlloc_2848_, 1, v___x_2845_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
else
{
lean_object* v___x_2850_; 
if (v_isShared_2838_ == 0)
{
lean_ctor_set(v___x_2837_, 1, v___x_2844_);
v___x_2850_ = v___x_2837_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_pos_2835_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v___x_2844_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
return v___x_2850_;
}
}
}
}
else
{
lean_object* v_pos_2854_; lean_object* v_err_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2862_; 
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2827_);
lean_dec_ref(v_mk_2812_);
v_pos_2854_ = lean_ctor_get(v___x_2834_, 0);
v_err_2855_ = lean_ctor_get(v___x_2834_, 1);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___x_2834_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2857_ = v___x_2834_;
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_err_2855_);
lean_inc(v_pos_2854_);
lean_dec(v___x_2834_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2862_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2860_; 
if (v_isShared_2858_ == 0)
{
v___x_2860_ = v___x_2857_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_pos_2854_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_err_2855_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
}
else
{
lean_object* v_pos_2863_; lean_object* v_err_2864_; lean_object* v___x_2866_; uint8_t v_isShared_2867_; uint8_t v_isSharedCheck_2871_; 
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2827_);
lean_dec_ref(v_mk_2812_);
v_pos_2863_ = lean_ctor_get(v___x_2831_, 0);
v_err_2864_ = lean_ctor_get(v___x_2831_, 1);
v_isSharedCheck_2871_ = !lean_is_exclusive(v___x_2831_);
if (v_isSharedCheck_2871_ == 0)
{
v___x_2866_ = v___x_2831_;
v_isShared_2867_ = v_isSharedCheck_2871_;
goto v_resetjp_2865_;
}
else
{
lean_inc(v_err_2864_);
lean_inc(v_pos_2863_);
lean_dec(v___x_2831_);
v___x_2866_ = lean_box(0);
v_isShared_2867_ = v_isSharedCheck_2871_;
goto v_resetjp_2865_;
}
v_resetjp_2865_:
{
lean_object* v___x_2869_; 
if (v_isShared_2867_ == 0)
{
v___x_2869_ = v___x_2866_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_pos_2863_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v_err_2864_);
v___x_2869_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
return v___x_2869_;
}
}
}
}
v___jp_2872_:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; 
lean_inc(v___y_2875_);
lean_inc_ref(v___y_2876_);
v___x_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___y_2876_);
lean_ctor_set(v___x_2877_, 1, v___y_2875_);
v___x_2878_ = lean_byte_array_size(v___y_2876_);
v___x_2879_ = lean_nat_dec_lt(v___y_2875_, v___x_2878_);
if (v___x_2879_ == 0)
{
lean_dec_ref(v___y_2876_);
lean_dec(v___y_2875_);
v___y_2827_ = v___y_2874_;
v___y_2828_ = v___y_2873_;
v_pos_2829_ = v___x_2877_;
goto v___jp_2826_;
}
else
{
uint8_t v___x_2880_; uint32_t v___x_2881_; uint32_t v___x_2882_; uint8_t v___x_2883_; 
v___x_2880_ = lean_byte_array_fget(v___y_2876_, v___y_2875_);
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2876_);
v___x_2881_ = lean_uint8_to_uint32(v___x_2880_);
v___x_2882_ = 32;
v___x_2883_ = lean_uint32_dec_eq(v___x_2881_, v___x_2882_);
if (v___x_2883_ == 0)
{
uint32_t v___x_2884_; uint8_t v___x_2885_; 
v___x_2884_ = 9;
v___x_2885_ = lean_uint32_dec_eq(v___x_2881_, v___x_2884_);
if (v___x_2885_ == 0)
{
v___y_2827_ = v___y_2874_;
v___y_2828_ = v___y_2873_;
v_pos_2829_ = v___x_2877_;
goto v___jp_2826_;
}
else
{
lean_dec_ref(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec_ref(v_mk_2812_);
v_pos_2823_ = v___x_2877_;
goto v___jp_2822_;
}
}
else
{
lean_dec_ref(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec_ref(v_mk_2812_);
v_pos_2823_ = v___x_2877_;
goto v___jp_2822_;
}
}
}
v___jp_2886_:
{
lean_object* v___x_2892_; uint8_t v___x_2893_; 
v___x_2892_ = lean_byte_array_size(v___y_2890_);
v___x_2893_ = lean_nat_dec_le(v___x_2892_, v___y_2891_);
if (v___x_2893_ == 0)
{
lean_dec(v___y_2887_);
v___y_2873_ = v___y_2889_;
v___y_2874_ = v___y_2888_;
v___y_2875_ = v___y_2891_;
v___y_2876_ = v___y_2890_;
goto v___jp_2872_;
}
else
{
uint8_t v___x_2894_; 
v___x_2894_ = lean_nat_dec_lt(v___y_2891_, v___y_2887_);
lean_dec(v___y_2887_);
if (v___x_2894_ == 0)
{
v___y_2873_ = v___y_2889_;
v___y_2874_ = v___y_2888_;
v___y_2875_ = v___y_2891_;
v___y_2876_ = v___y_2890_;
goto v___jp_2872_;
}
else
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; 
lean_dec_ref(v___y_2889_);
lean_dec_ref(v___y_2888_);
lean_dec_ref(v_mk_2812_);
v___x_2895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2895_, 0, v___y_2890_);
lean_ctor_set(v___x_2895_, 1, v___y_2891_);
v___x_2896_ = lean_box(0);
v___x_2897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2895_);
lean_ctor_set(v___x_2897_, 1, v___x_2896_);
return v___x_2897_;
}
}
}
v___jp_2898_:
{
uint8_t v___x_2906_; 
v___x_2906_ = lean_nat_dec_le(v___y_2903_, v___y_2905_);
if (v___x_2906_ == 0)
{
lean_dec(v___y_2905_);
v___y_2887_ = v___y_2899_;
v___y_2888_ = v___y_2902_;
v___y_2889_ = v___y_2901_;
v___y_2890_ = v___y_2904_;
v___y_2891_ = v___y_2903_;
goto v___jp_2886_;
}
else
{
lean_object* v___x_2907_; uint8_t v___x_2908_; 
v___x_2907_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2908_ = lean_nat_dec_lt(v___y_2905_, v___x_2907_);
if (v___x_2908_ == 0)
{
lean_dec(v___y_2905_);
v___y_2887_ = v___y_2899_;
v___y_2888_ = v___y_2902_;
v___y_2889_ = v___y_2901_;
v___y_2890_ = v___y_2904_;
v___y_2891_ = v___y_2903_;
goto v___jp_2886_;
}
else
{
size_t v___x_2909_; size_t v___x_2910_; size_t v___x_2911_; lean_object* v___x_2912_; 
v___x_2909_ = lean_usize_of_nat(v___y_2903_);
lean_dec(v___y_2903_);
v___x_2910_ = lean_usize_of_nat(v___y_2905_);
lean_dec(v___y_2905_);
lean_inc_ref(v___y_2900_);
v___x_2911_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2900_, v___y_2904_, v___x_2909_, v___x_2910_);
v___x_2912_ = lean_usize_to_nat(v___x_2911_);
v___y_2887_ = v___y_2899_;
v___y_2888_ = v___y_2902_;
v___y_2889_ = v___y_2901_;
v___y_2890_ = v___y_2904_;
v___y_2891_ = v___x_2912_;
goto v___jp_2886_;
}
}
}
v___jp_2913_:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v_stop_2922_; lean_object* v___x_2923_; uint8_t v___x_2924_; 
lean_inc_ref(v___y_2917_);
v___x_2920_ = l_ByteArray_toByteSlice(v___y_2917_, v_lower_2918_, v_upper_2919_);
v___x_2921_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_2922_ = lean_nat_add(v___y_2916_, v___y_2914_);
v___x_2923_ = lean_byte_array_size(v___y_2917_);
v___x_2924_ = lean_nat_dec_le(v_stop_2922_, v___x_2923_);
if (v___x_2924_ == 0)
{
v___y_2899_ = v_stop_2922_;
v___y_2900_ = v___x_2921_;
v___y_2901_ = v___x_2920_;
v___y_2902_ = v___y_2915_;
v___y_2903_ = v___y_2916_;
v___y_2904_ = v___y_2917_;
v___y_2905_ = v___x_2923_;
goto v___jp_2898_;
}
else
{
lean_inc(v_stop_2922_);
v___y_2899_ = v_stop_2922_;
v___y_2900_ = v___x_2921_;
v___y_2901_ = v___x_2920_;
v___y_2902_ = v___y_2915_;
v___y_2903_ = v___y_2916_;
v___y_2904_ = v___y_2917_;
v___y_2905_ = v_stop_2922_;
goto v___jp_2898_;
}
}
v___jp_2925_:
{
uint8_t v___x_2932_; 
v___x_2932_ = lean_nat_dec_le(v___y_2929_, v___y_2928_);
if (v___x_2932_ == 0)
{
v___y_2914_ = v___y_2926_;
v___y_2915_ = v___y_2927_;
v___y_2916_ = v___y_2929_;
v___y_2917_ = v___y_2930_;
v_lower_2918_ = v___y_2931_;
v_upper_2919_ = v___y_2928_;
goto v___jp_2913_;
}
else
{
lean_dec(v___y_2928_);
lean_inc(v___y_2929_);
v___y_2914_ = v___y_2926_;
v___y_2915_ = v___y_2927_;
v___y_2916_ = v___y_2929_;
v___y_2917_ = v___y_2930_;
v_lower_2918_ = v___y_2931_;
v_upper_2919_ = v___y_2929_;
goto v___jp_2913_;
}
}
v___jp_2933_:
{
lean_object* v___x_2939_; lean_object* v___x_2940_; uint8_t v___x_2941_; 
v___x_2939_ = lean_unsigned_to_nat(0u);
v___x_2940_ = lean_byte_array_size(v___y_2938_);
v___x_2941_ = lean_nat_dec_le(v___y_2935_, v___x_2939_);
if (v___x_2941_ == 0)
{
v___y_2926_ = v___y_2934_;
v___y_2927_ = v___y_2936_;
v___y_2928_ = v___x_2940_;
v___y_2929_ = v___y_2937_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___y_2935_;
goto v___jp_2925_;
}
else
{
lean_dec(v___y_2935_);
v___y_2926_ = v___y_2934_;
v___y_2927_ = v___y_2936_;
v___y_2928_ = v___x_2940_;
v___y_2929_ = v___y_2937_;
v___y_2930_ = v___y_2938_;
v___y_2931_ = v___x_2939_;
goto v___jp_2925_;
}
}
v___jp_2942_:
{
lean_object* v___x_2949_; uint8_t v___x_2950_; 
v___x_2949_ = lean_byte_array_size(v___y_2947_);
v___x_2950_ = lean_nat_dec_le(v___x_2949_, v___y_2948_);
if (v___x_2950_ == 0)
{
lean_dec(v___y_2946_);
v___y_2934_ = v___y_2943_;
v___y_2935_ = v___y_2944_;
v___y_2936_ = v___y_2945_;
v___y_2937_ = v___y_2948_;
v___y_2938_ = v___y_2947_;
goto v___jp_2933_;
}
else
{
uint8_t v___x_2951_; 
v___x_2951_ = lean_nat_dec_lt(v___y_2948_, v___y_2946_);
lean_dec(v___y_2946_);
if (v___x_2951_ == 0)
{
v___y_2934_ = v___y_2943_;
v___y_2935_ = v___y_2944_;
v___y_2936_ = v___y_2945_;
v___y_2937_ = v___y_2948_;
v___y_2938_ = v___y_2947_;
goto v___jp_2933_;
}
else
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
lean_dec_ref(v_mk_2812_);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___y_2947_);
lean_ctor_set(v___x_2952_, 1, v___y_2948_);
v___x_2953_ = lean_box(0);
v___x_2954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2952_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
return v___x_2954_;
}
}
}
v___jp_2955_:
{
uint8_t v___x_2963_; 
v___x_2963_ = lean_nat_dec_le(v___y_2958_, v___y_2962_);
if (v___x_2963_ == 0)
{
lean_dec(v___y_2962_);
lean_inc(v___y_2958_);
v___y_2943_ = v___y_2956_;
v___y_2944_ = v___y_2958_;
v___y_2945_ = v___y_2957_;
v___y_2946_ = v___y_2961_;
v___y_2947_ = v___y_2960_;
v___y_2948_ = v___y_2958_;
goto v___jp_2942_;
}
else
{
lean_object* v___x_2964_; uint8_t v___x_2965_; 
v___x_2964_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2965_ = lean_nat_dec_lt(v___y_2962_, v___x_2964_);
if (v___x_2965_ == 0)
{
lean_dec(v___y_2962_);
lean_inc(v___y_2958_);
v___y_2943_ = v___y_2956_;
v___y_2944_ = v___y_2958_;
v___y_2945_ = v___y_2957_;
v___y_2946_ = v___y_2961_;
v___y_2947_ = v___y_2960_;
v___y_2948_ = v___y_2958_;
goto v___jp_2942_;
}
else
{
size_t v___x_2966_; size_t v___x_2967_; size_t v___x_2968_; lean_object* v___x_2969_; 
v___x_2966_ = lean_usize_of_nat(v___y_2958_);
v___x_2967_ = lean_usize_of_nat(v___y_2962_);
lean_dec(v___y_2962_);
lean_inc_ref(v___y_2959_);
v___x_2968_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2959_, v___y_2960_, v___x_2966_, v___x_2967_);
v___x_2969_ = lean_usize_to_nat(v___x_2968_);
v___y_2943_ = v___y_2956_;
v___y_2944_ = v___y_2958_;
v___y_2945_ = v___y_2957_;
v___y_2946_ = v___y_2961_;
v___y_2947_ = v___y_2960_;
v___y_2948_ = v___x_2969_;
goto v___jp_2942_;
}
}
}
v___jp_2970_:
{
lean_object* v___x_2976_; lean_object* v_stop_2977_; lean_object* v___x_2978_; uint8_t v___x_2979_; 
v___x_2976_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_2977_ = lean_nat_add(v_idx_2975_, v___y_2973_);
v___x_2978_ = lean_byte_array_size(v_array_2974_);
v___x_2979_ = lean_nat_dec_le(v_stop_2977_, v___x_2978_);
if (v___x_2979_ == 0)
{
v___y_2956_ = v___y_2971_;
v___y_2957_ = v___y_2972_;
v___y_2958_ = v_idx_2975_;
v___y_2959_ = v___x_2976_;
v___y_2960_ = v_array_2974_;
v___y_2961_ = v_stop_2977_;
v___y_2962_ = v___x_2978_;
goto v___jp_2955_;
}
else
{
lean_inc(v_stop_2977_);
v___y_2956_ = v___y_2971_;
v___y_2957_ = v___y_2972_;
v___y_2958_ = v_idx_2975_;
v___y_2959_ = v___x_2976_;
v___y_2960_ = v_array_2974_;
v___y_2961_ = v_stop_2977_;
v___y_2962_ = v_stop_2977_;
goto v___jp_2955_;
}
}
v___jp_2980_:
{
uint8_t v___x_2987_; 
v___x_2987_ = lean_nat_dec_lt(v___y_2982_, v___y_2983_);
lean_dec(v___y_2983_);
if (v___x_2987_ == 0)
{
v___y_2971_ = v___y_2981_;
v___y_2972_ = v___y_2984_;
v___y_2973_ = v___y_2986_;
v_array_2974_ = v___y_2985_;
v_idx_2975_ = v___y_2982_;
goto v___jp_2970_;
}
else
{
lean_object* v___x_2988_; uint8_t v___x_2989_; uint32_t v___x_2990_; uint32_t v___x_2991_; uint8_t v___x_2992_; 
lean_inc(v___y_2982_);
lean_inc_ref(v___y_2985_);
v___x_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___y_2985_);
lean_ctor_set(v___x_2988_, 1, v___y_2982_);
v___x_2989_ = lean_byte_array_fget(v___y_2985_, v___y_2982_);
v___x_2990_ = lean_uint8_to_uint32(v___x_2989_);
v___x_2991_ = 32;
v___x_2992_ = lean_uint32_dec_eq(v___x_2990_, v___x_2991_);
if (v___x_2992_ == 0)
{
uint32_t v___x_2993_; uint8_t v___x_2994_; 
v___x_2993_ = 9;
v___x_2994_ = lean_uint32_dec_eq(v___x_2990_, v___x_2993_);
if (v___x_2994_ == 0)
{
lean_dec_ref_known(v___x_2988_, 2);
v___y_2971_ = v___y_2981_;
v___y_2972_ = v___y_2984_;
v___y_2973_ = v___y_2986_;
v_array_2974_ = v___y_2985_;
v_idx_2975_ = v___y_2982_;
goto v___jp_2970_;
}
else
{
lean_dec_ref(v___y_2985_);
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2982_);
lean_dec_ref(v_mk_2812_);
v_pos_2819_ = v___x_2988_;
goto v___jp_2818_;
}
}
else
{
lean_dec_ref(v___y_2985_);
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2982_);
lean_dec_ref(v_mk_2812_);
v_pos_2819_ = v___x_2988_;
goto v___jp_2818_;
}
}
}
v___jp_2995_:
{
uint8_t v___x_3003_; 
v___x_3003_ = lean_nat_dec_le(v___y_2997_, v___y_3002_);
if (v___x_3003_ == 0)
{
lean_dec(v___y_2998_);
v___y_2981_ = v___y_2996_;
v___y_2982_ = v___y_3002_;
v___y_2983_ = v___y_2997_;
v___y_2984_ = v___y_2999_;
v___y_2985_ = v___y_3000_;
v___y_2986_ = v___y_3001_;
goto v___jp_2980_;
}
else
{
uint8_t v___x_3004_; 
v___x_3004_ = lean_nat_dec_lt(v___y_3002_, v___y_2998_);
lean_dec(v___y_2998_);
if (v___x_3004_ == 0)
{
v___y_2981_ = v___y_2996_;
v___y_2982_ = v___y_3002_;
v___y_2983_ = v___y_2997_;
v___y_2984_ = v___y_2999_;
v___y_2985_ = v___y_3000_;
v___y_2986_ = v___y_3001_;
goto v___jp_2980_;
}
else
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
lean_dec_ref(v___y_2999_);
lean_dec(v___y_2997_);
lean_dec_ref(v_mk_2812_);
v___x_3005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___y_3000_);
lean_ctor_set(v___x_3005_, 1, v___y_3002_);
v___x_3006_ = lean_box(0);
v___x_3007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3007_, 0, v___x_3005_);
lean_ctor_set(v___x_3007_, 1, v___x_3006_);
return v___x_3007_;
}
}
}
v___jp_3008_:
{
uint8_t v___x_3018_; 
v___x_3018_ = lean_nat_dec_le(v___y_3015_, v___y_3017_);
if (v___x_3018_ == 0)
{
lean_dec(v___y_3017_);
v___y_2996_ = v___y_3009_;
v___y_2997_ = v___y_3010_;
v___y_2998_ = v___y_3012_;
v___y_2999_ = v___y_3011_;
v___y_3000_ = v___y_3013_;
v___y_3001_ = v___y_3016_;
v___y_3002_ = v___y_3015_;
goto v___jp_2995_;
}
else
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3020_ = lean_nat_dec_lt(v___y_3017_, v___x_3019_);
if (v___x_3020_ == 0)
{
lean_dec(v___y_3017_);
v___y_2996_ = v___y_3009_;
v___y_2997_ = v___y_3010_;
v___y_2998_ = v___y_3012_;
v___y_2999_ = v___y_3011_;
v___y_3000_ = v___y_3013_;
v___y_3001_ = v___y_3016_;
v___y_3002_ = v___y_3015_;
goto v___jp_2995_;
}
else
{
size_t v___x_3021_; size_t v___x_3022_; size_t v___x_3023_; lean_object* v___x_3024_; 
v___x_3021_ = lean_usize_of_nat(v___y_3015_);
lean_dec(v___y_3015_);
v___x_3022_ = lean_usize_of_nat(v___y_3017_);
lean_dec(v___y_3017_);
lean_inc_ref(v___y_3014_);
v___x_3023_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3014_, v___y_3013_, v___x_3021_, v___x_3022_);
v___x_3024_ = lean_usize_to_nat(v___x_3023_);
v___y_2996_ = v___y_3009_;
v___y_2997_ = v___y_3010_;
v___y_2998_ = v___y_3012_;
v___y_2999_ = v___y_3011_;
v___y_3000_ = v___y_3013_;
v___y_3001_ = v___y_3016_;
v___y_3002_ = v___x_3024_;
goto v___jp_2995_;
}
}
}
v___jp_3025_:
{
lean_object* v___x_3032_; uint8_t v___x_3033_; 
v___x_3032_ = lean_byte_array_size(v_array_3030_);
v___x_3033_ = lean_nat_dec_lt(v_idx_3031_, v___x_3032_);
if (v___x_3033_ == 0)
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
lean_dec(v_idx_3031_);
lean_dec_ref(v_array_3030_);
lean_dec_ref(v___y_3027_);
lean_dec_ref(v_mk_2812_);
v___x_3034_ = lean_box(0);
v___x_3035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3035_, 0, v___y_3029_);
lean_ctor_set(v___x_3035_, 1, v___x_3034_);
return v___x_3035_;
}
else
{
uint8_t v___x_3036_; uint8_t v_got_3037_; uint8_t v___x_3038_; 
v___x_3036_ = 58;
v_got_3037_ = lean_byte_array_fget(v_array_3030_, v_idx_3031_);
v___x_3038_ = lean_uint8_dec_eq(v_got_3037_, v___x_3036_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
lean_dec(v_idx_3031_);
lean_dec_ref(v_array_3030_);
lean_dec_ref(v___y_3027_);
lean_dec_ref(v_mk_2812_);
v___x_3039_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3040_, 0, v___y_3029_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
return v___x_3040_;
}
else
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v_stop_3044_; uint8_t v___x_3045_; 
lean_dec_ref(v___y_3029_);
v___x_3041_ = lean_unsigned_to_nat(1u);
v___x_3042_ = lean_nat_add(v_idx_3031_, v___x_3041_);
lean_dec(v_idx_3031_);
v___x_3043_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3044_ = lean_nat_add(v___x_3042_, v___y_3026_);
v___x_3045_ = lean_nat_dec_le(v_stop_3044_, v___x_3032_);
if (v___x_3045_ == 0)
{
v___y_3009_ = v___y_3026_;
v___y_3010_ = v___x_3032_;
v___y_3011_ = v___y_3027_;
v___y_3012_ = v_stop_3044_;
v___y_3013_ = v_array_3030_;
v___y_3014_ = v___x_3043_;
v___y_3015_ = v___x_3042_;
v___y_3016_ = v___y_3028_;
v___y_3017_ = v___x_3032_;
goto v___jp_3008_;
}
else
{
lean_inc(v_stop_3044_);
v___y_3009_ = v___y_3026_;
v___y_3010_ = v___x_3032_;
v___y_3011_ = v___y_3027_;
v___y_3012_ = v_stop_3044_;
v___y_3013_ = v_array_3030_;
v___y_3014_ = v___x_3043_;
v___y_3015_ = v___x_3042_;
v___y_3016_ = v___y_3028_;
v___y_3017_ = v_stop_3044_;
goto v___jp_3008_;
}
}
}
}
v___jp_3046_:
{
uint32_t v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = 97;
v___x_3055_ = lean_uint32_dec_le(v___x_3054_, v___y_3052_);
if (v___x_3055_ == 0)
{
v___y_3026_ = v___y_3047_;
v___y_3027_ = v___y_3049_;
v___y_3028_ = v___y_3053_;
v___y_3029_ = v___y_3051_;
v_array_3030_ = v___y_3048_;
v_idx_3031_ = v___y_3050_;
goto v___jp_3025_;
}
else
{
uint32_t v___x_3056_; uint8_t v___x_3057_; 
v___x_3056_ = 122;
v___x_3057_ = lean_uint32_dec_le(v___y_3052_, v___x_3056_);
if (v___x_3057_ == 0)
{
v___y_3026_ = v___y_3047_;
v___y_3027_ = v___y_3049_;
v___y_3028_ = v___y_3053_;
v___y_3029_ = v___y_3051_;
v_array_3030_ = v___y_3048_;
v_idx_3031_ = v___y_3050_;
goto v___jp_3025_;
}
else
{
lean_dec(v___y_3050_);
lean_dec_ref(v___y_3049_);
lean_dec_ref(v___y_3048_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3051_;
goto v___jp_2814_;
}
}
}
v___jp_3058_:
{
uint32_t v___x_3066_; uint8_t v___x_3067_; 
v___x_3066_ = 65;
v___x_3067_ = lean_uint32_dec_le(v___x_3066_, v___y_3064_);
if (v___x_3067_ == 0)
{
v___y_3047_ = v___y_3059_;
v___y_3048_ = v___y_3060_;
v___y_3049_ = v___y_3061_;
v___y_3050_ = v___y_3062_;
v___y_3051_ = v___y_3063_;
v___y_3052_ = v___y_3064_;
v___y_3053_ = v___y_3065_;
goto v___jp_3046_;
}
else
{
uint32_t v___x_3068_; uint8_t v___x_3069_; 
v___x_3068_ = 90;
v___x_3069_ = lean_uint32_dec_le(v___y_3064_, v___x_3068_);
if (v___x_3069_ == 0)
{
v___y_3047_ = v___y_3059_;
v___y_3048_ = v___y_3060_;
v___y_3049_ = v___y_3061_;
v___y_3050_ = v___y_3062_;
v___y_3051_ = v___y_3063_;
v___y_3052_ = v___y_3064_;
v___y_3053_ = v___y_3065_;
goto v___jp_3046_;
}
else
{
lean_dec(v___y_3062_);
lean_dec_ref(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3063_;
goto v___jp_2814_;
}
}
}
v___jp_3070_:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; uint8_t v___x_3081_; 
lean_inc_ref(v___y_3073_);
v___x_3079_ = l_ByteArray_toByteSlice(v___y_3073_, v_lower_3077_, v_upper_3078_);
v___x_3080_ = l_ByteSlice_size(v___x_3079_);
v___x_3081_ = lean_nat_dec_eq(v___x_3080_, v___y_3071_);
lean_dec(v___x_3080_);
if (v___x_3081_ == 0)
{
v___y_3026_ = v___y_3072_;
v___y_3027_ = v___x_3079_;
v___y_3028_ = v___y_3076_;
v___y_3029_ = v___y_3075_;
v_array_3030_ = v___y_3073_;
v_idx_3031_ = v___y_3074_;
goto v___jp_3025_;
}
else
{
lean_object* v___x_3082_; uint8_t v___x_3083_; 
v___x_3082_ = lean_byte_array_size(v___y_3073_);
v___x_3083_ = lean_nat_dec_lt(v___y_3074_, v___x_3082_);
if (v___x_3083_ == 0)
{
v___y_3026_ = v___y_3072_;
v___y_3027_ = v___x_3079_;
v___y_3028_ = v___y_3076_;
v___y_3029_ = v___y_3075_;
v_array_3030_ = v___y_3073_;
v_idx_3031_ = v___y_3074_;
goto v___jp_3025_;
}
else
{
uint8_t v___x_3084_; uint32_t v___x_3085_; uint32_t v___x_3086_; uint8_t v___x_3087_; 
v___x_3084_ = lean_byte_array_fget(v___y_3073_, v___y_3074_);
v___x_3085_ = lean_uint8_to_uint32(v___x_3084_);
v___x_3086_ = 33;
v___x_3087_ = lean_uint32_dec_eq(v___x_3085_, v___x_3086_);
if (v___x_3087_ == 0)
{
uint32_t v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = 35;
v___x_3089_ = lean_uint32_dec_eq(v___x_3085_, v___x_3088_);
if (v___x_3089_ == 0)
{
uint32_t v___x_3090_; uint8_t v___x_3091_; 
v___x_3090_ = 36;
v___x_3091_ = lean_uint32_dec_eq(v___x_3085_, v___x_3090_);
if (v___x_3091_ == 0)
{
uint32_t v___x_3092_; uint8_t v___x_3093_; 
v___x_3092_ = 37;
v___x_3093_ = lean_uint32_dec_eq(v___x_3085_, v___x_3092_);
if (v___x_3093_ == 0)
{
uint32_t v___x_3094_; uint8_t v___x_3095_; 
v___x_3094_ = 38;
v___x_3095_ = lean_uint32_dec_eq(v___x_3085_, v___x_3094_);
if (v___x_3095_ == 0)
{
uint32_t v___x_3096_; uint8_t v___x_3097_; 
v___x_3096_ = 39;
v___x_3097_ = lean_uint32_dec_eq(v___x_3085_, v___x_3096_);
if (v___x_3097_ == 0)
{
uint32_t v___x_3098_; uint8_t v___x_3099_; 
v___x_3098_ = 42;
v___x_3099_ = lean_uint32_dec_eq(v___x_3085_, v___x_3098_);
if (v___x_3099_ == 0)
{
uint32_t v___x_3100_; uint8_t v___x_3101_; 
v___x_3100_ = 43;
v___x_3101_ = lean_uint32_dec_eq(v___x_3085_, v___x_3100_);
if (v___x_3101_ == 0)
{
uint32_t v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = 45;
v___x_3103_ = lean_uint32_dec_eq(v___x_3085_, v___x_3102_);
if (v___x_3103_ == 0)
{
uint32_t v___x_3104_; uint8_t v___x_3105_; 
v___x_3104_ = 46;
v___x_3105_ = lean_uint32_dec_eq(v___x_3085_, v___x_3104_);
if (v___x_3105_ == 0)
{
uint32_t v___x_3106_; uint8_t v___x_3107_; 
v___x_3106_ = 94;
v___x_3107_ = lean_uint32_dec_eq(v___x_3085_, v___x_3106_);
if (v___x_3107_ == 0)
{
uint32_t v___x_3108_; uint8_t v___x_3109_; 
v___x_3108_ = 95;
v___x_3109_ = lean_uint32_dec_eq(v___x_3085_, v___x_3108_);
if (v___x_3109_ == 0)
{
uint32_t v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = 96;
v___x_3111_ = lean_uint32_dec_eq(v___x_3085_, v___x_3110_);
if (v___x_3111_ == 0)
{
uint32_t v___x_3112_; uint8_t v___x_3113_; 
v___x_3112_ = 124;
v___x_3113_ = lean_uint32_dec_eq(v___x_3085_, v___x_3112_);
if (v___x_3113_ == 0)
{
uint32_t v___x_3114_; uint8_t v___x_3115_; 
v___x_3114_ = 126;
v___x_3115_ = lean_uint32_dec_eq(v___x_3085_, v___x_3114_);
if (v___x_3115_ == 0)
{
uint32_t v___x_3116_; uint8_t v___x_3117_; 
v___x_3116_ = 48;
v___x_3117_ = lean_uint32_dec_le(v___x_3116_, v___x_3085_);
if (v___x_3117_ == 0)
{
v___y_3059_ = v___y_3072_;
v___y_3060_ = v___y_3073_;
v___y_3061_ = v___x_3079_;
v___y_3062_ = v___y_3074_;
v___y_3063_ = v___y_3075_;
v___y_3064_ = v___x_3085_;
v___y_3065_ = v___y_3076_;
goto v___jp_3058_;
}
else
{
uint32_t v___x_3118_; uint8_t v___x_3119_; 
v___x_3118_ = 57;
v___x_3119_ = lean_uint32_dec_le(v___x_3085_, v___x_3118_);
if (v___x_3119_ == 0)
{
v___y_3059_ = v___y_3072_;
v___y_3060_ = v___y_3073_;
v___y_3061_ = v___x_3079_;
v___y_3062_ = v___y_3074_;
v___y_3063_ = v___y_3075_;
v___y_3064_ = v___x_3085_;
v___y_3065_ = v___y_3076_;
goto v___jp_3058_;
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
else
{
lean_dec_ref(v___x_3079_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_mk_2812_);
v_pos_2815_ = v___y_3075_;
goto v___jp_2814_;
}
}
}
}
v___jp_3120_:
{
uint8_t v___x_3129_; 
v___x_3129_ = lean_nat_dec_le(v___y_3124_, v___y_3125_);
if (v___x_3129_ == 0)
{
v___y_3071_ = v___y_3122_;
v___y_3072_ = v___y_3121_;
v___y_3073_ = v___y_3123_;
v___y_3074_ = v___y_3124_;
v___y_3075_ = v___y_3126_;
v___y_3076_ = v___y_3127_;
v_lower_3077_ = v___y_3128_;
v_upper_3078_ = v___y_3125_;
goto v___jp_3070_;
}
else
{
lean_dec(v___y_3125_);
lean_inc(v___y_3124_);
v___y_3071_ = v___y_3122_;
v___y_3072_ = v___y_3121_;
v___y_3073_ = v___y_3123_;
v___y_3074_ = v___y_3124_;
v___y_3075_ = v___y_3126_;
v___y_3076_ = v___y_3127_;
v_lower_3077_ = v___y_3128_;
v_upper_3078_ = v___y_3124_;
goto v___jp_3070_;
}
}
v___jp_3130_:
{
uint8_t v___x_3138_; 
v___x_3138_ = lean_nat_dec_eq(v___y_3135_, v___y_3137_);
if (v___x_3138_ == 0)
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; 
lean_dec_ref(v___y_3134_);
lean_inc(v___y_3135_);
lean_inc_ref(v___y_3133_);
v___x_3139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3139_, 0, v___y_3133_);
lean_ctor_set(v___x_3139_, 1, v___y_3135_);
v___x_3140_ = lean_unsigned_to_nat(0u);
v___x_3141_ = lean_byte_array_size(v___y_3133_);
v___x_3142_ = lean_nat_dec_le(v___y_3137_, v___x_3140_);
if (v___x_3142_ == 0)
{
v___y_3121_ = v___y_3131_;
v___y_3122_ = v___y_3132_;
v___y_3123_ = v___y_3133_;
v___y_3124_ = v___y_3135_;
v___y_3125_ = v___x_3141_;
v___y_3126_ = v___x_3139_;
v___y_3127_ = v___y_3136_;
v___y_3128_ = v___y_3137_;
goto v___jp_3120_;
}
else
{
lean_dec(v___y_3137_);
v___y_3121_ = v___y_3131_;
v___y_3122_ = v___y_3132_;
v___y_3123_ = v___y_3133_;
v___y_3124_ = v___y_3135_;
v___y_3125_ = v___x_3141_;
v___y_3126_ = v___x_3139_;
v___y_3127_ = v___y_3136_;
v___y_3128_ = v___x_3140_;
goto v___jp_3120_;
}
}
else
{
lean_object* v___x_3143_; lean_object* v___x_3144_; 
lean_dec(v___y_3137_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3133_);
lean_dec_ref(v_mk_2812_);
v___x_3143_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3144_, 0, v___y_3134_);
lean_ctor_set(v___x_3144_, 1, v___x_3143_);
return v___x_3144_;
}
}
v___jp_3145_:
{
lean_object* v___x_3154_; uint8_t v___x_3155_; 
v___x_3154_ = lean_byte_array_size(v___y_3148_);
v___x_3155_ = lean_nat_dec_le(v___x_3154_, v___y_3153_);
if (v___x_3155_ == 0)
{
lean_dec(v___y_3150_);
v___y_3131_ = v___y_3147_;
v___y_3132_ = v___y_3146_;
v___y_3133_ = v___y_3148_;
v___y_3134_ = v___y_3149_;
v___y_3135_ = v___y_3153_;
v___y_3136_ = v___y_3152_;
v___y_3137_ = v___y_3151_;
goto v___jp_3130_;
}
else
{
uint8_t v___x_3156_; 
v___x_3156_ = lean_nat_dec_lt(v___y_3153_, v___y_3150_);
lean_dec(v___y_3150_);
if (v___x_3156_ == 0)
{
v___y_3131_ = v___y_3147_;
v___y_3132_ = v___y_3146_;
v___y_3133_ = v___y_3148_;
v___y_3134_ = v___y_3149_;
v___y_3135_ = v___y_3153_;
v___y_3136_ = v___y_3152_;
v___y_3137_ = v___y_3151_;
goto v___jp_3130_;
}
else
{
lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; 
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3149_);
lean_dec_ref(v_mk_2812_);
v___x_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3157_, 0, v___y_3148_);
lean_ctor_set(v___x_3157_, 1, v___y_3153_);
v___x_3158_ = lean_box(0);
v___x_3159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3157_);
lean_ctor_set(v___x_3159_, 1, v___x_3158_);
return v___x_3159_;
}
}
}
v___jp_3160_:
{
uint8_t v___x_3170_; 
v___x_3170_ = lean_nat_dec_le(v___y_3168_, v___y_3169_);
if (v___x_3170_ == 0)
{
lean_dec(v___y_3169_);
lean_inc(v___y_3168_);
v___y_3146_ = v___y_3162_;
v___y_3147_ = v___y_3161_;
v___y_3148_ = v___y_3163_;
v___y_3149_ = v___y_3164_;
v___y_3150_ = v___y_3165_;
v___y_3151_ = v___y_3168_;
v___y_3152_ = v___y_3167_;
v___y_3153_ = v___y_3168_;
goto v___jp_3145_;
}
else
{
lean_object* v___x_3171_; uint8_t v___x_3172_; 
v___x_3171_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3172_ = lean_nat_dec_lt(v___y_3169_, v___x_3171_);
if (v___x_3172_ == 0)
{
lean_dec(v___y_3169_);
lean_inc(v___y_3168_);
v___y_3146_ = v___y_3162_;
v___y_3147_ = v___y_3161_;
v___y_3148_ = v___y_3163_;
v___y_3149_ = v___y_3164_;
v___y_3150_ = v___y_3165_;
v___y_3151_ = v___y_3168_;
v___y_3152_ = v___y_3167_;
v___y_3153_ = v___y_3168_;
goto v___jp_3145_;
}
else
{
size_t v___x_3173_; size_t v___x_3174_; size_t v___x_3175_; lean_object* v___x_3176_; 
v___x_3173_ = lean_usize_of_nat(v___y_3168_);
v___x_3174_ = lean_usize_of_nat(v___y_3169_);
lean_dec(v___y_3169_);
lean_inc_ref(v___y_3166_);
v___x_3175_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3166_, v___y_3163_, v___x_3173_, v___x_3174_);
v___x_3176_ = lean_usize_to_nat(v___x_3175_);
v___y_3146_ = v___y_3162_;
v___y_3147_ = v___y_3161_;
v___y_3148_ = v___y_3163_;
v___y_3149_ = v___y_3164_;
v___y_3150_ = v___y_3165_;
v___y_3151_ = v___y_3168_;
v___y_3152_ = v___y_3167_;
v___y_3153_ = v___x_3176_;
goto v___jp_3145_;
}
}
}
v___jp_3177_:
{
lean_object* v_maxHeaderNameLength_3179_; lean_object* v_maxHeaderValueLength_3180_; lean_object* v_maxSpaceSequence_3181_; lean_object* v_array_3182_; lean_object* v_idx_3183_; lean_object* v___x_3184_; lean_object* v_stop_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; 
v_maxHeaderNameLength_3179_ = lean_ctor_get(v_limits_2811_, 8);
v_maxHeaderValueLength_3180_ = lean_ctor_get(v_limits_2811_, 9);
v_maxSpaceSequence_3181_ = lean_ctor_get(v_limits_2811_, 10);
v_array_3182_ = lean_ctor_get(v_pos_3178_, 0);
lean_inc_ref(v_array_3182_);
v_idx_3183_ = lean_ctor_get(v_pos_3178_, 1);
lean_inc(v_idx_3183_);
v___x_3184_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3185_ = lean_nat_add(v_idx_3183_, v_maxHeaderNameLength_3179_);
v___x_3186_ = lean_byte_array_size(v_array_3182_);
v___x_3187_ = lean_nat_dec_le(v_stop_3185_, v___x_3186_);
if (v___x_3187_ == 0)
{
v___y_3161_ = v_maxSpaceSequence_3181_;
v___y_3162_ = v_maxHeaderNameLength_3179_;
v___y_3163_ = v_array_3182_;
v___y_3164_ = v_pos_3178_;
v___y_3165_ = v_stop_3185_;
v___y_3166_ = v___x_3184_;
v___y_3167_ = v_maxHeaderValueLength_3180_;
v___y_3168_ = v_idx_3183_;
v___y_3169_ = v___x_3186_;
goto v___jp_3160_;
}
else
{
lean_inc(v_stop_3185_);
v___y_3161_ = v_maxSpaceSequence_3181_;
v___y_3162_ = v_maxHeaderNameLength_3179_;
v___y_3163_ = v_array_3182_;
v___y_3164_ = v_pos_3178_;
v___y_3165_ = v_stop_3185_;
v___y_3166_ = v___x_3184_;
v___y_3167_ = v_maxHeaderValueLength_3180_;
v___y_3168_ = v_idx_3183_;
v___y_3169_ = v_stop_3185_;
goto v___jp_3160_;
}
}
v___jp_3188_:
{
lean_object* v___x_3190_; lean_object* v___x_3191_; 
v___x_3190_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3191_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3190_, v_pos_3189_);
if (lean_obj_tag(v___x_3191_) == 0)
{
lean_object* v_pos_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3200_; 
v_pos_3192_ = lean_ctor_get(v___x_3191_, 0);
v_isSharedCheck_3200_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3200_ == 0)
{
lean_object* v_unused_3201_; 
v_unused_3201_ = lean_ctor_get(v___x_3191_, 1);
lean_dec(v_unused_3201_);
v___x_3194_ = v___x_3191_;
v_isShared_3195_ = v_isSharedCheck_3200_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_pos_3192_);
lean_dec(v___x_3191_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3200_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3196_; lean_object* v___x_3198_; 
v___x_3196_ = lean_box(0);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 1, v___x_3196_);
v___x_3198_ = v___x_3194_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3199_; 
v_reuseFailAlloc_3199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3199_, 0, v_pos_3192_);
lean_ctor_set(v_reuseFailAlloc_3199_, 1, v___x_3196_);
v___x_3198_ = v_reuseFailAlloc_3199_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
return v___x_3198_;
}
}
}
else
{
lean_object* v_pos_3202_; lean_object* v_err_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3210_; 
v_pos_3202_ = lean_ctor_get(v___x_3191_, 0);
v_err_3203_ = lean_ctor_get(v___x_3191_, 1);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3205_ = v___x_3191_;
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_err_3203_);
lean_inc(v_pos_3202_);
lean_dec(v___x_3191_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3208_; 
if (v_isShared_3206_ == 0)
{
v___x_3208_ = v___x_3205_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v_pos_3202_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v_err_3203_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object* v_limits_3220_, lean_object* v_mk_3221_, lean_object* v_a_3222_){
_start:
{
lean_object* v_res_3223_; 
v_res_3223_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(v_limits_3220_, v_mk_3221_, v_a_3222_);
lean_dec_ref(v_limits_3220_);
return v_res_3223_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object* v_00_u03b2_3224_, lean_object* v_limits_3225_, lean_object* v_mk_3226_, lean_object* v_a_3227_){
_start:
{
lean_object* v_pos_3229_; lean_object* v_pos_3233_; lean_object* v_pos_3237_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v_pos_3243_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v_lower_3332_; lean_object* v_upper_3333_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3348_; lean_object* v___y_3349_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3370_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v___y_3385_; lean_object* v___y_3386_; lean_object* v___y_3387_; lean_object* v_array_3388_; lean_object* v_idx_3389_; lean_object* v___y_3395_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v___y_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3410_; lean_object* v___y_3411_; lean_object* v___y_3412_; lean_object* v___y_3413_; lean_object* v___y_3414_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v___y_3423_; lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3427_; lean_object* v___y_3428_; lean_object* v___y_3429_; lean_object* v___y_3430_; lean_object* v___y_3431_; lean_object* v___y_3440_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___y_3443_; lean_object* v_array_3444_; lean_object* v_idx_3445_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; uint32_t v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; uint32_t v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3485_; lean_object* v___y_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v___y_3489_; lean_object* v___y_3490_; lean_object* v_lower_3491_; lean_object* v_upper_3492_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___y_3537_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3542_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; lean_object* v___y_3582_; lean_object* v___y_3583_; lean_object* v_pos_3592_; lean_object* v_pos_3603_; lean_object* v_array_3625_; lean_object* v_idx_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; 
v_array_3625_ = lean_ctor_get(v_a_3227_, 0);
v_idx_3626_ = lean_ctor_get(v_a_3227_, 1);
v___x_3627_ = lean_byte_array_size(v_array_3625_);
v___x_3628_ = lean_nat_dec_lt(v_idx_3626_, v___x_3627_);
if (v___x_3628_ == 0)
{
v_pos_3592_ = v_a_3227_;
goto v___jp_3591_;
}
else
{
uint8_t v___x_3629_; uint8_t v___x_3630_; uint8_t v___x_3631_; 
v___x_3629_ = lean_byte_array_fget(v_array_3625_, v_idx_3626_);
v___x_3630_ = 13;
v___x_3631_ = lean_uint8_dec_eq(v___x_3629_, v___x_3630_);
if (v___x_3631_ == 0)
{
uint8_t v___x_3632_; uint8_t v___x_3633_; 
v___x_3632_ = 10;
v___x_3633_ = lean_uint8_dec_eq(v___x_3629_, v___x_3632_);
if (v___x_3633_ == 0)
{
v_pos_3592_ = v_a_3227_;
goto v___jp_3591_;
}
else
{
lean_dec_ref(v_mk_3226_);
v_pos_3603_ = v_a_3227_;
goto v___jp_3602_;
}
}
else
{
lean_dec_ref(v_mk_3226_);
v_pos_3603_ = v_a_3227_;
goto v___jp_3602_;
}
}
v___jp_3228_:
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___x_3230_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3231_, 0, v_pos_3229_);
lean_ctor_set(v___x_3231_, 1, v___x_3230_);
return v___x_3231_;
}
v___jp_3232_:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3235_, 0, v_pos_3233_);
lean_ctor_set(v___x_3235_, 1, v___x_3234_);
return v___x_3235_;
}
v___jp_3236_:
{
lean_object* v___x_3238_; lean_object* v___x_3239_; 
v___x_3238_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3239_, 0, v_pos_3237_);
lean_ctor_set(v___x_3239_, 1, v___x_3238_);
return v___x_3239_;
}
v___jp_3240_:
{
lean_object* v___x_3244_; lean_object* v___x_3245_; 
lean_inc_ref(v___y_3242_);
v___x_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3244_, 0, v___y_3242_);
v___x_3245_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3225_, v___x_3244_, v_pos_3243_);
lean_dec_ref_known(v___x_3244_, 1);
if (lean_obj_tag(v___x_3245_) == 0)
{
lean_object* v_pos_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; 
v_pos_3246_ = lean_ctor_get(v___x_3245_, 0);
lean_inc(v_pos_3246_);
lean_dec_ref_known(v___x_3245_, 2);
v___x_3247_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3248_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3247_, v_pos_3246_);
if (lean_obj_tag(v___x_3248_) == 0)
{
lean_object* v_pos_3249_; lean_object* v___x_3251_; uint8_t v_isShared_3252_; uint8_t v_isSharedCheck_3266_; 
v_pos_3249_ = lean_ctor_get(v___x_3248_, 0);
v_isSharedCheck_3266_ = !lean_is_exclusive(v___x_3248_);
if (v_isSharedCheck_3266_ == 0)
{
lean_object* v_unused_3267_; 
v_unused_3267_ = lean_ctor_get(v___x_3248_, 1);
lean_dec(v_unused_3267_);
v___x_3251_ = v___x_3248_;
v_isShared_3252_ = v_isSharedCheck_3266_;
goto v_resetjp_3250_;
}
else
{
lean_inc(v_pos_3249_);
lean_dec(v___x_3248_);
v___x_3251_ = lean_box(0);
v_isShared_3252_ = v_isSharedCheck_3266_;
goto v_resetjp_3250_;
}
v_resetjp_3250_:
{
lean_object* v_byteArray_3253_; lean_object* v_start_3254_; lean_object* v_stop_3255_; lean_object* v_start_3256_; lean_object* v_stop_3257_; lean_object* v___x_3258_; 
v_byteArray_3253_ = lean_ctor_get(v___y_3241_, 0);
lean_inc_ref(v_byteArray_3253_);
v_start_3254_ = lean_ctor_get(v___y_3241_, 1);
lean_inc(v_start_3254_);
v_stop_3255_ = lean_ctor_get(v___y_3241_, 2);
lean_inc(v_stop_3255_);
lean_dec_ref(v___y_3241_);
v_start_3256_ = lean_ctor_get(v___y_3242_, 1);
lean_inc(v_start_3256_);
v_stop_3257_ = lean_ctor_get(v___y_3242_, 2);
lean_inc(v_stop_3257_);
lean_dec_ref(v___y_3242_);
v___x_3258_ = lean_apply_5(v_mk_3226_, v_byteArray_3253_, v_start_3254_, v_stop_3255_, v_start_3256_, v_stop_3257_);
if (lean_obj_tag(v___x_3258_) == 0)
{
lean_object* v___x_3259_; lean_object* v___x_3261_; 
v___x_3259_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3252_ == 0)
{
lean_ctor_set_tag(v___x_3251_, 1);
lean_ctor_set(v___x_3251_, 1, v___x_3259_);
v___x_3261_ = v___x_3251_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_pos_3249_);
lean_ctor_set(v_reuseFailAlloc_3262_, 1, v___x_3259_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
else
{
lean_object* v___x_3264_; 
if (v_isShared_3252_ == 0)
{
lean_ctor_set(v___x_3251_, 1, v___x_3258_);
v___x_3264_ = v___x_3251_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_pos_3249_);
lean_ctor_set(v_reuseFailAlloc_3265_, 1, v___x_3258_);
v___x_3264_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
return v___x_3264_;
}
}
}
}
else
{
lean_object* v_pos_3268_; lean_object* v_err_3269_; lean_object* v___x_3271_; uint8_t v_isShared_3272_; uint8_t v_isSharedCheck_3276_; 
lean_dec_ref(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec_ref(v_mk_3226_);
v_pos_3268_ = lean_ctor_get(v___x_3248_, 0);
v_err_3269_ = lean_ctor_get(v___x_3248_, 1);
v_isSharedCheck_3276_ = !lean_is_exclusive(v___x_3248_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3271_ = v___x_3248_;
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
else
{
lean_inc(v_err_3269_);
lean_inc(v_pos_3268_);
lean_dec(v___x_3248_);
v___x_3271_ = lean_box(0);
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
v_resetjp_3270_:
{
lean_object* v___x_3274_; 
if (v_isShared_3272_ == 0)
{
v___x_3274_ = v___x_3271_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v_pos_3268_);
lean_ctor_set(v_reuseFailAlloc_3275_, 1, v_err_3269_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
else
{
lean_object* v_pos_3277_; lean_object* v_err_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3285_; 
lean_dec_ref(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec_ref(v_mk_3226_);
v_pos_3277_ = lean_ctor_get(v___x_3245_, 0);
v_err_3278_ = lean_ctor_get(v___x_3245_, 1);
v_isSharedCheck_3285_ = !lean_is_exclusive(v___x_3245_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3280_ = v___x_3245_;
v_isShared_3281_ = v_isSharedCheck_3285_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_err_3278_);
lean_inc(v_pos_3277_);
lean_dec(v___x_3245_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3285_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
lean_object* v___x_3283_; 
if (v_isShared_3281_ == 0)
{
v___x_3283_ = v___x_3280_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v_pos_3277_);
lean_ctor_set(v_reuseFailAlloc_3284_, 1, v_err_3278_);
v___x_3283_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
return v___x_3283_;
}
}
}
}
v___jp_3286_:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; uint8_t v___x_3293_; 
lean_inc(v___y_3289_);
lean_inc_ref(v___y_3290_);
v___x_3291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3291_, 0, v___y_3290_);
lean_ctor_set(v___x_3291_, 1, v___y_3289_);
v___x_3292_ = lean_byte_array_size(v___y_3290_);
v___x_3293_ = lean_nat_dec_lt(v___y_3289_, v___x_3292_);
if (v___x_3293_ == 0)
{
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
v___y_3241_ = v___y_3288_;
v___y_3242_ = v___y_3287_;
v_pos_3243_ = v___x_3291_;
goto v___jp_3240_;
}
else
{
uint8_t v___x_3294_; uint32_t v___x_3295_; uint32_t v___x_3296_; uint8_t v___x_3297_; 
v___x_3294_ = lean_byte_array_fget(v___y_3290_, v___y_3289_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3290_);
v___x_3295_ = lean_uint8_to_uint32(v___x_3294_);
v___x_3296_ = 32;
v___x_3297_ = lean_uint32_dec_eq(v___x_3295_, v___x_3296_);
if (v___x_3297_ == 0)
{
uint32_t v___x_3298_; uint8_t v___x_3299_; 
v___x_3298_ = 9;
v___x_3299_ = lean_uint32_dec_eq(v___x_3295_, v___x_3298_);
if (v___x_3299_ == 0)
{
v___y_3241_ = v___y_3288_;
v___y_3242_ = v___y_3287_;
v_pos_3243_ = v___x_3291_;
goto v___jp_3240_;
}
else
{
lean_dec_ref(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec_ref(v_mk_3226_);
v_pos_3237_ = v___x_3291_;
goto v___jp_3236_;
}
}
else
{
lean_dec_ref(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec_ref(v_mk_3226_);
v_pos_3237_ = v___x_3291_;
goto v___jp_3236_;
}
}
}
v___jp_3300_:
{
lean_object* v___x_3306_; uint8_t v___x_3307_; 
v___x_3306_ = lean_byte_array_size(v___y_3304_);
v___x_3307_ = lean_nat_dec_le(v___x_3306_, v___y_3305_);
if (v___x_3307_ == 0)
{
lean_dec(v___y_3301_);
v___y_3287_ = v___y_3303_;
v___y_3288_ = v___y_3302_;
v___y_3289_ = v___y_3305_;
v___y_3290_ = v___y_3304_;
goto v___jp_3286_;
}
else
{
uint8_t v___x_3308_; 
v___x_3308_ = lean_nat_dec_lt(v___y_3305_, v___y_3301_);
lean_dec(v___y_3301_);
if (v___x_3308_ == 0)
{
v___y_3287_ = v___y_3303_;
v___y_3288_ = v___y_3302_;
v___y_3289_ = v___y_3305_;
v___y_3290_ = v___y_3304_;
goto v___jp_3286_;
}
else
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
lean_dec_ref(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec_ref(v_mk_3226_);
v___x_3309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3309_, 0, v___y_3304_);
lean_ctor_set(v___x_3309_, 1, v___y_3305_);
v___x_3310_ = lean_box(0);
v___x_3311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3311_, 0, v___x_3309_);
lean_ctor_set(v___x_3311_, 1, v___x_3310_);
return v___x_3311_;
}
}
}
v___jp_3312_:
{
uint8_t v___x_3320_; 
v___x_3320_ = lean_nat_dec_le(v___y_3317_, v___y_3319_);
if (v___x_3320_ == 0)
{
lean_dec(v___y_3319_);
v___y_3301_ = v___y_3313_;
v___y_3302_ = v___y_3316_;
v___y_3303_ = v___y_3315_;
v___y_3304_ = v___y_3318_;
v___y_3305_ = v___y_3317_;
goto v___jp_3300_;
}
else
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3322_ = lean_nat_dec_lt(v___y_3319_, v___x_3321_);
if (v___x_3322_ == 0)
{
lean_dec(v___y_3319_);
v___y_3301_ = v___y_3313_;
v___y_3302_ = v___y_3316_;
v___y_3303_ = v___y_3315_;
v___y_3304_ = v___y_3318_;
v___y_3305_ = v___y_3317_;
goto v___jp_3300_;
}
else
{
size_t v___x_3323_; size_t v___x_3324_; size_t v___x_3325_; lean_object* v___x_3326_; 
v___x_3323_ = lean_usize_of_nat(v___y_3317_);
lean_dec(v___y_3317_);
v___x_3324_ = lean_usize_of_nat(v___y_3319_);
lean_dec(v___y_3319_);
lean_inc_ref(v___y_3314_);
v___x_3325_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3314_, v___y_3318_, v___x_3323_, v___x_3324_);
v___x_3326_ = lean_usize_to_nat(v___x_3325_);
v___y_3301_ = v___y_3313_;
v___y_3302_ = v___y_3316_;
v___y_3303_ = v___y_3315_;
v___y_3304_ = v___y_3318_;
v___y_3305_ = v___x_3326_;
goto v___jp_3300_;
}
}
}
v___jp_3327_:
{
lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v_stop_3336_; lean_object* v___x_3337_; uint8_t v___x_3338_; 
lean_inc_ref(v___y_3331_);
v___x_3334_ = l_ByteArray_toByteSlice(v___y_3331_, v_lower_3332_, v_upper_3333_);
v___x_3335_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3336_ = lean_nat_add(v___y_3330_, v___y_3328_);
v___x_3337_ = lean_byte_array_size(v___y_3331_);
v___x_3338_ = lean_nat_dec_le(v_stop_3336_, v___x_3337_);
if (v___x_3338_ == 0)
{
v___y_3313_ = v_stop_3336_;
v___y_3314_ = v___x_3335_;
v___y_3315_ = v___x_3334_;
v___y_3316_ = v___y_3329_;
v___y_3317_ = v___y_3330_;
v___y_3318_ = v___y_3331_;
v___y_3319_ = v___x_3337_;
goto v___jp_3312_;
}
else
{
lean_inc(v_stop_3336_);
v___y_3313_ = v_stop_3336_;
v___y_3314_ = v___x_3335_;
v___y_3315_ = v___x_3334_;
v___y_3316_ = v___y_3329_;
v___y_3317_ = v___y_3330_;
v___y_3318_ = v___y_3331_;
v___y_3319_ = v_stop_3336_;
goto v___jp_3312_;
}
}
v___jp_3339_:
{
uint8_t v___x_3346_; 
v___x_3346_ = lean_nat_dec_le(v___y_3343_, v___y_3342_);
if (v___x_3346_ == 0)
{
v___y_3328_ = v___y_3340_;
v___y_3329_ = v___y_3341_;
v___y_3330_ = v___y_3343_;
v___y_3331_ = v___y_3344_;
v_lower_3332_ = v___y_3345_;
v_upper_3333_ = v___y_3342_;
goto v___jp_3327_;
}
else
{
lean_dec(v___y_3342_);
lean_inc(v___y_3343_);
v___y_3328_ = v___y_3340_;
v___y_3329_ = v___y_3341_;
v___y_3330_ = v___y_3343_;
v___y_3331_ = v___y_3344_;
v_lower_3332_ = v___y_3345_;
v_upper_3333_ = v___y_3343_;
goto v___jp_3327_;
}
}
v___jp_3347_:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v___x_3353_ = lean_unsigned_to_nat(0u);
v___x_3354_ = lean_byte_array_size(v___y_3352_);
v___x_3355_ = lean_nat_dec_le(v___y_3349_, v___x_3353_);
if (v___x_3355_ == 0)
{
v___y_3340_ = v___y_3348_;
v___y_3341_ = v___y_3350_;
v___y_3342_ = v___x_3354_;
v___y_3343_ = v___y_3351_;
v___y_3344_ = v___y_3352_;
v___y_3345_ = v___y_3349_;
goto v___jp_3339_;
}
else
{
lean_dec(v___y_3349_);
v___y_3340_ = v___y_3348_;
v___y_3341_ = v___y_3350_;
v___y_3342_ = v___x_3354_;
v___y_3343_ = v___y_3351_;
v___y_3344_ = v___y_3352_;
v___y_3345_ = v___x_3353_;
goto v___jp_3339_;
}
}
v___jp_3356_:
{
lean_object* v___x_3363_; uint8_t v___x_3364_; 
v___x_3363_ = lean_byte_array_size(v___y_3361_);
v___x_3364_ = lean_nat_dec_le(v___x_3363_, v___y_3362_);
if (v___x_3364_ == 0)
{
lean_dec(v___y_3360_);
v___y_3348_ = v___y_3357_;
v___y_3349_ = v___y_3358_;
v___y_3350_ = v___y_3359_;
v___y_3351_ = v___y_3362_;
v___y_3352_ = v___y_3361_;
goto v___jp_3347_;
}
else
{
uint8_t v___x_3365_; 
v___x_3365_ = lean_nat_dec_lt(v___y_3362_, v___y_3360_);
lean_dec(v___y_3360_);
if (v___x_3365_ == 0)
{
v___y_3348_ = v___y_3357_;
v___y_3349_ = v___y_3358_;
v___y_3350_ = v___y_3359_;
v___y_3351_ = v___y_3362_;
v___y_3352_ = v___y_3361_;
goto v___jp_3347_;
}
else
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
lean_dec_ref(v___y_3359_);
lean_dec(v___y_3358_);
lean_dec_ref(v_mk_3226_);
v___x_3366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3366_, 0, v___y_3361_);
lean_ctor_set(v___x_3366_, 1, v___y_3362_);
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3366_);
lean_ctor_set(v___x_3368_, 1, v___x_3367_);
return v___x_3368_;
}
}
}
v___jp_3369_:
{
uint8_t v___x_3377_; 
v___x_3377_ = lean_nat_dec_le(v___y_3372_, v___y_3376_);
if (v___x_3377_ == 0)
{
lean_dec(v___y_3376_);
lean_inc(v___y_3372_);
v___y_3357_ = v___y_3370_;
v___y_3358_ = v___y_3372_;
v___y_3359_ = v___y_3371_;
v___y_3360_ = v___y_3375_;
v___y_3361_ = v___y_3374_;
v___y_3362_ = v___y_3372_;
goto v___jp_3356_;
}
else
{
lean_object* v___x_3378_; uint8_t v___x_3379_; 
v___x_3378_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3379_ = lean_nat_dec_lt(v___y_3376_, v___x_3378_);
if (v___x_3379_ == 0)
{
lean_dec(v___y_3376_);
lean_inc(v___y_3372_);
v___y_3357_ = v___y_3370_;
v___y_3358_ = v___y_3372_;
v___y_3359_ = v___y_3371_;
v___y_3360_ = v___y_3375_;
v___y_3361_ = v___y_3374_;
v___y_3362_ = v___y_3372_;
goto v___jp_3356_;
}
else
{
size_t v___x_3380_; size_t v___x_3381_; size_t v___x_3382_; lean_object* v___x_3383_; 
v___x_3380_ = lean_usize_of_nat(v___y_3372_);
v___x_3381_ = lean_usize_of_nat(v___y_3376_);
lean_dec(v___y_3376_);
lean_inc_ref(v___y_3373_);
v___x_3382_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3373_, v___y_3374_, v___x_3380_, v___x_3381_);
v___x_3383_ = lean_usize_to_nat(v___x_3382_);
v___y_3357_ = v___y_3370_;
v___y_3358_ = v___y_3372_;
v___y_3359_ = v___y_3371_;
v___y_3360_ = v___y_3375_;
v___y_3361_ = v___y_3374_;
v___y_3362_ = v___x_3383_;
goto v___jp_3356_;
}
}
}
v___jp_3384_:
{
lean_object* v___x_3390_; lean_object* v_stop_3391_; lean_object* v___x_3392_; uint8_t v___x_3393_; 
v___x_3390_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3391_ = lean_nat_add(v_idx_3389_, v___y_3387_);
v___x_3392_ = lean_byte_array_size(v_array_3388_);
v___x_3393_ = lean_nat_dec_le(v_stop_3391_, v___x_3392_);
if (v___x_3393_ == 0)
{
v___y_3370_ = v___y_3385_;
v___y_3371_ = v___y_3386_;
v___y_3372_ = v_idx_3389_;
v___y_3373_ = v___x_3390_;
v___y_3374_ = v_array_3388_;
v___y_3375_ = v_stop_3391_;
v___y_3376_ = v___x_3392_;
goto v___jp_3369_;
}
else
{
lean_inc(v_stop_3391_);
v___y_3370_ = v___y_3385_;
v___y_3371_ = v___y_3386_;
v___y_3372_ = v_idx_3389_;
v___y_3373_ = v___x_3390_;
v___y_3374_ = v_array_3388_;
v___y_3375_ = v_stop_3391_;
v___y_3376_ = v_stop_3391_;
goto v___jp_3369_;
}
}
v___jp_3394_:
{
uint8_t v___x_3401_; 
v___x_3401_ = lean_nat_dec_lt(v___y_3396_, v___y_3397_);
lean_dec(v___y_3397_);
if (v___x_3401_ == 0)
{
v___y_3385_ = v___y_3395_;
v___y_3386_ = v___y_3398_;
v___y_3387_ = v___y_3400_;
v_array_3388_ = v___y_3399_;
v_idx_3389_ = v___y_3396_;
goto v___jp_3384_;
}
else
{
lean_object* v___x_3402_; uint8_t v___x_3403_; uint32_t v___x_3404_; uint32_t v___x_3405_; uint8_t v___x_3406_; 
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3399_);
v___x_3402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3402_, 0, v___y_3399_);
lean_ctor_set(v___x_3402_, 1, v___y_3396_);
v___x_3403_ = lean_byte_array_fget(v___y_3399_, v___y_3396_);
v___x_3404_ = lean_uint8_to_uint32(v___x_3403_);
v___x_3405_ = 32;
v___x_3406_ = lean_uint32_dec_eq(v___x_3404_, v___x_3405_);
if (v___x_3406_ == 0)
{
uint32_t v___x_3407_; uint8_t v___x_3408_; 
v___x_3407_ = 9;
v___x_3408_ = lean_uint32_dec_eq(v___x_3404_, v___x_3407_);
if (v___x_3408_ == 0)
{
lean_dec_ref_known(v___x_3402_, 2);
v___y_3385_ = v___y_3395_;
v___y_3386_ = v___y_3398_;
v___y_3387_ = v___y_3400_;
v_array_3388_ = v___y_3399_;
v_idx_3389_ = v___y_3396_;
goto v___jp_3384_;
}
else
{
lean_dec_ref(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3396_);
lean_dec_ref(v_mk_3226_);
v_pos_3233_ = v___x_3402_;
goto v___jp_3232_;
}
}
else
{
lean_dec_ref(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3396_);
lean_dec_ref(v_mk_3226_);
v_pos_3233_ = v___x_3402_;
goto v___jp_3232_;
}
}
}
v___jp_3409_:
{
uint8_t v___x_3417_; 
v___x_3417_ = lean_nat_dec_le(v___y_3411_, v___y_3416_);
if (v___x_3417_ == 0)
{
lean_dec(v___y_3412_);
v___y_3395_ = v___y_3410_;
v___y_3396_ = v___y_3416_;
v___y_3397_ = v___y_3411_;
v___y_3398_ = v___y_3413_;
v___y_3399_ = v___y_3414_;
v___y_3400_ = v___y_3415_;
goto v___jp_3394_;
}
else
{
uint8_t v___x_3418_; 
v___x_3418_ = lean_nat_dec_lt(v___y_3416_, v___y_3412_);
lean_dec(v___y_3412_);
if (v___x_3418_ == 0)
{
v___y_3395_ = v___y_3410_;
v___y_3396_ = v___y_3416_;
v___y_3397_ = v___y_3411_;
v___y_3398_ = v___y_3413_;
v___y_3399_ = v___y_3414_;
v___y_3400_ = v___y_3415_;
goto v___jp_3394_;
}
else
{
lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
lean_dec_ref(v___y_3413_);
lean_dec(v___y_3411_);
lean_dec_ref(v_mk_3226_);
v___x_3419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3419_, 0, v___y_3414_);
lean_ctor_set(v___x_3419_, 1, v___y_3416_);
v___x_3420_ = lean_box(0);
v___x_3421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3421_, 0, v___x_3419_);
lean_ctor_set(v___x_3421_, 1, v___x_3420_);
return v___x_3421_;
}
}
}
v___jp_3422_:
{
uint8_t v___x_3432_; 
v___x_3432_ = lean_nat_dec_le(v___y_3429_, v___y_3431_);
if (v___x_3432_ == 0)
{
lean_dec(v___y_3431_);
v___y_3410_ = v___y_3423_;
v___y_3411_ = v___y_3424_;
v___y_3412_ = v___y_3426_;
v___y_3413_ = v___y_3425_;
v___y_3414_ = v___y_3427_;
v___y_3415_ = v___y_3430_;
v___y_3416_ = v___y_3429_;
goto v___jp_3409_;
}
else
{
lean_object* v___x_3433_; uint8_t v___x_3434_; 
v___x_3433_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3434_ = lean_nat_dec_lt(v___y_3431_, v___x_3433_);
if (v___x_3434_ == 0)
{
lean_dec(v___y_3431_);
v___y_3410_ = v___y_3423_;
v___y_3411_ = v___y_3424_;
v___y_3412_ = v___y_3426_;
v___y_3413_ = v___y_3425_;
v___y_3414_ = v___y_3427_;
v___y_3415_ = v___y_3430_;
v___y_3416_ = v___y_3429_;
goto v___jp_3409_;
}
else
{
size_t v___x_3435_; size_t v___x_3436_; size_t v___x_3437_; lean_object* v___x_3438_; 
v___x_3435_ = lean_usize_of_nat(v___y_3429_);
lean_dec(v___y_3429_);
v___x_3436_ = lean_usize_of_nat(v___y_3431_);
lean_dec(v___y_3431_);
lean_inc_ref(v___y_3428_);
v___x_3437_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3428_, v___y_3427_, v___x_3435_, v___x_3436_);
v___x_3438_ = lean_usize_to_nat(v___x_3437_);
v___y_3410_ = v___y_3423_;
v___y_3411_ = v___y_3424_;
v___y_3412_ = v___y_3426_;
v___y_3413_ = v___y_3425_;
v___y_3414_ = v___y_3427_;
v___y_3415_ = v___y_3430_;
v___y_3416_ = v___x_3438_;
goto v___jp_3409_;
}
}
}
v___jp_3439_:
{
lean_object* v___x_3446_; uint8_t v___x_3447_; 
v___x_3446_ = lean_byte_array_size(v_array_3444_);
v___x_3447_ = lean_nat_dec_lt(v_idx_3445_, v___x_3446_);
if (v___x_3447_ == 0)
{
lean_object* v___x_3448_; lean_object* v___x_3449_; 
lean_dec(v_idx_3445_);
lean_dec_ref(v_array_3444_);
lean_dec_ref(v___y_3441_);
lean_dec_ref(v_mk_3226_);
v___x_3448_ = lean_box(0);
v___x_3449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3449_, 0, v___y_3443_);
lean_ctor_set(v___x_3449_, 1, v___x_3448_);
return v___x_3449_;
}
else
{
uint8_t v___x_3450_; uint8_t v_got_3451_; uint8_t v___x_3452_; 
v___x_3450_ = 58;
v_got_3451_ = lean_byte_array_fget(v_array_3444_, v_idx_3445_);
v___x_3452_ = lean_uint8_dec_eq(v_got_3451_, v___x_3450_);
if (v___x_3452_ == 0)
{
lean_object* v___x_3453_; lean_object* v___x_3454_; 
lean_dec(v_idx_3445_);
lean_dec_ref(v_array_3444_);
lean_dec_ref(v___y_3441_);
lean_dec_ref(v_mk_3226_);
v___x_3453_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3454_, 0, v___y_3443_);
lean_ctor_set(v___x_3454_, 1, v___x_3453_);
return v___x_3454_;
}
else
{
lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v_stop_3458_; uint8_t v___x_3459_; 
lean_dec_ref(v___y_3443_);
v___x_3455_ = lean_unsigned_to_nat(1u);
v___x_3456_ = lean_nat_add(v_idx_3445_, v___x_3455_);
lean_dec(v_idx_3445_);
v___x_3457_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3458_ = lean_nat_add(v___x_3456_, v___y_3440_);
v___x_3459_ = lean_nat_dec_le(v_stop_3458_, v___x_3446_);
if (v___x_3459_ == 0)
{
v___y_3423_ = v___y_3440_;
v___y_3424_ = v___x_3446_;
v___y_3425_ = v___y_3441_;
v___y_3426_ = v_stop_3458_;
v___y_3427_ = v_array_3444_;
v___y_3428_ = v___x_3457_;
v___y_3429_ = v___x_3456_;
v___y_3430_ = v___y_3442_;
v___y_3431_ = v___x_3446_;
goto v___jp_3422_;
}
else
{
lean_inc(v_stop_3458_);
v___y_3423_ = v___y_3440_;
v___y_3424_ = v___x_3446_;
v___y_3425_ = v___y_3441_;
v___y_3426_ = v_stop_3458_;
v___y_3427_ = v_array_3444_;
v___y_3428_ = v___x_3457_;
v___y_3429_ = v___x_3456_;
v___y_3430_ = v___y_3442_;
v___y_3431_ = v_stop_3458_;
goto v___jp_3422_;
}
}
}
}
v___jp_3460_:
{
uint32_t v___x_3468_; uint8_t v___x_3469_; 
v___x_3468_ = 97;
v___x_3469_ = lean_uint32_dec_le(v___x_3468_, v___y_3466_);
if (v___x_3469_ == 0)
{
v___y_3440_ = v___y_3461_;
v___y_3441_ = v___y_3463_;
v___y_3442_ = v___y_3467_;
v___y_3443_ = v___y_3465_;
v_array_3444_ = v___y_3462_;
v_idx_3445_ = v___y_3464_;
goto v___jp_3439_;
}
else
{
uint32_t v___x_3470_; uint8_t v___x_3471_; 
v___x_3470_ = 122;
v___x_3471_ = lean_uint32_dec_le(v___y_3466_, v___x_3470_);
if (v___x_3471_ == 0)
{
v___y_3440_ = v___y_3461_;
v___y_3441_ = v___y_3463_;
v___y_3442_ = v___y_3467_;
v___y_3443_ = v___y_3465_;
v_array_3444_ = v___y_3462_;
v_idx_3445_ = v___y_3464_;
goto v___jp_3439_;
}
else
{
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3463_);
lean_dec_ref(v___y_3462_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3465_;
goto v___jp_3228_;
}
}
}
v___jp_3472_:
{
uint32_t v___x_3480_; uint8_t v___x_3481_; 
v___x_3480_ = 65;
v___x_3481_ = lean_uint32_dec_le(v___x_3480_, v___y_3478_);
if (v___x_3481_ == 0)
{
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3474_;
v___y_3463_ = v___y_3475_;
v___y_3464_ = v___y_3476_;
v___y_3465_ = v___y_3477_;
v___y_3466_ = v___y_3478_;
v___y_3467_ = v___y_3479_;
goto v___jp_3460_;
}
else
{
uint32_t v___x_3482_; uint8_t v___x_3483_; 
v___x_3482_ = 90;
v___x_3483_ = lean_uint32_dec_le(v___y_3478_, v___x_3482_);
if (v___x_3483_ == 0)
{
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___y_3474_;
v___y_3463_ = v___y_3475_;
v___y_3464_ = v___y_3476_;
v___y_3465_ = v___y_3477_;
v___y_3466_ = v___y_3478_;
v___y_3467_ = v___y_3479_;
goto v___jp_3460_;
}
else
{
lean_dec(v___y_3476_);
lean_dec_ref(v___y_3475_);
lean_dec_ref(v___y_3474_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3477_;
goto v___jp_3228_;
}
}
}
v___jp_3484_:
{
lean_object* v___x_3493_; lean_object* v___x_3494_; uint8_t v___x_3495_; 
lean_inc_ref(v___y_3487_);
v___x_3493_ = l_ByteArray_toByteSlice(v___y_3487_, v_lower_3491_, v_upper_3492_);
v___x_3494_ = l_ByteSlice_size(v___x_3493_);
v___x_3495_ = lean_nat_dec_eq(v___x_3494_, v___y_3485_);
lean_dec(v___x_3494_);
if (v___x_3495_ == 0)
{
v___y_3440_ = v___y_3486_;
v___y_3441_ = v___x_3493_;
v___y_3442_ = v___y_3490_;
v___y_3443_ = v___y_3489_;
v_array_3444_ = v___y_3487_;
v_idx_3445_ = v___y_3488_;
goto v___jp_3439_;
}
else
{
lean_object* v___x_3496_; uint8_t v___x_3497_; 
v___x_3496_ = lean_byte_array_size(v___y_3487_);
v___x_3497_ = lean_nat_dec_lt(v___y_3488_, v___x_3496_);
if (v___x_3497_ == 0)
{
v___y_3440_ = v___y_3486_;
v___y_3441_ = v___x_3493_;
v___y_3442_ = v___y_3490_;
v___y_3443_ = v___y_3489_;
v_array_3444_ = v___y_3487_;
v_idx_3445_ = v___y_3488_;
goto v___jp_3439_;
}
else
{
uint8_t v___x_3498_; uint32_t v___x_3499_; uint32_t v___x_3500_; uint8_t v___x_3501_; 
v___x_3498_ = lean_byte_array_fget(v___y_3487_, v___y_3488_);
v___x_3499_ = lean_uint8_to_uint32(v___x_3498_);
v___x_3500_ = 33;
v___x_3501_ = lean_uint32_dec_eq(v___x_3499_, v___x_3500_);
if (v___x_3501_ == 0)
{
uint32_t v___x_3502_; uint8_t v___x_3503_; 
v___x_3502_ = 35;
v___x_3503_ = lean_uint32_dec_eq(v___x_3499_, v___x_3502_);
if (v___x_3503_ == 0)
{
uint32_t v___x_3504_; uint8_t v___x_3505_; 
v___x_3504_ = 36;
v___x_3505_ = lean_uint32_dec_eq(v___x_3499_, v___x_3504_);
if (v___x_3505_ == 0)
{
uint32_t v___x_3506_; uint8_t v___x_3507_; 
v___x_3506_ = 37;
v___x_3507_ = lean_uint32_dec_eq(v___x_3499_, v___x_3506_);
if (v___x_3507_ == 0)
{
uint32_t v___x_3508_; uint8_t v___x_3509_; 
v___x_3508_ = 38;
v___x_3509_ = lean_uint32_dec_eq(v___x_3499_, v___x_3508_);
if (v___x_3509_ == 0)
{
uint32_t v___x_3510_; uint8_t v___x_3511_; 
v___x_3510_ = 39;
v___x_3511_ = lean_uint32_dec_eq(v___x_3499_, v___x_3510_);
if (v___x_3511_ == 0)
{
uint32_t v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = 42;
v___x_3513_ = lean_uint32_dec_eq(v___x_3499_, v___x_3512_);
if (v___x_3513_ == 0)
{
uint32_t v___x_3514_; uint8_t v___x_3515_; 
v___x_3514_ = 43;
v___x_3515_ = lean_uint32_dec_eq(v___x_3499_, v___x_3514_);
if (v___x_3515_ == 0)
{
uint32_t v___x_3516_; uint8_t v___x_3517_; 
v___x_3516_ = 45;
v___x_3517_ = lean_uint32_dec_eq(v___x_3499_, v___x_3516_);
if (v___x_3517_ == 0)
{
uint32_t v___x_3518_; uint8_t v___x_3519_; 
v___x_3518_ = 46;
v___x_3519_ = lean_uint32_dec_eq(v___x_3499_, v___x_3518_);
if (v___x_3519_ == 0)
{
uint32_t v___x_3520_; uint8_t v___x_3521_; 
v___x_3520_ = 94;
v___x_3521_ = lean_uint32_dec_eq(v___x_3499_, v___x_3520_);
if (v___x_3521_ == 0)
{
uint32_t v___x_3522_; uint8_t v___x_3523_; 
v___x_3522_ = 95;
v___x_3523_ = lean_uint32_dec_eq(v___x_3499_, v___x_3522_);
if (v___x_3523_ == 0)
{
uint32_t v___x_3524_; uint8_t v___x_3525_; 
v___x_3524_ = 96;
v___x_3525_ = lean_uint32_dec_eq(v___x_3499_, v___x_3524_);
if (v___x_3525_ == 0)
{
uint32_t v___x_3526_; uint8_t v___x_3527_; 
v___x_3526_ = 124;
v___x_3527_ = lean_uint32_dec_eq(v___x_3499_, v___x_3526_);
if (v___x_3527_ == 0)
{
uint32_t v___x_3528_; uint8_t v___x_3529_; 
v___x_3528_ = 126;
v___x_3529_ = lean_uint32_dec_eq(v___x_3499_, v___x_3528_);
if (v___x_3529_ == 0)
{
uint32_t v___x_3530_; uint8_t v___x_3531_; 
v___x_3530_ = 48;
v___x_3531_ = lean_uint32_dec_le(v___x_3530_, v___x_3499_);
if (v___x_3531_ == 0)
{
v___y_3473_ = v___y_3486_;
v___y_3474_ = v___y_3487_;
v___y_3475_ = v___x_3493_;
v___y_3476_ = v___y_3488_;
v___y_3477_ = v___y_3489_;
v___y_3478_ = v___x_3499_;
v___y_3479_ = v___y_3490_;
goto v___jp_3472_;
}
else
{
uint32_t v___x_3532_; uint8_t v___x_3533_; 
v___x_3532_ = 57;
v___x_3533_ = lean_uint32_dec_le(v___x_3499_, v___x_3532_);
if (v___x_3533_ == 0)
{
v___y_3473_ = v___y_3486_;
v___y_3474_ = v___y_3487_;
v___y_3475_ = v___x_3493_;
v___y_3476_ = v___y_3488_;
v___y_3477_ = v___y_3489_;
v___y_3478_ = v___x_3499_;
v___y_3479_ = v___y_3490_;
goto v___jp_3472_;
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
else
{
lean_dec_ref(v___x_3493_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec_ref(v_mk_3226_);
v_pos_3229_ = v___y_3489_;
goto v___jp_3228_;
}
}
}
}
v___jp_3534_:
{
uint8_t v___x_3543_; 
v___x_3543_ = lean_nat_dec_le(v___y_3538_, v___y_3539_);
if (v___x_3543_ == 0)
{
v___y_3485_ = v___y_3536_;
v___y_3486_ = v___y_3535_;
v___y_3487_ = v___y_3537_;
v___y_3488_ = v___y_3538_;
v___y_3489_ = v___y_3540_;
v___y_3490_ = v___y_3541_;
v_lower_3491_ = v___y_3542_;
v_upper_3492_ = v___y_3539_;
goto v___jp_3484_;
}
else
{
lean_dec(v___y_3539_);
lean_inc(v___y_3538_);
v___y_3485_ = v___y_3536_;
v___y_3486_ = v___y_3535_;
v___y_3487_ = v___y_3537_;
v___y_3488_ = v___y_3538_;
v___y_3489_ = v___y_3540_;
v___y_3490_ = v___y_3541_;
v_lower_3491_ = v___y_3542_;
v_upper_3492_ = v___y_3538_;
goto v___jp_3484_;
}
}
v___jp_3544_:
{
uint8_t v___x_3552_; 
v___x_3552_ = lean_nat_dec_eq(v___y_3549_, v___y_3551_);
if (v___x_3552_ == 0)
{
lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; uint8_t v___x_3556_; 
lean_dec_ref(v___y_3548_);
lean_inc(v___y_3549_);
lean_inc_ref(v___y_3547_);
v___x_3553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3553_, 0, v___y_3547_);
lean_ctor_set(v___x_3553_, 1, v___y_3549_);
v___x_3554_ = lean_unsigned_to_nat(0u);
v___x_3555_ = lean_byte_array_size(v___y_3547_);
v___x_3556_ = lean_nat_dec_le(v___y_3551_, v___x_3554_);
if (v___x_3556_ == 0)
{
v___y_3535_ = v___y_3545_;
v___y_3536_ = v___y_3546_;
v___y_3537_ = v___y_3547_;
v___y_3538_ = v___y_3549_;
v___y_3539_ = v___x_3555_;
v___y_3540_ = v___x_3553_;
v___y_3541_ = v___y_3550_;
v___y_3542_ = v___y_3551_;
goto v___jp_3534_;
}
else
{
lean_dec(v___y_3551_);
v___y_3535_ = v___y_3545_;
v___y_3536_ = v___y_3546_;
v___y_3537_ = v___y_3547_;
v___y_3538_ = v___y_3549_;
v___y_3539_ = v___x_3555_;
v___y_3540_ = v___x_3553_;
v___y_3541_ = v___y_3550_;
v___y_3542_ = v___x_3554_;
goto v___jp_3534_;
}
}
else
{
lean_object* v___x_3557_; lean_object* v___x_3558_; 
lean_dec(v___y_3551_);
lean_dec(v___y_3549_);
lean_dec_ref(v___y_3547_);
lean_dec_ref(v_mk_3226_);
v___x_3557_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3558_, 0, v___y_3548_);
lean_ctor_set(v___x_3558_, 1, v___x_3557_);
return v___x_3558_;
}
}
v___jp_3559_:
{
lean_object* v___x_3568_; uint8_t v___x_3569_; 
v___x_3568_ = lean_byte_array_size(v___y_3562_);
v___x_3569_ = lean_nat_dec_le(v___x_3568_, v___y_3567_);
if (v___x_3569_ == 0)
{
lean_dec(v___y_3564_);
v___y_3545_ = v___y_3561_;
v___y_3546_ = v___y_3560_;
v___y_3547_ = v___y_3562_;
v___y_3548_ = v___y_3563_;
v___y_3549_ = v___y_3567_;
v___y_3550_ = v___y_3566_;
v___y_3551_ = v___y_3565_;
goto v___jp_3544_;
}
else
{
uint8_t v___x_3570_; 
v___x_3570_ = lean_nat_dec_lt(v___y_3567_, v___y_3564_);
lean_dec(v___y_3564_);
if (v___x_3570_ == 0)
{
v___y_3545_ = v___y_3561_;
v___y_3546_ = v___y_3560_;
v___y_3547_ = v___y_3562_;
v___y_3548_ = v___y_3563_;
v___y_3549_ = v___y_3567_;
v___y_3550_ = v___y_3566_;
v___y_3551_ = v___y_3565_;
goto v___jp_3544_;
}
else
{
lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; 
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3563_);
lean_dec_ref(v_mk_3226_);
v___x_3571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3571_, 0, v___y_3562_);
lean_ctor_set(v___x_3571_, 1, v___y_3567_);
v___x_3572_ = lean_box(0);
v___x_3573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3573_, 0, v___x_3571_);
lean_ctor_set(v___x_3573_, 1, v___x_3572_);
return v___x_3573_;
}
}
}
v___jp_3574_:
{
uint8_t v___x_3584_; 
v___x_3584_ = lean_nat_dec_le(v___y_3582_, v___y_3583_);
if (v___x_3584_ == 0)
{
lean_dec(v___y_3583_);
lean_inc(v___y_3582_);
v___y_3560_ = v___y_3576_;
v___y_3561_ = v___y_3575_;
v___y_3562_ = v___y_3577_;
v___y_3563_ = v___y_3578_;
v___y_3564_ = v___y_3579_;
v___y_3565_ = v___y_3582_;
v___y_3566_ = v___y_3581_;
v___y_3567_ = v___y_3582_;
goto v___jp_3559_;
}
else
{
lean_object* v___x_3585_; uint8_t v___x_3586_; 
v___x_3585_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3586_ = lean_nat_dec_lt(v___y_3583_, v___x_3585_);
if (v___x_3586_ == 0)
{
lean_dec(v___y_3583_);
lean_inc(v___y_3582_);
v___y_3560_ = v___y_3576_;
v___y_3561_ = v___y_3575_;
v___y_3562_ = v___y_3577_;
v___y_3563_ = v___y_3578_;
v___y_3564_ = v___y_3579_;
v___y_3565_ = v___y_3582_;
v___y_3566_ = v___y_3581_;
v___y_3567_ = v___y_3582_;
goto v___jp_3559_;
}
else
{
size_t v___x_3587_; size_t v___x_3588_; size_t v___x_3589_; lean_object* v___x_3590_; 
v___x_3587_ = lean_usize_of_nat(v___y_3582_);
v___x_3588_ = lean_usize_of_nat(v___y_3583_);
lean_dec(v___y_3583_);
lean_inc_ref(v___y_3580_);
v___x_3589_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3580_, v___y_3577_, v___x_3587_, v___x_3588_);
v___x_3590_ = lean_usize_to_nat(v___x_3589_);
v___y_3560_ = v___y_3576_;
v___y_3561_ = v___y_3575_;
v___y_3562_ = v___y_3577_;
v___y_3563_ = v___y_3578_;
v___y_3564_ = v___y_3579_;
v___y_3565_ = v___y_3582_;
v___y_3566_ = v___y_3581_;
v___y_3567_ = v___x_3590_;
goto v___jp_3559_;
}
}
}
v___jp_3591_:
{
lean_object* v_maxHeaderNameLength_3593_; lean_object* v_maxHeaderValueLength_3594_; lean_object* v_maxSpaceSequence_3595_; lean_object* v_array_3596_; lean_object* v_idx_3597_; lean_object* v___x_3598_; lean_object* v_stop_3599_; lean_object* v___x_3600_; uint8_t v___x_3601_; 
v_maxHeaderNameLength_3593_ = lean_ctor_get(v_limits_3225_, 8);
v_maxHeaderValueLength_3594_ = lean_ctor_get(v_limits_3225_, 9);
v_maxSpaceSequence_3595_ = lean_ctor_get(v_limits_3225_, 10);
v_array_3596_ = lean_ctor_get(v_pos_3592_, 0);
lean_inc_ref(v_array_3596_);
v_idx_3597_ = lean_ctor_get(v_pos_3592_, 1);
lean_inc(v_idx_3597_);
v___x_3598_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3599_ = lean_nat_add(v_idx_3597_, v_maxHeaderNameLength_3593_);
v___x_3600_ = lean_byte_array_size(v_array_3596_);
v___x_3601_ = lean_nat_dec_le(v_stop_3599_, v___x_3600_);
if (v___x_3601_ == 0)
{
v___y_3575_ = v_maxSpaceSequence_3595_;
v___y_3576_ = v_maxHeaderNameLength_3593_;
v___y_3577_ = v_array_3596_;
v___y_3578_ = v_pos_3592_;
v___y_3579_ = v_stop_3599_;
v___y_3580_ = v___x_3598_;
v___y_3581_ = v_maxHeaderValueLength_3594_;
v___y_3582_ = v_idx_3597_;
v___y_3583_ = v___x_3600_;
goto v___jp_3574_;
}
else
{
lean_inc(v_stop_3599_);
v___y_3575_ = v_maxSpaceSequence_3595_;
v___y_3576_ = v_maxHeaderNameLength_3593_;
v___y_3577_ = v_array_3596_;
v___y_3578_ = v_pos_3592_;
v___y_3579_ = v_stop_3599_;
v___y_3580_ = v___x_3598_;
v___y_3581_ = v_maxHeaderValueLength_3594_;
v___y_3582_ = v_idx_3597_;
v___y_3583_ = v_stop_3599_;
goto v___jp_3574_;
}
}
v___jp_3602_:
{
lean_object* v___x_3604_; lean_object* v___x_3605_; 
v___x_3604_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3605_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3604_, v_pos_3603_);
if (lean_obj_tag(v___x_3605_) == 0)
{
lean_object* v_pos_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3614_; 
v_pos_3606_ = lean_ctor_get(v___x_3605_, 0);
v_isSharedCheck_3614_ = !lean_is_exclusive(v___x_3605_);
if (v_isSharedCheck_3614_ == 0)
{
lean_object* v_unused_3615_; 
v_unused_3615_ = lean_ctor_get(v___x_3605_, 1);
lean_dec(v_unused_3615_);
v___x_3608_ = v___x_3605_;
v_isShared_3609_ = v_isSharedCheck_3614_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_pos_3606_);
lean_dec(v___x_3605_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3614_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
lean_object* v___x_3610_; lean_object* v___x_3612_; 
v___x_3610_ = lean_box(0);
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 1, v___x_3610_);
v___x_3612_ = v___x_3608_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3613_; 
v_reuseFailAlloc_3613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3613_, 0, v_pos_3606_);
lean_ctor_set(v_reuseFailAlloc_3613_, 1, v___x_3610_);
v___x_3612_ = v_reuseFailAlloc_3613_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
return v___x_3612_;
}
}
}
else
{
lean_object* v_pos_3616_; lean_object* v_err_3617_; lean_object* v___x_3619_; uint8_t v_isShared_3620_; uint8_t v_isSharedCheck_3624_; 
v_pos_3616_ = lean_ctor_get(v___x_3605_, 0);
v_err_3617_ = lean_ctor_get(v___x_3605_, 1);
v_isSharedCheck_3624_ = !lean_is_exclusive(v___x_3605_);
if (v_isSharedCheck_3624_ == 0)
{
v___x_3619_ = v___x_3605_;
v_isShared_3620_ = v_isSharedCheck_3624_;
goto v_resetjp_3618_;
}
else
{
lean_inc(v_err_3617_);
lean_inc(v_pos_3616_);
lean_dec(v___x_3605_);
v___x_3619_ = lean_box(0);
v_isShared_3620_ = v_isSharedCheck_3624_;
goto v_resetjp_3618_;
}
v_resetjp_3618_:
{
lean_object* v___x_3622_; 
if (v_isShared_3620_ == 0)
{
v___x_3622_ = v___x_3619_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_pos_3616_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v_err_3617_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
return v___x_3622_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object* v_00_u03b2_3634_, lean_object* v_limits_3635_, lean_object* v_mk_3636_, lean_object* v_a_3637_){
_start:
{
lean_object* v_res_3638_; 
v_res_3638_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(v_00_u03b2_3634_, v_limits_3635_, v_mk_3636_, v_a_3637_);
lean_dec_ref(v_limits_3635_);
return v_res_3638_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object* v_a_3639_, size_t v_i_3640_, size_t v_stop_3641_){
_start:
{
uint8_t v___x_3646_; 
v___x_3646_ = lean_usize_dec_lt(v_i_3640_, v_stop_3641_);
if (v___x_3646_ == 0)
{
return v_i_3640_;
}
else
{
uint8_t v___x_3647_; uint32_t v___x_3648_; uint32_t v___x_3649_; uint8_t v___x_3650_; 
v___x_3647_ = lean_byte_array_uget(v_a_3639_, v_i_3640_);
v___x_3648_ = lean_uint8_to_uint32(v___x_3647_);
v___x_3649_ = 32;
v___x_3650_ = lean_uint32_dec_eq(v___x_3648_, v___x_3649_);
if (v___x_3650_ == 0)
{
uint32_t v___x_3651_; uint8_t v___x_3652_; 
v___x_3651_ = 9;
v___x_3652_ = lean_uint32_dec_eq(v___x_3648_, v___x_3651_);
if (v___x_3652_ == 0)
{
return v_i_3640_;
}
else
{
goto v___jp_3642_;
}
}
else
{
goto v___jp_3642_;
}
}
v___jp_3642_:
{
size_t v___x_3643_; size_t v___x_3644_; 
v___x_3643_ = ((size_t)1ULL);
v___x_3644_ = lean_usize_add(v_i_3640_, v___x_3643_);
v_i_3640_ = v___x_3644_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object* v_a_3653_, lean_object* v_i_3654_, lean_object* v_stop_3655_){
_start:
{
size_t v_i_boxed_3656_; size_t v_stop_boxed_3657_; size_t v_res_3658_; lean_object* v_r_3659_; 
v_i_boxed_3656_ = lean_unbox_usize(v_i_3654_);
lean_dec(v_i_3654_);
v_stop_boxed_3657_ = lean_unbox_usize(v_stop_3655_);
lean_dec(v_stop_3655_);
v_res_3658_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_3653_, v_i_boxed_3656_, v_stop_boxed_3657_);
lean_dec_ref(v_a_3653_);
v_r_3659_ = lean_box_usize(v_res_3658_);
return v_r_3659_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object* v_s_3660_, lean_object* v_pos_3661_){
_start:
{
lean_object* v_str_3662_; lean_object* v_startInclusive_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; uint8_t v_decide_3667_; 
v_str_3662_ = lean_ctor_get(v_s_3660_, 0);
v_startInclusive_3663_ = lean_ctor_get(v_s_3660_, 1);
v___x_3664_ = lean_nat_add(v_startInclusive_3663_, v_pos_3661_);
v___x_3665_ = lean_nat_sub(v___x_3664_, v_startInclusive_3663_);
v___x_3666_ = lean_unsigned_to_nat(0u);
v_decide_3667_ = lean_nat_dec_eq(v___x_3665_, v___x_3666_);
if (v_decide_3667_ == 0)
{
lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3676_; uint32_t v___x_3677_; uint32_t v___x_3678_; uint8_t v___x_3679_; 
lean_inc(v_startInclusive_3663_);
lean_inc_ref(v_str_3662_);
v___x_3668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3668_, 0, v_str_3662_);
lean_ctor_set(v___x_3668_, 1, v_startInclusive_3663_);
lean_ctor_set(v___x_3668_, 2, v___x_3664_);
v___x_3669_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_nat_sub(v___x_3665_, v___x_3669_);
lean_dec(v___x_3665_);
v___x_3671_ = l_String_Slice_posLE(v___x_3668_, v___x_3670_);
lean_dec_ref_known(v___x_3668_, 3);
v___x_3676_ = lean_nat_add(v_startInclusive_3663_, v___x_3671_);
v___x_3677_ = lean_string_utf8_get_fast(v_str_3662_, v___x_3676_);
lean_dec(v___x_3676_);
v___x_3678_ = 32;
v___x_3679_ = lean_uint32_dec_eq(v___x_3677_, v___x_3678_);
if (v___x_3679_ == 0)
{
uint32_t v___x_3680_; uint8_t v___x_3681_; 
v___x_3680_ = 9;
v___x_3681_ = lean_uint32_dec_eq(v___x_3677_, v___x_3680_);
if (v___x_3681_ == 0)
{
uint32_t v___x_3682_; uint8_t v___x_3683_; 
v___x_3682_ = 13;
v___x_3683_ = lean_uint32_dec_eq(v___x_3677_, v___x_3682_);
if (v___x_3683_ == 0)
{
uint32_t v___x_3684_; uint8_t v___x_3685_; 
v___x_3684_ = 10;
v___x_3685_ = lean_uint32_dec_eq(v___x_3677_, v___x_3684_);
if (v___x_3685_ == 0)
{
lean_dec(v___x_3671_);
return v_pos_3661_;
}
else
{
goto v___jp_3672_;
}
}
else
{
goto v___jp_3672_;
}
}
else
{
goto v___jp_3672_;
}
}
else
{
goto v___jp_3672_;
}
v___jp_3672_:
{
lean_object* v___x_3673_; uint8_t v___x_3674_; 
v___x_3673_ = lean_nat_add(v___x_3671_, v___x_3669_);
v___x_3674_ = lean_nat_dec_le(v___x_3673_, v_pos_3661_);
lean_dec(v___x_3673_);
if (v___x_3674_ == 0)
{
lean_dec(v___x_3671_);
return v_pos_3661_;
}
else
{
lean_dec(v_pos_3661_);
v_pos_3661_ = v___x_3671_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3665_);
lean_dec(v___x_3664_);
return v_pos_3661_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object* v_s_3686_, lean_object* v_pos_3687_){
_start:
{
lean_object* v_res_3688_; 
v_res_3688_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v_s_3686_, v_pos_3687_);
lean_dec_ref(v_s_3686_);
return v_res_3688_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object* v_a_3689_, size_t v_i_3690_, size_t v_stop_3691_){
_start:
{
uint8_t v___x_3696_; 
v___x_3696_ = lean_usize_dec_lt(v_i_3690_, v_stop_3691_);
if (v___x_3696_ == 0)
{
return v_i_3690_;
}
else
{
uint8_t v___x_3697_; uint32_t v___x_3698_; uint32_t v___x_3706_; uint8_t v___x_3707_; 
v___x_3697_ = lean_byte_array_uget(v_a_3689_, v_i_3690_);
v___x_3698_ = lean_uint8_to_uint32(v___x_3697_);
v___x_3706_ = 33;
v___x_3707_ = lean_uint32_dec_le(v___x_3706_, v___x_3698_);
if (v___x_3707_ == 0)
{
goto v___jp_3699_;
}
else
{
uint32_t v___x_3708_; uint8_t v___x_3709_; 
v___x_3708_ = 126;
v___x_3709_ = lean_uint32_dec_le(v___x_3698_, v___x_3708_);
if (v___x_3709_ == 0)
{
goto v___jp_3699_;
}
else
{
goto v___jp_3692_;
}
}
v___jp_3699_:
{
uint32_t v___x_3700_; uint8_t v___x_3701_; 
v___x_3700_ = 128;
v___x_3701_ = lean_uint32_dec_le(v___x_3700_, v___x_3698_);
if (v___x_3701_ == 0)
{
uint32_t v___x_3702_; uint8_t v___x_3703_; 
v___x_3702_ = 32;
v___x_3703_ = lean_uint32_dec_eq(v___x_3698_, v___x_3702_);
if (v___x_3703_ == 0)
{
uint32_t v___x_3704_; uint8_t v___x_3705_; 
v___x_3704_ = 9;
v___x_3705_ = lean_uint32_dec_eq(v___x_3698_, v___x_3704_);
if (v___x_3705_ == 0)
{
return v_i_3690_;
}
else
{
goto v___jp_3692_;
}
}
else
{
goto v___jp_3692_;
}
}
else
{
goto v___jp_3692_;
}
}
}
v___jp_3692_:
{
size_t v___x_3693_; size_t v___x_3694_; 
v___x_3693_ = ((size_t)1ULL);
v___x_3694_ = lean_usize_add(v_i_3690_, v___x_3693_);
v_i_3690_ = v___x_3694_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object* v_a_3710_, lean_object* v_i_3711_, lean_object* v_stop_3712_){
_start:
{
size_t v_i_boxed_3713_; size_t v_stop_boxed_3714_; size_t v_res_3715_; lean_object* v_r_3716_; 
v_i_boxed_3713_ = lean_unbox_usize(v_i_3711_);
lean_dec(v_i_3711_);
v_stop_boxed_3714_ = lean_unbox_usize(v_stop_3712_);
lean_dec(v_stop_3712_);
v_res_3715_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_3710_, v_i_boxed_3713_, v_stop_boxed_3714_);
lean_dec_ref(v_a_3710_);
v_r_3716_ = lean_box_usize(v_res_3715_);
return v_r_3716_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object* v_limits_3718_, lean_object* v_a_3719_){
_start:
{
lean_object* v_pos_3721_; lean_object* v_pos_3725_; lean_object* v_pos_3729_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v_pos_3735_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3831_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3847_; lean_object* v___y_3848_; lean_object* v_lower_3849_; lean_object* v_upper_3850_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3886_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___y_3889_; lean_object* v___y_3890_; lean_object* v___y_3891_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v_array_3903_; lean_object* v_idx_3904_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3924_; lean_object* v___y_3925_; lean_object* v___y_3926_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3937_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v___y_3940_; lean_object* v___y_3941_; lean_object* v___y_3942_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v___y_3953_; lean_object* v___y_3954_; lean_object* v___y_3955_; lean_object* v___y_3956_; lean_object* v_array_3957_; lean_object* v_idx_3958_; lean_object* v___y_3973_; uint32_t v___y_3974_; lean_object* v___y_3975_; lean_object* v___y_3976_; lean_object* v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v___y_3985_; uint32_t v___y_3986_; lean_object* v___y_3987_; lean_object* v___y_3988_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v___y_3991_; lean_object* v___y_3997_; lean_object* v___y_3998_; lean_object* v___y_3999_; lean_object* v___y_4000_; lean_object* v___y_4001_; lean_object* v___y_4002_; lean_object* v_lower_4003_; lean_object* v_upper_4004_; lean_object* v___y_4047_; lean_object* v___y_4048_; lean_object* v___y_4049_; lean_object* v___y_4050_; lean_object* v___y_4051_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4057_; lean_object* v___y_4058_; lean_object* v___y_4059_; lean_object* v___y_4060_; lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___y_4077_; lean_object* v___y_4078_; lean_object* v___y_4079_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v___y_4090_; lean_object* v___y_4091_; lean_object* v___y_4092_; lean_object* v___y_4093_; lean_object* v___y_4094_; lean_object* v_pos_4103_; lean_object* v_pos_4113_; lean_object* v_array_4135_; lean_object* v_idx_4136_; lean_object* v___x_4137_; uint8_t v___x_4138_; 
v_array_4135_ = lean_ctor_get(v_a_3719_, 0);
v_idx_4136_ = lean_ctor_get(v_a_3719_, 1);
v___x_4137_ = lean_byte_array_size(v_array_4135_);
v___x_4138_ = lean_nat_dec_lt(v_idx_4136_, v___x_4137_);
if (v___x_4138_ == 0)
{
v_pos_4103_ = v_a_3719_;
goto v___jp_4102_;
}
else
{
uint8_t v___x_4139_; uint8_t v___x_4140_; uint8_t v___x_4141_; 
v___x_4139_ = lean_byte_array_fget(v_array_4135_, v_idx_4136_);
v___x_4140_ = 13;
v___x_4141_ = lean_uint8_dec_eq(v___x_4139_, v___x_4140_);
if (v___x_4141_ == 0)
{
uint8_t v___x_4142_; uint8_t v___x_4143_; 
v___x_4142_ = 10;
v___x_4143_ = lean_uint8_dec_eq(v___x_4139_, v___x_4142_);
if (v___x_4143_ == 0)
{
v_pos_4103_ = v_a_3719_;
goto v___jp_4102_;
}
else
{
v_pos_4113_ = v_a_3719_;
goto v___jp_4112_;
}
}
else
{
v_pos_4113_ = v_a_3719_;
goto v___jp_4112_;
}
}
v___jp_3720_:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3723_, 0, v_pos_3721_);
lean_ctor_set(v___x_3723_, 1, v___x_3722_);
return v___x_3723_;
}
v___jp_3724_:
{
lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3726_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3727_, 0, v_pos_3725_);
lean_ctor_set(v___x_3727_, 1, v___x_3726_);
return v___x_3727_;
}
v___jp_3728_:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; 
v___x_3730_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3731_, 0, v_pos_3729_);
lean_ctor_set(v___x_3731_, 1, v___x_3730_);
return v___x_3731_;
}
v___jp_3732_:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
lean_inc_ref(v___y_3733_);
v___x_3736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3736_, 0, v___y_3733_);
v___x_3737_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3718_, v___x_3736_, v_pos_3735_);
lean_dec_ref_known(v___x_3736_, 1);
if (lean_obj_tag(v___x_3737_) == 0)
{
lean_object* v_pos_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; 
v_pos_3738_ = lean_ctor_get(v___x_3737_, 0);
lean_inc(v_pos_3738_);
lean_dec_ref_known(v___x_3737_, 2);
v___x_3739_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3740_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3739_, v_pos_3738_);
if (lean_obj_tag(v___x_3740_) == 0)
{
lean_object* v_pos_3741_; lean_object* v___x_3743_; uint8_t v_isShared_3744_; uint8_t v_isSharedCheck_3784_; 
v_pos_3741_ = lean_ctor_get(v___x_3740_, 0);
v_isSharedCheck_3784_ = !lean_is_exclusive(v___x_3740_);
if (v_isSharedCheck_3784_ == 0)
{
lean_object* v_unused_3785_; 
v_unused_3785_ = lean_ctor_get(v___x_3740_, 1);
lean_dec(v_unused_3785_);
v___x_3743_ = v___x_3740_;
v_isShared_3744_ = v_isSharedCheck_3784_;
goto v_resetjp_3742_;
}
else
{
lean_inc(v_pos_3741_);
lean_dec(v___x_3740_);
v___x_3743_ = lean_box(0);
v_isShared_3744_ = v_isSharedCheck_3784_;
goto v_resetjp_3742_;
}
v_resetjp_3742_:
{
lean_object* v_byteArray_3745_; lean_object* v_start_3746_; lean_object* v_stop_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3783_; 
v_byteArray_3745_ = lean_ctor_get(v___y_3734_, 0);
v_start_3746_ = lean_ctor_get(v___y_3734_, 1);
v_stop_3747_ = lean_ctor_get(v___y_3734_, 2);
v_isSharedCheck_3783_ = !lean_is_exclusive(v___y_3734_);
if (v_isSharedCheck_3783_ == 0)
{
v___x_3749_ = v___y_3734_;
v_isShared_3750_ = v_isSharedCheck_3783_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_stop_3747_);
lean_inc(v_start_3746_);
lean_inc(v_byteArray_3745_);
lean_dec(v___y_3734_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3783_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
lean_object* v___x_3751_; uint8_t v___x_3752_; 
v___x_3751_ = l_ByteArray_extract(v_byteArray_3745_, v_start_3746_, v_stop_3747_);
lean_dec(v_stop_3747_);
v___x_3752_ = lean_string_validate_utf8(v___x_3751_);
if (v___x_3752_ == 0)
{
lean_object* v___x_3753_; lean_object* v___x_3755_; 
lean_dec_ref(v___x_3751_);
lean_del_object(v___x_3749_);
lean_dec_ref(v_byteArray_3745_);
lean_dec_ref(v___y_3733_);
v___x_3753_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3744_ == 0)
{
lean_ctor_set_tag(v___x_3743_, 1);
lean_ctor_set(v___x_3743_, 1, v___x_3753_);
v___x_3755_ = v___x_3743_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3756_; 
v_reuseFailAlloc_3756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3756_, 0, v_pos_3741_);
lean_ctor_set(v_reuseFailAlloc_3756_, 1, v___x_3753_);
v___x_3755_ = v_reuseFailAlloc_3756_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
return v___x_3755_;
}
}
else
{
lean_object* v_start_3757_; lean_object* v_stop_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3781_; 
v_start_3757_ = lean_ctor_get(v___y_3733_, 1);
v_stop_3758_ = lean_ctor_get(v___y_3733_, 2);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___y_3733_);
if (v_isSharedCheck_3781_ == 0)
{
lean_object* v_unused_3782_; 
v_unused_3782_ = lean_ctor_get(v___y_3733_, 0);
lean_dec(v_unused_3782_);
v___x_3760_ = v___y_3733_;
v_isShared_3761_ = v_isSharedCheck_3781_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_stop_3758_);
lean_inc(v_start_3757_);
lean_dec(v___y_3733_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3781_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3769_; 
v___x_3762_ = lean_string_from_utf8_unchecked(v___x_3751_);
v___x_3763_ = l_ByteArray_extract(v_byteArray_3745_, v_start_3757_, v_stop_3758_);
lean_dec(v_stop_3758_);
lean_dec_ref(v_byteArray_3745_);
v___x_3764_ = lean_unsigned_to_nat(0u);
v___x_3765_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_3766_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_3763_, v___x_3764_, v___x_3765_);
lean_dec_ref(v___x_3763_);
v___x_3767_ = lean_string_utf8_byte_size(v___x_3766_);
lean_inc_ref(v___x_3766_);
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 2, v___x_3767_);
lean_ctor_set(v___x_3760_, 1, v___x_3764_);
lean_ctor_set(v___x_3760_, 0, v___x_3766_);
v___x_3769_ = v___x_3760_;
goto v_reusejp_3768_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v___x_3766_);
lean_ctor_set(v_reuseFailAlloc_3780_, 1, v___x_3764_);
lean_ctor_set(v_reuseFailAlloc_3780_, 2, v___x_3767_);
v___x_3769_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3768_;
}
v_reusejp_3768_:
{
lean_object* v___x_3770_; lean_object* v___x_3772_; 
v___x_3770_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_3769_, v___x_3767_);
lean_dec_ref(v___x_3769_);
if (v_isShared_3750_ == 0)
{
lean_ctor_set(v___x_3749_, 2, v___x_3770_);
lean_ctor_set(v___x_3749_, 1, v___x_3764_);
lean_ctor_set(v___x_3749_, 0, v___x_3766_);
v___x_3772_ = v___x_3749_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3779_; 
v_reuseFailAlloc_3779_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3779_, 0, v___x_3766_);
lean_ctor_set(v_reuseFailAlloc_3779_, 1, v___x_3764_);
lean_ctor_set(v_reuseFailAlloc_3779_, 2, v___x_3770_);
v___x_3772_ = v_reuseFailAlloc_3779_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3777_; 
v___x_3773_ = l_String_Slice_toString(v___x_3772_);
lean_dec_ref(v___x_3772_);
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v___x_3762_);
lean_ctor_set(v___x_3774_, 1, v___x_3773_);
v___x_3775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3775_, 0, v___x_3774_);
if (v_isShared_3744_ == 0)
{
lean_ctor_set(v___x_3743_, 1, v___x_3775_);
v___x_3777_ = v___x_3743_;
goto v_reusejp_3776_;
}
else
{
lean_object* v_reuseFailAlloc_3778_; 
v_reuseFailAlloc_3778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3778_, 0, v_pos_3741_);
lean_ctor_set(v_reuseFailAlloc_3778_, 1, v___x_3775_);
v___x_3777_ = v_reuseFailAlloc_3778_;
goto v_reusejp_3776_;
}
v_reusejp_3776_:
{
return v___x_3777_;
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
lean_object* v_pos_3786_; lean_object* v_err_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3794_; 
lean_dec_ref(v___y_3734_);
lean_dec_ref(v___y_3733_);
v_pos_3786_ = lean_ctor_get(v___x_3740_, 0);
v_err_3787_ = lean_ctor_get(v___x_3740_, 1);
v_isSharedCheck_3794_ = !lean_is_exclusive(v___x_3740_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3789_ = v___x_3740_;
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_err_3787_);
lean_inc(v_pos_3786_);
lean_dec(v___x_3740_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3794_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3792_; 
if (v_isShared_3790_ == 0)
{
v___x_3792_ = v___x_3789_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_pos_3786_);
lean_ctor_set(v_reuseFailAlloc_3793_, 1, v_err_3787_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
}
}
}
}
else
{
lean_object* v_pos_3795_; lean_object* v_err_3796_; lean_object* v___x_3798_; uint8_t v_isShared_3799_; uint8_t v_isSharedCheck_3803_; 
lean_dec_ref(v___y_3734_);
lean_dec_ref(v___y_3733_);
v_pos_3795_ = lean_ctor_get(v___x_3737_, 0);
v_err_3796_ = lean_ctor_get(v___x_3737_, 1);
v_isSharedCheck_3803_ = !lean_is_exclusive(v___x_3737_);
if (v_isSharedCheck_3803_ == 0)
{
v___x_3798_ = v___x_3737_;
v_isShared_3799_ = v_isSharedCheck_3803_;
goto v_resetjp_3797_;
}
else
{
lean_inc(v_err_3796_);
lean_inc(v_pos_3795_);
lean_dec(v___x_3737_);
v___x_3798_ = lean_box(0);
v_isShared_3799_ = v_isSharedCheck_3803_;
goto v_resetjp_3797_;
}
v_resetjp_3797_:
{
lean_object* v___x_3801_; 
if (v_isShared_3799_ == 0)
{
v___x_3801_ = v___x_3798_;
goto v_reusejp_3800_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v_pos_3795_);
lean_ctor_set(v_reuseFailAlloc_3802_, 1, v_err_3796_);
v___x_3801_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3800_;
}
v_reusejp_3800_:
{
return v___x_3801_;
}
}
}
}
v___jp_3804_:
{
lean_object* v___x_3809_; lean_object* v___x_3810_; uint8_t v___x_3811_; 
lean_inc(v___y_3806_);
lean_inc_ref(v___y_3805_);
v___x_3809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3809_, 0, v___y_3805_);
lean_ctor_set(v___x_3809_, 1, v___y_3806_);
v___x_3810_ = lean_byte_array_size(v___y_3805_);
v___x_3811_ = lean_nat_dec_lt(v___y_3806_, v___x_3810_);
if (v___x_3811_ == 0)
{
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
v___y_3733_ = v___y_3807_;
v___y_3734_ = v___y_3808_;
v_pos_3735_ = v___x_3809_;
goto v___jp_3732_;
}
else
{
uint8_t v___x_3812_; uint32_t v___x_3813_; uint32_t v___x_3814_; uint8_t v___x_3815_; 
v___x_3812_ = lean_byte_array_fget(v___y_3805_, v___y_3806_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
v___x_3813_ = lean_uint8_to_uint32(v___x_3812_);
v___x_3814_ = 32;
v___x_3815_ = lean_uint32_dec_eq(v___x_3813_, v___x_3814_);
if (v___x_3815_ == 0)
{
uint32_t v___x_3816_; uint8_t v___x_3817_; 
v___x_3816_ = 9;
v___x_3817_ = lean_uint32_dec_eq(v___x_3813_, v___x_3816_);
if (v___x_3817_ == 0)
{
v___y_3733_ = v___y_3807_;
v___y_3734_ = v___y_3808_;
v_pos_3735_ = v___x_3809_;
goto v___jp_3732_;
}
else
{
lean_dec_ref(v___y_3808_);
lean_dec_ref(v___y_3807_);
v_pos_3729_ = v___x_3809_;
goto v___jp_3728_;
}
}
else
{
lean_dec_ref(v___y_3808_);
lean_dec_ref(v___y_3807_);
v_pos_3729_ = v___x_3809_;
goto v___jp_3728_;
}
}
}
v___jp_3818_:
{
lean_object* v___x_3824_; uint8_t v___x_3825_; 
v___x_3824_ = lean_byte_array_size(v___y_3819_);
v___x_3825_ = lean_nat_dec_le(v___x_3824_, v___y_3823_);
if (v___x_3825_ == 0)
{
lean_dec(v___y_3820_);
v___y_3805_ = v___y_3819_;
v___y_3806_ = v___y_3823_;
v___y_3807_ = v___y_3821_;
v___y_3808_ = v___y_3822_;
goto v___jp_3804_;
}
else
{
uint8_t v___x_3826_; 
v___x_3826_ = lean_nat_dec_lt(v___y_3823_, v___y_3820_);
lean_dec(v___y_3820_);
if (v___x_3826_ == 0)
{
v___y_3805_ = v___y_3819_;
v___y_3806_ = v___y_3823_;
v___y_3807_ = v___y_3821_;
v___y_3808_ = v___y_3822_;
goto v___jp_3804_;
}
else
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
lean_dec_ref(v___y_3822_);
lean_dec_ref(v___y_3821_);
v___x_3827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3827_, 0, v___y_3819_);
lean_ctor_set(v___x_3827_, 1, v___y_3823_);
v___x_3828_ = lean_box(0);
v___x_3829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3829_, 0, v___x_3827_);
lean_ctor_set(v___x_3829_, 1, v___x_3828_);
return v___x_3829_;
}
}
}
v___jp_3830_:
{
uint8_t v___x_3837_; 
v___x_3837_ = lean_nat_dec_le(v___y_3831_, v___y_3836_);
if (v___x_3837_ == 0)
{
lean_dec(v___y_3836_);
v___y_3819_ = v___y_3832_;
v___y_3820_ = v___y_3833_;
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___y_3835_;
v___y_3823_ = v___y_3831_;
goto v___jp_3818_;
}
else
{
lean_object* v___x_3838_; uint8_t v___x_3839_; 
v___x_3838_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3839_ = lean_nat_dec_lt(v___y_3836_, v___x_3838_);
if (v___x_3839_ == 0)
{
lean_dec(v___y_3836_);
v___y_3819_ = v___y_3832_;
v___y_3820_ = v___y_3833_;
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___y_3835_;
v___y_3823_ = v___y_3831_;
goto v___jp_3818_;
}
else
{
size_t v___x_3840_; size_t v___x_3841_; size_t v___x_3842_; lean_object* v___x_3843_; 
v___x_3840_ = lean_usize_of_nat(v___y_3831_);
lean_dec(v___y_3831_);
v___x_3841_ = lean_usize_of_nat(v___y_3836_);
lean_dec(v___y_3836_);
v___x_3842_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3832_, v___x_3840_, v___x_3841_);
v___x_3843_ = lean_usize_to_nat(v___x_3842_);
v___y_3819_ = v___y_3832_;
v___y_3820_ = v___y_3833_;
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___y_3835_;
v___y_3823_ = v___x_3843_;
goto v___jp_3818_;
}
}
}
v___jp_3844_:
{
lean_object* v___x_3851_; lean_object* v_stop_3852_; lean_object* v___x_3853_; uint8_t v___x_3854_; 
lean_inc_ref(v___y_3847_);
v___x_3851_ = l_ByteArray_toByteSlice(v___y_3847_, v_lower_3849_, v_upper_3850_);
v_stop_3852_ = lean_nat_add(v___y_3846_, v___y_3845_);
v___x_3853_ = lean_byte_array_size(v___y_3847_);
v___x_3854_ = lean_nat_dec_le(v_stop_3852_, v___x_3853_);
if (v___x_3854_ == 0)
{
v___y_3831_ = v___y_3846_;
v___y_3832_ = v___y_3847_;
v___y_3833_ = v_stop_3852_;
v___y_3834_ = v___x_3851_;
v___y_3835_ = v___y_3848_;
v___y_3836_ = v___x_3853_;
goto v___jp_3830_;
}
else
{
lean_inc(v_stop_3852_);
v___y_3831_ = v___y_3846_;
v___y_3832_ = v___y_3847_;
v___y_3833_ = v_stop_3852_;
v___y_3834_ = v___x_3851_;
v___y_3835_ = v___y_3848_;
v___y_3836_ = v_stop_3852_;
goto v___jp_3830_;
}
}
v___jp_3855_:
{
uint8_t v___x_3862_; 
v___x_3862_ = lean_nat_dec_le(v___y_3857_, v___y_3860_);
if (v___x_3862_ == 0)
{
v___y_3845_ = v___y_3856_;
v___y_3846_ = v___y_3857_;
v___y_3847_ = v___y_3858_;
v___y_3848_ = v___y_3859_;
v_lower_3849_ = v___y_3861_;
v_upper_3850_ = v___y_3860_;
goto v___jp_3844_;
}
else
{
lean_dec(v___y_3860_);
lean_inc(v___y_3857_);
v___y_3845_ = v___y_3856_;
v___y_3846_ = v___y_3857_;
v___y_3847_ = v___y_3858_;
v___y_3848_ = v___y_3859_;
v_lower_3849_ = v___y_3861_;
v_upper_3850_ = v___y_3857_;
goto v___jp_3844_;
}
}
v___jp_3863_:
{
lean_object* v___x_3869_; lean_object* v___x_3870_; uint8_t v___x_3871_; 
v___x_3869_ = lean_unsigned_to_nat(0u);
v___x_3870_ = lean_byte_array_size(v___y_3866_);
v___x_3871_ = lean_nat_dec_le(v___y_3867_, v___x_3869_);
if (v___x_3871_ == 0)
{
v___y_3856_ = v___y_3864_;
v___y_3857_ = v___y_3865_;
v___y_3858_ = v___y_3866_;
v___y_3859_ = v___y_3868_;
v___y_3860_ = v___x_3870_;
v___y_3861_ = v___y_3867_;
goto v___jp_3855_;
}
else
{
lean_dec(v___y_3867_);
v___y_3856_ = v___y_3864_;
v___y_3857_ = v___y_3865_;
v___y_3858_ = v___y_3866_;
v___y_3859_ = v___y_3868_;
v___y_3860_ = v___x_3870_;
v___y_3861_ = v___x_3869_;
goto v___jp_3855_;
}
}
v___jp_3872_:
{
lean_object* v___x_3879_; uint8_t v___x_3880_; 
v___x_3879_ = lean_byte_array_size(v___y_3874_);
v___x_3880_ = lean_nat_dec_le(v___x_3879_, v___y_3878_);
if (v___x_3880_ == 0)
{
lean_dec(v___y_3875_);
v___y_3864_ = v___y_3873_;
v___y_3865_ = v___y_3878_;
v___y_3866_ = v___y_3874_;
v___y_3867_ = v___y_3876_;
v___y_3868_ = v___y_3877_;
goto v___jp_3863_;
}
else
{
uint8_t v___x_3881_; 
v___x_3881_ = lean_nat_dec_lt(v___y_3878_, v___y_3875_);
lean_dec(v___y_3875_);
if (v___x_3881_ == 0)
{
v___y_3864_ = v___y_3873_;
v___y_3865_ = v___y_3878_;
v___y_3866_ = v___y_3874_;
v___y_3867_ = v___y_3876_;
v___y_3868_ = v___y_3877_;
goto v___jp_3863_;
}
else
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
lean_dec_ref(v___y_3877_);
lean_dec(v___y_3876_);
v___x_3882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3882_, 0, v___y_3874_);
lean_ctor_set(v___x_3882_, 1, v___y_3878_);
v___x_3883_ = lean_box(0);
v___x_3884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3882_);
lean_ctor_set(v___x_3884_, 1, v___x_3883_);
return v___x_3884_;
}
}
}
v___jp_3885_:
{
uint8_t v___x_3892_; 
v___x_3892_ = lean_nat_dec_le(v___y_3889_, v___y_3891_);
if (v___x_3892_ == 0)
{
lean_dec(v___y_3891_);
lean_inc(v___y_3889_);
v___y_3873_ = v___y_3886_;
v___y_3874_ = v___y_3887_;
v___y_3875_ = v___y_3888_;
v___y_3876_ = v___y_3889_;
v___y_3877_ = v___y_3890_;
v___y_3878_ = v___y_3889_;
goto v___jp_3872_;
}
else
{
lean_object* v___x_3893_; uint8_t v___x_3894_; 
v___x_3893_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3894_ = lean_nat_dec_lt(v___y_3891_, v___x_3893_);
if (v___x_3894_ == 0)
{
lean_dec(v___y_3891_);
lean_inc(v___y_3889_);
v___y_3873_ = v___y_3886_;
v___y_3874_ = v___y_3887_;
v___y_3875_ = v___y_3888_;
v___y_3876_ = v___y_3889_;
v___y_3877_ = v___y_3890_;
v___y_3878_ = v___y_3889_;
goto v___jp_3872_;
}
else
{
size_t v___x_3895_; size_t v___x_3896_; size_t v___x_3897_; lean_object* v___x_3898_; 
v___x_3895_ = lean_usize_of_nat(v___y_3889_);
v___x_3896_ = lean_usize_of_nat(v___y_3891_);
lean_dec(v___y_3891_);
v___x_3897_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_3887_, v___x_3895_, v___x_3896_);
v___x_3898_ = lean_usize_to_nat(v___x_3897_);
v___y_3873_ = v___y_3886_;
v___y_3874_ = v___y_3887_;
v___y_3875_ = v___y_3888_;
v___y_3876_ = v___y_3889_;
v___y_3877_ = v___y_3890_;
v___y_3878_ = v___x_3898_;
goto v___jp_3872_;
}
}
}
v___jp_3899_:
{
lean_object* v_stop_3905_; lean_object* v___x_3906_; uint8_t v___x_3907_; 
v_stop_3905_ = lean_nat_add(v_idx_3904_, v___y_3901_);
v___x_3906_ = lean_byte_array_size(v_array_3903_);
v___x_3907_ = lean_nat_dec_le(v_stop_3905_, v___x_3906_);
if (v___x_3907_ == 0)
{
v___y_3886_ = v___y_3900_;
v___y_3887_ = v_array_3903_;
v___y_3888_ = v_stop_3905_;
v___y_3889_ = v_idx_3904_;
v___y_3890_ = v___y_3902_;
v___y_3891_ = v___x_3906_;
goto v___jp_3885_;
}
else
{
lean_inc(v_stop_3905_);
v___y_3886_ = v___y_3900_;
v___y_3887_ = v_array_3903_;
v___y_3888_ = v_stop_3905_;
v___y_3889_ = v_idx_3904_;
v___y_3890_ = v___y_3902_;
v___y_3891_ = v_stop_3905_;
goto v___jp_3885_;
}
}
v___jp_3908_:
{
uint8_t v___x_3915_; 
v___x_3915_ = lean_nat_dec_lt(v___y_3911_, v___y_3913_);
lean_dec(v___y_3913_);
if (v___x_3915_ == 0)
{
v___y_3900_ = v___y_3909_;
v___y_3901_ = v___y_3912_;
v___y_3902_ = v___y_3914_;
v_array_3903_ = v___y_3910_;
v_idx_3904_ = v___y_3911_;
goto v___jp_3899_;
}
else
{
lean_object* v___x_3916_; uint8_t v___x_3917_; uint32_t v___x_3918_; uint32_t v___x_3919_; uint8_t v___x_3920_; 
lean_inc(v___y_3911_);
lean_inc_ref(v___y_3910_);
v___x_3916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3916_, 0, v___y_3910_);
lean_ctor_set(v___x_3916_, 1, v___y_3911_);
v___x_3917_ = lean_byte_array_fget(v___y_3910_, v___y_3911_);
v___x_3918_ = lean_uint8_to_uint32(v___x_3917_);
v___x_3919_ = 32;
v___x_3920_ = lean_uint32_dec_eq(v___x_3918_, v___x_3919_);
if (v___x_3920_ == 0)
{
uint32_t v___x_3921_; uint8_t v___x_3922_; 
v___x_3921_ = 9;
v___x_3922_ = lean_uint32_dec_eq(v___x_3918_, v___x_3921_);
if (v___x_3922_ == 0)
{
lean_dec_ref_known(v___x_3916_, 2);
v___y_3900_ = v___y_3909_;
v___y_3901_ = v___y_3912_;
v___y_3902_ = v___y_3914_;
v_array_3903_ = v___y_3910_;
v_idx_3904_ = v___y_3911_;
goto v___jp_3899_;
}
else
{
lean_dec_ref(v___y_3914_);
lean_dec(v___y_3911_);
lean_dec_ref(v___y_3910_);
v_pos_3725_ = v___x_3916_;
goto v___jp_3724_;
}
}
else
{
lean_dec_ref(v___y_3914_);
lean_dec(v___y_3911_);
lean_dec_ref(v___y_3910_);
v_pos_3725_ = v___x_3916_;
goto v___jp_3724_;
}
}
}
v___jp_3923_:
{
uint8_t v___x_3931_; 
v___x_3931_ = lean_nat_dec_le(v___y_3928_, v___y_3930_);
if (v___x_3931_ == 0)
{
lean_dec(v___y_3924_);
v___y_3909_ = v___y_3925_;
v___y_3910_ = v___y_3926_;
v___y_3911_ = v___y_3930_;
v___y_3912_ = v___y_3927_;
v___y_3913_ = v___y_3928_;
v___y_3914_ = v___y_3929_;
goto v___jp_3908_;
}
else
{
uint8_t v___x_3932_; 
v___x_3932_ = lean_nat_dec_lt(v___y_3930_, v___y_3924_);
lean_dec(v___y_3924_);
if (v___x_3932_ == 0)
{
v___y_3909_ = v___y_3925_;
v___y_3910_ = v___y_3926_;
v___y_3911_ = v___y_3930_;
v___y_3912_ = v___y_3927_;
v___y_3913_ = v___y_3928_;
v___y_3914_ = v___y_3929_;
goto v___jp_3908_;
}
else
{
lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; 
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
v___x_3933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3933_, 0, v___y_3926_);
lean_ctor_set(v___x_3933_, 1, v___y_3930_);
v___x_3934_ = lean_box(0);
v___x_3935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3933_);
lean_ctor_set(v___x_3935_, 1, v___x_3934_);
return v___x_3935_;
}
}
}
v___jp_3936_:
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_nat_dec_le(v___y_3940_, v___y_3944_);
if (v___x_3945_ == 0)
{
lean_dec(v___y_3944_);
v___y_3924_ = v___y_3937_;
v___y_3925_ = v___y_3938_;
v___y_3926_ = v___y_3939_;
v___y_3927_ = v___y_3941_;
v___y_3928_ = v___y_3942_;
v___y_3929_ = v___y_3943_;
v___y_3930_ = v___y_3940_;
goto v___jp_3923_;
}
else
{
lean_object* v___x_3946_; uint8_t v___x_3947_; 
v___x_3946_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3947_ = lean_nat_dec_lt(v___y_3944_, v___x_3946_);
if (v___x_3947_ == 0)
{
lean_dec(v___y_3944_);
v___y_3924_ = v___y_3937_;
v___y_3925_ = v___y_3938_;
v___y_3926_ = v___y_3939_;
v___y_3927_ = v___y_3941_;
v___y_3928_ = v___y_3942_;
v___y_3929_ = v___y_3943_;
v___y_3930_ = v___y_3940_;
goto v___jp_3923_;
}
else
{
size_t v___x_3948_; size_t v___x_3949_; size_t v___x_3950_; lean_object* v___x_3951_; 
v___x_3948_ = lean_usize_of_nat(v___y_3940_);
lean_dec(v___y_3940_);
v___x_3949_ = lean_usize_of_nat(v___y_3944_);
lean_dec(v___y_3944_);
v___x_3950_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3939_, v___x_3948_, v___x_3949_);
v___x_3951_ = lean_usize_to_nat(v___x_3950_);
v___y_3924_ = v___y_3937_;
v___y_3925_ = v___y_3938_;
v___y_3926_ = v___y_3939_;
v___y_3927_ = v___y_3941_;
v___y_3928_ = v___y_3942_;
v___y_3929_ = v___y_3943_;
v___y_3930_ = v___x_3951_;
goto v___jp_3923_;
}
}
}
v___jp_3952_:
{
lean_object* v___x_3959_; uint8_t v___x_3960_; 
v___x_3959_ = lean_byte_array_size(v_array_3957_);
v___x_3960_ = lean_nat_dec_lt(v_idx_3958_, v___x_3959_);
if (v___x_3960_ == 0)
{
lean_object* v___x_3961_; lean_object* v___x_3962_; 
lean_dec(v_idx_3958_);
lean_dec_ref(v_array_3957_);
lean_dec_ref(v___y_3955_);
v___x_3961_ = lean_box(0);
v___x_3962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3962_, 0, v___y_3956_);
lean_ctor_set(v___x_3962_, 1, v___x_3961_);
return v___x_3962_;
}
else
{
uint8_t v___x_3963_; uint8_t v_got_3964_; uint8_t v___x_3965_; 
v___x_3963_ = 58;
v_got_3964_ = lean_byte_array_fget(v_array_3957_, v_idx_3958_);
v___x_3965_ = lean_uint8_dec_eq(v_got_3964_, v___x_3963_);
if (v___x_3965_ == 0)
{
lean_object* v___x_3966_; lean_object* v___x_3967_; 
lean_dec(v_idx_3958_);
lean_dec_ref(v_array_3957_);
lean_dec_ref(v___y_3955_);
v___x_3966_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3967_, 0, v___y_3956_);
lean_ctor_set(v___x_3967_, 1, v___x_3966_);
return v___x_3967_;
}
else
{
lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v_stop_3970_; uint8_t v___x_3971_; 
lean_dec_ref(v___y_3956_);
v___x_3968_ = lean_unsigned_to_nat(1u);
v___x_3969_ = lean_nat_add(v_idx_3958_, v___x_3968_);
lean_dec(v_idx_3958_);
v_stop_3970_ = lean_nat_add(v___x_3969_, v___y_3953_);
v___x_3971_ = lean_nat_dec_le(v_stop_3970_, v___x_3959_);
if (v___x_3971_ == 0)
{
v___y_3937_ = v_stop_3970_;
v___y_3938_ = v___y_3953_;
v___y_3939_ = v_array_3957_;
v___y_3940_ = v___x_3969_;
v___y_3941_ = v___y_3954_;
v___y_3942_ = v___x_3959_;
v___y_3943_ = v___y_3955_;
v___y_3944_ = v___x_3959_;
goto v___jp_3936_;
}
else
{
lean_inc(v_stop_3970_);
v___y_3937_ = v_stop_3970_;
v___y_3938_ = v___y_3953_;
v___y_3939_ = v_array_3957_;
v___y_3940_ = v___x_3969_;
v___y_3941_ = v___y_3954_;
v___y_3942_ = v___x_3959_;
v___y_3943_ = v___y_3955_;
v___y_3944_ = v_stop_3970_;
goto v___jp_3936_;
}
}
}
}
v___jp_3972_:
{
uint32_t v___x_3980_; uint8_t v___x_3981_; 
v___x_3980_ = 97;
v___x_3981_ = lean_uint32_dec_le(v___x_3980_, v___y_3974_);
if (v___x_3981_ == 0)
{
v___y_3953_ = v___y_3973_;
v___y_3954_ = v___y_3977_;
v___y_3955_ = v___y_3979_;
v___y_3956_ = v___y_3976_;
v_array_3957_ = v___y_3975_;
v_idx_3958_ = v___y_3978_;
goto v___jp_3952_;
}
else
{
uint32_t v___x_3982_; uint8_t v___x_3983_; 
v___x_3982_ = 122;
v___x_3983_ = lean_uint32_dec_le(v___y_3974_, v___x_3982_);
if (v___x_3983_ == 0)
{
v___y_3953_ = v___y_3973_;
v___y_3954_ = v___y_3977_;
v___y_3955_ = v___y_3979_;
v___y_3956_ = v___y_3976_;
v_array_3957_ = v___y_3975_;
v_idx_3958_ = v___y_3978_;
goto v___jp_3952_;
}
else
{
lean_dec_ref(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3975_);
v_pos_3721_ = v___y_3976_;
goto v___jp_3720_;
}
}
}
v___jp_3984_:
{
uint32_t v___x_3992_; uint8_t v___x_3993_; 
v___x_3992_ = 65;
v___x_3993_ = lean_uint32_dec_le(v___x_3992_, v___y_3986_);
if (v___x_3993_ == 0)
{
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___y_3986_;
v___y_3975_ = v___y_3987_;
v___y_3976_ = v___y_3988_;
v___y_3977_ = v___y_3989_;
v___y_3978_ = v___y_3990_;
v___y_3979_ = v___y_3991_;
goto v___jp_3972_;
}
else
{
uint32_t v___x_3994_; uint8_t v___x_3995_; 
v___x_3994_ = 90;
v___x_3995_ = lean_uint32_dec_le(v___y_3986_, v___x_3994_);
if (v___x_3995_ == 0)
{
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___y_3986_;
v___y_3975_ = v___y_3987_;
v___y_3976_ = v___y_3988_;
v___y_3977_ = v___y_3989_;
v___y_3978_ = v___y_3990_;
v___y_3979_ = v___y_3991_;
goto v___jp_3972_;
}
else
{
lean_dec_ref(v___y_3991_);
lean_dec(v___y_3990_);
lean_dec_ref(v___y_3987_);
v_pos_3721_ = v___y_3988_;
goto v___jp_3720_;
}
}
}
v___jp_3996_:
{
lean_object* v___x_4005_; lean_object* v___x_4006_; uint8_t v___x_4007_; 
lean_inc_ref(v___y_3998_);
v___x_4005_ = l_ByteArray_toByteSlice(v___y_3998_, v_lower_4003_, v_upper_4004_);
v___x_4006_ = l_ByteSlice_size(v___x_4005_);
v___x_4007_ = lean_nat_dec_eq(v___x_4006_, v___y_4002_);
lean_dec(v___x_4006_);
if (v___x_4007_ == 0)
{
v___y_3953_ = v___y_3997_;
v___y_3954_ = v___y_4000_;
v___y_3955_ = v___x_4005_;
v___y_3956_ = v___y_3999_;
v_array_3957_ = v___y_3998_;
v_idx_3958_ = v___y_4001_;
goto v___jp_3952_;
}
else
{
lean_object* v___x_4008_; uint8_t v___x_4009_; 
v___x_4008_ = lean_byte_array_size(v___y_3998_);
v___x_4009_ = lean_nat_dec_lt(v___y_4001_, v___x_4008_);
if (v___x_4009_ == 0)
{
v___y_3953_ = v___y_3997_;
v___y_3954_ = v___y_4000_;
v___y_3955_ = v___x_4005_;
v___y_3956_ = v___y_3999_;
v_array_3957_ = v___y_3998_;
v_idx_3958_ = v___y_4001_;
goto v___jp_3952_;
}
else
{
uint8_t v___x_4010_; uint32_t v___x_4011_; uint32_t v___x_4012_; uint8_t v___x_4013_; 
v___x_4010_ = lean_byte_array_fget(v___y_3998_, v___y_4001_);
v___x_4011_ = lean_uint8_to_uint32(v___x_4010_);
v___x_4012_ = 33;
v___x_4013_ = lean_uint32_dec_eq(v___x_4011_, v___x_4012_);
if (v___x_4013_ == 0)
{
uint32_t v___x_4014_; uint8_t v___x_4015_; 
v___x_4014_ = 35;
v___x_4015_ = lean_uint32_dec_eq(v___x_4011_, v___x_4014_);
if (v___x_4015_ == 0)
{
uint32_t v___x_4016_; uint8_t v___x_4017_; 
v___x_4016_ = 36;
v___x_4017_ = lean_uint32_dec_eq(v___x_4011_, v___x_4016_);
if (v___x_4017_ == 0)
{
uint32_t v___x_4018_; uint8_t v___x_4019_; 
v___x_4018_ = 37;
v___x_4019_ = lean_uint32_dec_eq(v___x_4011_, v___x_4018_);
if (v___x_4019_ == 0)
{
uint32_t v___x_4020_; uint8_t v___x_4021_; 
v___x_4020_ = 38;
v___x_4021_ = lean_uint32_dec_eq(v___x_4011_, v___x_4020_);
if (v___x_4021_ == 0)
{
uint32_t v___x_4022_; uint8_t v___x_4023_; 
v___x_4022_ = 39;
v___x_4023_ = lean_uint32_dec_eq(v___x_4011_, v___x_4022_);
if (v___x_4023_ == 0)
{
uint32_t v___x_4024_; uint8_t v___x_4025_; 
v___x_4024_ = 42;
v___x_4025_ = lean_uint32_dec_eq(v___x_4011_, v___x_4024_);
if (v___x_4025_ == 0)
{
uint32_t v___x_4026_; uint8_t v___x_4027_; 
v___x_4026_ = 43;
v___x_4027_ = lean_uint32_dec_eq(v___x_4011_, v___x_4026_);
if (v___x_4027_ == 0)
{
uint32_t v___x_4028_; uint8_t v___x_4029_; 
v___x_4028_ = 45;
v___x_4029_ = lean_uint32_dec_eq(v___x_4011_, v___x_4028_);
if (v___x_4029_ == 0)
{
uint32_t v___x_4030_; uint8_t v___x_4031_; 
v___x_4030_ = 46;
v___x_4031_ = lean_uint32_dec_eq(v___x_4011_, v___x_4030_);
if (v___x_4031_ == 0)
{
uint32_t v___x_4032_; uint8_t v___x_4033_; 
v___x_4032_ = 94;
v___x_4033_ = lean_uint32_dec_eq(v___x_4011_, v___x_4032_);
if (v___x_4033_ == 0)
{
uint32_t v___x_4034_; uint8_t v___x_4035_; 
v___x_4034_ = 95;
v___x_4035_ = lean_uint32_dec_eq(v___x_4011_, v___x_4034_);
if (v___x_4035_ == 0)
{
uint32_t v___x_4036_; uint8_t v___x_4037_; 
v___x_4036_ = 96;
v___x_4037_ = lean_uint32_dec_eq(v___x_4011_, v___x_4036_);
if (v___x_4037_ == 0)
{
uint32_t v___x_4038_; uint8_t v___x_4039_; 
v___x_4038_ = 124;
v___x_4039_ = lean_uint32_dec_eq(v___x_4011_, v___x_4038_);
if (v___x_4039_ == 0)
{
uint32_t v___x_4040_; uint8_t v___x_4041_; 
v___x_4040_ = 126;
v___x_4041_ = lean_uint32_dec_eq(v___x_4011_, v___x_4040_);
if (v___x_4041_ == 0)
{
uint32_t v___x_4042_; uint8_t v___x_4043_; 
v___x_4042_ = 48;
v___x_4043_ = lean_uint32_dec_le(v___x_4042_, v___x_4011_);
if (v___x_4043_ == 0)
{
v___y_3985_ = v___y_3997_;
v___y_3986_ = v___x_4011_;
v___y_3987_ = v___y_3998_;
v___y_3988_ = v___y_3999_;
v___y_3989_ = v___y_4000_;
v___y_3990_ = v___y_4001_;
v___y_3991_ = v___x_4005_;
goto v___jp_3984_;
}
else
{
uint32_t v___x_4044_; uint8_t v___x_4045_; 
v___x_4044_ = 57;
v___x_4045_ = lean_uint32_dec_le(v___x_4011_, v___x_4044_);
if (v___x_4045_ == 0)
{
v___y_3985_ = v___y_3997_;
v___y_3986_ = v___x_4011_;
v___y_3987_ = v___y_3998_;
v___y_3988_ = v___y_3999_;
v___y_3989_ = v___y_4000_;
v___y_3990_ = v___y_4001_;
v___y_3991_ = v___x_4005_;
goto v___jp_3984_;
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
else
{
lean_dec_ref(v___x_4005_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_3998_);
v_pos_3721_ = v___y_3999_;
goto v___jp_3720_;
}
}
}
}
v___jp_4046_:
{
uint8_t v___x_4055_; 
v___x_4055_ = lean_nat_dec_le(v___y_4052_, v___y_4047_);
if (v___x_4055_ == 0)
{
v___y_3997_ = v___y_4048_;
v___y_3998_ = v___y_4049_;
v___y_3999_ = v___y_4050_;
v___y_4000_ = v___y_4051_;
v___y_4001_ = v___y_4052_;
v___y_4002_ = v___y_4053_;
v_lower_4003_ = v___y_4054_;
v_upper_4004_ = v___y_4047_;
goto v___jp_3996_;
}
else
{
lean_dec(v___y_4047_);
lean_inc(v___y_4052_);
v___y_3997_ = v___y_4048_;
v___y_3998_ = v___y_4049_;
v___y_3999_ = v___y_4050_;
v___y_4000_ = v___y_4051_;
v___y_4001_ = v___y_4052_;
v___y_4002_ = v___y_4053_;
v_lower_4003_ = v___y_4054_;
v_upper_4004_ = v___y_4052_;
goto v___jp_3996_;
}
}
v___jp_4056_:
{
uint8_t v___x_4064_; 
v___x_4064_ = lean_nat_dec_eq(v___y_4062_, v___y_4059_);
if (v___x_4064_ == 0)
{
lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; uint8_t v___x_4068_; 
lean_dec_ref(v___y_4060_);
lean_inc(v___y_4062_);
lean_inc_ref(v___y_4058_);
v___x_4065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4065_, 0, v___y_4058_);
lean_ctor_set(v___x_4065_, 1, v___y_4062_);
v___x_4066_ = lean_unsigned_to_nat(0u);
v___x_4067_ = lean_byte_array_size(v___y_4058_);
v___x_4068_ = lean_nat_dec_le(v___y_4059_, v___x_4066_);
if (v___x_4068_ == 0)
{
v___y_4047_ = v___x_4067_;
v___y_4048_ = v___y_4057_;
v___y_4049_ = v___y_4058_;
v___y_4050_ = v___x_4065_;
v___y_4051_ = v___y_4061_;
v___y_4052_ = v___y_4062_;
v___y_4053_ = v___y_4063_;
v___y_4054_ = v___y_4059_;
goto v___jp_4046_;
}
else
{
lean_dec(v___y_4059_);
v___y_4047_ = v___x_4067_;
v___y_4048_ = v___y_4057_;
v___y_4049_ = v___y_4058_;
v___y_4050_ = v___x_4065_;
v___y_4051_ = v___y_4061_;
v___y_4052_ = v___y_4062_;
v___y_4053_ = v___y_4063_;
v___y_4054_ = v___x_4066_;
goto v___jp_4046_;
}
}
else
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
lean_dec(v___y_4062_);
lean_dec(v___y_4059_);
lean_dec_ref(v___y_4058_);
v___x_4069_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4070_, 0, v___y_4060_);
lean_ctor_set(v___x_4070_, 1, v___x_4069_);
return v___x_4070_;
}
}
v___jp_4071_:
{
lean_object* v___x_4080_; uint8_t v___x_4081_; 
v___x_4080_ = lean_byte_array_size(v___y_4074_);
v___x_4081_ = lean_nat_dec_le(v___x_4080_, v___y_4079_);
if (v___x_4081_ == 0)
{
lean_dec(v___y_4073_);
v___y_4057_ = v___y_4072_;
v___y_4058_ = v___y_4074_;
v___y_4059_ = v___y_4075_;
v___y_4060_ = v___y_4077_;
v___y_4061_ = v___y_4076_;
v___y_4062_ = v___y_4079_;
v___y_4063_ = v___y_4078_;
goto v___jp_4056_;
}
else
{
uint8_t v___x_4082_; 
v___x_4082_ = lean_nat_dec_lt(v___y_4079_, v___y_4073_);
lean_dec(v___y_4073_);
if (v___x_4082_ == 0)
{
v___y_4057_ = v___y_4072_;
v___y_4058_ = v___y_4074_;
v___y_4059_ = v___y_4075_;
v___y_4060_ = v___y_4077_;
v___y_4061_ = v___y_4076_;
v___y_4062_ = v___y_4079_;
v___y_4063_ = v___y_4078_;
goto v___jp_4056_;
}
else
{
lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; 
lean_dec_ref(v___y_4077_);
lean_dec(v___y_4075_);
v___x_4083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4083_, 0, v___y_4074_);
lean_ctor_set(v___x_4083_, 1, v___y_4079_);
v___x_4084_ = lean_box(0);
v___x_4085_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4085_, 0, v___x_4083_);
lean_ctor_set(v___x_4085_, 1, v___x_4084_);
return v___x_4085_;
}
}
}
v___jp_4086_:
{
uint8_t v___x_4095_; 
v___x_4095_ = lean_nat_dec_le(v___y_4090_, v___y_4094_);
if (v___x_4095_ == 0)
{
lean_dec(v___y_4094_);
lean_inc(v___y_4090_);
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___y_4089_;
v___y_4075_ = v___y_4090_;
v___y_4076_ = v___y_4092_;
v___y_4077_ = v___y_4091_;
v___y_4078_ = v___y_4093_;
v___y_4079_ = v___y_4090_;
goto v___jp_4071_;
}
else
{
lean_object* v___x_4096_; uint8_t v___x_4097_; 
v___x_4096_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4097_ = lean_nat_dec_lt(v___y_4094_, v___x_4096_);
if (v___x_4097_ == 0)
{
lean_dec(v___y_4094_);
lean_inc(v___y_4090_);
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___y_4089_;
v___y_4075_ = v___y_4090_;
v___y_4076_ = v___y_4092_;
v___y_4077_ = v___y_4091_;
v___y_4078_ = v___y_4093_;
v___y_4079_ = v___y_4090_;
goto v___jp_4071_;
}
else
{
size_t v___x_4098_; size_t v___x_4099_; size_t v___x_4100_; lean_object* v___x_4101_; 
v___x_4098_ = lean_usize_of_nat(v___y_4090_);
v___x_4099_ = lean_usize_of_nat(v___y_4094_);
lean_dec(v___y_4094_);
v___x_4100_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4089_, v___x_4098_, v___x_4099_);
v___x_4101_ = lean_usize_to_nat(v___x_4100_);
v___y_4072_ = v___y_4087_;
v___y_4073_ = v___y_4088_;
v___y_4074_ = v___y_4089_;
v___y_4075_ = v___y_4090_;
v___y_4076_ = v___y_4092_;
v___y_4077_ = v___y_4091_;
v___y_4078_ = v___y_4093_;
v___y_4079_ = v___x_4101_;
goto v___jp_4071_;
}
}
}
v___jp_4102_:
{
lean_object* v_maxHeaderNameLength_4104_; lean_object* v_maxHeaderValueLength_4105_; lean_object* v_maxSpaceSequence_4106_; lean_object* v_array_4107_; lean_object* v_idx_4108_; lean_object* v_stop_4109_; lean_object* v___x_4110_; uint8_t v___x_4111_; 
v_maxHeaderNameLength_4104_ = lean_ctor_get(v_limits_3718_, 8);
v_maxHeaderValueLength_4105_ = lean_ctor_get(v_limits_3718_, 9);
v_maxSpaceSequence_4106_ = lean_ctor_get(v_limits_3718_, 10);
v_array_4107_ = lean_ctor_get(v_pos_4103_, 0);
lean_inc_ref(v_array_4107_);
v_idx_4108_ = lean_ctor_get(v_pos_4103_, 1);
lean_inc(v_idx_4108_);
v_stop_4109_ = lean_nat_add(v_idx_4108_, v_maxHeaderNameLength_4104_);
v___x_4110_ = lean_byte_array_size(v_array_4107_);
v___x_4111_ = lean_nat_dec_le(v_stop_4109_, v___x_4110_);
if (v___x_4111_ == 0)
{
v___y_4087_ = v_maxSpaceSequence_4106_;
v___y_4088_ = v_stop_4109_;
v___y_4089_ = v_array_4107_;
v___y_4090_ = v_idx_4108_;
v___y_4091_ = v_pos_4103_;
v___y_4092_ = v_maxHeaderValueLength_4105_;
v___y_4093_ = v_maxHeaderNameLength_4104_;
v___y_4094_ = v___x_4110_;
goto v___jp_4086_;
}
else
{
lean_inc(v_stop_4109_);
v___y_4087_ = v_maxSpaceSequence_4106_;
v___y_4088_ = v_stop_4109_;
v___y_4089_ = v_array_4107_;
v___y_4090_ = v_idx_4108_;
v___y_4091_ = v_pos_4103_;
v___y_4092_ = v_maxHeaderValueLength_4105_;
v___y_4093_ = v_maxHeaderNameLength_4104_;
v___y_4094_ = v_stop_4109_;
goto v___jp_4086_;
}
}
v___jp_4112_:
{
lean_object* v___x_4114_; lean_object* v___x_4115_; 
v___x_4114_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4115_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4114_, v_pos_4113_);
if (lean_obj_tag(v___x_4115_) == 0)
{
lean_object* v_pos_4116_; lean_object* v___x_4118_; uint8_t v_isShared_4119_; uint8_t v_isSharedCheck_4124_; 
v_pos_4116_ = lean_ctor_get(v___x_4115_, 0);
v_isSharedCheck_4124_ = !lean_is_exclusive(v___x_4115_);
if (v_isSharedCheck_4124_ == 0)
{
lean_object* v_unused_4125_; 
v_unused_4125_ = lean_ctor_get(v___x_4115_, 1);
lean_dec(v_unused_4125_);
v___x_4118_ = v___x_4115_;
v_isShared_4119_ = v_isSharedCheck_4124_;
goto v_resetjp_4117_;
}
else
{
lean_inc(v_pos_4116_);
lean_dec(v___x_4115_);
v___x_4118_ = lean_box(0);
v_isShared_4119_ = v_isSharedCheck_4124_;
goto v_resetjp_4117_;
}
v_resetjp_4117_:
{
lean_object* v___x_4120_; lean_object* v___x_4122_; 
v___x_4120_ = lean_box(0);
if (v_isShared_4119_ == 0)
{
lean_ctor_set(v___x_4118_, 1, v___x_4120_);
v___x_4122_ = v___x_4118_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_pos_4116_);
lean_ctor_set(v_reuseFailAlloc_4123_, 1, v___x_4120_);
v___x_4122_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
return v___x_4122_;
}
}
}
else
{
lean_object* v_pos_4126_; lean_object* v_err_4127_; lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4134_; 
v_pos_4126_ = lean_ctor_get(v___x_4115_, 0);
v_err_4127_ = lean_ctor_get(v___x_4115_, 1);
v_isSharedCheck_4134_ = !lean_is_exclusive(v___x_4115_);
if (v_isSharedCheck_4134_ == 0)
{
v___x_4129_ = v___x_4115_;
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
else
{
lean_inc(v_err_4127_);
lean_inc(v_pos_4126_);
lean_dec(v___x_4115_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4134_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v___x_4132_; 
if (v_isShared_4130_ == 0)
{
v___x_4132_ = v___x_4129_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4133_; 
v_reuseFailAlloc_4133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4133_, 0, v_pos_4126_);
lean_ctor_set(v_reuseFailAlloc_4133_, 1, v_err_4127_);
v___x_4132_ = v_reuseFailAlloc_4133_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
return v___x_4132_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object* v_limits_4144_, lean_object* v_a_4145_){
_start:
{
lean_object* v_res_4146_; 
v_res_4146_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_4144_, v_a_4145_);
lean_dec_ref(v_limits_4144_);
return v_res_4146_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object* v_a_4147_, size_t v_i_4148_, size_t v_stop_4149_, lean_object* v_hs_4150_){
_start:
{
size_t v___x_4151_; 
v___x_4151_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_4147_, v_i_4148_, v_stop_4149_);
return v___x_4151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object* v_a_4152_, lean_object* v_i_4153_, lean_object* v_stop_4154_, lean_object* v_hs_4155_){
_start:
{
size_t v_i_boxed_4156_; size_t v_stop_boxed_4157_; size_t v_res_4158_; lean_object* v_r_4159_; 
v_i_boxed_4156_ = lean_unbox_usize(v_i_4153_);
lean_dec(v_i_4153_);
v_stop_boxed_4157_ = lean_unbox_usize(v_stop_4154_);
lean_dec(v_stop_4154_);
v_res_4158_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(v_a_4152_, v_i_boxed_4156_, v_stop_boxed_4157_, v_hs_4155_);
lean_dec_ref(v_a_4152_);
v_r_4159_ = lean_box_usize(v_res_4158_);
return v_r_4159_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object* v_a_4160_, size_t v_i_4161_, size_t v_stop_4162_, lean_object* v_hs_4163_){
_start:
{
size_t v___x_4164_; 
v___x_4164_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_4160_, v_i_4161_, v_stop_4162_);
return v___x_4164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object* v_a_4165_, lean_object* v_i_4166_, lean_object* v_stop_4167_, lean_object* v_hs_4168_){
_start:
{
size_t v_i_boxed_4169_; size_t v_stop_boxed_4170_; size_t v_res_4171_; lean_object* v_r_4172_; 
v_i_boxed_4169_ = lean_unbox_usize(v_i_4166_);
lean_dec(v_i_4166_);
v_stop_boxed_4170_ = lean_unbox_usize(v_stop_4167_);
lean_dec(v_stop_4167_);
v_res_4171_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(v_a_4165_, v_i_boxed_4169_, v_stop_boxed_4170_, v_hs_4168_);
lean_dec_ref(v_a_4165_);
v_r_4172_ = lean_box_usize(v_res_4171_);
return v_r_4172_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object* v_a_4173_, lean_object* v_start_4174_, lean_object* v_lower_4175_, lean_object* v_i_4176_){
_start:
{
uint8_t v___y_4178_; lean_object* v___x_4184_; uint8_t v___x_4185_; 
v___x_4184_ = lean_string_utf8_byte_size(v_lower_4175_);
v___x_4185_ = lean_nat_dec_lt(v_i_4176_, v___x_4184_);
if (v___x_4185_ == 0)
{
uint8_t v___x_4186_; 
lean_dec(v_i_4176_);
v___x_4186_ = 1;
return v___x_4186_;
}
else
{
lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v___x_4187_ = lean_nat_add(v_start_4174_, v_i_4176_);
v___x_4188_ = lean_byte_array_size(v_a_4173_);
v___x_4189_ = lean_nat_dec_lt(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
lean_dec(v___x_4187_);
lean_dec(v_i_4176_);
return v___x_4189_;
}
else
{
uint8_t v_b_4190_; uint8_t v___x_4191_; uint8_t v___x_4192_; 
v_b_4190_ = lean_byte_array_fget(v_a_4173_, v___x_4187_);
lean_dec(v___x_4187_);
v___x_4191_ = 65;
v___x_4192_ = lean_uint8_dec_le(v___x_4191_, v_b_4190_);
if (v___x_4192_ == 0)
{
v___y_4178_ = v_b_4190_;
goto v___jp_4177_;
}
else
{
uint8_t v___x_4193_; uint8_t v___x_4194_; 
v___x_4193_ = 90;
v___x_4194_ = lean_uint8_dec_le(v_b_4190_, v___x_4193_);
if (v___x_4194_ == 0)
{
v___y_4178_ = v_b_4190_;
goto v___jp_4177_;
}
else
{
uint8_t v___x_4195_; uint8_t v___x_4196_; 
v___x_4195_ = 32;
v___x_4196_ = lean_uint8_add(v_b_4190_, v___x_4195_);
v___y_4178_ = v___x_4196_;
goto v___jp_4177_;
}
}
}
}
v___jp_4177_:
{
uint8_t v___x_4179_; uint8_t v___x_4180_; 
lean_inc(v_i_4176_);
v___x_4179_ = lean_string_get_byte_fast(v_lower_4175_, v_i_4176_);
v___x_4180_ = lean_uint8_dec_eq(v___y_4178_, v___x_4179_);
if (v___x_4180_ == 0)
{
lean_dec(v_i_4176_);
return v___x_4180_;
}
else
{
lean_object* v___x_4181_; lean_object* v___x_4182_; 
v___x_4181_ = lean_unsigned_to_nat(1u);
v___x_4182_ = lean_nat_add(v_i_4176_, v___x_4181_);
lean_dec(v_i_4176_);
v_i_4176_ = v___x_4182_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object* v_a_4197_, lean_object* v_start_4198_, lean_object* v_lower_4199_, lean_object* v_i_4200_){
_start:
{
uint8_t v_res_4201_; lean_object* v_r_4202_; 
v_res_4201_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4197_, v_start_4198_, v_lower_4199_, v_i_4200_);
lean_dec_ref(v_lower_4199_);
lean_dec(v_start_4198_);
lean_dec_ref(v_a_4197_);
v_r_4202_ = lean_box(v_res_4201_);
return v_r_4202_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object* v_a_4245_, lean_object* v_start_4246_, lean_object* v_name_4247_){
_start:
{
lean_object* v___x_4248_; uint8_t v___x_4249_; 
v___x_4248_ = lean_unsigned_to_nat(0u);
v___x_4249_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4245_, v_start_4246_, v_name_4247_, v___x_4248_);
return v___x_4249_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object* v_a_4250_, lean_object* v_start_4251_, lean_object* v_name_4252_){
_start:
{
uint8_t v_res_4253_; lean_object* v_r_4254_; 
v_res_4253_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4250_, v_start_4251_, v_name_4252_);
lean_dec_ref(v_name_4252_);
lean_dec(v_start_4251_);
lean_dec_ref(v_a_4250_);
v_r_4254_ = lean_box(v_res_4253_);
return v_r_4254_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2(void){
_start:
{
lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___x_4259_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4259_);
return v___x_4260_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3(void){
_start:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; 
v___x_4261_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4262_, 0, v___x_4261_);
return v___x_4262_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4(void){
_start:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4263_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4264_, 0, v___x_4263_);
return v___x_4264_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5(void){
_start:
{
lean_object* v___x_4265_; lean_object* v___x_4266_; 
v___x_4265_ = l_Std_Http_Header_Name_contentLocation;
v___x_4266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4266_, 0, v___x_4265_);
return v___x_4266_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6(void){
_start:
{
lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4267_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4268_, 0, v___x_4267_);
return v___x_4268_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4269_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4270_, 0, v___x_4269_);
return v___x_4270_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15(void){
_start:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; 
v___x_4285_ = l_Std_Http_Header_Name_contentLength;
v___x_4286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4285_);
return v___x_4286_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18(void){
_start:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4291_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
return v___x_4292_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19(void){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = l_Std_Http_Header_Name_lastModified;
v___x_4294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4294_, 0, v___x_4293_);
return v___x_4294_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20(void){
_start:
{
lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4295_ = l_Std_Http_Header_Name_authorization;
v___x_4296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4296_, 0, v___x_4295_);
return v___x_4296_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21(void){
_start:
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4297_ = l_Std_Http_Header_Name_contentType;
v___x_4298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22(void){
_start:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; 
v___x_4299_ = l_Std_Http_Header_Name_keepAlive;
v___x_4300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4299_);
return v___x_4300_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23(void){
_start:
{
lean_object* v___x_4301_; lean_object* v___x_4302_; 
v___x_4301_ = l_Std_Http_Header_Name_setCookie;
v___x_4302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
return v___x_4302_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24(void){
_start:
{
lean_object* v___x_4303_; lean_object* v___x_4304_; 
v___x_4303_ = l_Std_Http_Header_Name_connection;
v___x_4304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4304_, 0, v___x_4303_);
return v___x_4304_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25(void){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = l_Std_Http_Header_Name_userAgent;
v___x_4306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4306_, 0, v___x_4305_);
return v___x_4306_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27(void){
_start:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = l_Std_Http_Header_Name_location;
v___x_4310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4310_, 0, v___x_4309_);
return v___x_4310_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31(void){
_start:
{
lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4317_ = l_Std_Http_Header_Name_referer;
v___x_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
return v___x_4318_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33(void){
_start:
{
lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4321_ = l_Std_Http_Header_Name_expect;
v___x_4322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
return v___x_4322_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34(void){
_start:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; 
v___x_4323_ = l_Std_Http_Header_Name_server;
v___x_4324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4324_, 0, v___x_4323_);
return v___x_4324_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35(void){
_start:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4325_ = l_Std_Http_Header_Name_origin;
v___x_4326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4326_, 0, v___x_4325_);
return v___x_4326_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36(void){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4327_ = l_Std_Http_Header_Name_cookie;
v___x_4328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4327_);
return v___x_4328_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37(void){
_start:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4329_ = l_Std_Http_Header_Name_accept;
v___x_4330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
return v___x_4330_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41(void){
_start:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4337_ = l_Std_Http_Header_Name_date;
v___x_4338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4338_, 0, v___x_4337_);
return v___x_4338_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42(void){
_start:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; 
v___x_4339_ = l_Std_Http_Header_Name_host;
v___x_4340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4340_, 0, v___x_4339_);
return v___x_4340_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object* v_a_4345_, lean_object* v_start_4346_, lean_object* v_n_4347_){
_start:
{
lean_object* v___x_4348_; uint8_t v___x_4349_; 
v___x_4348_ = lean_unsigned_to_nat(2u);
v___x_4349_ = lean_nat_dec_eq(v_n_4347_, v___x_4348_);
if (v___x_4349_ == 0)
{
lean_object* v___x_4350_; uint8_t v___x_4351_; 
v___x_4350_ = lean_unsigned_to_nat(3u);
v___x_4351_ = lean_nat_dec_eq(v_n_4347_, v___x_4350_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4352_; uint8_t v___x_4353_; 
v___x_4352_ = lean_unsigned_to_nat(4u);
v___x_4353_ = lean_nat_dec_eq(v_n_4347_, v___x_4352_);
if (v___x_4353_ == 0)
{
lean_object* v___x_4354_; uint8_t v___x_4355_; 
v___x_4354_ = lean_unsigned_to_nat(5u);
v___x_4355_ = lean_nat_dec_eq(v_n_4347_, v___x_4354_);
if (v___x_4355_ == 0)
{
lean_object* v___x_4356_; uint8_t v___x_4357_; 
v___x_4356_ = lean_unsigned_to_nat(6u);
v___x_4357_ = lean_nat_dec_eq(v_n_4347_, v___x_4356_);
if (v___x_4357_ == 0)
{
lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4358_ = lean_unsigned_to_nat(7u);
v___x_4359_ = lean_nat_dec_eq(v_n_4347_, v___x_4358_);
if (v___x_4359_ == 0)
{
lean_object* v___x_4360_; uint8_t v___x_4361_; 
v___x_4360_ = lean_unsigned_to_nat(8u);
v___x_4361_ = lean_nat_dec_eq(v_n_4347_, v___x_4360_);
if (v___x_4361_ == 0)
{
lean_object* v___x_4362_; uint8_t v___x_4363_; 
v___x_4362_ = lean_unsigned_to_nat(10u);
v___x_4363_ = lean_nat_dec_eq(v_n_4347_, v___x_4362_);
if (v___x_4363_ == 0)
{
lean_object* v___x_4364_; uint8_t v___x_4365_; 
v___x_4364_ = lean_unsigned_to_nat(12u);
v___x_4365_ = lean_nat_dec_eq(v_n_4347_, v___x_4364_);
if (v___x_4365_ == 0)
{
lean_object* v___x_4366_; uint8_t v___x_4367_; 
v___x_4366_ = lean_unsigned_to_nat(13u);
v___x_4367_ = lean_nat_dec_eq(v_n_4347_, v___x_4366_);
if (v___x_4367_ == 0)
{
lean_object* v___x_4368_; uint8_t v___x_4369_; 
v___x_4368_ = lean_unsigned_to_nat(14u);
v___x_4369_ = lean_nat_dec_eq(v_n_4347_, v___x_4368_);
if (v___x_4369_ == 0)
{
lean_object* v___x_4370_; uint8_t v___x_4371_; 
v___x_4370_ = lean_unsigned_to_nat(15u);
v___x_4371_ = lean_nat_dec_eq(v_n_4347_, v___x_4370_);
if (v___x_4371_ == 0)
{
lean_object* v___x_4372_; uint8_t v___x_4373_; 
v___x_4372_ = lean_unsigned_to_nat(16u);
v___x_4373_ = lean_nat_dec_eq(v_n_4347_, v___x_4372_);
if (v___x_4373_ == 0)
{
lean_object* v___x_4374_; uint8_t v___x_4375_; 
v___x_4374_ = lean_unsigned_to_nat(17u);
v___x_4375_ = lean_nat_dec_eq(v_n_4347_, v___x_4374_);
if (v___x_4375_ == 0)
{
lean_object* v___x_4376_; uint8_t v___x_4377_; 
v___x_4376_ = lean_unsigned_to_nat(19u);
v___x_4377_ = lean_nat_dec_eq(v_n_4347_, v___x_4376_);
if (v___x_4377_ == 0)
{
lean_object* v___x_4378_; uint8_t v___x_4379_; 
v___x_4378_ = lean_unsigned_to_nat(25u);
v___x_4379_ = lean_nat_dec_eq(v_n_4347_, v___x_4378_);
if (v___x_4379_ == 0)
{
lean_object* v___x_4380_; 
v___x_4380_ = lean_box(0);
return v___x_4380_;
}
else
{
lean_object* v___x_4381_; uint8_t v___x_4382_; 
v___x_4381_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0));
v___x_4382_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4381_);
if (v___x_4382_ == 0)
{
lean_object* v___x_4383_; 
v___x_4383_ = lean_box(0);
return v___x_4383_;
}
else
{
lean_object* v___x_4384_; 
v___x_4384_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0));
return v___x_4384_;
}
}
}
else
{
lean_object* v___x_4385_; uint8_t v___x_4386_; 
v___x_4385_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4386_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4385_);
if (v___x_4386_ == 0)
{
lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4387_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0));
v___x_4388_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; 
v___x_4389_ = lean_box(0);
return v___x_4389_;
}
else
{
lean_object* v___x_4390_; 
v___x_4390_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1));
return v___x_4390_;
}
}
else
{
lean_object* v___x_4391_; 
v___x_4391_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2);
return v___x_4391_;
}
}
}
else
{
lean_object* v___x_4392_; uint8_t v___x_4393_; 
v___x_4392_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4393_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4392_);
if (v___x_4393_ == 0)
{
lean_object* v___x_4394_; uint8_t v___x_4395_; 
v___x_4394_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4395_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4394_);
if (v___x_4395_ == 0)
{
lean_object* v___x_4396_; 
v___x_4396_ = lean_box(0);
return v___x_4396_;
}
else
{
lean_object* v___x_4397_; 
v___x_4397_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3);
return v___x_4397_;
}
}
else
{
lean_object* v___x_4398_; 
v___x_4398_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4);
return v___x_4398_;
}
}
}
else
{
lean_object* v___x_4399_; uint8_t v___x_4400_; 
v___x_4399_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4400_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4399_);
if (v___x_4400_ == 0)
{
lean_object* v___x_4401_; uint8_t v___x_4402_; 
v___x_4401_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4402_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; uint8_t v___x_4404_; 
v___x_4403_ = l_Std_Http_Header_Name_contentLocation;
v___x_4404_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4403_);
if (v___x_4404_ == 0)
{
lean_object* v___x_4405_; 
v___x_4405_ = lean_box(0);
return v___x_4405_;
}
else
{
lean_object* v___x_4406_; 
v___x_4406_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5);
return v___x_4406_;
}
}
else
{
lean_object* v___x_4407_; 
v___x_4407_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6);
return v___x_4407_;
}
}
else
{
lean_object* v___x_4408_; 
v___x_4408_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7);
return v___x_4408_;
}
}
}
else
{
lean_object* v___x_4409_; uint8_t v___x_4410_; 
v___x_4409_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0));
v___x_4410_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4409_);
if (v___x_4410_ == 0)
{
lean_object* v___x_4411_; uint8_t v___x_4412_; 
v___x_4411_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0));
v___x_4412_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4411_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; uint8_t v___x_4414_; 
v___x_4413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0));
v___x_4414_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4413_);
if (v___x_4414_ == 0)
{
lean_object* v___x_4415_; 
v___x_4415_ = lean_box(0);
return v___x_4415_;
}
else
{
lean_object* v___x_4416_; 
v___x_4416_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8));
return v___x_4416_;
}
}
else
{
lean_object* v___x_4417_; 
v___x_4417_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9));
return v___x_4417_;
}
}
else
{
lean_object* v___x_4418_; 
v___x_4418_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10));
return v___x_4418_;
}
}
}
else
{
lean_object* v___x_4419_; uint8_t v___x_4420_; 
v___x_4419_ = l_Std_Http_Header_Name_contentLength;
v___x_4420_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4419_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; uint8_t v___x_4422_; 
v___x_4421_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0));
v___x_4422_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4421_);
if (v___x_4422_ == 0)
{
lean_object* v___x_4423_; uint8_t v___x_4424_; 
v___x_4423_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0));
v___x_4424_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4423_);
if (v___x_4424_ == 0)
{
lean_object* v___x_4425_; uint8_t v___x_4426_; 
v___x_4425_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0));
v___x_4426_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4425_);
if (v___x_4426_ == 0)
{
lean_object* v___x_4427_; uint8_t v___x_4428_; 
v___x_4427_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0));
v___x_4428_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4427_);
if (v___x_4428_ == 0)
{
lean_object* v___x_4429_; 
v___x_4429_ = lean_box(0);
return v___x_4429_;
}
else
{
lean_object* v___x_4430_; 
v___x_4430_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11));
return v___x_4430_;
}
}
else
{
lean_object* v___x_4431_; 
v___x_4431_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12));
return v___x_4431_;
}
}
else
{
lean_object* v___x_4432_; 
v___x_4432_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13));
return v___x_4432_;
}
}
else
{
lean_object* v___x_4433_; 
v___x_4433_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14));
return v___x_4433_;
}
}
else
{
lean_object* v___x_4434_; 
v___x_4434_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15);
return v___x_4434_;
}
}
}
else
{
lean_object* v___x_4435_; uint8_t v___x_4436_; 
v___x_4435_ = l_Std_Http_Header_Name_authorization;
v___x_4436_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4435_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4437_ = l_Std_Http_Header_Name_lastModified;
v___x_4438_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4437_);
if (v___x_4438_ == 0)
{
lean_object* v___x_4439_; uint8_t v___x_4440_; 
v___x_4439_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4440_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4439_);
if (v___x_4440_ == 0)
{
lean_object* v___x_4441_; uint8_t v___x_4442_; 
v___x_4441_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_4442_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4441_);
if (v___x_4442_ == 0)
{
lean_object* v___x_4443_; uint8_t v___x_4444_; 
v___x_4443_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0));
v___x_4444_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; 
v___x_4445_ = lean_box(0);
return v___x_4445_;
}
else
{
lean_object* v___x_4446_; 
v___x_4446_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16));
return v___x_4446_;
}
}
else
{
lean_object* v___x_4447_; 
v___x_4447_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17));
return v___x_4447_;
}
}
else
{
lean_object* v___x_4448_; 
v___x_4448_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18);
return v___x_4448_;
}
}
else
{
lean_object* v___x_4449_; 
v___x_4449_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19);
return v___x_4449_;
}
}
else
{
lean_object* v___x_4450_; 
v___x_4450_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20);
return v___x_4450_;
}
}
}
else
{
lean_object* v___x_4451_; uint8_t v___x_4452_; 
v___x_4451_ = l_Std_Http_Header_Name_contentType;
v___x_4452_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4451_);
if (v___x_4452_ == 0)
{
lean_object* v___x_4453_; 
v___x_4453_ = lean_box(0);
return v___x_4453_;
}
else
{
lean_object* v___x_4454_; 
v___x_4454_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21);
return v___x_4454_;
}
}
}
else
{
lean_object* v___x_4455_; uint8_t v___x_4456_; 
v___x_4455_ = l_Std_Http_Header_Name_userAgent;
v___x_4456_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4455_);
if (v___x_4456_ == 0)
{
lean_object* v___x_4457_; uint8_t v___x_4458_; 
v___x_4457_ = l_Std_Http_Header_Name_connection;
v___x_4458_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4457_);
if (v___x_4458_ == 0)
{
lean_object* v___x_4459_; uint8_t v___x_4460_; 
v___x_4459_ = l_Std_Http_Header_Name_setCookie;
v___x_4460_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4459_);
if (v___x_4460_ == 0)
{
lean_object* v___x_4461_; uint8_t v___x_4462_; 
v___x_4461_ = l_Std_Http_Header_Name_keepAlive;
v___x_4462_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4461_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4463_; 
v___x_4463_ = lean_box(0);
return v___x_4463_;
}
else
{
lean_object* v___x_4464_; 
v___x_4464_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22);
return v___x_4464_;
}
}
else
{
lean_object* v___x_4465_; 
v___x_4465_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23);
return v___x_4465_;
}
}
else
{
lean_object* v___x_4466_; 
v___x_4466_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24);
return v___x_4466_;
}
}
else
{
lean_object* v___x_4467_; 
v___x_4467_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25);
return v___x_4467_;
}
}
}
else
{
lean_object* v___x_4468_; uint8_t v___x_4469_; 
v___x_4468_ = l_Std_Http_Header_Name_location;
v___x_4469_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4468_);
if (v___x_4469_ == 0)
{
lean_object* v___x_4470_; uint8_t v___x_4471_; 
v___x_4470_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0));
v___x_4471_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4470_);
if (v___x_4471_ == 0)
{
lean_object* v___x_4472_; 
v___x_4472_ = lean_box(0);
return v___x_4472_;
}
else
{
lean_object* v___x_4473_; 
v___x_4473_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26));
return v___x_4473_;
}
}
else
{
lean_object* v___x_4474_; 
v___x_4474_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27);
return v___x_4474_;
}
}
}
else
{
lean_object* v___x_4475_; uint8_t v___x_4476_; 
v___x_4475_ = l_Std_Http_Header_Name_referer;
v___x_4476_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4475_);
if (v___x_4476_ == 0)
{
lean_object* v___x_4477_; uint8_t v___x_4478_; 
v___x_4477_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_4478_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4477_);
if (v___x_4478_ == 0)
{
lean_object* v___x_4479_; uint8_t v___x_4480_; 
v___x_4479_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_4480_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4479_);
if (v___x_4480_ == 0)
{
lean_object* v___x_4481_; uint8_t v___x_4482_; 
v___x_4481_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0));
v___x_4482_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4481_);
if (v___x_4482_ == 0)
{
lean_object* v___x_4483_; 
v___x_4483_ = lean_box(0);
return v___x_4483_;
}
else
{
lean_object* v___x_4484_; 
v___x_4484_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28));
return v___x_4484_;
}
}
else
{
lean_object* v___x_4485_; 
v___x_4485_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29));
return v___x_4485_;
}
}
else
{
lean_object* v___x_4486_; 
v___x_4486_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30));
return v___x_4486_;
}
}
else
{
lean_object* v___x_4487_; 
v___x_4487_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31);
return v___x_4487_;
}
}
}
else
{
lean_object* v___x_4488_; uint8_t v___x_4489_; 
v___x_4488_ = l_Std_Http_Header_Name_accept;
v___x_4489_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4488_);
if (v___x_4489_ == 0)
{
lean_object* v___x_4490_; uint8_t v___x_4491_; 
v___x_4490_ = l_Std_Http_Header_Name_cookie;
v___x_4491_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4490_);
if (v___x_4491_ == 0)
{
lean_object* v___x_4492_; uint8_t v___x_4493_; 
v___x_4492_ = l_Std_Http_Header_Name_origin;
v___x_4493_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4492_);
if (v___x_4493_ == 0)
{
lean_object* v___x_4494_; uint8_t v___x_4495_; 
v___x_4494_ = l_Std_Http_Header_Name_server;
v___x_4495_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4494_);
if (v___x_4495_ == 0)
{
lean_object* v___x_4496_; uint8_t v___x_4497_; 
v___x_4496_ = l_Std_Http_Header_Name_expect;
v___x_4497_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4496_);
if (v___x_4497_ == 0)
{
lean_object* v___x_4498_; uint8_t v___x_4499_; 
v___x_4498_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0));
v___x_4499_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4498_);
if (v___x_4499_ == 0)
{
lean_object* v___x_4500_; 
v___x_4500_ = lean_box(0);
return v___x_4500_;
}
else
{
lean_object* v___x_4501_; 
v___x_4501_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32));
return v___x_4501_;
}
}
else
{
lean_object* v___x_4502_; 
v___x_4502_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33);
return v___x_4502_;
}
}
else
{
lean_object* v___x_4503_; 
v___x_4503_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34);
return v___x_4503_;
}
}
else
{
lean_object* v___x_4504_; 
v___x_4504_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35);
return v___x_4504_;
}
}
else
{
lean_object* v___x_4505_; 
v___x_4505_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36);
return v___x_4505_;
}
}
else
{
lean_object* v___x_4506_; 
v___x_4506_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37);
return v___x_4506_;
}
}
}
else
{
lean_object* v___x_4507_; uint8_t v___x_4508_; 
v___x_4507_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0));
v___x_4508_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4507_);
if (v___x_4508_ == 0)
{
lean_object* v___x_4509_; 
v___x_4509_ = lean_box(0);
return v___x_4509_;
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38));
return v___x_4510_;
}
}
}
else
{
lean_object* v___x_4511_; uint8_t v___x_4512_; 
v___x_4511_ = l_Std_Http_Header_Name_host;
v___x_4512_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4511_);
if (v___x_4512_ == 0)
{
lean_object* v___x_4513_; uint8_t v___x_4514_; 
v___x_4513_ = l_Std_Http_Header_Name_date;
v___x_4514_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4513_);
if (v___x_4514_ == 0)
{
lean_object* v___x_4515_; uint8_t v___x_4516_; 
v___x_4515_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0));
v___x_4516_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4515_);
if (v___x_4516_ == 0)
{
lean_object* v___x_4517_; uint8_t v___x_4518_; 
v___x_4517_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0));
v___x_4518_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4517_);
if (v___x_4518_ == 0)
{
lean_object* v___x_4519_; 
v___x_4519_ = lean_box(0);
return v___x_4519_;
}
else
{
lean_object* v___x_4520_; 
v___x_4520_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39));
return v___x_4520_;
}
}
else
{
lean_object* v___x_4521_; 
v___x_4521_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40));
return v___x_4521_;
}
}
else
{
lean_object* v___x_4522_; 
v___x_4522_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41);
return v___x_4522_;
}
}
else
{
lean_object* v___x_4523_; 
v___x_4523_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42);
return v___x_4523_;
}
}
}
else
{
lean_object* v___x_4524_; uint8_t v___x_4525_; 
v___x_4524_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0));
v___x_4525_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4524_);
if (v___x_4525_ == 0)
{
lean_object* v___x_4526_; 
v___x_4526_ = lean_box(0);
return v___x_4526_;
}
else
{
lean_object* v___x_4527_; 
v___x_4527_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43));
return v___x_4527_;
}
}
}
else
{
lean_object* v___x_4528_; uint8_t v___x_4529_; 
v___x_4528_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_4529_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4345_, v_start_4346_, v___x_4528_);
if (v___x_4529_ == 0)
{
lean_object* v___x_4530_; 
v___x_4530_ = lean_box(0);
return v___x_4530_;
}
else
{
lean_object* v___x_4531_; 
v___x_4531_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44));
return v___x_4531_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object* v_a_4532_, lean_object* v_start_4533_, lean_object* v_n_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4532_, v_start_4533_, v_n_4534_);
lean_dec(v_n_4534_);
lean_dec(v_start_4533_);
lean_dec_ref(v_a_4532_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object* v_a_4536_, lean_object* v_start_4537_, lean_object* v_stop_4538_){
_start:
{
lean_object* v_n_4539_; lean_object* v___x_4540_; 
v_n_4539_ = lean_nat_sub(v_stop_4538_, v_start_4537_);
v___x_4540_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4536_, v_start_4537_, v_n_4539_);
lean_dec(v_n_4539_);
if (lean_obj_tag(v___x_4540_) == 0)
{
lean_object* v___x_4541_; lean_object* v___x_4542_; 
v___x_4541_ = l_ByteArray_extract(v_a_4536_, v_start_4537_, v_stop_4538_);
v___x_4542_ = l_Std_Http_Header_Name_ofAsciiBytes_x3f(v___x_4541_);
return v___x_4542_;
}
else
{
lean_dec(v_start_4537_);
return v___x_4540_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object* v_a_4543_, lean_object* v_start_4544_, lean_object* v_stop_4545_){
_start:
{
lean_object* v_res_4546_; 
v_res_4546_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_a_4543_, v_start_4544_, v_stop_4545_);
lean_dec(v_stop_4545_);
lean_dec_ref(v_a_4543_);
return v_res_4546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object* v_a_4549_, lean_object* v_start_4550_, lean_object* v_stop_4551_){
_start:
{
lean_object* v_stop_x27_4552_; uint8_t v___x_4553_; 
lean_inc(v_stop_4551_);
v_stop_x27_4552_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_4549_, v_start_4550_, v_stop_4551_);
v___x_4553_ = lean_nat_dec_eq(v_stop_x27_4552_, v_start_4550_);
if (v___x_4553_ == 0)
{
lean_object* v___x_4554_; lean_object* v___x_4555_; 
lean_inc(v_start_4550_);
v___x_4554_ = l_ByteArray_extract(v_a_4549_, v_start_4550_, v_stop_x27_4552_);
lean_dec(v_stop_x27_4552_);
lean_inc_ref(v___x_4554_);
v___x_4555_ = l_Std_Http_Header_Value_ofAsciiBytes_x3f(v___x_4554_);
if (lean_obj_tag(v___x_4555_) == 0)
{
uint8_t v___x_4556_; 
v___x_4556_ = lean_string_validate_utf8(v___x_4554_);
if (v___x_4556_ == 0)
{
lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; 
lean_dec_ref(v___x_4554_);
v___x_4557_ = l_ByteArray_extract(v_a_4549_, v_start_4550_, v_stop_4551_);
lean_dec(v_stop_4551_);
v___x_4558_ = lean_unsigned_to_nat(0u);
v___x_4559_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4560_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_4557_, v___x_4558_, v___x_4559_);
lean_dec_ref(v___x_4557_);
v___x_4561_ = lean_string_utf8_byte_size(v___x_4560_);
lean_inc_ref(v___x_4560_);
v___x_4562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4562_, 0, v___x_4560_);
lean_ctor_set(v___x_4562_, 1, v___x_4558_);
lean_ctor_set(v___x_4562_, 2, v___x_4561_);
v___x_4563_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_4562_, v___x_4561_);
lean_dec_ref_known(v___x_4562_, 3);
v___x_4564_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4564_, 0, v___x_4560_);
lean_ctor_set(v___x_4564_, 1, v___x_4558_);
lean_ctor_set(v___x_4564_, 2, v___x_4563_);
v___x_4565_ = l_String_Slice_toString(v___x_4564_);
lean_dec_ref_known(v___x_4564_, 3);
v___x_4566_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4565_);
return v___x_4566_;
}
else
{
lean_object* v___x_4567_; lean_object* v___x_4568_; 
lean_dec(v_stop_4551_);
lean_dec(v_start_4550_);
v___x_4567_ = lean_string_from_utf8_unchecked(v___x_4554_);
v___x_4568_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4567_);
return v___x_4568_;
}
}
else
{
lean_dec_ref(v___x_4554_);
lean_dec(v_stop_4551_);
lean_dec(v_start_4550_);
return v___x_4555_;
}
}
else
{
lean_object* v___x_4569_; 
lean_dec(v_stop_x27_4552_);
lean_dec(v_stop_4551_);
lean_dec(v_start_4550_);
v___x_4569_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0));
return v___x_4569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object* v_a_4570_, lean_object* v_start_4571_, lean_object* v_stop_4572_){
_start:
{
lean_object* v_res_4573_; 
v_res_4573_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_a_4570_, v_start_4571_, v_stop_4572_);
lean_dec_ref(v_a_4570_);
return v_res_4573_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object* v_limits_4574_, lean_object* v_a_4575_){
_start:
{
lean_object* v_pos_4577_; lean_object* v_pos_4581_; lean_object* v_pos_4585_; lean_object* v___y_4589_; lean_object* v___y_4593_; lean_object* v___y_4594_; lean_object* v_pos_4595_; lean_object* v___y_4646_; lean_object* v___y_4647_; lean_object* v___y_4648_; lean_object* v___y_4649_; lean_object* v___y_4660_; lean_object* v___y_4661_; lean_object* v___y_4662_; lean_object* v___y_4663_; lean_object* v___y_4664_; lean_object* v___y_4672_; lean_object* v___y_4673_; lean_object* v___y_4674_; lean_object* v___y_4675_; lean_object* v___y_4676_; lean_object* v___y_4677_; lean_object* v___y_4686_; lean_object* v___y_4687_; lean_object* v___y_4688_; lean_object* v___y_4689_; lean_object* v_lower_4690_; lean_object* v_upper_4691_; lean_object* v___y_4697_; lean_object* v___y_4698_; lean_object* v___y_4699_; lean_object* v___y_4700_; lean_object* v___y_4701_; lean_object* v___y_4702_; lean_object* v___y_4705_; lean_object* v___y_4706_; lean_object* v___y_4707_; lean_object* v___y_4708_; lean_object* v___y_4709_; lean_object* v___y_4714_; lean_object* v___y_4715_; lean_object* v___y_4716_; lean_object* v___y_4717_; lean_object* v___y_4718_; lean_object* v___y_4719_; lean_object* v___y_4727_; lean_object* v___y_4728_; lean_object* v___y_4729_; lean_object* v___y_4730_; lean_object* v___y_4731_; lean_object* v___y_4732_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v_array_4744_; lean_object* v_idx_4745_; lean_object* v___y_4750_; lean_object* v___y_4751_; lean_object* v___y_4752_; lean_object* v___y_4753_; lean_object* v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4765_; lean_object* v___y_4766_; lean_object* v___y_4767_; lean_object* v___y_4768_; lean_object* v___y_4769_; lean_object* v___y_4770_; lean_object* v___y_4771_; lean_object* v___y_4778_; lean_object* v___y_4779_; lean_object* v___y_4780_; lean_object* v___y_4781_; lean_object* v___y_4782_; lean_object* v___y_4783_; lean_object* v___y_4784_; lean_object* v___y_4785_; lean_object* v___y_4794_; lean_object* v___y_4795_; lean_object* v___y_4796_; lean_object* v___y_4797_; lean_object* v_array_4798_; lean_object* v_idx_4799_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; lean_object* v___y_4818_; uint32_t v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4826_; lean_object* v___y_4827_; lean_object* v___y_4828_; lean_object* v___y_4829_; lean_object* v___y_4830_; uint32_t v___y_4831_; lean_object* v___y_4832_; lean_object* v___y_4838_; lean_object* v___y_4839_; lean_object* v___y_4840_; lean_object* v___y_4841_; lean_object* v___y_4842_; lean_object* v___y_4843_; lean_object* v_lower_4844_; lean_object* v_upper_4845_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4894_; lean_object* v___y_4895_; lean_object* v___y_4898_; lean_object* v___y_4899_; lean_object* v___y_4900_; lean_object* v___y_4901_; lean_object* v___y_4902_; lean_object* v___y_4903_; lean_object* v___y_4904_; lean_object* v___y_4913_; lean_object* v___y_4914_; lean_object* v___y_4915_; lean_object* v___y_4916_; lean_object* v___y_4917_; lean_object* v___y_4918_; lean_object* v___y_4919_; lean_object* v___y_4920_; lean_object* v___y_4928_; lean_object* v___y_4929_; lean_object* v___y_4930_; lean_object* v___y_4931_; lean_object* v___y_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v_pos_4944_; lean_object* v_pos_4954_; lean_object* v_array_4976_; lean_object* v_idx_4977_; lean_object* v___x_4978_; uint8_t v___x_4979_; 
v_array_4976_ = lean_ctor_get(v_a_4575_, 0);
v_idx_4977_ = lean_ctor_get(v_a_4575_, 1);
v___x_4978_ = lean_byte_array_size(v_array_4976_);
v___x_4979_ = lean_nat_dec_lt(v_idx_4977_, v___x_4978_);
if (v___x_4979_ == 0)
{
v_pos_4944_ = v_a_4575_;
goto v___jp_4943_;
}
else
{
uint8_t v___x_4980_; uint8_t v___x_4981_; uint8_t v___x_4982_; 
v___x_4980_ = lean_byte_array_fget(v_array_4976_, v_idx_4977_);
v___x_4981_ = 13;
v___x_4982_ = lean_uint8_dec_eq(v___x_4980_, v___x_4981_);
if (v___x_4982_ == 0)
{
uint8_t v___x_4983_; uint8_t v___x_4984_; 
v___x_4983_ = 10;
v___x_4984_ = lean_uint8_dec_eq(v___x_4980_, v___x_4983_);
if (v___x_4984_ == 0)
{
v_pos_4944_ = v_a_4575_;
goto v___jp_4943_;
}
else
{
v_pos_4954_ = v_a_4575_;
goto v___jp_4953_;
}
}
else
{
v_pos_4954_ = v_a_4575_;
goto v___jp_4953_;
}
}
v___jp_4576_:
{
lean_object* v___x_4578_; lean_object* v___x_4579_; 
v___x_4578_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_4579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4579_, 0, v_pos_4577_);
lean_ctor_set(v___x_4579_, 1, v___x_4578_);
return v___x_4579_;
}
v___jp_4580_:
{
lean_object* v___x_4582_; lean_object* v___x_4583_; 
v___x_4582_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4583_, 0, v_pos_4581_);
lean_ctor_set(v___x_4583_, 1, v___x_4582_);
return v___x_4583_;
}
v___jp_4584_:
{
lean_object* v___x_4586_; lean_object* v___x_4587_; 
v___x_4586_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_4587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4587_, 0, v_pos_4585_);
lean_ctor_set(v___x_4587_, 1, v___x_4586_);
return v___x_4587_;
}
v___jp_4588_:
{
lean_object* v___x_4590_; lean_object* v___x_4591_; 
v___x_4590_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
v___x_4591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4591_, 0, v___y_4589_);
lean_ctor_set(v___x_4591_, 1, v___x_4590_);
return v___x_4591_;
}
v___jp_4592_:
{
lean_object* v___x_4596_; lean_object* v___x_4597_; 
lean_inc_ref(v___y_4594_);
v___x_4596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4596_, 0, v___y_4594_);
v___x_4597_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4574_, v___x_4596_, v_pos_4595_);
lean_dec_ref_known(v___x_4596_, 1);
if (lean_obj_tag(v___x_4597_) == 0)
{
lean_object* v_pos_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v_pos_4598_ = lean_ctor_get(v___x_4597_, 0);
lean_inc(v_pos_4598_);
lean_dec_ref_known(v___x_4597_, 2);
v___x_4599_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4600_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4599_, v_pos_4598_);
if (lean_obj_tag(v___x_4600_) == 0)
{
lean_object* v_pos_4601_; lean_object* v___x_4603_; uint8_t v_isShared_4604_; uint8_t v_isSharedCheck_4625_; 
v_pos_4601_ = lean_ctor_get(v___x_4600_, 0);
v_isSharedCheck_4625_ = !lean_is_exclusive(v___x_4600_);
if (v_isSharedCheck_4625_ == 0)
{
lean_object* v_unused_4626_; 
v_unused_4626_ = lean_ctor_get(v___x_4600_, 1);
lean_dec(v_unused_4626_);
v___x_4603_ = v___x_4600_;
v_isShared_4604_ = v_isSharedCheck_4625_;
goto v_resetjp_4602_;
}
else
{
lean_inc(v_pos_4601_);
lean_dec(v___x_4600_);
v___x_4603_ = lean_box(0);
v_isShared_4604_ = v_isSharedCheck_4625_;
goto v_resetjp_4602_;
}
v_resetjp_4602_:
{
lean_object* v_byteArray_4605_; lean_object* v_start_4606_; lean_object* v_stop_4607_; lean_object* v___x_4608_; 
v_byteArray_4605_ = lean_ctor_get(v___y_4593_, 0);
lean_inc_ref(v_byteArray_4605_);
v_start_4606_ = lean_ctor_get(v___y_4593_, 1);
lean_inc(v_start_4606_);
v_stop_4607_ = lean_ctor_get(v___y_4593_, 2);
lean_inc(v_stop_4607_);
lean_dec_ref(v___y_4593_);
v___x_4608_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_byteArray_4605_, v_start_4606_, v_stop_4607_);
lean_dec(v_stop_4607_);
if (lean_obj_tag(v___x_4608_) == 0)
{
lean_dec_ref(v_byteArray_4605_);
lean_del_object(v___x_4603_);
lean_dec_ref(v___y_4594_);
v___y_4589_ = v_pos_4601_;
goto v___jp_4588_;
}
else
{
lean_object* v_val_4609_; lean_object* v_start_4610_; lean_object* v_stop_4611_; lean_object* v___x_4612_; 
v_val_4609_ = lean_ctor_get(v___x_4608_, 0);
lean_inc(v_val_4609_);
lean_dec_ref_known(v___x_4608_, 1);
v_start_4610_ = lean_ctor_get(v___y_4594_, 1);
lean_inc(v_start_4610_);
v_stop_4611_ = lean_ctor_get(v___y_4594_, 2);
lean_inc(v_stop_4611_);
lean_dec_ref(v___y_4594_);
v___x_4612_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_byteArray_4605_, v_start_4610_, v_stop_4611_);
lean_dec_ref(v_byteArray_4605_);
if (lean_obj_tag(v___x_4612_) == 0)
{
lean_dec(v_val_4609_);
lean_del_object(v___x_4603_);
v___y_4589_ = v_pos_4601_;
goto v___jp_4588_;
}
else
{
lean_object* v_val_4613_; lean_object* v___x_4615_; uint8_t v_isShared_4616_; uint8_t v_isSharedCheck_4624_; 
v_val_4613_ = lean_ctor_get(v___x_4612_, 0);
v_isSharedCheck_4624_ = !lean_is_exclusive(v___x_4612_);
if (v_isSharedCheck_4624_ == 0)
{
v___x_4615_ = v___x_4612_;
v_isShared_4616_ = v_isSharedCheck_4624_;
goto v_resetjp_4614_;
}
else
{
lean_inc(v_val_4613_);
lean_dec(v___x_4612_);
v___x_4615_ = lean_box(0);
v_isShared_4616_ = v_isSharedCheck_4624_;
goto v_resetjp_4614_;
}
v_resetjp_4614_:
{
lean_object* v___x_4617_; lean_object* v___x_4619_; 
v___x_4617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4617_, 0, v_val_4609_);
lean_ctor_set(v___x_4617_, 1, v_val_4613_);
if (v_isShared_4616_ == 0)
{
lean_ctor_set(v___x_4615_, 0, v___x_4617_);
v___x_4619_ = v___x_4615_;
goto v_reusejp_4618_;
}
else
{
lean_object* v_reuseFailAlloc_4623_; 
v_reuseFailAlloc_4623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4623_, 0, v___x_4617_);
v___x_4619_ = v_reuseFailAlloc_4623_;
goto v_reusejp_4618_;
}
v_reusejp_4618_:
{
lean_object* v___x_4621_; 
if (v_isShared_4604_ == 0)
{
lean_ctor_set(v___x_4603_, 1, v___x_4619_);
v___x_4621_ = v___x_4603_;
goto v_reusejp_4620_;
}
else
{
lean_object* v_reuseFailAlloc_4622_; 
v_reuseFailAlloc_4622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4622_, 0, v_pos_4601_);
lean_ctor_set(v_reuseFailAlloc_4622_, 1, v___x_4619_);
v___x_4621_ = v_reuseFailAlloc_4622_;
goto v_reusejp_4620_;
}
v_reusejp_4620_:
{
return v___x_4621_;
}
}
}
}
}
}
}
else
{
lean_object* v_pos_4627_; lean_object* v_err_4628_; lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_4635_; 
lean_dec_ref(v___y_4594_);
lean_dec_ref(v___y_4593_);
v_pos_4627_ = lean_ctor_get(v___x_4600_, 0);
v_err_4628_ = lean_ctor_get(v___x_4600_, 1);
v_isSharedCheck_4635_ = !lean_is_exclusive(v___x_4600_);
if (v_isSharedCheck_4635_ == 0)
{
v___x_4630_ = v___x_4600_;
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
else
{
lean_inc(v_err_4628_);
lean_inc(v_pos_4627_);
lean_dec(v___x_4600_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_4635_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
lean_object* v___x_4633_; 
if (v_isShared_4631_ == 0)
{
v___x_4633_ = v___x_4630_;
goto v_reusejp_4632_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v_pos_4627_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_err_4628_);
v___x_4633_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4632_;
}
v_reusejp_4632_:
{
return v___x_4633_;
}
}
}
}
else
{
lean_object* v_pos_4636_; lean_object* v_err_4637_; lean_object* v___x_4639_; uint8_t v_isShared_4640_; uint8_t v_isSharedCheck_4644_; 
lean_dec_ref(v___y_4594_);
lean_dec_ref(v___y_4593_);
v_pos_4636_ = lean_ctor_get(v___x_4597_, 0);
v_err_4637_ = lean_ctor_get(v___x_4597_, 1);
v_isSharedCheck_4644_ = !lean_is_exclusive(v___x_4597_);
if (v_isSharedCheck_4644_ == 0)
{
v___x_4639_ = v___x_4597_;
v_isShared_4640_ = v_isSharedCheck_4644_;
goto v_resetjp_4638_;
}
else
{
lean_inc(v_err_4637_);
lean_inc(v_pos_4636_);
lean_dec(v___x_4597_);
v___x_4639_ = lean_box(0);
v_isShared_4640_ = v_isSharedCheck_4644_;
goto v_resetjp_4638_;
}
v_resetjp_4638_:
{
lean_object* v___x_4642_; 
if (v_isShared_4640_ == 0)
{
v___x_4642_ = v___x_4639_;
goto v_reusejp_4641_;
}
else
{
lean_object* v_reuseFailAlloc_4643_; 
v_reuseFailAlloc_4643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4643_, 0, v_pos_4636_);
lean_ctor_set(v_reuseFailAlloc_4643_, 1, v_err_4637_);
v___x_4642_ = v_reuseFailAlloc_4643_;
goto v_reusejp_4641_;
}
v_reusejp_4641_:
{
return v___x_4642_;
}
}
}
}
v___jp_4645_:
{
lean_object* v___x_4650_; lean_object* v___x_4651_; uint8_t v___x_4652_; 
lean_inc(v___y_4646_);
lean_inc_ref(v___y_4647_);
v___x_4650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4650_, 0, v___y_4647_);
lean_ctor_set(v___x_4650_, 1, v___y_4646_);
v___x_4651_ = lean_byte_array_size(v___y_4647_);
v___x_4652_ = lean_nat_dec_lt(v___y_4646_, v___x_4651_);
if (v___x_4652_ == 0)
{
lean_dec_ref(v___y_4647_);
lean_dec(v___y_4646_);
v___y_4593_ = v___y_4648_;
v___y_4594_ = v___y_4649_;
v_pos_4595_ = v___x_4650_;
goto v___jp_4592_;
}
else
{
uint8_t v___x_4653_; uint32_t v___x_4654_; uint32_t v___x_4655_; uint8_t v___x_4656_; 
v___x_4653_ = lean_byte_array_fget(v___y_4647_, v___y_4646_);
lean_dec(v___y_4646_);
lean_dec_ref(v___y_4647_);
v___x_4654_ = lean_uint8_to_uint32(v___x_4653_);
v___x_4655_ = 32;
v___x_4656_ = lean_uint32_dec_eq(v___x_4654_, v___x_4655_);
if (v___x_4656_ == 0)
{
uint32_t v___x_4657_; uint8_t v___x_4658_; 
v___x_4657_ = 9;
v___x_4658_ = lean_uint32_dec_eq(v___x_4654_, v___x_4657_);
if (v___x_4658_ == 0)
{
v___y_4593_ = v___y_4648_;
v___y_4594_ = v___y_4649_;
v_pos_4595_ = v___x_4650_;
goto v___jp_4592_;
}
else
{
lean_dec_ref(v___y_4649_);
lean_dec_ref(v___y_4648_);
v_pos_4585_ = v___x_4650_;
goto v___jp_4584_;
}
}
else
{
lean_dec_ref(v___y_4649_);
lean_dec_ref(v___y_4648_);
v_pos_4585_ = v___x_4650_;
goto v___jp_4584_;
}
}
}
v___jp_4659_:
{
lean_object* v___x_4665_; uint8_t v___x_4666_; 
v___x_4665_ = lean_byte_array_size(v___y_4661_);
v___x_4666_ = lean_nat_dec_le(v___x_4665_, v___y_4664_);
if (v___x_4666_ == 0)
{
lean_dec(v___y_4660_);
v___y_4646_ = v___y_4664_;
v___y_4647_ = v___y_4661_;
v___y_4648_ = v___y_4662_;
v___y_4649_ = v___y_4663_;
goto v___jp_4645_;
}
else
{
uint8_t v___x_4667_; 
v___x_4667_ = lean_nat_dec_lt(v___y_4664_, v___y_4660_);
lean_dec(v___y_4660_);
if (v___x_4667_ == 0)
{
v___y_4646_ = v___y_4664_;
v___y_4647_ = v___y_4661_;
v___y_4648_ = v___y_4662_;
v___y_4649_ = v___y_4663_;
goto v___jp_4645_;
}
else
{
lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; 
lean_dec_ref(v___y_4663_);
lean_dec_ref(v___y_4662_);
v___x_4668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4668_, 0, v___y_4661_);
lean_ctor_set(v___x_4668_, 1, v___y_4664_);
v___x_4669_ = lean_box(0);
v___x_4670_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4670_, 0, v___x_4668_);
lean_ctor_set(v___x_4670_, 1, v___x_4669_);
return v___x_4670_;
}
}
}
v___jp_4671_:
{
uint8_t v___x_4678_; 
v___x_4678_ = lean_nat_dec_le(v___y_4672_, v___y_4677_);
if (v___x_4678_ == 0)
{
lean_dec(v___y_4677_);
v___y_4660_ = v___y_4674_;
v___y_4661_ = v___y_4673_;
v___y_4662_ = v___y_4675_;
v___y_4663_ = v___y_4676_;
v___y_4664_ = v___y_4672_;
goto v___jp_4659_;
}
else
{
lean_object* v___x_4679_; uint8_t v___x_4680_; 
v___x_4679_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4680_ = lean_nat_dec_lt(v___y_4677_, v___x_4679_);
if (v___x_4680_ == 0)
{
lean_dec(v___y_4677_);
v___y_4660_ = v___y_4674_;
v___y_4661_ = v___y_4673_;
v___y_4662_ = v___y_4675_;
v___y_4663_ = v___y_4676_;
v___y_4664_ = v___y_4672_;
goto v___jp_4659_;
}
else
{
size_t v___x_4681_; size_t v___x_4682_; size_t v___x_4683_; lean_object* v___x_4684_; 
v___x_4681_ = lean_usize_of_nat(v___y_4672_);
lean_dec(v___y_4672_);
v___x_4682_ = lean_usize_of_nat(v___y_4677_);
lean_dec(v___y_4677_);
v___x_4683_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4673_, v___x_4681_, v___x_4682_);
v___x_4684_ = lean_usize_to_nat(v___x_4683_);
v___y_4660_ = v___y_4674_;
v___y_4661_ = v___y_4673_;
v___y_4662_ = v___y_4675_;
v___y_4663_ = v___y_4676_;
v___y_4664_ = v___x_4684_;
goto v___jp_4659_;
}
}
}
v___jp_4685_:
{
lean_object* v___x_4692_; lean_object* v_stop_4693_; lean_object* v___x_4694_; uint8_t v___x_4695_; 
lean_inc_ref(v___y_4687_);
v___x_4692_ = l_ByteArray_toByteSlice(v___y_4687_, v_lower_4690_, v_upper_4691_);
v_stop_4693_ = lean_nat_add(v___y_4686_, v___y_4688_);
v___x_4694_ = lean_byte_array_size(v___y_4687_);
v___x_4695_ = lean_nat_dec_le(v_stop_4693_, v___x_4694_);
if (v___x_4695_ == 0)
{
v___y_4672_ = v___y_4686_;
v___y_4673_ = v___y_4687_;
v___y_4674_ = v_stop_4693_;
v___y_4675_ = v___y_4689_;
v___y_4676_ = v___x_4692_;
v___y_4677_ = v___x_4694_;
goto v___jp_4671_;
}
else
{
lean_inc(v_stop_4693_);
v___y_4672_ = v___y_4686_;
v___y_4673_ = v___y_4687_;
v___y_4674_ = v_stop_4693_;
v___y_4675_ = v___y_4689_;
v___y_4676_ = v___x_4692_;
v___y_4677_ = v_stop_4693_;
goto v___jp_4671_;
}
}
v___jp_4696_:
{
uint8_t v___x_4703_; 
v___x_4703_ = lean_nat_dec_le(v___y_4697_, v___y_4700_);
if (v___x_4703_ == 0)
{
v___y_4686_ = v___y_4697_;
v___y_4687_ = v___y_4698_;
v___y_4688_ = v___y_4699_;
v___y_4689_ = v___y_4701_;
v_lower_4690_ = v___y_4702_;
v_upper_4691_ = v___y_4700_;
goto v___jp_4685_;
}
else
{
lean_dec(v___y_4700_);
lean_inc(v___y_4697_);
v___y_4686_ = v___y_4697_;
v___y_4687_ = v___y_4698_;
v___y_4688_ = v___y_4699_;
v___y_4689_ = v___y_4701_;
v_lower_4690_ = v___y_4702_;
v_upper_4691_ = v___y_4697_;
goto v___jp_4685_;
}
}
v___jp_4704_:
{
lean_object* v___x_4710_; lean_object* v___x_4711_; uint8_t v___x_4712_; 
v___x_4710_ = lean_unsigned_to_nat(0u);
v___x_4711_ = lean_byte_array_size(v___y_4706_);
v___x_4712_ = lean_nat_dec_le(v___y_4709_, v___x_4710_);
if (v___x_4712_ == 0)
{
v___y_4697_ = v___y_4705_;
v___y_4698_ = v___y_4706_;
v___y_4699_ = v___y_4707_;
v___y_4700_ = v___x_4711_;
v___y_4701_ = v___y_4708_;
v___y_4702_ = v___y_4709_;
goto v___jp_4696_;
}
else
{
lean_dec(v___y_4709_);
v___y_4697_ = v___y_4705_;
v___y_4698_ = v___y_4706_;
v___y_4699_ = v___y_4707_;
v___y_4700_ = v___x_4711_;
v___y_4701_ = v___y_4708_;
v___y_4702_ = v___x_4710_;
goto v___jp_4696_;
}
}
v___jp_4713_:
{
lean_object* v___x_4720_; uint8_t v___x_4721_; 
v___x_4720_ = lean_byte_array_size(v___y_4714_);
v___x_4721_ = lean_nat_dec_le(v___x_4720_, v___y_4719_);
if (v___x_4721_ == 0)
{
lean_dec(v___y_4716_);
v___y_4705_ = v___y_4719_;
v___y_4706_ = v___y_4714_;
v___y_4707_ = v___y_4715_;
v___y_4708_ = v___y_4717_;
v___y_4709_ = v___y_4718_;
goto v___jp_4704_;
}
else
{
uint8_t v___x_4722_; 
v___x_4722_ = lean_nat_dec_lt(v___y_4719_, v___y_4716_);
lean_dec(v___y_4716_);
if (v___x_4722_ == 0)
{
v___y_4705_ = v___y_4719_;
v___y_4706_ = v___y_4714_;
v___y_4707_ = v___y_4715_;
v___y_4708_ = v___y_4717_;
v___y_4709_ = v___y_4718_;
goto v___jp_4704_;
}
else
{
lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; 
lean_dec(v___y_4718_);
lean_dec_ref(v___y_4717_);
v___x_4723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4723_, 0, v___y_4714_);
lean_ctor_set(v___x_4723_, 1, v___y_4719_);
v___x_4724_ = lean_box(0);
v___x_4725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4725_, 0, v___x_4723_);
lean_ctor_set(v___x_4725_, 1, v___x_4724_);
return v___x_4725_;
}
}
}
v___jp_4726_:
{
uint8_t v___x_4733_; 
v___x_4733_ = lean_nat_dec_le(v___y_4731_, v___y_4732_);
if (v___x_4733_ == 0)
{
lean_dec(v___y_4732_);
lean_inc(v___y_4731_);
v___y_4714_ = v___y_4727_;
v___y_4715_ = v___y_4728_;
v___y_4716_ = v___y_4729_;
v___y_4717_ = v___y_4730_;
v___y_4718_ = v___y_4731_;
v___y_4719_ = v___y_4731_;
goto v___jp_4713_;
}
else
{
lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4734_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4735_ = lean_nat_dec_lt(v___y_4732_, v___x_4734_);
if (v___x_4735_ == 0)
{
lean_dec(v___y_4732_);
lean_inc(v___y_4731_);
v___y_4714_ = v___y_4727_;
v___y_4715_ = v___y_4728_;
v___y_4716_ = v___y_4729_;
v___y_4717_ = v___y_4730_;
v___y_4718_ = v___y_4731_;
v___y_4719_ = v___y_4731_;
goto v___jp_4713_;
}
else
{
size_t v___x_4736_; size_t v___x_4737_; size_t v___x_4738_; lean_object* v___x_4739_; 
v___x_4736_ = lean_usize_of_nat(v___y_4731_);
v___x_4737_ = lean_usize_of_nat(v___y_4732_);
lean_dec(v___y_4732_);
v___x_4738_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_4727_, v___x_4736_, v___x_4737_);
v___x_4739_ = lean_usize_to_nat(v___x_4738_);
v___y_4714_ = v___y_4727_;
v___y_4715_ = v___y_4728_;
v___y_4716_ = v___y_4729_;
v___y_4717_ = v___y_4730_;
v___y_4718_ = v___y_4731_;
v___y_4719_ = v___x_4739_;
goto v___jp_4713_;
}
}
}
v___jp_4740_:
{
lean_object* v_stop_4746_; lean_object* v___x_4747_; uint8_t v___x_4748_; 
v_stop_4746_ = lean_nat_add(v_idx_4745_, v___y_4743_);
v___x_4747_ = lean_byte_array_size(v_array_4744_);
v___x_4748_ = lean_nat_dec_le(v_stop_4746_, v___x_4747_);
if (v___x_4748_ == 0)
{
v___y_4727_ = v_array_4744_;
v___y_4728_ = v___y_4741_;
v___y_4729_ = v_stop_4746_;
v___y_4730_ = v___y_4742_;
v___y_4731_ = v_idx_4745_;
v___y_4732_ = v___x_4747_;
goto v___jp_4726_;
}
else
{
lean_inc(v_stop_4746_);
v___y_4727_ = v_array_4744_;
v___y_4728_ = v___y_4741_;
v___y_4729_ = v_stop_4746_;
v___y_4730_ = v___y_4742_;
v___y_4731_ = v_idx_4745_;
v___y_4732_ = v_stop_4746_;
goto v___jp_4726_;
}
}
v___jp_4749_:
{
uint8_t v___x_4756_; 
v___x_4756_ = lean_nat_dec_lt(v___y_4753_, v___y_4752_);
lean_dec(v___y_4752_);
if (v___x_4756_ == 0)
{
v___y_4741_ = v___y_4751_;
v___y_4742_ = v___y_4754_;
v___y_4743_ = v___y_4755_;
v_array_4744_ = v___y_4750_;
v_idx_4745_ = v___y_4753_;
goto v___jp_4740_;
}
else
{
lean_object* v___x_4757_; uint8_t v___x_4758_; uint32_t v___x_4759_; uint32_t v___x_4760_; uint8_t v___x_4761_; 
lean_inc(v___y_4753_);
lean_inc_ref(v___y_4750_);
v___x_4757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4757_, 0, v___y_4750_);
lean_ctor_set(v___x_4757_, 1, v___y_4753_);
v___x_4758_ = lean_byte_array_fget(v___y_4750_, v___y_4753_);
v___x_4759_ = lean_uint8_to_uint32(v___x_4758_);
v___x_4760_ = 32;
v___x_4761_ = lean_uint32_dec_eq(v___x_4759_, v___x_4760_);
if (v___x_4761_ == 0)
{
uint32_t v___x_4762_; uint8_t v___x_4763_; 
v___x_4762_ = 9;
v___x_4763_ = lean_uint32_dec_eq(v___x_4759_, v___x_4762_);
if (v___x_4763_ == 0)
{
lean_dec_ref_known(v___x_4757_, 2);
v___y_4741_ = v___y_4751_;
v___y_4742_ = v___y_4754_;
v___y_4743_ = v___y_4755_;
v_array_4744_ = v___y_4750_;
v_idx_4745_ = v___y_4753_;
goto v___jp_4740_;
}
else
{
lean_dec_ref(v___y_4754_);
lean_dec(v___y_4753_);
lean_dec_ref(v___y_4750_);
v_pos_4581_ = v___x_4757_;
goto v___jp_4580_;
}
}
else
{
lean_dec_ref(v___y_4754_);
lean_dec(v___y_4753_);
lean_dec_ref(v___y_4750_);
v_pos_4581_ = v___x_4757_;
goto v___jp_4580_;
}
}
}
v___jp_4764_:
{
uint8_t v___x_4772_; 
v___x_4772_ = lean_nat_dec_le(v___y_4767_, v___y_4771_);
if (v___x_4772_ == 0)
{
lean_dec(v___y_4769_);
v___y_4750_ = v___y_4765_;
v___y_4751_ = v___y_4766_;
v___y_4752_ = v___y_4767_;
v___y_4753_ = v___y_4771_;
v___y_4754_ = v___y_4768_;
v___y_4755_ = v___y_4770_;
goto v___jp_4749_;
}
else
{
uint8_t v___x_4773_; 
v___x_4773_ = lean_nat_dec_lt(v___y_4771_, v___y_4769_);
lean_dec(v___y_4769_);
if (v___x_4773_ == 0)
{
v___y_4750_ = v___y_4765_;
v___y_4751_ = v___y_4766_;
v___y_4752_ = v___y_4767_;
v___y_4753_ = v___y_4771_;
v___y_4754_ = v___y_4768_;
v___y_4755_ = v___y_4770_;
goto v___jp_4749_;
}
else
{
lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; 
lean_dec_ref(v___y_4768_);
lean_dec(v___y_4767_);
v___x_4774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4774_, 0, v___y_4765_);
lean_ctor_set(v___x_4774_, 1, v___y_4771_);
v___x_4775_ = lean_box(0);
v___x_4776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4776_, 0, v___x_4774_);
lean_ctor_set(v___x_4776_, 1, v___x_4775_);
return v___x_4776_;
}
}
}
v___jp_4777_:
{
uint8_t v___x_4786_; 
v___x_4786_ = lean_nat_dec_le(v___y_4783_, v___y_4785_);
if (v___x_4786_ == 0)
{
lean_dec(v___y_4785_);
v___y_4765_ = v___y_4778_;
v___y_4766_ = v___y_4779_;
v___y_4767_ = v___y_4780_;
v___y_4768_ = v___y_4781_;
v___y_4769_ = v___y_4782_;
v___y_4770_ = v___y_4784_;
v___y_4771_ = v___y_4783_;
goto v___jp_4764_;
}
else
{
lean_object* v___x_4787_; uint8_t v___x_4788_; 
v___x_4787_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4788_ = lean_nat_dec_lt(v___y_4785_, v___x_4787_);
if (v___x_4788_ == 0)
{
lean_dec(v___y_4785_);
v___y_4765_ = v___y_4778_;
v___y_4766_ = v___y_4779_;
v___y_4767_ = v___y_4780_;
v___y_4768_ = v___y_4781_;
v___y_4769_ = v___y_4782_;
v___y_4770_ = v___y_4784_;
v___y_4771_ = v___y_4783_;
goto v___jp_4764_;
}
else
{
size_t v___x_4789_; size_t v___x_4790_; size_t v___x_4791_; lean_object* v___x_4792_; 
v___x_4789_ = lean_usize_of_nat(v___y_4783_);
lean_dec(v___y_4783_);
v___x_4790_ = lean_usize_of_nat(v___y_4785_);
lean_dec(v___y_4785_);
v___x_4791_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4778_, v___x_4789_, v___x_4790_);
v___x_4792_ = lean_usize_to_nat(v___x_4791_);
v___y_4765_ = v___y_4778_;
v___y_4766_ = v___y_4779_;
v___y_4767_ = v___y_4780_;
v___y_4768_ = v___y_4781_;
v___y_4769_ = v___y_4782_;
v___y_4770_ = v___y_4784_;
v___y_4771_ = v___x_4792_;
goto v___jp_4764_;
}
}
}
v___jp_4793_:
{
lean_object* v___x_4800_; uint8_t v___x_4801_; 
v___x_4800_ = lean_byte_array_size(v_array_4798_);
v___x_4801_ = lean_nat_dec_lt(v_idx_4799_, v___x_4800_);
if (v___x_4801_ == 0)
{
lean_object* v___x_4802_; lean_object* v___x_4803_; 
lean_dec(v_idx_4799_);
lean_dec_ref(v_array_4798_);
lean_dec_ref(v___y_4795_);
v___x_4802_ = lean_box(0);
v___x_4803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4803_, 0, v___y_4797_);
lean_ctor_set(v___x_4803_, 1, v___x_4802_);
return v___x_4803_;
}
else
{
uint8_t v___x_4804_; uint8_t v_got_4805_; uint8_t v___x_4806_; 
v___x_4804_ = 58;
v_got_4805_ = lean_byte_array_fget(v_array_4798_, v_idx_4799_);
v___x_4806_ = lean_uint8_dec_eq(v_got_4805_, v___x_4804_);
if (v___x_4806_ == 0)
{
lean_object* v___x_4807_; lean_object* v___x_4808_; 
lean_dec(v_idx_4799_);
lean_dec_ref(v_array_4798_);
lean_dec_ref(v___y_4795_);
v___x_4807_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_4808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4808_, 0, v___y_4797_);
lean_ctor_set(v___x_4808_, 1, v___x_4807_);
return v___x_4808_;
}
else
{
lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v_stop_4811_; uint8_t v___x_4812_; 
lean_dec_ref(v___y_4797_);
v___x_4809_ = lean_unsigned_to_nat(1u);
v___x_4810_ = lean_nat_add(v_idx_4799_, v___x_4809_);
lean_dec(v_idx_4799_);
v_stop_4811_ = lean_nat_add(v___x_4810_, v___y_4794_);
v___x_4812_ = lean_nat_dec_le(v_stop_4811_, v___x_4800_);
if (v___x_4812_ == 0)
{
v___y_4778_ = v_array_4798_;
v___y_4779_ = v___y_4794_;
v___y_4780_ = v___x_4800_;
v___y_4781_ = v___y_4795_;
v___y_4782_ = v_stop_4811_;
v___y_4783_ = v___x_4810_;
v___y_4784_ = v___y_4796_;
v___y_4785_ = v___x_4800_;
goto v___jp_4777_;
}
else
{
lean_inc(v_stop_4811_);
v___y_4778_ = v_array_4798_;
v___y_4779_ = v___y_4794_;
v___y_4780_ = v___x_4800_;
v___y_4781_ = v___y_4795_;
v___y_4782_ = v_stop_4811_;
v___y_4783_ = v___x_4810_;
v___y_4784_ = v___y_4796_;
v___y_4785_ = v_stop_4811_;
goto v___jp_4777_;
}
}
}
}
v___jp_4813_:
{
uint32_t v___x_4821_; uint8_t v___x_4822_; 
v___x_4821_ = 97;
v___x_4822_ = lean_uint32_dec_le(v___x_4821_, v___y_4819_);
if (v___x_4822_ == 0)
{
v___y_4794_ = v___y_4816_;
v___y_4795_ = v___y_4818_;
v___y_4796_ = v___y_4820_;
v___y_4797_ = v___y_4815_;
v_array_4798_ = v___y_4814_;
v_idx_4799_ = v___y_4817_;
goto v___jp_4793_;
}
else
{
uint32_t v___x_4823_; uint8_t v___x_4824_; 
v___x_4823_ = 122;
v___x_4824_ = lean_uint32_dec_le(v___y_4819_, v___x_4823_);
if (v___x_4824_ == 0)
{
v___y_4794_ = v___y_4816_;
v___y_4795_ = v___y_4818_;
v___y_4796_ = v___y_4820_;
v___y_4797_ = v___y_4815_;
v_array_4798_ = v___y_4814_;
v_idx_4799_ = v___y_4817_;
goto v___jp_4793_;
}
else
{
lean_dec_ref(v___y_4818_);
lean_dec(v___y_4817_);
lean_dec_ref(v___y_4814_);
v_pos_4577_ = v___y_4815_;
goto v___jp_4576_;
}
}
}
v___jp_4825_:
{
uint32_t v___x_4833_; uint8_t v___x_4834_; 
v___x_4833_ = 65;
v___x_4834_ = lean_uint32_dec_le(v___x_4833_, v___y_4831_);
if (v___x_4834_ == 0)
{
v___y_4814_ = v___y_4826_;
v___y_4815_ = v___y_4827_;
v___y_4816_ = v___y_4829_;
v___y_4817_ = v___y_4828_;
v___y_4818_ = v___y_4830_;
v___y_4819_ = v___y_4831_;
v___y_4820_ = v___y_4832_;
goto v___jp_4813_;
}
else
{
uint32_t v___x_4835_; uint8_t v___x_4836_; 
v___x_4835_ = 90;
v___x_4836_ = lean_uint32_dec_le(v___y_4831_, v___x_4835_);
if (v___x_4836_ == 0)
{
v___y_4814_ = v___y_4826_;
v___y_4815_ = v___y_4827_;
v___y_4816_ = v___y_4829_;
v___y_4817_ = v___y_4828_;
v___y_4818_ = v___y_4830_;
v___y_4819_ = v___y_4831_;
v___y_4820_ = v___y_4832_;
goto v___jp_4813_;
}
else
{
lean_dec_ref(v___y_4830_);
lean_dec(v___y_4828_);
lean_dec_ref(v___y_4826_);
v_pos_4577_ = v___y_4827_;
goto v___jp_4576_;
}
}
}
v___jp_4837_:
{
lean_object* v___x_4846_; lean_object* v___x_4847_; uint8_t v___x_4848_; 
lean_inc_ref(v___y_4838_);
v___x_4846_ = l_ByteArray_toByteSlice(v___y_4838_, v_lower_4844_, v_upper_4845_);
v___x_4847_ = l_ByteSlice_size(v___x_4846_);
v___x_4848_ = lean_nat_dec_eq(v___x_4847_, v___y_4839_);
lean_dec(v___x_4847_);
if (v___x_4848_ == 0)
{
v___y_4794_ = v___y_4842_;
v___y_4795_ = v___x_4846_;
v___y_4796_ = v___y_4843_;
v___y_4797_ = v___y_4840_;
v_array_4798_ = v___y_4838_;
v_idx_4799_ = v___y_4841_;
goto v___jp_4793_;
}
else
{
lean_object* v___x_4849_; uint8_t v___x_4850_; 
v___x_4849_ = lean_byte_array_size(v___y_4838_);
v___x_4850_ = lean_nat_dec_lt(v___y_4841_, v___x_4849_);
if (v___x_4850_ == 0)
{
v___y_4794_ = v___y_4842_;
v___y_4795_ = v___x_4846_;
v___y_4796_ = v___y_4843_;
v___y_4797_ = v___y_4840_;
v_array_4798_ = v___y_4838_;
v_idx_4799_ = v___y_4841_;
goto v___jp_4793_;
}
else
{
uint8_t v___x_4851_; uint32_t v___x_4852_; uint32_t v___x_4853_; uint8_t v___x_4854_; 
v___x_4851_ = lean_byte_array_fget(v___y_4838_, v___y_4841_);
v___x_4852_ = lean_uint8_to_uint32(v___x_4851_);
v___x_4853_ = 33;
v___x_4854_ = lean_uint32_dec_eq(v___x_4852_, v___x_4853_);
if (v___x_4854_ == 0)
{
uint32_t v___x_4855_; uint8_t v___x_4856_; 
v___x_4855_ = 35;
v___x_4856_ = lean_uint32_dec_eq(v___x_4852_, v___x_4855_);
if (v___x_4856_ == 0)
{
uint32_t v___x_4857_; uint8_t v___x_4858_; 
v___x_4857_ = 36;
v___x_4858_ = lean_uint32_dec_eq(v___x_4852_, v___x_4857_);
if (v___x_4858_ == 0)
{
uint32_t v___x_4859_; uint8_t v___x_4860_; 
v___x_4859_ = 37;
v___x_4860_ = lean_uint32_dec_eq(v___x_4852_, v___x_4859_);
if (v___x_4860_ == 0)
{
uint32_t v___x_4861_; uint8_t v___x_4862_; 
v___x_4861_ = 38;
v___x_4862_ = lean_uint32_dec_eq(v___x_4852_, v___x_4861_);
if (v___x_4862_ == 0)
{
uint32_t v___x_4863_; uint8_t v___x_4864_; 
v___x_4863_ = 39;
v___x_4864_ = lean_uint32_dec_eq(v___x_4852_, v___x_4863_);
if (v___x_4864_ == 0)
{
uint32_t v___x_4865_; uint8_t v___x_4866_; 
v___x_4865_ = 42;
v___x_4866_ = lean_uint32_dec_eq(v___x_4852_, v___x_4865_);
if (v___x_4866_ == 0)
{
uint32_t v___x_4867_; uint8_t v___x_4868_; 
v___x_4867_ = 43;
v___x_4868_ = lean_uint32_dec_eq(v___x_4852_, v___x_4867_);
if (v___x_4868_ == 0)
{
uint32_t v___x_4869_; uint8_t v___x_4870_; 
v___x_4869_ = 45;
v___x_4870_ = lean_uint32_dec_eq(v___x_4852_, v___x_4869_);
if (v___x_4870_ == 0)
{
uint32_t v___x_4871_; uint8_t v___x_4872_; 
v___x_4871_ = 46;
v___x_4872_ = lean_uint32_dec_eq(v___x_4852_, v___x_4871_);
if (v___x_4872_ == 0)
{
uint32_t v___x_4873_; uint8_t v___x_4874_; 
v___x_4873_ = 94;
v___x_4874_ = lean_uint32_dec_eq(v___x_4852_, v___x_4873_);
if (v___x_4874_ == 0)
{
uint32_t v___x_4875_; uint8_t v___x_4876_; 
v___x_4875_ = 95;
v___x_4876_ = lean_uint32_dec_eq(v___x_4852_, v___x_4875_);
if (v___x_4876_ == 0)
{
uint32_t v___x_4877_; uint8_t v___x_4878_; 
v___x_4877_ = 96;
v___x_4878_ = lean_uint32_dec_eq(v___x_4852_, v___x_4877_);
if (v___x_4878_ == 0)
{
uint32_t v___x_4879_; uint8_t v___x_4880_; 
v___x_4879_ = 124;
v___x_4880_ = lean_uint32_dec_eq(v___x_4852_, v___x_4879_);
if (v___x_4880_ == 0)
{
uint32_t v___x_4881_; uint8_t v___x_4882_; 
v___x_4881_ = 126;
v___x_4882_ = lean_uint32_dec_eq(v___x_4852_, v___x_4881_);
if (v___x_4882_ == 0)
{
uint32_t v___x_4883_; uint8_t v___x_4884_; 
v___x_4883_ = 48;
v___x_4884_ = lean_uint32_dec_le(v___x_4883_, v___x_4852_);
if (v___x_4884_ == 0)
{
v___y_4826_ = v___y_4838_;
v___y_4827_ = v___y_4840_;
v___y_4828_ = v___y_4841_;
v___y_4829_ = v___y_4842_;
v___y_4830_ = v___x_4846_;
v___y_4831_ = v___x_4852_;
v___y_4832_ = v___y_4843_;
goto v___jp_4825_;
}
else
{
uint32_t v___x_4885_; uint8_t v___x_4886_; 
v___x_4885_ = 57;
v___x_4886_ = lean_uint32_dec_le(v___x_4852_, v___x_4885_);
if (v___x_4886_ == 0)
{
v___y_4826_ = v___y_4838_;
v___y_4827_ = v___y_4840_;
v___y_4828_ = v___y_4841_;
v___y_4829_ = v___y_4842_;
v___y_4830_ = v___x_4846_;
v___y_4831_ = v___x_4852_;
v___y_4832_ = v___y_4843_;
goto v___jp_4825_;
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v___x_4846_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4838_);
v_pos_4577_ = v___y_4840_;
goto v___jp_4576_;
}
}
}
}
v___jp_4887_:
{
uint8_t v___x_4896_; 
v___x_4896_ = lean_nat_dec_le(v___y_4892_, v___y_4893_);
if (v___x_4896_ == 0)
{
v___y_4838_ = v___y_4888_;
v___y_4839_ = v___y_4889_;
v___y_4840_ = v___y_4890_;
v___y_4841_ = v___y_4892_;
v___y_4842_ = v___y_4891_;
v___y_4843_ = v___y_4894_;
v_lower_4844_ = v___y_4895_;
v_upper_4845_ = v___y_4893_;
goto v___jp_4837_;
}
else
{
lean_dec(v___y_4893_);
lean_inc(v___y_4892_);
v___y_4838_ = v___y_4888_;
v___y_4839_ = v___y_4889_;
v___y_4840_ = v___y_4890_;
v___y_4841_ = v___y_4892_;
v___y_4842_ = v___y_4891_;
v___y_4843_ = v___y_4894_;
v_lower_4844_ = v___y_4895_;
v_upper_4845_ = v___y_4892_;
goto v___jp_4837_;
}
}
v___jp_4897_:
{
uint8_t v___x_4905_; 
v___x_4905_ = lean_nat_dec_eq(v___y_4901_, v___y_4902_);
if (v___x_4905_ == 0)
{
lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; uint8_t v___x_4909_; 
lean_dec_ref(v___y_4903_);
lean_inc(v___y_4901_);
lean_inc_ref(v___y_4898_);
v___x_4906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4906_, 0, v___y_4898_);
lean_ctor_set(v___x_4906_, 1, v___y_4901_);
v___x_4907_ = lean_unsigned_to_nat(0u);
v___x_4908_ = lean_byte_array_size(v___y_4898_);
v___x_4909_ = lean_nat_dec_le(v___y_4902_, v___x_4907_);
if (v___x_4909_ == 0)
{
v___y_4888_ = v___y_4898_;
v___y_4889_ = v___y_4899_;
v___y_4890_ = v___x_4906_;
v___y_4891_ = v___y_4900_;
v___y_4892_ = v___y_4901_;
v___y_4893_ = v___x_4908_;
v___y_4894_ = v___y_4904_;
v___y_4895_ = v___y_4902_;
goto v___jp_4887_;
}
else
{
lean_dec(v___y_4902_);
v___y_4888_ = v___y_4898_;
v___y_4889_ = v___y_4899_;
v___y_4890_ = v___x_4906_;
v___y_4891_ = v___y_4900_;
v___y_4892_ = v___y_4901_;
v___y_4893_ = v___x_4908_;
v___y_4894_ = v___y_4904_;
v___y_4895_ = v___x_4907_;
goto v___jp_4887_;
}
}
else
{
lean_object* v___x_4910_; lean_object* v___x_4911_; 
lean_dec(v___y_4902_);
lean_dec(v___y_4901_);
lean_dec_ref(v___y_4898_);
v___x_4910_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4911_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4911_, 0, v___y_4903_);
lean_ctor_set(v___x_4911_, 1, v___x_4910_);
return v___x_4911_;
}
}
v___jp_4912_:
{
lean_object* v___x_4921_; uint8_t v___x_4922_; 
v___x_4921_ = lean_byte_array_size(v___y_4914_);
v___x_4922_ = lean_nat_dec_le(v___x_4921_, v___y_4920_);
if (v___x_4922_ == 0)
{
lean_dec(v___y_4913_);
v___y_4898_ = v___y_4914_;
v___y_4899_ = v___y_4915_;
v___y_4900_ = v___y_4916_;
v___y_4901_ = v___y_4920_;
v___y_4902_ = v___y_4917_;
v___y_4903_ = v___y_4919_;
v___y_4904_ = v___y_4918_;
goto v___jp_4897_;
}
else
{
uint8_t v___x_4923_; 
v___x_4923_ = lean_nat_dec_lt(v___y_4920_, v___y_4913_);
lean_dec(v___y_4913_);
if (v___x_4923_ == 0)
{
v___y_4898_ = v___y_4914_;
v___y_4899_ = v___y_4915_;
v___y_4900_ = v___y_4916_;
v___y_4901_ = v___y_4920_;
v___y_4902_ = v___y_4917_;
v___y_4903_ = v___y_4919_;
v___y_4904_ = v___y_4918_;
goto v___jp_4897_;
}
else
{
lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; 
lean_dec_ref(v___y_4919_);
lean_dec(v___y_4917_);
v___x_4924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4924_, 0, v___y_4914_);
lean_ctor_set(v___x_4924_, 1, v___y_4920_);
v___x_4925_ = lean_box(0);
v___x_4926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4926_, 0, v___x_4924_);
lean_ctor_set(v___x_4926_, 1, v___x_4925_);
return v___x_4926_;
}
}
}
v___jp_4927_:
{
uint8_t v___x_4936_; 
v___x_4936_ = lean_nat_dec_le(v___y_4932_, v___y_4935_);
if (v___x_4936_ == 0)
{
lean_dec(v___y_4935_);
lean_inc(v___y_4932_);
v___y_4913_ = v___y_4929_;
v___y_4914_ = v___y_4928_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___y_4931_;
v___y_4917_ = v___y_4932_;
v___y_4918_ = v___y_4934_;
v___y_4919_ = v___y_4933_;
v___y_4920_ = v___y_4932_;
goto v___jp_4912_;
}
else
{
lean_object* v___x_4937_; uint8_t v___x_4938_; 
v___x_4937_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4938_ = lean_nat_dec_lt(v___y_4935_, v___x_4937_);
if (v___x_4938_ == 0)
{
lean_dec(v___y_4935_);
lean_inc(v___y_4932_);
v___y_4913_ = v___y_4929_;
v___y_4914_ = v___y_4928_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___y_4931_;
v___y_4917_ = v___y_4932_;
v___y_4918_ = v___y_4934_;
v___y_4919_ = v___y_4933_;
v___y_4920_ = v___y_4932_;
goto v___jp_4912_;
}
else
{
size_t v___x_4939_; size_t v___x_4940_; size_t v___x_4941_; lean_object* v___x_4942_; 
v___x_4939_ = lean_usize_of_nat(v___y_4932_);
v___x_4940_ = lean_usize_of_nat(v___y_4935_);
lean_dec(v___y_4935_);
v___x_4941_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4928_, v___x_4939_, v___x_4940_);
v___x_4942_ = lean_usize_to_nat(v___x_4941_);
v___y_4913_ = v___y_4929_;
v___y_4914_ = v___y_4928_;
v___y_4915_ = v___y_4930_;
v___y_4916_ = v___y_4931_;
v___y_4917_ = v___y_4932_;
v___y_4918_ = v___y_4934_;
v___y_4919_ = v___y_4933_;
v___y_4920_ = v___x_4942_;
goto v___jp_4912_;
}
}
}
v___jp_4943_:
{
lean_object* v_maxHeaderNameLength_4945_; lean_object* v_maxHeaderValueLength_4946_; lean_object* v_maxSpaceSequence_4947_; lean_object* v_array_4948_; lean_object* v_idx_4949_; lean_object* v_stop_4950_; lean_object* v___x_4951_; uint8_t v___x_4952_; 
v_maxHeaderNameLength_4945_ = lean_ctor_get(v_limits_4574_, 8);
v_maxHeaderValueLength_4946_ = lean_ctor_get(v_limits_4574_, 9);
v_maxSpaceSequence_4947_ = lean_ctor_get(v_limits_4574_, 10);
v_array_4948_ = lean_ctor_get(v_pos_4944_, 0);
lean_inc_ref(v_array_4948_);
v_idx_4949_ = lean_ctor_get(v_pos_4944_, 1);
lean_inc(v_idx_4949_);
v_stop_4950_ = lean_nat_add(v_idx_4949_, v_maxHeaderNameLength_4945_);
v___x_4951_ = lean_byte_array_size(v_array_4948_);
v___x_4952_ = lean_nat_dec_le(v_stop_4950_, v___x_4951_);
if (v___x_4952_ == 0)
{
v___y_4928_ = v_array_4948_;
v___y_4929_ = v_stop_4950_;
v___y_4930_ = v_maxHeaderNameLength_4945_;
v___y_4931_ = v_maxSpaceSequence_4947_;
v___y_4932_ = v_idx_4949_;
v___y_4933_ = v_pos_4944_;
v___y_4934_ = v_maxHeaderValueLength_4946_;
v___y_4935_ = v___x_4951_;
goto v___jp_4927_;
}
else
{
lean_inc(v_stop_4950_);
v___y_4928_ = v_array_4948_;
v___y_4929_ = v_stop_4950_;
v___y_4930_ = v_maxHeaderNameLength_4945_;
v___y_4931_ = v_maxSpaceSequence_4947_;
v___y_4932_ = v_idx_4949_;
v___y_4933_ = v_pos_4944_;
v___y_4934_ = v_maxHeaderValueLength_4946_;
v___y_4935_ = v_stop_4950_;
goto v___jp_4927_;
}
}
v___jp_4953_:
{
lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4955_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4956_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4955_, v_pos_4954_);
if (lean_obj_tag(v___x_4956_) == 0)
{
lean_object* v_pos_4957_; lean_object* v___x_4959_; uint8_t v_isShared_4960_; uint8_t v_isSharedCheck_4965_; 
v_pos_4957_ = lean_ctor_get(v___x_4956_, 0);
v_isSharedCheck_4965_ = !lean_is_exclusive(v___x_4956_);
if (v_isSharedCheck_4965_ == 0)
{
lean_object* v_unused_4966_; 
v_unused_4966_ = lean_ctor_get(v___x_4956_, 1);
lean_dec(v_unused_4966_);
v___x_4959_ = v___x_4956_;
v_isShared_4960_ = v_isSharedCheck_4965_;
goto v_resetjp_4958_;
}
else
{
lean_inc(v_pos_4957_);
lean_dec(v___x_4956_);
v___x_4959_ = lean_box(0);
v_isShared_4960_ = v_isSharedCheck_4965_;
goto v_resetjp_4958_;
}
v_resetjp_4958_:
{
lean_object* v___x_4961_; lean_object* v___x_4963_; 
v___x_4961_ = lean_box(0);
if (v_isShared_4960_ == 0)
{
lean_ctor_set(v___x_4959_, 1, v___x_4961_);
v___x_4963_ = v___x_4959_;
goto v_reusejp_4962_;
}
else
{
lean_object* v_reuseFailAlloc_4964_; 
v_reuseFailAlloc_4964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4964_, 0, v_pos_4957_);
lean_ctor_set(v_reuseFailAlloc_4964_, 1, v___x_4961_);
v___x_4963_ = v_reuseFailAlloc_4964_;
goto v_reusejp_4962_;
}
v_reusejp_4962_:
{
return v___x_4963_;
}
}
}
else
{
lean_object* v_pos_4967_; lean_object* v_err_4968_; lean_object* v___x_4970_; uint8_t v_isShared_4971_; uint8_t v_isSharedCheck_4975_; 
v_pos_4967_ = lean_ctor_get(v___x_4956_, 0);
v_err_4968_ = lean_ctor_get(v___x_4956_, 1);
v_isSharedCheck_4975_ = !lean_is_exclusive(v___x_4956_);
if (v_isSharedCheck_4975_ == 0)
{
v___x_4970_ = v___x_4956_;
v_isShared_4971_ = v_isSharedCheck_4975_;
goto v_resetjp_4969_;
}
else
{
lean_inc(v_err_4968_);
lean_inc(v_pos_4967_);
lean_dec(v___x_4956_);
v___x_4970_ = lean_box(0);
v_isShared_4971_ = v_isSharedCheck_4975_;
goto v_resetjp_4969_;
}
v_resetjp_4969_:
{
lean_object* v___x_4973_; 
if (v_isShared_4971_ == 0)
{
v___x_4973_ = v___x_4970_;
goto v_reusejp_4972_;
}
else
{
lean_object* v_reuseFailAlloc_4974_; 
v_reuseFailAlloc_4974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4974_, 0, v_pos_4967_);
lean_ctor_set(v_reuseFailAlloc_4974_, 1, v_err_4968_);
v___x_4973_ = v_reuseFailAlloc_4974_;
goto v_reusejp_4972_;
}
v_reusejp_4972_:
{
return v___x_4973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object* v_limits_4985_, lean_object* v_a_4986_){
_start:
{
lean_object* v_res_4987_; 
v_res_4987_ = l_Std_Http_Protocol_H1_parseHeaderField(v_limits_4985_, v_a_4986_);
lean_dec_ref(v_limits_4985_);
return v_res_4987_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object* v_limits_4988_, lean_object* v_a_4989_){
_start:
{
lean_object* v___y_4991_; lean_object* v___y_4992_; lean_object* v_pos_5002_; lean_object* v_res_5003_; lean_object* v_pos_5032_; lean_object* v___y_5036_; lean_object* v___y_5037_; lean_object* v___y_5038_; lean_object* v___y_5049_; lean_object* v___y_5050_; lean_object* v___y_5051_; lean_object* v___y_5052_; lean_object* v___y_5060_; lean_object* v___y_5061_; lean_object* v___y_5062_; lean_object* v___y_5063_; lean_object* v___y_5064_; lean_object* v_pos_5073_; lean_object* v_maxHeaderValueLength_5076_; lean_object* v_maxSpaceSequence_5077_; lean_object* v_array_5079_; lean_object* v_idx_5080_; lean_object* v_res_5081_; lean_object* v___y_5086_; lean_object* v___y_5087_; lean_object* v_lower_5088_; lean_object* v_upper_5089_; lean_object* v___y_5095_; lean_object* v___y_5096_; lean_object* v___y_5097_; lean_object* v___y_5098_; lean_object* v___y_5099_; lean_object* v___y_5102_; lean_object* v___y_5103_; lean_object* v___y_5104_; lean_object* v___y_5110_; lean_object* v___y_5111_; lean_object* v___y_5112_; lean_object* v___y_5113_; lean_object* v___y_5123_; lean_object* v___y_5124_; lean_object* v___y_5125_; lean_object* v___y_5126_; lean_object* v_array_5135_; lean_object* v_idx_5136_; lean_object* v_array_5140_; lean_object* v_idx_5141_; lean_object* v___x_5143_; uint8_t v_isShared_5144_; uint8_t v_isSharedCheck_5178_; 
v_maxHeaderValueLength_5076_ = lean_ctor_get(v_limits_4988_, 9);
v_maxSpaceSequence_5077_ = lean_ctor_get(v_limits_4988_, 10);
v_array_5140_ = lean_ctor_get(v_a_4989_, 0);
v_idx_5141_ = lean_ctor_get(v_a_4989_, 1);
v_isSharedCheck_5178_ = !lean_is_exclusive(v_a_4989_);
if (v_isSharedCheck_5178_ == 0)
{
v___x_5143_ = v_a_4989_;
v_isShared_5144_ = v_isSharedCheck_5178_;
goto v_resetjp_5142_;
}
else
{
lean_inc(v_idx_5141_);
lean_inc(v_array_5140_);
lean_dec(v_a_4989_);
v___x_5143_ = lean_box(0);
v_isShared_5144_ = v_isSharedCheck_5178_;
goto v_resetjp_5142_;
}
v___jp_4990_:
{
lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; 
v___x_4993_ = lean_unsigned_to_nat(0u);
v___x_4994_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4995_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___y_4992_, v___x_4993_, v___x_4994_);
lean_dec_ref(v___y_4992_);
v___x_4996_ = lean_string_utf8_byte_size(v___x_4995_);
v___x_4997_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4997_, 0, v___x_4995_);
lean_ctor_set(v___x_4997_, 1, v___x_4993_);
lean_ctor_set(v___x_4997_, 2, v___x_4996_);
v___x_4998_ = l_String_Slice_trimAscii(v___x_4997_);
v___x_4999_ = l_String_Slice_toString(v___x_4998_);
lean_dec_ref(v___x_4998_);
v___x_5000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5000_, 0, v___y_4991_);
lean_ctor_set(v___x_5000_, 1, v___x_4999_);
return v___x_5000_;
}
v___jp_5001_:
{
lean_object* v___x_5004_; 
v___x_5004_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4988_, v_res_5003_, v_pos_5002_);
if (lean_obj_tag(v___x_5004_) == 0)
{
lean_object* v_pos_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; 
v_pos_5005_ = lean_ctor_get(v___x_5004_, 0);
lean_inc(v_pos_5005_);
lean_dec_ref_known(v___x_5004_, 2);
v___x_5006_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5007_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5006_, v_pos_5005_);
if (lean_obj_tag(v___x_5007_) == 0)
{
if (lean_obj_tag(v_res_5003_) == 0)
{
lean_object* v_pos_5008_; lean_object* v___x_5009_; 
v_pos_5008_ = lean_ctor_get(v___x_5007_, 0);
lean_inc(v_pos_5008_);
lean_dec_ref_known(v___x_5007_, 2);
v___x_5009_ = l_ByteArray_empty;
v___y_4991_ = v_pos_5008_;
v___y_4992_ = v___x_5009_;
goto v___jp_4990_;
}
else
{
lean_object* v_pos_5010_; lean_object* v_val_5011_; lean_object* v___x_5012_; 
v_pos_5010_ = lean_ctor_get(v___x_5007_, 0);
lean_inc(v_pos_5010_);
lean_dec_ref_known(v___x_5007_, 2);
v_val_5011_ = lean_ctor_get(v_res_5003_, 0);
lean_inc(v_val_5011_);
lean_dec_ref_known(v_res_5003_, 1);
v___x_5012_ = l_ByteSlice_toByteArray(v_val_5011_);
v___y_4991_ = v_pos_5010_;
v___y_4992_ = v___x_5012_;
goto v___jp_4990_;
}
}
else
{
lean_object* v_pos_5013_; lean_object* v_err_5014_; lean_object* v___x_5016_; uint8_t v_isShared_5017_; uint8_t v_isSharedCheck_5021_; 
lean_dec(v_res_5003_);
v_pos_5013_ = lean_ctor_get(v___x_5007_, 0);
v_err_5014_ = lean_ctor_get(v___x_5007_, 1);
v_isSharedCheck_5021_ = !lean_is_exclusive(v___x_5007_);
if (v_isSharedCheck_5021_ == 0)
{
v___x_5016_ = v___x_5007_;
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
else
{
lean_inc(v_err_5014_);
lean_inc(v_pos_5013_);
lean_dec(v___x_5007_);
v___x_5016_ = lean_box(0);
v_isShared_5017_ = v_isSharedCheck_5021_;
goto v_resetjp_5015_;
}
v_resetjp_5015_:
{
lean_object* v___x_5019_; 
if (v_isShared_5017_ == 0)
{
v___x_5019_ = v___x_5016_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5020_; 
v_reuseFailAlloc_5020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5020_, 0, v_pos_5013_);
lean_ctor_set(v_reuseFailAlloc_5020_, 1, v_err_5014_);
v___x_5019_ = v_reuseFailAlloc_5020_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
return v___x_5019_;
}
}
}
}
else
{
lean_object* v_pos_5022_; lean_object* v_err_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5030_; 
lean_dec(v_res_5003_);
v_pos_5022_ = lean_ctor_get(v___x_5004_, 0);
v_err_5023_ = lean_ctor_get(v___x_5004_, 1);
v_isSharedCheck_5030_ = !lean_is_exclusive(v___x_5004_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5025_ = v___x_5004_;
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_err_5023_);
lean_inc(v_pos_5022_);
lean_dec(v___x_5004_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v___x_5028_; 
if (v_isShared_5026_ == 0)
{
v___x_5028_ = v___x_5025_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v_pos_5022_);
lean_ctor_set(v_reuseFailAlloc_5029_, 1, v_err_5023_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
return v___x_5028_;
}
}
}
}
v___jp_5031_:
{
lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5033_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5034_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5034_, 0, v_pos_5032_);
lean_ctor_set(v___x_5034_, 1, v___x_5033_);
return v___x_5034_;
}
v___jp_5035_:
{
lean_object* v___x_5039_; lean_object* v___x_5040_; uint8_t v___x_5041_; 
lean_inc(v___y_5038_);
lean_inc_ref(v___y_5037_);
v___x_5039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5039_, 0, v___y_5037_);
lean_ctor_set(v___x_5039_, 1, v___y_5038_);
v___x_5040_ = lean_byte_array_size(v___y_5037_);
v___x_5041_ = lean_nat_dec_lt(v___y_5038_, v___x_5040_);
if (v___x_5041_ == 0)
{
lean_dec(v___y_5038_);
lean_dec_ref(v___y_5037_);
v_pos_5002_ = v___x_5039_;
v_res_5003_ = v___y_5036_;
goto v___jp_5001_;
}
else
{
uint8_t v___x_5042_; uint32_t v___x_5043_; uint32_t v___x_5044_; uint8_t v___x_5045_; 
v___x_5042_ = lean_byte_array_fget(v___y_5037_, v___y_5038_);
lean_dec(v___y_5038_);
lean_dec_ref(v___y_5037_);
v___x_5043_ = lean_uint8_to_uint32(v___x_5042_);
v___x_5044_ = 32;
v___x_5045_ = lean_uint32_dec_eq(v___x_5043_, v___x_5044_);
if (v___x_5045_ == 0)
{
uint32_t v___x_5046_; uint8_t v___x_5047_; 
v___x_5046_ = 9;
v___x_5047_ = lean_uint32_dec_eq(v___x_5043_, v___x_5046_);
if (v___x_5047_ == 0)
{
v_pos_5002_ = v___x_5039_;
v_res_5003_ = v___y_5036_;
goto v___jp_5001_;
}
else
{
lean_dec(v___y_5036_);
v_pos_5032_ = v___x_5039_;
goto v___jp_5031_;
}
}
else
{
lean_dec(v___y_5036_);
v_pos_5032_ = v___x_5039_;
goto v___jp_5031_;
}
}
}
v___jp_5048_:
{
lean_object* v___x_5053_; uint8_t v___x_5054_; 
v___x_5053_ = lean_byte_array_size(v___y_5051_);
v___x_5054_ = lean_nat_dec_le(v___x_5053_, v___y_5052_);
if (v___x_5054_ == 0)
{
lean_dec(v___y_5050_);
v___y_5036_ = v___y_5049_;
v___y_5037_ = v___y_5051_;
v___y_5038_ = v___y_5052_;
goto v___jp_5035_;
}
else
{
uint8_t v___x_5055_; 
v___x_5055_ = lean_nat_dec_lt(v___y_5052_, v___y_5050_);
lean_dec(v___y_5050_);
if (v___x_5055_ == 0)
{
v___y_5036_ = v___y_5049_;
v___y_5037_ = v___y_5051_;
v___y_5038_ = v___y_5052_;
goto v___jp_5035_;
}
else
{
lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; 
lean_dec(v___y_5049_);
v___x_5056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5056_, 0, v___y_5051_);
lean_ctor_set(v___x_5056_, 1, v___y_5052_);
v___x_5057_ = lean_box(0);
v___x_5058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5058_, 0, v___x_5056_);
lean_ctor_set(v___x_5058_, 1, v___x_5057_);
return v___x_5058_;
}
}
}
v___jp_5059_:
{
uint8_t v___x_5065_; 
v___x_5065_ = lean_nat_dec_le(v___y_5063_, v___y_5064_);
if (v___x_5065_ == 0)
{
lean_dec(v___y_5064_);
v___y_5049_ = v___y_5060_;
v___y_5050_ = v___y_5061_;
v___y_5051_ = v___y_5062_;
v___y_5052_ = v___y_5063_;
goto v___jp_5048_;
}
else
{
lean_object* v___x_5066_; uint8_t v___x_5067_; 
v___x_5066_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5067_ = lean_nat_dec_lt(v___y_5064_, v___x_5066_);
if (v___x_5067_ == 0)
{
lean_dec(v___y_5064_);
v___y_5049_ = v___y_5060_;
v___y_5050_ = v___y_5061_;
v___y_5051_ = v___y_5062_;
v___y_5052_ = v___y_5063_;
goto v___jp_5048_;
}
else
{
size_t v___x_5068_; size_t v___x_5069_; size_t v___x_5070_; lean_object* v___x_5071_; 
v___x_5068_ = lean_usize_of_nat(v___y_5063_);
lean_dec(v___y_5063_);
v___x_5069_ = lean_usize_of_nat(v___y_5064_);
lean_dec(v___y_5064_);
v___x_5070_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5062_, v___x_5068_, v___x_5069_);
v___x_5071_ = lean_usize_to_nat(v___x_5070_);
v___y_5049_ = v___y_5060_;
v___y_5050_ = v___y_5061_;
v___y_5051_ = v___y_5062_;
v___y_5052_ = v___x_5071_;
goto v___jp_5048_;
}
}
}
v___jp_5072_:
{
lean_object* v___x_5074_; lean_object* v___x_5075_; 
v___x_5074_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5075_, 0, v_pos_5073_);
lean_ctor_set(v___x_5075_, 1, v___x_5074_);
return v___x_5075_;
}
v___jp_5078_:
{
lean_object* v_stop_5082_; lean_object* v___x_5083_; uint8_t v___x_5084_; 
v_stop_5082_ = lean_nat_add(v_idx_5080_, v_maxSpaceSequence_5077_);
v___x_5083_ = lean_byte_array_size(v_array_5079_);
v___x_5084_ = lean_nat_dec_le(v_stop_5082_, v___x_5083_);
if (v___x_5084_ == 0)
{
v___y_5060_ = v_res_5081_;
v___y_5061_ = v_stop_5082_;
v___y_5062_ = v_array_5079_;
v___y_5063_ = v_idx_5080_;
v___y_5064_ = v___x_5083_;
goto v___jp_5059_;
}
else
{
lean_inc(v_stop_5082_);
v___y_5060_ = v_res_5081_;
v___y_5061_ = v_stop_5082_;
v___y_5062_ = v_array_5079_;
v___y_5063_ = v_idx_5080_;
v___y_5064_ = v_stop_5082_;
goto v___jp_5059_;
}
}
v___jp_5085_:
{
lean_object* v_array_5090_; lean_object* v_idx_5091_; lean_object* v___x_5092_; lean_object* v___x_5093_; 
v_array_5090_ = lean_ctor_get(v___y_5086_, 0);
lean_inc_ref(v_array_5090_);
v_idx_5091_ = lean_ctor_get(v___y_5086_, 1);
lean_inc(v_idx_5091_);
lean_dec_ref(v___y_5086_);
v___x_5092_ = l_ByteArray_toByteSlice(v___y_5087_, v_lower_5088_, v_upper_5089_);
v___x_5093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5093_, 0, v___x_5092_);
v_array_5079_ = v_array_5090_;
v_idx_5080_ = v_idx_5091_;
v_res_5081_ = v___x_5093_;
goto v___jp_5078_;
}
v___jp_5094_:
{
uint8_t v___x_5100_; 
v___x_5100_ = lean_nat_dec_le(v___y_5098_, v___y_5097_);
if (v___x_5100_ == 0)
{
lean_dec(v___y_5098_);
v___y_5086_ = v___y_5096_;
v___y_5087_ = v___y_5095_;
v_lower_5088_ = v___y_5099_;
v_upper_5089_ = v___y_5097_;
goto v___jp_5085_;
}
else
{
lean_dec(v___y_5097_);
v___y_5086_ = v___y_5096_;
v___y_5087_ = v___y_5095_;
v_lower_5088_ = v___y_5099_;
v_upper_5089_ = v___y_5098_;
goto v___jp_5085_;
}
}
v___jp_5101_:
{
lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; uint8_t v___x_5108_; 
lean_inc(v___y_5104_);
lean_inc_ref(v___y_5103_);
v___x_5105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5105_, 0, v___y_5103_);
lean_ctor_set(v___x_5105_, 1, v___y_5104_);
v___x_5106_ = lean_unsigned_to_nat(0u);
v___x_5107_ = lean_byte_array_size(v___y_5103_);
v___x_5108_ = lean_nat_dec_le(v___y_5102_, v___x_5106_);
if (v___x_5108_ == 0)
{
v___y_5095_ = v___y_5103_;
v___y_5096_ = v___x_5105_;
v___y_5097_ = v___x_5107_;
v___y_5098_ = v___y_5104_;
v___y_5099_ = v___y_5102_;
goto v___jp_5094_;
}
else
{
lean_dec(v___y_5102_);
v___y_5095_ = v___y_5103_;
v___y_5096_ = v___x_5105_;
v___y_5097_ = v___x_5107_;
v___y_5098_ = v___y_5104_;
v___y_5099_ = v___x_5106_;
goto v___jp_5094_;
}
}
v___jp_5109_:
{
lean_object* v___x_5114_; uint8_t v___x_5115_; 
v___x_5114_ = lean_byte_array_size(v___y_5111_);
v___x_5115_ = lean_nat_dec_le(v___x_5114_, v___y_5113_);
if (v___x_5115_ == 0)
{
lean_dec(v___y_5112_);
v___y_5102_ = v___y_5110_;
v___y_5103_ = v___y_5111_;
v___y_5104_ = v___y_5113_;
goto v___jp_5101_;
}
else
{
uint8_t v___x_5116_; 
v___x_5116_ = lean_nat_dec_lt(v___y_5113_, v___y_5112_);
lean_dec(v___y_5112_);
if (v___x_5116_ == 0)
{
v___y_5102_ = v___y_5110_;
v___y_5103_ = v___y_5111_;
v___y_5104_ = v___y_5113_;
goto v___jp_5101_;
}
else
{
uint8_t v___x_5117_; 
v___x_5117_ = lean_nat_dec_eq(v___y_5110_, v___y_5113_);
lean_dec(v___y_5110_);
if (v___x_5117_ == 0)
{
lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; 
v___x_5118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5118_, 0, v___y_5111_);
lean_ctor_set(v___x_5118_, 1, v___y_5113_);
v___x_5119_ = lean_box(0);
v___x_5120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5120_, 0, v___x_5118_);
lean_ctor_set(v___x_5120_, 1, v___x_5119_);
return v___x_5120_;
}
else
{
lean_object* v___x_5121_; 
v___x_5121_ = lean_box(0);
v_array_5079_ = v___y_5111_;
v_idx_5080_ = v___y_5113_;
v_res_5081_ = v___x_5121_;
goto v___jp_5078_;
}
}
}
}
v___jp_5122_:
{
uint8_t v___x_5127_; 
v___x_5127_ = lean_nat_dec_le(v___y_5123_, v___y_5126_);
if (v___x_5127_ == 0)
{
lean_dec(v___y_5126_);
lean_inc(v___y_5123_);
v___y_5110_ = v___y_5123_;
v___y_5111_ = v___y_5124_;
v___y_5112_ = v___y_5125_;
v___y_5113_ = v___y_5123_;
goto v___jp_5109_;
}
else
{
lean_object* v___x_5128_; uint8_t v___x_5129_; 
v___x_5128_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5129_ = lean_nat_dec_lt(v___y_5126_, v___x_5128_);
if (v___x_5129_ == 0)
{
lean_dec(v___y_5126_);
lean_inc(v___y_5123_);
v___y_5110_ = v___y_5123_;
v___y_5111_ = v___y_5124_;
v___y_5112_ = v___y_5125_;
v___y_5113_ = v___y_5123_;
goto v___jp_5109_;
}
else
{
size_t v___x_5130_; size_t v___x_5131_; size_t v___x_5132_; lean_object* v___x_5133_; 
v___x_5130_ = lean_usize_of_nat(v___y_5123_);
v___x_5131_ = lean_usize_of_nat(v___y_5126_);
lean_dec(v___y_5126_);
v___x_5132_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_5124_, v___x_5130_, v___x_5131_);
v___x_5133_ = lean_usize_to_nat(v___x_5132_);
v___y_5110_ = v___y_5123_;
v___y_5111_ = v___y_5124_;
v___y_5112_ = v___y_5125_;
v___y_5113_ = v___x_5133_;
goto v___jp_5109_;
}
}
}
v___jp_5134_:
{
lean_object* v_stop_5137_; lean_object* v___x_5138_; uint8_t v___x_5139_; 
v_stop_5137_ = lean_nat_add(v_idx_5136_, v_maxHeaderValueLength_5076_);
v___x_5138_ = lean_byte_array_size(v_array_5135_);
v___x_5139_ = lean_nat_dec_le(v_stop_5137_, v___x_5138_);
if (v___x_5139_ == 0)
{
v___y_5123_ = v_idx_5136_;
v___y_5124_ = v_array_5135_;
v___y_5125_ = v_stop_5137_;
v___y_5126_ = v___x_5138_;
goto v___jp_5122_;
}
else
{
lean_inc(v_stop_5137_);
v___y_5123_ = v_idx_5136_;
v___y_5124_ = v_array_5135_;
v___y_5125_ = v_stop_5137_;
v___y_5126_ = v_stop_5137_;
goto v___jp_5122_;
}
}
v_resetjp_5142_:
{
lean_object* v___y_5146_; lean_object* v_stop_5158_; lean_object* v___y_5160_; lean_object* v___y_5168_; lean_object* v___x_5176_; uint8_t v___x_5177_; 
v_stop_5158_ = lean_nat_add(v_idx_5141_, v_maxSpaceSequence_5077_);
v___x_5176_ = lean_byte_array_size(v_array_5140_);
v___x_5177_ = lean_nat_dec_le(v_stop_5158_, v___x_5176_);
if (v___x_5177_ == 0)
{
v___y_5168_ = v___x_5176_;
goto v___jp_5167_;
}
else
{
lean_inc(v_stop_5158_);
v___y_5168_ = v_stop_5158_;
goto v___jp_5167_;
}
v___jp_5145_:
{
lean_object* v___x_5147_; uint8_t v___x_5148_; 
v___x_5147_ = lean_byte_array_size(v_array_5140_);
v___x_5148_ = lean_nat_dec_lt(v___y_5146_, v___x_5147_);
if (v___x_5148_ == 0)
{
lean_del_object(v___x_5143_);
v_array_5135_ = v_array_5140_;
v_idx_5136_ = v___y_5146_;
goto v___jp_5134_;
}
else
{
lean_object* v___x_5150_; 
lean_inc(v___y_5146_);
lean_inc_ref(v_array_5140_);
if (v_isShared_5144_ == 0)
{
lean_ctor_set(v___x_5143_, 1, v___y_5146_);
v___x_5150_ = v___x_5143_;
goto v_reusejp_5149_;
}
else
{
lean_object* v_reuseFailAlloc_5157_; 
v_reuseFailAlloc_5157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5157_, 0, v_array_5140_);
lean_ctor_set(v_reuseFailAlloc_5157_, 1, v___y_5146_);
v___x_5150_ = v_reuseFailAlloc_5157_;
goto v_reusejp_5149_;
}
v_reusejp_5149_:
{
uint8_t v___x_5151_; uint32_t v___x_5152_; uint32_t v___x_5153_; uint8_t v___x_5154_; 
v___x_5151_ = lean_byte_array_fget(v_array_5140_, v___y_5146_);
v___x_5152_ = lean_uint8_to_uint32(v___x_5151_);
v___x_5153_ = 32;
v___x_5154_ = lean_uint32_dec_eq(v___x_5152_, v___x_5153_);
if (v___x_5154_ == 0)
{
uint32_t v___x_5155_; uint8_t v___x_5156_; 
v___x_5155_ = 9;
v___x_5156_ = lean_uint32_dec_eq(v___x_5152_, v___x_5155_);
if (v___x_5156_ == 0)
{
lean_dec_ref(v___x_5150_);
v_array_5135_ = v_array_5140_;
v_idx_5136_ = v___y_5146_;
goto v___jp_5134_;
}
else
{
lean_dec(v___y_5146_);
lean_dec_ref(v_array_5140_);
v_pos_5073_ = v___x_5150_;
goto v___jp_5072_;
}
}
else
{
lean_dec(v___y_5146_);
lean_dec_ref(v_array_5140_);
v_pos_5073_ = v___x_5150_;
goto v___jp_5072_;
}
}
}
}
v___jp_5159_:
{
lean_object* v___x_5161_; uint8_t v___x_5162_; 
v___x_5161_ = lean_byte_array_size(v_array_5140_);
v___x_5162_ = lean_nat_dec_le(v___x_5161_, v___y_5160_);
if (v___x_5162_ == 0)
{
lean_dec(v_stop_5158_);
v___y_5146_ = v___y_5160_;
goto v___jp_5145_;
}
else
{
uint8_t v___x_5163_; 
v___x_5163_ = lean_nat_dec_lt(v___y_5160_, v_stop_5158_);
lean_dec(v_stop_5158_);
if (v___x_5163_ == 0)
{
v___y_5146_ = v___y_5160_;
goto v___jp_5145_;
}
else
{
lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; 
lean_del_object(v___x_5143_);
v___x_5164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5164_, 0, v_array_5140_);
lean_ctor_set(v___x_5164_, 1, v___y_5160_);
v___x_5165_ = lean_box(0);
v___x_5166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5166_, 0, v___x_5164_);
lean_ctor_set(v___x_5166_, 1, v___x_5165_);
return v___x_5166_;
}
}
}
v___jp_5167_:
{
uint8_t v___x_5169_; 
v___x_5169_ = lean_nat_dec_le(v_idx_5141_, v___y_5168_);
if (v___x_5169_ == 0)
{
lean_dec(v___y_5168_);
v___y_5160_ = v_idx_5141_;
goto v___jp_5159_;
}
else
{
lean_object* v___x_5170_; uint8_t v___x_5171_; 
v___x_5170_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5171_ = lean_nat_dec_lt(v___y_5168_, v___x_5170_);
if (v___x_5171_ == 0)
{
lean_dec(v___y_5168_);
v___y_5160_ = v_idx_5141_;
goto v___jp_5159_;
}
else
{
size_t v___x_5172_; size_t v___x_5173_; size_t v___x_5174_; lean_object* v___x_5175_; 
v___x_5172_ = lean_usize_of_nat(v_idx_5141_);
lean_dec(v_idx_5141_);
v___x_5173_ = lean_usize_of_nat(v___y_5168_);
lean_dec(v___y_5168_);
v___x_5174_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5140_, v___x_5172_, v___x_5173_);
v___x_5175_ = lean_usize_to_nat(v___x_5174_);
v___y_5160_ = v___x_5175_;
goto v___jp_5159_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object* v_limits_5179_, lean_object* v_a_5180_){
_start:
{
lean_object* v_res_5181_; 
v_res_5181_ = l_Std_Http_Protocol_H1_parseObsFoldContinuation(v_limits_5179_, v_a_5180_);
lean_dec_ref(v_limits_5179_);
return v_res_5181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object* v_a_5186_){
_start:
{
lean_object* v_array_5187_; lean_object* v_idx_5188_; lean_object* v___x_5189_; uint8_t v___x_5190_; 
v_array_5187_ = lean_ctor_get(v_a_5186_, 0);
v_idx_5188_ = lean_ctor_get(v_a_5186_, 1);
v___x_5189_ = lean_byte_array_size(v_array_5187_);
v___x_5190_ = lean_nat_dec_lt(v_idx_5188_, v___x_5189_);
if (v___x_5190_ == 0)
{
lean_object* v___x_5191_; lean_object* v___x_5192_; 
v___x_5191_ = lean_box(0);
v___x_5192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5192_, 0, v_a_5186_);
lean_ctor_set(v___x_5192_, 1, v___x_5191_);
return v___x_5192_;
}
else
{
uint8_t v___x_5193_; uint8_t v_got_5194_; uint8_t v___x_5195_; 
v___x_5193_ = 92;
v_got_5194_ = lean_byte_array_fget(v_array_5187_, v_idx_5188_);
v___x_5195_ = lean_uint8_dec_eq(v_got_5194_, v___x_5193_);
if (v___x_5195_ == 0)
{
lean_object* v___x_5196_; lean_object* v___x_5197_; 
v___x_5196_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1));
v___x_5197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5197_, 0, v_a_5186_);
lean_ctor_set(v___x_5197_, 1, v___x_5196_);
return v___x_5197_;
}
else
{
lean_object* v___x_5199_; uint8_t v_isShared_5200_; uint8_t v_isSharedCheck_5231_; 
lean_inc(v_idx_5188_);
lean_inc_ref(v_array_5187_);
v_isSharedCheck_5231_ = !lean_is_exclusive(v_a_5186_);
if (v_isSharedCheck_5231_ == 0)
{
lean_object* v_unused_5232_; lean_object* v_unused_5233_; 
v_unused_5232_ = lean_ctor_get(v_a_5186_, 1);
lean_dec(v_unused_5232_);
v_unused_5233_ = lean_ctor_get(v_a_5186_, 0);
lean_dec(v_unused_5233_);
v___x_5199_ = v_a_5186_;
v_isShared_5200_ = v_isSharedCheck_5231_;
goto v_resetjp_5198_;
}
else
{
lean_dec(v_a_5186_);
v___x_5199_ = lean_box(0);
v_isShared_5200_ = v_isSharedCheck_5231_;
goto v_resetjp_5198_;
}
v_resetjp_5198_:
{
lean_object* v___x_5201_; lean_object* v___x_5202_; uint8_t v___x_5203_; 
v___x_5201_ = lean_unsigned_to_nat(1u);
v___x_5202_ = lean_nat_add(v_idx_5188_, v___x_5201_);
lean_dec(v_idx_5188_);
v___x_5203_ = lean_nat_dec_lt(v___x_5202_, v___x_5189_);
if (v___x_5203_ == 0)
{
lean_object* v___x_5205_; 
if (v_isShared_5200_ == 0)
{
lean_ctor_set(v___x_5199_, 1, v___x_5202_);
v___x_5205_ = v___x_5199_;
goto v_reusejp_5204_;
}
else
{
lean_object* v_reuseFailAlloc_5208_; 
v_reuseFailAlloc_5208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5208_, 0, v_array_5187_);
lean_ctor_set(v_reuseFailAlloc_5208_, 1, v___x_5202_);
v___x_5205_ = v_reuseFailAlloc_5208_;
goto v_reusejp_5204_;
}
v_reusejp_5204_:
{
lean_object* v___x_5206_; lean_object* v___x_5207_; 
v___x_5206_ = lean_box(0);
v___x_5207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5207_, 0, v___x_5205_);
lean_ctor_set(v___x_5207_, 1, v___x_5206_);
return v___x_5207_;
}
}
else
{
uint8_t v___x_5209_; lean_object* v___x_5210_; lean_object* v___x_5212_; 
v___x_5209_ = lean_byte_array_fget(v_array_5187_, v___x_5202_);
v___x_5210_ = lean_nat_add(v___x_5202_, v___x_5201_);
lean_dec(v___x_5202_);
if (v_isShared_5200_ == 0)
{
lean_ctor_set(v___x_5199_, 1, v___x_5210_);
v___x_5212_ = v___x_5199_;
goto v_reusejp_5211_;
}
else
{
lean_object* v_reuseFailAlloc_5230_; 
v_reuseFailAlloc_5230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5230_, 0, v_array_5187_);
lean_ctor_set(v_reuseFailAlloc_5230_, 1, v___x_5210_);
v___x_5212_ = v_reuseFailAlloc_5230_;
goto v_reusejp_5211_;
}
v_reusejp_5211_:
{
lean_object* v___x_5213_; lean_object* v___x_5214_; uint32_t v___x_5215_; uint32_t v___x_5222_; uint8_t v___x_5223_; 
v___x_5213_ = lean_box(v___x_5209_);
lean_inc_ref(v___x_5212_);
v___x_5214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5214_, 0, v___x_5212_);
lean_ctor_set(v___x_5214_, 1, v___x_5213_);
v___x_5215_ = lean_uint8_to_uint32(v___x_5209_);
v___x_5222_ = 9;
v___x_5223_ = lean_uint32_dec_eq(v___x_5215_, v___x_5222_);
if (v___x_5223_ == 0)
{
uint32_t v___x_5224_; uint8_t v___x_5225_; 
v___x_5224_ = 32;
v___x_5225_ = lean_uint32_dec_eq(v___x_5215_, v___x_5224_);
if (v___x_5225_ == 0)
{
uint32_t v___x_5226_; uint8_t v___x_5227_; 
v___x_5226_ = 33;
v___x_5227_ = lean_uint32_dec_le(v___x_5226_, v___x_5215_);
if (v___x_5227_ == 0)
{
lean_dec_ref_known(v___x_5214_, 2);
goto v___jp_5216_;
}
else
{
uint32_t v___x_5228_; uint8_t v___x_5229_; 
v___x_5228_ = 126;
v___x_5229_ = lean_uint32_dec_le(v___x_5215_, v___x_5228_);
if (v___x_5229_ == 0)
{
lean_dec_ref_known(v___x_5214_, 2);
goto v___jp_5216_;
}
else
{
lean_dec_ref(v___x_5212_);
return v___x_5214_;
}
}
}
else
{
lean_dec_ref(v___x_5212_);
return v___x_5214_;
}
}
else
{
lean_dec_ref(v___x_5212_);
return v___x_5214_;
}
v___jp_5216_:
{
lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; 
v___x_5217_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5218_ = l_Char_quote(v___x_5215_);
v___x_5219_ = lean_string_append(v___x_5217_, v___x_5218_);
lean_dec_ref(v___x_5218_);
v___x_5220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5220_, 0, v___x_5219_);
v___x_5221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5221_, 0, v___x_5212_);
lean_ctor_set(v___x_5221_, 1, v___x_5220_);
return v___x_5221_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object* v_maxLength_5238_, lean_object* v_buf_5239_, lean_object* v_length_5240_, lean_object* v_a_5241_){
_start:
{
lean_object* v_array_5242_; lean_object* v_idx_5243_; lean_object* v___x_5244_; uint8_t v___x_5245_; 
v_array_5242_ = lean_ctor_get(v_a_5241_, 0);
v_idx_5243_ = lean_ctor_get(v_a_5241_, 1);
v___x_5244_ = lean_byte_array_size(v_array_5242_);
v___x_5245_ = lean_nat_dec_lt(v_idx_5243_, v___x_5244_);
if (v___x_5245_ == 0)
{
lean_object* v___x_5246_; lean_object* v___x_5247_; 
lean_dec(v_length_5240_);
lean_dec_ref(v_buf_5239_);
v___x_5246_ = lean_box(0);
v___x_5247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5247_, 0, v_a_5241_);
lean_ctor_set(v___x_5247_, 1, v___x_5246_);
return v___x_5247_;
}
else
{
lean_object* v___x_5249_; uint8_t v_isShared_5250_; uint8_t v_isSharedCheck_5324_; 
lean_inc(v_idx_5243_);
lean_inc_ref(v_array_5242_);
v_isSharedCheck_5324_ = !lean_is_exclusive(v_a_5241_);
if (v_isSharedCheck_5324_ == 0)
{
lean_object* v_unused_5325_; lean_object* v_unused_5326_; 
v_unused_5325_ = lean_ctor_get(v_a_5241_, 1);
lean_dec(v_unused_5325_);
v_unused_5326_ = lean_ctor_get(v_a_5241_, 0);
lean_dec(v_unused_5326_);
v___x_5249_ = v_a_5241_;
v_isShared_5250_ = v_isSharedCheck_5324_;
goto v_resetjp_5248_;
}
else
{
lean_dec(v_a_5241_);
v___x_5249_ = lean_box(0);
v_isShared_5250_ = v_isSharedCheck_5324_;
goto v_resetjp_5248_;
}
v_resetjp_5248_:
{
uint8_t v_c_5251_; lean_object* v___x_5252_; lean_object* v___x_5253_; lean_object* v_it_x27_5255_; 
v_c_5251_ = lean_byte_array_fget(v_array_5242_, v_idx_5243_);
v___x_5252_ = lean_unsigned_to_nat(1u);
v___x_5253_ = lean_nat_add(v_idx_5243_, v___x_5252_);
lean_dec(v_idx_5243_);
lean_inc(v___x_5253_);
lean_inc_ref(v_array_5242_);
if (v_isShared_5250_ == 0)
{
lean_ctor_set(v___x_5249_, 1, v___x_5253_);
v_it_x27_5255_ = v___x_5249_;
goto v_reusejp_5254_;
}
else
{
lean_object* v_reuseFailAlloc_5323_; 
v_reuseFailAlloc_5323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5323_, 0, v_array_5242_);
lean_ctor_set(v_reuseFailAlloc_5323_, 1, v___x_5253_);
v_it_x27_5255_ = v_reuseFailAlloc_5323_;
goto v_reusejp_5254_;
}
v_reusejp_5254_:
{
uint8_t v___x_5272_; uint8_t v___x_5273_; 
v___x_5272_ = 34;
v___x_5273_ = lean_uint8_dec_eq(v_c_5251_, v___x_5272_);
if (v___x_5273_ == 0)
{
uint8_t v___x_5274_; uint8_t v___x_5275_; 
v___x_5274_ = 92;
v___x_5275_ = lean_uint8_dec_eq(v_c_5251_, v___x_5274_);
if (v___x_5275_ == 0)
{
uint32_t v___x_5276_; uint32_t v___x_5282_; uint8_t v___x_5283_; 
lean_dec(v___x_5253_);
lean_dec_ref(v_array_5242_);
v___x_5276_ = lean_uint8_to_uint32(v_c_5251_);
v___x_5282_ = 9;
v___x_5283_ = lean_uint32_dec_eq(v___x_5276_, v___x_5282_);
if (v___x_5283_ == 0)
{
uint32_t v___x_5284_; uint8_t v___x_5285_; 
v___x_5284_ = 32;
v___x_5285_ = lean_uint32_dec_eq(v___x_5276_, v___x_5284_);
if (v___x_5285_ == 0)
{
uint32_t v___x_5286_; uint8_t v___x_5287_; 
v___x_5286_ = 33;
v___x_5287_ = lean_uint32_dec_eq(v___x_5276_, v___x_5286_);
if (v___x_5287_ == 0)
{
uint32_t v___x_5288_; uint8_t v___x_5289_; 
v___x_5288_ = 35;
v___x_5289_ = lean_uint32_dec_le(v___x_5288_, v___x_5276_);
if (v___x_5289_ == 0)
{
goto v___jp_5277_;
}
else
{
uint32_t v___x_5290_; uint8_t v___x_5291_; 
v___x_5290_ = 91;
v___x_5291_ = lean_uint32_dec_le(v___x_5276_, v___x_5290_);
if (v___x_5291_ == 0)
{
goto v___jp_5277_;
}
else
{
goto v___jp_5256_;
}
}
}
else
{
goto v___jp_5256_;
}
}
else
{
goto v___jp_5256_;
}
}
else
{
goto v___jp_5256_;
}
v___jp_5277_:
{
uint32_t v___x_5278_; uint8_t v___x_5279_; 
v___x_5278_ = 93;
v___x_5279_ = lean_uint32_dec_le(v___x_5278_, v___x_5276_);
if (v___x_5279_ == 0)
{
goto v___jp_5263_;
}
else
{
uint32_t v___x_5280_; uint8_t v___x_5281_; 
v___x_5280_ = 126;
v___x_5281_ = lean_uint32_dec_le(v___x_5276_, v___x_5280_);
if (v___x_5281_ == 0)
{
goto v___jp_5263_;
}
else
{
goto v___jp_5256_;
}
}
}
}
else
{
uint8_t v___x_5292_; 
v___x_5292_ = lean_nat_dec_lt(v___x_5253_, v___x_5244_);
if (v___x_5292_ == 0)
{
lean_object* v___x_5293_; lean_object* v___x_5294_; 
lean_dec(v___x_5253_);
lean_dec_ref(v_array_5242_);
lean_dec(v_length_5240_);
lean_dec_ref(v_buf_5239_);
v___x_5293_ = lean_box(0);
v___x_5294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5294_, 0, v_it_x27_5255_);
lean_ctor_set(v___x_5294_, 1, v___x_5293_);
return v___x_5294_;
}
else
{
uint8_t v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; uint32_t v___x_5305_; uint32_t v___x_5314_; uint8_t v___x_5315_; 
lean_dec_ref(v_it_x27_5255_);
v___x_5295_ = lean_byte_array_fget(v_array_5242_, v___x_5253_);
v___x_5296_ = lean_nat_add(v___x_5253_, v___x_5252_);
lean_dec(v___x_5253_);
v___x_5297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5297_, 0, v_array_5242_);
lean_ctor_set(v___x_5297_, 1, v___x_5296_);
v___x_5305_ = lean_uint8_to_uint32(v___x_5295_);
v___x_5314_ = 9;
v___x_5315_ = lean_uint32_dec_eq(v___x_5305_, v___x_5314_);
if (v___x_5315_ == 0)
{
uint32_t v___x_5316_; uint8_t v___x_5317_; 
v___x_5316_ = 32;
v___x_5317_ = lean_uint32_dec_eq(v___x_5305_, v___x_5316_);
if (v___x_5317_ == 0)
{
uint32_t v___x_5318_; uint8_t v___x_5319_; 
v___x_5318_ = 33;
v___x_5319_ = lean_uint32_dec_le(v___x_5318_, v___x_5305_);
if (v___x_5319_ == 0)
{
goto v___jp_5306_;
}
else
{
uint32_t v___x_5320_; uint8_t v___x_5321_; 
v___x_5320_ = 126;
v___x_5321_ = lean_uint32_dec_le(v___x_5305_, v___x_5320_);
if (v___x_5321_ == 0)
{
goto v___jp_5306_;
}
else
{
goto v___jp_5298_;
}
}
}
else
{
goto v___jp_5298_;
}
}
else
{
goto v___jp_5298_;
}
v___jp_5298_:
{
lean_object* v___x_5299_; uint8_t v___x_5300_; 
v___x_5299_ = lean_nat_add(v_length_5240_, v___x_5252_);
lean_dec(v_length_5240_);
v___x_5300_ = lean_nat_dec_lt(v_maxLength_5238_, v___x_5299_);
if (v___x_5300_ == 0)
{
lean_object* v___x_5301_; 
v___x_5301_ = lean_byte_array_push(v_buf_5239_, v___x_5295_);
v_buf_5239_ = v___x_5301_;
v_length_5240_ = v___x_5299_;
v_a_5241_ = v___x_5297_;
goto _start;
}
else
{
lean_object* v___x_5303_; lean_object* v___x_5304_; 
lean_dec(v___x_5299_);
lean_dec_ref(v_buf_5239_);
v___x_5303_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5304_, 0, v___x_5297_);
lean_ctor_set(v___x_5304_, 1, v___x_5303_);
return v___x_5304_;
}
}
v___jp_5306_:
{
uint8_t v___x_5307_; uint8_t v___x_5308_; 
v___x_5307_ = 128;
v___x_5308_ = lean_uint8_dec_le(v___x_5307_, v___x_5295_);
if (v___x_5308_ == 0)
{
lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; lean_object* v___x_5313_; 
lean_dec(v_length_5240_);
lean_dec_ref(v_buf_5239_);
v___x_5309_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5310_ = l_Char_quote(v___x_5305_);
v___x_5311_ = lean_string_append(v___x_5309_, v___x_5310_);
lean_dec_ref(v___x_5310_);
v___x_5312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5312_, 0, v___x_5311_);
v___x_5313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5313_, 0, v___x_5297_);
lean_ctor_set(v___x_5313_, 1, v___x_5312_);
return v___x_5313_;
}
else
{
goto v___jp_5298_;
}
}
}
}
}
else
{
lean_object* v___x_5322_; 
lean_dec(v___x_5253_);
lean_dec_ref(v_array_5242_);
lean_dec(v_length_5240_);
v___x_5322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5322_, 0, v_it_x27_5255_);
lean_ctor_set(v___x_5322_, 1, v_buf_5239_);
return v___x_5322_;
}
v___jp_5256_:
{
lean_object* v___x_5257_; uint8_t v___x_5258_; 
v___x_5257_ = lean_nat_add(v_length_5240_, v___x_5252_);
lean_dec(v_length_5240_);
v___x_5258_ = lean_nat_dec_lt(v_maxLength_5238_, v___x_5257_);
if (v___x_5258_ == 0)
{
lean_object* v___x_5259_; 
v___x_5259_ = lean_byte_array_push(v_buf_5239_, v_c_5251_);
v_buf_5239_ = v___x_5259_;
v_length_5240_ = v___x_5257_;
v_a_5241_ = v_it_x27_5255_;
goto _start;
}
else
{
lean_object* v___x_5261_; lean_object* v___x_5262_; 
lean_dec(v___x_5257_);
lean_dec_ref(v_buf_5239_);
v___x_5261_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5262_, 0, v_it_x27_5255_);
lean_ctor_set(v___x_5262_, 1, v___x_5261_);
return v___x_5262_;
}
}
v___jp_5263_:
{
uint8_t v___x_5264_; uint8_t v___x_5265_; 
v___x_5264_ = 128;
v___x_5265_ = lean_uint8_dec_le(v___x_5264_, v_c_5251_);
if (v___x_5265_ == 0)
{
lean_object* v___x_5266_; uint32_t v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; 
lean_dec(v_length_5240_);
lean_dec_ref(v_buf_5239_);
v___x_5266_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2));
v___x_5267_ = lean_uint8_to_uint32(v_c_5251_);
v___x_5268_ = l_Char_quote(v___x_5267_);
v___x_5269_ = lean_string_append(v___x_5266_, v___x_5268_);
lean_dec_ref(v___x_5268_);
v___x_5270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5270_, 0, v___x_5269_);
v___x_5271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5271_, 0, v_it_x27_5255_);
lean_ctor_set(v___x_5271_, 1, v___x_5270_);
return v___x_5271_;
}
else
{
goto v___jp_5256_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object* v_maxLength_5327_, lean_object* v_buf_5328_, lean_object* v_length_5329_, lean_object* v_a_5330_){
_start:
{
lean_object* v_res_5331_; 
v_res_5331_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5327_, v_buf_5328_, v_length_5329_, v_a_5330_);
lean_dec(v_maxLength_5327_);
return v_res_5331_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object* v_maxLength_5335_, lean_object* v_a_5336_){
_start:
{
lean_object* v_array_5337_; lean_object* v_idx_5338_; lean_object* v___x_5339_; uint8_t v___x_5340_; 
v_array_5337_ = lean_ctor_get(v_a_5336_, 0);
v_idx_5338_ = lean_ctor_get(v_a_5336_, 1);
v___x_5339_ = lean_byte_array_size(v_array_5337_);
v___x_5340_ = lean_nat_dec_lt(v_idx_5338_, v___x_5339_);
if (v___x_5340_ == 0)
{
lean_object* v___x_5341_; lean_object* v___x_5342_; 
v___x_5341_ = lean_box(0);
v___x_5342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5342_, 0, v_a_5336_);
lean_ctor_set(v___x_5342_, 1, v___x_5341_);
return v___x_5342_;
}
else
{
uint8_t v___x_5343_; uint8_t v_got_5344_; uint8_t v___x_5345_; 
v___x_5343_ = 34;
v_got_5344_ = lean_byte_array_fget(v_array_5337_, v_idx_5338_);
v___x_5345_ = lean_uint8_dec_eq(v_got_5344_, v___x_5343_);
if (v___x_5345_ == 0)
{
lean_object* v___x_5346_; lean_object* v___x_5347_; 
v___x_5346_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1));
v___x_5347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5347_, 0, v_a_5336_);
lean_ctor_set(v___x_5347_, 1, v___x_5346_);
return v___x_5347_;
}
else
{
lean_object* v___x_5349_; uint8_t v_isShared_5350_; uint8_t v_isSharedCheck_5359_; 
lean_inc(v_idx_5338_);
lean_inc_ref(v_array_5337_);
v_isSharedCheck_5359_ = !lean_is_exclusive(v_a_5336_);
if (v_isSharedCheck_5359_ == 0)
{
lean_object* v_unused_5360_; lean_object* v_unused_5361_; 
v_unused_5360_ = lean_ctor_get(v_a_5336_, 1);
lean_dec(v_unused_5360_);
v_unused_5361_ = lean_ctor_get(v_a_5336_, 0);
lean_dec(v_unused_5361_);
v___x_5349_ = v_a_5336_;
v_isShared_5350_ = v_isSharedCheck_5359_;
goto v_resetjp_5348_;
}
else
{
lean_dec(v_a_5336_);
v___x_5349_ = lean_box(0);
v_isShared_5350_ = v_isSharedCheck_5359_;
goto v_resetjp_5348_;
}
v_resetjp_5348_:
{
lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5354_; 
v___x_5351_ = lean_unsigned_to_nat(1u);
v___x_5352_ = lean_nat_add(v_idx_5338_, v___x_5351_);
lean_dec(v_idx_5338_);
if (v_isShared_5350_ == 0)
{
lean_ctor_set(v___x_5349_, 1, v___x_5352_);
v___x_5354_ = v___x_5349_;
goto v_reusejp_5353_;
}
else
{
lean_object* v_reuseFailAlloc_5358_; 
v_reuseFailAlloc_5358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5358_, 0, v_array_5337_);
lean_ctor_set(v_reuseFailAlloc_5358_, 1, v___x_5352_);
v___x_5354_ = v_reuseFailAlloc_5358_;
goto v_reusejp_5353_;
}
v_reusejp_5353_:
{
lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; 
v___x_5355_ = l_ByteArray_empty;
v___x_5356_ = lean_unsigned_to_nat(0u);
v___x_5357_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5335_, v___x_5355_, v___x_5356_, v___x_5354_);
return v___x_5357_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object* v_maxLength_5362_, lean_object* v_a_5363_){
_start:
{
lean_object* v_res_5364_; 
v_res_5364_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxLength_5362_, v_a_5363_);
lean_dec(v_maxLength_5362_);
return v_res_5364_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object* v_limits_5374_, lean_object* v_a_5375_){
_start:
{
lean_object* v_pos_5377_; lean_object* v_pos_5381_; lean_object* v___y_5385_; lean_object* v_pos_5386_; lean_object* v___y_5392_; lean_object* v___y_5396_; lean_object* v_pos_5397_; lean_object* v_res_5398_; lean_object* v___y_5426_; lean_object* v___y_5427_; lean_object* v___y_5428_; lean_object* v_lower_5429_; lean_object* v_upper_5430_; lean_object* v___y_5438_; lean_object* v___y_5439_; lean_object* v___y_5440_; lean_object* v___y_5441_; lean_object* v___y_5442_; lean_object* v___y_5443_; lean_object* v___y_5446_; lean_object* v___y_5447_; lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5459_; lean_object* v___y_5460_; lean_object* v___y_5461_; lean_object* v___y_5462_; lean_object* v___y_5463_; lean_object* v___y_5464_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5474_; lean_object* v___y_5475_; lean_object* v___y_5476_; lean_object* v___y_5477_; lean_object* v_pos_5486_; lean_object* v_maxSpaceSequence_5489_; lean_object* v_maxChunkExtNameLength_5490_; lean_object* v_maxChunkExtValueLength_5491_; lean_object* v___y_5493_; lean_object* v_pos_5494_; lean_object* v___y_5501_; lean_object* v_pos_5502_; lean_object* v_array_5503_; lean_object* v_idx_5504_; lean_object* v___y_5535_; lean_object* v___y_5536_; lean_object* v___y_5537_; lean_object* v___y_5538_; lean_object* v___y_5548_; lean_object* v___y_5549_; lean_object* v___y_5550_; lean_object* v___y_5551_; lean_object* v___y_5552_; lean_object* v___y_5559_; lean_object* v___y_5560_; lean_object* v___y_5561_; lean_object* v___y_5562_; lean_object* v___y_5563_; lean_object* v___y_5564_; lean_object* v___y_5573_; lean_object* v___y_5574_; lean_object* v_pos_5575_; lean_object* v_array_5576_; lean_object* v_idx_5577_; lean_object* v___y_5590_; lean_object* v___y_5591_; lean_object* v___y_5592_; lean_object* v___y_5593_; lean_object* v___y_5604_; lean_object* v___y_5605_; lean_object* v___y_5606_; lean_object* v___y_5607_; lean_object* v___y_5608_; lean_object* v___y_5616_; lean_object* v___y_5617_; lean_object* v___y_5618_; lean_object* v___y_5619_; lean_object* v___y_5620_; lean_object* v___y_5621_; lean_object* v_pos_5630_; lean_object* v_res_5631_; lean_object* v___y_5660_; lean_object* v___y_5661_; lean_object* v_lower_5662_; lean_object* v_upper_5663_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5675_; lean_object* v___y_5678_; lean_object* v___y_5679_; lean_object* v___y_5680_; lean_object* v___y_5681_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5692_; lean_object* v___y_5693_; lean_object* v___y_5694_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; lean_object* v___y_5705_; lean_object* v___y_5706_; lean_object* v_pos_5715_; lean_object* v_array_5716_; lean_object* v_idx_5717_; lean_object* v___y_5722_; lean_object* v___y_5723_; lean_object* v___y_5724_; lean_object* v___y_5734_; lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5748_; lean_object* v_array_5756_; lean_object* v_idx_5757_; lean_object* v___x_5759_; uint8_t v_isShared_5760_; uint8_t v_isSharedCheck_5810_; 
v_maxSpaceSequence_5489_ = lean_ctor_get(v_limits_5374_, 10);
v_maxChunkExtNameLength_5490_ = lean_ctor_get(v_limits_5374_, 13);
v_maxChunkExtValueLength_5491_ = lean_ctor_get(v_limits_5374_, 14);
v_array_5756_ = lean_ctor_get(v_a_5375_, 0);
v_idx_5757_ = lean_ctor_get(v_a_5375_, 1);
v_isSharedCheck_5810_ = !lean_is_exclusive(v_a_5375_);
if (v_isSharedCheck_5810_ == 0)
{
v___x_5759_ = v_a_5375_;
v_isShared_5760_ = v_isSharedCheck_5810_;
goto v_resetjp_5758_;
}
else
{
lean_inc(v_idx_5757_);
lean_inc(v_array_5756_);
lean_dec(v_a_5375_);
v___x_5759_ = lean_box(0);
v_isShared_5760_ = v_isSharedCheck_5810_;
goto v_resetjp_5758_;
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
lean_object* v___x_5382_; lean_object* v___x_5383_; 
v___x_5382_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5383_, 0, v_pos_5381_);
lean_ctor_set(v___x_5383_, 1, v___x_5382_);
return v___x_5383_;
}
v___jp_5384_:
{
lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; 
v___x_5387_ = lean_box(0);
v___x_5388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5388_, 0, v___y_5385_);
lean_ctor_set(v___x_5388_, 1, v___x_5387_);
v___x_5389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5389_, 0, v___x_5388_);
v___x_5390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5390_, 0, v_pos_5386_);
lean_ctor_set(v___x_5390_, 1, v___x_5389_);
return v___x_5390_;
}
v___jp_5391_:
{
lean_object* v___x_5393_; lean_object* v___x_5394_; 
v___x_5393_ = lean_box(0);
v___x_5394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5394_, 0, v___y_5392_);
lean_ctor_set(v___x_5394_, 1, v___x_5393_);
return v___x_5394_;
}
v___jp_5395_:
{
lean_object* v___x_5399_; 
v___x_5399_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5398_, v_pos_5397_);
lean_dec(v_res_5398_);
if (lean_obj_tag(v___x_5399_) == 0)
{
lean_object* v_pos_5400_; lean_object* v_res_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5415_; 
v_pos_5400_ = lean_ctor_get(v___x_5399_, 0);
v_res_5401_ = lean_ctor_get(v___x_5399_, 1);
v_isSharedCheck_5415_ = !lean_is_exclusive(v___x_5399_);
if (v_isSharedCheck_5415_ == 0)
{
v___x_5403_ = v___x_5399_;
v_isShared_5404_ = v_isSharedCheck_5415_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_res_5401_);
lean_inc(v_pos_5400_);
lean_dec(v___x_5399_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5415_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
lean_object* v___x_5405_; 
v___x_5405_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v_res_5401_);
if (lean_obj_tag(v___x_5405_) == 1)
{
lean_object* v___x_5406_; lean_object* v___x_5407_; lean_object* v___x_5409_; 
v___x_5406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5406_, 0, v___y_5396_);
lean_ctor_set(v___x_5406_, 1, v___x_5405_);
v___x_5407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5407_, 0, v___x_5406_);
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 1, v___x_5407_);
v___x_5409_ = v___x_5403_;
goto v_reusejp_5408_;
}
else
{
lean_object* v_reuseFailAlloc_5410_; 
v_reuseFailAlloc_5410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5410_, 0, v_pos_5400_);
lean_ctor_set(v_reuseFailAlloc_5410_, 1, v___x_5407_);
v___x_5409_ = v_reuseFailAlloc_5410_;
goto v_reusejp_5408_;
}
v_reusejp_5408_:
{
return v___x_5409_;
}
}
else
{
lean_object* v___x_5411_; lean_object* v___x_5413_; 
lean_dec(v___x_5405_);
lean_dec_ref(v___y_5396_);
v___x_5411_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1));
if (v_isShared_5404_ == 0)
{
lean_ctor_set_tag(v___x_5403_, 1);
lean_ctor_set(v___x_5403_, 1, v___x_5411_);
v___x_5413_ = v___x_5403_;
goto v_reusejp_5412_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v_pos_5400_);
lean_ctor_set(v_reuseFailAlloc_5414_, 1, v___x_5411_);
v___x_5413_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5412_;
}
v_reusejp_5412_:
{
return v___x_5413_;
}
}
}
}
else
{
lean_object* v_pos_5416_; lean_object* v_err_5417_; lean_object* v___x_5419_; uint8_t v_isShared_5420_; uint8_t v_isSharedCheck_5424_; 
lean_dec_ref(v___y_5396_);
v_pos_5416_ = lean_ctor_get(v___x_5399_, 0);
v_err_5417_ = lean_ctor_get(v___x_5399_, 1);
v_isSharedCheck_5424_ = !lean_is_exclusive(v___x_5399_);
if (v_isSharedCheck_5424_ == 0)
{
v___x_5419_ = v___x_5399_;
v_isShared_5420_ = v_isSharedCheck_5424_;
goto v_resetjp_5418_;
}
else
{
lean_inc(v_err_5417_);
lean_inc(v_pos_5416_);
lean_dec(v___x_5399_);
v___x_5419_ = lean_box(0);
v_isShared_5420_ = v_isSharedCheck_5424_;
goto v_resetjp_5418_;
}
v_resetjp_5418_:
{
lean_object* v___x_5422_; 
if (v_isShared_5420_ == 0)
{
v___x_5422_ = v___x_5419_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v_pos_5416_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v_err_5417_);
v___x_5422_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
return v___x_5422_;
}
}
}
}
v___jp_5425_:
{
lean_object* v___x_5431_; lean_object* v___x_5432_; uint8_t v___x_5433_; 
v___x_5431_ = l_ByteArray_toByteSlice(v___y_5426_, v_lower_5429_, v_upper_5430_);
v___x_5432_ = l_ByteSlice_toByteArray(v___x_5431_);
v___x_5433_ = lean_string_validate_utf8(v___x_5432_);
if (v___x_5433_ == 0)
{
lean_object* v___x_5434_; 
lean_dec_ref(v___x_5432_);
v___x_5434_ = lean_box(0);
v___y_5396_ = v___y_5428_;
v_pos_5397_ = v___y_5427_;
v_res_5398_ = v___x_5434_;
goto v___jp_5395_;
}
else
{
lean_object* v___x_5435_; lean_object* v___x_5436_; 
v___x_5435_ = lean_string_from_utf8_unchecked(v___x_5432_);
v___x_5436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5436_, 0, v___x_5435_);
v___y_5396_ = v___y_5428_;
v_pos_5397_ = v___y_5427_;
v_res_5398_ = v___x_5436_;
goto v___jp_5395_;
}
}
v___jp_5437_:
{
uint8_t v___x_5444_; 
v___x_5444_ = lean_nat_dec_le(v___y_5440_, v___y_5438_);
if (v___x_5444_ == 0)
{
lean_dec(v___y_5440_);
v___y_5426_ = v___y_5439_;
v___y_5427_ = v___y_5441_;
v___y_5428_ = v___y_5442_;
v_lower_5429_ = v___y_5443_;
v_upper_5430_ = v___y_5438_;
goto v___jp_5425_;
}
else
{
lean_dec(v___y_5438_);
v___y_5426_ = v___y_5439_;
v___y_5427_ = v___y_5441_;
v___y_5428_ = v___y_5442_;
v_lower_5429_ = v___y_5443_;
v_upper_5430_ = v___y_5440_;
goto v___jp_5425_;
}
}
v___jp_5445_:
{
uint8_t v___x_5451_; 
v___x_5451_ = lean_nat_dec_eq(v___y_5447_, v___y_5450_);
if (v___x_5451_ == 0)
{
lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; uint8_t v___x_5455_; 
lean_dec_ref(v___y_5449_);
lean_inc(v___y_5447_);
lean_inc_ref(v___y_5446_);
v___x_5452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5452_, 0, v___y_5446_);
lean_ctor_set(v___x_5452_, 1, v___y_5447_);
v___x_5453_ = lean_unsigned_to_nat(0u);
v___x_5454_ = lean_byte_array_size(v___y_5446_);
v___x_5455_ = lean_nat_dec_le(v___y_5450_, v___x_5453_);
if (v___x_5455_ == 0)
{
v___y_5438_ = v___x_5454_;
v___y_5439_ = v___y_5446_;
v___y_5440_ = v___y_5447_;
v___y_5441_ = v___x_5452_;
v___y_5442_ = v___y_5448_;
v___y_5443_ = v___y_5450_;
goto v___jp_5437_;
}
else
{
lean_dec(v___y_5450_);
v___y_5438_ = v___x_5454_;
v___y_5439_ = v___y_5446_;
v___y_5440_ = v___y_5447_;
v___y_5441_ = v___x_5452_;
v___y_5442_ = v___y_5448_;
v___y_5443_ = v___x_5453_;
goto v___jp_5437_;
}
}
else
{
lean_object* v___x_5456_; lean_object* v___x_5457_; 
lean_dec(v___y_5450_);
lean_dec_ref(v___y_5448_);
lean_dec(v___y_5447_);
lean_dec_ref(v___y_5446_);
v___x_5456_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5457_, 0, v___y_5449_);
lean_ctor_set(v___x_5457_, 1, v___x_5456_);
return v___x_5457_;
}
}
v___jp_5458_:
{
lean_object* v___x_5465_; uint8_t v___x_5466_; 
v___x_5465_ = lean_byte_array_size(v___y_5459_);
v___x_5466_ = lean_nat_dec_le(v___x_5465_, v___y_5464_);
if (v___x_5466_ == 0)
{
lean_dec(v___y_5461_);
v___y_5446_ = v___y_5459_;
v___y_5447_ = v___y_5464_;
v___y_5448_ = v___y_5460_;
v___y_5449_ = v___y_5463_;
v___y_5450_ = v___y_5462_;
goto v___jp_5445_;
}
else
{
uint8_t v___x_5467_; 
v___x_5467_ = lean_nat_dec_lt(v___y_5464_, v___y_5461_);
lean_dec(v___y_5461_);
if (v___x_5467_ == 0)
{
v___y_5446_ = v___y_5459_;
v___y_5447_ = v___y_5464_;
v___y_5448_ = v___y_5460_;
v___y_5449_ = v___y_5463_;
v___y_5450_ = v___y_5462_;
goto v___jp_5445_;
}
else
{
lean_object* v___x_5468_; lean_object* v___x_5469_; lean_object* v___x_5470_; 
lean_dec_ref(v___y_5463_);
lean_dec(v___y_5462_);
lean_dec_ref(v___y_5460_);
v___x_5468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5468_, 0, v___y_5459_);
lean_ctor_set(v___x_5468_, 1, v___y_5464_);
v___x_5469_ = lean_box(0);
v___x_5470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5470_, 0, v___x_5468_);
lean_ctor_set(v___x_5470_, 1, v___x_5469_);
return v___x_5470_;
}
}
}
v___jp_5471_:
{
uint8_t v___x_5478_; 
v___x_5478_ = lean_nat_dec_le(v___y_5476_, v___y_5477_);
if (v___x_5478_ == 0)
{
lean_dec(v___y_5477_);
lean_inc(v___y_5476_);
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5473_;
v___y_5461_ = v___y_5475_;
v___y_5462_ = v___y_5476_;
v___y_5463_ = v___y_5474_;
v___y_5464_ = v___y_5476_;
goto v___jp_5458_;
}
else
{
lean_object* v___x_5479_; uint8_t v___x_5480_; 
v___x_5479_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5480_ = lean_nat_dec_lt(v___y_5477_, v___x_5479_);
if (v___x_5480_ == 0)
{
lean_dec(v___y_5477_);
lean_inc(v___y_5476_);
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5473_;
v___y_5461_ = v___y_5475_;
v___y_5462_ = v___y_5476_;
v___y_5463_ = v___y_5474_;
v___y_5464_ = v___y_5476_;
goto v___jp_5458_;
}
else
{
size_t v___x_5481_; size_t v___x_5482_; size_t v___x_5483_; lean_object* v___x_5484_; 
v___x_5481_ = lean_usize_of_nat(v___y_5476_);
v___x_5482_ = lean_usize_of_nat(v___y_5477_);
lean_dec(v___y_5477_);
v___x_5483_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5472_, v___x_5481_, v___x_5482_);
v___x_5484_ = lean_usize_to_nat(v___x_5483_);
v___y_5459_ = v___y_5472_;
v___y_5460_ = v___y_5473_;
v___y_5461_ = v___y_5475_;
v___y_5462_ = v___y_5476_;
v___y_5463_ = v___y_5474_;
v___y_5464_ = v___x_5484_;
goto v___jp_5458_;
}
}
}
v___jp_5485_:
{
lean_object* v___x_5487_; lean_object* v___x_5488_; 
v___x_5487_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5488_, 0, v_pos_5486_);
lean_ctor_set(v___x_5488_, 1, v___x_5487_);
return v___x_5488_;
}
v___jp_5492_:
{
lean_object* v_array_5495_; lean_object* v_idx_5496_; lean_object* v_stop_5497_; lean_object* v___x_5498_; uint8_t v___x_5499_; 
v_array_5495_ = lean_ctor_get(v_pos_5494_, 0);
lean_inc_ref(v_array_5495_);
v_idx_5496_ = lean_ctor_get(v_pos_5494_, 1);
lean_inc(v_idx_5496_);
v_stop_5497_ = lean_nat_add(v_idx_5496_, v_maxChunkExtValueLength_5491_);
v___x_5498_ = lean_byte_array_size(v_array_5495_);
v___x_5499_ = lean_nat_dec_le(v_stop_5497_, v___x_5498_);
if (v___x_5499_ == 0)
{
v___y_5472_ = v_array_5495_;
v___y_5473_ = v___y_5493_;
v___y_5474_ = v_pos_5494_;
v___y_5475_ = v_stop_5497_;
v___y_5476_ = v_idx_5496_;
v___y_5477_ = v___x_5498_;
goto v___jp_5471_;
}
else
{
lean_inc(v_stop_5497_);
v___y_5472_ = v_array_5495_;
v___y_5473_ = v___y_5493_;
v___y_5474_ = v_pos_5494_;
v___y_5475_ = v_stop_5497_;
v___y_5476_ = v_idx_5496_;
v___y_5477_ = v_stop_5497_;
goto v___jp_5471_;
}
}
v___jp_5500_:
{
lean_object* v___x_5505_; uint8_t v___x_5506_; 
v___x_5505_ = lean_byte_array_size(v_array_5503_);
v___x_5506_ = lean_nat_dec_lt(v_idx_5504_, v___x_5505_);
if (v___x_5506_ == 0)
{
lean_dec(v_idx_5504_);
lean_dec_ref(v_array_5503_);
v___y_5493_ = v___y_5501_;
v_pos_5494_ = v_pos_5502_;
goto v___jp_5492_;
}
else
{
uint8_t v___x_5507_; uint8_t v___x_5508_; uint8_t v___x_5509_; 
v___x_5507_ = lean_byte_array_fget(v_array_5503_, v_idx_5504_);
lean_dec(v_idx_5504_);
lean_dec_ref(v_array_5503_);
v___x_5508_ = 34;
v___x_5509_ = lean_uint8_dec_eq(v___x_5507_, v___x_5508_);
if (v___x_5509_ == 0)
{
v___y_5493_ = v___y_5501_;
v_pos_5494_ = v_pos_5502_;
goto v___jp_5492_;
}
else
{
lean_object* v___x_5510_; 
v___x_5510_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxChunkExtValueLength_5491_, v_pos_5502_);
if (lean_obj_tag(v___x_5510_) == 0)
{
lean_object* v_pos_5511_; lean_object* v_res_5512_; lean_object* v___x_5514_; uint8_t v_isShared_5515_; uint8_t v_isSharedCheck_5524_; 
v_pos_5511_ = lean_ctor_get(v___x_5510_, 0);
v_res_5512_ = lean_ctor_get(v___x_5510_, 1);
v_isSharedCheck_5524_ = !lean_is_exclusive(v___x_5510_);
if (v_isSharedCheck_5524_ == 0)
{
v___x_5514_ = v___x_5510_;
v_isShared_5515_ = v_isSharedCheck_5524_;
goto v_resetjp_5513_;
}
else
{
lean_inc(v_res_5512_);
lean_inc(v_pos_5511_);
lean_dec(v___x_5510_);
v___x_5514_ = lean_box(0);
v_isShared_5515_ = v_isSharedCheck_5524_;
goto v_resetjp_5513_;
}
v_resetjp_5513_:
{
uint8_t v___x_5516_; 
v___x_5516_ = lean_string_validate_utf8(v_res_5512_);
if (v___x_5516_ == 0)
{
lean_del_object(v___x_5514_);
lean_dec(v_res_5512_);
lean_dec_ref(v___y_5501_);
v___y_5392_ = v_pos_5511_;
goto v___jp_5391_;
}
else
{
lean_object* v___x_5517_; lean_object* v___x_5518_; 
v___x_5517_ = lean_string_from_utf8_unchecked(v_res_5512_);
v___x_5518_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v___x_5517_);
if (lean_obj_tag(v___x_5518_) == 0)
{
lean_del_object(v___x_5514_);
lean_dec_ref(v___y_5501_);
v___y_5392_ = v_pos_5511_;
goto v___jp_5391_;
}
else
{
lean_object* v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5522_; 
v___x_5519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5519_, 0, v___y_5501_);
lean_ctor_set(v___x_5519_, 1, v___x_5518_);
v___x_5520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5520_, 0, v___x_5519_);
if (v_isShared_5515_ == 0)
{
lean_ctor_set(v___x_5514_, 1, v___x_5520_);
v___x_5522_ = v___x_5514_;
goto v_reusejp_5521_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v_pos_5511_);
lean_ctor_set(v_reuseFailAlloc_5523_, 1, v___x_5520_);
v___x_5522_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5521_;
}
v_reusejp_5521_:
{
return v___x_5522_;
}
}
}
}
}
else
{
lean_object* v_pos_5525_; lean_object* v_err_5526_; lean_object* v___x_5528_; uint8_t v_isShared_5529_; uint8_t v_isSharedCheck_5533_; 
lean_dec_ref(v___y_5501_);
v_pos_5525_ = lean_ctor_get(v___x_5510_, 0);
v_err_5526_ = lean_ctor_get(v___x_5510_, 1);
v_isSharedCheck_5533_ = !lean_is_exclusive(v___x_5510_);
if (v_isSharedCheck_5533_ == 0)
{
v___x_5528_ = v___x_5510_;
v_isShared_5529_ = v_isSharedCheck_5533_;
goto v_resetjp_5527_;
}
else
{
lean_inc(v_err_5526_);
lean_inc(v_pos_5525_);
lean_dec(v___x_5510_);
v___x_5528_ = lean_box(0);
v_isShared_5529_ = v_isSharedCheck_5533_;
goto v_resetjp_5527_;
}
v_resetjp_5527_:
{
lean_object* v___x_5531_; 
if (v_isShared_5529_ == 0)
{
v___x_5531_ = v___x_5528_;
goto v_reusejp_5530_;
}
else
{
lean_object* v_reuseFailAlloc_5532_; 
v_reuseFailAlloc_5532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5532_, 0, v_pos_5525_);
lean_ctor_set(v_reuseFailAlloc_5532_, 1, v_err_5526_);
v___x_5531_ = v_reuseFailAlloc_5532_;
goto v_reusejp_5530_;
}
v_reusejp_5530_:
{
return v___x_5531_;
}
}
}
}
}
}
v___jp_5534_:
{
lean_object* v___x_5539_; uint8_t v___x_5540_; 
lean_inc(v___y_5536_);
lean_inc_ref(v___y_5535_);
v___x_5539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5539_, 0, v___y_5535_);
lean_ctor_set(v___x_5539_, 1, v___y_5536_);
v___x_5540_ = lean_nat_dec_lt(v___y_5536_, v___y_5537_);
lean_dec(v___y_5537_);
if (v___x_5540_ == 0)
{
v___y_5501_ = v___y_5538_;
v_pos_5502_ = v___x_5539_;
v_array_5503_ = v___y_5535_;
v_idx_5504_ = v___y_5536_;
goto v___jp_5500_;
}
else
{
uint8_t v___x_5541_; uint32_t v___x_5542_; uint32_t v___x_5543_; uint8_t v___x_5544_; 
v___x_5541_ = lean_byte_array_fget(v___y_5535_, v___y_5536_);
v___x_5542_ = lean_uint8_to_uint32(v___x_5541_);
v___x_5543_ = 32;
v___x_5544_ = lean_uint32_dec_eq(v___x_5542_, v___x_5543_);
if (v___x_5544_ == 0)
{
uint32_t v___x_5545_; uint8_t v___x_5546_; 
v___x_5545_ = 9;
v___x_5546_ = lean_uint32_dec_eq(v___x_5542_, v___x_5545_);
if (v___x_5546_ == 0)
{
v___y_5501_ = v___y_5538_;
v_pos_5502_ = v___x_5539_;
v_array_5503_ = v___y_5535_;
v_idx_5504_ = v___y_5536_;
goto v___jp_5500_;
}
else
{
lean_dec_ref(v___y_5538_);
lean_dec(v___y_5536_);
lean_dec_ref(v___y_5535_);
v_pos_5486_ = v___x_5539_;
goto v___jp_5485_;
}
}
else
{
lean_dec_ref(v___y_5538_);
lean_dec(v___y_5536_);
lean_dec_ref(v___y_5535_);
v_pos_5486_ = v___x_5539_;
goto v___jp_5485_;
}
}
}
v___jp_5547_:
{
uint8_t v___x_5553_; 
v___x_5553_ = lean_nat_dec_le(v___y_5549_, v___y_5552_);
if (v___x_5553_ == 0)
{
lean_dec(v___y_5550_);
v___y_5535_ = v___y_5548_;
v___y_5536_ = v___y_5552_;
v___y_5537_ = v___y_5549_;
v___y_5538_ = v___y_5551_;
goto v___jp_5534_;
}
else
{
uint8_t v___x_5554_; 
v___x_5554_ = lean_nat_dec_lt(v___y_5552_, v___y_5550_);
lean_dec(v___y_5550_);
if (v___x_5554_ == 0)
{
v___y_5535_ = v___y_5548_;
v___y_5536_ = v___y_5552_;
v___y_5537_ = v___y_5549_;
v___y_5538_ = v___y_5551_;
goto v___jp_5534_;
}
else
{
lean_object* v___x_5555_; lean_object* v___x_5556_; lean_object* v___x_5557_; 
lean_dec_ref(v___y_5551_);
lean_dec(v___y_5549_);
v___x_5555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5555_, 0, v___y_5548_);
lean_ctor_set(v___x_5555_, 1, v___y_5552_);
v___x_5556_ = lean_box(0);
v___x_5557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5557_, 0, v___x_5555_);
lean_ctor_set(v___x_5557_, 1, v___x_5556_);
return v___x_5557_;
}
}
}
v___jp_5558_:
{
uint8_t v___x_5565_; 
v___x_5565_ = lean_nat_dec_le(v___y_5560_, v___y_5564_);
if (v___x_5565_ == 0)
{
lean_dec(v___y_5564_);
v___y_5548_ = v___y_5559_;
v___y_5549_ = v___y_5561_;
v___y_5550_ = v___y_5563_;
v___y_5551_ = v___y_5562_;
v___y_5552_ = v___y_5560_;
goto v___jp_5547_;
}
else
{
lean_object* v___x_5566_; uint8_t v___x_5567_; 
v___x_5566_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5567_ = lean_nat_dec_lt(v___y_5564_, v___x_5566_);
if (v___x_5567_ == 0)
{
lean_dec(v___y_5564_);
v___y_5548_ = v___y_5559_;
v___y_5549_ = v___y_5561_;
v___y_5550_ = v___y_5563_;
v___y_5551_ = v___y_5562_;
v___y_5552_ = v___y_5560_;
goto v___jp_5547_;
}
else
{
size_t v___x_5568_; size_t v___x_5569_; size_t v___x_5570_; lean_object* v___x_5571_; 
v___x_5568_ = lean_usize_of_nat(v___y_5560_);
lean_dec(v___y_5560_);
v___x_5569_ = lean_usize_of_nat(v___y_5564_);
lean_dec(v___y_5564_);
v___x_5570_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5559_, v___x_5568_, v___x_5569_);
v___x_5571_ = lean_usize_to_nat(v___x_5570_);
v___y_5548_ = v___y_5559_;
v___y_5549_ = v___y_5561_;
v___y_5550_ = v___y_5563_;
v___y_5551_ = v___y_5562_;
v___y_5552_ = v___x_5571_;
goto v___jp_5547_;
}
}
}
v___jp_5572_:
{
lean_object* v___x_5578_; uint8_t v___x_5579_; 
v___x_5578_ = lean_byte_array_size(v_array_5576_);
v___x_5579_ = lean_nat_dec_lt(v_idx_5577_, v___x_5578_);
if (v___x_5579_ == 0)
{
lean_object* v___x_5580_; lean_object* v___x_5581_; 
lean_dec(v_idx_5577_);
lean_dec_ref(v_array_5576_);
lean_dec_ref(v___y_5574_);
lean_dec_ref(v___y_5573_);
v___x_5580_ = lean_box(0);
v___x_5581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5581_, 0, v_pos_5575_);
lean_ctor_set(v___x_5581_, 1, v___x_5580_);
return v___x_5581_;
}
else
{
uint8_t v___x_5582_; uint8_t v_got_5583_; uint8_t v___x_5584_; 
lean_dec_ref(v_pos_5575_);
v___x_5582_ = 61;
v_got_5583_ = lean_byte_array_fget(v_array_5576_, v_idx_5577_);
v___x_5584_ = lean_uint8_dec_eq(v_got_5583_, v___x_5582_);
if (v___x_5584_ == 0)
{
lean_dec(v_idx_5577_);
lean_dec_ref(v_array_5576_);
v___y_5385_ = v___y_5574_;
v_pos_5386_ = v___y_5573_;
goto v___jp_5384_;
}
else
{
lean_object* v___x_5585_; lean_object* v___x_5586_; lean_object* v_stop_5587_; uint8_t v___x_5588_; 
lean_dec_ref(v___y_5573_);
v___x_5585_ = lean_unsigned_to_nat(1u);
v___x_5586_ = lean_nat_add(v_idx_5577_, v___x_5585_);
lean_dec(v_idx_5577_);
v_stop_5587_ = lean_nat_add(v___x_5586_, v_maxSpaceSequence_5489_);
v___x_5588_ = lean_nat_dec_le(v_stop_5587_, v___x_5578_);
if (v___x_5588_ == 0)
{
v___y_5559_ = v_array_5576_;
v___y_5560_ = v___x_5586_;
v___y_5561_ = v___x_5578_;
v___y_5562_ = v___y_5574_;
v___y_5563_ = v_stop_5587_;
v___y_5564_ = v___x_5578_;
goto v___jp_5558_;
}
else
{
lean_inc(v_stop_5587_);
v___y_5559_ = v_array_5576_;
v___y_5560_ = v___x_5586_;
v___y_5561_ = v___x_5578_;
v___y_5562_ = v___y_5574_;
v___y_5563_ = v_stop_5587_;
v___y_5564_ = v_stop_5587_;
goto v___jp_5558_;
}
}
}
}
v___jp_5589_:
{
lean_object* v___x_5594_; lean_object* v___x_5595_; uint8_t v___x_5596_; 
lean_inc(v___y_5590_);
lean_inc_ref(v___y_5592_);
v___x_5594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5594_, 0, v___y_5592_);
lean_ctor_set(v___x_5594_, 1, v___y_5590_);
v___x_5595_ = lean_byte_array_size(v___y_5592_);
v___x_5596_ = lean_nat_dec_lt(v___y_5590_, v___x_5595_);
if (v___x_5596_ == 0)
{
v___y_5573_ = v___y_5591_;
v___y_5574_ = v___y_5593_;
v_pos_5575_ = v___x_5594_;
v_array_5576_ = v___y_5592_;
v_idx_5577_ = v___y_5590_;
goto v___jp_5572_;
}
else
{
uint8_t v___x_5597_; uint32_t v___x_5598_; uint32_t v___x_5599_; uint8_t v___x_5600_; 
v___x_5597_ = lean_byte_array_fget(v___y_5592_, v___y_5590_);
v___x_5598_ = lean_uint8_to_uint32(v___x_5597_);
v___x_5599_ = 32;
v___x_5600_ = lean_uint32_dec_eq(v___x_5598_, v___x_5599_);
if (v___x_5600_ == 0)
{
uint32_t v___x_5601_; uint8_t v___x_5602_; 
v___x_5601_ = 9;
v___x_5602_ = lean_uint32_dec_eq(v___x_5598_, v___x_5601_);
if (v___x_5602_ == 0)
{
v___y_5573_ = v___y_5591_;
v___y_5574_ = v___y_5593_;
v_pos_5575_ = v___x_5594_;
v_array_5576_ = v___y_5592_;
v_idx_5577_ = v___y_5590_;
goto v___jp_5572_;
}
else
{
lean_dec_ref_known(v___x_5594_, 2);
lean_dec_ref(v___y_5592_);
lean_dec(v___y_5590_);
v___y_5385_ = v___y_5593_;
v_pos_5386_ = v___y_5591_;
goto v___jp_5384_;
}
}
else
{
lean_dec_ref_known(v___x_5594_, 2);
lean_dec_ref(v___y_5592_);
lean_dec(v___y_5590_);
v___y_5385_ = v___y_5593_;
v_pos_5386_ = v___y_5591_;
goto v___jp_5384_;
}
}
}
v___jp_5603_:
{
lean_object* v___x_5609_; uint8_t v___x_5610_; 
v___x_5609_ = lean_byte_array_size(v___y_5605_);
v___x_5610_ = lean_nat_dec_le(v___x_5609_, v___y_5608_);
if (v___x_5610_ == 0)
{
lean_dec(v___y_5606_);
v___y_5590_ = v___y_5608_;
v___y_5591_ = v___y_5604_;
v___y_5592_ = v___y_5605_;
v___y_5593_ = v___y_5607_;
goto v___jp_5589_;
}
else
{
uint8_t v___x_5611_; 
v___x_5611_ = lean_nat_dec_lt(v___y_5608_, v___y_5606_);
lean_dec(v___y_5606_);
if (v___x_5611_ == 0)
{
v___y_5590_ = v___y_5608_;
v___y_5591_ = v___y_5604_;
v___y_5592_ = v___y_5605_;
v___y_5593_ = v___y_5607_;
goto v___jp_5589_;
}
else
{
lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; 
lean_dec_ref(v___y_5607_);
lean_dec_ref(v___y_5604_);
v___x_5612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5612_, 0, v___y_5605_);
lean_ctor_set(v___x_5612_, 1, v___y_5608_);
v___x_5613_ = lean_box(0);
v___x_5614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5614_, 0, v___x_5612_);
lean_ctor_set(v___x_5614_, 1, v___x_5613_);
return v___x_5614_;
}
}
}
v___jp_5615_:
{
uint8_t v___x_5622_; 
v___x_5622_ = lean_nat_dec_le(v___y_5616_, v___y_5621_);
if (v___x_5622_ == 0)
{
lean_dec(v___y_5621_);
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___y_5618_;
v___y_5606_ = v___y_5619_;
v___y_5607_ = v___y_5620_;
v___y_5608_ = v___y_5616_;
goto v___jp_5603_;
}
else
{
lean_object* v___x_5623_; uint8_t v___x_5624_; 
v___x_5623_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5624_ = lean_nat_dec_lt(v___y_5621_, v___x_5623_);
if (v___x_5624_ == 0)
{
lean_dec(v___y_5621_);
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___y_5618_;
v___y_5606_ = v___y_5619_;
v___y_5607_ = v___y_5620_;
v___y_5608_ = v___y_5616_;
goto v___jp_5603_;
}
else
{
size_t v___x_5625_; size_t v___x_5626_; size_t v___x_5627_; lean_object* v___x_5628_; 
v___x_5625_ = lean_usize_of_nat(v___y_5616_);
lean_dec(v___y_5616_);
v___x_5626_ = lean_usize_of_nat(v___y_5621_);
lean_dec(v___y_5621_);
v___x_5627_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5618_, v___x_5625_, v___x_5626_);
v___x_5628_ = lean_usize_to_nat(v___x_5627_);
v___y_5604_ = v___y_5617_;
v___y_5605_ = v___y_5618_;
v___y_5606_ = v___y_5619_;
v___y_5607_ = v___y_5620_;
v___y_5608_ = v___x_5628_;
goto v___jp_5603_;
}
}
}
v___jp_5629_:
{
lean_object* v___x_5632_; 
v___x_5632_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5631_, v_pos_5630_);
lean_dec(v_res_5631_);
if (lean_obj_tag(v___x_5632_) == 0)
{
lean_object* v_pos_5633_; lean_object* v_res_5634_; lean_object* v___x_5636_; uint8_t v_isShared_5637_; uint8_t v_isSharedCheck_5649_; 
v_pos_5633_ = lean_ctor_get(v___x_5632_, 0);
v_res_5634_ = lean_ctor_get(v___x_5632_, 1);
v_isSharedCheck_5649_ = !lean_is_exclusive(v___x_5632_);
if (v_isSharedCheck_5649_ == 0)
{
v___x_5636_ = v___x_5632_;
v_isShared_5637_ = v_isSharedCheck_5649_;
goto v_resetjp_5635_;
}
else
{
lean_inc(v_res_5634_);
lean_inc(v_pos_5633_);
lean_dec(v___x_5632_);
v___x_5636_ = lean_box(0);
v_isShared_5637_ = v_isSharedCheck_5649_;
goto v_resetjp_5635_;
}
v_resetjp_5635_:
{
lean_object* v___x_5638_; 
v___x_5638_ = l_Std_Http_Chunk_ExtensionName_ofString_x3f(v_res_5634_);
if (lean_obj_tag(v___x_5638_) == 1)
{
lean_object* v_val_5639_; lean_object* v_array_5640_; lean_object* v_idx_5641_; lean_object* v_stop_5642_; lean_object* v___x_5643_; uint8_t v___x_5644_; 
lean_del_object(v___x_5636_);
v_val_5639_ = lean_ctor_get(v___x_5638_, 0);
lean_inc(v_val_5639_);
lean_dec_ref_known(v___x_5638_, 1);
v_array_5640_ = lean_ctor_get(v_pos_5633_, 0);
lean_inc_ref(v_array_5640_);
v_idx_5641_ = lean_ctor_get(v_pos_5633_, 1);
lean_inc(v_idx_5641_);
v_stop_5642_ = lean_nat_add(v_idx_5641_, v_maxSpaceSequence_5489_);
v___x_5643_ = lean_byte_array_size(v_array_5640_);
v___x_5644_ = lean_nat_dec_le(v_stop_5642_, v___x_5643_);
if (v___x_5644_ == 0)
{
v___y_5616_ = v_idx_5641_;
v___y_5617_ = v_pos_5633_;
v___y_5618_ = v_array_5640_;
v___y_5619_ = v_stop_5642_;
v___y_5620_ = v_val_5639_;
v___y_5621_ = v___x_5643_;
goto v___jp_5615_;
}
else
{
lean_inc(v_stop_5642_);
v___y_5616_ = v_idx_5641_;
v___y_5617_ = v_pos_5633_;
v___y_5618_ = v_array_5640_;
v___y_5619_ = v_stop_5642_;
v___y_5620_ = v_val_5639_;
v___y_5621_ = v_stop_5642_;
goto v___jp_5615_;
}
}
else
{
lean_object* v___x_5645_; lean_object* v___x_5647_; 
lean_dec(v___x_5638_);
v___x_5645_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3));
if (v_isShared_5637_ == 0)
{
lean_ctor_set_tag(v___x_5636_, 1);
lean_ctor_set(v___x_5636_, 1, v___x_5645_);
v___x_5647_ = v___x_5636_;
goto v_reusejp_5646_;
}
else
{
lean_object* v_reuseFailAlloc_5648_; 
v_reuseFailAlloc_5648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5648_, 0, v_pos_5633_);
lean_ctor_set(v_reuseFailAlloc_5648_, 1, v___x_5645_);
v___x_5647_ = v_reuseFailAlloc_5648_;
goto v_reusejp_5646_;
}
v_reusejp_5646_:
{
return v___x_5647_;
}
}
}
}
else
{
lean_object* v_pos_5650_; lean_object* v_err_5651_; lean_object* v___x_5653_; uint8_t v_isShared_5654_; uint8_t v_isSharedCheck_5658_; 
v_pos_5650_ = lean_ctor_get(v___x_5632_, 0);
v_err_5651_ = lean_ctor_get(v___x_5632_, 1);
v_isSharedCheck_5658_ = !lean_is_exclusive(v___x_5632_);
if (v_isSharedCheck_5658_ == 0)
{
v___x_5653_ = v___x_5632_;
v_isShared_5654_ = v_isSharedCheck_5658_;
goto v_resetjp_5652_;
}
else
{
lean_inc(v_err_5651_);
lean_inc(v_pos_5650_);
lean_dec(v___x_5632_);
v___x_5653_ = lean_box(0);
v_isShared_5654_ = v_isSharedCheck_5658_;
goto v_resetjp_5652_;
}
v_resetjp_5652_:
{
lean_object* v___x_5656_; 
if (v_isShared_5654_ == 0)
{
v___x_5656_ = v___x_5653_;
goto v_reusejp_5655_;
}
else
{
lean_object* v_reuseFailAlloc_5657_; 
v_reuseFailAlloc_5657_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5657_, 0, v_pos_5650_);
lean_ctor_set(v_reuseFailAlloc_5657_, 1, v_err_5651_);
v___x_5656_ = v_reuseFailAlloc_5657_;
goto v_reusejp_5655_;
}
v_reusejp_5655_:
{
return v___x_5656_;
}
}
}
}
v___jp_5659_:
{
lean_object* v___x_5664_; lean_object* v___x_5665_; uint8_t v___x_5666_; 
v___x_5664_ = l_ByteArray_toByteSlice(v___y_5660_, v_lower_5662_, v_upper_5663_);
v___x_5665_ = l_ByteSlice_toByteArray(v___x_5664_);
v___x_5666_ = lean_string_validate_utf8(v___x_5665_);
if (v___x_5666_ == 0)
{
lean_object* v___x_5667_; 
lean_dec_ref(v___x_5665_);
v___x_5667_ = lean_box(0);
v_pos_5630_ = v___y_5661_;
v_res_5631_ = v___x_5667_;
goto v___jp_5629_;
}
else
{
lean_object* v___x_5668_; lean_object* v___x_5669_; 
v___x_5668_ = lean_string_from_utf8_unchecked(v___x_5665_);
v___x_5669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5669_, 0, v___x_5668_);
v_pos_5630_ = v___y_5661_;
v_res_5631_ = v___x_5669_;
goto v___jp_5629_;
}
}
v___jp_5670_:
{
uint8_t v___x_5676_; 
v___x_5676_ = lean_nat_dec_le(v___y_5673_, v___y_5674_);
if (v___x_5676_ == 0)
{
lean_dec(v___y_5673_);
v___y_5660_ = v___y_5671_;
v___y_5661_ = v___y_5672_;
v_lower_5662_ = v___y_5675_;
v_upper_5663_ = v___y_5674_;
goto v___jp_5659_;
}
else
{
lean_dec(v___y_5674_);
v___y_5660_ = v___y_5671_;
v___y_5661_ = v___y_5672_;
v_lower_5662_ = v___y_5675_;
v_upper_5663_ = v___y_5673_;
goto v___jp_5659_;
}
}
v___jp_5677_:
{
uint8_t v___x_5682_; 
v___x_5682_ = lean_nat_dec_eq(v___y_5681_, v___y_5680_);
if (v___x_5682_ == 0)
{
lean_object* v___x_5683_; lean_object* v___x_5684_; lean_object* v___x_5685_; uint8_t v___x_5686_; 
lean_dec_ref(v___y_5679_);
lean_inc(v___y_5681_);
lean_inc_ref(v___y_5678_);
v___x_5683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5683_, 0, v___y_5678_);
lean_ctor_set(v___x_5683_, 1, v___y_5681_);
v___x_5684_ = lean_unsigned_to_nat(0u);
v___x_5685_ = lean_byte_array_size(v___y_5678_);
v___x_5686_ = lean_nat_dec_le(v___y_5680_, v___x_5684_);
if (v___x_5686_ == 0)
{
v___y_5671_ = v___y_5678_;
v___y_5672_ = v___x_5683_;
v___y_5673_ = v___y_5681_;
v___y_5674_ = v___x_5685_;
v___y_5675_ = v___y_5680_;
goto v___jp_5670_;
}
else
{
lean_dec(v___y_5680_);
v___y_5671_ = v___y_5678_;
v___y_5672_ = v___x_5683_;
v___y_5673_ = v___y_5681_;
v___y_5674_ = v___x_5685_;
v___y_5675_ = v___x_5684_;
goto v___jp_5670_;
}
}
else
{
lean_object* v___x_5687_; lean_object* v___x_5688_; 
lean_dec(v___y_5681_);
lean_dec(v___y_5680_);
lean_dec_ref(v___y_5678_);
v___x_5687_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5688_, 0, v___y_5679_);
lean_ctor_set(v___x_5688_, 1, v___x_5687_);
return v___x_5688_;
}
}
v___jp_5689_:
{
lean_object* v___x_5695_; uint8_t v___x_5696_; 
v___x_5695_ = lean_byte_array_size(v___y_5690_);
v___x_5696_ = lean_nat_dec_le(v___x_5695_, v___y_5694_);
if (v___x_5696_ == 0)
{
lean_dec(v___y_5692_);
v___y_5678_ = v___y_5690_;
v___y_5679_ = v___y_5691_;
v___y_5680_ = v___y_5693_;
v___y_5681_ = v___y_5694_;
goto v___jp_5677_;
}
else
{
uint8_t v___x_5697_; 
v___x_5697_ = lean_nat_dec_lt(v___y_5694_, v___y_5692_);
lean_dec(v___y_5692_);
if (v___x_5697_ == 0)
{
v___y_5678_ = v___y_5690_;
v___y_5679_ = v___y_5691_;
v___y_5680_ = v___y_5693_;
v___y_5681_ = v___y_5694_;
goto v___jp_5677_;
}
else
{
lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; 
lean_dec(v___y_5693_);
lean_dec_ref(v___y_5691_);
v___x_5698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5698_, 0, v___y_5690_);
lean_ctor_set(v___x_5698_, 1, v___y_5694_);
v___x_5699_ = lean_box(0);
v___x_5700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5700_, 0, v___x_5698_);
lean_ctor_set(v___x_5700_, 1, v___x_5699_);
return v___x_5700_;
}
}
}
v___jp_5701_:
{
uint8_t v___x_5707_; 
v___x_5707_ = lean_nat_dec_le(v___y_5705_, v___y_5706_);
if (v___x_5707_ == 0)
{
lean_dec(v___y_5706_);
lean_inc(v___y_5705_);
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___y_5703_;
v___y_5692_ = v___y_5704_;
v___y_5693_ = v___y_5705_;
v___y_5694_ = v___y_5705_;
goto v___jp_5689_;
}
else
{
lean_object* v___x_5708_; uint8_t v___x_5709_; 
v___x_5708_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5709_ = lean_nat_dec_lt(v___y_5706_, v___x_5708_);
if (v___x_5709_ == 0)
{
lean_dec(v___y_5706_);
lean_inc(v___y_5705_);
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___y_5703_;
v___y_5692_ = v___y_5704_;
v___y_5693_ = v___y_5705_;
v___y_5694_ = v___y_5705_;
goto v___jp_5689_;
}
else
{
size_t v___x_5710_; size_t v___x_5711_; size_t v___x_5712_; lean_object* v___x_5713_; 
v___x_5710_ = lean_usize_of_nat(v___y_5705_);
v___x_5711_ = lean_usize_of_nat(v___y_5706_);
lean_dec(v___y_5706_);
v___x_5712_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5702_, v___x_5710_, v___x_5711_);
v___x_5713_ = lean_usize_to_nat(v___x_5712_);
v___y_5690_ = v___y_5702_;
v___y_5691_ = v___y_5703_;
v___y_5692_ = v___y_5704_;
v___y_5693_ = v___y_5705_;
v___y_5694_ = v___x_5713_;
goto v___jp_5689_;
}
}
}
v___jp_5714_:
{
lean_object* v_stop_5718_; lean_object* v___x_5719_; uint8_t v___x_5720_; 
v_stop_5718_ = lean_nat_add(v_idx_5717_, v_maxChunkExtNameLength_5490_);
v___x_5719_ = lean_byte_array_size(v_array_5716_);
v___x_5720_ = lean_nat_dec_le(v_stop_5718_, v___x_5719_);
if (v___x_5720_ == 0)
{
v___y_5702_ = v_array_5716_;
v___y_5703_ = v_pos_5715_;
v___y_5704_ = v_stop_5718_;
v___y_5705_ = v_idx_5717_;
v___y_5706_ = v___x_5719_;
goto v___jp_5701_;
}
else
{
lean_inc(v_stop_5718_);
v___y_5702_ = v_array_5716_;
v___y_5703_ = v_pos_5715_;
v___y_5704_ = v_stop_5718_;
v___y_5705_ = v_idx_5717_;
v___y_5706_ = v_stop_5718_;
goto v___jp_5701_;
}
}
v___jp_5721_:
{
lean_object* v___x_5725_; uint8_t v___x_5726_; 
lean_inc(v___y_5723_);
lean_inc_ref(v___y_5724_);
v___x_5725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5725_, 0, v___y_5724_);
lean_ctor_set(v___x_5725_, 1, v___y_5723_);
v___x_5726_ = lean_nat_dec_lt(v___y_5723_, v___y_5722_);
lean_dec(v___y_5722_);
if (v___x_5726_ == 0)
{
v_pos_5715_ = v___x_5725_;
v_array_5716_ = v___y_5724_;
v_idx_5717_ = v___y_5723_;
goto v___jp_5714_;
}
else
{
uint8_t v___x_5727_; uint32_t v___x_5728_; uint32_t v___x_5729_; uint8_t v___x_5730_; 
v___x_5727_ = lean_byte_array_fget(v___y_5724_, v___y_5723_);
v___x_5728_ = lean_uint8_to_uint32(v___x_5727_);
v___x_5729_ = 32;
v___x_5730_ = lean_uint32_dec_eq(v___x_5728_, v___x_5729_);
if (v___x_5730_ == 0)
{
uint32_t v___x_5731_; uint8_t v___x_5732_; 
v___x_5731_ = 9;
v___x_5732_ = lean_uint32_dec_eq(v___x_5728_, v___x_5731_);
if (v___x_5732_ == 0)
{
v_pos_5715_ = v___x_5725_;
v_array_5716_ = v___y_5724_;
v_idx_5717_ = v___y_5723_;
goto v___jp_5714_;
}
else
{
lean_dec_ref(v___y_5724_);
lean_dec(v___y_5723_);
v_pos_5381_ = v___x_5725_;
goto v___jp_5380_;
}
}
else
{
lean_dec_ref(v___y_5724_);
lean_dec(v___y_5723_);
v_pos_5381_ = v___x_5725_;
goto v___jp_5380_;
}
}
}
v___jp_5733_:
{
uint8_t v___x_5738_; 
v___x_5738_ = lean_nat_dec_le(v___y_5734_, v___y_5737_);
if (v___x_5738_ == 0)
{
lean_dec(v___y_5735_);
v___y_5722_ = v___y_5734_;
v___y_5723_ = v___y_5737_;
v___y_5724_ = v___y_5736_;
goto v___jp_5721_;
}
else
{
uint8_t v___x_5739_; 
v___x_5739_ = lean_nat_dec_lt(v___y_5737_, v___y_5735_);
lean_dec(v___y_5735_);
if (v___x_5739_ == 0)
{
v___y_5722_ = v___y_5734_;
v___y_5723_ = v___y_5737_;
v___y_5724_ = v___y_5736_;
goto v___jp_5721_;
}
else
{
lean_object* v___x_5740_; lean_object* v___x_5741_; lean_object* v___x_5742_; 
lean_dec(v___y_5734_);
v___x_5740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5740_, 0, v___y_5736_);
lean_ctor_set(v___x_5740_, 1, v___y_5737_);
v___x_5741_ = lean_box(0);
v___x_5742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5742_, 0, v___x_5740_);
lean_ctor_set(v___x_5742_, 1, v___x_5741_);
return v___x_5742_;
}
}
}
v___jp_5743_:
{
uint8_t v___x_5749_; 
v___x_5749_ = lean_nat_dec_le(v___y_5745_, v___y_5748_);
if (v___x_5749_ == 0)
{
lean_dec(v___y_5748_);
v___y_5734_ = v___y_5744_;
v___y_5735_ = v___y_5746_;
v___y_5736_ = v___y_5747_;
v___y_5737_ = v___y_5745_;
goto v___jp_5733_;
}
else
{
lean_object* v___x_5750_; uint8_t v___x_5751_; 
v___x_5750_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5751_ = lean_nat_dec_lt(v___y_5748_, v___x_5750_);
if (v___x_5751_ == 0)
{
lean_dec(v___y_5748_);
v___y_5734_ = v___y_5744_;
v___y_5735_ = v___y_5746_;
v___y_5736_ = v___y_5747_;
v___y_5737_ = v___y_5745_;
goto v___jp_5733_;
}
else
{
size_t v___x_5752_; size_t v___x_5753_; size_t v___x_5754_; lean_object* v___x_5755_; 
v___x_5752_ = lean_usize_of_nat(v___y_5745_);
lean_dec(v___y_5745_);
v___x_5753_ = lean_usize_of_nat(v___y_5748_);
lean_dec(v___y_5748_);
v___x_5754_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5747_, v___x_5752_, v___x_5753_);
v___x_5755_ = lean_usize_to_nat(v___x_5754_);
v___y_5734_ = v___y_5744_;
v___y_5735_ = v___y_5746_;
v___y_5736_ = v___y_5747_;
v___y_5737_ = v___x_5755_;
goto v___jp_5733_;
}
}
}
v_resetjp_5758_:
{
lean_object* v_pos_5762_; lean_object* v_idx_5763_; lean_object* v___y_5778_; lean_object* v_stop_5790_; lean_object* v___y_5792_; lean_object* v___y_5800_; lean_object* v___x_5808_; uint8_t v___x_5809_; 
v_stop_5790_ = lean_nat_add(v_idx_5757_, v_maxSpaceSequence_5489_);
v___x_5808_ = lean_byte_array_size(v_array_5756_);
v___x_5809_ = lean_nat_dec_le(v_stop_5790_, v___x_5808_);
if (v___x_5809_ == 0)
{
v___y_5800_ = v___x_5808_;
goto v___jp_5799_;
}
else
{
lean_inc(v_stop_5790_);
v___y_5800_ = v_stop_5790_;
goto v___jp_5799_;
}
v___jp_5761_:
{
lean_object* v___x_5764_; uint8_t v___x_5765_; 
v___x_5764_ = lean_byte_array_size(v_array_5756_);
v___x_5765_ = lean_nat_dec_lt(v_idx_5763_, v___x_5764_);
if (v___x_5765_ == 0)
{
lean_object* v___x_5766_; lean_object* v___x_5767_; 
lean_dec(v_idx_5763_);
lean_dec_ref(v_array_5756_);
v___x_5766_ = lean_box(0);
v___x_5767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5767_, 0, v_pos_5762_);
lean_ctor_set(v___x_5767_, 1, v___x_5766_);
return v___x_5767_;
}
else
{
uint8_t v___x_5768_; uint8_t v_got_5769_; uint8_t v___x_5770_; 
v___x_5768_ = 59;
v_got_5769_ = lean_byte_array_fget(v_array_5756_, v_idx_5763_);
v___x_5770_ = lean_uint8_dec_eq(v_got_5769_, v___x_5768_);
if (v___x_5770_ == 0)
{
lean_object* v___x_5771_; lean_object* v___x_5772_; 
lean_dec(v_idx_5763_);
lean_dec_ref(v_array_5756_);
v___x_5771_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5));
v___x_5772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5772_, 0, v_pos_5762_);
lean_ctor_set(v___x_5772_, 1, v___x_5771_);
return v___x_5772_;
}
else
{
lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v_stop_5775_; uint8_t v___x_5776_; 
lean_dec_ref(v_pos_5762_);
v___x_5773_ = lean_unsigned_to_nat(1u);
v___x_5774_ = lean_nat_add(v_idx_5763_, v___x_5773_);
lean_dec(v_idx_5763_);
v_stop_5775_ = lean_nat_add(v___x_5774_, v_maxSpaceSequence_5489_);
v___x_5776_ = lean_nat_dec_le(v_stop_5775_, v___x_5764_);
if (v___x_5776_ == 0)
{
v___y_5744_ = v___x_5764_;
v___y_5745_ = v___x_5774_;
v___y_5746_ = v_stop_5775_;
v___y_5747_ = v_array_5756_;
v___y_5748_ = v___x_5764_;
goto v___jp_5743_;
}
else
{
lean_inc(v_stop_5775_);
v___y_5744_ = v___x_5764_;
v___y_5745_ = v___x_5774_;
v___y_5746_ = v_stop_5775_;
v___y_5747_ = v_array_5756_;
v___y_5748_ = v_stop_5775_;
goto v___jp_5743_;
}
}
}
}
v___jp_5777_:
{
lean_object* v___x_5780_; 
lean_inc(v___y_5778_);
lean_inc_ref(v_array_5756_);
if (v_isShared_5760_ == 0)
{
lean_ctor_set(v___x_5759_, 1, v___y_5778_);
v___x_5780_ = v___x_5759_;
goto v_reusejp_5779_;
}
else
{
lean_object* v_reuseFailAlloc_5789_; 
v_reuseFailAlloc_5789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5789_, 0, v_array_5756_);
lean_ctor_set(v_reuseFailAlloc_5789_, 1, v___y_5778_);
v___x_5780_ = v_reuseFailAlloc_5789_;
goto v_reusejp_5779_;
}
v_reusejp_5779_:
{
lean_object* v___x_5781_; uint8_t v___x_5782_; 
v___x_5781_ = lean_byte_array_size(v_array_5756_);
v___x_5782_ = lean_nat_dec_lt(v___y_5778_, v___x_5781_);
if (v___x_5782_ == 0)
{
v_pos_5762_ = v___x_5780_;
v_idx_5763_ = v___y_5778_;
goto v___jp_5761_;
}
else
{
uint8_t v___x_5783_; uint32_t v___x_5784_; uint32_t v___x_5785_; uint8_t v___x_5786_; 
v___x_5783_ = lean_byte_array_fget(v_array_5756_, v___y_5778_);
v___x_5784_ = lean_uint8_to_uint32(v___x_5783_);
v___x_5785_ = 32;
v___x_5786_ = lean_uint32_dec_eq(v___x_5784_, v___x_5785_);
if (v___x_5786_ == 0)
{
uint32_t v___x_5787_; uint8_t v___x_5788_; 
v___x_5787_ = 9;
v___x_5788_ = lean_uint32_dec_eq(v___x_5784_, v___x_5787_);
if (v___x_5788_ == 0)
{
v_pos_5762_ = v___x_5780_;
v_idx_5763_ = v___y_5778_;
goto v___jp_5761_;
}
else
{
lean_dec(v___y_5778_);
lean_dec_ref(v_array_5756_);
v_pos_5377_ = v___x_5780_;
goto v___jp_5376_;
}
}
else
{
lean_dec(v___y_5778_);
lean_dec_ref(v_array_5756_);
v_pos_5377_ = v___x_5780_;
goto v___jp_5376_;
}
}
}
}
v___jp_5791_:
{
lean_object* v___x_5793_; uint8_t v___x_5794_; 
v___x_5793_ = lean_byte_array_size(v_array_5756_);
v___x_5794_ = lean_nat_dec_le(v___x_5793_, v___y_5792_);
if (v___x_5794_ == 0)
{
lean_dec(v_stop_5790_);
v___y_5778_ = v___y_5792_;
goto v___jp_5777_;
}
else
{
uint8_t v___x_5795_; 
v___x_5795_ = lean_nat_dec_lt(v___y_5792_, v_stop_5790_);
lean_dec(v_stop_5790_);
if (v___x_5795_ == 0)
{
v___y_5778_ = v___y_5792_;
goto v___jp_5777_;
}
else
{
lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; 
lean_del_object(v___x_5759_);
v___x_5796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5796_, 0, v_array_5756_);
lean_ctor_set(v___x_5796_, 1, v___y_5792_);
v___x_5797_ = lean_box(0);
v___x_5798_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5796_);
lean_ctor_set(v___x_5798_, 1, v___x_5797_);
return v___x_5798_;
}
}
}
v___jp_5799_:
{
uint8_t v___x_5801_; 
v___x_5801_ = lean_nat_dec_le(v_idx_5757_, v___y_5800_);
if (v___x_5801_ == 0)
{
lean_dec(v___y_5800_);
v___y_5792_ = v_idx_5757_;
goto v___jp_5791_;
}
else
{
lean_object* v___x_5802_; uint8_t v___x_5803_; 
v___x_5802_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5803_ = lean_nat_dec_lt(v___y_5800_, v___x_5802_);
if (v___x_5803_ == 0)
{
lean_dec(v___y_5800_);
v___y_5792_ = v_idx_5757_;
goto v___jp_5791_;
}
else
{
size_t v___x_5804_; size_t v___x_5805_; size_t v___x_5806_; lean_object* v___x_5807_; 
v___x_5804_ = lean_usize_of_nat(v_idx_5757_);
lean_dec(v_idx_5757_);
v___x_5805_ = lean_usize_of_nat(v___y_5800_);
lean_dec(v___y_5800_);
v___x_5806_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5756_, v___x_5804_, v___x_5805_);
v___x_5807_ = lean_usize_to_nat(v___x_5806_);
v___y_5792_ = v___x_5807_;
goto v___jp_5791_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object* v_limits_5811_, lean_object* v_a_5812_){
_start:
{
lean_object* v_res_5813_; 
v_res_5813_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5811_, v_a_5812_);
lean_dec_ref(v_limits_5811_);
return v_res_5813_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object* v_limits_5814_, lean_object* v___y_5815_){
_start:
{
lean_object* v___x_5816_; 
v___x_5816_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5814_, v___y_5815_);
if (lean_obj_tag(v___x_5816_) == 0)
{
lean_object* v_pos_5817_; lean_object* v_res_5818_; lean_object* v___x_5820_; uint8_t v_isShared_5821_; uint8_t v_isSharedCheck_5826_; 
v_pos_5817_ = lean_ctor_get(v___x_5816_, 0);
v_res_5818_ = lean_ctor_get(v___x_5816_, 1);
v_isSharedCheck_5826_ = !lean_is_exclusive(v___x_5816_);
if (v_isSharedCheck_5826_ == 0)
{
v___x_5820_ = v___x_5816_;
v_isShared_5821_ = v_isSharedCheck_5826_;
goto v_resetjp_5819_;
}
else
{
lean_inc(v_res_5818_);
lean_inc(v_pos_5817_);
lean_dec(v___x_5816_);
v___x_5820_ = lean_box(0);
v_isShared_5821_ = v_isSharedCheck_5826_;
goto v_resetjp_5819_;
}
v_resetjp_5819_:
{
lean_object* v___x_5822_; lean_object* v___x_5824_; 
v___x_5822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5822_, 0, v_res_5818_);
if (v_isShared_5821_ == 0)
{
lean_ctor_set(v___x_5820_, 1, v___x_5822_);
v___x_5824_ = v___x_5820_;
goto v_reusejp_5823_;
}
else
{
lean_object* v_reuseFailAlloc_5825_; 
v_reuseFailAlloc_5825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5825_, 0, v_pos_5817_);
lean_ctor_set(v_reuseFailAlloc_5825_, 1, v___x_5822_);
v___x_5824_ = v_reuseFailAlloc_5825_;
goto v_reusejp_5823_;
}
v_reusejp_5823_:
{
return v___x_5824_;
}
}
}
else
{
lean_object* v_pos_5827_; lean_object* v_err_5828_; lean_object* v___x_5830_; uint8_t v_isShared_5831_; uint8_t v_isSharedCheck_5835_; 
v_pos_5827_ = lean_ctor_get(v___x_5816_, 0);
v_err_5828_ = lean_ctor_get(v___x_5816_, 1);
v_isSharedCheck_5835_ = !lean_is_exclusive(v___x_5816_);
if (v_isSharedCheck_5835_ == 0)
{
v___x_5830_ = v___x_5816_;
v_isShared_5831_ = v_isSharedCheck_5835_;
goto v_resetjp_5829_;
}
else
{
lean_inc(v_err_5828_);
lean_inc(v_pos_5827_);
lean_dec(v___x_5816_);
v___x_5830_ = lean_box(0);
v_isShared_5831_ = v_isSharedCheck_5835_;
goto v_resetjp_5829_;
}
v_resetjp_5829_:
{
lean_object* v___x_5833_; 
if (v_isShared_5831_ == 0)
{
v___x_5833_ = v___x_5830_;
goto v_reusejp_5832_;
}
else
{
lean_object* v_reuseFailAlloc_5834_; 
v_reuseFailAlloc_5834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5834_, 0, v_pos_5827_);
lean_ctor_set(v_reuseFailAlloc_5834_, 1, v_err_5828_);
v___x_5833_ = v_reuseFailAlloc_5834_;
goto v_reusejp_5832_;
}
v_reusejp_5832_:
{
return v___x_5833_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object* v_limits_5836_, lean_object* v___y_5837_){
_start:
{
lean_object* v_res_5838_; 
v_res_5838_ = l_Std_Http_Protocol_H1_parseChunkSize___lam__0(v_limits_5836_, v___y_5837_);
lean_dec_ref(v_limits_5836_);
return v_res_5838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object* v_as_5839_, size_t v_i_5840_, size_t v_stop_5841_, lean_object* v_b_5842_){
_start:
{
lean_object* v___y_5844_; uint8_t v___x_5848_; 
v___x_5848_ = lean_usize_dec_eq(v_i_5840_, v_stop_5841_);
if (v___x_5848_ == 0)
{
lean_object* v___x_5849_; 
v___x_5849_ = lean_array_uget_borrowed(v_as_5839_, v_i_5840_);
if (lean_obj_tag(v___x_5849_) == 0)
{
v___y_5844_ = v_b_5842_;
goto v___jp_5843_;
}
else
{
lean_object* v_val_5850_; lean_object* v___x_5851_; 
v_val_5850_ = lean_ctor_get(v___x_5849_, 0);
lean_inc(v_val_5850_);
v___x_5851_ = lean_array_push(v_b_5842_, v_val_5850_);
v___y_5844_ = v___x_5851_;
goto v___jp_5843_;
}
}
else
{
return v_b_5842_;
}
v___jp_5843_:
{
size_t v___x_5845_; size_t v___x_5846_; 
v___x_5845_ = ((size_t)1ULL);
v___x_5846_ = lean_usize_add(v_i_5840_, v___x_5845_);
v_i_5840_ = v___x_5846_;
v_b_5842_ = v___y_5844_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object* v_as_5852_, lean_object* v_i_5853_, lean_object* v_stop_5854_, lean_object* v_b_5855_){
_start:
{
size_t v_i_boxed_5856_; size_t v_stop_boxed_5857_; lean_object* v_res_5858_; 
v_i_boxed_5856_ = lean_unbox_usize(v_i_5853_);
lean_dec(v_i_5853_);
v_stop_boxed_5857_ = lean_unbox_usize(v_stop_5854_);
lean_dec(v_stop_5854_);
v_res_5858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5852_, v_i_boxed_5856_, v_stop_boxed_5857_, v_b_5855_);
lean_dec_ref(v_as_5852_);
return v_res_5858_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object* v_as_5861_, lean_object* v_start_5862_, lean_object* v_stop_5863_){
_start:
{
lean_object* v___x_5864_; uint8_t v___x_5865_; 
v___x_5864_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0));
v___x_5865_ = lean_nat_dec_lt(v_start_5862_, v_stop_5863_);
if (v___x_5865_ == 0)
{
return v___x_5864_;
}
else
{
lean_object* v___x_5866_; uint8_t v___x_5867_; 
v___x_5866_ = lean_array_get_size(v_as_5861_);
v___x_5867_ = lean_nat_dec_le(v_stop_5863_, v___x_5866_);
if (v___x_5867_ == 0)
{
uint8_t v___x_5868_; 
v___x_5868_ = lean_nat_dec_lt(v_start_5862_, v___x_5866_);
if (v___x_5868_ == 0)
{
return v___x_5864_;
}
else
{
size_t v___x_5869_; size_t v___x_5870_; lean_object* v___x_5871_; 
v___x_5869_ = lean_usize_of_nat(v_start_5862_);
v___x_5870_ = lean_usize_of_nat(v___x_5866_);
v___x_5871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5861_, v___x_5869_, v___x_5870_, v___x_5864_);
return v___x_5871_;
}
}
else
{
size_t v___x_5872_; size_t v___x_5873_; lean_object* v___x_5874_; 
v___x_5872_ = lean_usize_of_nat(v_start_5862_);
v___x_5873_ = lean_usize_of_nat(v_stop_5863_);
v___x_5874_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5861_, v___x_5872_, v___x_5873_, v___x_5864_);
return v___x_5874_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object* v_as_5875_, lean_object* v_start_5876_, lean_object* v_stop_5877_){
_start:
{
lean_object* v_res_5878_; 
v_res_5878_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_as_5875_, v_start_5876_, v_stop_5877_);
lean_dec(v_stop_5877_);
lean_dec(v_start_5876_);
lean_dec_ref(v_as_5875_);
return v_res_5878_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object* v_limits_5879_, lean_object* v_a_5880_){
_start:
{
lean_object* v___x_5881_; 
v___x_5881_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(v_a_5880_);
if (lean_obj_tag(v___x_5881_) == 0)
{
lean_object* v_pos_5882_; lean_object* v_res_5883_; lean_object* v_maxChunkExtensions_5884_; lean_object* v___f_5885_; lean_object* v___x_5886_; 
v_pos_5882_ = lean_ctor_get(v___x_5881_, 0);
lean_inc(v_pos_5882_);
v_res_5883_ = lean_ctor_get(v___x_5881_, 1);
lean_inc(v_res_5883_);
lean_dec_ref_known(v___x_5881_, 2);
v_maxChunkExtensions_5884_ = lean_ctor_get(v_limits_5879_, 12);
lean_inc(v_maxChunkExtensions_5884_);
v___f_5885_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5885_, 0, v_limits_5879_);
v___x_5886_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___f_5885_, v_maxChunkExtensions_5884_, v_pos_5882_);
if (lean_obj_tag(v___x_5886_) == 0)
{
lean_object* v_pos_5887_; lean_object* v_res_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; 
v_pos_5887_ = lean_ctor_get(v___x_5886_, 0);
lean_inc(v_pos_5887_);
v_res_5888_ = lean_ctor_get(v___x_5886_, 1);
lean_inc(v_res_5888_);
lean_dec_ref_known(v___x_5886_, 2);
v___x_5889_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5890_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5889_, v_pos_5887_);
if (lean_obj_tag(v___x_5890_) == 0)
{
lean_object* v_pos_5891_; lean_object* v___x_5893_; uint8_t v_isShared_5894_; uint8_t v_isSharedCheck_5902_; 
v_pos_5891_ = lean_ctor_get(v___x_5890_, 0);
v_isSharedCheck_5902_ = !lean_is_exclusive(v___x_5890_);
if (v_isSharedCheck_5902_ == 0)
{
lean_object* v_unused_5903_; 
v_unused_5903_ = lean_ctor_get(v___x_5890_, 1);
lean_dec(v_unused_5903_);
v___x_5893_ = v___x_5890_;
v_isShared_5894_ = v_isSharedCheck_5902_;
goto v_resetjp_5892_;
}
else
{
lean_inc(v_pos_5891_);
lean_dec(v___x_5890_);
v___x_5893_ = lean_box(0);
v_isShared_5894_ = v_isSharedCheck_5902_;
goto v_resetjp_5892_;
}
v_resetjp_5892_:
{
lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5900_; 
v___x_5895_ = lean_unsigned_to_nat(0u);
v___x_5896_ = lean_array_get_size(v_res_5888_);
v___x_5897_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_res_5888_, v___x_5895_, v___x_5896_);
lean_dec(v_res_5888_);
v___x_5898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5898_, 0, v_res_5883_);
lean_ctor_set(v___x_5898_, 1, v___x_5897_);
if (v_isShared_5894_ == 0)
{
lean_ctor_set(v___x_5893_, 1, v___x_5898_);
v___x_5900_ = v___x_5893_;
goto v_reusejp_5899_;
}
else
{
lean_object* v_reuseFailAlloc_5901_; 
v_reuseFailAlloc_5901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5901_, 0, v_pos_5891_);
lean_ctor_set(v_reuseFailAlloc_5901_, 1, v___x_5898_);
v___x_5900_ = v_reuseFailAlloc_5901_;
goto v_reusejp_5899_;
}
v_reusejp_5899_:
{
return v___x_5900_;
}
}
}
else
{
lean_object* v_pos_5904_; lean_object* v_err_5905_; lean_object* v___x_5907_; uint8_t v_isShared_5908_; uint8_t v_isSharedCheck_5912_; 
lean_dec(v_res_5888_);
lean_dec(v_res_5883_);
v_pos_5904_ = lean_ctor_get(v___x_5890_, 0);
v_err_5905_ = lean_ctor_get(v___x_5890_, 1);
v_isSharedCheck_5912_ = !lean_is_exclusive(v___x_5890_);
if (v_isSharedCheck_5912_ == 0)
{
v___x_5907_ = v___x_5890_;
v_isShared_5908_ = v_isSharedCheck_5912_;
goto v_resetjp_5906_;
}
else
{
lean_inc(v_err_5905_);
lean_inc(v_pos_5904_);
lean_dec(v___x_5890_);
v___x_5907_ = lean_box(0);
v_isShared_5908_ = v_isSharedCheck_5912_;
goto v_resetjp_5906_;
}
v_resetjp_5906_:
{
lean_object* v___x_5910_; 
if (v_isShared_5908_ == 0)
{
v___x_5910_ = v___x_5907_;
goto v_reusejp_5909_;
}
else
{
lean_object* v_reuseFailAlloc_5911_; 
v_reuseFailAlloc_5911_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5911_, 0, v_pos_5904_);
lean_ctor_set(v_reuseFailAlloc_5911_, 1, v_err_5905_);
v___x_5910_ = v_reuseFailAlloc_5911_;
goto v_reusejp_5909_;
}
v_reusejp_5909_:
{
return v___x_5910_;
}
}
}
}
else
{
lean_object* v_pos_5913_; lean_object* v_err_5914_; lean_object* v___x_5916_; uint8_t v_isShared_5917_; uint8_t v_isSharedCheck_5921_; 
lean_dec(v_res_5883_);
v_pos_5913_ = lean_ctor_get(v___x_5886_, 0);
v_err_5914_ = lean_ctor_get(v___x_5886_, 1);
v_isSharedCheck_5921_ = !lean_is_exclusive(v___x_5886_);
if (v_isSharedCheck_5921_ == 0)
{
v___x_5916_ = v___x_5886_;
v_isShared_5917_ = v_isSharedCheck_5921_;
goto v_resetjp_5915_;
}
else
{
lean_inc(v_err_5914_);
lean_inc(v_pos_5913_);
lean_dec(v___x_5886_);
v___x_5916_ = lean_box(0);
v_isShared_5917_ = v_isSharedCheck_5921_;
goto v_resetjp_5915_;
}
v_resetjp_5915_:
{
lean_object* v___x_5919_; 
if (v_isShared_5917_ == 0)
{
v___x_5919_ = v___x_5916_;
goto v_reusejp_5918_;
}
else
{
lean_object* v_reuseFailAlloc_5920_; 
v_reuseFailAlloc_5920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5920_, 0, v_pos_5913_);
lean_ctor_set(v_reuseFailAlloc_5920_, 1, v_err_5914_);
v___x_5919_ = v_reuseFailAlloc_5920_;
goto v_reusejp_5918_;
}
v_reusejp_5918_:
{
return v___x_5919_;
}
}
}
}
else
{
lean_object* v_pos_5922_; lean_object* v_err_5923_; lean_object* v___x_5925_; uint8_t v_isShared_5926_; uint8_t v_isSharedCheck_5930_; 
lean_dec_ref(v_limits_5879_);
v_pos_5922_ = lean_ctor_get(v___x_5881_, 0);
v_err_5923_ = lean_ctor_get(v___x_5881_, 1);
v_isSharedCheck_5930_ = !lean_is_exclusive(v___x_5881_);
if (v_isSharedCheck_5930_ == 0)
{
v___x_5925_ = v___x_5881_;
v_isShared_5926_ = v_isSharedCheck_5930_;
goto v_resetjp_5924_;
}
else
{
lean_inc(v_err_5923_);
lean_inc(v_pos_5922_);
lean_dec(v___x_5881_);
v___x_5925_ = lean_box(0);
v_isShared_5926_ = v_isSharedCheck_5930_;
goto v_resetjp_5924_;
}
v_resetjp_5924_:
{
lean_object* v___x_5928_; 
if (v_isShared_5926_ == 0)
{
v___x_5928_ = v___x_5925_;
goto v_reusejp_5927_;
}
else
{
lean_object* v_reuseFailAlloc_5929_; 
v_reuseFailAlloc_5929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5929_, 0, v_pos_5922_);
lean_ctor_set(v_reuseFailAlloc_5929_, 1, v_err_5923_);
v___x_5928_ = v_reuseFailAlloc_5929_;
goto v_reusejp_5927_;
}
v_reusejp_5927_:
{
return v___x_5928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object* v_x_5931_){
_start:
{
lean_object* v___x_5932_; 
v___x_5932_ = lean_obj_tag_nat(v_x_5931_);
return v___x_5932_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object* v_x_5933_){
_start:
{
lean_object* v_res_5934_; 
v_res_5934_ = l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(v_x_5933_);
lean_dec_ref(v_x_5933_);
return v_res_5934_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object* v_t_5935_, lean_object* v_k_5936_){
_start:
{
if (lean_obj_tag(v_t_5935_) == 0)
{
lean_object* v_data_5937_; lean_object* v___x_5938_; 
v_data_5937_ = lean_ctor_get(v_t_5935_, 0);
lean_inc_ref(v_data_5937_);
lean_dec_ref_known(v_t_5935_, 1);
v___x_5938_ = lean_apply_1(v_k_5936_, v_data_5937_);
return v___x_5938_;
}
else
{
lean_object* v_data_5939_; lean_object* v_remaining_5940_; lean_object* v___x_5941_; 
v_data_5939_ = lean_ctor_get(v_t_5935_, 0);
lean_inc_ref(v_data_5939_);
v_remaining_5940_ = lean_ctor_get(v_t_5935_, 1);
lean_inc(v_remaining_5940_);
lean_dec_ref_known(v_t_5935_, 2);
v___x_5941_ = lean_apply_2(v_k_5936_, v_data_5939_, v_remaining_5940_);
return v___x_5941_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object* v_motive_5942_, lean_object* v_ctorIdx_5943_, lean_object* v_t_5944_, lean_object* v_h_5945_, lean_object* v_k_5946_){
_start:
{
lean_object* v___x_5947_; 
v___x_5947_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5944_, v_k_5946_);
return v___x_5947_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object* v_motive_5948_, lean_object* v_ctorIdx_5949_, lean_object* v_t_5950_, lean_object* v_h_5951_, lean_object* v_k_5952_){
_start:
{
lean_object* v_res_5953_; 
v_res_5953_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim(v_motive_5948_, v_ctorIdx_5949_, v_t_5950_, v_h_5951_, v_k_5952_);
lean_dec(v_ctorIdx_5949_);
return v_res_5953_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object* v_t_5954_, lean_object* v_complete_5955_){
_start:
{
lean_object* v___x_5956_; 
v___x_5956_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5954_, v_complete_5955_);
return v___x_5956_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object* v_motive_5957_, lean_object* v_t_5958_, lean_object* v_h_5959_, lean_object* v_complete_5960_){
_start:
{
lean_object* v___x_5961_; 
v___x_5961_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5958_, v_complete_5960_);
return v___x_5961_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object* v_t_5962_, lean_object* v_incomplete_5963_){
_start:
{
lean_object* v___x_5964_; 
v___x_5964_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5962_, v_incomplete_5963_);
return v___x_5964_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object* v_motive_5965_, lean_object* v_t_5966_, lean_object* v_h_5967_, lean_object* v_incomplete_5968_){
_start:
{
lean_object* v___x_5969_; 
v___x_5969_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5966_, v_incomplete_5968_);
return v___x_5969_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object* v_limits_5970_, lean_object* v_a_5971_){
_start:
{
lean_object* v___x_5972_; 
v___x_5972_ = l_Std_Http_Protocol_H1_parseChunkSize(v_limits_5970_, v_a_5971_);
if (lean_obj_tag(v___x_5972_) == 0)
{
lean_object* v_res_5973_; lean_object* v_pos_5974_; lean_object* v___x_5976_; uint8_t v_isShared_5977_; uint8_t v_isSharedCheck_6014_; 
v_res_5973_ = lean_ctor_get(v___x_5972_, 1);
v_pos_5974_ = lean_ctor_get(v___x_5972_, 0);
v_isSharedCheck_6014_ = !lean_is_exclusive(v___x_5972_);
if (v_isSharedCheck_6014_ == 0)
{
v___x_5976_ = v___x_5972_;
v_isShared_5977_ = v_isSharedCheck_6014_;
goto v_resetjp_5975_;
}
else
{
lean_inc(v_res_5973_);
lean_inc(v_pos_5974_);
lean_dec(v___x_5972_);
v___x_5976_ = lean_box(0);
v_isShared_5977_ = v_isSharedCheck_6014_;
goto v_resetjp_5975_;
}
v_resetjp_5975_:
{
lean_object* v_fst_5978_; lean_object* v_snd_5979_; lean_object* v___x_5981_; uint8_t v_isShared_5982_; uint8_t v_isSharedCheck_6013_; 
v_fst_5978_ = lean_ctor_get(v_res_5973_, 0);
v_snd_5979_ = lean_ctor_get(v_res_5973_, 1);
v_isSharedCheck_6013_ = !lean_is_exclusive(v_res_5973_);
if (v_isSharedCheck_6013_ == 0)
{
v___x_5981_ = v_res_5973_;
v_isShared_5982_ = v_isSharedCheck_6013_;
goto v_resetjp_5980_;
}
else
{
lean_inc(v_snd_5979_);
lean_inc(v_fst_5978_);
lean_dec(v_res_5973_);
v___x_5981_ = lean_box(0);
v_isShared_5982_ = v_isSharedCheck_6013_;
goto v_resetjp_5980_;
}
v_resetjp_5980_:
{
lean_object* v___x_5983_; uint8_t v___x_5984_; 
v___x_5983_ = lean_unsigned_to_nat(0u);
v___x_5984_ = lean_nat_dec_eq(v_fst_5978_, v___x_5983_);
if (v___x_5984_ == 0)
{
lean_object* v___x_5985_; 
lean_del_object(v___x_5976_);
v___x_5985_ = l_Std_Internal_Parsec_ByteArray_take(v_fst_5978_, v_pos_5974_);
if (lean_obj_tag(v___x_5985_) == 0)
{
lean_object* v_pos_5986_; lean_object* v_res_5987_; lean_object* v___x_5989_; uint8_t v_isShared_5990_; uint8_t v_isSharedCheck_5999_; 
v_pos_5986_ = lean_ctor_get(v___x_5985_, 0);
v_res_5987_ = lean_ctor_get(v___x_5985_, 1);
v_isSharedCheck_5999_ = !lean_is_exclusive(v___x_5985_);
if (v_isSharedCheck_5999_ == 0)
{
v___x_5989_ = v___x_5985_;
v_isShared_5990_ = v_isSharedCheck_5999_;
goto v_resetjp_5988_;
}
else
{
lean_inc(v_res_5987_);
lean_inc(v_pos_5986_);
lean_dec(v___x_5985_);
v___x_5989_ = lean_box(0);
v_isShared_5990_ = v_isSharedCheck_5999_;
goto v_resetjp_5988_;
}
v_resetjp_5988_:
{
lean_object* v___x_5992_; 
if (v_isShared_5982_ == 0)
{
lean_ctor_set(v___x_5981_, 1, v_res_5987_);
lean_ctor_set(v___x_5981_, 0, v_snd_5979_);
v___x_5992_ = v___x_5981_;
goto v_reusejp_5991_;
}
else
{
lean_object* v_reuseFailAlloc_5998_; 
v_reuseFailAlloc_5998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5998_, 0, v_snd_5979_);
lean_ctor_set(v_reuseFailAlloc_5998_, 1, v_res_5987_);
v___x_5992_ = v_reuseFailAlloc_5998_;
goto v_reusejp_5991_;
}
v_reusejp_5991_:
{
lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5996_; 
v___x_5993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5993_, 0, v_fst_5978_);
lean_ctor_set(v___x_5993_, 1, v___x_5992_);
v___x_5994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5994_, 0, v___x_5993_);
if (v_isShared_5990_ == 0)
{
lean_ctor_set(v___x_5989_, 1, v___x_5994_);
v___x_5996_ = v___x_5989_;
goto v_reusejp_5995_;
}
else
{
lean_object* v_reuseFailAlloc_5997_; 
v_reuseFailAlloc_5997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5997_, 0, v_pos_5986_);
lean_ctor_set(v_reuseFailAlloc_5997_, 1, v___x_5994_);
v___x_5996_ = v_reuseFailAlloc_5997_;
goto v_reusejp_5995_;
}
v_reusejp_5995_:
{
return v___x_5996_;
}
}
}
}
else
{
lean_object* v_pos_6000_; lean_object* v_err_6001_; lean_object* v___x_6003_; uint8_t v_isShared_6004_; uint8_t v_isSharedCheck_6008_; 
lean_del_object(v___x_5981_);
lean_dec(v_snd_5979_);
lean_dec(v_fst_5978_);
v_pos_6000_ = lean_ctor_get(v___x_5985_, 0);
v_err_6001_ = lean_ctor_get(v___x_5985_, 1);
v_isSharedCheck_6008_ = !lean_is_exclusive(v___x_5985_);
if (v_isSharedCheck_6008_ == 0)
{
v___x_6003_ = v___x_5985_;
v_isShared_6004_ = v_isSharedCheck_6008_;
goto v_resetjp_6002_;
}
else
{
lean_inc(v_err_6001_);
lean_inc(v_pos_6000_);
lean_dec(v___x_5985_);
v___x_6003_ = lean_box(0);
v_isShared_6004_ = v_isSharedCheck_6008_;
goto v_resetjp_6002_;
}
v_resetjp_6002_:
{
lean_object* v___x_6006_; 
if (v_isShared_6004_ == 0)
{
v___x_6006_ = v___x_6003_;
goto v_reusejp_6005_;
}
else
{
lean_object* v_reuseFailAlloc_6007_; 
v_reuseFailAlloc_6007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6007_, 0, v_pos_6000_);
lean_ctor_set(v_reuseFailAlloc_6007_, 1, v_err_6001_);
v___x_6006_ = v_reuseFailAlloc_6007_;
goto v_reusejp_6005_;
}
v_reusejp_6005_:
{
return v___x_6006_;
}
}
}
}
else
{
lean_object* v___x_6009_; lean_object* v___x_6011_; 
lean_del_object(v___x_5981_);
lean_dec(v_snd_5979_);
lean_dec(v_fst_5978_);
v___x_6009_ = lean_box(0);
if (v_isShared_5977_ == 0)
{
lean_ctor_set(v___x_5976_, 1, v___x_6009_);
v___x_6011_ = v___x_5976_;
goto v_reusejp_6010_;
}
else
{
lean_object* v_reuseFailAlloc_6012_; 
v_reuseFailAlloc_6012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6012_, 0, v_pos_5974_);
lean_ctor_set(v_reuseFailAlloc_6012_, 1, v___x_6009_);
v___x_6011_ = v_reuseFailAlloc_6012_;
goto v_reusejp_6010_;
}
v_reusejp_6010_:
{
return v___x_6011_;
}
}
}
}
}
else
{
lean_object* v_pos_6015_; lean_object* v_err_6016_; lean_object* v___x_6018_; uint8_t v_isShared_6019_; uint8_t v_isSharedCheck_6023_; 
v_pos_6015_ = lean_ctor_get(v___x_5972_, 0);
v_err_6016_ = lean_ctor_get(v___x_5972_, 1);
v_isSharedCheck_6023_ = !lean_is_exclusive(v___x_5972_);
if (v_isSharedCheck_6023_ == 0)
{
v___x_6018_ = v___x_5972_;
v_isShared_6019_ = v_isSharedCheck_6023_;
goto v_resetjp_6017_;
}
else
{
lean_inc(v_err_6016_);
lean_inc(v_pos_6015_);
lean_dec(v___x_5972_);
v___x_6018_ = lean_box(0);
v_isShared_6019_ = v_isSharedCheck_6023_;
goto v_resetjp_6017_;
}
v_resetjp_6017_:
{
lean_object* v___x_6021_; 
if (v_isShared_6019_ == 0)
{
v___x_6021_ = v___x_6018_;
goto v_reusejp_6020_;
}
else
{
lean_object* v_reuseFailAlloc_6022_; 
v_reuseFailAlloc_6022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6022_, 0, v_pos_6015_);
lean_ctor_set(v_reuseFailAlloc_6022_, 1, v_err_6016_);
v___x_6021_ = v_reuseFailAlloc_6022_;
goto v_reusejp_6020_;
}
v_reusejp_6020_:
{
return v___x_6021_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object* v_size_6024_, lean_object* v_it_6025_){
_start:
{
lean_object* v___x_6026_; lean_object* v___x_6027_; uint8_t v___x_6028_; 
v___x_6026_ = l_ByteArray_Iterator_remainingBytes(v_it_6025_);
v___x_6027_ = lean_unsigned_to_nat(0u);
v___x_6028_ = lean_nat_dec_eq(v___x_6026_, v___x_6027_);
if (v___x_6028_ == 0)
{
uint8_t v___x_6029_; 
v___x_6029_ = lean_nat_dec_lt(v___x_6026_, v_size_6024_);
if (v___x_6029_ == 0)
{
lean_object* v_array_6030_; lean_object* v_idx_6031_; lean_object* v___x_6033_; uint8_t v_isShared_6034_; uint8_t v_isSharedCheck_6050_; 
lean_dec(v___x_6026_);
v_array_6030_ = lean_ctor_get(v_it_6025_, 0);
v_idx_6031_ = lean_ctor_get(v_it_6025_, 1);
v_isSharedCheck_6050_ = !lean_is_exclusive(v_it_6025_);
if (v_isSharedCheck_6050_ == 0)
{
v___x_6033_ = v_it_6025_;
v_isShared_6034_ = v_isSharedCheck_6050_;
goto v_resetjp_6032_;
}
else
{
lean_inc(v_idx_6031_);
lean_inc(v_array_6030_);
lean_dec(v_it_6025_);
v___x_6033_ = lean_box(0);
v_isShared_6034_ = v_isSharedCheck_6050_;
goto v_resetjp_6032_;
}
v_resetjp_6032_:
{
lean_object* v___x_6035_; lean_object* v___x_6037_; 
v___x_6035_ = lean_nat_add(v_idx_6031_, v_size_6024_);
lean_inc(v___x_6035_);
lean_inc_ref(v_array_6030_);
if (v_isShared_6034_ == 0)
{
lean_ctor_set(v___x_6033_, 1, v___x_6035_);
v___x_6037_ = v___x_6033_;
goto v_reusejp_6036_;
}
else
{
lean_object* v_reuseFailAlloc_6049_; 
v_reuseFailAlloc_6049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6049_, 0, v_array_6030_);
lean_ctor_set(v_reuseFailAlloc_6049_, 1, v___x_6035_);
v___x_6037_ = v_reuseFailAlloc_6049_;
goto v_reusejp_6036_;
}
v_reusejp_6036_:
{
lean_object* v_lower_6039_; lean_object* v_upper_6040_; lean_object* v___x_6044_; lean_object* v___y_6046_; uint8_t v___x_6048_; 
v___x_6044_ = lean_byte_array_size(v_array_6030_);
v___x_6048_ = lean_nat_dec_le(v_idx_6031_, v___x_6027_);
if (v___x_6048_ == 0)
{
v___y_6046_ = v_idx_6031_;
goto v___jp_6045_;
}
else
{
lean_dec(v_idx_6031_);
v___y_6046_ = v___x_6027_;
goto v___jp_6045_;
}
v___jp_6038_:
{
lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; 
v___x_6041_ = l_ByteArray_toByteSlice(v_array_6030_, v_lower_6039_, v_upper_6040_);
v___x_6042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6042_, 0, v___x_6041_);
v___x_6043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6043_, 0, v___x_6037_);
lean_ctor_set(v___x_6043_, 1, v___x_6042_);
return v___x_6043_;
}
v___jp_6045_:
{
uint8_t v___x_6047_; 
v___x_6047_ = lean_nat_dec_le(v___x_6035_, v___x_6044_);
if (v___x_6047_ == 0)
{
lean_dec(v___x_6035_);
v_lower_6039_ = v___y_6046_;
v_upper_6040_ = v___x_6044_;
goto v___jp_6038_;
}
else
{
v_lower_6039_ = v___y_6046_;
v_upper_6040_ = v___x_6035_;
goto v___jp_6038_;
}
}
}
}
}
else
{
lean_object* v_array_6051_; lean_object* v_idx_6052_; lean_object* v___x_6054_; uint8_t v_isShared_6055_; uint8_t v_isSharedCheck_6072_; 
v_array_6051_ = lean_ctor_get(v_it_6025_, 0);
v_idx_6052_ = lean_ctor_get(v_it_6025_, 1);
v_isSharedCheck_6072_ = !lean_is_exclusive(v_it_6025_);
if (v_isSharedCheck_6072_ == 0)
{
v___x_6054_ = v_it_6025_;
v_isShared_6055_ = v_isSharedCheck_6072_;
goto v_resetjp_6053_;
}
else
{
lean_inc(v_idx_6052_);
lean_inc(v_array_6051_);
lean_dec(v_it_6025_);
v___x_6054_ = lean_box(0);
v_isShared_6055_ = v_isSharedCheck_6072_;
goto v_resetjp_6053_;
}
v_resetjp_6053_:
{
lean_object* v___x_6056_; lean_object* v___x_6058_; 
v___x_6056_ = lean_nat_add(v_idx_6052_, v___x_6026_);
lean_inc(v___x_6056_);
lean_inc_ref(v_array_6051_);
if (v_isShared_6055_ == 0)
{
lean_ctor_set(v___x_6054_, 1, v___x_6056_);
v___x_6058_ = v___x_6054_;
goto v_reusejp_6057_;
}
else
{
lean_object* v_reuseFailAlloc_6071_; 
v_reuseFailAlloc_6071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6071_, 0, v_array_6051_);
lean_ctor_set(v_reuseFailAlloc_6071_, 1, v___x_6056_);
v___x_6058_ = v_reuseFailAlloc_6071_;
goto v_reusejp_6057_;
}
v_reusejp_6057_:
{
lean_object* v_lower_6060_; lean_object* v_upper_6061_; lean_object* v___x_6066_; lean_object* v___y_6068_; uint8_t v___x_6070_; 
v___x_6066_ = lean_byte_array_size(v_array_6051_);
v___x_6070_ = lean_nat_dec_le(v_idx_6052_, v___x_6027_);
if (v___x_6070_ == 0)
{
v___y_6068_ = v_idx_6052_;
goto v___jp_6067_;
}
else
{
lean_dec(v_idx_6052_);
v___y_6068_ = v___x_6027_;
goto v___jp_6067_;
}
v___jp_6059_:
{
lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; 
v___x_6062_ = l_ByteArray_toByteSlice(v_array_6051_, v_lower_6060_, v_upper_6061_);
v___x_6063_ = lean_nat_sub(v_size_6024_, v___x_6026_);
lean_dec(v___x_6026_);
v___x_6064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6064_, 0, v___x_6062_);
lean_ctor_set(v___x_6064_, 1, v___x_6063_);
v___x_6065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6058_);
lean_ctor_set(v___x_6065_, 1, v___x_6064_);
return v___x_6065_;
}
v___jp_6067_:
{
uint8_t v___x_6069_; 
v___x_6069_ = lean_nat_dec_le(v___x_6056_, v___x_6066_);
if (v___x_6069_ == 0)
{
lean_dec(v___x_6056_);
v_lower_6060_ = v___y_6068_;
v_upper_6061_ = v___x_6066_;
goto v___jp_6059_;
}
else
{
v_lower_6060_ = v___y_6068_;
v_upper_6061_ = v___x_6056_;
goto v___jp_6059_;
}
}
}
}
}
}
else
{
lean_object* v___x_6073_; lean_object* v___x_6074_; 
lean_dec(v___x_6026_);
v___x_6073_ = lean_box(0);
v___x_6074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6074_, 0, v_it_6025_);
lean_ctor_set(v___x_6074_, 1, v___x_6073_);
return v___x_6074_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object* v_size_6075_, lean_object* v_it_6076_){
_start:
{
lean_object* v_res_6077_; 
v_res_6077_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6075_, v_it_6076_);
lean_dec(v_size_6075_);
return v_res_6077_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object* v_size_6078_, lean_object* v_a_6079_){
_start:
{
lean_object* v___x_6080_; 
v___x_6080_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6078_, v_a_6079_);
if (lean_obj_tag(v___x_6080_) == 0)
{
lean_object* v_res_6081_; 
v_res_6081_ = lean_ctor_get(v___x_6080_, 1);
if (lean_obj_tag(v_res_6081_) == 0)
{
lean_object* v_pos_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; 
lean_inc_ref(v_res_6081_);
v_pos_6082_ = lean_ctor_get(v___x_6080_, 0);
lean_inc(v_pos_6082_);
lean_dec_ref_known(v___x_6080_, 2);
v___x_6083_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6084_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6083_, v_pos_6082_);
if (lean_obj_tag(v___x_6084_) == 0)
{
lean_object* v_pos_6085_; lean_object* v___x_6087_; uint8_t v_isShared_6088_; uint8_t v_isSharedCheck_6092_; 
v_pos_6085_ = lean_ctor_get(v___x_6084_, 0);
v_isSharedCheck_6092_ = !lean_is_exclusive(v___x_6084_);
if (v_isSharedCheck_6092_ == 0)
{
lean_object* v_unused_6093_; 
v_unused_6093_ = lean_ctor_get(v___x_6084_, 1);
lean_dec(v_unused_6093_);
v___x_6087_ = v___x_6084_;
v_isShared_6088_ = v_isSharedCheck_6092_;
goto v_resetjp_6086_;
}
else
{
lean_inc(v_pos_6085_);
lean_dec(v___x_6084_);
v___x_6087_ = lean_box(0);
v_isShared_6088_ = v_isSharedCheck_6092_;
goto v_resetjp_6086_;
}
v_resetjp_6086_:
{
lean_object* v___x_6090_; 
if (v_isShared_6088_ == 0)
{
lean_ctor_set(v___x_6087_, 1, v_res_6081_);
v___x_6090_ = v___x_6087_;
goto v_reusejp_6089_;
}
else
{
lean_object* v_reuseFailAlloc_6091_; 
v_reuseFailAlloc_6091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6091_, 0, v_pos_6085_);
lean_ctor_set(v_reuseFailAlloc_6091_, 1, v_res_6081_);
v___x_6090_ = v_reuseFailAlloc_6091_;
goto v_reusejp_6089_;
}
v_reusejp_6089_:
{
return v___x_6090_;
}
}
}
else
{
lean_object* v_pos_6094_; lean_object* v_err_6095_; lean_object* v___x_6097_; uint8_t v_isShared_6098_; uint8_t v_isSharedCheck_6102_; 
lean_dec_ref_known(v_res_6081_, 1);
v_pos_6094_ = lean_ctor_get(v___x_6084_, 0);
v_err_6095_ = lean_ctor_get(v___x_6084_, 1);
v_isSharedCheck_6102_ = !lean_is_exclusive(v___x_6084_);
if (v_isSharedCheck_6102_ == 0)
{
v___x_6097_ = v___x_6084_;
v_isShared_6098_ = v_isSharedCheck_6102_;
goto v_resetjp_6096_;
}
else
{
lean_inc(v_err_6095_);
lean_inc(v_pos_6094_);
lean_dec(v___x_6084_);
v___x_6097_ = lean_box(0);
v_isShared_6098_ = v_isSharedCheck_6102_;
goto v_resetjp_6096_;
}
v_resetjp_6096_:
{
lean_object* v___x_6100_; 
if (v_isShared_6098_ == 0)
{
v___x_6100_ = v___x_6097_;
goto v_reusejp_6099_;
}
else
{
lean_object* v_reuseFailAlloc_6101_; 
v_reuseFailAlloc_6101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6101_, 0, v_pos_6094_);
lean_ctor_set(v_reuseFailAlloc_6101_, 1, v_err_6095_);
v___x_6100_ = v_reuseFailAlloc_6101_;
goto v_reusejp_6099_;
}
v_reusejp_6099_:
{
return v___x_6100_;
}
}
}
}
else
{
return v___x_6080_;
}
}
else
{
return v___x_6080_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object* v_size_6103_, lean_object* v_a_6104_){
_start:
{
lean_object* v_res_6105_; 
v_res_6105_ = l_Std_Http_Protocol_H1_parseChunkSizedData(v_size_6103_, v_a_6104_);
lean_dec(v_size_6103_);
return v_res_6105_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object* v_s_6106_, lean_object* v_p_6107_){
_start:
{
lean_object* v___y_6109_; lean_object* v___y_6110_; uint32_t v___y_6114_; lean_object* v___x_6126_; uint8_t v_decide_6127_; 
v___x_6126_ = lean_string_utf8_byte_size(v_s_6106_);
v_decide_6127_ = lean_nat_dec_eq(v_p_6107_, v___x_6126_);
if (v_decide_6127_ == 0)
{
uint32_t v___x_6128_; uint32_t v___x_6129_; uint8_t v___x_6130_; 
v___x_6128_ = lean_string_utf8_get_fast(v_s_6106_, v_p_6107_);
v___x_6129_ = 65;
v___x_6130_ = lean_uint32_dec_le(v___x_6129_, v___x_6128_);
if (v___x_6130_ == 0)
{
v___y_6114_ = v___x_6128_;
goto v___jp_6113_;
}
else
{
uint32_t v___x_6131_; uint8_t v___x_6132_; 
v___x_6131_ = 90;
v___x_6132_ = lean_uint32_dec_le(v___x_6128_, v___x_6131_);
if (v___x_6132_ == 0)
{
v___y_6114_ = v___x_6128_;
goto v___jp_6113_;
}
else
{
uint32_t v___x_6133_; uint32_t v___x_6134_; 
v___x_6133_ = 32;
v___x_6134_ = lean_uint32_add(v___x_6128_, v___x_6133_);
v___y_6114_ = v___x_6134_;
goto v___jp_6113_;
}
}
}
else
{
lean_dec(v_p_6107_);
return v_s_6106_;
}
v___jp_6108_:
{
lean_object* v___x_6111_; 
v___x_6111_ = lean_nat_add(v_p_6107_, v___y_6110_);
lean_dec(v_p_6107_);
v_s_6106_ = v___y_6109_;
v_p_6107_ = v___x_6111_;
goto _start;
}
v___jp_6113_:
{
lean_object* v___x_6115_; uint32_t v___x_6116_; uint8_t v___x_6117_; 
lean_inc(v_p_6107_);
v___x_6115_ = lean_string_utf8_set(v_s_6106_, v_p_6107_, v___y_6114_);
v___x_6116_ = 127;
v___x_6117_ = lean_uint32_dec_le(v___y_6114_, v___x_6116_);
if (v___x_6117_ == 0)
{
uint32_t v___x_6118_; uint8_t v___x_6119_; 
v___x_6118_ = 2047;
v___x_6119_ = lean_uint32_dec_le(v___y_6114_, v___x_6118_);
if (v___x_6119_ == 0)
{
uint32_t v___x_6120_; uint8_t v___x_6121_; 
v___x_6120_ = 65535;
v___x_6121_ = lean_uint32_dec_le(v___y_6114_, v___x_6120_);
if (v___x_6121_ == 0)
{
lean_object* v___x_6122_; 
v___x_6122_ = lean_unsigned_to_nat(4u);
v___y_6109_ = v___x_6115_;
v___y_6110_ = v___x_6122_;
goto v___jp_6108_;
}
else
{
lean_object* v___x_6123_; 
v___x_6123_ = lean_unsigned_to_nat(3u);
v___y_6109_ = v___x_6115_;
v___y_6110_ = v___x_6123_;
goto v___jp_6108_;
}
}
else
{
lean_object* v___x_6124_; 
v___x_6124_ = lean_unsigned_to_nat(2u);
v___y_6109_ = v___x_6115_;
v___y_6110_ = v___x_6124_;
goto v___jp_6108_;
}
}
else
{
lean_object* v___x_6125_; 
v___x_6125_ = lean_unsigned_to_nat(1u);
v___y_6109_ = v___x_6115_;
v___y_6110_ = v___x_6125_;
goto v___jp_6108_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(lean_object* v_name_6139_){
_start:
{
lean_object* v___x_6140_; lean_object* v_n_6141_; lean_object* v___x_6142_; uint8_t v___x_6143_; 
v___x_6140_ = lean_unsigned_to_nat(0u);
v_n_6141_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6139_, v___x_6140_);
v___x_6142_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__0));
v___x_6143_ = lean_string_dec_eq(v_n_6141_, v___x_6142_);
if (v___x_6143_ == 0)
{
lean_object* v___x_6144_; uint8_t v___x_6145_; 
v___x_6144_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__1));
v___x_6145_ = lean_string_dec_eq(v_n_6141_, v___x_6144_);
if (v___x_6145_ == 0)
{
lean_object* v___x_6146_; uint8_t v___x_6147_; 
v___x_6146_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__2));
v___x_6147_ = lean_string_dec_eq(v_n_6141_, v___x_6146_);
if (v___x_6147_ == 0)
{
lean_object* v___x_6148_; uint8_t v___x_6149_; 
v___x_6148_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___closed__3));
v___x_6149_ = lean_string_dec_eq(v_n_6141_, v___x_6148_);
if (v___x_6149_ == 0)
{
lean_object* v___x_6150_; uint8_t v___x_6151_; 
v___x_6150_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_6151_ = lean_string_dec_eq(v_n_6141_, v___x_6150_);
if (v___x_6151_ == 0)
{
lean_object* v___x_6152_; uint8_t v___x_6153_; 
v___x_6152_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_6153_ = lean_string_dec_eq(v_n_6141_, v___x_6152_);
if (v___x_6153_ == 0)
{
lean_object* v___x_6154_; uint8_t v___x_6155_; 
v___x_6154_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_6155_ = lean_string_dec_eq(v_n_6141_, v___x_6154_);
lean_dec_ref(v_n_6141_);
return v___x_6155_;
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6153_;
}
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6151_;
}
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6149_;
}
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6147_;
}
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6145_;
}
}
else
{
lean_dec_ref(v_n_6141_);
return v___x_6143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object* v_name_6156_){
_start:
{
uint8_t v_res_6157_; lean_object* v_r_6158_; 
v_res_6157_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6156_);
v_r_6158_ = lean_box(v_res_6157_);
return v_r_6158_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object* v_name_6163_){
_start:
{
lean_object* v___x_6164_; lean_object* v_n_6165_; uint8_t v___x_6166_; 
v___x_6164_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_name_6163_);
v_n_6165_ = l_String_mapAux___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6163_, v___x_6164_);
v___x_6166_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isFramingTrailerField(v_name_6163_);
if (v___x_6166_ == 0)
{
lean_object* v___x_6167_; uint8_t v___x_6168_; 
v___x_6167_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0));
v___x_6168_ = lean_string_dec_eq(v_n_6165_, v___x_6167_);
if (v___x_6168_ == 0)
{
lean_object* v___x_6169_; uint8_t v___x_6170_; 
v___x_6169_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1));
v___x_6170_ = lean_string_dec_eq(v_n_6165_, v___x_6169_);
if (v___x_6170_ == 0)
{
lean_object* v___x_6171_; uint8_t v___x_6172_; 
v___x_6171_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2));
v___x_6172_ = lean_string_dec_eq(v_n_6165_, v___x_6171_);
if (v___x_6172_ == 0)
{
lean_object* v___x_6173_; uint8_t v___x_6174_; 
v___x_6173_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_6174_ = lean_string_dec_eq(v_n_6165_, v___x_6173_);
if (v___x_6174_ == 0)
{
lean_object* v___x_6175_; uint8_t v___x_6176_; 
v___x_6175_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3));
v___x_6176_ = lean_string_dec_eq(v_n_6165_, v___x_6175_);
lean_dec_ref(v_n_6165_);
return v___x_6176_;
}
else
{
lean_dec_ref(v_n_6165_);
return v___x_6174_;
}
}
else
{
lean_dec_ref(v_n_6165_);
return v___x_6172_;
}
}
else
{
lean_dec_ref(v_n_6165_);
return v___x_6170_;
}
}
else
{
lean_dec_ref(v_n_6165_);
return v___x_6168_;
}
}
else
{
lean_dec_ref(v_n_6165_);
return v___x_6166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object* v_name_6177_){
_start:
{
uint8_t v_res_6178_; lean_object* v_r_6179_; 
v_res_6178_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_name_6177_);
v_r_6179_ = lean_box(v_res_6178_);
return v_r_6179_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object* v_limits_6181_, uint8_t v_strict_6182_, lean_object* v_a_6183_){
_start:
{
lean_object* v___x_6184_; 
v___x_6184_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_6181_, v_a_6183_);
if (lean_obj_tag(v___x_6184_) == 0)
{
lean_object* v_res_6185_; 
v_res_6185_ = lean_ctor_get(v___x_6184_, 1);
lean_inc(v_res_6185_);
if (lean_obj_tag(v_res_6185_) == 1)
{
lean_object* v_val_6186_; lean_object* v___x_6188_; uint8_t v_isShared_6189_; uint8_t v_isSharedCheck_6207_; 
v_val_6186_ = lean_ctor_get(v_res_6185_, 0);
v_isSharedCheck_6207_ = !lean_is_exclusive(v_res_6185_);
if (v_isSharedCheck_6207_ == 0)
{
v___x_6188_ = v_res_6185_;
v_isShared_6189_ = v_isSharedCheck_6207_;
goto v_resetjp_6187_;
}
else
{
lean_inc(v_val_6186_);
lean_dec(v_res_6185_);
v___x_6188_ = lean_box(0);
v_isShared_6189_ = v_isSharedCheck_6207_;
goto v_resetjp_6187_;
}
v_resetjp_6187_:
{
if (v_strict_6182_ == 0)
{
lean_del_object(v___x_6188_);
lean_dec(v_val_6186_);
return v___x_6184_;
}
else
{
lean_object* v_pos_6190_; lean_object* v_fst_6191_; uint8_t v___x_6192_; 
v_pos_6190_ = lean_ctor_get(v___x_6184_, 0);
v_fst_6191_ = lean_ctor_get(v_val_6186_, 0);
lean_inc_n(v_fst_6191_, 2);
lean_dec(v_val_6186_);
v___x_6192_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isForbiddenTrailerField(v_fst_6191_);
if (v___x_6192_ == 0)
{
lean_dec(v_fst_6191_);
lean_del_object(v___x_6188_);
return v___x_6184_;
}
else
{
lean_object* v___x_6194_; uint8_t v_isShared_6195_; uint8_t v_isSharedCheck_6204_; 
lean_inc(v_pos_6190_);
v_isSharedCheck_6204_ = !lean_is_exclusive(v___x_6184_);
if (v_isSharedCheck_6204_ == 0)
{
lean_object* v_unused_6205_; lean_object* v_unused_6206_; 
v_unused_6205_ = lean_ctor_get(v___x_6184_, 1);
lean_dec(v_unused_6205_);
v_unused_6206_ = lean_ctor_get(v___x_6184_, 0);
lean_dec(v_unused_6206_);
v___x_6194_ = v___x_6184_;
v_isShared_6195_ = v_isSharedCheck_6204_;
goto v_resetjp_6193_;
}
else
{
lean_dec(v___x_6184_);
v___x_6194_ = lean_box(0);
v_isShared_6195_ = v_isSharedCheck_6204_;
goto v_resetjp_6193_;
}
v_resetjp_6193_:
{
lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6199_; 
v___x_6196_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0));
v___x_6197_ = lean_string_append(v___x_6196_, v_fst_6191_);
lean_dec(v_fst_6191_);
if (v_isShared_6189_ == 0)
{
lean_ctor_set(v___x_6188_, 0, v___x_6197_);
v___x_6199_ = v___x_6188_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6203_; 
v_reuseFailAlloc_6203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6203_, 0, v___x_6197_);
v___x_6199_ = v_reuseFailAlloc_6203_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
lean_object* v___x_6201_; 
if (v_isShared_6195_ == 0)
{
lean_ctor_set_tag(v___x_6194_, 1);
lean_ctor_set(v___x_6194_, 1, v___x_6199_);
v___x_6201_ = v___x_6194_;
goto v_reusejp_6200_;
}
else
{
lean_object* v_reuseFailAlloc_6202_; 
v_reuseFailAlloc_6202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6202_, 0, v_pos_6190_);
lean_ctor_set(v_reuseFailAlloc_6202_, 1, v___x_6199_);
v___x_6201_ = v_reuseFailAlloc_6202_;
goto v_reusejp_6200_;
}
v_reusejp_6200_:
{
return v___x_6201_;
}
}
}
}
}
}
}
else
{
lean_dec(v_res_6185_);
return v___x_6184_;
}
}
else
{
return v___x_6184_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object* v_limits_6208_, lean_object* v_strict_6209_, lean_object* v_a_6210_){
_start:
{
uint8_t v_strict_boxed_6211_; lean_object* v_res_6212_; 
v_strict_boxed_6211_ = lean_unbox(v_strict_6209_);
v_res_6212_ = l_Std_Http_Protocol_H1_parseTrailerHeader(v_limits_6208_, v_strict_boxed_6211_, v_a_6210_);
lean_dec_ref(v_limits_6208_);
return v_res_6212_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object* v_limits_6213_, lean_object* v_a_6214_){
_start:
{
lean_object* v_maxTrailerHeaders_6215_; uint8_t v___x_6216_; lean_object* v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; 
v_maxTrailerHeaders_6215_ = lean_ctor_get(v_limits_6213_, 20);
lean_inc(v_maxTrailerHeaders_6215_);
v___x_6216_ = 1;
v___x_6217_ = lean_box(v___x_6216_);
v___x_6218_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseTrailerHeader___boxed), 3, 2);
lean_closure_set(v___x_6218_, 0, v_limits_6213_);
lean_closure_set(v___x_6218_, 1, v___x_6217_);
v___x_6219_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___x_6218_, v_maxTrailerHeaders_6215_, v_a_6214_);
if (lean_obj_tag(v___x_6219_) == 0)
{
lean_object* v_pos_6220_; lean_object* v_res_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; 
v_pos_6220_ = lean_ctor_get(v___x_6219_, 0);
lean_inc(v_pos_6220_);
v_res_6221_ = lean_ctor_get(v___x_6219_, 1);
lean_inc(v_res_6221_);
lean_dec_ref_known(v___x_6219_, 2);
v___x_6222_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6223_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6222_, v_pos_6220_);
if (lean_obj_tag(v___x_6223_) == 0)
{
lean_object* v_pos_6224_; lean_object* v___x_6226_; uint8_t v_isShared_6227_; uint8_t v_isSharedCheck_6231_; 
v_pos_6224_ = lean_ctor_get(v___x_6223_, 0);
v_isSharedCheck_6231_ = !lean_is_exclusive(v___x_6223_);
if (v_isSharedCheck_6231_ == 0)
{
lean_object* v_unused_6232_; 
v_unused_6232_ = lean_ctor_get(v___x_6223_, 1);
lean_dec(v_unused_6232_);
v___x_6226_ = v___x_6223_;
v_isShared_6227_ = v_isSharedCheck_6231_;
goto v_resetjp_6225_;
}
else
{
lean_inc(v_pos_6224_);
lean_dec(v___x_6223_);
v___x_6226_ = lean_box(0);
v_isShared_6227_ = v_isSharedCheck_6231_;
goto v_resetjp_6225_;
}
v_resetjp_6225_:
{
lean_object* v___x_6229_; 
if (v_isShared_6227_ == 0)
{
lean_ctor_set(v___x_6226_, 1, v_res_6221_);
v___x_6229_ = v___x_6226_;
goto v_reusejp_6228_;
}
else
{
lean_object* v_reuseFailAlloc_6230_; 
v_reuseFailAlloc_6230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6230_, 0, v_pos_6224_);
lean_ctor_set(v_reuseFailAlloc_6230_, 1, v_res_6221_);
v___x_6229_ = v_reuseFailAlloc_6230_;
goto v_reusejp_6228_;
}
v_reusejp_6228_:
{
return v___x_6229_;
}
}
}
else
{
lean_object* v_pos_6233_; lean_object* v_err_6234_; lean_object* v___x_6236_; uint8_t v_isShared_6237_; uint8_t v_isSharedCheck_6241_; 
lean_dec(v_res_6221_);
v_pos_6233_ = lean_ctor_get(v___x_6223_, 0);
v_err_6234_ = lean_ctor_get(v___x_6223_, 1);
v_isSharedCheck_6241_ = !lean_is_exclusive(v___x_6223_);
if (v_isSharedCheck_6241_ == 0)
{
v___x_6236_ = v___x_6223_;
v_isShared_6237_ = v_isSharedCheck_6241_;
goto v_resetjp_6235_;
}
else
{
lean_inc(v_err_6234_);
lean_inc(v_pos_6233_);
lean_dec(v___x_6223_);
v___x_6236_ = lean_box(0);
v_isShared_6237_ = v_isSharedCheck_6241_;
goto v_resetjp_6235_;
}
v_resetjp_6235_:
{
lean_object* v___x_6239_; 
if (v_isShared_6237_ == 0)
{
v___x_6239_ = v___x_6236_;
goto v_reusejp_6238_;
}
else
{
lean_object* v_reuseFailAlloc_6240_; 
v_reuseFailAlloc_6240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6240_, 0, v_pos_6233_);
lean_ctor_set(v_reuseFailAlloc_6240_, 1, v_err_6234_);
v___x_6239_ = v_reuseFailAlloc_6240_;
goto v_reusejp_6238_;
}
v_reusejp_6238_:
{
return v___x_6239_;
}
}
}
}
else
{
return v___x_6219_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t v_c_6242_){
_start:
{
uint32_t v___x_6243_; uint32_t v___x_6251_; uint8_t v___x_6252_; 
v___x_6243_ = lean_uint8_to_uint32(v_c_6242_);
v___x_6251_ = 33;
v___x_6252_ = lean_uint32_dec_le(v___x_6251_, v___x_6243_);
if (v___x_6252_ == 0)
{
goto v___jp_6244_;
}
else
{
uint32_t v___x_6253_; uint8_t v___x_6254_; 
v___x_6253_ = 126;
v___x_6254_ = lean_uint32_dec_le(v___x_6243_, v___x_6253_);
if (v___x_6254_ == 0)
{
goto v___jp_6244_;
}
else
{
return v___x_6254_;
}
}
v___jp_6244_:
{
uint32_t v___x_6245_; uint8_t v___x_6246_; 
v___x_6245_ = 128;
v___x_6246_ = lean_uint32_dec_le(v___x_6245_, v___x_6243_);
if (v___x_6246_ == 0)
{
uint32_t v___x_6247_; uint8_t v___x_6248_; 
v___x_6247_ = 32;
v___x_6248_ = lean_uint32_dec_eq(v___x_6243_, v___x_6247_);
if (v___x_6248_ == 0)
{
uint32_t v___x_6249_; uint8_t v___x_6250_; 
v___x_6249_ = 9;
v___x_6250_ = lean_uint32_dec_eq(v___x_6243_, v___x_6249_);
return v___x_6250_;
}
else
{
return v___x_6248_;
}
}
else
{
return v___x_6246_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object* v_c_6255_){
_start:
{
uint8_t v_c_boxed_6256_; uint8_t v_res_6257_; lean_object* v_r_6258_; 
v_c_boxed_6256_ = lean_unbox(v_c_6255_);
v_res_6257_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(v_c_boxed_6256_);
v_r_6258_ = lean_box(v_res_6257_);
return v_r_6258_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t v___y_6259_){
_start:
{
uint32_t v___x_6260_; uint32_t v___x_6268_; uint8_t v___x_6269_; 
v___x_6260_ = lean_uint8_to_uint32(v___y_6259_);
v___x_6268_ = 33;
v___x_6269_ = lean_uint32_dec_le(v___x_6268_, v___x_6260_);
if (v___x_6269_ == 0)
{
goto v___jp_6261_;
}
else
{
uint32_t v___x_6270_; uint8_t v___x_6271_; 
v___x_6270_ = 126;
v___x_6271_ = lean_uint32_dec_le(v___x_6260_, v___x_6270_);
if (v___x_6271_ == 0)
{
goto v___jp_6261_;
}
else
{
return v___x_6271_;
}
}
v___jp_6261_:
{
uint32_t v___x_6262_; uint8_t v___x_6263_; 
v___x_6262_ = 128;
v___x_6263_ = lean_uint32_dec_le(v___x_6262_, v___x_6260_);
if (v___x_6263_ == 0)
{
uint32_t v___x_6264_; uint8_t v___x_6265_; 
v___x_6264_ = 32;
v___x_6265_ = lean_uint32_dec_eq(v___x_6260_, v___x_6264_);
if (v___x_6265_ == 0)
{
uint32_t v___x_6266_; uint8_t v___x_6267_; 
v___x_6266_ = 9;
v___x_6267_ = lean_uint32_dec_eq(v___x_6260_, v___x_6266_);
return v___x_6267_;
}
else
{
return v___x_6265_;
}
}
else
{
return v___x_6263_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object* v___y_6272_){
_start:
{
uint8_t v___y_559__boxed_6273_; uint8_t v_res_6274_; lean_object* v_r_6275_; 
v___y_559__boxed_6273_ = lean_unbox(v___y_6272_);
v_res_6274_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(v___y_559__boxed_6273_);
v_r_6275_ = lean_box(v_res_6274_);
return v_r_6275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object* v_limits_6277_, lean_object* v_a_6278_){
_start:
{
lean_object* v___y_6280_; lean_object* v___y_6281_; lean_object* v_maxReasonPhraseLength_6287_; lean_object* v_array_6288_; lean_object* v_idx_6289_; lean_object* v___x_6291_; uint8_t v_isShared_6292_; uint8_t v_isSharedCheck_6351_; 
v_maxReasonPhraseLength_6287_ = lean_ctor_get(v_limits_6277_, 19);
v_array_6288_ = lean_ctor_get(v_a_6278_, 0);
v_idx_6289_ = lean_ctor_get(v_a_6278_, 1);
v_isSharedCheck_6351_ = !lean_is_exclusive(v_a_6278_);
if (v_isSharedCheck_6351_ == 0)
{
v___x_6291_ = v_a_6278_;
v_isShared_6292_ = v_isSharedCheck_6351_;
goto v_resetjp_6290_;
}
else
{
lean_inc(v_idx_6289_);
lean_inc(v_array_6288_);
lean_dec(v_a_6278_);
v___x_6291_ = lean_box(0);
v_isShared_6292_ = v_isSharedCheck_6351_;
goto v_resetjp_6290_;
}
v___jp_6279_:
{
lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; lean_object* v___x_6286_; 
v___x_6282_ = l_ByteSlice_toByteArray(v___y_6280_);
v___x_6283_ = lean_unsigned_to_nat(0u);
v___x_6284_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_6285_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_6282_, v___x_6283_, v___x_6284_);
lean_dec_ref(v___x_6282_);
v___x_6286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6286_, 0, v___y_6281_);
lean_ctor_set(v___x_6286_, 1, v___x_6285_);
return v___x_6286_;
}
v_resetjp_6290_:
{
lean_object* v___f_6293_; lean_object* v___y_6295_; lean_object* v_lower_6296_; lean_object* v_upper_6297_; lean_object* v___y_6318_; lean_object* v___y_6319_; lean_object* v___y_6320_; lean_object* v___y_6321_; lean_object* v___y_6324_; lean_object* v_stop_6331_; lean_object* v___y_6333_; lean_object* v___y_6341_; lean_object* v___x_6349_; uint8_t v___x_6350_; 
v___f_6293_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0));
v_stop_6331_ = lean_nat_add(v_idx_6289_, v_maxReasonPhraseLength_6287_);
v___x_6349_ = lean_byte_array_size(v_array_6288_);
v___x_6350_ = lean_nat_dec_le(v_stop_6331_, v___x_6349_);
if (v___x_6350_ == 0)
{
v___y_6341_ = v___x_6349_;
goto v___jp_6340_;
}
else
{
lean_inc(v_stop_6331_);
v___y_6341_ = v_stop_6331_;
goto v___jp_6340_;
}
v___jp_6294_:
{
lean_object* v___x_6298_; lean_object* v___x_6299_; uint8_t v___x_6300_; 
v___x_6298_ = l_ByteArray_toByteSlice(v_array_6288_, v_lower_6296_, v_upper_6297_);
v___x_6299_ = l_ByteSlice_size(v___x_6298_);
v___x_6300_ = lean_nat_dec_eq(v___x_6299_, v_maxReasonPhraseLength_6287_);
lean_dec(v___x_6299_);
if (v___x_6300_ == 0)
{
v___y_6280_ = v___x_6298_;
v___y_6281_ = v___y_6295_;
goto v___jp_6279_;
}
else
{
lean_object* v___x_6301_; lean_object* v___x_6302_; lean_object* v_snd_6303_; lean_object* v_snd_6304_; uint8_t v___x_6305_; 
v___x_6301_ = lean_unsigned_to_nat(0u);
v___x_6302_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_6293_, v___x_6301_, v___y_6295_);
v_snd_6303_ = lean_ctor_get(v___x_6302_, 1);
lean_inc(v_snd_6303_);
lean_dec_ref(v___x_6302_);
v_snd_6304_ = lean_ctor_get(v_snd_6303_, 1);
v___x_6305_ = lean_unbox(v_snd_6304_);
if (v___x_6305_ == 0)
{
lean_object* v_fst_6306_; 
v_fst_6306_ = lean_ctor_get(v_snd_6303_, 0);
lean_inc(v_fst_6306_);
lean_dec(v_snd_6303_);
v___y_6280_ = v___x_6298_;
v___y_6281_ = v_fst_6306_;
goto v___jp_6279_;
}
else
{
lean_object* v_fst_6307_; lean_object* v___x_6309_; uint8_t v_isShared_6310_; uint8_t v_isSharedCheck_6315_; 
lean_dec_ref(v___x_6298_);
v_fst_6307_ = lean_ctor_get(v_snd_6303_, 0);
v_isSharedCheck_6315_ = !lean_is_exclusive(v_snd_6303_);
if (v_isSharedCheck_6315_ == 0)
{
lean_object* v_unused_6316_; 
v_unused_6316_ = lean_ctor_get(v_snd_6303_, 1);
lean_dec(v_unused_6316_);
v___x_6309_ = v_snd_6303_;
v_isShared_6310_ = v_isSharedCheck_6315_;
goto v_resetjp_6308_;
}
else
{
lean_inc(v_fst_6307_);
lean_dec(v_snd_6303_);
v___x_6309_ = lean_box(0);
v_isShared_6310_ = v_isSharedCheck_6315_;
goto v_resetjp_6308_;
}
v_resetjp_6308_:
{
lean_object* v___x_6311_; lean_object* v___x_6313_; 
v___x_6311_ = lean_box(0);
if (v_isShared_6310_ == 0)
{
lean_ctor_set_tag(v___x_6309_, 1);
lean_ctor_set(v___x_6309_, 1, v___x_6311_);
v___x_6313_ = v___x_6309_;
goto v_reusejp_6312_;
}
else
{
lean_object* v_reuseFailAlloc_6314_; 
v_reuseFailAlloc_6314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6314_, 0, v_fst_6307_);
lean_ctor_set(v_reuseFailAlloc_6314_, 1, v___x_6311_);
v___x_6313_ = v_reuseFailAlloc_6314_;
goto v_reusejp_6312_;
}
v_reusejp_6312_:
{
return v___x_6313_;
}
}
}
}
}
v___jp_6317_:
{
uint8_t v___x_6322_; 
v___x_6322_ = lean_nat_dec_le(v___y_6319_, v___y_6320_);
if (v___x_6322_ == 0)
{
lean_dec(v___y_6319_);
v___y_6295_ = v___y_6318_;
v_lower_6296_ = v___y_6321_;
v_upper_6297_ = v___y_6320_;
goto v___jp_6294_;
}
else
{
lean_dec(v___y_6320_);
v___y_6295_ = v___y_6318_;
v_lower_6296_ = v___y_6321_;
v_upper_6297_ = v___y_6319_;
goto v___jp_6294_;
}
}
v___jp_6323_:
{
lean_object* v___x_6326_; 
lean_inc(v___y_6324_);
lean_inc_ref(v_array_6288_);
if (v_isShared_6292_ == 0)
{
lean_ctor_set(v___x_6291_, 1, v___y_6324_);
v___x_6326_ = v___x_6291_;
goto v_reusejp_6325_;
}
else
{
lean_object* v_reuseFailAlloc_6330_; 
v_reuseFailAlloc_6330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6330_, 0, v_array_6288_);
lean_ctor_set(v_reuseFailAlloc_6330_, 1, v___y_6324_);
v___x_6326_ = v_reuseFailAlloc_6330_;
goto v_reusejp_6325_;
}
v_reusejp_6325_:
{
lean_object* v___x_6327_; lean_object* v___x_6328_; uint8_t v___x_6329_; 
v___x_6327_ = lean_unsigned_to_nat(0u);
v___x_6328_ = lean_byte_array_size(v_array_6288_);
v___x_6329_ = lean_nat_dec_le(v_idx_6289_, v___x_6327_);
if (v___x_6329_ == 0)
{
v___y_6318_ = v___x_6326_;
v___y_6319_ = v___y_6324_;
v___y_6320_ = v___x_6328_;
v___y_6321_ = v_idx_6289_;
goto v___jp_6317_;
}
else
{
lean_dec(v_idx_6289_);
v___y_6318_ = v___x_6326_;
v___y_6319_ = v___y_6324_;
v___y_6320_ = v___x_6328_;
v___y_6321_ = v___x_6327_;
goto v___jp_6317_;
}
}
}
v___jp_6332_:
{
lean_object* v___x_6334_; uint8_t v___x_6335_; 
v___x_6334_ = lean_byte_array_size(v_array_6288_);
v___x_6335_ = lean_nat_dec_le(v___x_6334_, v___y_6333_);
if (v___x_6335_ == 0)
{
lean_dec(v_stop_6331_);
v___y_6324_ = v___y_6333_;
goto v___jp_6323_;
}
else
{
uint8_t v___x_6336_; 
v___x_6336_ = lean_nat_dec_lt(v___y_6333_, v_stop_6331_);
lean_dec(v_stop_6331_);
if (v___x_6336_ == 0)
{
v___y_6324_ = v___y_6333_;
goto v___jp_6323_;
}
else
{
lean_object* v___x_6337_; lean_object* v___x_6338_; lean_object* v___x_6339_; 
lean_del_object(v___x_6291_);
lean_dec(v_idx_6289_);
v___x_6337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6337_, 0, v_array_6288_);
lean_ctor_set(v___x_6337_, 1, v___y_6333_);
v___x_6338_ = lean_box(0);
v___x_6339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6339_, 0, v___x_6337_);
lean_ctor_set(v___x_6339_, 1, v___x_6338_);
return v___x_6339_;
}
}
}
v___jp_6340_:
{
uint8_t v___x_6342_; 
v___x_6342_ = lean_nat_dec_le(v_idx_6289_, v___y_6341_);
if (v___x_6342_ == 0)
{
lean_dec(v___y_6341_);
lean_inc(v_idx_6289_);
v___y_6333_ = v_idx_6289_;
goto v___jp_6332_;
}
else
{
lean_object* v___x_6343_; uint8_t v___x_6344_; 
v___x_6343_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_6344_ = lean_nat_dec_lt(v___y_6341_, v___x_6343_);
if (v___x_6344_ == 0)
{
lean_dec(v___y_6341_);
lean_inc(v_idx_6289_);
v___y_6333_ = v_idx_6289_;
goto v___jp_6332_;
}
else
{
size_t v___x_6345_; size_t v___x_6346_; size_t v___x_6347_; lean_object* v___x_6348_; 
v___x_6345_ = lean_usize_of_nat(v_idx_6289_);
v___x_6346_ = lean_usize_of_nat(v___y_6341_);
lean_dec(v___y_6341_);
v___x_6347_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_array_6288_, v___x_6345_, v___x_6346_);
v___x_6348_ = lean_usize_to_nat(v___x_6347_);
v___y_6333_ = v___x_6348_;
goto v___jp_6332_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object* v_limits_6352_, lean_object* v_a_6353_){
_start:
{
lean_object* v_res_6354_; 
v_res_6354_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6352_, v_a_6353_);
lean_dec_ref(v_limits_6352_);
return v_res_6354_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object* v_x_6355_){
_start:
{
if (lean_obj_tag(v_x_6355_) == 0)
{
uint8_t v___x_6356_; 
v___x_6356_ = 1;
return v___x_6356_;
}
else
{
lean_object* v_head_6357_; lean_object* v_tail_6358_; uint32_t v___x_6364_; uint32_t v___x_6365_; uint8_t v___x_6366_; 
v_head_6357_ = lean_ctor_get(v_x_6355_, 0);
v_tail_6358_ = lean_ctor_get(v_x_6355_, 1);
v___x_6364_ = 9;
v___x_6365_ = lean_unbox_uint32(v_head_6357_);
v___x_6366_ = lean_uint32_dec_eq(v___x_6365_, v___x_6364_);
if (v___x_6366_ == 0)
{
uint32_t v___x_6367_; uint32_t v___x_6368_; uint8_t v___x_6369_; 
v___x_6367_ = 32;
v___x_6368_ = lean_unbox_uint32(v_head_6357_);
v___x_6369_ = lean_uint32_dec_eq(v___x_6368_, v___x_6367_);
if (v___x_6369_ == 0)
{
uint32_t v___x_6370_; uint32_t v___x_6371_; uint8_t v___x_6372_; 
v___x_6370_ = 33;
v___x_6371_ = lean_unbox_uint32(v_head_6357_);
v___x_6372_ = lean_uint32_dec_le(v___x_6370_, v___x_6371_);
if (v___x_6372_ == 0)
{
goto v___jp_6359_;
}
else
{
uint32_t v___x_6373_; uint32_t v___x_6374_; uint8_t v___x_6375_; 
v___x_6373_ = 126;
v___x_6374_ = lean_unbox_uint32(v_head_6357_);
v___x_6375_ = lean_uint32_dec_le(v___x_6374_, v___x_6373_);
if (v___x_6375_ == 0)
{
goto v___jp_6359_;
}
else
{
v_x_6355_ = v_tail_6358_;
goto _start;
}
}
}
else
{
v_x_6355_ = v_tail_6358_;
goto _start;
}
}
else
{
v_x_6355_ = v_tail_6358_;
goto _start;
}
v___jp_6359_:
{
uint32_t v___x_6360_; uint32_t v___x_6361_; uint8_t v___x_6362_; 
v___x_6360_ = 128;
v___x_6361_ = lean_unbox_uint32(v_head_6357_);
v___x_6362_ = lean_uint32_dec_le(v___x_6360_, v___x_6361_);
if (v___x_6362_ == 0)
{
return v___x_6362_;
}
else
{
v_x_6355_ = v_tail_6358_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object* v_x_6379_){
_start:
{
uint8_t v_res_6380_; lean_object* v_r_6381_; 
v_res_6380_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v_x_6379_);
lean_dec(v_x_6379_);
v_r_6381_ = lean_box(v_res_6380_);
return v_r_6381_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object* v_limits_6385_, lean_object* v_a_6386_){
_start:
{
lean_object* v___y_6391_; lean_object* v___y_6395_; lean_object* v_array_6398_; lean_object* v_idx_6399_; lean_object* v___x_6400_; uint8_t v___x_6401_; 
v_array_6398_ = lean_ctor_get(v_a_6386_, 0);
v_idx_6399_ = lean_ctor_get(v_a_6386_, 1);
v___x_6400_ = lean_byte_array_size(v_array_6398_);
v___x_6401_ = lean_nat_dec_lt(v_idx_6399_, v___x_6400_);
if (v___x_6401_ == 0)
{
lean_object* v___x_6402_; lean_object* v___x_6403_; 
v___x_6402_ = lean_box(0);
v___x_6403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6403_, 0, v_a_6386_);
lean_ctor_set(v___x_6403_, 1, v___x_6402_);
return v___x_6403_;
}
else
{
uint8_t v_c_6404_; uint8_t v___x_6405_; uint8_t v___x_6406_; 
v_c_6404_ = lean_byte_array_fget(v_array_6398_, v_idx_6399_);
v___x_6405_ = 48;
v___x_6406_ = lean_uint8_dec_le(v___x_6405_, v_c_6404_);
if (v___x_6406_ == 0)
{
goto v___jp_6387_;
}
else
{
uint8_t v___x_6407_; uint8_t v___x_6408_; 
v___x_6407_ = 57;
v___x_6408_ = lean_uint8_dec_le(v_c_6404_, v___x_6407_);
if (v___x_6408_ == 0)
{
goto v___jp_6387_;
}
else
{
lean_object* v___x_6410_; uint8_t v_isShared_6411_; uint8_t v_isSharedCheck_6508_; 
lean_inc(v_idx_6399_);
lean_inc_ref(v_array_6398_);
v_isSharedCheck_6508_ = !lean_is_exclusive(v_a_6386_);
if (v_isSharedCheck_6508_ == 0)
{
lean_object* v_unused_6509_; lean_object* v_unused_6510_; 
v_unused_6509_ = lean_ctor_get(v_a_6386_, 1);
lean_dec(v_unused_6509_);
v_unused_6510_ = lean_ctor_get(v_a_6386_, 0);
lean_dec(v_unused_6510_);
v___x_6410_ = v_a_6386_;
v_isShared_6411_ = v_isSharedCheck_6508_;
goto v_resetjp_6409_;
}
else
{
lean_dec(v_a_6386_);
v___x_6410_ = lean_box(0);
v_isShared_6411_ = v_isSharedCheck_6508_;
goto v_resetjp_6409_;
}
v_resetjp_6409_:
{
lean_object* v___x_6412_; lean_object* v___x_6413_; lean_object* v_it_x27_6415_; 
v___x_6412_ = lean_unsigned_to_nat(1u);
v___x_6413_ = lean_nat_add(v_idx_6399_, v___x_6412_);
lean_dec(v_idx_6399_);
lean_inc(v___x_6413_);
lean_inc_ref(v_array_6398_);
if (v_isShared_6411_ == 0)
{
lean_ctor_set(v___x_6410_, 1, v___x_6413_);
v_it_x27_6415_ = v___x_6410_;
goto v_reusejp_6414_;
}
else
{
lean_object* v_reuseFailAlloc_6507_; 
v_reuseFailAlloc_6507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6507_, 0, v_array_6398_);
lean_ctor_set(v_reuseFailAlloc_6507_, 1, v___x_6413_);
v_it_x27_6415_ = v_reuseFailAlloc_6507_;
goto v_reusejp_6414_;
}
v_reusejp_6414_:
{
uint8_t v___x_6419_; 
v___x_6419_ = lean_nat_dec_lt(v___x_6413_, v___x_6400_);
if (v___x_6419_ == 0)
{
lean_object* v___x_6420_; lean_object* v___x_6421_; 
lean_dec(v___x_6413_);
lean_dec_ref(v_array_6398_);
v___x_6420_ = lean_box(0);
v___x_6421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6421_, 0, v_it_x27_6415_);
lean_ctor_set(v___x_6421_, 1, v___x_6420_);
return v___x_6421_;
}
else
{
uint8_t v_c_6422_; uint8_t v___x_6423_; 
v_c_6422_ = lean_byte_array_fget(v_array_6398_, v___x_6413_);
v___x_6423_ = lean_uint8_dec_le(v___x_6405_, v_c_6422_);
if (v___x_6423_ == 0)
{
lean_dec(v___x_6413_);
lean_dec_ref(v_array_6398_);
goto v___jp_6416_;
}
else
{
uint8_t v___x_6424_; 
v___x_6424_ = lean_uint8_dec_le(v_c_6422_, v___x_6407_);
if (v___x_6424_ == 0)
{
lean_dec(v___x_6413_);
lean_dec_ref(v_array_6398_);
goto v___jp_6416_;
}
else
{
lean_object* v___x_6425_; lean_object* v_it_x27_6426_; uint8_t v___x_6430_; 
lean_dec_ref(v_it_x27_6415_);
v___x_6425_ = lean_nat_add(v___x_6413_, v___x_6412_);
lean_dec(v___x_6413_);
lean_inc(v___x_6425_);
lean_inc_ref(v_array_6398_);
v_it_x27_6426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6426_, 0, v_array_6398_);
lean_ctor_set(v_it_x27_6426_, 1, v___x_6425_);
v___x_6430_ = lean_nat_dec_lt(v___x_6425_, v___x_6400_);
if (v___x_6430_ == 0)
{
lean_object* v___x_6431_; lean_object* v___x_6432_; 
lean_dec(v___x_6425_);
lean_dec_ref(v_array_6398_);
v___x_6431_ = lean_box(0);
v___x_6432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6432_, 0, v_it_x27_6426_);
lean_ctor_set(v___x_6432_, 1, v___x_6431_);
return v___x_6432_;
}
else
{
uint8_t v_c_6433_; uint8_t v___x_6434_; 
v_c_6433_ = lean_byte_array_fget(v_array_6398_, v___x_6425_);
v___x_6434_ = lean_uint8_dec_le(v___x_6405_, v_c_6433_);
if (v___x_6434_ == 0)
{
lean_dec(v___x_6425_);
lean_dec_ref(v_array_6398_);
goto v___jp_6427_;
}
else
{
uint8_t v___x_6435_; 
v___x_6435_ = lean_uint8_dec_le(v_c_6433_, v___x_6407_);
if (v___x_6435_ == 0)
{
lean_dec(v___x_6425_);
lean_dec_ref(v_array_6398_);
goto v___jp_6427_;
}
else
{
lean_object* v___x_6436_; uint32_t v___x_6437_; uint32_t v___x_6438_; lean_object* v___x_6439_; lean_object* v_it_x27_6440_; uint32_t v___x_6441_; lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; lean_object* v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; lean_object* v___x_6449_; lean_object* v___x_6450_; lean_object* v___x_6451_; lean_object* v___x_6452_; lean_object* v___x_6453_; lean_object* v___y_6455_; lean_object* v___y_6456_; lean_object* v_pos_6487_; lean_object* v_idx_6488_; lean_object* v_err_6489_; uint8_t v___x_6493_; 
lean_dec_ref_known(v_it_x27_6426_, 2);
v___x_6436_ = lean_unsigned_to_nat(48u);
v___x_6437_ = lean_uint8_to_uint32(v_c_6404_);
v___x_6438_ = lean_uint8_to_uint32(v_c_6422_);
v___x_6439_ = lean_nat_add(v___x_6425_, v___x_6412_);
lean_dec(v___x_6425_);
lean_inc(v___x_6439_);
lean_inc_ref(v_array_6398_);
v_it_x27_6440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6440_, 0, v_array_6398_);
lean_ctor_set(v_it_x27_6440_, 1, v___x_6439_);
v___x_6441_ = lean_uint8_to_uint32(v_c_6433_);
v___x_6442_ = lean_uint32_to_nat(v___x_6437_);
v___x_6443_ = lean_nat_sub(v___x_6442_, v___x_6436_);
lean_dec(v___x_6442_);
v___x_6444_ = lean_unsigned_to_nat(100u);
v___x_6445_ = lean_nat_mul(v___x_6443_, v___x_6444_);
lean_dec(v___x_6443_);
v___x_6446_ = lean_uint32_to_nat(v___x_6438_);
v___x_6447_ = lean_nat_sub(v___x_6446_, v___x_6436_);
lean_dec(v___x_6446_);
v___x_6448_ = lean_unsigned_to_nat(10u);
v___x_6449_ = lean_nat_mul(v___x_6447_, v___x_6448_);
lean_dec(v___x_6447_);
v___x_6450_ = lean_nat_add(v___x_6445_, v___x_6449_);
lean_dec(v___x_6449_);
lean_dec(v___x_6445_);
v___x_6451_ = lean_uint32_to_nat(v___x_6441_);
v___x_6452_ = lean_nat_sub(v___x_6451_, v___x_6436_);
lean_dec(v___x_6451_);
v___x_6453_ = lean_nat_add(v___x_6450_, v___x_6452_);
lean_dec(v___x_6452_);
lean_dec(v___x_6450_);
v___x_6493_ = lean_nat_dec_lt(v___x_6439_, v___x_6400_);
if (v___x_6493_ == 0)
{
lean_object* v___x_6494_; 
lean_dec_ref(v_array_6398_);
v___x_6494_ = lean_box(0);
lean_inc(v___x_6439_);
v_pos_6487_ = v_it_x27_6440_;
v_idx_6488_ = v___x_6439_;
v_err_6489_ = v___x_6494_;
goto v___jp_6486_;
}
else
{
uint8_t v___x_6495_; uint8_t v_got_6496_; uint8_t v___x_6497_; 
v___x_6495_ = 32;
v_got_6496_ = lean_byte_array_fget(v_array_6398_, v___x_6439_);
v___x_6497_ = lean_uint8_dec_eq(v_got_6496_, v___x_6495_);
if (v___x_6497_ == 0)
{
lean_object* v___x_6498_; 
lean_dec_ref(v_array_6398_);
v___x_6498_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
lean_inc(v___x_6439_);
v_pos_6487_ = v_it_x27_6440_;
v_idx_6488_ = v___x_6439_;
v_err_6489_ = v___x_6498_;
goto v___jp_6486_;
}
else
{
lean_object* v___x_6499_; lean_object* v___x_6500_; lean_object* v___x_6501_; 
lean_dec_ref_known(v_it_x27_6440_, 2);
v___x_6499_ = lean_nat_add(v___x_6439_, v___x_6412_);
v___x_6500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6500_, 0, v_array_6398_);
lean_ctor_set(v___x_6500_, 1, v___x_6499_);
v___x_6501_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6385_, v___x_6500_);
if (lean_obj_tag(v___x_6501_) == 0)
{
lean_object* v_pos_6502_; lean_object* v_res_6503_; 
lean_dec(v___x_6439_);
v_pos_6502_ = lean_ctor_get(v___x_6501_, 0);
lean_inc(v_pos_6502_);
v_res_6503_ = lean_ctor_get(v___x_6501_, 1);
lean_inc(v_res_6503_);
lean_dec_ref_known(v___x_6501_, 2);
v___y_6455_ = v_pos_6502_;
v___y_6456_ = v_res_6503_;
goto v___jp_6454_;
}
else
{
lean_object* v_pos_6504_; lean_object* v___x_6505_; lean_object* v_idx_6506_; 
v_pos_6504_ = lean_ctor_get(v___x_6501_, 0);
lean_inc(v_pos_6504_);
lean_dec_ref_known(v___x_6501_, 2);
v___x_6505_ = lean_box(0);
v_idx_6506_ = lean_ctor_get(v_pos_6504_, 1);
lean_inc(v_idx_6506_);
v_pos_6487_ = v_pos_6504_;
v_idx_6488_ = v_idx_6506_;
v_err_6489_ = v___x_6505_;
goto v___jp_6486_;
}
}
}
v___jp_6454_:
{
lean_object* v___x_6457_; lean_object* v___x_6458_; 
v___x_6457_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6458_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6457_, v___y_6455_);
if (lean_obj_tag(v___x_6458_) == 0)
{
lean_object* v_pos_6459_; lean_object* v___x_6461_; uint8_t v_isShared_6462_; uint8_t v_isSharedCheck_6475_; 
v_pos_6459_ = lean_ctor_get(v___x_6458_, 0);
v_isSharedCheck_6475_ = !lean_is_exclusive(v___x_6458_);
if (v_isSharedCheck_6475_ == 0)
{
lean_object* v_unused_6476_; 
v_unused_6476_ = lean_ctor_get(v___x_6458_, 1);
lean_dec(v_unused_6476_);
v___x_6461_ = v___x_6458_;
v_isShared_6462_ = v_isSharedCheck_6475_;
goto v_resetjp_6460_;
}
else
{
lean_inc(v_pos_6459_);
lean_dec(v___x_6458_);
v___x_6461_ = lean_box(0);
v_isShared_6462_ = v_isSharedCheck_6475_;
goto v_resetjp_6460_;
}
v_resetjp_6460_:
{
uint8_t v___x_6463_; 
v___x_6463_ = lean_nat_dec_lt(v___x_6453_, v___x_6444_);
if (v___x_6463_ == 0)
{
lean_object* v___x_6464_; uint8_t v___x_6465_; 
v___x_6464_ = lean_unsigned_to_nat(600u);
v___x_6465_ = lean_nat_dec_le(v___x_6464_, v___x_6453_);
if (v___x_6465_ == 0)
{
lean_object* v___x_6466_; uint8_t v___x_6467_; 
lean_inc_ref(v___y_6456_);
v___x_6466_ = l_String_toListImpl(v___y_6456_);
v___x_6467_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v___x_6466_);
lean_dec(v___x_6466_);
if (v___x_6467_ == 0)
{
lean_del_object(v___x_6461_);
lean_dec_ref(v___y_6456_);
lean_dec(v___x_6453_);
v___y_6395_ = v_pos_6459_;
goto v___jp_6394_;
}
else
{
lean_object* v___x_6468_; uint16_t v___x_6469_; lean_object* v___x_6470_; 
v___x_6468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6468_, 0, v___y_6456_);
v___x_6469_ = lean_uint16_of_nat(v___x_6453_);
lean_dec(v___x_6453_);
v___x_6470_ = l_Std_Http_Status_ofCode(v___x_6468_, v___x_6469_);
if (lean_obj_tag(v___x_6470_) == 1)
{
lean_object* v_val_6471_; lean_object* v___x_6473_; 
v_val_6471_ = lean_ctor_get(v___x_6470_, 0);
lean_inc(v_val_6471_);
lean_dec_ref_known(v___x_6470_, 1);
if (v_isShared_6462_ == 0)
{
lean_ctor_set(v___x_6461_, 1, v_val_6471_);
v___x_6473_ = v___x_6461_;
goto v_reusejp_6472_;
}
else
{
lean_object* v_reuseFailAlloc_6474_; 
v_reuseFailAlloc_6474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6474_, 0, v_pos_6459_);
lean_ctor_set(v_reuseFailAlloc_6474_, 1, v_val_6471_);
v___x_6473_ = v_reuseFailAlloc_6474_;
goto v_reusejp_6472_;
}
v_reusejp_6472_:
{
return v___x_6473_;
}
}
else
{
lean_dec(v___x_6470_);
lean_del_object(v___x_6461_);
v___y_6395_ = v_pos_6459_;
goto v___jp_6394_;
}
}
}
else
{
lean_del_object(v___x_6461_);
lean_dec_ref(v___y_6456_);
lean_dec(v___x_6453_);
v___y_6391_ = v_pos_6459_;
goto v___jp_6390_;
}
}
else
{
lean_del_object(v___x_6461_);
lean_dec_ref(v___y_6456_);
lean_dec(v___x_6453_);
v___y_6391_ = v_pos_6459_;
goto v___jp_6390_;
}
}
}
else
{
lean_object* v_pos_6477_; lean_object* v_err_6478_; lean_object* v___x_6480_; uint8_t v_isShared_6481_; uint8_t v_isSharedCheck_6485_; 
lean_dec_ref(v___y_6456_);
lean_dec(v___x_6453_);
v_pos_6477_ = lean_ctor_get(v___x_6458_, 0);
v_err_6478_ = lean_ctor_get(v___x_6458_, 1);
v_isSharedCheck_6485_ = !lean_is_exclusive(v___x_6458_);
if (v_isSharedCheck_6485_ == 0)
{
v___x_6480_ = v___x_6458_;
v_isShared_6481_ = v_isSharedCheck_6485_;
goto v_resetjp_6479_;
}
else
{
lean_inc(v_err_6478_);
lean_inc(v_pos_6477_);
lean_dec(v___x_6458_);
v___x_6480_ = lean_box(0);
v_isShared_6481_ = v_isSharedCheck_6485_;
goto v_resetjp_6479_;
}
v_resetjp_6479_:
{
lean_object* v___x_6483_; 
if (v_isShared_6481_ == 0)
{
v___x_6483_ = v___x_6480_;
goto v_reusejp_6482_;
}
else
{
lean_object* v_reuseFailAlloc_6484_; 
v_reuseFailAlloc_6484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6484_, 0, v_pos_6477_);
lean_ctor_set(v_reuseFailAlloc_6484_, 1, v_err_6478_);
v___x_6483_ = v_reuseFailAlloc_6484_;
goto v_reusejp_6482_;
}
v_reusejp_6482_:
{
return v___x_6483_;
}
}
}
}
v___jp_6486_:
{
uint8_t v___x_6490_; 
v___x_6490_ = lean_nat_dec_eq(v___x_6439_, v_idx_6488_);
lean_dec(v_idx_6488_);
lean_dec(v___x_6439_);
if (v___x_6490_ == 0)
{
lean_object* v___x_6491_; 
lean_dec(v___x_6453_);
lean_inc(v_err_6489_);
v___x_6491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6491_, 0, v_pos_6487_);
lean_ctor_set(v___x_6491_, 1, v_err_6489_);
return v___x_6491_;
}
else
{
lean_object* v___x_6492_; 
v___x_6492_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___y_6455_ = v_pos_6487_;
v___y_6456_ = v___x_6492_;
goto v___jp_6454_;
}
}
}
}
}
v___jp_6427_:
{
lean_object* v___x_6428_; lean_object* v___x_6429_; 
v___x_6428_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6429_, 0, v_it_x27_6426_);
lean_ctor_set(v___x_6429_, 1, v___x_6428_);
return v___x_6429_;
}
}
}
}
v___jp_6416_:
{
lean_object* v___x_6417_; lean_object* v___x_6418_; 
v___x_6417_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6418_, 0, v_it_x27_6415_);
lean_ctor_set(v___x_6418_, 1, v___x_6417_);
return v___x_6418_;
}
}
}
}
}
}
v___jp_6387_:
{
lean_object* v___x_6388_; lean_object* v___x_6389_; 
v___x_6388_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6389_, 0, v_a_6386_);
lean_ctor_set(v___x_6389_, 1, v___x_6388_);
return v___x_6389_;
}
v___jp_6390_:
{
lean_object* v___x_6392_; lean_object* v___x_6393_; 
v___x_6392_ = lean_box(52);
v___x_6393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6393_, 0, v___y_6391_);
lean_ctor_set(v___x_6393_, 1, v___x_6392_);
return v___x_6393_;
}
v___jp_6394_:
{
lean_object* v___x_6396_; lean_object* v___x_6397_; 
v___x_6396_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1));
v___x_6397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6397_, 0, v___y_6395_);
lean_ctor_set(v___x_6397_, 1, v___x_6396_);
return v___x_6397_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object* v_limits_6511_, lean_object* v_a_6512_){
_start:
{
lean_object* v_res_6513_; 
v_res_6513_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6511_, v_a_6512_);
lean_dec_ref(v_limits_6511_);
return v_res_6513_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object* v_limits_6514_, lean_object* v_a_6515_){
_start:
{
lean_object* v___x_6516_; 
v___x_6516_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6515_);
if (lean_obj_tag(v___x_6516_) == 0)
{
lean_object* v_pos_6517_; lean_object* v_res_6518_; lean_object* v___x_6520_; uint8_t v_isShared_6521_; uint8_t v_isSharedCheck_6592_; 
v_pos_6517_ = lean_ctor_get(v___x_6516_, 0);
v_res_6518_ = lean_ctor_get(v___x_6516_, 1);
v_isSharedCheck_6592_ = !lean_is_exclusive(v___x_6516_);
if (v_isSharedCheck_6592_ == 0)
{
v___x_6520_ = v___x_6516_;
v_isShared_6521_ = v_isSharedCheck_6592_;
goto v_resetjp_6519_;
}
else
{
lean_inc(v_res_6518_);
lean_inc(v_pos_6517_);
lean_dec(v___x_6516_);
v___x_6520_ = lean_box(0);
v_isShared_6521_ = v_isSharedCheck_6592_;
goto v_resetjp_6519_;
}
v_resetjp_6519_:
{
lean_object* v_array_6522_; lean_object* v_idx_6523_; lean_object* v___x_6524_; uint8_t v___x_6525_; 
v_array_6522_ = lean_ctor_get(v_pos_6517_, 0);
v_idx_6523_ = lean_ctor_get(v_pos_6517_, 1);
v___x_6524_ = lean_byte_array_size(v_array_6522_);
v___x_6525_ = lean_nat_dec_lt(v_idx_6523_, v___x_6524_);
if (v___x_6525_ == 0)
{
lean_object* v___x_6526_; lean_object* v___x_6528_; 
lean_dec(v_res_6518_);
v___x_6526_ = lean_box(0);
if (v_isShared_6521_ == 0)
{
lean_ctor_set_tag(v___x_6520_, 1);
lean_ctor_set(v___x_6520_, 1, v___x_6526_);
v___x_6528_ = v___x_6520_;
goto v_reusejp_6527_;
}
else
{
lean_object* v_reuseFailAlloc_6529_; 
v_reuseFailAlloc_6529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6529_, 0, v_pos_6517_);
lean_ctor_set(v_reuseFailAlloc_6529_, 1, v___x_6526_);
v___x_6528_ = v_reuseFailAlloc_6529_;
goto v_reusejp_6527_;
}
v_reusejp_6527_:
{
return v___x_6528_;
}
}
else
{
uint8_t v___x_6530_; uint8_t v_got_6531_; uint8_t v___x_6532_; 
v___x_6530_ = 32;
v_got_6531_ = lean_byte_array_fget(v_array_6522_, v_idx_6523_);
v___x_6532_ = lean_uint8_dec_eq(v_got_6531_, v___x_6530_);
if (v___x_6532_ == 0)
{
lean_object* v___x_6533_; lean_object* v___x_6535_; 
lean_dec(v_res_6518_);
v___x_6533_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6521_ == 0)
{
lean_ctor_set_tag(v___x_6520_, 1);
lean_ctor_set(v___x_6520_, 1, v___x_6533_);
v___x_6535_ = v___x_6520_;
goto v_reusejp_6534_;
}
else
{
lean_object* v_reuseFailAlloc_6536_; 
v_reuseFailAlloc_6536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6536_, 0, v_pos_6517_);
lean_ctor_set(v_reuseFailAlloc_6536_, 1, v___x_6533_);
v___x_6535_ = v_reuseFailAlloc_6536_;
goto v_reusejp_6534_;
}
v_reusejp_6534_:
{
return v___x_6535_;
}
}
else
{
lean_object* v___x_6538_; uint8_t v_isShared_6539_; uint8_t v_isSharedCheck_6589_; 
lean_inc(v_idx_6523_);
lean_inc_ref(v_array_6522_);
v_isSharedCheck_6589_ = !lean_is_exclusive(v_pos_6517_);
if (v_isSharedCheck_6589_ == 0)
{
lean_object* v_unused_6590_; lean_object* v_unused_6591_; 
v_unused_6590_ = lean_ctor_get(v_pos_6517_, 1);
lean_dec(v_unused_6590_);
v_unused_6591_ = lean_ctor_get(v_pos_6517_, 0);
lean_dec(v_unused_6591_);
v___x_6538_ = v_pos_6517_;
v_isShared_6539_ = v_isSharedCheck_6589_;
goto v_resetjp_6537_;
}
else
{
lean_dec(v_pos_6517_);
v___x_6538_ = lean_box(0);
v_isShared_6539_ = v_isSharedCheck_6589_;
goto v_resetjp_6537_;
}
v_resetjp_6537_:
{
lean_object* v_fst_6540_; lean_object* v_snd_6541_; lean_object* v___x_6543_; uint8_t v_isShared_6544_; uint8_t v_isSharedCheck_6588_; 
v_fst_6540_ = lean_ctor_get(v_res_6518_, 0);
v_snd_6541_ = lean_ctor_get(v_res_6518_, 1);
v_isSharedCheck_6588_ = !lean_is_exclusive(v_res_6518_);
if (v_isSharedCheck_6588_ == 0)
{
v___x_6543_ = v_res_6518_;
v_isShared_6544_ = v_isSharedCheck_6588_;
goto v_resetjp_6542_;
}
else
{
lean_inc(v_snd_6541_);
lean_inc(v_fst_6540_);
lean_dec(v_res_6518_);
v___x_6543_ = lean_box(0);
v_isShared_6544_ = v_isSharedCheck_6588_;
goto v_resetjp_6542_;
}
v_resetjp_6542_:
{
lean_object* v___x_6545_; lean_object* v___x_6546_; lean_object* v___x_6548_; 
v___x_6545_ = lean_unsigned_to_nat(1u);
v___x_6546_ = lean_nat_add(v_idx_6523_, v___x_6545_);
lean_dec(v_idx_6523_);
if (v_isShared_6539_ == 0)
{
lean_ctor_set(v___x_6538_, 1, v___x_6546_);
v___x_6548_ = v___x_6538_;
goto v_reusejp_6547_;
}
else
{
lean_object* v_reuseFailAlloc_6587_; 
v_reuseFailAlloc_6587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6587_, 0, v_array_6522_);
lean_ctor_set(v_reuseFailAlloc_6587_, 1, v___x_6546_);
v___x_6548_ = v_reuseFailAlloc_6587_;
goto v_reusejp_6547_;
}
v_reusejp_6547_:
{
lean_object* v___x_6549_; 
v___x_6549_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6514_, v___x_6548_);
if (lean_obj_tag(v___x_6549_) == 0)
{
lean_object* v_pos_6550_; lean_object* v_res_6551_; lean_object* v___x_6553_; uint8_t v_isShared_6554_; uint8_t v_isSharedCheck_6577_; 
v_pos_6550_ = lean_ctor_get(v___x_6549_, 0);
v_res_6551_ = lean_ctor_get(v___x_6549_, 1);
v_isSharedCheck_6577_ = !lean_is_exclusive(v___x_6549_);
if (v_isSharedCheck_6577_ == 0)
{
v___x_6553_ = v___x_6549_;
v_isShared_6554_ = v_isSharedCheck_6577_;
goto v_resetjp_6552_;
}
else
{
lean_inc(v_res_6551_);
lean_inc(v_pos_6550_);
lean_dec(v___x_6549_);
v___x_6553_ = lean_box(0);
v_isShared_6554_ = v_isSharedCheck_6577_;
goto v_resetjp_6552_;
}
v_resetjp_6552_:
{
uint8_t v___x_6560_; 
v___x_6560_ = lean_nat_dec_eq(v_fst_6540_, v___x_6545_);
lean_dec(v_fst_6540_);
if (v___x_6560_ == 0)
{
lean_del_object(v___x_6543_);
goto v___jp_6561_;
}
else
{
uint8_t v___x_6570_; 
v___x_6570_ = lean_nat_dec_le(v___x_6545_, v_snd_6541_);
if (v___x_6570_ == 0)
{
lean_del_object(v___x_6543_);
goto v___jp_6561_;
}
else
{
uint8_t v___x_6571_; lean_object* v___x_6572_; lean_object* v___x_6573_; lean_object* v___x_6575_; 
lean_del_object(v___x_6553_);
lean_dec(v_snd_6541_);
lean_del_object(v___x_6520_);
v___x_6571_ = 1;
v___x_6572_ = l_Std_Http_Headers_empty;
v___x_6573_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6573_, 0, v_res_6551_);
lean_ctor_set(v___x_6573_, 1, v___x_6572_);
lean_ctor_set_uint8(v___x_6573_, sizeof(void*)*2, v___x_6571_);
if (v_isShared_6544_ == 0)
{
lean_ctor_set(v___x_6543_, 1, v___x_6573_);
lean_ctor_set(v___x_6543_, 0, v_pos_6550_);
v___x_6575_ = v___x_6543_;
goto v_reusejp_6574_;
}
else
{
lean_object* v_reuseFailAlloc_6576_; 
v_reuseFailAlloc_6576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6576_, 0, v_pos_6550_);
lean_ctor_set(v_reuseFailAlloc_6576_, 1, v___x_6573_);
v___x_6575_ = v_reuseFailAlloc_6576_;
goto v_reusejp_6574_;
}
v_reusejp_6574_:
{
return v___x_6575_;
}
}
}
v___jp_6555_:
{
lean_object* v___x_6556_; lean_object* v___x_6558_; 
v___x_6556_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_6554_ == 0)
{
lean_ctor_set_tag(v___x_6553_, 1);
lean_ctor_set(v___x_6553_, 1, v___x_6556_);
v___x_6558_ = v___x_6553_;
goto v_reusejp_6557_;
}
else
{
lean_object* v_reuseFailAlloc_6559_; 
v_reuseFailAlloc_6559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6559_, 0, v_pos_6550_);
lean_ctor_set(v_reuseFailAlloc_6559_, 1, v___x_6556_);
v___x_6558_ = v_reuseFailAlloc_6559_;
goto v_reusejp_6557_;
}
v_reusejp_6557_:
{
return v___x_6558_;
}
}
v___jp_6561_:
{
if (v___x_6560_ == 0)
{
lean_dec(v_res_6551_);
lean_dec(v_snd_6541_);
lean_del_object(v___x_6520_);
goto v___jp_6555_;
}
else
{
lean_object* v___x_6562_; uint8_t v___x_6563_; 
v___x_6562_ = lean_unsigned_to_nat(0u);
v___x_6563_ = lean_nat_dec_eq(v_snd_6541_, v___x_6562_);
lean_dec(v_snd_6541_);
if (v___x_6563_ == 0)
{
lean_dec(v_res_6551_);
lean_del_object(v___x_6520_);
goto v___jp_6555_;
}
else
{
uint8_t v___x_6564_; lean_object* v___x_6565_; lean_object* v___x_6566_; lean_object* v___x_6568_; 
lean_del_object(v___x_6553_);
v___x_6564_ = 0;
v___x_6565_ = l_Std_Http_Headers_empty;
v___x_6566_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6566_, 0, v_res_6551_);
lean_ctor_set(v___x_6566_, 1, v___x_6565_);
lean_ctor_set_uint8(v___x_6566_, sizeof(void*)*2, v___x_6564_);
if (v_isShared_6521_ == 0)
{
lean_ctor_set(v___x_6520_, 1, v___x_6566_);
lean_ctor_set(v___x_6520_, 0, v_pos_6550_);
v___x_6568_ = v___x_6520_;
goto v_reusejp_6567_;
}
else
{
lean_object* v_reuseFailAlloc_6569_; 
v_reuseFailAlloc_6569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6569_, 0, v_pos_6550_);
lean_ctor_set(v_reuseFailAlloc_6569_, 1, v___x_6566_);
v___x_6568_ = v_reuseFailAlloc_6569_;
goto v_reusejp_6567_;
}
v_reusejp_6567_:
{
return v___x_6568_;
}
}
}
}
}
}
else
{
lean_object* v_pos_6578_; lean_object* v_err_6579_; lean_object* v___x_6581_; uint8_t v_isShared_6582_; uint8_t v_isSharedCheck_6586_; 
lean_del_object(v___x_6543_);
lean_dec(v_snd_6541_);
lean_dec(v_fst_6540_);
lean_del_object(v___x_6520_);
v_pos_6578_ = lean_ctor_get(v___x_6549_, 0);
v_err_6579_ = lean_ctor_get(v___x_6549_, 1);
v_isSharedCheck_6586_ = !lean_is_exclusive(v___x_6549_);
if (v_isSharedCheck_6586_ == 0)
{
v___x_6581_ = v___x_6549_;
v_isShared_6582_ = v_isSharedCheck_6586_;
goto v_resetjp_6580_;
}
else
{
lean_inc(v_err_6579_);
lean_inc(v_pos_6578_);
lean_dec(v___x_6549_);
v___x_6581_ = lean_box(0);
v_isShared_6582_ = v_isSharedCheck_6586_;
goto v_resetjp_6580_;
}
v_resetjp_6580_:
{
lean_object* v___x_6584_; 
if (v_isShared_6582_ == 0)
{
v___x_6584_ = v___x_6581_;
goto v_reusejp_6583_;
}
else
{
lean_object* v_reuseFailAlloc_6585_; 
v_reuseFailAlloc_6585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6585_, 0, v_pos_6578_);
lean_ctor_set(v_reuseFailAlloc_6585_, 1, v_err_6579_);
v___x_6584_ = v_reuseFailAlloc_6585_;
goto v_reusejp_6583_;
}
v_reusejp_6583_:
{
return v___x_6584_;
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
lean_object* v_pos_6593_; lean_object* v_err_6594_; lean_object* v___x_6596_; uint8_t v_isShared_6597_; uint8_t v_isSharedCheck_6601_; 
v_pos_6593_ = lean_ctor_get(v___x_6516_, 0);
v_err_6594_ = lean_ctor_get(v___x_6516_, 1);
v_isSharedCheck_6601_ = !lean_is_exclusive(v___x_6516_);
if (v_isSharedCheck_6601_ == 0)
{
v___x_6596_ = v___x_6516_;
v_isShared_6597_ = v_isSharedCheck_6601_;
goto v_resetjp_6595_;
}
else
{
lean_inc(v_err_6594_);
lean_inc(v_pos_6593_);
lean_dec(v___x_6516_);
v___x_6596_ = lean_box(0);
v_isShared_6597_ = v_isSharedCheck_6601_;
goto v_resetjp_6595_;
}
v_resetjp_6595_:
{
lean_object* v___x_6599_; 
if (v_isShared_6597_ == 0)
{
v___x_6599_ = v___x_6596_;
goto v_reusejp_6598_;
}
else
{
lean_object* v_reuseFailAlloc_6600_; 
v_reuseFailAlloc_6600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6600_, 0, v_pos_6593_);
lean_ctor_set(v_reuseFailAlloc_6600_, 1, v_err_6594_);
v___x_6599_ = v_reuseFailAlloc_6600_;
goto v_reusejp_6598_;
}
v_reusejp_6598_:
{
return v___x_6599_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object* v_limits_6602_, lean_object* v_a_6603_){
_start:
{
lean_object* v_res_6604_; 
v_res_6604_ = l_Std_Http_Protocol_H1_parseStatusLine(v_limits_6602_, v_a_6603_);
lean_dec_ref(v_limits_6602_);
return v_res_6604_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object* v_limits_6605_, lean_object* v_a_6606_){
_start:
{
lean_object* v___x_6607_; 
v___x_6607_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6606_);
if (lean_obj_tag(v___x_6607_) == 0)
{
lean_object* v_pos_6608_; lean_object* v_res_6609_; lean_object* v___x_6611_; uint8_t v_isShared_6612_; uint8_t v_isSharedCheck_6672_; 
v_pos_6608_ = lean_ctor_get(v___x_6607_, 0);
v_res_6609_ = lean_ctor_get(v___x_6607_, 1);
v_isSharedCheck_6672_ = !lean_is_exclusive(v___x_6607_);
if (v_isSharedCheck_6672_ == 0)
{
v___x_6611_ = v___x_6607_;
v_isShared_6612_ = v_isSharedCheck_6672_;
goto v_resetjp_6610_;
}
else
{
lean_inc(v_res_6609_);
lean_inc(v_pos_6608_);
lean_dec(v___x_6607_);
v___x_6611_ = lean_box(0);
v_isShared_6612_ = v_isSharedCheck_6672_;
goto v_resetjp_6610_;
}
v_resetjp_6610_:
{
lean_object* v_array_6613_; lean_object* v_idx_6614_; lean_object* v___x_6615_; uint8_t v___x_6616_; 
v_array_6613_ = lean_ctor_get(v_pos_6608_, 0);
v_idx_6614_ = lean_ctor_get(v_pos_6608_, 1);
v___x_6615_ = lean_byte_array_size(v_array_6613_);
v___x_6616_ = lean_nat_dec_lt(v_idx_6614_, v___x_6615_);
if (v___x_6616_ == 0)
{
lean_object* v___x_6617_; lean_object* v___x_6619_; 
lean_dec(v_res_6609_);
v___x_6617_ = lean_box(0);
if (v_isShared_6612_ == 0)
{
lean_ctor_set_tag(v___x_6611_, 1);
lean_ctor_set(v___x_6611_, 1, v___x_6617_);
v___x_6619_ = v___x_6611_;
goto v_reusejp_6618_;
}
else
{
lean_object* v_reuseFailAlloc_6620_; 
v_reuseFailAlloc_6620_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6620_, 0, v_pos_6608_);
lean_ctor_set(v_reuseFailAlloc_6620_, 1, v___x_6617_);
v___x_6619_ = v_reuseFailAlloc_6620_;
goto v_reusejp_6618_;
}
v_reusejp_6618_:
{
return v___x_6619_;
}
}
else
{
uint8_t v___x_6621_; uint8_t v_got_6622_; uint8_t v___x_6623_; 
v___x_6621_ = 32;
v_got_6622_ = lean_byte_array_fget(v_array_6613_, v_idx_6614_);
v___x_6623_ = lean_uint8_dec_eq(v_got_6622_, v___x_6621_);
if (v___x_6623_ == 0)
{
lean_object* v___x_6624_; lean_object* v___x_6626_; 
lean_dec(v_res_6609_);
v___x_6624_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6612_ == 0)
{
lean_ctor_set_tag(v___x_6611_, 1);
lean_ctor_set(v___x_6611_, 1, v___x_6624_);
v___x_6626_ = v___x_6611_;
goto v_reusejp_6625_;
}
else
{
lean_object* v_reuseFailAlloc_6627_; 
v_reuseFailAlloc_6627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6627_, 0, v_pos_6608_);
lean_ctor_set(v_reuseFailAlloc_6627_, 1, v___x_6624_);
v___x_6626_ = v_reuseFailAlloc_6627_;
goto v_reusejp_6625_;
}
v_reusejp_6625_:
{
return v___x_6626_;
}
}
else
{
lean_object* v___x_6629_; uint8_t v_isShared_6630_; uint8_t v_isSharedCheck_6669_; 
lean_inc(v_idx_6614_);
lean_inc_ref(v_array_6613_);
lean_del_object(v___x_6611_);
v_isSharedCheck_6669_ = !lean_is_exclusive(v_pos_6608_);
if (v_isSharedCheck_6669_ == 0)
{
lean_object* v_unused_6670_; lean_object* v_unused_6671_; 
v_unused_6670_ = lean_ctor_get(v_pos_6608_, 1);
lean_dec(v_unused_6670_);
v_unused_6671_ = lean_ctor_get(v_pos_6608_, 0);
lean_dec(v_unused_6671_);
v___x_6629_ = v_pos_6608_;
v_isShared_6630_ = v_isSharedCheck_6669_;
goto v_resetjp_6628_;
}
else
{
lean_dec(v_pos_6608_);
v___x_6629_ = lean_box(0);
v_isShared_6630_ = v_isSharedCheck_6669_;
goto v_resetjp_6628_;
}
v_resetjp_6628_:
{
lean_object* v_fst_6631_; lean_object* v_snd_6632_; lean_object* v___x_6634_; uint8_t v_isShared_6635_; uint8_t v_isSharedCheck_6668_; 
v_fst_6631_ = lean_ctor_get(v_res_6609_, 0);
v_snd_6632_ = lean_ctor_get(v_res_6609_, 1);
v_isSharedCheck_6668_ = !lean_is_exclusive(v_res_6609_);
if (v_isSharedCheck_6668_ == 0)
{
v___x_6634_ = v_res_6609_;
v_isShared_6635_ = v_isSharedCheck_6668_;
goto v_resetjp_6633_;
}
else
{
lean_inc(v_snd_6632_);
lean_inc(v_fst_6631_);
lean_dec(v_res_6609_);
v___x_6634_ = lean_box(0);
v_isShared_6635_ = v_isSharedCheck_6668_;
goto v_resetjp_6633_;
}
v_resetjp_6633_:
{
lean_object* v___x_6636_; lean_object* v___x_6637_; lean_object* v___x_6639_; 
v___x_6636_ = lean_unsigned_to_nat(1u);
v___x_6637_ = lean_nat_add(v_idx_6614_, v___x_6636_);
lean_dec(v_idx_6614_);
if (v_isShared_6630_ == 0)
{
lean_ctor_set(v___x_6629_, 1, v___x_6637_);
v___x_6639_ = v___x_6629_;
goto v_reusejp_6638_;
}
else
{
lean_object* v_reuseFailAlloc_6667_; 
v_reuseFailAlloc_6667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6667_, 0, v_array_6613_);
lean_ctor_set(v_reuseFailAlloc_6667_, 1, v___x_6637_);
v___x_6639_ = v_reuseFailAlloc_6667_;
goto v_reusejp_6638_;
}
v_reusejp_6638_:
{
lean_object* v___x_6640_; 
v___x_6640_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6605_, v___x_6639_);
if (lean_obj_tag(v___x_6640_) == 0)
{
lean_object* v_pos_6641_; lean_object* v_res_6642_; lean_object* v___x_6644_; uint8_t v_isShared_6645_; uint8_t v_isSharedCheck_6657_; 
v_pos_6641_ = lean_ctor_get(v___x_6640_, 0);
v_res_6642_ = lean_ctor_get(v___x_6640_, 1);
v_isSharedCheck_6657_ = !lean_is_exclusive(v___x_6640_);
if (v_isSharedCheck_6657_ == 0)
{
v___x_6644_ = v___x_6640_;
v_isShared_6645_ = v_isSharedCheck_6657_;
goto v_resetjp_6643_;
}
else
{
lean_inc(v_res_6642_);
lean_inc(v_pos_6641_);
lean_dec(v___x_6640_);
v___x_6644_ = lean_box(0);
v_isShared_6645_ = v_isSharedCheck_6657_;
goto v_resetjp_6643_;
}
v_resetjp_6643_:
{
lean_object* v___y_6647_; uint8_t v___x_6655_; 
v___x_6655_ = lean_nat_dec_eq(v_fst_6631_, v___x_6636_);
if (v___x_6655_ == 0)
{
v___y_6647_ = v_snd_6632_;
goto v___jp_6646_;
}
else
{
uint8_t v___x_6656_; 
v___x_6656_ = lean_nat_dec_le(v_snd_6632_, v___x_6636_);
if (v___x_6656_ == 0)
{
lean_dec(v_snd_6632_);
v___y_6647_ = v___x_6636_;
goto v___jp_6646_;
}
else
{
v___y_6647_ = v_snd_6632_;
goto v___jp_6646_;
}
}
v___jp_6646_:
{
lean_object* v___x_6648_; lean_object* v___x_6650_; 
v___x_6648_ = l_Std_Http_Version_ofNumber_x3f(v_fst_6631_, v___y_6647_);
lean_dec(v___y_6647_);
lean_dec(v_fst_6631_);
if (v_isShared_6635_ == 0)
{
lean_ctor_set(v___x_6634_, 1, v___x_6648_);
lean_ctor_set(v___x_6634_, 0, v_res_6642_);
v___x_6650_ = v___x_6634_;
goto v_reusejp_6649_;
}
else
{
lean_object* v_reuseFailAlloc_6654_; 
v_reuseFailAlloc_6654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6654_, 0, v_res_6642_);
lean_ctor_set(v_reuseFailAlloc_6654_, 1, v___x_6648_);
v___x_6650_ = v_reuseFailAlloc_6654_;
goto v_reusejp_6649_;
}
v_reusejp_6649_:
{
lean_object* v___x_6652_; 
if (v_isShared_6645_ == 0)
{
lean_ctor_set(v___x_6644_, 1, v___x_6650_);
v___x_6652_ = v___x_6644_;
goto v_reusejp_6651_;
}
else
{
lean_object* v_reuseFailAlloc_6653_; 
v_reuseFailAlloc_6653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6653_, 0, v_pos_6641_);
lean_ctor_set(v_reuseFailAlloc_6653_, 1, v___x_6650_);
v___x_6652_ = v_reuseFailAlloc_6653_;
goto v_reusejp_6651_;
}
v_reusejp_6651_:
{
return v___x_6652_;
}
}
}
}
}
else
{
lean_object* v_pos_6658_; lean_object* v_err_6659_; lean_object* v___x_6661_; uint8_t v_isShared_6662_; uint8_t v_isSharedCheck_6666_; 
lean_del_object(v___x_6634_);
lean_dec(v_snd_6632_);
lean_dec(v_fst_6631_);
v_pos_6658_ = lean_ctor_get(v___x_6640_, 0);
v_err_6659_ = lean_ctor_get(v___x_6640_, 1);
v_isSharedCheck_6666_ = !lean_is_exclusive(v___x_6640_);
if (v_isSharedCheck_6666_ == 0)
{
v___x_6661_ = v___x_6640_;
v_isShared_6662_ = v_isSharedCheck_6666_;
goto v_resetjp_6660_;
}
else
{
lean_inc(v_err_6659_);
lean_inc(v_pos_6658_);
lean_dec(v___x_6640_);
v___x_6661_ = lean_box(0);
v_isShared_6662_ = v_isSharedCheck_6666_;
goto v_resetjp_6660_;
}
v_resetjp_6660_:
{
lean_object* v___x_6664_; 
if (v_isShared_6662_ == 0)
{
v___x_6664_ = v___x_6661_;
goto v_reusejp_6663_;
}
else
{
lean_object* v_reuseFailAlloc_6665_; 
v_reuseFailAlloc_6665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6665_, 0, v_pos_6658_);
lean_ctor_set(v_reuseFailAlloc_6665_, 1, v_err_6659_);
v___x_6664_ = v_reuseFailAlloc_6665_;
goto v_reusejp_6663_;
}
v_reusejp_6663_:
{
return v___x_6664_;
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
lean_object* v_pos_6673_; lean_object* v_err_6674_; lean_object* v___x_6676_; uint8_t v_isShared_6677_; uint8_t v_isSharedCheck_6681_; 
v_pos_6673_ = lean_ctor_get(v___x_6607_, 0);
v_err_6674_ = lean_ctor_get(v___x_6607_, 1);
v_isSharedCheck_6681_ = !lean_is_exclusive(v___x_6607_);
if (v_isSharedCheck_6681_ == 0)
{
v___x_6676_ = v___x_6607_;
v_isShared_6677_ = v_isSharedCheck_6681_;
goto v_resetjp_6675_;
}
else
{
lean_inc(v_err_6674_);
lean_inc(v_pos_6673_);
lean_dec(v___x_6607_);
v___x_6676_ = lean_box(0);
v_isShared_6677_ = v_isSharedCheck_6681_;
goto v_resetjp_6675_;
}
v_resetjp_6675_:
{
lean_object* v___x_6679_; 
if (v_isShared_6677_ == 0)
{
v___x_6679_ = v___x_6676_;
goto v_reusejp_6678_;
}
else
{
lean_object* v_reuseFailAlloc_6680_; 
v_reuseFailAlloc_6680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6680_, 0, v_pos_6673_);
lean_ctor_set(v_reuseFailAlloc_6680_, 1, v_err_6674_);
v___x_6679_ = v_reuseFailAlloc_6680_;
goto v_reusejp_6678_;
}
v_reusejp_6678_:
{
return v___x_6679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object* v_limits_6682_, lean_object* v_a_6683_){
_start:
{
lean_object* v_res_6684_; 
v_res_6684_ = l_Std_Http_Protocol_H1_parseStatusLineRawVersion(v_limits_6682_, v_a_6683_);
lean_dec_ref(v_limits_6682_);
return v_res_6684_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object* v_a_6685_, lean_object* v_i_6686_){
_start:
{
lean_object* v___x_6691_; uint8_t v___x_6692_; 
v___x_6691_ = lean_byte_array_size(v_a_6685_);
v___x_6692_ = lean_nat_dec_lt(v_i_6686_, v___x_6691_);
if (v___x_6692_ == 0)
{
lean_object* v___x_6693_; 
lean_dec(v_i_6686_);
v___x_6693_ = lean_box(0);
return v___x_6693_;
}
else
{
uint8_t v___x_6694_; uint8_t v___x_6695_; uint8_t v___x_6696_; 
v___x_6694_ = lean_byte_array_fget(v_a_6685_, v_i_6686_);
v___x_6695_ = 13;
v___x_6696_ = lean_uint8_dec_eq(v___x_6694_, v___x_6695_);
if (v___x_6696_ == 0)
{
uint8_t v___x_6697_; uint8_t v___x_6698_; 
v___x_6697_ = 10;
v___x_6698_ = lean_uint8_dec_eq(v___x_6694_, v___x_6697_);
if (v___x_6698_ == 0)
{
lean_object* v___x_6699_; 
v___x_6699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6699_, 0, v_i_6686_);
return v___x_6699_;
}
else
{
goto v___jp_6687_;
}
}
else
{
goto v___jp_6687_;
}
}
v___jp_6687_:
{
lean_object* v___x_6688_; lean_object* v___x_6689_; 
v___x_6688_ = lean_unsigned_to_nat(1u);
v___x_6689_ = lean_nat_add(v_i_6686_, v___x_6688_);
lean_dec(v_i_6686_);
v_i_6686_ = v___x_6689_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object* v_a_6700_, lean_object* v_i_6701_){
_start:
{
lean_object* v_res_6702_; 
v_res_6702_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_a_6700_, v_i_6701_);
lean_dec_ref(v_a_6700_);
return v_res_6702_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object* v_input_6703_){
_start:
{
lean_object* v_array_6704_; lean_object* v_idx_6705_; lean_object* v___x_6706_; 
v_array_6704_ = lean_ctor_get(v_input_6703_, 0);
lean_inc_ref(v_array_6704_);
v_idx_6705_ = lean_ctor_get(v_input_6703_, 1);
lean_inc(v_idx_6705_);
lean_dec_ref(v_input_6703_);
v___x_6706_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_array_6704_, v_idx_6705_);
lean_dec_ref(v_array_6704_);
if (lean_obj_tag(v___x_6706_) == 0)
{
uint8_t v___x_6707_; 
v___x_6707_ = 1;
return v___x_6707_;
}
else
{
uint8_t v___x_6708_; 
lean_dec_ref_known(v___x_6706_, 1);
v___x_6708_ = 0;
return v___x_6708_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object* v_input_6709_){
_start:
{
uint8_t v_res_6710_; lean_object* v_r_6711_; 
v_res_6710_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6709_);
v_r_6711_ = lean_box(v_res_6710_);
return v_r_6711_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t v_x_6712_){
_start:
{
uint8_t v___x_6713_; uint8_t v___x_6714_; 
v___x_6713_ = 10;
v___x_6714_ = lean_uint8_dec_eq(v_x_6712_, v___x_6713_);
return v___x_6714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object* v_x_6715_){
_start:
{
uint8_t v_x_421__boxed_6716_; uint8_t v_res_6717_; lean_object* v_r_6718_; 
v_x_421__boxed_6716_ = lean_unbox(v_x_6715_);
v_res_6717_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v_x_421__boxed_6716_);
v_r_6718_ = lean_box(v_res_6717_);
return v_r_6718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object* v_bytes_6719_, lean_object* v_i_6720_, lean_object* v_fuel_6721_){
_start:
{
lean_object* v_zero_6722_; uint8_t v_isZero_6723_; 
v_zero_6722_ = lean_unsigned_to_nat(0u);
v_isZero_6723_ = lean_nat_dec_eq(v_fuel_6721_, v_zero_6722_);
if (v_isZero_6723_ == 1)
{
lean_dec(v_fuel_6721_);
return v_i_6720_;
}
else
{
uint8_t v___x_6724_; 
v___x_6724_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6719_, v_i_6720_);
if (v___x_6724_ == 0)
{
lean_dec(v_fuel_6721_);
return v_i_6720_;
}
else
{
lean_object* v_one_6725_; lean_object* v_n_6726_; uint8_t v___x_6727_; uint8_t v___x_6728_; 
v_one_6725_ = lean_unsigned_to_nat(1u);
v_n_6726_ = lean_nat_sub(v_fuel_6721_, v_one_6725_);
lean_dec(v_fuel_6721_);
v___x_6727_ = lean_byte_array_fget(v_bytes_6719_, v_i_6720_);
v___x_6728_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6727_);
if (v___x_6728_ == 0)
{
uint8_t v___x_6729_; uint8_t v___x_6730_; 
v___x_6729_ = 13;
v___x_6730_ = lean_uint8_dec_eq(v___x_6727_, v___x_6729_);
if (v___x_6730_ == 0)
{
lean_dec(v_n_6726_);
return v_i_6720_;
}
else
{
lean_object* v___x_6731_; uint8_t v___x_6732_; 
v___x_6731_ = lean_nat_add(v_i_6720_, v_one_6725_);
v___x_6732_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6719_, v___x_6731_);
if (v___x_6732_ == 0)
{
lean_dec(v___x_6731_);
lean_dec(v_n_6726_);
return v_i_6720_;
}
else
{
uint8_t v___x_6733_; uint8_t v___x_6734_; 
v___x_6733_ = lean_byte_array_fget(v_bytes_6719_, v___x_6731_);
lean_dec(v___x_6731_);
v___x_6734_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6733_);
if (v___x_6734_ == 0)
{
lean_dec(v_n_6726_);
return v_i_6720_;
}
else
{
lean_object* v___x_6735_; lean_object* v___x_6736_; 
v___x_6735_ = lean_unsigned_to_nat(2u);
v___x_6736_ = lean_nat_add(v_i_6720_, v___x_6735_);
lean_dec(v_i_6720_);
v_i_6720_ = v___x_6736_;
v_fuel_6721_ = v_n_6726_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6738_; 
v___x_6738_ = lean_nat_add(v_i_6720_, v_one_6725_);
lean_dec(v_i_6720_);
v_i_6720_ = v___x_6738_;
v_fuel_6721_ = v_n_6726_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object* v_bytes_6740_, lean_object* v_i_6741_, lean_object* v_fuel_6742_){
_start:
{
lean_object* v_res_6743_; 
v_res_6743_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_bytes_6740_, v_i_6741_, v_fuel_6742_);
lean_dec_ref(v_bytes_6740_);
return v_res_6743_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object* v_input_6744_){
_start:
{
lean_object* v_array_6745_; lean_object* v_idx_6746_; lean_object* v___x_6747_; lean_object* v___x_6749_; uint8_t v_isShared_6750_; uint8_t v_isSharedCheck_6757_; 
v_array_6745_ = lean_ctor_get(v_input_6744_, 0);
lean_inc_ref(v_array_6745_);
v_idx_6746_ = lean_ctor_get(v_input_6744_, 1);
lean_inc(v_idx_6746_);
v___x_6747_ = l_ByteArray_Iterator_remainingBytes(v_input_6744_);
v_isSharedCheck_6757_ = !lean_is_exclusive(v_input_6744_);
if (v_isSharedCheck_6757_ == 0)
{
lean_object* v_unused_6758_; lean_object* v_unused_6759_; 
v_unused_6758_ = lean_ctor_get(v_input_6744_, 1);
lean_dec(v_unused_6758_);
v_unused_6759_ = lean_ctor_get(v_input_6744_, 0);
lean_dec(v_unused_6759_);
v___x_6749_ = v_input_6744_;
v_isShared_6750_ = v_isSharedCheck_6757_;
goto v_resetjp_6748_;
}
else
{
lean_dec(v_input_6744_);
v___x_6749_ = lean_box(0);
v_isShared_6750_ = v_isSharedCheck_6757_;
goto v_resetjp_6748_;
}
v_resetjp_6748_:
{
lean_object* v___x_6751_; lean_object* v___x_6752_; lean_object* v___x_6753_; lean_object* v___x_6755_; 
lean_inc(v_idx_6746_);
v___x_6751_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_array_6745_, v_idx_6746_, v___x_6747_);
v___x_6752_ = lean_nat_sub(v___x_6751_, v_idx_6746_);
lean_dec(v___x_6751_);
v___x_6753_ = lean_nat_add(v_idx_6746_, v___x_6752_);
lean_dec(v___x_6752_);
lean_dec(v_idx_6746_);
if (v_isShared_6750_ == 0)
{
lean_ctor_set(v___x_6749_, 1, v___x_6753_);
v___x_6755_ = v___x_6749_;
goto v_reusejp_6754_;
}
else
{
lean_object* v_reuseFailAlloc_6756_; 
v_reuseFailAlloc_6756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6756_, 0, v_array_6745_);
lean_ctor_set(v_reuseFailAlloc_6756_, 1, v___x_6753_);
v___x_6755_ = v_reuseFailAlloc_6756_;
goto v_reusejp_6754_;
}
v_reusejp_6754_:
{
return v___x_6755_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object* v_input_6760_){
_start:
{
uint8_t v___y_6762_; lean_object* v___x_6765_; lean_object* v___x_6766_; uint8_t v___x_6767_; 
v___x_6765_ = l_ByteArray_Iterator_remainingBytes(v_input_6760_);
v___x_6766_ = lean_unsigned_to_nat(1u);
v___x_6767_ = lean_nat_dec_eq(v___x_6765_, v___x_6766_);
lean_dec(v___x_6765_);
if (v___x_6767_ == 0)
{
return v___x_6767_;
}
else
{
lean_object* v_array_6768_; lean_object* v_idx_6769_; lean_object* v___x_6770_; uint8_t v___x_6771_; 
v_array_6768_ = lean_ctor_get(v_input_6760_, 0);
v_idx_6769_ = lean_ctor_get(v_input_6760_, 1);
v___x_6770_ = lean_byte_array_size(v_array_6768_);
v___x_6771_ = lean_nat_dec_lt(v_idx_6769_, v___x_6770_);
if (v___x_6771_ == 0)
{
uint8_t v___x_6772_; 
v___x_6772_ = 0;
v___y_6762_ = v___x_6772_;
goto v___jp_6761_;
}
else
{
uint8_t v___x_6773_; 
v___x_6773_ = lean_byte_array_fget(v_array_6768_, v_idx_6769_);
v___y_6762_ = v___x_6773_;
goto v___jp_6761_;
}
}
v___jp_6761_:
{
uint8_t v___x_6763_; uint8_t v___x_6764_; 
v___x_6763_ = 13;
v___x_6764_ = lean_uint8_dec_eq(v___y_6762_, v___x_6763_);
return v___x_6764_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object* v_input_6774_){
_start:
{
uint8_t v_res_6775_; lean_object* v_r_6776_; 
v_res_6775_ = l_Std_Http_Protocol_H1_isLoneCR(v_input_6774_);
lean_dec_ref(v_input_6774_);
v_r_6776_ = lean_box(v_res_6775_);
return v_r_6776_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object* v_config_6777_, lean_object* v_input_6778_){
_start:
{
uint8_t v___x_6779_; 
lean_inc_ref(v_input_6778_);
v___x_6779_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6778_);
if (v___x_6779_ == 0)
{
lean_dec_ref(v_input_6778_);
return v___x_6779_;
}
else
{
lean_object* v___x_6780_; 
v___x_6780_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_config_6777_, v_input_6778_);
if (lean_obj_tag(v___x_6780_) == 1)
{
lean_object* v_err_6781_; 
v_err_6781_ = lean_ctor_get(v___x_6780_, 1);
lean_inc(v_err_6781_);
lean_dec_ref_known(v___x_6780_, 2);
if (lean_obj_tag(v_err_6781_) == 0)
{
return v___x_6779_;
}
else
{
uint8_t v___x_6782_; 
lean_dec(v_err_6781_);
v___x_6782_ = 0;
return v___x_6782_;
}
}
else
{
uint8_t v___x_6783_; 
lean_dec_ref(v___x_6780_);
v___x_6783_ = 0;
return v___x_6783_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object* v_config_6784_, lean_object* v_input_6785_){
_start:
{
uint8_t v_res_6786_; lean_object* v_r_6787_; 
v_res_6786_ = l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(v_config_6784_, v_input_6785_);
lean_dec_ref(v_config_6784_);
v_r_6787_ = lean_box(v_res_6786_);
return v_r_6787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object* v_input_6794_, lean_object* v_range_6795_, lean_object* v_b_6796_, lean_object* v_i_6797_){
_start:
{
lean_object* v_stop_6798_; lean_object* v_step_6799_; lean_object* v___y_6801_; uint8_t v___x_6808_; 
v_stop_6798_ = lean_ctor_get(v_range_6795_, 1);
v_step_6799_ = lean_ctor_get(v_range_6795_, 2);
v___x_6808_ = lean_nat_dec_lt(v_i_6797_, v_stop_6798_);
if (v___x_6808_ == 0)
{
lean_dec(v_i_6797_);
return v_b_6796_;
}
else
{
lean_object* v_array_6809_; lean_object* v_idx_6810_; lean_object* v___x_6811_; lean_object* v___y_6813_; lean_object* v___x_6824_; lean_object* v___x_6825_; uint8_t v___x_6826_; 
v_array_6809_ = lean_ctor_get(v_input_6794_, 0);
v_idx_6810_ = lean_ctor_get(v_input_6794_, 1);
v___x_6811_ = lean_unsigned_to_nat(1u);
v___x_6824_ = lean_nat_add(v_idx_6810_, v_b_6796_);
v___x_6825_ = lean_byte_array_size(v_array_6809_);
v___x_6826_ = lean_nat_dec_lt(v___x_6824_, v___x_6825_);
if (v___x_6826_ == 0)
{
lean_object* v___x_6827_; 
lean_dec(v___x_6824_);
v___x_6827_ = lean_box(0);
v___y_6813_ = v___x_6827_;
goto v___jp_6812_;
}
else
{
uint8_t v___x_6828_; lean_object* v___x_6829_; lean_object* v___x_6830_; 
v___x_6828_ = lean_byte_array_fget(v_array_6809_, v___x_6824_);
lean_dec(v___x_6824_);
v___x_6829_ = lean_box(v___x_6828_);
v___x_6830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6830_, 0, v___x_6829_);
v___y_6813_ = v___x_6830_;
goto v___jp_6812_;
}
v___jp_6812_:
{
lean_object* v___x_6814_; uint8_t v___x_6815_; 
v___x_6814_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1));
v___x_6815_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6813_, v___x_6814_);
lean_dec(v___y_6813_);
if (v___x_6815_ == 0)
{
lean_dec(v_i_6797_);
return v_b_6796_;
}
else
{
lean_object* v___x_6816_; lean_object* v___x_6817_; lean_object* v___x_6818_; uint8_t v___x_6819_; 
v___x_6816_ = lean_nat_add(v_idx_6810_, v_b_6796_);
v___x_6817_ = lean_nat_add(v___x_6816_, v___x_6811_);
lean_dec(v___x_6816_);
v___x_6818_ = lean_byte_array_size(v_array_6809_);
v___x_6819_ = lean_nat_dec_lt(v___x_6817_, v___x_6818_);
if (v___x_6819_ == 0)
{
lean_object* v___x_6820_; 
lean_dec(v___x_6817_);
v___x_6820_ = lean_box(0);
v___y_6801_ = v___x_6820_;
goto v___jp_6800_;
}
else
{
uint8_t v___x_6821_; lean_object* v___x_6822_; lean_object* v___x_6823_; 
v___x_6821_ = lean_byte_array_fget(v_array_6809_, v___x_6817_);
lean_dec(v___x_6817_);
v___x_6822_ = lean_box(v___x_6821_);
v___x_6823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6823_, 0, v___x_6822_);
v___y_6801_ = v___x_6823_;
goto v___jp_6800_;
}
}
}
}
v___jp_6800_:
{
lean_object* v___x_6802_; uint8_t v___x_6803_; 
v___x_6802_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0));
v___x_6803_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6801_, v___x_6802_);
lean_dec(v___y_6801_);
if (v___x_6803_ == 0)
{
lean_dec(v_i_6797_);
return v_b_6796_;
}
else
{
lean_object* v___x_6804_; lean_object* v___x_6805_; lean_object* v___x_6806_; 
v___x_6804_ = lean_unsigned_to_nat(2u);
v___x_6805_ = lean_nat_add(v_b_6796_, v___x_6804_);
lean_dec(v_b_6796_);
v___x_6806_ = lean_nat_add(v_i_6797_, v_step_6799_);
lean_dec(v_i_6797_);
v_b_6796_ = v___x_6805_;
v_i_6797_ = v___x_6806_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object* v_input_6831_, lean_object* v_range_6832_, lean_object* v_b_6833_, lean_object* v_i_6834_){
_start:
{
lean_object* v_res_6835_; 
v_res_6835_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6831_, v_range_6832_, v_b_6833_, v_i_6834_);
lean_dec_ref(v_range_6832_);
lean_dec_ref(v_input_6831_);
return v_res_6835_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object* v_config_6836_, lean_object* v_input_6837_){
_start:
{
lean_object* v_maxLeadingEmptyLines_6838_; lean_object* v_n_6839_; lean_object* v___x_6840_; lean_object* v___x_6841_; lean_object* v___x_6842_; 
v_maxLeadingEmptyLines_6838_ = lean_ctor_get(v_config_6836_, 11);
v_n_6839_ = lean_unsigned_to_nat(0u);
v___x_6840_ = lean_unsigned_to_nat(1u);
lean_inc(v_maxLeadingEmptyLines_6838_);
v___x_6841_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6841_, 0, v_n_6839_);
lean_ctor_set(v___x_6841_, 1, v_maxLeadingEmptyLines_6838_);
lean_ctor_set(v___x_6841_, 2, v___x_6840_);
v___x_6842_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6837_, v___x_6841_, v_n_6839_, v_n_6839_);
lean_dec_ref_known(v___x_6841_, 3);
return v___x_6842_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object* v_config_6843_, lean_object* v_input_6844_){
_start:
{
lean_object* v_res_6845_; 
v_res_6845_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6843_, v_input_6844_);
lean_dec_ref(v_input_6844_);
lean_dec_ref(v_config_6843_);
return v_res_6845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object* v_input_6846_, lean_object* v_range_6847_, lean_object* v_b_6848_, lean_object* v_i_6849_, lean_object* v_hs_6850_, lean_object* v_hl_6851_){
_start:
{
lean_object* v___x_6852_; 
v___x_6852_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6846_, v_range_6847_, v_b_6848_, v_i_6849_);
return v___x_6852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object* v_input_6853_, lean_object* v_range_6854_, lean_object* v_b_6855_, lean_object* v_i_6856_, lean_object* v_hs_6857_, lean_object* v_hl_6858_){
_start:
{
lean_object* v_res_6859_; 
v_res_6859_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(v_input_6853_, v_range_6854_, v_b_6855_, v_i_6856_, v_hs_6857_, v_hl_6858_);
lean_dec_ref(v_range_6854_);
lean_dec_ref(v_input_6853_);
return v_res_6859_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object* v_config_6875_, lean_object* v_input_6876_){
_start:
{
lean_object* v___y_6878_; lean_object* v_array_6881_; lean_object* v_idx_6882_; lean_object* v___x_6883_; lean_object* v_s_6884_; lean_object* v___y_6886_; lean_object* v___y_6898_; lean_object* v___y_6910_; lean_object* v___y_6922_; lean_object* v___x_6933_; uint8_t v___x_6934_; 
v_array_6881_ = lean_ctor_get(v_input_6876_, 0);
v_idx_6882_ = lean_ctor_get(v_input_6876_, 1);
v___x_6883_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6875_, v_input_6876_);
v_s_6884_ = lean_nat_add(v_idx_6882_, v___x_6883_);
lean_dec(v___x_6883_);
v___x_6933_ = lean_byte_array_size(v_array_6881_);
v___x_6934_ = lean_nat_dec_lt(v_s_6884_, v___x_6933_);
if (v___x_6934_ == 0)
{
lean_object* v___x_6935_; 
v___x_6935_ = lean_box(0);
v___y_6922_ = v___x_6935_;
goto v___jp_6921_;
}
else
{
uint8_t v___x_6936_; lean_object* v___x_6937_; lean_object* v___x_6938_; 
v___x_6936_ = lean_byte_array_fget(v_array_6881_, v_s_6884_);
v___x_6937_ = lean_box(v___x_6936_);
v___x_6938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6938_, 0, v___x_6937_);
v___y_6922_ = v___x_6938_;
goto v___jp_6921_;
}
v___jp_6877_:
{
lean_object* v___x_6879_; uint8_t v___x_6880_; 
v___x_6879_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__0));
v___x_6880_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6878_, v___x_6879_);
lean_dec(v___y_6878_);
return v___x_6880_;
}
v___jp_6885_:
{
lean_object* v___x_6887_; uint8_t v___x_6888_; 
v___x_6887_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__1));
v___x_6888_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6886_, v___x_6887_);
lean_dec(v___y_6886_);
if (v___x_6888_ == 0)
{
lean_dec(v_s_6884_);
return v___x_6888_;
}
else
{
lean_object* v___x_6889_; lean_object* v___x_6890_; lean_object* v___x_6891_; uint8_t v___x_6892_; 
v___x_6889_ = lean_unsigned_to_nat(4u);
v___x_6890_ = lean_nat_add(v_s_6884_, v___x_6889_);
lean_dec(v_s_6884_);
v___x_6891_ = lean_byte_array_size(v_array_6881_);
v___x_6892_ = lean_nat_dec_lt(v___x_6890_, v___x_6891_);
if (v___x_6892_ == 0)
{
lean_object* v___x_6893_; 
lean_dec(v___x_6890_);
v___x_6893_ = lean_box(0);
v___y_6878_ = v___x_6893_;
goto v___jp_6877_;
}
else
{
uint8_t v___x_6894_; lean_object* v___x_6895_; lean_object* v___x_6896_; 
v___x_6894_ = lean_byte_array_fget(v_array_6881_, v___x_6890_);
lean_dec(v___x_6890_);
v___x_6895_ = lean_box(v___x_6894_);
v___x_6896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6896_, 0, v___x_6895_);
v___y_6878_ = v___x_6896_;
goto v___jp_6877_;
}
}
}
v___jp_6897_:
{
lean_object* v___x_6899_; uint8_t v___x_6900_; 
v___x_6899_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__2));
v___x_6900_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6898_, v___x_6899_);
lean_dec(v___y_6898_);
if (v___x_6900_ == 0)
{
lean_dec(v_s_6884_);
return v___x_6900_;
}
else
{
lean_object* v___x_6901_; lean_object* v___x_6902_; lean_object* v___x_6903_; uint8_t v___x_6904_; 
v___x_6901_ = lean_unsigned_to_nat(3u);
v___x_6902_ = lean_nat_add(v_s_6884_, v___x_6901_);
v___x_6903_ = lean_byte_array_size(v_array_6881_);
v___x_6904_ = lean_nat_dec_lt(v___x_6902_, v___x_6903_);
if (v___x_6904_ == 0)
{
lean_object* v___x_6905_; 
lean_dec(v___x_6902_);
v___x_6905_ = lean_box(0);
v___y_6886_ = v___x_6905_;
goto v___jp_6885_;
}
else
{
uint8_t v___x_6906_; lean_object* v___x_6907_; lean_object* v___x_6908_; 
v___x_6906_ = lean_byte_array_fget(v_array_6881_, v___x_6902_);
lean_dec(v___x_6902_);
v___x_6907_ = lean_box(v___x_6906_);
v___x_6908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6908_, 0, v___x_6907_);
v___y_6886_ = v___x_6908_;
goto v___jp_6885_;
}
}
}
v___jp_6909_:
{
lean_object* v___x_6911_; uint8_t v___x_6912_; 
v___x_6911_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__3));
v___x_6912_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6910_, v___x_6911_);
lean_dec(v___y_6910_);
if (v___x_6912_ == 0)
{
lean_dec(v_s_6884_);
return v___x_6912_;
}
else
{
lean_object* v___x_6913_; lean_object* v___x_6914_; lean_object* v___x_6915_; uint8_t v___x_6916_; 
v___x_6913_ = lean_unsigned_to_nat(2u);
v___x_6914_ = lean_nat_add(v_s_6884_, v___x_6913_);
v___x_6915_ = lean_byte_array_size(v_array_6881_);
v___x_6916_ = lean_nat_dec_lt(v___x_6914_, v___x_6915_);
if (v___x_6916_ == 0)
{
lean_object* v___x_6917_; 
lean_dec(v___x_6914_);
v___x_6917_ = lean_box(0);
v___y_6898_ = v___x_6917_;
goto v___jp_6897_;
}
else
{
uint8_t v___x_6918_; lean_object* v___x_6919_; lean_object* v___x_6920_; 
v___x_6918_ = lean_byte_array_fget(v_array_6881_, v___x_6914_);
lean_dec(v___x_6914_);
v___x_6919_ = lean_box(v___x_6918_);
v___x_6920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6920_, 0, v___x_6919_);
v___y_6898_ = v___x_6920_;
goto v___jp_6897_;
}
}
}
v___jp_6921_:
{
lean_object* v___x_6923_; uint8_t v___x_6924_; 
v___x_6923_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__4));
v___x_6924_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6922_, v___x_6923_);
lean_dec(v___y_6922_);
if (v___x_6924_ == 0)
{
lean_dec(v_s_6884_);
return v___x_6924_;
}
else
{
lean_object* v___x_6925_; lean_object* v___x_6926_; lean_object* v___x_6927_; uint8_t v___x_6928_; 
v___x_6925_ = lean_unsigned_to_nat(1u);
v___x_6926_ = lean_nat_add(v_s_6884_, v___x_6925_);
v___x_6927_ = lean_byte_array_size(v_array_6881_);
v___x_6928_ = lean_nat_dec_lt(v___x_6926_, v___x_6927_);
if (v___x_6928_ == 0)
{
lean_object* v___x_6929_; 
lean_dec(v___x_6926_);
v___x_6929_ = lean_box(0);
v___y_6910_ = v___x_6929_;
goto v___jp_6909_;
}
else
{
uint8_t v___x_6930_; lean_object* v___x_6931_; lean_object* v___x_6932_; 
v___x_6930_ = lean_byte_array_fget(v_array_6881_, v___x_6926_);
lean_dec(v___x_6926_);
v___x_6931_ = lean_box(v___x_6930_);
v___x_6932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6932_, 0, v___x_6931_);
v___y_6910_ = v___x_6932_;
goto v___jp_6909_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object* v_config_6939_, lean_object* v_input_6940_){
_start:
{
uint8_t v_res_6941_; lean_object* v_r_6942_; 
v_res_6941_ = l_Std_Http_Protocol_H1_startsWithHead(v_config_6939_, v_input_6940_);
lean_dec_ref(v_input_6940_);
lean_dec_ref(v_config_6939_);
v_r_6942_ = lean_box(v_res_6941_);
return v_r_6942_;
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
