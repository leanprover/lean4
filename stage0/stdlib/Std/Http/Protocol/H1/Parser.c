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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_isFramingTrailerField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "content-length"};
static const lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_isFramingTrailerField___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_isFramingTrailerField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "transfer-encoding"};
static const lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_isFramingTrailerField___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_isFramingTrailerField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_isFramingTrailerField___closed__2_value;
static const lean_string_object l_Std_Http_Protocol_H1_isFramingTrailerField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "connection"};
static const lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_isFramingTrailerField___closed__3_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isFramingTrailerField(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object*);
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
lean_object* v_pos_2455_; lean_object* v_res_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2500_; 
v_pos_2455_ = lean_ctor_get(v___x_2454_, 0);
v_res_2456_ = lean_ctor_get(v___x_2454_, 1);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2458_ = v___x_2454_;
v_isShared_2459_ = v_isSharedCheck_2500_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_res_2456_);
lean_inc(v_pos_2455_);
lean_dec(v___x_2454_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2500_;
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
lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2497_; 
lean_inc(v_idx_2461_);
lean_inc_ref(v_array_2460_);
v_isSharedCheck_2497_ = !lean_is_exclusive(v_pos_2455_);
if (v_isSharedCheck_2497_ == 0)
{
lean_object* v_unused_2498_; lean_object* v_unused_2499_; 
v_unused_2498_ = lean_ctor_get(v_pos_2455_, 1);
lean_dec(v_unused_2498_);
v_unused_2499_ = lean_ctor_get(v_pos_2455_, 0);
lean_dec(v_unused_2499_);
v___x_2476_ = v_pos_2455_;
v_isShared_2477_ = v_isSharedCheck_2497_;
goto v_resetjp_2475_;
}
else
{
lean_dec(v_pos_2455_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2497_;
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
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_array_2460_);
lean_ctor_set(v_reuseFailAlloc_2496_, 1, v___x_2482_);
v___x_2484_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
lean_object* v___x_2485_; 
lean_inc(v_stop_2480_);
v___x_2485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f(v_byteArray_2478_, v_start_2479_, v_stop_2480_);
if (!lean_is_scalar(v___x_2485_))
{
lean_object* v_val_2495_; 
lean_del_object(v___x_2458_);
lean_dec(v_res_2456_);
v_val_2495_ = lean_ctor_get(v___x_2485_, 0);
lean_inc(v_val_2495_);
lean_dec_ref_known(v___x_2485_, 1);
v_target_2416_ = v_val_2495_;
v___y_2417_ = v___x_2484_;
goto v___jp_2415_;
}
else
{
lean_object* v___x_2486_; lean_object* v___f_2487_; lean_object* v___x_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; 
v___x_2486_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_requestTargetConfig(v_limits_2413_);
v___f_2487_ = lean_alloc_closure((void*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2487_, 0, v___x_2486_);
v___x_2488_ = l_ByteSlice_toByteArray(v_res_2456_);
lean_dec(v_res_2456_);
{
struct lean_results_1 _res = l_Std_Internal_Parsec_ByteArray_Parser_run___redArg(v___f_2487_, v___x_2488_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
lean_object* v___x_2491_; lean_object* v___x_2493_; 
v___x_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2491_, 0, v___y_2489_);
if (v_isShared_2459_ == 0)
{
lean_ctor_set_tag(v___x_2458_, 1);
lean_ctor_set(v___x_2458_, 1, v___x_2491_);
lean_ctor_set(v___x_2458_, 0, v___x_2484_);
v___x_2493_ = v___x_2458_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v___x_2484_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v___x_2491_);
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
lean_del_object(v___x_2458_);
v_target_2416_ = v___y_2489_;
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
lean_object* v_pos_2501_; lean_object* v_err_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2509_; 
v_pos_2501_ = lean_ctor_get(v___x_2454_, 0);
v_err_2502_ = lean_ctor_get(v___x_2454_, 1);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2504_ = v___x_2454_;
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_err_2502_);
lean_inc(v_pos_2501_);
lean_dec(v___x_2454_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2507_; 
if (v_isShared_2505_ == 0)
{
v___x_2507_ = v___x_2504_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_pos_2501_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_err_2502_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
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
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody___boxed(lean_object* v_limits_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2510_, v_a_2511_);
lean_dec_ref(v_limits_2510_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(lean_object* v_limits_2513_, lean_object* v_a_2514_){
_start:
{
lean_object* v___x_2515_; 
v___x_2515_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipLeadingRequestEmptyLines(v_limits_2513_, v_a_2514_);
if (lean_ptr_tag(v___x_2515_) == 0)
{
lean_object* v_pos_2516_; lean_object* v___x_2517_; 
v_pos_2516_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_pos_2516_);
lean_dec_ref_known(v___x_2515_, 2);
v___x_2517_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod(v_limits_2513_, v_pos_2516_);
if (lean_ptr_tag(v___x_2517_) == 0)
{
lean_object* v_pos_2518_; lean_object* v_res_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2580_; 
v_pos_2518_ = lean_ctor_get(v___x_2517_, 0);
v_res_2519_ = lean_ctor_get(v___x_2517_, 1);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2521_ = v___x_2517_;
v_isShared_2522_ = v_isSharedCheck_2580_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_res_2519_);
lean_inc(v_pos_2518_);
lean_dec(v___x_2517_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2580_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v_array_2523_; lean_object* v_idx_2524_; lean_object* v___x_2525_; uint8_t v___x_2526_; 
v_array_2523_ = lean_ctor_get(v_pos_2518_, 0);
v_idx_2524_ = lean_ctor_get(v_pos_2518_, 1);
v___x_2525_ = lean_byte_array_size(v_array_2523_);
v___x_2526_ = lean_nat_dec_lt(v_idx_2524_, v___x_2525_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2529_; 
lean_dec(v_res_2519_);
v___x_2527_ = lean_box(0);
if (v_isShared_2522_ == 0)
{
lean_ctor_set_tag(v___x_2521_, 1);
lean_ctor_set(v___x_2521_, 1, v___x_2527_);
v___x_2529_ = v___x_2521_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v_pos_2518_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v___x_2527_);
v___x_2529_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
return v___x_2529_;
}
}
else
{
uint8_t v___x_2531_; uint8_t v_got_2532_; uint8_t v___x_2533_; 
v___x_2531_ = 32;
v_got_2532_ = lean_byte_array_fget(v_array_2523_, v_idx_2524_);
v___x_2533_ = lean_uint8_dec_eq(v_got_2532_, v___x_2531_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2536_; 
lean_dec(v_res_2519_);
v___x_2534_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_2522_ == 0)
{
lean_ctor_set_tag(v___x_2521_, 1);
lean_ctor_set(v___x_2521_, 1, v___x_2534_);
v___x_2536_ = v___x_2521_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_pos_2518_);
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
lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2577_; 
lean_inc(v_idx_2524_);
lean_inc_ref(v_array_2523_);
lean_del_object(v___x_2521_);
v_isSharedCheck_2577_ = !lean_is_exclusive(v_pos_2518_);
if (v_isSharedCheck_2577_ == 0)
{
lean_object* v_unused_2578_; lean_object* v_unused_2579_; 
v_unused_2578_ = lean_ctor_get(v_pos_2518_, 1);
lean_dec(v_unused_2578_);
v_unused_2579_ = lean_ctor_get(v_pos_2518_, 0);
lean_dec(v_unused_2579_);
v___x_2539_ = v_pos_2518_;
v_isShared_2540_ = v_isSharedCheck_2577_;
goto v_resetjp_2538_;
}
else
{
lean_dec(v_pos_2518_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2577_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2544_; 
v___x_2541_ = lean_unsigned_to_nat(1u);
v___x_2542_ = lean_nat_add(v_idx_2524_, v___x_2541_);
lean_dec(v_idx_2524_);
if (v_isShared_2540_ == 0)
{
lean_ctor_set(v___x_2539_, 1, v___x_2542_);
v___x_2544_ = v___x_2539_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_array_2523_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v___x_2542_);
v___x_2544_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
lean_object* v___x_2545_; 
v___x_2545_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineBody(v_limits_2513_, v___x_2544_);
if (lean_ptr_tag(v___x_2545_) == 0)
{
if (lean_obj_tag(v_res_2519_) == 1)
{
lean_object* v_pos_2546_; lean_object* v_res_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2556_; 
v_pos_2546_ = lean_ctor_get(v___x_2545_, 0);
v_res_2547_ = lean_ctor_get(v___x_2545_, 1);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2549_ = v___x_2545_;
v_isShared_2550_ = v_isSharedCheck_2556_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_res_2547_);
lean_inc(v_pos_2546_);
lean_dec(v___x_2545_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2556_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v_val_2551_; lean_object* v___x_2552_; lean_object* v___x_2554_; 
v_val_2551_ = lean_ctor_get(v_res_2519_, 0);
lean_inc(v_val_2551_);
lean_dec_ref_known(v_res_2519_, 1);
v___x_2552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2552_, 0, v_val_2551_);
lean_ctor_set(v___x_2552_, 1, v_res_2547_);
if (v_isShared_2550_ == 0)
{
lean_ctor_set(v___x_2549_, 1, v___x_2552_);
v___x_2554_ = v___x_2549_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v_pos_2546_);
lean_ctor_set(v_reuseFailAlloc_2555_, 1, v___x_2552_);
v___x_2554_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
return v___x_2554_;
}
}
}
else
{
lean_object* v_pos_2557_; lean_object* v___x_2559_; uint8_t v_isShared_2560_; uint8_t v_isSharedCheck_2565_; 
lean_dec(v_res_2519_);
v_pos_2557_ = lean_ctor_get(v___x_2545_, 0);
v_isSharedCheck_2565_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2565_ == 0)
{
lean_object* v_unused_2566_; 
v_unused_2566_ = lean_ctor_get(v___x_2545_, 1);
lean_dec(v_unused_2566_);
v___x_2559_ = v___x_2545_;
v_isShared_2560_ = v_isSharedCheck_2565_;
goto v_resetjp_2558_;
}
else
{
lean_inc(v_pos_2557_);
lean_dec(v___x_2545_);
v___x_2559_ = lean_box(0);
v_isShared_2560_ = v_isSharedCheck_2565_;
goto v_resetjp_2558_;
}
v_resetjp_2558_:
{
lean_object* v___x_2561_; lean_object* v___x_2563_; 
v___x_2561_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized___closed__1));
if (v_isShared_2560_ == 0)
{
lean_ctor_set_tag(v___x_2559_, 1);
lean_ctor_set(v___x_2559_, 1, v___x_2561_);
v___x_2563_ = v___x_2559_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v_pos_2557_);
lean_ctor_set(v_reuseFailAlloc_2564_, 1, v___x_2561_);
v___x_2563_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
return v___x_2563_;
}
}
}
}
else
{
lean_object* v_pos_2567_; lean_object* v_err_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2575_; 
lean_dec(v_res_2519_);
v_pos_2567_ = lean_ctor_get(v___x_2545_, 0);
v_err_2568_ = lean_ctor_get(v___x_2545_, 1);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2545_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2570_ = v___x_2545_;
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_err_2568_);
lean_inc(v_pos_2567_);
lean_dec(v___x_2545_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v___x_2573_; 
if (v_isShared_2571_ == 0)
{
v___x_2573_ = v___x_2570_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_pos_2567_);
lean_ctor_set(v_reuseFailAlloc_2574_, 1, v_err_2568_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
return v___x_2573_;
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
lean_object* v_pos_2581_; lean_object* v_err_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2589_; 
v_pos_2581_ = lean_ctor_get(v___x_2517_, 0);
v_err_2582_ = lean_ctor_get(v___x_2517_, 1);
v_isSharedCheck_2589_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2584_ = v___x_2517_;
v_isShared_2585_ = v_isSharedCheck_2589_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_err_2582_);
lean_inc(v_pos_2581_);
lean_dec(v___x_2517_);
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
else
{
lean_object* v_pos_2590_; lean_object* v_err_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2598_; 
v_pos_2590_ = lean_ctor_get(v___x_2515_, 0);
v_err_2591_ = lean_ctor_get(v___x_2515_, 1);
v_isSharedCheck_2598_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2593_ = v___x_2515_;
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_err_2591_);
lean_inc(v_pos_2590_);
lean_dec(v___x_2515_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___x_2596_; 
if (v_isShared_2594_ == 0)
{
v___x_2596_ = v___x_2593_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v_pos_2590_);
lean_ctor_set(v_reuseFailAlloc_2597_, 1, v_err_2591_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts___boxed(lean_object* v_limits_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2599_, v_a_2600_);
lean_dec_ref(v_limits_2599_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine(lean_object* v_limits_2605_, lean_object* v_a_2606_){
_start:
{
lean_object* v___x_2607_; 
v___x_2607_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2605_, v_a_2606_);
if (lean_ptr_tag(v___x_2607_) == 0)
{
lean_object* v_pos_2608_; lean_object* v_res_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2653_; 
v_pos_2608_ = lean_ctor_get(v___x_2607_, 0);
v_res_2609_ = lean_ctor_get(v___x_2607_, 1);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2607_);
if (v_isSharedCheck_2653_ == 0)
{
v___x_2611_ = v___x_2607_;
v_isShared_2612_ = v_isSharedCheck_2653_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_res_2609_);
lean_inc(v_pos_2608_);
lean_dec(v___x_2607_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2653_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v_snd_2618_; lean_object* v_snd_2619_; lean_object* v_fst_2620_; lean_object* v_fst_2621_; lean_object* v___x_2623_; uint8_t v_isShared_2624_; uint8_t v_isSharedCheck_2651_; 
v_snd_2618_ = lean_ctor_get(v_res_2609_, 1);
lean_inc(v_snd_2618_);
v_snd_2619_ = lean_ctor_get(v_snd_2618_, 1);
lean_inc(v_snd_2619_);
v_fst_2620_ = lean_ctor_get(v_res_2609_, 0);
lean_inc(v_fst_2620_);
lean_dec(v_res_2609_);
v_fst_2621_ = lean_ctor_get(v_snd_2618_, 0);
v_isSharedCheck_2651_ = !lean_is_exclusive(v_snd_2618_);
if (v_isSharedCheck_2651_ == 0)
{
lean_object* v_unused_2652_; 
v_unused_2652_ = lean_ctor_get(v_snd_2618_, 1);
lean_dec(v_unused_2652_);
v___x_2623_ = v_snd_2618_;
v_isShared_2624_ = v_isSharedCheck_2651_;
goto v_resetjp_2622_;
}
else
{
lean_inc(v_fst_2621_);
lean_dec(v_snd_2618_);
v___x_2623_ = lean_box(0);
v_isShared_2624_ = v_isSharedCheck_2651_;
goto v_resetjp_2622_;
}
v___jp_2613_:
{
lean_object* v___x_2614_; lean_object* v___x_2616_; 
v___x_2614_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_2612_ == 0)
{
lean_ctor_set_tag(v___x_2611_, 1);
lean_ctor_set(v___x_2611_, 1, v___x_2614_);
v___x_2616_ = v___x_2611_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_pos_2608_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v___x_2614_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
v_resetjp_2622_:
{
lean_object* v_fst_2625_; lean_object* v_snd_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2650_; 
v_fst_2625_ = lean_ctor_get(v_snd_2619_, 0);
v_snd_2626_ = lean_ctor_get(v_snd_2619_, 1);
v_isSharedCheck_2650_ = !lean_is_exclusive(v_snd_2619_);
if (v_isSharedCheck_2650_ == 0)
{
v___x_2628_ = v_snd_2619_;
v_isShared_2629_ = v_isSharedCheck_2650_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_snd_2626_);
lean_inc(v_fst_2625_);
lean_dec(v_snd_2619_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2650_;
goto v_resetjp_2627_;
}
v_resetjp_2627_:
{
lean_object* v___x_2630_; uint8_t v___x_2631_; 
v___x_2630_ = lean_unsigned_to_nat(1u);
v___x_2631_ = lean_nat_dec_eq(v_fst_2625_, v___x_2630_);
lean_dec(v_fst_2625_);
if (v___x_2631_ == 0)
{
lean_del_object(v___x_2623_);
goto v___jp_2632_;
}
else
{
uint8_t v___x_2642_; 
v___x_2642_ = lean_nat_dec_le(v___x_2630_, v_snd_2626_);
if (v___x_2642_ == 0)
{
lean_del_object(v___x_2623_);
goto v___jp_2632_;
}
else
{
uint8_t v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; uint8_t v___x_2646_; lean_object* v___x_2648_; 
lean_del_object(v___x_2628_);
lean_dec(v_snd_2626_);
lean_del_object(v___x_2611_);
v___x_2643_ = 1;
v___x_2644_ = l_Std_Http_Headers_empty;
v___x_2645_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2645_, 0, v_fst_2621_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
v___x_2646_ = lean_unbox(v_fst_2620_);
lean_dec(v_fst_2620_);
lean_ctor_set_uint8(v___x_2645_, sizeof(void*)*2, v___x_2646_);
lean_ctor_set_uint8(v___x_2645_, sizeof(void*)*2 + 1, v___x_2643_);
if (v_isShared_2624_ == 0)
{
lean_ctor_set(v___x_2623_, 1, v___x_2645_);
lean_ctor_set(v___x_2623_, 0, v_pos_2608_);
v___x_2648_ = v___x_2623_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2649_; 
v_reuseFailAlloc_2649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2649_, 0, v_pos_2608_);
lean_ctor_set(v_reuseFailAlloc_2649_, 1, v___x_2645_);
v___x_2648_ = v_reuseFailAlloc_2649_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
return v___x_2648_;
}
}
}
v___jp_2632_:
{
if (v___x_2631_ == 0)
{
lean_del_object(v___x_2628_);
lean_dec(v_snd_2626_);
lean_dec(v_fst_2621_);
lean_dec(v_fst_2620_);
goto v___jp_2613_;
}
else
{
lean_object* v___x_2633_; uint8_t v___x_2634_; 
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2634_ = lean_nat_dec_eq(v_snd_2626_, v___x_2633_);
lean_dec(v_snd_2626_);
if (v___x_2634_ == 0)
{
lean_del_object(v___x_2628_);
lean_dec(v_fst_2621_);
lean_dec(v_fst_2620_);
goto v___jp_2613_;
}
else
{
uint8_t v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; lean_object* v___x_2640_; 
lean_del_object(v___x_2611_);
v___x_2635_ = 0;
v___x_2636_ = l_Std_Http_Headers_empty;
v___x_2637_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_2637_, 0, v_fst_2621_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
v___x_2638_ = lean_unbox(v_fst_2620_);
lean_dec(v_fst_2620_);
lean_ctor_set_uint8(v___x_2637_, sizeof(void*)*2, v___x_2638_);
lean_ctor_set_uint8(v___x_2637_, sizeof(void*)*2 + 1, v___x_2635_);
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 1, v___x_2637_);
lean_ctor_set(v___x_2628_, 0, v_pos_2608_);
v___x_2640_ = v___x_2628_;
goto v_reusejp_2639_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v_pos_2608_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v___x_2637_);
v___x_2640_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2639_;
}
v_reusejp_2639_:
{
return v___x_2640_;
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
lean_object* v_pos_2654_; lean_object* v_err_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2662_; 
v_pos_2654_ = lean_ctor_get(v___x_2607_, 0);
v_err_2655_ = lean_ctor_get(v___x_2607_, 1);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2607_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2657_ = v___x_2607_;
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_err_2655_);
lean_inc(v_pos_2654_);
lean_dec(v___x_2607_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_pos_2654_);
lean_ctor_set(v_reuseFailAlloc_2661_, 1, v_err_2655_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLine___boxed(lean_object* v_limits_2663_, lean_object* v_a_2664_){
_start:
{
lean_object* v_res_2665_; 
v_res_2665_ = l_Std_Http_Protocol_H1_parseRequestLine(v_limits_2663_, v_a_2664_);
lean_dec_ref(v_limits_2663_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion(lean_object* v_limits_2666_, lean_object* v_a_2667_){
_start:
{
lean_object* v___x_2668_; 
v___x_2668_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseRequestLineParts(v_limits_2666_, v_a_2667_);
if (lean_ptr_tag(v___x_2668_) == 0)
{
lean_object* v_res_2669_; lean_object* v_snd_2670_; lean_object* v_snd_2671_; lean_object* v_pos_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2704_; 
v_res_2669_ = lean_ctor_get(v___x_2668_, 1);
lean_inc(v_res_2669_);
v_snd_2670_ = lean_ctor_get(v_res_2669_, 1);
lean_inc(v_snd_2670_);
v_snd_2671_ = lean_ctor_get(v_snd_2670_, 1);
lean_inc(v_snd_2671_);
v_pos_2672_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2704_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2704_ == 0)
{
lean_object* v_unused_2705_; 
v_unused_2705_ = lean_ctor_get(v___x_2668_, 1);
lean_dec(v_unused_2705_);
v___x_2674_ = v___x_2668_;
v_isShared_2675_ = v_isSharedCheck_2704_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_pos_2672_);
lean_dec(v___x_2668_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2704_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v_fst_2676_; lean_object* v_fst_2677_; lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2702_; 
v_fst_2676_ = lean_ctor_get(v_res_2669_, 0);
lean_inc(v_fst_2676_);
lean_dec(v_res_2669_);
v_fst_2677_ = lean_ctor_get(v_snd_2670_, 0);
v_isSharedCheck_2702_ = !lean_is_exclusive(v_snd_2670_);
if (v_isSharedCheck_2702_ == 0)
{
lean_object* v_unused_2703_; 
v_unused_2703_ = lean_ctor_get(v_snd_2670_, 1);
lean_dec(v_unused_2703_);
v___x_2679_ = v_snd_2670_;
v_isShared_2680_ = v_isSharedCheck_2702_;
goto v_resetjp_2678_;
}
else
{
lean_inc(v_fst_2677_);
lean_dec(v_snd_2670_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2702_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v_fst_2681_; lean_object* v_snd_2682_; lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2701_; 
v_fst_2681_ = lean_ctor_get(v_snd_2671_, 0);
v_snd_2682_ = lean_ctor_get(v_snd_2671_, 1);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_snd_2671_);
if (v_isSharedCheck_2701_ == 0)
{
v___x_2684_ = v_snd_2671_;
v_isShared_2685_ = v_isSharedCheck_2701_;
goto v_resetjp_2683_;
}
else
{
lean_inc(v_snd_2682_);
lean_inc(v_fst_2681_);
lean_dec(v_snd_2671_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2701_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___y_2687_; lean_object* v___x_2698_; uint8_t v___x_2699_; 
v___x_2698_ = lean_unsigned_to_nat(1u);
v___x_2699_ = lean_nat_dec_eq(v_fst_2681_, v___x_2698_);
if (v___x_2699_ == 0)
{
v___y_2687_ = v_snd_2682_;
goto v___jp_2686_;
}
else
{
uint8_t v___x_2700_; 
v___x_2700_ = lean_nat_dec_le(v_snd_2682_, v___x_2698_);
if (v___x_2700_ == 0)
{
lean_dec(v_snd_2682_);
v___y_2687_ = v___x_2698_;
goto v___jp_2686_;
}
else
{
v___y_2687_ = v_snd_2682_;
goto v___jp_2686_;
}
}
v___jp_2686_:
{
lean_object* v___x_2688_; lean_object* v___x_2690_; 
v___x_2688_ = l_Std_Http_Version_ofNumber_x3f(v_fst_2681_, v___y_2687_);
lean_dec(v___y_2687_);
lean_dec(v_fst_2681_);
if (v_isShared_2685_ == 0)
{
lean_ctor_set(v___x_2684_, 1, v___x_2688_);
lean_ctor_set(v___x_2684_, 0, v_fst_2677_);
v___x_2690_ = v___x_2684_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v_fst_2677_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v___x_2688_);
v___x_2690_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2692_; 
if (v_isShared_2680_ == 0)
{
lean_ctor_set(v___x_2679_, 1, v___x_2690_);
lean_ctor_set(v___x_2679_, 0, v_fst_2676_);
v___x_2692_ = v___x_2679_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_fst_2676_);
lean_ctor_set(v_reuseFailAlloc_2696_, 1, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
lean_object* v___x_2694_; 
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 1, v___x_2692_);
v___x_2694_ = v___x_2674_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v_pos_2672_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v___x_2692_);
v___x_2694_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
return v___x_2694_;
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
lean_object* v_pos_2706_; lean_object* v_err_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2714_; 
v_pos_2706_ = lean_ctor_get(v___x_2668_, 0);
v_err_2707_ = lean_ctor_get(v___x_2668_, 1);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2709_ = v___x_2668_;
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_err_2707_);
lean_inc(v_pos_2706_);
lean_dec(v___x_2668_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2712_; 
if (v_isShared_2710_ == 0)
{
v___x_2712_ = v___x_2709_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_pos_2706_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_err_2707_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseRequestLineRawVersion___boxed(lean_object* v_limits_2715_, lean_object* v_a_2716_){
_start:
{
lean_object* v_res_2717_; 
v_res_2717_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_limits_2715_, v_a_2716_);
lean_dec_ref(v_limits_2715_);
return v_res_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(lean_object* v_limits_2721_, lean_object* v_value_2722_, lean_object* v_a_2723_){
_start:
{
lean_object* v_pos_2725_; lean_object* v_pos_2729_; 
if (lean_obj_tag(v_value_2722_) == 1)
{
lean_object* v_val_2732_; lean_object* v_maxHeaderValueLength_2733_; lean_object* v___x_2734_; uint8_t v___x_2735_; 
v_val_2732_ = lean_ctor_get(v_value_2722_, 0);
v_maxHeaderValueLength_2733_ = lean_ctor_get(v_limits_2721_, 9);
v___x_2734_ = l_ByteSlice_size(v_val_2732_);
v___x_2735_ = lean_nat_dec_eq(v___x_2734_, v_maxHeaderValueLength_2733_);
lean_dec(v___x_2734_);
if (v___x_2735_ == 0)
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2736_ = lean_box(0);
v___x_2737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2737_, 0, v_a_2723_);
lean_ctor_set(v___x_2737_, 1, v___x_2736_);
return v___x_2737_;
}
else
{
lean_object* v_array_2738_; lean_object* v_idx_2739_; lean_object* v___x_2740_; uint8_t v___x_2741_; 
v_array_2738_ = lean_ctor_get(v_a_2723_, 0);
v_idx_2739_ = lean_ctor_get(v_a_2723_, 1);
v___x_2740_ = lean_byte_array_size(v_array_2738_);
v___x_2741_ = lean_nat_dec_lt(v_idx_2739_, v___x_2740_);
if (v___x_2741_ == 0)
{
v_pos_2729_ = v_a_2723_;
goto v___jp_2728_;
}
else
{
uint8_t v___x_2742_; uint32_t v___x_2743_; uint32_t v___x_2751_; uint8_t v___x_2752_; 
v___x_2742_ = lean_byte_array_fget(v_array_2738_, v_idx_2739_);
v___x_2743_ = lean_uint8_to_uint32(v___x_2742_);
v___x_2751_ = 33;
v___x_2752_ = lean_uint32_dec_le(v___x_2751_, v___x_2743_);
if (v___x_2752_ == 0)
{
goto v___jp_2744_;
}
else
{
uint32_t v___x_2753_; uint8_t v___x_2754_; 
v___x_2753_ = 126;
v___x_2754_ = lean_uint32_dec_le(v___x_2743_, v___x_2753_);
if (v___x_2754_ == 0)
{
goto v___jp_2744_;
}
else
{
v_pos_2725_ = v_a_2723_;
goto v___jp_2724_;
}
}
v___jp_2744_:
{
uint32_t v___x_2745_; uint8_t v___x_2746_; 
v___x_2745_ = 128;
v___x_2746_ = lean_uint32_dec_le(v___x_2745_, v___x_2743_);
if (v___x_2746_ == 0)
{
uint32_t v___x_2747_; uint8_t v___x_2748_; 
v___x_2747_ = 32;
v___x_2748_ = lean_uint32_dec_eq(v___x_2743_, v___x_2747_);
if (v___x_2748_ == 0)
{
uint32_t v___x_2749_; uint8_t v___x_2750_; 
v___x_2749_ = 9;
v___x_2750_ = lean_uint32_dec_eq(v___x_2743_, v___x_2749_);
if (v___x_2750_ == 0)
{
v_pos_2729_ = v_a_2723_;
goto v___jp_2728_;
}
else
{
v_pos_2725_ = v_a_2723_;
goto v___jp_2724_;
}
}
else
{
v_pos_2725_ = v_a_2723_;
goto v___jp_2724_;
}
}
else
{
v_pos_2725_ = v_a_2723_;
goto v___jp_2724_;
}
}
}
}
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = lean_box(0);
v___x_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2756_, 0, v_a_2723_);
lean_ctor_set(v___x_2756_, 1, v___x_2755_);
return v___x_2756_;
}
v___jp_2724_:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___closed__1));
v___x_2727_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2727_, 0, v_pos_2725_);
lean_ctor_set(v___x_2727_, 1, v___x_2726_);
return v___x_2727_;
}
v___jp_2728_:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2730_ = lean_box(0);
v___x_2731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2731_, 0, v_pos_2729_);
lean_ctor_set(v___x_2731_, 1, v___x_2730_);
return v___x_2731_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength___boxed(lean_object* v_limits_2757_, lean_object* v_value_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2757_, v_value_2758_, v_a_2759_);
lean_dec(v_value_2758_);
lean_dec_ref(v_limits_2757_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(lean_object* v_a_2761_, lean_object* v_start_2762_, lean_object* v_j_2763_){
_start:
{
uint8_t v___x_2764_; 
v___x_2764_ = lean_nat_dec_lt(v_start_2762_, v_j_2763_);
if (v___x_2764_ == 0)
{
return v_j_2763_;
}
else
{
lean_object* v___x_2765_; uint8_t v___x_2766_; 
v___x_2765_ = lean_byte_array_size(v_a_2761_);
v___x_2766_ = lean_nat_dec_le(v_j_2763_, v___x_2765_);
if (v___x_2766_ == 0)
{
return v_j_2763_;
}
else
{
lean_object* v___x_2767_; lean_object* v___x_2768_; uint8_t v___x_2769_; uint32_t v___x_2770_; uint32_t v___x_2771_; uint8_t v___x_2772_; 
v___x_2767_ = lean_unsigned_to_nat(1u);
v___x_2768_ = lean_nat_sub(v_j_2763_, v___x_2767_);
v___x_2769_ = lean_byte_array_fget(v_a_2761_, v___x_2768_);
v___x_2770_ = lean_uint8_to_uint32(v___x_2769_);
v___x_2771_ = 32;
v___x_2772_ = lean_uint32_dec_eq(v___x_2770_, v___x_2771_);
if (v___x_2772_ == 0)
{
uint32_t v___x_2773_; uint8_t v___x_2774_; 
v___x_2773_ = 9;
v___x_2774_ = lean_uint32_dec_eq(v___x_2770_, v___x_2773_);
if (v___x_2774_ == 0)
{
uint32_t v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = 13;
v___x_2776_ = lean_uint32_dec_eq(v___x_2770_, v___x_2775_);
if (v___x_2776_ == 0)
{
uint32_t v___x_2777_; uint8_t v___x_2778_; 
v___x_2777_ = 10;
v___x_2778_ = lean_uint32_dec_eq(v___x_2770_, v___x_2777_);
if (v___x_2778_ == 0)
{
lean_dec(v___x_2768_);
return v_j_2763_;
}
else
{
lean_dec(v_j_2763_);
v_j_2763_ = v___x_2768_;
goto _start;
}
}
else
{
lean_dec(v_j_2763_);
v_j_2763_ = v___x_2768_;
goto _start;
}
}
else
{
lean_dec(v_j_2763_);
v_j_2763_ = v___x_2768_;
goto _start;
}
}
else
{
lean_dec(v_j_2763_);
v_j_2763_ = v___x_2768_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd___boxed(lean_object* v_a_2783_, lean_object* v_start_2784_, lean_object* v_j_2785_){
_start:
{
lean_object* v_res_2786_; 
v_res_2786_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_2783_, v_start_2784_, v_j_2785_);
lean_dec(v_start_2784_);
lean_dec_ref(v_a_2783_);
return v_res_2786_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(lean_object* v_limits_2797_, lean_object* v_mk_2798_, lean_object* v_a_2799_){
_start:
{
lean_object* v_pos_2801_; lean_object* v_pos_2805_; lean_object* v_pos_2809_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v_pos_2815_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v_lower_2904_; lean_object* v_upper_2905_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v_array_2960_; lean_object* v_idx_2961_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_2987_; lean_object* v___y_2988_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v_array_3017_; lean_object* v_idx_3018_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; uint32_t v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; uint32_t v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v_lower_3064_; lean_object* v_upper_3065_; lean_object* v___y_3108_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3138_; lean_object* v___y_3139_; lean_object* v___y_3140_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v_pos_3165_; lean_object* v_pos_3176_; lean_object* v_array_3198_; lean_object* v_idx_3199_; lean_object* v___x_3200_; uint8_t v___x_3201_; 
v_array_3198_ = lean_ctor_get(v_a_2799_, 0);
v_idx_3199_ = lean_ctor_get(v_a_2799_, 1);
v___x_3200_ = lean_byte_array_size(v_array_3198_);
v___x_3201_ = lean_nat_dec_lt(v_idx_3199_, v___x_3200_);
if (v___x_3201_ == 0)
{
v_pos_3165_ = v_a_2799_;
goto v___jp_3164_;
}
else
{
uint8_t v___x_3202_; uint8_t v___x_3203_; uint8_t v___x_3204_; 
v___x_3202_ = lean_byte_array_fget(v_array_3198_, v_idx_3199_);
v___x_3203_ = 13;
v___x_3204_ = lean_uint8_dec_eq(v___x_3202_, v___x_3203_);
if (v___x_3204_ == 0)
{
uint8_t v___x_3205_; uint8_t v___x_3206_; 
v___x_3205_ = 10;
v___x_3206_ = lean_uint8_dec_eq(v___x_3202_, v___x_3205_);
if (v___x_3206_ == 0)
{
v_pos_3165_ = v_a_2799_;
goto v___jp_3164_;
}
else
{
lean_dec_ref(v_mk_2798_);
v_pos_3176_ = v_a_2799_;
goto v___jp_3175_;
}
}
else
{
lean_dec_ref(v_mk_2798_);
v_pos_3176_ = v_a_2799_;
goto v___jp_3175_;
}
}
v___jp_2800_:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2802_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_2803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2803_, 0, v_pos_2801_);
lean_ctor_set(v___x_2803_, 1, v___x_2802_);
return v___x_2803_;
}
v___jp_2804_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; 
v___x_2806_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2807_, 0, v_pos_2805_);
lean_ctor_set(v___x_2807_, 1, v___x_2806_);
return v___x_2807_;
}
v___jp_2808_:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___x_2810_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_2811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2811_, 0, v_pos_2809_);
lean_ctor_set(v___x_2811_, 1, v___x_2810_);
return v___x_2811_;
}
v___jp_2812_:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; 
lean_inc_ref(v___y_2814_);
v___x_2816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2816_, 0, v___y_2814_);
v___x_2817_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_2797_, v___x_2816_, v_pos_2815_);
lean_dec_ref_known(v___x_2816_, 1);
if (lean_ptr_tag(v___x_2817_) == 0)
{
lean_object* v_pos_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; 
v_pos_2818_ = lean_ctor_get(v___x_2817_, 0);
lean_inc(v_pos_2818_);
lean_dec_ref_known(v___x_2817_, 2);
v___x_2819_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_2820_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_2819_, v_pos_2818_);
if (lean_ptr_tag(v___x_2820_) == 0)
{
lean_object* v_pos_2821_; lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2838_; 
v_pos_2821_ = lean_ctor_get(v___x_2820_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2820_);
if (v_isSharedCheck_2838_ == 0)
{
lean_object* v_unused_2839_; 
v_unused_2839_ = lean_ctor_get(v___x_2820_, 1);
lean_dec(v_unused_2839_);
v___x_2823_ = v___x_2820_;
v_isShared_2824_ = v_isSharedCheck_2838_;
goto v_resetjp_2822_;
}
else
{
lean_inc(v_pos_2821_);
lean_dec(v___x_2820_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2838_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v_byteArray_2825_; lean_object* v_start_2826_; lean_object* v_stop_2827_; lean_object* v_start_2828_; lean_object* v_stop_2829_; lean_object* v___x_2830_; 
v_byteArray_2825_ = lean_ctor_get(v___y_2813_, 0);
lean_inc_ref(v_byteArray_2825_);
v_start_2826_ = lean_ctor_get(v___y_2813_, 1);
lean_inc(v_start_2826_);
v_stop_2827_ = lean_ctor_get(v___y_2813_, 2);
lean_inc(v_stop_2827_);
lean_dec_ref(v___y_2813_);
v_start_2828_ = lean_ctor_get(v___y_2814_, 1);
lean_inc(v_start_2828_);
v_stop_2829_ = lean_ctor_get(v___y_2814_, 2);
lean_inc(v_stop_2829_);
lean_dec_ref(v___y_2814_);
v___x_2830_ = lean_apply_5(v_mk_2798_, v_byteArray_2825_, v_start_2826_, v_stop_2827_, v_start_2828_, v_stop_2829_);
if (!lean_is_scalar(v___x_2830_))
{
lean_object* v___x_2836_; 
if (v_isShared_2824_ == 0)
{
lean_ctor_set(v___x_2823_, 1, v___x_2830_);
v___x_2836_ = v___x_2823_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_pos_2821_);
lean_ctor_set(v_reuseFailAlloc_2837_, 1, v___x_2830_);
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
lean_object* v___x_2831_; lean_object* v___x_2833_; 
v___x_2831_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_2824_ == 0)
{
lean_ctor_set_tag(v___x_2823_, 1);
lean_ctor_set(v___x_2823_, 1, v___x_2831_);
v___x_2833_ = v___x_2823_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_pos_2821_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v___x_2831_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
}
}
}
}
else
{
lean_object* v_pos_2840_; lean_object* v_err_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2848_; 
lean_dec_ref(v___y_2814_);
lean_dec_ref(v___y_2813_);
lean_dec_ref(v_mk_2798_);
v_pos_2840_ = lean_ctor_get(v___x_2820_, 0);
v_err_2841_ = lean_ctor_get(v___x_2820_, 1);
v_isSharedCheck_2848_ = !lean_is_exclusive(v___x_2820_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2843_ = v___x_2820_;
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_err_2841_);
lean_inc(v_pos_2840_);
lean_dec(v___x_2820_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
lean_object* v___x_2846_; 
if (v_isShared_2844_ == 0)
{
v___x_2846_ = v___x_2843_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_pos_2840_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_err_2841_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
}
}
else
{
lean_object* v_pos_2849_; lean_object* v_err_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2857_; 
lean_dec_ref(v___y_2814_);
lean_dec_ref(v___y_2813_);
lean_dec_ref(v_mk_2798_);
v_pos_2849_ = lean_ctor_get(v___x_2817_, 0);
v_err_2850_ = lean_ctor_get(v___x_2817_, 1);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2817_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2852_ = v___x_2817_;
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_err_2850_);
lean_inc(v_pos_2849_);
lean_dec(v___x_2817_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2857_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2855_; 
if (v_isShared_2853_ == 0)
{
v___x_2855_ = v___x_2852_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_pos_2849_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_err_2850_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
}
v___jp_2858_:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; 
lean_inc(v___y_2860_);
lean_inc_ref(v___y_2862_);
v___x_2863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___y_2862_);
lean_ctor_set(v___x_2863_, 1, v___y_2860_);
v___x_2864_ = lean_byte_array_size(v___y_2862_);
v___x_2865_ = lean_nat_dec_lt(v___y_2860_, v___x_2864_);
if (v___x_2865_ == 0)
{
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2860_);
v___y_2813_ = v___y_2859_;
v___y_2814_ = v___y_2861_;
v_pos_2815_ = v___x_2863_;
goto v___jp_2812_;
}
else
{
uint8_t v___x_2866_; uint32_t v___x_2867_; uint32_t v___x_2868_; uint8_t v___x_2869_; 
v___x_2866_ = lean_byte_array_fget(v___y_2862_, v___y_2860_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2862_);
v___x_2867_ = lean_uint8_to_uint32(v___x_2866_);
v___x_2868_ = 32;
v___x_2869_ = lean_uint32_dec_eq(v___x_2867_, v___x_2868_);
if (v___x_2869_ == 0)
{
uint32_t v___x_2870_; uint8_t v___x_2871_; 
v___x_2870_ = 9;
v___x_2871_ = lean_uint32_dec_eq(v___x_2867_, v___x_2870_);
if (v___x_2871_ == 0)
{
v___y_2813_ = v___y_2859_;
v___y_2814_ = v___y_2861_;
v_pos_2815_ = v___x_2863_;
goto v___jp_2812_;
}
else
{
lean_dec_ref(v___y_2861_);
lean_dec_ref(v___y_2859_);
lean_dec_ref(v_mk_2798_);
v_pos_2809_ = v___x_2863_;
goto v___jp_2808_;
}
}
else
{
lean_dec_ref(v___y_2861_);
lean_dec_ref(v___y_2859_);
lean_dec_ref(v_mk_2798_);
v_pos_2809_ = v___x_2863_;
goto v___jp_2808_;
}
}
}
v___jp_2872_:
{
lean_object* v___x_2878_; uint8_t v___x_2879_; 
v___x_2878_ = lean_byte_array_size(v___y_2876_);
v___x_2879_ = lean_nat_dec_le(v___x_2878_, v___y_2877_);
if (v___x_2879_ == 0)
{
lean_dec(v___y_2873_);
v___y_2859_ = v___y_2874_;
v___y_2860_ = v___y_2877_;
v___y_2861_ = v___y_2875_;
v___y_2862_ = v___y_2876_;
goto v___jp_2858_;
}
else
{
uint8_t v___x_2880_; 
v___x_2880_ = lean_nat_dec_lt(v___y_2877_, v___y_2873_);
lean_dec(v___y_2873_);
if (v___x_2880_ == 0)
{
v___y_2859_ = v___y_2874_;
v___y_2860_ = v___y_2877_;
v___y_2861_ = v___y_2875_;
v___y_2862_ = v___y_2876_;
goto v___jp_2858_;
}
else
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; 
lean_dec_ref(v___y_2875_);
lean_dec_ref(v___y_2874_);
lean_dec_ref(v_mk_2798_);
v___x_2881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2881_, 0, v___y_2876_);
lean_ctor_set(v___x_2881_, 1, v___y_2877_);
v___x_2882_ = lean_box(0);
v___x_2883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2883_, 0, v___x_2881_);
lean_ctor_set(v___x_2883_, 1, v___x_2882_);
return v___x_2883_;
}
}
}
v___jp_2884_:
{
uint8_t v___x_2892_; 
v___x_2892_ = lean_nat_dec_le(v___y_2887_, v___y_2891_);
if (v___x_2892_ == 0)
{
lean_dec(v___y_2891_);
v___y_2873_ = v___y_2885_;
v___y_2874_ = v___y_2886_;
v___y_2875_ = v___y_2888_;
v___y_2876_ = v___y_2890_;
v___y_2877_ = v___y_2887_;
goto v___jp_2872_;
}
else
{
lean_object* v___x_2893_; uint8_t v___x_2894_; 
v___x_2893_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2894_ = lean_nat_dec_lt(v___y_2891_, v___x_2893_);
if (v___x_2894_ == 0)
{
lean_dec(v___y_2891_);
v___y_2873_ = v___y_2885_;
v___y_2874_ = v___y_2886_;
v___y_2875_ = v___y_2888_;
v___y_2876_ = v___y_2890_;
v___y_2877_ = v___y_2887_;
goto v___jp_2872_;
}
else
{
size_t v___x_2895_; size_t v___x_2896_; size_t v___x_2897_; lean_object* v___x_2898_; 
v___x_2895_ = lean_usize_of_nat(v___y_2887_);
lean_dec(v___y_2887_);
v___x_2896_ = lean_usize_of_nat(v___y_2891_);
lean_dec(v___y_2891_);
lean_inc_ref(v___y_2889_);
v___x_2897_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2889_, v___y_2890_, v___x_2895_, v___x_2896_);
v___x_2898_ = lean_usize_to_nat(v___x_2897_);
v___y_2873_ = v___y_2885_;
v___y_2874_ = v___y_2886_;
v___y_2875_ = v___y_2888_;
v___y_2876_ = v___y_2890_;
v___y_2877_ = v___x_2898_;
goto v___jp_2872_;
}
}
}
v___jp_2899_:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v_stop_2908_; lean_object* v___x_2909_; uint8_t v___x_2910_; 
lean_inc_ref(v___y_2903_);
v___x_2906_ = l_ByteArray_toByteSlice(v___y_2903_, v_lower_2904_, v_upper_2905_);
v___x_2907_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_2908_ = lean_nat_add(v___y_2901_, v___y_2902_);
v___x_2909_ = lean_byte_array_size(v___y_2903_);
v___x_2910_ = lean_nat_dec_le(v_stop_2908_, v___x_2909_);
if (v___x_2910_ == 0)
{
v___y_2885_ = v_stop_2908_;
v___y_2886_ = v___y_2900_;
v___y_2887_ = v___y_2901_;
v___y_2888_ = v___x_2906_;
v___y_2889_ = v___x_2907_;
v___y_2890_ = v___y_2903_;
v___y_2891_ = v___x_2909_;
goto v___jp_2884_;
}
else
{
lean_inc(v_stop_2908_);
v___y_2885_ = v_stop_2908_;
v___y_2886_ = v___y_2900_;
v___y_2887_ = v___y_2901_;
v___y_2888_ = v___x_2906_;
v___y_2889_ = v___x_2907_;
v___y_2890_ = v___y_2903_;
v___y_2891_ = v_stop_2908_;
goto v___jp_2884_;
}
}
v___jp_2911_:
{
uint8_t v___x_2918_; 
v___x_2918_ = lean_nat_dec_le(v___y_2913_, v___y_2915_);
if (v___x_2918_ == 0)
{
v___y_2900_ = v___y_2912_;
v___y_2901_ = v___y_2913_;
v___y_2902_ = v___y_2914_;
v___y_2903_ = v___y_2916_;
v_lower_2904_ = v___y_2917_;
v_upper_2905_ = v___y_2915_;
goto v___jp_2899_;
}
else
{
lean_dec(v___y_2915_);
lean_inc(v___y_2913_);
v___y_2900_ = v___y_2912_;
v___y_2901_ = v___y_2913_;
v___y_2902_ = v___y_2914_;
v___y_2903_ = v___y_2916_;
v_lower_2904_ = v___y_2917_;
v_upper_2905_ = v___y_2913_;
goto v___jp_2899_;
}
}
v___jp_2919_:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; uint8_t v___x_2927_; 
v___x_2925_ = lean_unsigned_to_nat(0u);
v___x_2926_ = lean_byte_array_size(v___y_2924_);
v___x_2927_ = lean_nat_dec_le(v___y_2923_, v___x_2925_);
if (v___x_2927_ == 0)
{
v___y_2912_ = v___y_2920_;
v___y_2913_ = v___y_2921_;
v___y_2914_ = v___y_2922_;
v___y_2915_ = v___x_2926_;
v___y_2916_ = v___y_2924_;
v___y_2917_ = v___y_2923_;
goto v___jp_2911_;
}
else
{
lean_dec(v___y_2923_);
v___y_2912_ = v___y_2920_;
v___y_2913_ = v___y_2921_;
v___y_2914_ = v___y_2922_;
v___y_2915_ = v___x_2926_;
v___y_2916_ = v___y_2924_;
v___y_2917_ = v___x_2925_;
goto v___jp_2911_;
}
}
v___jp_2928_:
{
lean_object* v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = lean_byte_array_size(v___y_2933_);
v___x_2936_ = lean_nat_dec_le(v___x_2935_, v___y_2934_);
if (v___x_2936_ == 0)
{
lean_dec(v___y_2932_);
v___y_2920_ = v___y_2929_;
v___y_2921_ = v___y_2934_;
v___y_2922_ = v___y_2930_;
v___y_2923_ = v___y_2931_;
v___y_2924_ = v___y_2933_;
goto v___jp_2919_;
}
else
{
uint8_t v___x_2937_; 
v___x_2937_ = lean_nat_dec_lt(v___y_2934_, v___y_2932_);
lean_dec(v___y_2932_);
if (v___x_2937_ == 0)
{
v___y_2920_ = v___y_2929_;
v___y_2921_ = v___y_2934_;
v___y_2922_ = v___y_2930_;
v___y_2923_ = v___y_2931_;
v___y_2924_ = v___y_2933_;
goto v___jp_2919_;
}
else
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
lean_dec(v___y_2931_);
lean_dec_ref(v___y_2929_);
lean_dec_ref(v_mk_2798_);
v___x_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___y_2933_);
lean_ctor_set(v___x_2938_, 1, v___y_2934_);
v___x_2939_ = lean_box(0);
v___x_2940_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2938_);
lean_ctor_set(v___x_2940_, 1, v___x_2939_);
return v___x_2940_;
}
}
}
v___jp_2941_:
{
uint8_t v___x_2949_; 
v___x_2949_ = lean_nat_dec_le(v___y_2945_, v___y_2948_);
if (v___x_2949_ == 0)
{
lean_dec(v___y_2948_);
lean_inc(v___y_2945_);
v___y_2929_ = v___y_2942_;
v___y_2930_ = v___y_2944_;
v___y_2931_ = v___y_2945_;
v___y_2932_ = v___y_2947_;
v___y_2933_ = v___y_2946_;
v___y_2934_ = v___y_2945_;
goto v___jp_2928_;
}
else
{
lean_object* v___x_2950_; uint8_t v___x_2951_; 
v___x_2950_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_2951_ = lean_nat_dec_lt(v___y_2948_, v___x_2950_);
if (v___x_2951_ == 0)
{
lean_dec(v___y_2948_);
lean_inc(v___y_2945_);
v___y_2929_ = v___y_2942_;
v___y_2930_ = v___y_2944_;
v___y_2931_ = v___y_2945_;
v___y_2932_ = v___y_2947_;
v___y_2933_ = v___y_2946_;
v___y_2934_ = v___y_2945_;
goto v___jp_2928_;
}
else
{
size_t v___x_2952_; size_t v___x_2953_; size_t v___x_2954_; lean_object* v___x_2955_; 
v___x_2952_ = lean_usize_of_nat(v___y_2945_);
v___x_2953_ = lean_usize_of_nat(v___y_2948_);
lean_dec(v___y_2948_);
lean_inc_ref(v___y_2943_);
v___x_2954_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2943_, v___y_2946_, v___x_2952_, v___x_2953_);
v___x_2955_ = lean_usize_to_nat(v___x_2954_);
v___y_2929_ = v___y_2942_;
v___y_2930_ = v___y_2944_;
v___y_2931_ = v___y_2945_;
v___y_2932_ = v___y_2947_;
v___y_2933_ = v___y_2946_;
v___y_2934_ = v___x_2955_;
goto v___jp_2928_;
}
}
}
v___jp_2956_:
{
lean_object* v___x_2962_; lean_object* v_stop_2963_; lean_object* v___x_2964_; uint8_t v___x_2965_; 
v___x_2962_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_2963_ = lean_nat_add(v_idx_2961_, v___y_2958_);
v___x_2964_ = lean_byte_array_size(v_array_2960_);
v___x_2965_ = lean_nat_dec_le(v_stop_2963_, v___x_2964_);
if (v___x_2965_ == 0)
{
v___y_2942_ = v___y_2957_;
v___y_2943_ = v___x_2962_;
v___y_2944_ = v___y_2959_;
v___y_2945_ = v_idx_2961_;
v___y_2946_ = v_array_2960_;
v___y_2947_ = v_stop_2963_;
v___y_2948_ = v___x_2964_;
goto v___jp_2941_;
}
else
{
lean_inc(v_stop_2963_);
v___y_2942_ = v___y_2957_;
v___y_2943_ = v___x_2962_;
v___y_2944_ = v___y_2959_;
v___y_2945_ = v_idx_2961_;
v___y_2946_ = v_array_2960_;
v___y_2947_ = v_stop_2963_;
v___y_2948_ = v_stop_2963_;
goto v___jp_2941_;
}
}
v___jp_2966_:
{
uint8_t v___x_2973_; 
v___x_2973_ = lean_nat_dec_lt(v___y_2970_, v___y_2968_);
lean_dec(v___y_2968_);
if (v___x_2973_ == 0)
{
v___y_2957_ = v___y_2967_;
v___y_2958_ = v___y_2971_;
v___y_2959_ = v___y_2972_;
v_array_2960_ = v___y_2969_;
v_idx_2961_ = v___y_2970_;
goto v___jp_2956_;
}
else
{
lean_object* v___x_2974_; uint8_t v___x_2975_; uint32_t v___x_2976_; uint32_t v___x_2977_; uint8_t v___x_2978_; 
lean_inc(v___y_2970_);
lean_inc_ref(v___y_2969_);
v___x_2974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___y_2969_);
lean_ctor_set(v___x_2974_, 1, v___y_2970_);
v___x_2975_ = lean_byte_array_fget(v___y_2969_, v___y_2970_);
v___x_2976_ = lean_uint8_to_uint32(v___x_2975_);
v___x_2977_ = 32;
v___x_2978_ = lean_uint32_dec_eq(v___x_2976_, v___x_2977_);
if (v___x_2978_ == 0)
{
uint32_t v___x_2979_; uint8_t v___x_2980_; 
v___x_2979_ = 9;
v___x_2980_ = lean_uint32_dec_eq(v___x_2976_, v___x_2979_);
if (v___x_2980_ == 0)
{
lean_dec_ref_known(v___x_2974_, 2);
v___y_2957_ = v___y_2967_;
v___y_2958_ = v___y_2971_;
v___y_2959_ = v___y_2972_;
v_array_2960_ = v___y_2969_;
v_idx_2961_ = v___y_2970_;
goto v___jp_2956_;
}
else
{
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec_ref(v___y_2967_);
lean_dec_ref(v_mk_2798_);
v_pos_2805_ = v___x_2974_;
goto v___jp_2804_;
}
}
else
{
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec_ref(v___y_2967_);
lean_dec_ref(v_mk_2798_);
v_pos_2805_ = v___x_2974_;
goto v___jp_2804_;
}
}
}
v___jp_2981_:
{
uint8_t v___x_2989_; 
v___x_2989_ = lean_nat_dec_le(v___y_2982_, v___y_2988_);
if (v___x_2989_ == 0)
{
lean_dec(v___y_2985_);
v___y_2967_ = v___y_2983_;
v___y_2968_ = v___y_2982_;
v___y_2969_ = v___y_2984_;
v___y_2970_ = v___y_2988_;
v___y_2971_ = v___y_2986_;
v___y_2972_ = v___y_2987_;
goto v___jp_2966_;
}
else
{
uint8_t v___x_2990_; 
v___x_2990_ = lean_nat_dec_lt(v___y_2988_, v___y_2985_);
lean_dec(v___y_2985_);
if (v___x_2990_ == 0)
{
v___y_2967_ = v___y_2983_;
v___y_2968_ = v___y_2982_;
v___y_2969_ = v___y_2984_;
v___y_2970_ = v___y_2988_;
v___y_2971_ = v___y_2986_;
v___y_2972_ = v___y_2987_;
goto v___jp_2966_;
}
else
{
lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; 
lean_dec_ref(v___y_2983_);
lean_dec(v___y_2982_);
lean_dec_ref(v_mk_2798_);
v___x_2991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2991_, 0, v___y_2984_);
lean_ctor_set(v___x_2991_, 1, v___y_2988_);
v___x_2992_ = lean_box(0);
v___x_2993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2993_, 0, v___x_2991_);
lean_ctor_set(v___x_2993_, 1, v___x_2992_);
return v___x_2993_;
}
}
}
v___jp_2994_:
{
uint8_t v___x_3005_; 
v___x_3005_ = lean_nat_dec_lt(v___y_2998_, v___y_3004_);
lean_dec(v___y_2998_);
if (v___x_3005_ == 0)
{
lean_dec(v___y_3004_);
v___y_2982_ = v___y_2996_;
v___y_2983_ = v___y_2995_;
v___y_2984_ = v___y_2997_;
v___y_2985_ = v___y_3000_;
v___y_2986_ = v___y_3001_;
v___y_2987_ = v___y_3002_;
v___y_2988_ = v___y_3003_;
goto v___jp_2981_;
}
else
{
lean_object* v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3007_ = lean_nat_dec_lt(v___y_3004_, v___x_3006_);
if (v___x_3007_ == 0)
{
lean_dec(v___y_3004_);
v___y_2982_ = v___y_2996_;
v___y_2983_ = v___y_2995_;
v___y_2984_ = v___y_2997_;
v___y_2985_ = v___y_3000_;
v___y_2986_ = v___y_3001_;
v___y_2987_ = v___y_3002_;
v___y_2988_ = v___y_3003_;
goto v___jp_2981_;
}
else
{
size_t v___x_3008_; size_t v___x_3009_; size_t v___x_3010_; lean_object* v___x_3011_; 
v___x_3008_ = lean_usize_of_nat(v___y_3003_);
lean_dec(v___y_3003_);
v___x_3009_ = lean_usize_of_nat(v___y_3004_);
lean_dec(v___y_3004_);
lean_inc_ref(v___y_2999_);
v___x_3010_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_2999_, v___y_2997_, v___x_3008_, v___x_3009_);
v___x_3011_ = lean_usize_to_nat(v___x_3010_);
v___y_2982_ = v___y_2996_;
v___y_2983_ = v___y_2995_;
v___y_2984_ = v___y_2997_;
v___y_2985_ = v___y_3000_;
v___y_2986_ = v___y_3001_;
v___y_2987_ = v___y_3002_;
v___y_2988_ = v___x_3011_;
goto v___jp_2981_;
}
}
}
v___jp_3012_:
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_byte_array_size(v_array_3017_);
v___x_3020_ = lean_nat_dec_lt(v_idx_3018_, v___x_3019_);
if (v___x_3020_ == 0)
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
lean_dec(v_idx_3018_);
lean_dec_ref(v_array_3017_);
lean_dec_ref(v___y_3013_);
lean_dec_ref(v_mk_2798_);
v___x_3021_ = lean_box(0);
v___x_3022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3022_, 0, v___y_3016_);
lean_ctor_set(v___x_3022_, 1, v___x_3021_);
return v___x_3022_;
}
else
{
uint8_t v___x_3023_; uint8_t v_got_3024_; uint8_t v___x_3025_; 
v___x_3023_ = 58;
v_got_3024_ = lean_byte_array_fget(v_array_3017_, v_idx_3018_);
v___x_3025_ = lean_uint8_dec_eq(v_got_3024_, v___x_3023_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
lean_dec(v_idx_3018_);
lean_dec_ref(v_array_3017_);
lean_dec_ref(v___y_3013_);
lean_dec_ref(v_mk_2798_);
v___x_3026_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3027_, 0, v___y_3016_);
lean_ctor_set(v___x_3027_, 1, v___x_3026_);
return v___x_3027_;
}
else
{
lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v_stop_3031_; uint8_t v___x_3032_; 
lean_dec_ref(v___y_3016_);
v___x_3028_ = lean_unsigned_to_nat(1u);
v___x_3029_ = lean_nat_add(v_idx_3018_, v___x_3028_);
v___x_3030_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3031_ = lean_nat_add(v___x_3029_, v___y_3015_);
v___x_3032_ = lean_nat_dec_le(v_stop_3031_, v___x_3019_);
if (v___x_3032_ == 0)
{
v___y_2995_ = v___y_3013_;
v___y_2996_ = v___x_3019_;
v___y_2997_ = v_array_3017_;
v___y_2998_ = v_idx_3018_;
v___y_2999_ = v___x_3030_;
v___y_3000_ = v_stop_3031_;
v___y_3001_ = v___y_3014_;
v___y_3002_ = v___y_3015_;
v___y_3003_ = v___x_3029_;
v___y_3004_ = v___x_3019_;
goto v___jp_2994_;
}
else
{
lean_inc(v_stop_3031_);
v___y_2995_ = v___y_3013_;
v___y_2996_ = v___x_3019_;
v___y_2997_ = v_array_3017_;
v___y_2998_ = v_idx_3018_;
v___y_2999_ = v___x_3030_;
v___y_3000_ = v_stop_3031_;
v___y_3001_ = v___y_3014_;
v___y_3002_ = v___y_3015_;
v___y_3003_ = v___x_3029_;
v___y_3004_ = v_stop_3031_;
goto v___jp_2994_;
}
}
}
}
v___jp_3033_:
{
uint32_t v___x_3041_; uint8_t v___x_3042_; 
v___x_3041_ = 97;
v___x_3042_ = lean_uint32_dec_le(v___x_3041_, v___y_3037_);
if (v___x_3042_ == 0)
{
v___y_3013_ = v___y_3034_;
v___y_3014_ = v___y_3038_;
v___y_3015_ = v___y_3039_;
v___y_3016_ = v___y_3036_;
v_array_3017_ = v___y_3040_;
v_idx_3018_ = v___y_3035_;
goto v___jp_3012_;
}
else
{
uint32_t v___x_3043_; uint8_t v___x_3044_; 
v___x_3043_ = 122;
v___x_3044_ = lean_uint32_dec_le(v___y_3037_, v___x_3043_);
if (v___x_3044_ == 0)
{
v___y_3013_ = v___y_3034_;
v___y_3014_ = v___y_3038_;
v___y_3015_ = v___y_3039_;
v___y_3016_ = v___y_3036_;
v_array_3017_ = v___y_3040_;
v_idx_3018_ = v___y_3035_;
goto v___jp_3012_;
}
else
{
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3035_);
lean_dec_ref(v___y_3034_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3036_;
goto v___jp_2800_;
}
}
}
v___jp_3045_:
{
uint32_t v___x_3053_; uint8_t v___x_3054_; 
v___x_3053_ = 65;
v___x_3054_ = lean_uint32_dec_le(v___x_3053_, v___y_3049_);
if (v___x_3054_ == 0)
{
v___y_3034_ = v___y_3047_;
v___y_3035_ = v___y_3046_;
v___y_3036_ = v___y_3048_;
v___y_3037_ = v___y_3049_;
v___y_3038_ = v___y_3050_;
v___y_3039_ = v___y_3051_;
v___y_3040_ = v___y_3052_;
goto v___jp_3033_;
}
else
{
uint32_t v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = 90;
v___x_3056_ = lean_uint32_dec_le(v___y_3049_, v___x_3055_);
if (v___x_3056_ == 0)
{
v___y_3034_ = v___y_3047_;
v___y_3035_ = v___y_3046_;
v___y_3036_ = v___y_3048_;
v___y_3037_ = v___y_3049_;
v___y_3038_ = v___y_3050_;
v___y_3039_ = v___y_3051_;
v___y_3040_ = v___y_3052_;
goto v___jp_3033_;
}
else
{
lean_dec_ref(v___y_3052_);
lean_dec_ref(v___y_3047_);
lean_dec(v___y_3046_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3048_;
goto v___jp_2800_;
}
}
}
v___jp_3057_:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
lean_inc_ref(v___y_3063_);
v___x_3066_ = l_ByteArray_toByteSlice(v___y_3063_, v_lower_3064_, v_upper_3065_);
v___x_3067_ = l_ByteSlice_size(v___x_3066_);
v___x_3068_ = lean_nat_dec_eq(v___x_3067_, v___y_3062_);
lean_dec(v___x_3067_);
if (v___x_3068_ == 0)
{
v___y_3013_ = v___x_3066_;
v___y_3014_ = v___y_3060_;
v___y_3015_ = v___y_3061_;
v___y_3016_ = v___y_3059_;
v_array_3017_ = v___y_3063_;
v_idx_3018_ = v___y_3058_;
goto v___jp_3012_;
}
else
{
lean_object* v___x_3069_; uint8_t v___x_3070_; 
v___x_3069_ = lean_byte_array_size(v___y_3063_);
v___x_3070_ = lean_nat_dec_lt(v___y_3058_, v___x_3069_);
if (v___x_3070_ == 0)
{
v___y_3013_ = v___x_3066_;
v___y_3014_ = v___y_3060_;
v___y_3015_ = v___y_3061_;
v___y_3016_ = v___y_3059_;
v_array_3017_ = v___y_3063_;
v_idx_3018_ = v___y_3058_;
goto v___jp_3012_;
}
else
{
uint8_t v___x_3071_; uint32_t v___x_3072_; uint32_t v___x_3073_; uint8_t v___x_3074_; 
v___x_3071_ = lean_byte_array_fget(v___y_3063_, v___y_3058_);
v___x_3072_ = lean_uint8_to_uint32(v___x_3071_);
v___x_3073_ = 33;
v___x_3074_ = lean_uint32_dec_eq(v___x_3072_, v___x_3073_);
if (v___x_3074_ == 0)
{
uint32_t v___x_3075_; uint8_t v___x_3076_; 
v___x_3075_ = 35;
v___x_3076_ = lean_uint32_dec_eq(v___x_3072_, v___x_3075_);
if (v___x_3076_ == 0)
{
uint32_t v___x_3077_; uint8_t v___x_3078_; 
v___x_3077_ = 36;
v___x_3078_ = lean_uint32_dec_eq(v___x_3072_, v___x_3077_);
if (v___x_3078_ == 0)
{
uint32_t v___x_3079_; uint8_t v___x_3080_; 
v___x_3079_ = 37;
v___x_3080_ = lean_uint32_dec_eq(v___x_3072_, v___x_3079_);
if (v___x_3080_ == 0)
{
uint32_t v___x_3081_; uint8_t v___x_3082_; 
v___x_3081_ = 38;
v___x_3082_ = lean_uint32_dec_eq(v___x_3072_, v___x_3081_);
if (v___x_3082_ == 0)
{
uint32_t v___x_3083_; uint8_t v___x_3084_; 
v___x_3083_ = 39;
v___x_3084_ = lean_uint32_dec_eq(v___x_3072_, v___x_3083_);
if (v___x_3084_ == 0)
{
uint32_t v___x_3085_; uint8_t v___x_3086_; 
v___x_3085_ = 42;
v___x_3086_ = lean_uint32_dec_eq(v___x_3072_, v___x_3085_);
if (v___x_3086_ == 0)
{
uint32_t v___x_3087_; uint8_t v___x_3088_; 
v___x_3087_ = 43;
v___x_3088_ = lean_uint32_dec_eq(v___x_3072_, v___x_3087_);
if (v___x_3088_ == 0)
{
uint32_t v___x_3089_; uint8_t v___x_3090_; 
v___x_3089_ = 45;
v___x_3090_ = lean_uint32_dec_eq(v___x_3072_, v___x_3089_);
if (v___x_3090_ == 0)
{
uint32_t v___x_3091_; uint8_t v___x_3092_; 
v___x_3091_ = 46;
v___x_3092_ = lean_uint32_dec_eq(v___x_3072_, v___x_3091_);
if (v___x_3092_ == 0)
{
uint32_t v___x_3093_; uint8_t v___x_3094_; 
v___x_3093_ = 94;
v___x_3094_ = lean_uint32_dec_eq(v___x_3072_, v___x_3093_);
if (v___x_3094_ == 0)
{
uint32_t v___x_3095_; uint8_t v___x_3096_; 
v___x_3095_ = 95;
v___x_3096_ = lean_uint32_dec_eq(v___x_3072_, v___x_3095_);
if (v___x_3096_ == 0)
{
uint32_t v___x_3097_; uint8_t v___x_3098_; 
v___x_3097_ = 96;
v___x_3098_ = lean_uint32_dec_eq(v___x_3072_, v___x_3097_);
if (v___x_3098_ == 0)
{
uint32_t v___x_3099_; uint8_t v___x_3100_; 
v___x_3099_ = 124;
v___x_3100_ = lean_uint32_dec_eq(v___x_3072_, v___x_3099_);
if (v___x_3100_ == 0)
{
uint32_t v___x_3101_; uint8_t v___x_3102_; 
v___x_3101_ = 126;
v___x_3102_ = lean_uint32_dec_eq(v___x_3072_, v___x_3101_);
if (v___x_3102_ == 0)
{
uint32_t v___x_3103_; uint8_t v___x_3104_; 
v___x_3103_ = 48;
v___x_3104_ = lean_uint32_dec_le(v___x_3103_, v___x_3072_);
if (v___x_3104_ == 0)
{
v___y_3046_ = v___y_3058_;
v___y_3047_ = v___x_3066_;
v___y_3048_ = v___y_3059_;
v___y_3049_ = v___x_3072_;
v___y_3050_ = v___y_3060_;
v___y_3051_ = v___y_3061_;
v___y_3052_ = v___y_3063_;
goto v___jp_3045_;
}
else
{
uint32_t v___x_3105_; uint8_t v___x_3106_; 
v___x_3105_ = 57;
v___x_3106_ = lean_uint32_dec_le(v___x_3072_, v___x_3105_);
if (v___x_3106_ == 0)
{
v___y_3046_ = v___y_3058_;
v___y_3047_ = v___x_3066_;
v___y_3048_ = v___y_3059_;
v___y_3049_ = v___x_3072_;
v___y_3050_ = v___y_3060_;
v___y_3051_ = v___y_3061_;
v___y_3052_ = v___y_3063_;
goto v___jp_3045_;
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
else
{
lean_dec_ref(v___x_3066_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3058_);
lean_dec_ref(v_mk_2798_);
v_pos_2801_ = v___y_3059_;
goto v___jp_2800_;
}
}
}
}
v___jp_3107_:
{
uint8_t v___x_3116_; 
v___x_3116_ = lean_nat_dec_le(v___y_3108_, v___y_3112_);
if (v___x_3116_ == 0)
{
v___y_3058_ = v___y_3108_;
v___y_3059_ = v___y_3109_;
v___y_3060_ = v___y_3110_;
v___y_3061_ = v___y_3111_;
v___y_3062_ = v___y_3114_;
v___y_3063_ = v___y_3113_;
v_lower_3064_ = v___y_3115_;
v_upper_3065_ = v___y_3112_;
goto v___jp_3057_;
}
else
{
lean_dec(v___y_3112_);
lean_inc(v___y_3108_);
v___y_3058_ = v___y_3108_;
v___y_3059_ = v___y_3109_;
v___y_3060_ = v___y_3110_;
v___y_3061_ = v___y_3111_;
v___y_3062_ = v___y_3114_;
v___y_3063_ = v___y_3113_;
v_lower_3064_ = v___y_3115_;
v_upper_3065_ = v___y_3108_;
goto v___jp_3057_;
}
}
v___jp_3117_:
{
uint8_t v___x_3125_; 
v___x_3125_ = lean_nat_dec_eq(v___y_3118_, v___y_3121_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; uint8_t v___x_3129_; 
lean_dec_ref(v___y_3122_);
lean_inc(v___y_3118_);
lean_inc_ref(v___y_3124_);
v___x_3126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3126_, 0, v___y_3124_);
lean_ctor_set(v___x_3126_, 1, v___y_3118_);
v___x_3127_ = lean_unsigned_to_nat(0u);
v___x_3128_ = lean_byte_array_size(v___y_3124_);
v___x_3129_ = lean_nat_dec_le(v___y_3121_, v___x_3127_);
if (v___x_3129_ == 0)
{
v___y_3108_ = v___y_3118_;
v___y_3109_ = v___x_3126_;
v___y_3110_ = v___y_3119_;
v___y_3111_ = v___y_3120_;
v___y_3112_ = v___x_3128_;
v___y_3113_ = v___y_3124_;
v___y_3114_ = v___y_3123_;
v___y_3115_ = v___y_3121_;
goto v___jp_3107_;
}
else
{
lean_dec(v___y_3121_);
v___y_3108_ = v___y_3118_;
v___y_3109_ = v___x_3126_;
v___y_3110_ = v___y_3119_;
v___y_3111_ = v___y_3120_;
v___y_3112_ = v___x_3128_;
v___y_3113_ = v___y_3124_;
v___y_3114_ = v___y_3123_;
v___y_3115_ = v___x_3127_;
goto v___jp_3107_;
}
}
else
{
lean_object* v___x_3130_; lean_object* v___x_3131_; 
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3121_);
lean_dec(v___y_3118_);
lean_dec_ref(v_mk_2798_);
v___x_3130_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___y_3122_);
lean_ctor_set(v___x_3131_, 1, v___x_3130_);
return v___x_3131_;
}
}
v___jp_3132_:
{
lean_object* v___x_3141_; uint8_t v___x_3142_; 
v___x_3141_ = lean_byte_array_size(v___y_3138_);
v___x_3142_ = lean_nat_dec_le(v___x_3141_, v___y_3140_);
if (v___x_3142_ == 0)
{
lean_dec(v___y_3136_);
v___y_3118_ = v___y_3140_;
v___y_3119_ = v___y_3133_;
v___y_3120_ = v___y_3135_;
v___y_3121_ = v___y_3134_;
v___y_3122_ = v___y_3137_;
v___y_3123_ = v___y_3139_;
v___y_3124_ = v___y_3138_;
goto v___jp_3117_;
}
else
{
uint8_t v___x_3143_; 
v___x_3143_ = lean_nat_dec_lt(v___y_3140_, v___y_3136_);
lean_dec(v___y_3136_);
if (v___x_3143_ == 0)
{
v___y_3118_ = v___y_3140_;
v___y_3119_ = v___y_3133_;
v___y_3120_ = v___y_3135_;
v___y_3121_ = v___y_3134_;
v___y_3122_ = v___y_3137_;
v___y_3123_ = v___y_3139_;
v___y_3124_ = v___y_3138_;
goto v___jp_3117_;
}
else
{
lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3134_);
lean_dec_ref(v_mk_2798_);
v___x_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3144_, 0, v___y_3138_);
lean_ctor_set(v___x_3144_, 1, v___y_3140_);
v___x_3145_ = lean_box(0);
v___x_3146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3146_, 0, v___x_3144_);
lean_ctor_set(v___x_3146_, 1, v___x_3145_);
return v___x_3146_;
}
}
}
v___jp_3147_:
{
uint8_t v___x_3157_; 
v___x_3157_ = lean_nat_dec_le(v___y_3151_, v___y_3156_);
if (v___x_3157_ == 0)
{
lean_dec(v___y_3156_);
lean_inc(v___y_3151_);
v___y_3133_ = v___y_3149_;
v___y_3134_ = v___y_3151_;
v___y_3135_ = v___y_3150_;
v___y_3136_ = v___y_3152_;
v___y_3137_ = v___y_3153_;
v___y_3138_ = v___y_3155_;
v___y_3139_ = v___y_3154_;
v___y_3140_ = v___y_3151_;
goto v___jp_3132_;
}
else
{
lean_object* v___x_3158_; uint8_t v___x_3159_; 
v___x_3158_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3159_ = lean_nat_dec_lt(v___y_3156_, v___x_3158_);
if (v___x_3159_ == 0)
{
lean_dec(v___y_3156_);
lean_inc(v___y_3151_);
v___y_3133_ = v___y_3149_;
v___y_3134_ = v___y_3151_;
v___y_3135_ = v___y_3150_;
v___y_3136_ = v___y_3152_;
v___y_3137_ = v___y_3153_;
v___y_3138_ = v___y_3155_;
v___y_3139_ = v___y_3154_;
v___y_3140_ = v___y_3151_;
goto v___jp_3132_;
}
else
{
size_t v___x_3160_; size_t v___x_3161_; size_t v___x_3162_; lean_object* v___x_3163_; 
v___x_3160_ = lean_usize_of_nat(v___y_3151_);
v___x_3161_ = lean_usize_of_nat(v___y_3156_);
lean_dec(v___y_3156_);
lean_inc_ref(v___y_3148_);
v___x_3162_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3148_, v___y_3155_, v___x_3160_, v___x_3161_);
v___x_3163_ = lean_usize_to_nat(v___x_3162_);
v___y_3133_ = v___y_3149_;
v___y_3134_ = v___y_3151_;
v___y_3135_ = v___y_3150_;
v___y_3136_ = v___y_3152_;
v___y_3137_ = v___y_3153_;
v___y_3138_ = v___y_3155_;
v___y_3139_ = v___y_3154_;
v___y_3140_ = v___x_3163_;
goto v___jp_3132_;
}
}
}
v___jp_3164_:
{
lean_object* v_maxHeaderNameLength_3166_; lean_object* v_maxHeaderValueLength_3167_; lean_object* v_maxSpaceSequence_3168_; lean_object* v_array_3169_; lean_object* v_idx_3170_; lean_object* v___x_3171_; lean_object* v_stop_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v_maxHeaderNameLength_3166_ = lean_ctor_get(v_limits_2797_, 8);
v_maxHeaderValueLength_3167_ = lean_ctor_get(v_limits_2797_, 9);
v_maxSpaceSequence_3168_ = lean_ctor_get(v_limits_2797_, 10);
v_array_3169_ = lean_ctor_get(v_pos_3165_, 0);
lean_inc_ref(v_array_3169_);
v_idx_3170_ = lean_ctor_get(v_pos_3165_, 1);
lean_inc(v_idx_3170_);
v___x_3171_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3172_ = lean_nat_add(v_idx_3170_, v_maxHeaderNameLength_3166_);
v___x_3173_ = lean_byte_array_size(v_array_3169_);
v___x_3174_ = lean_nat_dec_le(v_stop_3172_, v___x_3173_);
if (v___x_3174_ == 0)
{
v___y_3148_ = v___x_3171_;
v___y_3149_ = v_maxHeaderValueLength_3167_;
v___y_3150_ = v_maxSpaceSequence_3168_;
v___y_3151_ = v_idx_3170_;
v___y_3152_ = v_stop_3172_;
v___y_3153_ = v_pos_3165_;
v___y_3154_ = v_maxHeaderNameLength_3166_;
v___y_3155_ = v_array_3169_;
v___y_3156_ = v___x_3173_;
goto v___jp_3147_;
}
else
{
lean_inc(v_stop_3172_);
v___y_3148_ = v___x_3171_;
v___y_3149_ = v_maxHeaderValueLength_3167_;
v___y_3150_ = v_maxSpaceSequence_3168_;
v___y_3151_ = v_idx_3170_;
v___y_3152_ = v_stop_3172_;
v___y_3153_ = v_pos_3165_;
v___y_3154_ = v_maxHeaderNameLength_3166_;
v___y_3155_ = v_array_3169_;
v___y_3156_ = v_stop_3172_;
goto v___jp_3147_;
}
}
v___jp_3175_:
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___x_3177_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3178_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3177_, v_pos_3176_);
if (lean_ptr_tag(v___x_3178_) == 0)
{
lean_object* v_pos_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3187_; 
v_pos_3179_ = lean_ctor_get(v___x_3178_, 0);
v_isSharedCheck_3187_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3187_ == 0)
{
lean_object* v_unused_3188_; 
v_unused_3188_ = lean_ctor_get(v___x_3178_, 1);
lean_dec(v_unused_3188_);
v___x_3181_ = v___x_3178_;
v_isShared_3182_ = v_isSharedCheck_3187_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_pos_3179_);
lean_dec(v___x_3178_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3187_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
lean_object* v___x_3183_; lean_object* v___x_3185_; 
v___x_3183_ = lean_box(0);
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 1, v___x_3183_);
v___x_3185_ = v___x_3181_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_pos_3179_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v___x_3183_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
}
}
}
else
{
lean_object* v_pos_3189_; lean_object* v_err_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3197_; 
v_pos_3189_ = lean_ctor_get(v___x_3178_, 0);
v_err_3190_ = lean_ctor_get(v___x_3178_, 1);
v_isSharedCheck_3197_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3197_ == 0)
{
v___x_3192_ = v___x_3178_;
v_isShared_3193_ = v_isSharedCheck_3197_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_err_3190_);
lean_inc(v_pos_3189_);
lean_dec(v___x_3178_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3197_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3195_; 
if (v_isShared_3193_ == 0)
{
v___x_3195_ = v___x_3192_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v_pos_3189_);
lean_ctor_set(v_reuseFailAlloc_3196_, 1, v_err_3190_);
v___x_3195_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
return v___x_3195_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___boxed(lean_object* v_limits_3207_, lean_object* v_mk_3208_, lean_object* v_a_3209_){
_start:
{
lean_object* v_res_3210_; 
v_res_3210_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg(v_limits_3207_, v_mk_3208_, v_a_3209_);
lean_dec_ref(v_limits_3207_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(lean_object* v_00_u03b2_3211_, lean_object* v_limits_3212_, lean_object* v_mk_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_pos_3216_; lean_object* v_pos_3220_; lean_object* v_pos_3224_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v_pos_3230_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v_lower_3319_; lean_object* v_upper_3320_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v___y_3348_; lean_object* v___y_3349_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v_array_3375_; lean_object* v_idx_3376_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3385_; lean_object* v___y_3386_; lean_object* v___y_3387_; lean_object* v___y_3397_; lean_object* v___y_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3410_; lean_object* v___y_3411_; lean_object* v___y_3412_; lean_object* v___y_3413_; lean_object* v___y_3414_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v___y_3417_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3428_; lean_object* v___y_3429_; lean_object* v___y_3430_; lean_object* v___y_3431_; lean_object* v_array_3432_; lean_object* v_idx_3433_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; uint32_t v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; uint32_t v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v_lower_3479_; lean_object* v_upper_3480_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3526_; lean_object* v___y_3527_; lean_object* v___y_3528_; lean_object* v___y_3529_; lean_object* v___y_3530_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___y_3537_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v_pos_3580_; lean_object* v_pos_3591_; lean_object* v_array_3613_; lean_object* v_idx_3614_; lean_object* v___x_3615_; uint8_t v___x_3616_; 
v_array_3613_ = lean_ctor_get(v_a_3214_, 0);
v_idx_3614_ = lean_ctor_get(v_a_3214_, 1);
v___x_3615_ = lean_byte_array_size(v_array_3613_);
v___x_3616_ = lean_nat_dec_lt(v_idx_3614_, v___x_3615_);
if (v___x_3616_ == 0)
{
v_pos_3580_ = v_a_3214_;
goto v___jp_3579_;
}
else
{
uint8_t v___x_3617_; uint8_t v___x_3618_; uint8_t v___x_3619_; 
v___x_3617_ = lean_byte_array_fget(v_array_3613_, v_idx_3614_);
v___x_3618_ = 13;
v___x_3619_ = lean_uint8_dec_eq(v___x_3617_, v___x_3618_);
if (v___x_3619_ == 0)
{
uint8_t v___x_3620_; uint8_t v___x_3621_; 
v___x_3620_ = 10;
v___x_3621_ = lean_uint8_dec_eq(v___x_3617_, v___x_3620_);
if (v___x_3621_ == 0)
{
v_pos_3580_ = v_a_3214_;
goto v___jp_3579_;
}
else
{
lean_dec_ref(v_mk_3213_);
v_pos_3591_ = v_a_3214_;
goto v___jp_3590_;
}
}
else
{
lean_dec_ref(v_mk_3213_);
v_pos_3591_ = v_a_3214_;
goto v___jp_3590_;
}
}
v___jp_3215_:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3218_, 0, v_pos_3216_);
lean_ctor_set(v___x_3218_, 1, v___x_3217_);
return v___x_3218_;
}
v___jp_3219_:
{
lean_object* v___x_3221_; lean_object* v___x_3222_; 
v___x_3221_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3222_, 0, v_pos_3220_);
lean_ctor_set(v___x_3222_, 1, v___x_3221_);
return v___x_3222_;
}
v___jp_3223_:
{
lean_object* v___x_3225_; lean_object* v___x_3226_; 
v___x_3225_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3226_, 0, v_pos_3224_);
lean_ctor_set(v___x_3226_, 1, v___x_3225_);
return v___x_3226_;
}
v___jp_3227_:
{
lean_object* v___x_3231_; lean_object* v___x_3232_; 
lean_inc_ref(v___y_3229_);
v___x_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3231_, 0, v___y_3229_);
v___x_3232_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3212_, v___x_3231_, v_pos_3230_);
lean_dec_ref_known(v___x_3231_, 1);
if (lean_ptr_tag(v___x_3232_) == 0)
{
lean_object* v_pos_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v_pos_3233_ = lean_ctor_get(v___x_3232_, 0);
lean_inc(v_pos_3233_);
lean_dec_ref_known(v___x_3232_, 2);
v___x_3234_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3235_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3234_, v_pos_3233_);
if (lean_ptr_tag(v___x_3235_) == 0)
{
lean_object* v_pos_3236_; lean_object* v___x_3238_; uint8_t v_isShared_3239_; uint8_t v_isSharedCheck_3253_; 
v_pos_3236_ = lean_ctor_get(v___x_3235_, 0);
v_isSharedCheck_3253_ = !lean_is_exclusive(v___x_3235_);
if (v_isSharedCheck_3253_ == 0)
{
lean_object* v_unused_3254_; 
v_unused_3254_ = lean_ctor_get(v___x_3235_, 1);
lean_dec(v_unused_3254_);
v___x_3238_ = v___x_3235_;
v_isShared_3239_ = v_isSharedCheck_3253_;
goto v_resetjp_3237_;
}
else
{
lean_inc(v_pos_3236_);
lean_dec(v___x_3235_);
v___x_3238_ = lean_box(0);
v_isShared_3239_ = v_isSharedCheck_3253_;
goto v_resetjp_3237_;
}
v_resetjp_3237_:
{
lean_object* v_byteArray_3240_; lean_object* v_start_3241_; lean_object* v_stop_3242_; lean_object* v_start_3243_; lean_object* v_stop_3244_; lean_object* v___x_3245_; 
v_byteArray_3240_ = lean_ctor_get(v___y_3228_, 0);
lean_inc_ref(v_byteArray_3240_);
v_start_3241_ = lean_ctor_get(v___y_3228_, 1);
lean_inc(v_start_3241_);
v_stop_3242_ = lean_ctor_get(v___y_3228_, 2);
lean_inc(v_stop_3242_);
lean_dec_ref(v___y_3228_);
v_start_3243_ = lean_ctor_get(v___y_3229_, 1);
lean_inc(v_start_3243_);
v_stop_3244_ = lean_ctor_get(v___y_3229_, 2);
lean_inc(v_stop_3244_);
lean_dec_ref(v___y_3229_);
v___x_3245_ = lean_apply_5(v_mk_3213_, v_byteArray_3240_, v_start_3241_, v_stop_3242_, v_start_3243_, v_stop_3244_);
if (!lean_is_scalar(v___x_3245_))
{
lean_object* v___x_3251_; 
if (v_isShared_3239_ == 0)
{
lean_ctor_set(v___x_3238_, 1, v___x_3245_);
v___x_3251_ = v___x_3238_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_pos_3236_);
lean_ctor_set(v_reuseFailAlloc_3252_, 1, v___x_3245_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
else
{
lean_object* v___x_3246_; lean_object* v___x_3248_; 
v___x_3246_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3239_ == 0)
{
lean_ctor_set_tag(v___x_3238_, 1);
lean_ctor_set(v___x_3238_, 1, v___x_3246_);
v___x_3248_ = v___x_3238_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v_pos_3236_);
lean_ctor_set(v_reuseFailAlloc_3249_, 1, v___x_3246_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
}
}
}
}
else
{
lean_object* v_pos_3255_; lean_object* v_err_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3263_; 
lean_dec_ref(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec_ref(v_mk_3213_);
v_pos_3255_ = lean_ctor_get(v___x_3235_, 0);
v_err_3256_ = lean_ctor_get(v___x_3235_, 1);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3235_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3258_ = v___x_3235_;
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_err_3256_);
lean_inc(v_pos_3255_);
lean_dec(v___x_3235_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3261_; 
if (v_isShared_3259_ == 0)
{
v___x_3261_ = v___x_3258_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_pos_3255_);
lean_ctor_set(v_reuseFailAlloc_3262_, 1, v_err_3256_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
}
}
else
{
lean_object* v_pos_3264_; lean_object* v_err_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3272_; 
lean_dec_ref(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec_ref(v_mk_3213_);
v_pos_3264_ = lean_ctor_get(v___x_3232_, 0);
v_err_3265_ = lean_ctor_get(v___x_3232_, 1);
v_isSharedCheck_3272_ = !lean_is_exclusive(v___x_3232_);
if (v_isSharedCheck_3272_ == 0)
{
v___x_3267_ = v___x_3232_;
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_err_3265_);
lean_inc(v_pos_3264_);
lean_dec(v___x_3232_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
lean_object* v___x_3270_; 
if (v_isShared_3268_ == 0)
{
v___x_3270_ = v___x_3267_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v_pos_3264_);
lean_ctor_set(v_reuseFailAlloc_3271_, 1, v_err_3265_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
}
v___jp_3273_:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; uint8_t v___x_3280_; 
lean_inc(v___y_3275_);
lean_inc_ref(v___y_3277_);
v___x_3278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3278_, 0, v___y_3277_);
lean_ctor_set(v___x_3278_, 1, v___y_3275_);
v___x_3279_ = lean_byte_array_size(v___y_3277_);
v___x_3280_ = lean_nat_dec_lt(v___y_3275_, v___x_3279_);
if (v___x_3280_ == 0)
{
lean_dec_ref(v___y_3277_);
lean_dec(v___y_3275_);
v___y_3228_ = v___y_3274_;
v___y_3229_ = v___y_3276_;
v_pos_3230_ = v___x_3278_;
goto v___jp_3227_;
}
else
{
uint8_t v___x_3281_; uint32_t v___x_3282_; uint32_t v___x_3283_; uint8_t v___x_3284_; 
v___x_3281_ = lean_byte_array_fget(v___y_3277_, v___y_3275_);
lean_dec(v___y_3275_);
lean_dec_ref(v___y_3277_);
v___x_3282_ = lean_uint8_to_uint32(v___x_3281_);
v___x_3283_ = 32;
v___x_3284_ = lean_uint32_dec_eq(v___x_3282_, v___x_3283_);
if (v___x_3284_ == 0)
{
uint32_t v___x_3285_; uint8_t v___x_3286_; 
v___x_3285_ = 9;
v___x_3286_ = lean_uint32_dec_eq(v___x_3282_, v___x_3285_);
if (v___x_3286_ == 0)
{
v___y_3228_ = v___y_3274_;
v___y_3229_ = v___y_3276_;
v_pos_3230_ = v___x_3278_;
goto v___jp_3227_;
}
else
{
lean_dec_ref(v___y_3276_);
lean_dec_ref(v___y_3274_);
lean_dec_ref(v_mk_3213_);
v_pos_3224_ = v___x_3278_;
goto v___jp_3223_;
}
}
else
{
lean_dec_ref(v___y_3276_);
lean_dec_ref(v___y_3274_);
lean_dec_ref(v_mk_3213_);
v_pos_3224_ = v___x_3278_;
goto v___jp_3223_;
}
}
}
v___jp_3287_:
{
lean_object* v___x_3293_; uint8_t v___x_3294_; 
v___x_3293_ = lean_byte_array_size(v___y_3291_);
v___x_3294_ = lean_nat_dec_le(v___x_3293_, v___y_3292_);
if (v___x_3294_ == 0)
{
lean_dec(v___y_3288_);
v___y_3274_ = v___y_3289_;
v___y_3275_ = v___y_3292_;
v___y_3276_ = v___y_3290_;
v___y_3277_ = v___y_3291_;
goto v___jp_3273_;
}
else
{
uint8_t v___x_3295_; 
v___x_3295_ = lean_nat_dec_lt(v___y_3292_, v___y_3288_);
lean_dec(v___y_3288_);
if (v___x_3295_ == 0)
{
v___y_3274_ = v___y_3289_;
v___y_3275_ = v___y_3292_;
v___y_3276_ = v___y_3290_;
v___y_3277_ = v___y_3291_;
goto v___jp_3273_;
}
else
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
lean_dec_ref(v___y_3290_);
lean_dec_ref(v___y_3289_);
lean_dec_ref(v_mk_3213_);
v___x_3296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3296_, 0, v___y_3291_);
lean_ctor_set(v___x_3296_, 1, v___y_3292_);
v___x_3297_ = lean_box(0);
v___x_3298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3296_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
return v___x_3298_;
}
}
}
v___jp_3299_:
{
uint8_t v___x_3307_; 
v___x_3307_ = lean_nat_dec_le(v___y_3302_, v___y_3306_);
if (v___x_3307_ == 0)
{
lean_dec(v___y_3306_);
v___y_3288_ = v___y_3300_;
v___y_3289_ = v___y_3301_;
v___y_3290_ = v___y_3303_;
v___y_3291_ = v___y_3305_;
v___y_3292_ = v___y_3302_;
goto v___jp_3287_;
}
else
{
lean_object* v___x_3308_; uint8_t v___x_3309_; 
v___x_3308_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3309_ = lean_nat_dec_lt(v___y_3306_, v___x_3308_);
if (v___x_3309_ == 0)
{
lean_dec(v___y_3306_);
v___y_3288_ = v___y_3300_;
v___y_3289_ = v___y_3301_;
v___y_3290_ = v___y_3303_;
v___y_3291_ = v___y_3305_;
v___y_3292_ = v___y_3302_;
goto v___jp_3287_;
}
else
{
size_t v___x_3310_; size_t v___x_3311_; size_t v___x_3312_; lean_object* v___x_3313_; 
v___x_3310_ = lean_usize_of_nat(v___y_3302_);
lean_dec(v___y_3302_);
v___x_3311_ = lean_usize_of_nat(v___y_3306_);
lean_dec(v___y_3306_);
lean_inc_ref(v___y_3304_);
v___x_3312_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3304_, v___y_3305_, v___x_3310_, v___x_3311_);
v___x_3313_ = lean_usize_to_nat(v___x_3312_);
v___y_3288_ = v___y_3300_;
v___y_3289_ = v___y_3301_;
v___y_3290_ = v___y_3303_;
v___y_3291_ = v___y_3305_;
v___y_3292_ = v___x_3313_;
goto v___jp_3287_;
}
}
}
v___jp_3314_:
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v_stop_3323_; lean_object* v___x_3324_; uint8_t v___x_3325_; 
lean_inc_ref(v___y_3318_);
v___x_3321_ = l_ByteArray_toByteSlice(v___y_3318_, v_lower_3319_, v_upper_3320_);
v___x_3322_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3323_ = lean_nat_add(v___y_3316_, v___y_3317_);
v___x_3324_ = lean_byte_array_size(v___y_3318_);
v___x_3325_ = lean_nat_dec_le(v_stop_3323_, v___x_3324_);
if (v___x_3325_ == 0)
{
v___y_3300_ = v_stop_3323_;
v___y_3301_ = v___y_3315_;
v___y_3302_ = v___y_3316_;
v___y_3303_ = v___x_3321_;
v___y_3304_ = v___x_3322_;
v___y_3305_ = v___y_3318_;
v___y_3306_ = v___x_3324_;
goto v___jp_3299_;
}
else
{
lean_inc(v_stop_3323_);
v___y_3300_ = v_stop_3323_;
v___y_3301_ = v___y_3315_;
v___y_3302_ = v___y_3316_;
v___y_3303_ = v___x_3321_;
v___y_3304_ = v___x_3322_;
v___y_3305_ = v___y_3318_;
v___y_3306_ = v_stop_3323_;
goto v___jp_3299_;
}
}
v___jp_3326_:
{
uint8_t v___x_3333_; 
v___x_3333_ = lean_nat_dec_le(v___y_3328_, v___y_3330_);
if (v___x_3333_ == 0)
{
v___y_3315_ = v___y_3327_;
v___y_3316_ = v___y_3328_;
v___y_3317_ = v___y_3329_;
v___y_3318_ = v___y_3331_;
v_lower_3319_ = v___y_3332_;
v_upper_3320_ = v___y_3330_;
goto v___jp_3314_;
}
else
{
lean_dec(v___y_3330_);
lean_inc(v___y_3328_);
v___y_3315_ = v___y_3327_;
v___y_3316_ = v___y_3328_;
v___y_3317_ = v___y_3329_;
v___y_3318_ = v___y_3331_;
v_lower_3319_ = v___y_3332_;
v_upper_3320_ = v___y_3328_;
goto v___jp_3314_;
}
}
v___jp_3334_:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; uint8_t v___x_3342_; 
v___x_3340_ = lean_unsigned_to_nat(0u);
v___x_3341_ = lean_byte_array_size(v___y_3339_);
v___x_3342_ = lean_nat_dec_le(v___y_3338_, v___x_3340_);
if (v___x_3342_ == 0)
{
v___y_3327_ = v___y_3335_;
v___y_3328_ = v___y_3336_;
v___y_3329_ = v___y_3337_;
v___y_3330_ = v___x_3341_;
v___y_3331_ = v___y_3339_;
v___y_3332_ = v___y_3338_;
goto v___jp_3326_;
}
else
{
lean_dec(v___y_3338_);
v___y_3327_ = v___y_3335_;
v___y_3328_ = v___y_3336_;
v___y_3329_ = v___y_3337_;
v___y_3330_ = v___x_3341_;
v___y_3331_ = v___y_3339_;
v___y_3332_ = v___x_3340_;
goto v___jp_3326_;
}
}
v___jp_3343_:
{
lean_object* v___x_3350_; uint8_t v___x_3351_; 
v___x_3350_ = lean_byte_array_size(v___y_3348_);
v___x_3351_ = lean_nat_dec_le(v___x_3350_, v___y_3349_);
if (v___x_3351_ == 0)
{
lean_dec(v___y_3347_);
v___y_3335_ = v___y_3344_;
v___y_3336_ = v___y_3349_;
v___y_3337_ = v___y_3345_;
v___y_3338_ = v___y_3346_;
v___y_3339_ = v___y_3348_;
goto v___jp_3334_;
}
else
{
uint8_t v___x_3352_; 
v___x_3352_ = lean_nat_dec_lt(v___y_3349_, v___y_3347_);
lean_dec(v___y_3347_);
if (v___x_3352_ == 0)
{
v___y_3335_ = v___y_3344_;
v___y_3336_ = v___y_3349_;
v___y_3337_ = v___y_3345_;
v___y_3338_ = v___y_3346_;
v___y_3339_ = v___y_3348_;
goto v___jp_3334_;
}
else
{
lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; 
lean_dec(v___y_3346_);
lean_dec_ref(v___y_3344_);
lean_dec_ref(v_mk_3213_);
v___x_3353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3353_, 0, v___y_3348_);
lean_ctor_set(v___x_3353_, 1, v___y_3349_);
v___x_3354_ = lean_box(0);
v___x_3355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3355_, 0, v___x_3353_);
lean_ctor_set(v___x_3355_, 1, v___x_3354_);
return v___x_3355_;
}
}
}
v___jp_3356_:
{
uint8_t v___x_3364_; 
v___x_3364_ = lean_nat_dec_le(v___y_3360_, v___y_3363_);
if (v___x_3364_ == 0)
{
lean_dec(v___y_3363_);
lean_inc(v___y_3360_);
v___y_3344_ = v___y_3357_;
v___y_3345_ = v___y_3359_;
v___y_3346_ = v___y_3360_;
v___y_3347_ = v___y_3362_;
v___y_3348_ = v___y_3361_;
v___y_3349_ = v___y_3360_;
goto v___jp_3343_;
}
else
{
lean_object* v___x_3365_; uint8_t v___x_3366_; 
v___x_3365_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3366_ = lean_nat_dec_lt(v___y_3363_, v___x_3365_);
if (v___x_3366_ == 0)
{
lean_dec(v___y_3363_);
lean_inc(v___y_3360_);
v___y_3344_ = v___y_3357_;
v___y_3345_ = v___y_3359_;
v___y_3346_ = v___y_3360_;
v___y_3347_ = v___y_3362_;
v___y_3348_ = v___y_3361_;
v___y_3349_ = v___y_3360_;
goto v___jp_3343_;
}
else
{
size_t v___x_3367_; size_t v___x_3368_; size_t v___x_3369_; lean_object* v___x_3370_; 
v___x_3367_ = lean_usize_of_nat(v___y_3360_);
v___x_3368_ = lean_usize_of_nat(v___y_3363_);
lean_dec(v___y_3363_);
lean_inc_ref(v___y_3358_);
v___x_3369_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3358_, v___y_3361_, v___x_3367_, v___x_3368_);
v___x_3370_ = lean_usize_to_nat(v___x_3369_);
v___y_3344_ = v___y_3357_;
v___y_3345_ = v___y_3359_;
v___y_3346_ = v___y_3360_;
v___y_3347_ = v___y_3362_;
v___y_3348_ = v___y_3361_;
v___y_3349_ = v___x_3370_;
goto v___jp_3343_;
}
}
}
v___jp_3371_:
{
lean_object* v___x_3377_; lean_object* v_stop_3378_; lean_object* v___x_3379_; uint8_t v___x_3380_; 
v___x_3377_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__4));
v_stop_3378_ = lean_nat_add(v_idx_3376_, v___y_3373_);
v___x_3379_ = lean_byte_array_size(v_array_3375_);
v___x_3380_ = lean_nat_dec_le(v_stop_3378_, v___x_3379_);
if (v___x_3380_ == 0)
{
v___y_3357_ = v___y_3372_;
v___y_3358_ = v___x_3377_;
v___y_3359_ = v___y_3374_;
v___y_3360_ = v_idx_3376_;
v___y_3361_ = v_array_3375_;
v___y_3362_ = v_stop_3378_;
v___y_3363_ = v___x_3379_;
goto v___jp_3356_;
}
else
{
lean_inc(v_stop_3378_);
v___y_3357_ = v___y_3372_;
v___y_3358_ = v___x_3377_;
v___y_3359_ = v___y_3374_;
v___y_3360_ = v_idx_3376_;
v___y_3361_ = v_array_3375_;
v___y_3362_ = v_stop_3378_;
v___y_3363_ = v_stop_3378_;
goto v___jp_3356_;
}
}
v___jp_3381_:
{
uint8_t v___x_3388_; 
v___x_3388_ = lean_nat_dec_lt(v___y_3385_, v___y_3383_);
lean_dec(v___y_3383_);
if (v___x_3388_ == 0)
{
v___y_3372_ = v___y_3382_;
v___y_3373_ = v___y_3386_;
v___y_3374_ = v___y_3387_;
v_array_3375_ = v___y_3384_;
v_idx_3376_ = v___y_3385_;
goto v___jp_3371_;
}
else
{
lean_object* v___x_3389_; uint8_t v___x_3390_; uint32_t v___x_3391_; uint32_t v___x_3392_; uint8_t v___x_3393_; 
lean_inc(v___y_3385_);
lean_inc_ref(v___y_3384_);
v___x_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___y_3384_);
lean_ctor_set(v___x_3389_, 1, v___y_3385_);
v___x_3390_ = lean_byte_array_fget(v___y_3384_, v___y_3385_);
v___x_3391_ = lean_uint8_to_uint32(v___x_3390_);
v___x_3392_ = 32;
v___x_3393_ = lean_uint32_dec_eq(v___x_3391_, v___x_3392_);
if (v___x_3393_ == 0)
{
uint32_t v___x_3394_; uint8_t v___x_3395_; 
v___x_3394_ = 9;
v___x_3395_ = lean_uint32_dec_eq(v___x_3391_, v___x_3394_);
if (v___x_3395_ == 0)
{
lean_dec_ref_known(v___x_3389_, 2);
v___y_3372_ = v___y_3382_;
v___y_3373_ = v___y_3386_;
v___y_3374_ = v___y_3387_;
v_array_3375_ = v___y_3384_;
v_idx_3376_ = v___y_3385_;
goto v___jp_3371_;
}
else
{
lean_dec(v___y_3385_);
lean_dec_ref(v___y_3384_);
lean_dec_ref(v___y_3382_);
lean_dec_ref(v_mk_3213_);
v_pos_3220_ = v___x_3389_;
goto v___jp_3219_;
}
}
else
{
lean_dec(v___y_3385_);
lean_dec_ref(v___y_3384_);
lean_dec_ref(v___y_3382_);
lean_dec_ref(v_mk_3213_);
v_pos_3220_ = v___x_3389_;
goto v___jp_3219_;
}
}
}
v___jp_3396_:
{
uint8_t v___x_3404_; 
v___x_3404_ = lean_nat_dec_le(v___y_3397_, v___y_3403_);
if (v___x_3404_ == 0)
{
lean_dec(v___y_3400_);
v___y_3382_ = v___y_3398_;
v___y_3383_ = v___y_3397_;
v___y_3384_ = v___y_3399_;
v___y_3385_ = v___y_3403_;
v___y_3386_ = v___y_3401_;
v___y_3387_ = v___y_3402_;
goto v___jp_3381_;
}
else
{
uint8_t v___x_3405_; 
v___x_3405_ = lean_nat_dec_lt(v___y_3403_, v___y_3400_);
lean_dec(v___y_3400_);
if (v___x_3405_ == 0)
{
v___y_3382_ = v___y_3398_;
v___y_3383_ = v___y_3397_;
v___y_3384_ = v___y_3399_;
v___y_3385_ = v___y_3403_;
v___y_3386_ = v___y_3401_;
v___y_3387_ = v___y_3402_;
goto v___jp_3381_;
}
else
{
lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v_mk_3213_);
v___x_3406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3406_, 0, v___y_3399_);
lean_ctor_set(v___x_3406_, 1, v___y_3403_);
v___x_3407_ = lean_box(0);
v___x_3408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3406_);
lean_ctor_set(v___x_3408_, 1, v___x_3407_);
return v___x_3408_;
}
}
}
v___jp_3409_:
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_nat_dec_lt(v___y_3413_, v___y_3419_);
lean_dec(v___y_3413_);
if (v___x_3420_ == 0)
{
lean_dec(v___y_3419_);
v___y_3397_ = v___y_3411_;
v___y_3398_ = v___y_3410_;
v___y_3399_ = v___y_3412_;
v___y_3400_ = v___y_3415_;
v___y_3401_ = v___y_3416_;
v___y_3402_ = v___y_3417_;
v___y_3403_ = v___y_3418_;
goto v___jp_3396_;
}
else
{
lean_object* v___x_3421_; uint8_t v___x_3422_; 
v___x_3421_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3422_ = lean_nat_dec_lt(v___y_3419_, v___x_3421_);
if (v___x_3422_ == 0)
{
lean_dec(v___y_3419_);
v___y_3397_ = v___y_3411_;
v___y_3398_ = v___y_3410_;
v___y_3399_ = v___y_3412_;
v___y_3400_ = v___y_3415_;
v___y_3401_ = v___y_3416_;
v___y_3402_ = v___y_3417_;
v___y_3403_ = v___y_3418_;
goto v___jp_3396_;
}
else
{
size_t v___x_3423_; size_t v___x_3424_; size_t v___x_3425_; lean_object* v___x_3426_; 
v___x_3423_ = lean_usize_of_nat(v___y_3418_);
lean_dec(v___y_3418_);
v___x_3424_ = lean_usize_of_nat(v___y_3419_);
lean_dec(v___y_3419_);
lean_inc_ref(v___y_3414_);
v___x_3425_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3414_, v___y_3412_, v___x_3423_, v___x_3424_);
v___x_3426_ = lean_usize_to_nat(v___x_3425_);
v___y_3397_ = v___y_3411_;
v___y_3398_ = v___y_3410_;
v___y_3399_ = v___y_3412_;
v___y_3400_ = v___y_3415_;
v___y_3401_ = v___y_3416_;
v___y_3402_ = v___y_3417_;
v___y_3403_ = v___x_3426_;
goto v___jp_3396_;
}
}
}
v___jp_3427_:
{
lean_object* v___x_3434_; uint8_t v___x_3435_; 
v___x_3434_ = lean_byte_array_size(v_array_3432_);
v___x_3435_ = lean_nat_dec_lt(v_idx_3433_, v___x_3434_);
if (v___x_3435_ == 0)
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
lean_dec(v_idx_3433_);
lean_dec_ref(v_array_3432_);
lean_dec_ref(v___y_3428_);
lean_dec_ref(v_mk_3213_);
v___x_3436_ = lean_box(0);
v___x_3437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___y_3431_);
lean_ctor_set(v___x_3437_, 1, v___x_3436_);
return v___x_3437_;
}
else
{
uint8_t v___x_3438_; uint8_t v_got_3439_; uint8_t v___x_3440_; 
v___x_3438_ = 58;
v_got_3439_ = lean_byte_array_fget(v_array_3432_, v_idx_3433_);
v___x_3440_ = lean_uint8_dec_eq(v_got_3439_, v___x_3438_);
if (v___x_3440_ == 0)
{
lean_object* v___x_3441_; lean_object* v___x_3442_; 
lean_dec(v_idx_3433_);
lean_dec_ref(v_array_3432_);
lean_dec_ref(v___y_3428_);
lean_dec_ref(v_mk_3213_);
v___x_3441_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3442_, 0, v___y_3431_);
lean_ctor_set(v___x_3442_, 1, v___x_3441_);
return v___x_3442_;
}
else
{
lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v_stop_3446_; uint8_t v___x_3447_; 
lean_dec_ref(v___y_3431_);
v___x_3443_ = lean_unsigned_to_nat(1u);
v___x_3444_ = lean_nat_add(v_idx_3433_, v___x_3443_);
v___x_3445_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__2));
v_stop_3446_ = lean_nat_add(v___x_3444_, v___y_3430_);
v___x_3447_ = lean_nat_dec_le(v_stop_3446_, v___x_3434_);
if (v___x_3447_ == 0)
{
v___y_3410_ = v___y_3428_;
v___y_3411_ = v___x_3434_;
v___y_3412_ = v_array_3432_;
v___y_3413_ = v_idx_3433_;
v___y_3414_ = v___x_3445_;
v___y_3415_ = v_stop_3446_;
v___y_3416_ = v___y_3429_;
v___y_3417_ = v___y_3430_;
v___y_3418_ = v___x_3444_;
v___y_3419_ = v___x_3434_;
goto v___jp_3409_;
}
else
{
lean_inc(v_stop_3446_);
v___y_3410_ = v___y_3428_;
v___y_3411_ = v___x_3434_;
v___y_3412_ = v_array_3432_;
v___y_3413_ = v_idx_3433_;
v___y_3414_ = v___x_3445_;
v___y_3415_ = v_stop_3446_;
v___y_3416_ = v___y_3429_;
v___y_3417_ = v___y_3430_;
v___y_3418_ = v___x_3444_;
v___y_3419_ = v_stop_3446_;
goto v___jp_3409_;
}
}
}
}
v___jp_3448_:
{
uint32_t v___x_3456_; uint8_t v___x_3457_; 
v___x_3456_ = 97;
v___x_3457_ = lean_uint32_dec_le(v___x_3456_, v___y_3452_);
if (v___x_3457_ == 0)
{
v___y_3428_ = v___y_3449_;
v___y_3429_ = v___y_3453_;
v___y_3430_ = v___y_3454_;
v___y_3431_ = v___y_3451_;
v_array_3432_ = v___y_3455_;
v_idx_3433_ = v___y_3450_;
goto v___jp_3427_;
}
else
{
uint32_t v___x_3458_; uint8_t v___x_3459_; 
v___x_3458_ = 122;
v___x_3459_ = lean_uint32_dec_le(v___y_3452_, v___x_3458_);
if (v___x_3459_ == 0)
{
v___y_3428_ = v___y_3449_;
v___y_3429_ = v___y_3453_;
v___y_3430_ = v___y_3454_;
v___y_3431_ = v___y_3451_;
v_array_3432_ = v___y_3455_;
v_idx_3433_ = v___y_3450_;
goto v___jp_3427_;
}
else
{
lean_dec_ref(v___y_3455_);
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3451_;
goto v___jp_3215_;
}
}
}
v___jp_3460_:
{
uint32_t v___x_3468_; uint8_t v___x_3469_; 
v___x_3468_ = 65;
v___x_3469_ = lean_uint32_dec_le(v___x_3468_, v___y_3464_);
if (v___x_3469_ == 0)
{
v___y_3449_ = v___y_3462_;
v___y_3450_ = v___y_3461_;
v___y_3451_ = v___y_3463_;
v___y_3452_ = v___y_3464_;
v___y_3453_ = v___y_3465_;
v___y_3454_ = v___y_3466_;
v___y_3455_ = v___y_3467_;
goto v___jp_3448_;
}
else
{
uint32_t v___x_3470_; uint8_t v___x_3471_; 
v___x_3470_ = 90;
v___x_3471_ = lean_uint32_dec_le(v___y_3464_, v___x_3470_);
if (v___x_3471_ == 0)
{
v___y_3449_ = v___y_3462_;
v___y_3450_ = v___y_3461_;
v___y_3451_ = v___y_3463_;
v___y_3452_ = v___y_3464_;
v___y_3453_ = v___y_3465_;
v___y_3454_ = v___y_3466_;
v___y_3455_ = v___y_3467_;
goto v___jp_3448_;
}
else
{
lean_dec_ref(v___y_3467_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3461_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3463_;
goto v___jp_3215_;
}
}
}
v___jp_3472_:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; uint8_t v___x_3483_; 
lean_inc_ref(v___y_3478_);
v___x_3481_ = l_ByteArray_toByteSlice(v___y_3478_, v_lower_3479_, v_upper_3480_);
v___x_3482_ = l_ByteSlice_size(v___x_3481_);
v___x_3483_ = lean_nat_dec_eq(v___x_3482_, v___y_3477_);
lean_dec(v___x_3482_);
if (v___x_3483_ == 0)
{
v___y_3428_ = v___x_3481_;
v___y_3429_ = v___y_3475_;
v___y_3430_ = v___y_3476_;
v___y_3431_ = v___y_3474_;
v_array_3432_ = v___y_3478_;
v_idx_3433_ = v___y_3473_;
goto v___jp_3427_;
}
else
{
lean_object* v___x_3484_; uint8_t v___x_3485_; 
v___x_3484_ = lean_byte_array_size(v___y_3478_);
v___x_3485_ = lean_nat_dec_lt(v___y_3473_, v___x_3484_);
if (v___x_3485_ == 0)
{
v___y_3428_ = v___x_3481_;
v___y_3429_ = v___y_3475_;
v___y_3430_ = v___y_3476_;
v___y_3431_ = v___y_3474_;
v_array_3432_ = v___y_3478_;
v_idx_3433_ = v___y_3473_;
goto v___jp_3427_;
}
else
{
uint8_t v___x_3486_; uint32_t v___x_3487_; uint32_t v___x_3488_; uint8_t v___x_3489_; 
v___x_3486_ = lean_byte_array_fget(v___y_3478_, v___y_3473_);
v___x_3487_ = lean_uint8_to_uint32(v___x_3486_);
v___x_3488_ = 33;
v___x_3489_ = lean_uint32_dec_eq(v___x_3487_, v___x_3488_);
if (v___x_3489_ == 0)
{
uint32_t v___x_3490_; uint8_t v___x_3491_; 
v___x_3490_ = 35;
v___x_3491_ = lean_uint32_dec_eq(v___x_3487_, v___x_3490_);
if (v___x_3491_ == 0)
{
uint32_t v___x_3492_; uint8_t v___x_3493_; 
v___x_3492_ = 36;
v___x_3493_ = lean_uint32_dec_eq(v___x_3487_, v___x_3492_);
if (v___x_3493_ == 0)
{
uint32_t v___x_3494_; uint8_t v___x_3495_; 
v___x_3494_ = 37;
v___x_3495_ = lean_uint32_dec_eq(v___x_3487_, v___x_3494_);
if (v___x_3495_ == 0)
{
uint32_t v___x_3496_; uint8_t v___x_3497_; 
v___x_3496_ = 38;
v___x_3497_ = lean_uint32_dec_eq(v___x_3487_, v___x_3496_);
if (v___x_3497_ == 0)
{
uint32_t v___x_3498_; uint8_t v___x_3499_; 
v___x_3498_ = 39;
v___x_3499_ = lean_uint32_dec_eq(v___x_3487_, v___x_3498_);
if (v___x_3499_ == 0)
{
uint32_t v___x_3500_; uint8_t v___x_3501_; 
v___x_3500_ = 42;
v___x_3501_ = lean_uint32_dec_eq(v___x_3487_, v___x_3500_);
if (v___x_3501_ == 0)
{
uint32_t v___x_3502_; uint8_t v___x_3503_; 
v___x_3502_ = 43;
v___x_3503_ = lean_uint32_dec_eq(v___x_3487_, v___x_3502_);
if (v___x_3503_ == 0)
{
uint32_t v___x_3504_; uint8_t v___x_3505_; 
v___x_3504_ = 45;
v___x_3505_ = lean_uint32_dec_eq(v___x_3487_, v___x_3504_);
if (v___x_3505_ == 0)
{
uint32_t v___x_3506_; uint8_t v___x_3507_; 
v___x_3506_ = 46;
v___x_3507_ = lean_uint32_dec_eq(v___x_3487_, v___x_3506_);
if (v___x_3507_ == 0)
{
uint32_t v___x_3508_; uint8_t v___x_3509_; 
v___x_3508_ = 94;
v___x_3509_ = lean_uint32_dec_eq(v___x_3487_, v___x_3508_);
if (v___x_3509_ == 0)
{
uint32_t v___x_3510_; uint8_t v___x_3511_; 
v___x_3510_ = 95;
v___x_3511_ = lean_uint32_dec_eq(v___x_3487_, v___x_3510_);
if (v___x_3511_ == 0)
{
uint32_t v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = 96;
v___x_3513_ = lean_uint32_dec_eq(v___x_3487_, v___x_3512_);
if (v___x_3513_ == 0)
{
uint32_t v___x_3514_; uint8_t v___x_3515_; 
v___x_3514_ = 124;
v___x_3515_ = lean_uint32_dec_eq(v___x_3487_, v___x_3514_);
if (v___x_3515_ == 0)
{
uint32_t v___x_3516_; uint8_t v___x_3517_; 
v___x_3516_ = 126;
v___x_3517_ = lean_uint32_dec_eq(v___x_3487_, v___x_3516_);
if (v___x_3517_ == 0)
{
uint32_t v___x_3518_; uint8_t v___x_3519_; 
v___x_3518_ = 48;
v___x_3519_ = lean_uint32_dec_le(v___x_3518_, v___x_3487_);
if (v___x_3519_ == 0)
{
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___x_3481_;
v___y_3463_ = v___y_3474_;
v___y_3464_ = v___x_3487_;
v___y_3465_ = v___y_3475_;
v___y_3466_ = v___y_3476_;
v___y_3467_ = v___y_3478_;
goto v___jp_3460_;
}
else
{
uint32_t v___x_3520_; uint8_t v___x_3521_; 
v___x_3520_ = 57;
v___x_3521_ = lean_uint32_dec_le(v___x_3487_, v___x_3520_);
if (v___x_3521_ == 0)
{
v___y_3461_ = v___y_3473_;
v___y_3462_ = v___x_3481_;
v___y_3463_ = v___y_3474_;
v___y_3464_ = v___x_3487_;
v___y_3465_ = v___y_3475_;
v___y_3466_ = v___y_3476_;
v___y_3467_ = v___y_3478_;
goto v___jp_3460_;
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
else
{
lean_dec_ref(v___x_3481_);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3473_);
lean_dec_ref(v_mk_3213_);
v_pos_3216_ = v___y_3474_;
goto v___jp_3215_;
}
}
}
}
v___jp_3522_:
{
uint8_t v___x_3531_; 
v___x_3531_ = lean_nat_dec_le(v___y_3523_, v___y_3527_);
if (v___x_3531_ == 0)
{
v___y_3473_ = v___y_3523_;
v___y_3474_ = v___y_3524_;
v___y_3475_ = v___y_3525_;
v___y_3476_ = v___y_3526_;
v___y_3477_ = v___y_3529_;
v___y_3478_ = v___y_3528_;
v_lower_3479_ = v___y_3530_;
v_upper_3480_ = v___y_3527_;
goto v___jp_3472_;
}
else
{
lean_dec(v___y_3527_);
lean_inc(v___y_3523_);
v___y_3473_ = v___y_3523_;
v___y_3474_ = v___y_3524_;
v___y_3475_ = v___y_3525_;
v___y_3476_ = v___y_3526_;
v___y_3477_ = v___y_3529_;
v___y_3478_ = v___y_3528_;
v_lower_3479_ = v___y_3530_;
v_upper_3480_ = v___y_3523_;
goto v___jp_3472_;
}
}
v___jp_3532_:
{
uint8_t v___x_3540_; 
v___x_3540_ = lean_nat_dec_eq(v___y_3533_, v___y_3536_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; 
lean_dec_ref(v___y_3537_);
lean_inc(v___y_3533_);
lean_inc_ref(v___y_3539_);
v___x_3541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3541_, 0, v___y_3539_);
lean_ctor_set(v___x_3541_, 1, v___y_3533_);
v___x_3542_ = lean_unsigned_to_nat(0u);
v___x_3543_ = lean_byte_array_size(v___y_3539_);
v___x_3544_ = lean_nat_dec_le(v___y_3536_, v___x_3542_);
if (v___x_3544_ == 0)
{
v___y_3523_ = v___y_3533_;
v___y_3524_ = v___x_3541_;
v___y_3525_ = v___y_3534_;
v___y_3526_ = v___y_3535_;
v___y_3527_ = v___x_3543_;
v___y_3528_ = v___y_3539_;
v___y_3529_ = v___y_3538_;
v___y_3530_ = v___y_3536_;
goto v___jp_3522_;
}
else
{
lean_dec(v___y_3536_);
v___y_3523_ = v___y_3533_;
v___y_3524_ = v___x_3541_;
v___y_3525_ = v___y_3534_;
v___y_3526_ = v___y_3535_;
v___y_3527_ = v___x_3543_;
v___y_3528_ = v___y_3539_;
v___y_3529_ = v___y_3538_;
v___y_3530_ = v___x_3542_;
goto v___jp_3522_;
}
}
else
{
lean_object* v___x_3545_; lean_object* v___x_3546_; 
lean_dec_ref(v___y_3539_);
lean_dec(v___y_3536_);
lean_dec(v___y_3533_);
lean_dec_ref(v_mk_3213_);
v___x_3545_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_3546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3546_, 0, v___y_3537_);
lean_ctor_set(v___x_3546_, 1, v___x_3545_);
return v___x_3546_;
}
}
v___jp_3547_:
{
lean_object* v___x_3556_; uint8_t v___x_3557_; 
v___x_3556_ = lean_byte_array_size(v___y_3553_);
v___x_3557_ = lean_nat_dec_le(v___x_3556_, v___y_3555_);
if (v___x_3557_ == 0)
{
lean_dec(v___y_3551_);
v___y_3533_ = v___y_3555_;
v___y_3534_ = v___y_3548_;
v___y_3535_ = v___y_3550_;
v___y_3536_ = v___y_3549_;
v___y_3537_ = v___y_3552_;
v___y_3538_ = v___y_3554_;
v___y_3539_ = v___y_3553_;
goto v___jp_3532_;
}
else
{
uint8_t v___x_3558_; 
v___x_3558_ = lean_nat_dec_lt(v___y_3555_, v___y_3551_);
lean_dec(v___y_3551_);
if (v___x_3558_ == 0)
{
v___y_3533_ = v___y_3555_;
v___y_3534_ = v___y_3548_;
v___y_3535_ = v___y_3550_;
v___y_3536_ = v___y_3549_;
v___y_3537_ = v___y_3552_;
v___y_3538_ = v___y_3554_;
v___y_3539_ = v___y_3553_;
goto v___jp_3532_;
}
else
{
lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
lean_dec_ref(v___y_3552_);
lean_dec(v___y_3549_);
lean_dec_ref(v_mk_3213_);
v___x_3559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3559_, 0, v___y_3553_);
lean_ctor_set(v___x_3559_, 1, v___y_3555_);
v___x_3560_ = lean_box(0);
v___x_3561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3561_, 0, v___x_3559_);
lean_ctor_set(v___x_3561_, 1, v___x_3560_);
return v___x_3561_;
}
}
}
v___jp_3562_:
{
uint8_t v___x_3572_; 
v___x_3572_ = lean_nat_dec_le(v___y_3566_, v___y_3571_);
if (v___x_3572_ == 0)
{
lean_dec(v___y_3571_);
lean_inc(v___y_3566_);
v___y_3548_ = v___y_3564_;
v___y_3549_ = v___y_3566_;
v___y_3550_ = v___y_3565_;
v___y_3551_ = v___y_3567_;
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3570_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___y_3566_;
goto v___jp_3547_;
}
else
{
lean_object* v___x_3573_; uint8_t v___x_3574_; 
v___x_3573_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3574_ = lean_nat_dec_lt(v___y_3571_, v___x_3573_);
if (v___x_3574_ == 0)
{
lean_dec(v___y_3571_);
lean_inc(v___y_3566_);
v___y_3548_ = v___y_3564_;
v___y_3549_ = v___y_3566_;
v___y_3550_ = v___y_3565_;
v___y_3551_ = v___y_3567_;
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3570_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___y_3566_;
goto v___jp_3547_;
}
else
{
size_t v___x_3575_; size_t v___x_3576_; size_t v___x_3577_; lean_object* v___x_3578_; 
v___x_3575_ = lean_usize_of_nat(v___y_3566_);
v___x_3576_ = lean_usize_of_nat(v___y_3571_);
lean_dec(v___y_3571_);
lean_inc_ref(v___y_3563_);
v___x_3577_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___redArg(v___y_3563_, v___y_3570_, v___x_3575_, v___x_3576_);
v___x_3578_ = lean_usize_to_nat(v___x_3577_);
v___y_3548_ = v___y_3564_;
v___y_3549_ = v___y_3566_;
v___y_3550_ = v___y_3565_;
v___y_3551_ = v___y_3567_;
v___y_3552_ = v___y_3568_;
v___y_3553_ = v___y_3570_;
v___y_3554_ = v___y_3569_;
v___y_3555_ = v___x_3578_;
goto v___jp_3547_;
}
}
}
v___jp_3579_:
{
lean_object* v_maxHeaderNameLength_3581_; lean_object* v_maxHeaderValueLength_3582_; lean_object* v_maxSpaceSequence_3583_; lean_object* v_array_3584_; lean_object* v_idx_3585_; lean_object* v___x_3586_; lean_object* v_stop_3587_; lean_object* v___x_3588_; uint8_t v___x_3589_; 
v_maxHeaderNameLength_3581_ = lean_ctor_get(v_limits_3212_, 8);
v_maxHeaderValueLength_3582_ = lean_ctor_get(v_limits_3212_, 9);
v_maxSpaceSequence_3583_ = lean_ctor_get(v_limits_3212_, 10);
v_array_3584_ = lean_ctor_get(v_pos_3580_, 0);
lean_inc_ref(v_array_3584_);
v_idx_3585_ = lean_ctor_get(v_pos_3580_, 1);
lean_inc(v_idx_3585_);
v___x_3586_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseToken___closed__0));
v_stop_3587_ = lean_nat_add(v_idx_3585_, v_maxHeaderNameLength_3581_);
v___x_3588_ = lean_byte_array_size(v_array_3584_);
v___x_3589_ = lean_nat_dec_le(v_stop_3587_, v___x_3588_);
if (v___x_3589_ == 0)
{
v___y_3563_ = v___x_3586_;
v___y_3564_ = v_maxHeaderValueLength_3582_;
v___y_3565_ = v_maxSpaceSequence_3583_;
v___y_3566_ = v_idx_3585_;
v___y_3567_ = v_stop_3587_;
v___y_3568_ = v_pos_3580_;
v___y_3569_ = v_maxHeaderNameLength_3581_;
v___y_3570_ = v_array_3584_;
v___y_3571_ = v___x_3588_;
goto v___jp_3562_;
}
else
{
lean_inc(v_stop_3587_);
v___y_3563_ = v___x_3586_;
v___y_3564_ = v_maxHeaderValueLength_3582_;
v___y_3565_ = v_maxSpaceSequence_3583_;
v___y_3566_ = v_idx_3585_;
v___y_3567_ = v_stop_3587_;
v___y_3568_ = v_pos_3580_;
v___y_3569_ = v_maxHeaderNameLength_3581_;
v___y_3570_ = v_array_3584_;
v___y_3571_ = v_stop_3587_;
goto v___jp_3562_;
}
}
v___jp_3590_:
{
lean_object* v___x_3592_; lean_object* v___x_3593_; 
v___x_3592_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3593_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3592_, v_pos_3591_);
if (lean_ptr_tag(v___x_3593_) == 0)
{
lean_object* v_pos_3594_; lean_object* v___x_3596_; uint8_t v_isShared_3597_; uint8_t v_isSharedCheck_3602_; 
v_pos_3594_ = lean_ctor_get(v___x_3593_, 0);
v_isSharedCheck_3602_ = !lean_is_exclusive(v___x_3593_);
if (v_isSharedCheck_3602_ == 0)
{
lean_object* v_unused_3603_; 
v_unused_3603_ = lean_ctor_get(v___x_3593_, 1);
lean_dec(v_unused_3603_);
v___x_3596_ = v___x_3593_;
v_isShared_3597_ = v_isSharedCheck_3602_;
goto v_resetjp_3595_;
}
else
{
lean_inc(v_pos_3594_);
lean_dec(v___x_3593_);
v___x_3596_ = lean_box(0);
v_isShared_3597_ = v_isSharedCheck_3602_;
goto v_resetjp_3595_;
}
v_resetjp_3595_:
{
lean_object* v___x_3598_; lean_object* v___x_3600_; 
v___x_3598_ = lean_box(0);
if (v_isShared_3597_ == 0)
{
lean_ctor_set(v___x_3596_, 1, v___x_3598_);
v___x_3600_ = v___x_3596_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3601_; 
v_reuseFailAlloc_3601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3601_, 0, v_pos_3594_);
lean_ctor_set(v_reuseFailAlloc_3601_, 1, v___x_3598_);
v___x_3600_ = v_reuseFailAlloc_3601_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
return v___x_3600_;
}
}
}
else
{
lean_object* v_pos_3604_; lean_object* v_err_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3612_; 
v_pos_3604_ = lean_ctor_get(v___x_3593_, 0);
v_err_3605_ = lean_ctor_get(v___x_3593_, 1);
v_isSharedCheck_3612_ = !lean_is_exclusive(v___x_3593_);
if (v_isSharedCheck_3612_ == 0)
{
v___x_3607_ = v___x_3593_;
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_err_3605_);
lean_inc(v_pos_3604_);
lean_dec(v___x_3593_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v___x_3610_; 
if (v_isShared_3608_ == 0)
{
v___x_3610_ = v___x_3607_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v_pos_3604_);
lean_ctor_set(v_reuseFailAlloc_3611_, 1, v_err_3605_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
return v___x_3610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___boxed(lean_object* v_00_u03b2_3622_, lean_object* v_limits_3623_, lean_object* v_mk_3624_, lean_object* v_a_3625_){
_start:
{
lean_object* v_res_3626_; 
v_res_3626_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith(v_00_u03b2_3622_, v_limits_3623_, v_mk_3624_, v_a_3625_);
lean_dec_ref(v_limits_3623_);
return v_res_3626_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(lean_object* v_a_3627_, size_t v_i_3628_, size_t v_stop_3629_){
_start:
{
uint8_t v___x_3634_; 
v___x_3634_ = lean_usize_dec_lt(v_i_3628_, v_stop_3629_);
if (v___x_3634_ == 0)
{
return v_i_3628_;
}
else
{
uint8_t v___x_3635_; uint32_t v___x_3636_; uint32_t v___x_3637_; uint8_t v___x_3638_; 
v___x_3635_ = lean_byte_array_uget(v_a_3627_, v_i_3628_);
v___x_3636_ = lean_uint8_to_uint32(v___x_3635_);
v___x_3637_ = 32;
v___x_3638_ = lean_uint32_dec_eq(v___x_3636_, v___x_3637_);
if (v___x_3638_ == 0)
{
uint32_t v___x_3639_; uint8_t v___x_3640_; 
v___x_3639_ = 9;
v___x_3640_ = lean_uint32_dec_eq(v___x_3636_, v___x_3639_);
if (v___x_3640_ == 0)
{
return v_i_3628_;
}
else
{
goto v___jp_3630_;
}
}
else
{
goto v___jp_3630_;
}
}
v___jp_3630_:
{
size_t v___x_3631_; size_t v___x_3632_; 
v___x_3631_ = ((size_t)1ULL);
v___x_3632_ = lean_usize_add(v_i_3628_, v___x_3631_);
v_i_3628_ = v___x_3632_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg___boxed(lean_object* v_a_3641_, lean_object* v_i_3642_, lean_object* v_stop_3643_){
_start:
{
size_t v_i_boxed_3644_; size_t v_stop_boxed_3645_; size_t v_res_3646_; lean_object* v_r_3647_; 
v_i_boxed_3644_ = lean_unbox_usize(v_i_3642_);
lean_dec(v_i_3642_);
v_stop_boxed_3645_ = lean_unbox_usize(v_stop_3643_);
lean_dec(v_stop_3643_);
v_res_3646_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_3641_, v_i_boxed_3644_, v_stop_boxed_3645_);
lean_dec_ref(v_a_3641_);
v_r_3647_ = lean_box_usize(v_res_3646_);
return v_r_3647_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(lean_object* v_s_3648_, lean_object* v_pos_3649_){
_start:
{
lean_object* v_str_3650_; lean_object* v_startInclusive_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; uint8_t v_decide_3655_; 
v_str_3650_ = lean_ctor_get(v_s_3648_, 0);
v_startInclusive_3651_ = lean_ctor_get(v_s_3648_, 1);
v___x_3652_ = lean_nat_add(v_startInclusive_3651_, v_pos_3649_);
v___x_3653_ = lean_nat_sub(v___x_3652_, v_startInclusive_3651_);
v___x_3654_ = lean_unsigned_to_nat(0u);
v_decide_3655_ = lean_nat_dec_eq(v___x_3653_, v___x_3654_);
if (v_decide_3655_ == 0)
{
lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3663_; uint32_t v___x_3664_; uint32_t v___x_3665_; uint8_t v___x_3666_; 
lean_inc(v_startInclusive_3651_);
lean_inc_ref(v_str_3650_);
v___x_3656_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3656_, 0, v_str_3650_);
lean_ctor_set(v___x_3656_, 1, v_startInclusive_3651_);
lean_ctor_set(v___x_3656_, 2, v___x_3652_);
v___x_3657_ = lean_unsigned_to_nat(1u);
v___x_3658_ = lean_nat_sub(v___x_3653_, v___x_3657_);
lean_dec(v___x_3653_);
v___x_3659_ = l_String_Slice_posLE(v___x_3656_, v___x_3658_);
lean_dec_ref_known(v___x_3656_, 3);
v___x_3663_ = lean_nat_add(v_startInclusive_3651_, v___x_3659_);
v___x_3664_ = lean_string_utf8_get_fast(v_str_3650_, v___x_3663_);
lean_dec(v___x_3663_);
v___x_3665_ = 32;
v___x_3666_ = lean_uint32_dec_eq(v___x_3664_, v___x_3665_);
if (v___x_3666_ == 0)
{
uint32_t v___x_3667_; uint8_t v___x_3668_; 
v___x_3667_ = 9;
v___x_3668_ = lean_uint32_dec_eq(v___x_3664_, v___x_3667_);
if (v___x_3668_ == 0)
{
uint32_t v___x_3669_; uint8_t v___x_3670_; 
v___x_3669_ = 13;
v___x_3670_ = lean_uint32_dec_eq(v___x_3664_, v___x_3669_);
if (v___x_3670_ == 0)
{
uint32_t v___x_3671_; uint8_t v___x_3672_; 
v___x_3671_ = 10;
v___x_3672_ = lean_uint32_dec_eq(v___x_3664_, v___x_3671_);
if (v___x_3672_ == 0)
{
lean_dec(v___x_3659_);
return v_pos_3649_;
}
else
{
goto v___jp_3660_;
}
}
else
{
goto v___jp_3660_;
}
}
else
{
goto v___jp_3660_;
}
}
else
{
goto v___jp_3660_;
}
v___jp_3660_:
{
uint8_t v___x_3661_; 
v___x_3661_ = lean_nat_dec_lt(v___x_3659_, v_pos_3649_);
if (v___x_3661_ == 0)
{
lean_dec(v___x_3659_);
return v_pos_3649_;
}
else
{
lean_dec(v_pos_3649_);
v_pos_3649_ = v___x_3659_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3653_);
lean_dec(v___x_3652_);
return v_pos_3649_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0___boxed(lean_object* v_s_3673_, lean_object* v_pos_3674_){
_start:
{
lean_object* v_res_3675_; 
v_res_3675_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v_s_3673_, v_pos_3674_);
lean_dec_ref(v_s_3673_);
return v_res_3675_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(lean_object* v_a_3676_, size_t v_i_3677_, size_t v_stop_3678_){
_start:
{
uint8_t v___x_3683_; 
v___x_3683_ = lean_usize_dec_lt(v_i_3677_, v_stop_3678_);
if (v___x_3683_ == 0)
{
return v_i_3677_;
}
else
{
uint8_t v___x_3684_; uint32_t v___x_3685_; uint32_t v___x_3693_; uint8_t v___x_3694_; 
v___x_3684_ = lean_byte_array_uget(v_a_3676_, v_i_3677_);
v___x_3685_ = lean_uint8_to_uint32(v___x_3684_);
v___x_3693_ = 33;
v___x_3694_ = lean_uint32_dec_le(v___x_3693_, v___x_3685_);
if (v___x_3694_ == 0)
{
goto v___jp_3686_;
}
else
{
uint32_t v___x_3695_; uint8_t v___x_3696_; 
v___x_3695_ = 126;
v___x_3696_ = lean_uint32_dec_le(v___x_3685_, v___x_3695_);
if (v___x_3696_ == 0)
{
goto v___jp_3686_;
}
else
{
goto v___jp_3679_;
}
}
v___jp_3686_:
{
uint32_t v___x_3687_; uint8_t v___x_3688_; 
v___x_3687_ = 128;
v___x_3688_ = lean_uint32_dec_le(v___x_3687_, v___x_3685_);
if (v___x_3688_ == 0)
{
uint32_t v___x_3689_; uint8_t v___x_3690_; 
v___x_3689_ = 32;
v___x_3690_ = lean_uint32_dec_eq(v___x_3685_, v___x_3689_);
if (v___x_3690_ == 0)
{
uint32_t v___x_3691_; uint8_t v___x_3692_; 
v___x_3691_ = 9;
v___x_3692_ = lean_uint32_dec_eq(v___x_3685_, v___x_3691_);
if (v___x_3692_ == 0)
{
return v_i_3677_;
}
else
{
goto v___jp_3679_;
}
}
else
{
goto v___jp_3679_;
}
}
else
{
goto v___jp_3679_;
}
}
}
v___jp_3679_:
{
size_t v___x_3680_; size_t v___x_3681_; 
v___x_3680_ = ((size_t)1ULL);
v___x_3681_ = lean_usize_add(v_i_3677_, v___x_3680_);
v_i_3677_ = v___x_3681_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg___boxed(lean_object* v_a_3697_, lean_object* v_i_3698_, lean_object* v_stop_3699_){
_start:
{
size_t v_i_boxed_3700_; size_t v_stop_boxed_3701_; size_t v_res_3702_; lean_object* v_r_3703_; 
v_i_boxed_3700_ = lean_unbox_usize(v_i_3698_);
lean_dec(v_i_3698_);
v_stop_boxed_3701_ = lean_unbox_usize(v_stop_3699_);
lean_dec(v_stop_3699_);
v_res_3702_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_3697_, v_i_boxed_3700_, v_stop_boxed_3701_);
lean_dec_ref(v_a_3697_);
v_r_3703_ = lean_box_usize(v_res_3702_);
return v_r_3703_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader(lean_object* v_limits_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v_pos_3708_; lean_object* v_pos_3712_; lean_object* v_pos_3716_; lean_object* v___y_3720_; lean_object* v___y_3721_; lean_object* v_pos_3722_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3818_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v_lower_3836_; lean_object* v_upper_3837_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3847_; lean_object* v___y_3848_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___y_3889_; lean_object* v_array_3890_; lean_object* v_idx_3891_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3915_; lean_object* v___y_3916_; lean_object* v___y_3917_; lean_object* v___y_3924_; lean_object* v___y_3925_; lean_object* v___y_3926_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; lean_object* v___y_3932_; lean_object* v___y_3941_; lean_object* v___y_3942_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v_array_3945_; lean_object* v_idx_3946_; lean_object* v___y_3961_; lean_object* v___y_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; uint32_t v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3973_; lean_object* v___y_3974_; lean_object* v___y_3975_; lean_object* v___y_3976_; uint32_t v___y_3977_; lean_object* v___y_3978_; lean_object* v___y_3979_; lean_object* v___y_3985_; lean_object* v___y_3986_; lean_object* v___y_3987_; lean_object* v___y_3988_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v_lower_3991_; lean_object* v_upper_3992_; lean_object* v___y_4035_; lean_object* v___y_4036_; lean_object* v___y_4037_; lean_object* v___y_4038_; lean_object* v___y_4039_; lean_object* v___y_4040_; lean_object* v___y_4041_; lean_object* v___y_4042_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v___y_4048_; lean_object* v___y_4049_; lean_object* v___y_4050_; lean_object* v___y_4051_; lean_object* v___y_4060_; lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4075_; lean_object* v___y_4076_; lean_object* v___y_4077_; lean_object* v___y_4078_; lean_object* v___y_4079_; lean_object* v___y_4080_; lean_object* v___y_4081_; lean_object* v___y_4082_; lean_object* v_pos_4091_; lean_object* v_pos_4101_; lean_object* v_array_4123_; lean_object* v_idx_4124_; lean_object* v___x_4125_; uint8_t v___x_4126_; 
v_array_4123_ = lean_ctor_get(v_a_3706_, 0);
v_idx_4124_ = lean_ctor_get(v_a_3706_, 1);
v___x_4125_ = lean_byte_array_size(v_array_4123_);
v___x_4126_ = lean_nat_dec_lt(v_idx_4124_, v___x_4125_);
if (v___x_4126_ == 0)
{
v_pos_4091_ = v_a_3706_;
goto v___jp_4090_;
}
else
{
uint8_t v___x_4127_; uint8_t v___x_4128_; uint8_t v___x_4129_; 
v___x_4127_ = lean_byte_array_fget(v_array_4123_, v_idx_4124_);
v___x_4128_ = 13;
v___x_4129_ = lean_uint8_dec_eq(v___x_4127_, v___x_4128_);
if (v___x_4129_ == 0)
{
uint8_t v___x_4130_; uint8_t v___x_4131_; 
v___x_4130_ = 10;
v___x_4131_ = lean_uint8_dec_eq(v___x_4127_, v___x_4130_);
if (v___x_4131_ == 0)
{
v_pos_4091_ = v_a_3706_;
goto v___jp_4090_;
}
else
{
v_pos_4101_ = v_a_3706_;
goto v___jp_4100_;
}
}
else
{
v_pos_4101_ = v_a_3706_;
goto v___jp_4100_;
}
}
v___jp_3707_:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3709_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_3710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3710_, 0, v_pos_3708_);
lean_ctor_set(v___x_3710_, 1, v___x_3709_);
return v___x_3710_;
}
v___jp_3711_:
{
lean_object* v___x_3713_; lean_object* v___x_3714_; 
v___x_3713_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3714_, 0, v_pos_3712_);
lean_ctor_set(v___x_3714_, 1, v___x_3713_);
return v___x_3714_;
}
v___jp_3715_:
{
lean_object* v___x_3717_; lean_object* v___x_3718_; 
v___x_3717_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_3718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3718_, 0, v_pos_3716_);
lean_ctor_set(v___x_3718_, 1, v___x_3717_);
return v___x_3718_;
}
v___jp_3719_:
{
lean_object* v___x_3723_; lean_object* v___x_3724_; 
lean_inc_ref(v___y_3721_);
v___x_3723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3723_, 0, v___y_3721_);
v___x_3724_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_3705_, v___x_3723_, v_pos_3722_);
lean_dec_ref_known(v___x_3723_, 1);
if (lean_ptr_tag(v___x_3724_) == 0)
{
lean_object* v_pos_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v_pos_3725_ = lean_ctor_get(v___x_3724_, 0);
lean_inc(v_pos_3725_);
lean_dec_ref_known(v___x_3724_, 2);
v___x_3726_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_3727_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_3726_, v_pos_3725_);
if (lean_ptr_tag(v___x_3727_) == 0)
{
lean_object* v_pos_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3771_; 
v_pos_3728_ = lean_ctor_get(v___x_3727_, 0);
v_isSharedCheck_3771_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3771_ == 0)
{
lean_object* v_unused_3772_; 
v_unused_3772_ = lean_ctor_get(v___x_3727_, 1);
lean_dec(v_unused_3772_);
v___x_3730_ = v___x_3727_;
v_isShared_3731_ = v_isSharedCheck_3771_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_pos_3728_);
lean_dec(v___x_3727_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3771_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
lean_object* v_byteArray_3732_; lean_object* v_start_3733_; lean_object* v_stop_3734_; lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3770_; 
v_byteArray_3732_ = lean_ctor_get(v___y_3720_, 0);
v_start_3733_ = lean_ctor_get(v___y_3720_, 1);
v_stop_3734_ = lean_ctor_get(v___y_3720_, 2);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___y_3720_);
if (v_isSharedCheck_3770_ == 0)
{
v___x_3736_ = v___y_3720_;
v_isShared_3737_ = v_isSharedCheck_3770_;
goto v_resetjp_3735_;
}
else
{
lean_inc(v_stop_3734_);
lean_inc(v_start_3733_);
lean_inc(v_byteArray_3732_);
lean_dec(v___y_3720_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3770_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v___x_3738_; uint8_t v___x_3739_; 
v___x_3738_ = l_ByteArray_extract(v_byteArray_3732_, v_start_3733_, v_stop_3734_);
lean_dec(v_stop_3734_);
lean_dec(v_start_3733_);
v___x_3739_ = lean_string_validate_utf8(v___x_3738_);
if (v___x_3739_ == 0)
{
lean_object* v___x_3740_; lean_object* v___x_3742_; 
lean_dec_ref(v___x_3738_);
lean_del_object(v___x_3736_);
lean_dec_ref(v_byteArray_3732_);
lean_dec_ref(v___y_3721_);
v___x_3740_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
if (v_isShared_3731_ == 0)
{
lean_ctor_set_tag(v___x_3730_, 1);
lean_ctor_set(v___x_3730_, 1, v___x_3740_);
v___x_3742_ = v___x_3730_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v_pos_3728_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3740_);
v___x_3742_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
return v___x_3742_;
}
}
else
{
lean_object* v_start_3744_; lean_object* v_stop_3745_; lean_object* v___x_3747_; uint8_t v_isShared_3748_; uint8_t v_isSharedCheck_3768_; 
v_start_3744_ = lean_ctor_get(v___y_3721_, 1);
v_stop_3745_ = lean_ctor_get(v___y_3721_, 2);
v_isSharedCheck_3768_ = !lean_is_exclusive(v___y_3721_);
if (v_isSharedCheck_3768_ == 0)
{
lean_object* v_unused_3769_; 
v_unused_3769_ = lean_ctor_get(v___y_3721_, 0);
lean_dec(v_unused_3769_);
v___x_3747_ = v___y_3721_;
v_isShared_3748_ = v_isSharedCheck_3768_;
goto v_resetjp_3746_;
}
else
{
lean_inc(v_stop_3745_);
lean_inc(v_start_3744_);
lean_dec(v___y_3721_);
v___x_3747_ = lean_box(0);
v_isShared_3748_ = v_isSharedCheck_3768_;
goto v_resetjp_3746_;
}
v_resetjp_3746_:
{
lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3756_; 
v___x_3749_ = lean_string_from_utf8_unchecked(v___x_3738_);
v___x_3750_ = l_ByteArray_extract(v_byteArray_3732_, v_start_3744_, v_stop_3745_);
lean_dec(v_stop_3745_);
lean_dec(v_start_3744_);
lean_dec_ref(v_byteArray_3732_);
v___x_3751_ = lean_unsigned_to_nat(0u);
v___x_3752_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_3753_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_3750_, v___x_3751_, v___x_3752_);
lean_dec_ref(v___x_3750_);
v___x_3754_ = lean_string_utf8_byte_size(v___x_3753_);
lean_inc_ref(v___x_3753_);
if (v_isShared_3748_ == 0)
{
lean_ctor_set(v___x_3747_, 2, v___x_3754_);
lean_ctor_set(v___x_3747_, 1, v___x_3751_);
lean_ctor_set(v___x_3747_, 0, v___x_3753_);
v___x_3756_ = v___x_3747_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v___x_3753_);
lean_ctor_set(v_reuseFailAlloc_3767_, 1, v___x_3751_);
lean_ctor_set(v_reuseFailAlloc_3767_, 2, v___x_3754_);
v___x_3756_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
lean_object* v___x_3757_; lean_object* v___x_3759_; 
v___x_3757_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_3756_, v___x_3754_);
lean_dec_ref(v___x_3756_);
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 2, v___x_3757_);
lean_ctor_set(v___x_3736_, 1, v___x_3751_);
lean_ctor_set(v___x_3736_, 0, v___x_3753_);
v___x_3759_ = v___x_3736_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v___x_3753_);
lean_ctor_set(v_reuseFailAlloc_3766_, 1, v___x_3751_);
lean_ctor_set(v_reuseFailAlloc_3766_, 2, v___x_3757_);
v___x_3759_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3764_; 
v___x_3760_ = l_String_Slice_toString(v___x_3759_);
lean_dec_ref(v___x_3759_);
v___x_3761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3761_, 0, v___x_3749_);
lean_ctor_set(v___x_3761_, 1, v___x_3760_);
v___x_3762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
if (v_isShared_3731_ == 0)
{
lean_ctor_set(v___x_3730_, 1, v___x_3762_);
v___x_3764_ = v___x_3730_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_pos_3728_);
lean_ctor_set(v_reuseFailAlloc_3765_, 1, v___x_3762_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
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
lean_object* v_pos_3773_; lean_object* v_err_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3781_; 
lean_dec_ref(v___y_3721_);
lean_dec_ref(v___y_3720_);
v_pos_3773_ = lean_ctor_get(v___x_3727_, 0);
v_err_3774_ = lean_ctor_get(v___x_3727_, 1);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3781_ == 0)
{
v___x_3776_ = v___x_3727_;
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_err_3774_);
lean_inc(v_pos_3773_);
lean_dec(v___x_3727_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v___x_3779_; 
if (v_isShared_3777_ == 0)
{
v___x_3779_ = v___x_3776_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v_pos_3773_);
lean_ctor_set(v_reuseFailAlloc_3780_, 1, v_err_3774_);
v___x_3779_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
return v___x_3779_;
}
}
}
}
else
{
lean_object* v_pos_3782_; lean_object* v_err_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3790_; 
lean_dec_ref(v___y_3721_);
lean_dec_ref(v___y_3720_);
v_pos_3782_ = lean_ctor_get(v___x_3724_, 0);
v_err_3783_ = lean_ctor_get(v___x_3724_, 1);
v_isSharedCheck_3790_ = !lean_is_exclusive(v___x_3724_);
if (v_isSharedCheck_3790_ == 0)
{
v___x_3785_ = v___x_3724_;
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_err_3783_);
lean_inc(v_pos_3782_);
lean_dec(v___x_3724_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3790_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
lean_object* v___x_3788_; 
if (v_isShared_3786_ == 0)
{
v___x_3788_ = v___x_3785_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v_pos_3782_);
lean_ctor_set(v_reuseFailAlloc_3789_, 1, v_err_3783_);
v___x_3788_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
return v___x_3788_;
}
}
}
}
v___jp_3791_:
{
lean_object* v___x_3796_; lean_object* v___x_3797_; uint8_t v___x_3798_; 
lean_inc(v___y_3795_);
lean_inc_ref(v___y_3793_);
v___x_3796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3796_, 0, v___y_3793_);
lean_ctor_set(v___x_3796_, 1, v___y_3795_);
v___x_3797_ = lean_byte_array_size(v___y_3793_);
v___x_3798_ = lean_nat_dec_lt(v___y_3795_, v___x_3797_);
if (v___x_3798_ == 0)
{
lean_dec(v___y_3795_);
lean_dec_ref(v___y_3793_);
v___y_3720_ = v___y_3792_;
v___y_3721_ = v___y_3794_;
v_pos_3722_ = v___x_3796_;
goto v___jp_3719_;
}
else
{
uint8_t v___x_3799_; uint32_t v___x_3800_; uint32_t v___x_3801_; uint8_t v___x_3802_; 
v___x_3799_ = lean_byte_array_fget(v___y_3793_, v___y_3795_);
lean_dec(v___y_3795_);
lean_dec_ref(v___y_3793_);
v___x_3800_ = lean_uint8_to_uint32(v___x_3799_);
v___x_3801_ = 32;
v___x_3802_ = lean_uint32_dec_eq(v___x_3800_, v___x_3801_);
if (v___x_3802_ == 0)
{
uint32_t v___x_3803_; uint8_t v___x_3804_; 
v___x_3803_ = 9;
v___x_3804_ = lean_uint32_dec_eq(v___x_3800_, v___x_3803_);
if (v___x_3804_ == 0)
{
v___y_3720_ = v___y_3792_;
v___y_3721_ = v___y_3794_;
v_pos_3722_ = v___x_3796_;
goto v___jp_3719_;
}
else
{
lean_dec_ref(v___y_3794_);
lean_dec_ref(v___y_3792_);
v_pos_3716_ = v___x_3796_;
goto v___jp_3715_;
}
}
else
{
lean_dec_ref(v___y_3794_);
lean_dec_ref(v___y_3792_);
v_pos_3716_ = v___x_3796_;
goto v___jp_3715_;
}
}
}
v___jp_3805_:
{
lean_object* v___x_3811_; uint8_t v___x_3812_; 
v___x_3811_ = lean_byte_array_size(v___y_3807_);
v___x_3812_ = lean_nat_dec_le(v___x_3811_, v___y_3810_);
if (v___x_3812_ == 0)
{
lean_dec(v___y_3809_);
v___y_3792_ = v___y_3806_;
v___y_3793_ = v___y_3807_;
v___y_3794_ = v___y_3808_;
v___y_3795_ = v___y_3810_;
goto v___jp_3791_;
}
else
{
uint8_t v___x_3813_; 
v___x_3813_ = lean_nat_dec_lt(v___y_3810_, v___y_3809_);
lean_dec(v___y_3809_);
if (v___x_3813_ == 0)
{
v___y_3792_ = v___y_3806_;
v___y_3793_ = v___y_3807_;
v___y_3794_ = v___y_3808_;
v___y_3795_ = v___y_3810_;
goto v___jp_3791_;
}
else
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
lean_dec_ref(v___y_3808_);
lean_dec_ref(v___y_3806_);
v___x_3814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3814_, 0, v___y_3807_);
lean_ctor_set(v___x_3814_, 1, v___y_3810_);
v___x_3815_ = lean_box(0);
v___x_3816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3814_);
lean_ctor_set(v___x_3816_, 1, v___x_3815_);
return v___x_3816_;
}
}
}
v___jp_3817_:
{
uint8_t v___x_3824_; 
v___x_3824_ = lean_nat_dec_le(v___y_3822_, v___y_3823_);
if (v___x_3824_ == 0)
{
lean_dec(v___y_3823_);
v___y_3806_ = v___y_3818_;
v___y_3807_ = v___y_3819_;
v___y_3808_ = v___y_3820_;
v___y_3809_ = v___y_3821_;
v___y_3810_ = v___y_3822_;
goto v___jp_3805_;
}
else
{
lean_object* v___x_3825_; uint8_t v___x_3826_; 
v___x_3825_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3826_ = lean_nat_dec_lt(v___y_3823_, v___x_3825_);
if (v___x_3826_ == 0)
{
lean_dec(v___y_3823_);
v___y_3806_ = v___y_3818_;
v___y_3807_ = v___y_3819_;
v___y_3808_ = v___y_3820_;
v___y_3809_ = v___y_3821_;
v___y_3810_ = v___y_3822_;
goto v___jp_3805_;
}
else
{
size_t v___x_3827_; size_t v___x_3828_; size_t v___x_3829_; lean_object* v___x_3830_; 
v___x_3827_ = lean_usize_of_nat(v___y_3822_);
lean_dec(v___y_3822_);
v___x_3828_ = lean_usize_of_nat(v___y_3823_);
lean_dec(v___y_3823_);
v___x_3829_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3819_, v___x_3827_, v___x_3828_);
v___x_3830_ = lean_usize_to_nat(v___x_3829_);
v___y_3806_ = v___y_3818_;
v___y_3807_ = v___y_3819_;
v___y_3808_ = v___y_3820_;
v___y_3809_ = v___y_3821_;
v___y_3810_ = v___x_3830_;
goto v___jp_3805_;
}
}
}
v___jp_3831_:
{
lean_object* v___x_3838_; lean_object* v_stop_3839_; lean_object* v___x_3840_; uint8_t v___x_3841_; 
lean_inc_ref(v___y_3833_);
v___x_3838_ = l_ByteArray_toByteSlice(v___y_3833_, v_lower_3836_, v_upper_3837_);
v_stop_3839_ = lean_nat_add(v___y_3835_, v___y_3834_);
v___x_3840_ = lean_byte_array_size(v___y_3833_);
v___x_3841_ = lean_nat_dec_le(v_stop_3839_, v___x_3840_);
if (v___x_3841_ == 0)
{
v___y_3818_ = v___y_3832_;
v___y_3819_ = v___y_3833_;
v___y_3820_ = v___x_3838_;
v___y_3821_ = v_stop_3839_;
v___y_3822_ = v___y_3835_;
v___y_3823_ = v___x_3840_;
goto v___jp_3817_;
}
else
{
lean_inc(v_stop_3839_);
v___y_3818_ = v___y_3832_;
v___y_3819_ = v___y_3833_;
v___y_3820_ = v___x_3838_;
v___y_3821_ = v_stop_3839_;
v___y_3822_ = v___y_3835_;
v___y_3823_ = v_stop_3839_;
goto v___jp_3817_;
}
}
v___jp_3842_:
{
uint8_t v___x_3849_; 
v___x_3849_ = lean_nat_dec_le(v___y_3847_, v___y_3846_);
if (v___x_3849_ == 0)
{
v___y_3832_ = v___y_3843_;
v___y_3833_ = v___y_3844_;
v___y_3834_ = v___y_3845_;
v___y_3835_ = v___y_3847_;
v_lower_3836_ = v___y_3848_;
v_upper_3837_ = v___y_3846_;
goto v___jp_3831_;
}
else
{
lean_dec(v___y_3846_);
lean_inc(v___y_3847_);
v___y_3832_ = v___y_3843_;
v___y_3833_ = v___y_3844_;
v___y_3834_ = v___y_3845_;
v___y_3835_ = v___y_3847_;
v_lower_3836_ = v___y_3848_;
v_upper_3837_ = v___y_3847_;
goto v___jp_3831_;
}
}
v___jp_3850_:
{
lean_object* v___x_3856_; lean_object* v___x_3857_; uint8_t v___x_3858_; 
v___x_3856_ = lean_unsigned_to_nat(0u);
v___x_3857_ = lean_byte_array_size(v___y_3852_);
v___x_3858_ = lean_nat_dec_le(v___y_3854_, v___x_3856_);
if (v___x_3858_ == 0)
{
v___y_3843_ = v___y_3851_;
v___y_3844_ = v___y_3852_;
v___y_3845_ = v___y_3853_;
v___y_3846_ = v___x_3857_;
v___y_3847_ = v___y_3855_;
v___y_3848_ = v___y_3854_;
goto v___jp_3842_;
}
else
{
lean_dec(v___y_3854_);
v___y_3843_ = v___y_3851_;
v___y_3844_ = v___y_3852_;
v___y_3845_ = v___y_3853_;
v___y_3846_ = v___x_3857_;
v___y_3847_ = v___y_3855_;
v___y_3848_ = v___x_3856_;
goto v___jp_3842_;
}
}
v___jp_3859_:
{
lean_object* v___x_3866_; uint8_t v___x_3867_; 
v___x_3866_ = lean_byte_array_size(v___y_3861_);
v___x_3867_ = lean_nat_dec_le(v___x_3866_, v___y_3865_);
if (v___x_3867_ == 0)
{
lean_dec(v___y_3863_);
v___y_3851_ = v___y_3860_;
v___y_3852_ = v___y_3861_;
v___y_3853_ = v___y_3862_;
v___y_3854_ = v___y_3864_;
v___y_3855_ = v___y_3865_;
goto v___jp_3850_;
}
else
{
uint8_t v___x_3868_; 
v___x_3868_ = lean_nat_dec_lt(v___y_3865_, v___y_3863_);
lean_dec(v___y_3863_);
if (v___x_3868_ == 0)
{
v___y_3851_ = v___y_3860_;
v___y_3852_ = v___y_3861_;
v___y_3853_ = v___y_3862_;
v___y_3854_ = v___y_3864_;
v___y_3855_ = v___y_3865_;
goto v___jp_3850_;
}
else
{
lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; 
lean_dec(v___y_3864_);
lean_dec_ref(v___y_3860_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v___y_3861_);
lean_ctor_set(v___x_3869_, 1, v___y_3865_);
v___x_3870_ = lean_box(0);
v___x_3871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3869_);
lean_ctor_set(v___x_3871_, 1, v___x_3870_);
return v___x_3871_;
}
}
}
v___jp_3872_:
{
uint8_t v___x_3879_; 
v___x_3879_ = lean_nat_dec_le(v___y_3877_, v___y_3878_);
if (v___x_3879_ == 0)
{
lean_dec(v___y_3878_);
lean_inc(v___y_3877_);
v___y_3860_ = v___y_3873_;
v___y_3861_ = v___y_3874_;
v___y_3862_ = v___y_3875_;
v___y_3863_ = v___y_3876_;
v___y_3864_ = v___y_3877_;
v___y_3865_ = v___y_3877_;
goto v___jp_3859_;
}
else
{
lean_object* v___x_3880_; uint8_t v___x_3881_; 
v___x_3880_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3881_ = lean_nat_dec_lt(v___y_3878_, v___x_3880_);
if (v___x_3881_ == 0)
{
lean_dec(v___y_3878_);
lean_inc(v___y_3877_);
v___y_3860_ = v___y_3873_;
v___y_3861_ = v___y_3874_;
v___y_3862_ = v___y_3875_;
v___y_3863_ = v___y_3876_;
v___y_3864_ = v___y_3877_;
v___y_3865_ = v___y_3877_;
goto v___jp_3859_;
}
else
{
size_t v___x_3882_; size_t v___x_3883_; size_t v___x_3884_; lean_object* v___x_3885_; 
v___x_3882_ = lean_usize_of_nat(v___y_3877_);
v___x_3883_ = lean_usize_of_nat(v___y_3878_);
lean_dec(v___y_3878_);
v___x_3884_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_3874_, v___x_3882_, v___x_3883_);
v___x_3885_ = lean_usize_to_nat(v___x_3884_);
v___y_3860_ = v___y_3873_;
v___y_3861_ = v___y_3874_;
v___y_3862_ = v___y_3875_;
v___y_3863_ = v___y_3876_;
v___y_3864_ = v___y_3877_;
v___y_3865_ = v___x_3885_;
goto v___jp_3859_;
}
}
}
v___jp_3886_:
{
lean_object* v_stop_3892_; lean_object* v___x_3893_; uint8_t v___x_3894_; 
v_stop_3892_ = lean_nat_add(v_idx_3891_, v___y_3889_);
v___x_3893_ = lean_byte_array_size(v_array_3890_);
v___x_3894_ = lean_nat_dec_le(v_stop_3892_, v___x_3893_);
if (v___x_3894_ == 0)
{
v___y_3873_ = v___y_3887_;
v___y_3874_ = v_array_3890_;
v___y_3875_ = v___y_3888_;
v___y_3876_ = v_stop_3892_;
v___y_3877_ = v_idx_3891_;
v___y_3878_ = v___x_3893_;
goto v___jp_3872_;
}
else
{
lean_inc(v_stop_3892_);
v___y_3873_ = v___y_3887_;
v___y_3874_ = v_array_3890_;
v___y_3875_ = v___y_3888_;
v___y_3876_ = v_stop_3892_;
v___y_3877_ = v_idx_3891_;
v___y_3878_ = v_stop_3892_;
goto v___jp_3872_;
}
}
v___jp_3895_:
{
uint8_t v___x_3902_; 
v___x_3902_ = lean_nat_dec_lt(v___y_3898_, v___y_3900_);
lean_dec(v___y_3900_);
if (v___x_3902_ == 0)
{
v___y_3887_ = v___y_3896_;
v___y_3888_ = v___y_3897_;
v___y_3889_ = v___y_3901_;
v_array_3890_ = v___y_3899_;
v_idx_3891_ = v___y_3898_;
goto v___jp_3886_;
}
else
{
lean_object* v___x_3903_; uint8_t v___x_3904_; uint32_t v___x_3905_; uint32_t v___x_3906_; uint8_t v___x_3907_; 
lean_inc(v___y_3898_);
lean_inc_ref(v___y_3899_);
v___x_3903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3903_, 0, v___y_3899_);
lean_ctor_set(v___x_3903_, 1, v___y_3898_);
v___x_3904_ = lean_byte_array_fget(v___y_3899_, v___y_3898_);
v___x_3905_ = lean_uint8_to_uint32(v___x_3904_);
v___x_3906_ = 32;
v___x_3907_ = lean_uint32_dec_eq(v___x_3905_, v___x_3906_);
if (v___x_3907_ == 0)
{
uint32_t v___x_3908_; uint8_t v___x_3909_; 
v___x_3908_ = 9;
v___x_3909_ = lean_uint32_dec_eq(v___x_3905_, v___x_3908_);
if (v___x_3909_ == 0)
{
lean_dec_ref_known(v___x_3903_, 2);
v___y_3887_ = v___y_3896_;
v___y_3888_ = v___y_3897_;
v___y_3889_ = v___y_3901_;
v_array_3890_ = v___y_3899_;
v_idx_3891_ = v___y_3898_;
goto v___jp_3886_;
}
else
{
lean_dec_ref(v___y_3899_);
lean_dec(v___y_3898_);
lean_dec_ref(v___y_3896_);
v_pos_3712_ = v___x_3903_;
goto v___jp_3711_;
}
}
else
{
lean_dec_ref(v___y_3899_);
lean_dec(v___y_3898_);
lean_dec_ref(v___y_3896_);
v_pos_3712_ = v___x_3903_;
goto v___jp_3711_;
}
}
}
v___jp_3910_:
{
uint8_t v___x_3918_; 
v___x_3918_ = lean_nat_dec_le(v___y_3914_, v___y_3917_);
if (v___x_3918_ == 0)
{
lean_dec(v___y_3915_);
v___y_3896_ = v___y_3911_;
v___y_3897_ = v___y_3912_;
v___y_3898_ = v___y_3917_;
v___y_3899_ = v___y_3913_;
v___y_3900_ = v___y_3914_;
v___y_3901_ = v___y_3916_;
goto v___jp_3895_;
}
else
{
uint8_t v___x_3919_; 
v___x_3919_ = lean_nat_dec_lt(v___y_3917_, v___y_3915_);
lean_dec(v___y_3915_);
if (v___x_3919_ == 0)
{
v___y_3896_ = v___y_3911_;
v___y_3897_ = v___y_3912_;
v___y_3898_ = v___y_3917_;
v___y_3899_ = v___y_3913_;
v___y_3900_ = v___y_3914_;
v___y_3901_ = v___y_3916_;
goto v___jp_3895_;
}
else
{
lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; 
lean_dec(v___y_3914_);
lean_dec_ref(v___y_3911_);
v___x_3920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___y_3913_);
lean_ctor_set(v___x_3920_, 1, v___y_3917_);
v___x_3921_ = lean_box(0);
v___x_3922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3920_);
lean_ctor_set(v___x_3922_, 1, v___x_3921_);
return v___x_3922_;
}
}
}
v___jp_3923_:
{
uint8_t v___x_3933_; 
v___x_3933_ = lean_nat_dec_lt(v___y_3925_, v___y_3932_);
lean_dec(v___y_3925_);
if (v___x_3933_ == 0)
{
lean_dec(v___y_3932_);
v___y_3911_ = v___y_3926_;
v___y_3912_ = v___y_3927_;
v___y_3913_ = v___y_3928_;
v___y_3914_ = v___y_3929_;
v___y_3915_ = v___y_3931_;
v___y_3916_ = v___y_3930_;
v___y_3917_ = v___y_3924_;
goto v___jp_3910_;
}
else
{
lean_object* v___x_3934_; uint8_t v___x_3935_; 
v___x_3934_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_3935_ = lean_nat_dec_lt(v___y_3932_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_dec(v___y_3932_);
v___y_3911_ = v___y_3926_;
v___y_3912_ = v___y_3927_;
v___y_3913_ = v___y_3928_;
v___y_3914_ = v___y_3929_;
v___y_3915_ = v___y_3931_;
v___y_3916_ = v___y_3930_;
v___y_3917_ = v___y_3924_;
goto v___jp_3910_;
}
else
{
size_t v___x_3936_; size_t v___x_3937_; size_t v___x_3938_; lean_object* v___x_3939_; 
v___x_3936_ = lean_usize_of_nat(v___y_3924_);
lean_dec(v___y_3924_);
v___x_3937_ = lean_usize_of_nat(v___y_3932_);
lean_dec(v___y_3932_);
v___x_3938_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_3928_, v___x_3936_, v___x_3937_);
v___x_3939_ = lean_usize_to_nat(v___x_3938_);
v___y_3911_ = v___y_3926_;
v___y_3912_ = v___y_3927_;
v___y_3913_ = v___y_3928_;
v___y_3914_ = v___y_3929_;
v___y_3915_ = v___y_3931_;
v___y_3916_ = v___y_3930_;
v___y_3917_ = v___x_3939_;
goto v___jp_3910_;
}
}
}
v___jp_3940_:
{
lean_object* v___x_3947_; uint8_t v___x_3948_; 
v___x_3947_ = lean_byte_array_size(v_array_3945_);
v___x_3948_ = lean_nat_dec_lt(v_idx_3946_, v___x_3947_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; lean_object* v___x_3950_; 
lean_dec(v_idx_3946_);
lean_dec_ref(v_array_3945_);
lean_dec_ref(v___y_3941_);
v___x_3949_ = lean_box(0);
v___x_3950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3950_, 0, v___y_3944_);
lean_ctor_set(v___x_3950_, 1, v___x_3949_);
return v___x_3950_;
}
else
{
uint8_t v___x_3951_; uint8_t v_got_3952_; uint8_t v___x_3953_; 
v___x_3951_ = 58;
v_got_3952_ = lean_byte_array_fget(v_array_3945_, v_idx_3946_);
v___x_3953_ = lean_uint8_dec_eq(v_got_3952_, v___x_3951_);
if (v___x_3953_ == 0)
{
lean_object* v___x_3954_; lean_object* v___x_3955_; 
lean_dec(v_idx_3946_);
lean_dec_ref(v_array_3945_);
lean_dec_ref(v___y_3941_);
v___x_3954_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_3955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3955_, 0, v___y_3944_);
lean_ctor_set(v___x_3955_, 1, v___x_3954_);
return v___x_3955_;
}
else
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v_stop_3958_; uint8_t v___x_3959_; 
lean_dec_ref(v___y_3944_);
v___x_3956_ = lean_unsigned_to_nat(1u);
v___x_3957_ = lean_nat_add(v_idx_3946_, v___x_3956_);
v_stop_3958_ = lean_nat_add(v___x_3957_, v___y_3942_);
v___x_3959_ = lean_nat_dec_le(v_stop_3958_, v___x_3947_);
if (v___x_3959_ == 0)
{
v___y_3924_ = v___x_3957_;
v___y_3925_ = v_idx_3946_;
v___y_3926_ = v___y_3941_;
v___y_3927_ = v___y_3942_;
v___y_3928_ = v_array_3945_;
v___y_3929_ = v___x_3947_;
v___y_3930_ = v___y_3943_;
v___y_3931_ = v_stop_3958_;
v___y_3932_ = v___x_3947_;
goto v___jp_3923_;
}
else
{
lean_inc(v_stop_3958_);
v___y_3924_ = v___x_3957_;
v___y_3925_ = v_idx_3946_;
v___y_3926_ = v___y_3941_;
v___y_3927_ = v___y_3942_;
v___y_3928_ = v_array_3945_;
v___y_3929_ = v___x_3947_;
v___y_3930_ = v___y_3943_;
v___y_3931_ = v_stop_3958_;
v___y_3932_ = v_stop_3958_;
goto v___jp_3923_;
}
}
}
}
v___jp_3960_:
{
uint32_t v___x_3968_; uint8_t v___x_3969_; 
v___x_3968_ = 97;
v___x_3969_ = lean_uint32_dec_le(v___x_3968_, v___y_3965_);
if (v___x_3969_ == 0)
{
v___y_3941_ = v___y_3961_;
v___y_3942_ = v___y_3963_;
v___y_3943_ = v___y_3966_;
v___y_3944_ = v___y_3962_;
v_array_3945_ = v___y_3967_;
v_idx_3946_ = v___y_3964_;
goto v___jp_3940_;
}
else
{
uint32_t v___x_3970_; uint8_t v___x_3971_; 
v___x_3970_ = 122;
v___x_3971_ = lean_uint32_dec_le(v___y_3965_, v___x_3970_);
if (v___x_3971_ == 0)
{
v___y_3941_ = v___y_3961_;
v___y_3942_ = v___y_3963_;
v___y_3943_ = v___y_3966_;
v___y_3944_ = v___y_3962_;
v_array_3945_ = v___y_3967_;
v_idx_3946_ = v___y_3964_;
goto v___jp_3940_;
}
else
{
lean_dec_ref(v___y_3967_);
lean_dec(v___y_3964_);
lean_dec_ref(v___y_3961_);
v_pos_3708_ = v___y_3962_;
goto v___jp_3707_;
}
}
}
v___jp_3972_:
{
uint32_t v___x_3980_; uint8_t v___x_3981_; 
v___x_3980_ = 65;
v___x_3981_ = lean_uint32_dec_le(v___x_3980_, v___y_3977_);
if (v___x_3981_ == 0)
{
v___y_3961_ = v___y_3974_;
v___y_3962_ = v___y_3973_;
v___y_3963_ = v___y_3976_;
v___y_3964_ = v___y_3975_;
v___y_3965_ = v___y_3977_;
v___y_3966_ = v___y_3978_;
v___y_3967_ = v___y_3979_;
goto v___jp_3960_;
}
else
{
uint32_t v___x_3982_; uint8_t v___x_3983_; 
v___x_3982_ = 90;
v___x_3983_ = lean_uint32_dec_le(v___y_3977_, v___x_3982_);
if (v___x_3983_ == 0)
{
v___y_3961_ = v___y_3974_;
v___y_3962_ = v___y_3973_;
v___y_3963_ = v___y_3976_;
v___y_3964_ = v___y_3975_;
v___y_3965_ = v___y_3977_;
v___y_3966_ = v___y_3978_;
v___y_3967_ = v___y_3979_;
goto v___jp_3960_;
}
else
{
lean_dec_ref(v___y_3979_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
v_pos_3708_ = v___y_3973_;
goto v___jp_3707_;
}
}
}
v___jp_3984_:
{
lean_object* v___x_3993_; lean_object* v___x_3994_; uint8_t v___x_3995_; 
lean_inc_ref(v___y_3990_);
v___x_3993_ = l_ByteArray_toByteSlice(v___y_3990_, v_lower_3991_, v_upper_3992_);
v___x_3994_ = l_ByteSlice_size(v___x_3993_);
v___x_3995_ = lean_nat_dec_eq(v___x_3994_, v___y_3988_);
lean_dec(v___x_3994_);
if (v___x_3995_ == 0)
{
v___y_3941_ = v___x_3993_;
v___y_3942_ = v___y_3987_;
v___y_3943_ = v___y_3989_;
v___y_3944_ = v___y_3985_;
v_array_3945_ = v___y_3990_;
v_idx_3946_ = v___y_3986_;
goto v___jp_3940_;
}
else
{
lean_object* v___x_3996_; uint8_t v___x_3997_; 
v___x_3996_ = lean_byte_array_size(v___y_3990_);
v___x_3997_ = lean_nat_dec_lt(v___y_3986_, v___x_3996_);
if (v___x_3997_ == 0)
{
v___y_3941_ = v___x_3993_;
v___y_3942_ = v___y_3987_;
v___y_3943_ = v___y_3989_;
v___y_3944_ = v___y_3985_;
v_array_3945_ = v___y_3990_;
v_idx_3946_ = v___y_3986_;
goto v___jp_3940_;
}
else
{
uint8_t v___x_3998_; uint32_t v___x_3999_; uint32_t v___x_4000_; uint8_t v___x_4001_; 
v___x_3998_ = lean_byte_array_fget(v___y_3990_, v___y_3986_);
v___x_3999_ = lean_uint8_to_uint32(v___x_3998_);
v___x_4000_ = 33;
v___x_4001_ = lean_uint32_dec_eq(v___x_3999_, v___x_4000_);
if (v___x_4001_ == 0)
{
uint32_t v___x_4002_; uint8_t v___x_4003_; 
v___x_4002_ = 35;
v___x_4003_ = lean_uint32_dec_eq(v___x_3999_, v___x_4002_);
if (v___x_4003_ == 0)
{
uint32_t v___x_4004_; uint8_t v___x_4005_; 
v___x_4004_ = 36;
v___x_4005_ = lean_uint32_dec_eq(v___x_3999_, v___x_4004_);
if (v___x_4005_ == 0)
{
uint32_t v___x_4006_; uint8_t v___x_4007_; 
v___x_4006_ = 37;
v___x_4007_ = lean_uint32_dec_eq(v___x_3999_, v___x_4006_);
if (v___x_4007_ == 0)
{
uint32_t v___x_4008_; uint8_t v___x_4009_; 
v___x_4008_ = 38;
v___x_4009_ = lean_uint32_dec_eq(v___x_3999_, v___x_4008_);
if (v___x_4009_ == 0)
{
uint32_t v___x_4010_; uint8_t v___x_4011_; 
v___x_4010_ = 39;
v___x_4011_ = lean_uint32_dec_eq(v___x_3999_, v___x_4010_);
if (v___x_4011_ == 0)
{
uint32_t v___x_4012_; uint8_t v___x_4013_; 
v___x_4012_ = 42;
v___x_4013_ = lean_uint32_dec_eq(v___x_3999_, v___x_4012_);
if (v___x_4013_ == 0)
{
uint32_t v___x_4014_; uint8_t v___x_4015_; 
v___x_4014_ = 43;
v___x_4015_ = lean_uint32_dec_eq(v___x_3999_, v___x_4014_);
if (v___x_4015_ == 0)
{
uint32_t v___x_4016_; uint8_t v___x_4017_; 
v___x_4016_ = 45;
v___x_4017_ = lean_uint32_dec_eq(v___x_3999_, v___x_4016_);
if (v___x_4017_ == 0)
{
uint32_t v___x_4018_; uint8_t v___x_4019_; 
v___x_4018_ = 46;
v___x_4019_ = lean_uint32_dec_eq(v___x_3999_, v___x_4018_);
if (v___x_4019_ == 0)
{
uint32_t v___x_4020_; uint8_t v___x_4021_; 
v___x_4020_ = 94;
v___x_4021_ = lean_uint32_dec_eq(v___x_3999_, v___x_4020_);
if (v___x_4021_ == 0)
{
uint32_t v___x_4022_; uint8_t v___x_4023_; 
v___x_4022_ = 95;
v___x_4023_ = lean_uint32_dec_eq(v___x_3999_, v___x_4022_);
if (v___x_4023_ == 0)
{
uint32_t v___x_4024_; uint8_t v___x_4025_; 
v___x_4024_ = 96;
v___x_4025_ = lean_uint32_dec_eq(v___x_3999_, v___x_4024_);
if (v___x_4025_ == 0)
{
uint32_t v___x_4026_; uint8_t v___x_4027_; 
v___x_4026_ = 124;
v___x_4027_ = lean_uint32_dec_eq(v___x_3999_, v___x_4026_);
if (v___x_4027_ == 0)
{
uint32_t v___x_4028_; uint8_t v___x_4029_; 
v___x_4028_ = 126;
v___x_4029_ = lean_uint32_dec_eq(v___x_3999_, v___x_4028_);
if (v___x_4029_ == 0)
{
uint32_t v___x_4030_; uint8_t v___x_4031_; 
v___x_4030_ = 48;
v___x_4031_ = lean_uint32_dec_le(v___x_4030_, v___x_3999_);
if (v___x_4031_ == 0)
{
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___x_3993_;
v___y_3975_ = v___y_3986_;
v___y_3976_ = v___y_3987_;
v___y_3977_ = v___x_3999_;
v___y_3978_ = v___y_3989_;
v___y_3979_ = v___y_3990_;
goto v___jp_3972_;
}
else
{
uint32_t v___x_4032_; uint8_t v___x_4033_; 
v___x_4032_ = 57;
v___x_4033_ = lean_uint32_dec_le(v___x_3999_, v___x_4032_);
if (v___x_4033_ == 0)
{
v___y_3973_ = v___y_3985_;
v___y_3974_ = v___x_3993_;
v___y_3975_ = v___y_3986_;
v___y_3976_ = v___y_3987_;
v___y_3977_ = v___x_3999_;
v___y_3978_ = v___y_3989_;
v___y_3979_ = v___y_3990_;
goto v___jp_3972_;
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
else
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___y_3990_);
lean_dec(v___y_3986_);
v_pos_3708_ = v___y_3985_;
goto v___jp_3707_;
}
}
}
}
v___jp_4034_:
{
uint8_t v___x_4043_; 
v___x_4043_ = lean_nat_dec_le(v___y_4038_, v___y_4035_);
if (v___x_4043_ == 0)
{
v___y_3985_ = v___y_4036_;
v___y_3986_ = v___y_4038_;
v___y_3987_ = v___y_4037_;
v___y_3988_ = v___y_4039_;
v___y_3989_ = v___y_4040_;
v___y_3990_ = v___y_4041_;
v_lower_3991_ = v___y_4042_;
v_upper_3992_ = v___y_4035_;
goto v___jp_3984_;
}
else
{
lean_dec(v___y_4035_);
lean_inc(v___y_4038_);
v___y_3985_ = v___y_4036_;
v___y_3986_ = v___y_4038_;
v___y_3987_ = v___y_4037_;
v___y_3988_ = v___y_4039_;
v___y_3989_ = v___y_4040_;
v___y_3990_ = v___y_4041_;
v_lower_3991_ = v___y_4042_;
v_upper_3992_ = v___y_4038_;
goto v___jp_3984_;
}
}
v___jp_4044_:
{
uint8_t v___x_4052_; 
v___x_4052_ = lean_nat_dec_eq(v___y_4046_, v___y_4051_);
if (v___x_4052_ == 0)
{
lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; uint8_t v___x_4056_; 
lean_dec_ref(v___y_4047_);
lean_inc(v___y_4046_);
lean_inc_ref(v___y_4050_);
v___x_4053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4053_, 0, v___y_4050_);
lean_ctor_set(v___x_4053_, 1, v___y_4046_);
v___x_4054_ = lean_unsigned_to_nat(0u);
v___x_4055_ = lean_byte_array_size(v___y_4050_);
v___x_4056_ = lean_nat_dec_le(v___y_4051_, v___x_4054_);
if (v___x_4056_ == 0)
{
v___y_4035_ = v___x_4055_;
v___y_4036_ = v___x_4053_;
v___y_4037_ = v___y_4045_;
v___y_4038_ = v___y_4046_;
v___y_4039_ = v___y_4048_;
v___y_4040_ = v___y_4049_;
v___y_4041_ = v___y_4050_;
v___y_4042_ = v___y_4051_;
goto v___jp_4034_;
}
else
{
lean_dec(v___y_4051_);
v___y_4035_ = v___x_4055_;
v___y_4036_ = v___x_4053_;
v___y_4037_ = v___y_4045_;
v___y_4038_ = v___y_4046_;
v___y_4039_ = v___y_4048_;
v___y_4040_ = v___y_4049_;
v___y_4041_ = v___y_4050_;
v___y_4042_ = v___x_4054_;
goto v___jp_4034_;
}
}
else
{
lean_object* v___x_4057_; lean_object* v___x_4058_; 
lean_dec(v___y_4051_);
lean_dec_ref(v___y_4050_);
lean_dec(v___y_4046_);
v___x_4057_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4058_, 0, v___y_4047_);
lean_ctor_set(v___x_4058_, 1, v___x_4057_);
return v___x_4058_;
}
}
v___jp_4059_:
{
lean_object* v___x_4068_; uint8_t v___x_4069_; 
v___x_4068_ = lean_byte_array_size(v___y_4065_);
v___x_4069_ = lean_nat_dec_le(v___x_4068_, v___y_4067_);
if (v___x_4069_ == 0)
{
lean_dec(v___y_4063_);
v___y_4045_ = v___y_4060_;
v___y_4046_ = v___y_4067_;
v___y_4047_ = v___y_4061_;
v___y_4048_ = v___y_4062_;
v___y_4049_ = v___y_4064_;
v___y_4050_ = v___y_4065_;
v___y_4051_ = v___y_4066_;
goto v___jp_4044_;
}
else
{
uint8_t v___x_4070_; 
v___x_4070_ = lean_nat_dec_lt(v___y_4067_, v___y_4063_);
lean_dec(v___y_4063_);
if (v___x_4070_ == 0)
{
v___y_4045_ = v___y_4060_;
v___y_4046_ = v___y_4067_;
v___y_4047_ = v___y_4061_;
v___y_4048_ = v___y_4062_;
v___y_4049_ = v___y_4064_;
v___y_4050_ = v___y_4065_;
v___y_4051_ = v___y_4066_;
goto v___jp_4044_;
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
lean_dec(v___y_4066_);
lean_dec_ref(v___y_4061_);
v___x_4071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4071_, 0, v___y_4065_);
lean_ctor_set(v___x_4071_, 1, v___y_4067_);
v___x_4072_ = lean_box(0);
v___x_4073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4071_);
lean_ctor_set(v___x_4073_, 1, v___x_4072_);
return v___x_4073_;
}
}
}
v___jp_4074_:
{
uint8_t v___x_4083_; 
v___x_4083_ = lean_nat_dec_le(v___y_4081_, v___y_4082_);
if (v___x_4083_ == 0)
{
lean_dec(v___y_4082_);
lean_inc(v___y_4081_);
v___y_4060_ = v___y_4075_;
v___y_4061_ = v___y_4076_;
v___y_4062_ = v___y_4077_;
v___y_4063_ = v___y_4078_;
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___y_4081_;
goto v___jp_4059_;
}
else
{
lean_object* v___x_4084_; uint8_t v___x_4085_; 
v___x_4084_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4085_ = lean_nat_dec_lt(v___y_4082_, v___x_4084_);
if (v___x_4085_ == 0)
{
lean_dec(v___y_4082_);
lean_inc(v___y_4081_);
v___y_4060_ = v___y_4075_;
v___y_4061_ = v___y_4076_;
v___y_4062_ = v___y_4077_;
v___y_4063_ = v___y_4078_;
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___y_4081_;
goto v___jp_4059_;
}
else
{
size_t v___x_4086_; size_t v___x_4087_; size_t v___x_4088_; lean_object* v___x_4089_; 
v___x_4086_ = lean_usize_of_nat(v___y_4081_);
v___x_4087_ = lean_usize_of_nat(v___y_4082_);
lean_dec(v___y_4082_);
v___x_4088_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4080_, v___x_4086_, v___x_4087_);
v___x_4089_ = lean_usize_to_nat(v___x_4088_);
v___y_4060_ = v___y_4075_;
v___y_4061_ = v___y_4076_;
v___y_4062_ = v___y_4077_;
v___y_4063_ = v___y_4078_;
v___y_4064_ = v___y_4079_;
v___y_4065_ = v___y_4080_;
v___y_4066_ = v___y_4081_;
v___y_4067_ = v___x_4089_;
goto v___jp_4059_;
}
}
}
v___jp_4090_:
{
lean_object* v_maxHeaderNameLength_4092_; lean_object* v_maxHeaderValueLength_4093_; lean_object* v_maxSpaceSequence_4094_; lean_object* v_array_4095_; lean_object* v_idx_4096_; lean_object* v_stop_4097_; lean_object* v___x_4098_; uint8_t v___x_4099_; 
v_maxHeaderNameLength_4092_ = lean_ctor_get(v_limits_3705_, 8);
v_maxHeaderValueLength_4093_ = lean_ctor_get(v_limits_3705_, 9);
v_maxSpaceSequence_4094_ = lean_ctor_get(v_limits_3705_, 10);
v_array_4095_ = lean_ctor_get(v_pos_4091_, 0);
lean_inc_ref(v_array_4095_);
v_idx_4096_ = lean_ctor_get(v_pos_4091_, 1);
lean_inc(v_idx_4096_);
v_stop_4097_ = lean_nat_add(v_idx_4096_, v_maxHeaderNameLength_4092_);
v___x_4098_ = lean_byte_array_size(v_array_4095_);
v___x_4099_ = lean_nat_dec_le(v_stop_4097_, v___x_4098_);
if (v___x_4099_ == 0)
{
v___y_4075_ = v_maxSpaceSequence_4094_;
v___y_4076_ = v_pos_4091_;
v___y_4077_ = v_maxHeaderNameLength_4092_;
v___y_4078_ = v_stop_4097_;
v___y_4079_ = v_maxHeaderValueLength_4093_;
v___y_4080_ = v_array_4095_;
v___y_4081_ = v_idx_4096_;
v___y_4082_ = v___x_4098_;
goto v___jp_4074_;
}
else
{
lean_inc(v_stop_4097_);
v___y_4075_ = v_maxSpaceSequence_4094_;
v___y_4076_ = v_pos_4091_;
v___y_4077_ = v_maxHeaderNameLength_4092_;
v___y_4078_ = v_stop_4097_;
v___y_4079_ = v_maxHeaderValueLength_4093_;
v___y_4080_ = v_array_4095_;
v___y_4081_ = v_idx_4096_;
v___y_4082_ = v_stop_4097_;
goto v___jp_4074_;
}
}
v___jp_4100_:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; 
v___x_4102_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4103_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4102_, v_pos_4101_);
if (lean_ptr_tag(v___x_4103_) == 0)
{
lean_object* v_pos_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4112_; 
v_pos_4104_ = lean_ctor_get(v___x_4103_, 0);
v_isSharedCheck_4112_ = !lean_is_exclusive(v___x_4103_);
if (v_isSharedCheck_4112_ == 0)
{
lean_object* v_unused_4113_; 
v_unused_4113_ = lean_ctor_get(v___x_4103_, 1);
lean_dec(v_unused_4113_);
v___x_4106_ = v___x_4103_;
v_isShared_4107_ = v_isSharedCheck_4112_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_pos_4104_);
lean_dec(v___x_4103_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4112_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4108_; lean_object* v___x_4110_; 
v___x_4108_ = lean_box(0);
if (v_isShared_4107_ == 0)
{
lean_ctor_set(v___x_4106_, 1, v___x_4108_);
v___x_4110_ = v___x_4106_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v_pos_4104_);
lean_ctor_set(v_reuseFailAlloc_4111_, 1, v___x_4108_);
v___x_4110_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
return v___x_4110_;
}
}
}
else
{
lean_object* v_pos_4114_; lean_object* v_err_4115_; lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4122_; 
v_pos_4114_ = lean_ctor_get(v___x_4103_, 0);
v_err_4115_ = lean_ctor_get(v___x_4103_, 1);
v_isSharedCheck_4122_ = !lean_is_exclusive(v___x_4103_);
if (v_isSharedCheck_4122_ == 0)
{
v___x_4117_ = v___x_4103_;
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
else
{
lean_inc(v_err_4115_);
lean_inc(v_pos_4114_);
lean_dec(v___x_4103_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4122_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v___x_4120_; 
if (v_isShared_4118_ == 0)
{
v___x_4120_ = v___x_4117_;
goto v_reusejp_4119_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v_pos_4114_);
lean_ctor_set(v_reuseFailAlloc_4121_, 1, v_err_4115_);
v___x_4120_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4119_;
}
v_reusejp_4119_:
{
return v___x_4120_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseSingleHeader___boxed(lean_object* v_limits_4132_, lean_object* v_a_4133_){
_start:
{
lean_object* v_res_4134_; 
v_res_4134_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_4132_, v_a_4133_);
lean_dec_ref(v_limits_4132_);
return v_res_4134_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(lean_object* v_a_4135_, size_t v_i_4136_, size_t v_stop_4137_, lean_object* v_hs_4138_){
_start:
{
size_t v___x_4139_; 
v___x_4139_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_a_4135_, v_i_4136_, v_stop_4137_);
return v___x_4139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___boxed(lean_object* v_a_4140_, lean_object* v_i_4141_, lean_object* v_stop_4142_, lean_object* v_hs_4143_){
_start:
{
size_t v_i_boxed_4144_; size_t v_stop_boxed_4145_; size_t v_res_4146_; lean_object* v_r_4147_; 
v_i_boxed_4144_ = lean_unbox_usize(v_i_4141_);
lean_dec(v_i_4141_);
v_stop_boxed_4145_ = lean_unbox_usize(v_stop_4142_);
lean_dec(v_stop_4142_);
v_res_4146_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1(v_a_4140_, v_i_boxed_4144_, v_stop_boxed_4145_, v_hs_4143_);
lean_dec_ref(v_a_4140_);
v_r_4147_ = lean_box_usize(v_res_4146_);
return v_r_4147_;
}
}
LEAN_EXPORT size_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(lean_object* v_a_4148_, size_t v_i_4149_, size_t v_stop_4150_, lean_object* v_hs_4151_){
_start:
{
size_t v___x_4152_; 
v___x_4152_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_a_4148_, v_i_4149_, v_stop_4150_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___boxed(lean_object* v_a_4153_, lean_object* v_i_4154_, lean_object* v_stop_4155_, lean_object* v_hs_4156_){
_start:
{
size_t v_i_boxed_4157_; size_t v_stop_boxed_4158_; size_t v_res_4159_; lean_object* v_r_4160_; 
v_i_boxed_4157_ = lean_unbox_usize(v_i_4154_);
lean_dec(v_i_4154_);
v_stop_boxed_4158_ = lean_unbox_usize(v_stop_4155_);
lean_dec(v_stop_4155_);
v_res_4159_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2(v_a_4153_, v_i_boxed_4157_, v_stop_boxed_4158_, v_hs_4156_);
lean_dec_ref(v_a_4153_);
v_r_4160_ = lean_box_usize(v_res_4159_);
return v_r_4160_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(lean_object* v_a_4161_, lean_object* v_start_4162_, lean_object* v_lower_4163_, lean_object* v_i_4164_){
_start:
{
uint8_t v___y_4166_; lean_object* v___x_4172_; uint8_t v___x_4173_; 
v___x_4172_ = lean_string_utf8_byte_size(v_lower_4163_);
v___x_4173_ = lean_nat_dec_lt(v_i_4164_, v___x_4172_);
if (v___x_4173_ == 0)
{
uint8_t v___x_4174_; 
lean_dec(v_i_4164_);
v___x_4174_ = 1;
return v___x_4174_;
}
else
{
lean_object* v___x_4175_; lean_object* v___x_4176_; uint8_t v___x_4177_; 
v___x_4175_ = lean_nat_add(v_start_4162_, v_i_4164_);
v___x_4176_ = lean_byte_array_size(v_a_4161_);
v___x_4177_ = lean_nat_dec_lt(v___x_4175_, v___x_4176_);
if (v___x_4177_ == 0)
{
lean_dec(v___x_4175_);
lean_dec(v_i_4164_);
return v___x_4177_;
}
else
{
uint8_t v_b_4178_; uint8_t v___x_4179_; uint8_t v___x_4180_; 
v_b_4178_ = lean_byte_array_fget(v_a_4161_, v___x_4175_);
lean_dec(v___x_4175_);
v___x_4179_ = 65;
v___x_4180_ = lean_uint8_dec_le(v___x_4179_, v_b_4178_);
if (v___x_4180_ == 0)
{
v___y_4166_ = v_b_4178_;
goto v___jp_4165_;
}
else
{
uint8_t v___x_4181_; uint8_t v___x_4182_; 
v___x_4181_ = 90;
v___x_4182_ = lean_uint8_dec_le(v_b_4178_, v___x_4181_);
if (v___x_4182_ == 0)
{
v___y_4166_ = v_b_4178_;
goto v___jp_4165_;
}
else
{
uint8_t v___x_4183_; uint8_t v___x_4184_; 
v___x_4183_ = 32;
v___x_4184_ = lean_uint8_add(v_b_4178_, v___x_4183_);
v___y_4166_ = v___x_4184_;
goto v___jp_4165_;
}
}
}
}
v___jp_4165_:
{
uint8_t v___x_4167_; uint8_t v___x_4168_; 
lean_inc(v_i_4164_);
v___x_4167_ = lean_string_get_byte_fast(v_lower_4163_, v_i_4164_);
v___x_4168_ = lean_uint8_dec_eq(v___y_4166_, v___x_4167_);
if (v___x_4168_ == 0)
{
lean_dec(v_i_4164_);
return v___x_4168_;
}
else
{
lean_object* v___x_4169_; lean_object* v___x_4170_; 
v___x_4169_ = lean_unsigned_to_nat(1u);
v___x_4170_ = lean_nat_add(v_i_4164_, v___x_4169_);
lean_dec(v_i_4164_);
v_i_4164_ = v___x_4170_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt___boxed(lean_object* v_a_4185_, lean_object* v_start_4186_, lean_object* v_lower_4187_, lean_object* v_i_4188_){
_start:
{
uint8_t v_res_4189_; lean_object* v_r_4190_; 
v_res_4189_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4185_, v_start_4186_, v_lower_4187_, v_i_4188_);
lean_dec_ref(v_lower_4187_);
lean_dec(v_start_4186_);
lean_dec_ref(v_a_4185_);
v_r_4190_ = lean_box(v_res_4189_);
return v_r_4190_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(lean_object* v_a_4233_, lean_object* v_start_4234_, lean_object* v_name_4235_){
_start:
{
lean_object* v___x_4236_; uint8_t v___x_4237_; 
v___x_4236_ = lean_unsigned_to_nat(0u);
v___x_4237_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_eqLowerAt(v_a_4233_, v_start_4234_, v_name_4235_, v___x_4236_);
return v___x_4237_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0___boxed(lean_object* v_a_4238_, lean_object* v_start_4239_, lean_object* v_name_4240_){
_start:
{
uint8_t v_res_4241_; lean_object* v_r_4242_; 
v_res_4241_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4238_, v_start_4239_, v_name_4240_);
lean_dec_ref(v_name_4240_);
lean_dec(v_start_4239_);
lean_dec_ref(v_a_4238_);
v_r_4242_ = lean_box(v_res_4241_);
return v_r_4242_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2(void){
_start:
{
lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4247_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4247_);
return v___x_4248_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3(void){
_start:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; 
v___x_4249_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4250_, 0, v___x_4249_);
return v___x_4250_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4(void){
_start:
{
lean_object* v___x_4251_; lean_object* v___x_4252_; 
v___x_4251_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4252_, 0, v___x_4251_);
return v___x_4252_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5(void){
_start:
{
lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4253_ = l_Std_Http_Header_Name_contentLocation;
v___x_4254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4253_);
return v___x_4254_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6(void){
_start:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; 
v___x_4255_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4255_);
return v___x_4256_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4257_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4257_);
return v___x_4258_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15(void){
_start:
{
lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4273_ = l_Std_Http_Header_Name_contentLength;
v___x_4274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4274_, 0, v___x_4273_);
return v___x_4274_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18(void){
_start:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; 
v___x_4279_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4279_);
return v___x_4280_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19(void){
_start:
{
lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4281_ = l_Std_Http_Header_Name_lastModified;
v___x_4282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4281_);
return v___x_4282_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20(void){
_start:
{
lean_object* v___x_4283_; lean_object* v___x_4284_; 
v___x_4283_ = l_Std_Http_Header_Name_authorization;
v___x_4284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4284_, 0, v___x_4283_);
return v___x_4284_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21(void){
_start:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; 
v___x_4285_ = l_Std_Http_Header_Name_contentType;
v___x_4286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4285_);
return v___x_4286_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22(void){
_start:
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
v___x_4287_ = l_Std_Http_Header_Name_keepAlive;
v___x_4288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4287_);
return v___x_4288_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23(void){
_start:
{
lean_object* v___x_4289_; lean_object* v___x_4290_; 
v___x_4289_ = l_Std_Http_Header_Name_setCookie;
v___x_4290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4290_, 0, v___x_4289_);
return v___x_4290_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24(void){
_start:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4291_ = l_Std_Http_Header_Name_connection;
v___x_4292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
return v___x_4292_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25(void){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = l_Std_Http_Header_Name_userAgent;
v___x_4294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4294_, 0, v___x_4293_);
return v___x_4294_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27(void){
_start:
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4297_ = l_Std_Http_Header_Name_location;
v___x_4298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31(void){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = l_Std_Http_Header_Name_referer;
v___x_4306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4306_, 0, v___x_4305_);
return v___x_4306_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33(void){
_start:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = l_Std_Http_Header_Name_expect;
v___x_4310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4310_, 0, v___x_4309_);
return v___x_4310_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34(void){
_start:
{
lean_object* v___x_4311_; lean_object* v___x_4312_; 
v___x_4311_ = l_Std_Http_Header_Name_server;
v___x_4312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4312_, 0, v___x_4311_);
return v___x_4312_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35(void){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
v___x_4313_ = l_Std_Http_Header_Name_origin;
v___x_4314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4313_);
return v___x_4314_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36(void){
_start:
{
lean_object* v___x_4315_; lean_object* v___x_4316_; 
v___x_4315_ = l_Std_Http_Header_Name_cookie;
v___x_4316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
return v___x_4316_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37(void){
_start:
{
lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4317_ = l_Std_Http_Header_Name_accept;
v___x_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
return v___x_4318_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41(void){
_start:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4325_ = l_Std_Http_Header_Name_date;
v___x_4326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4326_, 0, v___x_4325_);
return v___x_4326_;
}
}
static lean_object* _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42(void){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4327_ = l_Std_Http_Header_Name_host;
v___x_4328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4327_);
return v___x_4328_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(lean_object* v_a_4333_, lean_object* v_start_4334_, lean_object* v_n_4335_){
_start:
{
lean_object* v___x_4336_; uint8_t v___x_4337_; 
v___x_4336_ = lean_unsigned_to_nat(2u);
v___x_4337_ = lean_nat_dec_eq(v_n_4335_, v___x_4336_);
if (v___x_4337_ == 0)
{
lean_object* v___x_4338_; uint8_t v___x_4339_; 
v___x_4338_ = lean_unsigned_to_nat(3u);
v___x_4339_ = lean_nat_dec_eq(v_n_4335_, v___x_4338_);
if (v___x_4339_ == 0)
{
lean_object* v___x_4340_; uint8_t v___x_4341_; 
v___x_4340_ = lean_unsigned_to_nat(4u);
v___x_4341_ = lean_nat_dec_eq(v_n_4335_, v___x_4340_);
if (v___x_4341_ == 0)
{
lean_object* v___x_4342_; uint8_t v___x_4343_; 
v___x_4342_ = lean_unsigned_to_nat(5u);
v___x_4343_ = lean_nat_dec_eq(v_n_4335_, v___x_4342_);
if (v___x_4343_ == 0)
{
lean_object* v___x_4344_; uint8_t v___x_4345_; 
v___x_4344_ = lean_unsigned_to_nat(6u);
v___x_4345_ = lean_nat_dec_eq(v_n_4335_, v___x_4344_);
if (v___x_4345_ == 0)
{
lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4346_ = lean_unsigned_to_nat(7u);
v___x_4347_ = lean_nat_dec_eq(v_n_4335_, v___x_4346_);
if (v___x_4347_ == 0)
{
lean_object* v___x_4348_; uint8_t v___x_4349_; 
v___x_4348_ = lean_unsigned_to_nat(8u);
v___x_4349_ = lean_nat_dec_eq(v_n_4335_, v___x_4348_);
if (v___x_4349_ == 0)
{
lean_object* v___x_4350_; uint8_t v___x_4351_; 
v___x_4350_ = lean_unsigned_to_nat(10u);
v___x_4351_ = lean_nat_dec_eq(v_n_4335_, v___x_4350_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4352_; uint8_t v___x_4353_; 
v___x_4352_ = lean_unsigned_to_nat(12u);
v___x_4353_ = lean_nat_dec_eq(v_n_4335_, v___x_4352_);
if (v___x_4353_ == 0)
{
lean_object* v___x_4354_; uint8_t v___x_4355_; 
v___x_4354_ = lean_unsigned_to_nat(13u);
v___x_4355_ = lean_nat_dec_eq(v_n_4335_, v___x_4354_);
if (v___x_4355_ == 0)
{
lean_object* v___x_4356_; uint8_t v___x_4357_; 
v___x_4356_ = lean_unsigned_to_nat(14u);
v___x_4357_ = lean_nat_dec_eq(v_n_4335_, v___x_4356_);
if (v___x_4357_ == 0)
{
lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4358_ = lean_unsigned_to_nat(15u);
v___x_4359_ = lean_nat_dec_eq(v_n_4335_, v___x_4358_);
if (v___x_4359_ == 0)
{
lean_object* v___x_4360_; uint8_t v___x_4361_; 
v___x_4360_ = lean_unsigned_to_nat(16u);
v___x_4361_ = lean_nat_dec_eq(v_n_4335_, v___x_4360_);
if (v___x_4361_ == 0)
{
lean_object* v___x_4362_; uint8_t v___x_4363_; 
v___x_4362_ = lean_unsigned_to_nat(17u);
v___x_4363_ = lean_nat_dec_eq(v_n_4335_, v___x_4362_);
if (v___x_4363_ == 0)
{
lean_object* v___x_4364_; uint8_t v___x_4365_; 
v___x_4364_ = lean_unsigned_to_nat(19u);
v___x_4365_ = lean_nat_dec_eq(v_n_4335_, v___x_4364_);
if (v___x_4365_ == 0)
{
lean_object* v___x_4366_; uint8_t v___x_4367_; 
v___x_4366_ = lean_unsigned_to_nat(25u);
v___x_4367_ = lean_nat_dec_eq(v_n_4335_, v___x_4366_);
if (v___x_4367_ == 0)
{
lean_object* v___x_4368_; 
v___x_4368_ = lean_box(0);
return v___x_4368_;
}
else
{
lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4369_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgradeInsecureRequests___closed__0));
v___x_4370_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; 
v___x_4371_ = lean_box(0);
return v___x_4371_;
}
else
{
lean_object* v___x_4372_; 
v___x_4372_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__0));
return v___x_4372_;
}
}
}
else
{
lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4373_ = l_Std_Http_Header_Name_proxyAuthorization;
v___x_4374_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; uint8_t v___x_4376_; 
v___x_4375_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameContentDisposition___closed__0));
v___x_4376_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4375_);
if (v___x_4376_ == 0)
{
lean_object* v___x_4377_; 
v___x_4377_ = lean_box(0);
return v___x_4377_;
}
else
{
lean_object* v___x_4378_; 
v___x_4378_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__1));
return v___x_4378_;
}
}
else
{
lean_object* v___x_4379_; 
v___x_4379_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__2);
return v___x_4379_;
}
}
}
else
{
lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4380_ = l_Std_Http_Header_Name_transferEncoding;
v___x_4381_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4380_);
if (v___x_4381_ == 0)
{
lean_object* v___x_4382_; uint8_t v___x_4383_; 
v___x_4382_ = l_Std_Http_Header_Name_ifModifiedSince;
v___x_4383_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4382_);
if (v___x_4383_ == 0)
{
lean_object* v___x_4384_; 
v___x_4384_ = lean_box(0);
return v___x_4384_;
}
else
{
lean_object* v___x_4385_; 
v___x_4385_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__3);
return v___x_4385_;
}
}
else
{
lean_object* v___x_4386_; 
v___x_4386_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__4);
return v___x_4386_;
}
}
}
else
{
lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4387_ = l_Std_Http_Header_Name_contentEncoding;
v___x_4388_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4389_ = l_Std_Http_Header_Name_contentLanguage;
v___x_4390_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; uint8_t v___x_4392_; 
v___x_4391_ = l_Std_Http_Header_Name_contentLocation;
v___x_4392_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4391_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4393_; 
v___x_4393_ = lean_box(0);
return v___x_4393_;
}
else
{
lean_object* v___x_4394_; 
v___x_4394_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__5);
return v___x_4394_;
}
}
else
{
lean_object* v___x_4395_; 
v___x_4395_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__6);
return v___x_4395_;
}
}
else
{
lean_object* v___x_4396_; 
v___x_4396_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__7);
return v___x_4396_;
}
}
}
else
{
lean_object* v___x_4397_; uint8_t v___x_4398_; 
v___x_4397_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptLanguage___closed__0));
v___x_4398_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4397_);
if (v___x_4398_ == 0)
{
lean_object* v___x_4399_; uint8_t v___x_4400_; 
v___x_4399_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptEncoding___closed__0));
v___x_4400_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4399_);
if (v___x_4400_ == 0)
{
lean_object* v___x_4401_; uint8_t v___x_4402_; 
v___x_4401_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameXForwardedFor___closed__0));
v___x_4402_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_box(0);
return v___x_4403_;
}
else
{
lean_object* v___x_4404_; 
v___x_4404_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__8));
return v___x_4404_;
}
}
else
{
lean_object* v___x_4405_; 
v___x_4405_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__9));
return v___x_4405_;
}
}
else
{
lean_object* v___x_4406_; 
v___x_4406_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__10));
return v___x_4406_;
}
}
}
else
{
lean_object* v___x_4407_; uint8_t v___x_4408_; 
v___x_4407_ = l_Std_Http_Header_Name_contentLength;
v___x_4408_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4407_);
if (v___x_4408_ == 0)
{
lean_object* v___x_4409_; uint8_t v___x_4410_; 
v___x_4409_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchDest___closed__0));
v___x_4410_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4409_);
if (v___x_4410_ == 0)
{
lean_object* v___x_4411_; uint8_t v___x_4412_; 
v___x_4411_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchMode___closed__0));
v___x_4412_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4411_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; uint8_t v___x_4414_; 
v___x_4413_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchSite___closed__0));
v___x_4414_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4413_);
if (v___x_4414_ == 0)
{
lean_object* v___x_4415_; uint8_t v___x_4416_; 
v___x_4415_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameSecFetchUser___closed__0));
v___x_4416_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; 
v___x_4417_ = lean_box(0);
return v___x_4417_;
}
else
{
lean_object* v___x_4418_; 
v___x_4418_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__11));
return v___x_4418_;
}
}
else
{
lean_object* v___x_4419_; 
v___x_4419_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__12));
return v___x_4419_;
}
}
else
{
lean_object* v___x_4420_; 
v___x_4420_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__13));
return v___x_4420_;
}
}
else
{
lean_object* v___x_4421_; 
v___x_4421_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__14));
return v___x_4421_;
}
}
else
{
lean_object* v___x_4422_; 
v___x_4422_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__15);
return v___x_4422_;
}
}
}
else
{
lean_object* v___x_4423_; uint8_t v___x_4424_; 
v___x_4423_ = l_Std_Http_Header_Name_authorization;
v___x_4424_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4423_);
if (v___x_4424_ == 0)
{
lean_object* v___x_4425_; uint8_t v___x_4426_; 
v___x_4425_ = l_Std_Http_Header_Name_lastModified;
v___x_4426_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4425_);
if (v___x_4426_ == 0)
{
lean_object* v___x_4427_; uint8_t v___x_4428_; 
v___x_4427_ = l_Std_Http_Header_Name_ifNoneMatch;
v___x_4428_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4427_);
if (v___x_4428_ == 0)
{
lean_object* v___x_4429_; uint8_t v___x_4430_; 
v___x_4429_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_4430_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4429_);
if (v___x_4430_ == 0)
{
lean_object* v___x_4431_; uint8_t v___x_4432_; 
v___x_4431_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameAcceptRanges___closed__0));
v___x_4432_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; 
v___x_4433_ = lean_box(0);
return v___x_4433_;
}
else
{
lean_object* v___x_4434_; 
v___x_4434_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__16));
return v___x_4434_;
}
}
else
{
lean_object* v___x_4435_; 
v___x_4435_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__17));
return v___x_4435_;
}
}
else
{
lean_object* v___x_4436_; 
v___x_4436_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__18);
return v___x_4436_;
}
}
else
{
lean_object* v___x_4437_; 
v___x_4437_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__19);
return v___x_4437_;
}
}
else
{
lean_object* v___x_4438_; 
v___x_4438_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__20);
return v___x_4438_;
}
}
}
else
{
lean_object* v___x_4439_; uint8_t v___x_4440_; 
v___x_4439_ = l_Std_Http_Header_Name_contentType;
v___x_4440_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4439_);
if (v___x_4440_ == 0)
{
lean_object* v___x_4441_; 
v___x_4441_ = lean_box(0);
return v___x_4441_;
}
else
{
lean_object* v___x_4442_; 
v___x_4442_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__21);
return v___x_4442_;
}
}
}
else
{
lean_object* v___x_4443_; uint8_t v___x_4444_; 
v___x_4443_ = l_Std_Http_Header_Name_userAgent;
v___x_4444_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; uint8_t v___x_4446_; 
v___x_4445_ = l_Std_Http_Header_Name_connection;
v___x_4446_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4445_);
if (v___x_4446_ == 0)
{
lean_object* v___x_4447_; uint8_t v___x_4448_; 
v___x_4447_ = l_Std_Http_Header_Name_setCookie;
v___x_4448_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4447_);
if (v___x_4448_ == 0)
{
lean_object* v___x_4449_; uint8_t v___x_4450_; 
v___x_4449_ = l_Std_Http_Header_Name_keepAlive;
v___x_4450_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4449_);
if (v___x_4450_ == 0)
{
lean_object* v___x_4451_; 
v___x_4451_ = lean_box(0);
return v___x_4451_;
}
else
{
lean_object* v___x_4452_; 
v___x_4452_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__22);
return v___x_4452_;
}
}
else
{
lean_object* v___x_4453_; 
v___x_4453_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__23);
return v___x_4453_;
}
}
else
{
lean_object* v___x_4454_; 
v___x_4454_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__24);
return v___x_4454_;
}
}
else
{
lean_object* v___x_4455_; 
v___x_4455_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__25);
return v___x_4455_;
}
}
}
else
{
lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4456_ = l_Std_Http_Header_Name_location;
v___x_4457_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4458_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePriority___closed__0));
v___x_4459_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4458_);
if (v___x_4459_ == 0)
{
lean_object* v___x_4460_; 
v___x_4460_ = lean_box(0);
return v___x_4460_;
}
else
{
lean_object* v___x_4461_; 
v___x_4461_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__26));
return v___x_4461_;
}
}
else
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__27);
return v___x_4462_;
}
}
}
else
{
lean_object* v___x_4463_; uint8_t v___x_4464_; 
v___x_4463_ = l_Std_Http_Header_Name_referer;
v___x_4464_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4463_);
if (v___x_4464_ == 0)
{
lean_object* v___x_4465_; uint8_t v___x_4466_; 
v___x_4465_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_4466_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4465_);
if (v___x_4466_ == 0)
{
lean_object* v___x_4467_; uint8_t v___x_4468_; 
v___x_4467_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_4468_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4467_);
if (v___x_4468_ == 0)
{
lean_object* v___x_4469_; uint8_t v___x_4470_; 
v___x_4469_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameExpires___closed__0));
v___x_4470_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4469_);
if (v___x_4470_ == 0)
{
lean_object* v___x_4471_; 
v___x_4471_ = lean_box(0);
return v___x_4471_;
}
else
{
lean_object* v___x_4472_; 
v___x_4472_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__28));
return v___x_4472_;
}
}
else
{
lean_object* v___x_4473_; 
v___x_4473_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__29));
return v___x_4473_;
}
}
else
{
lean_object* v___x_4474_; 
v___x_4474_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__30));
return v___x_4474_;
}
}
else
{
lean_object* v___x_4475_; 
v___x_4475_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__31);
return v___x_4475_;
}
}
}
else
{
lean_object* v___x_4476_; uint8_t v___x_4477_; 
v___x_4476_ = l_Std_Http_Header_Name_accept;
v___x_4477_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4476_);
if (v___x_4477_ == 0)
{
lean_object* v___x_4478_; uint8_t v___x_4479_; 
v___x_4478_ = l_Std_Http_Header_Name_cookie;
v___x_4479_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4478_);
if (v___x_4479_ == 0)
{
lean_object* v___x_4480_; uint8_t v___x_4481_; 
v___x_4480_ = l_Std_Http_Header_Name_origin;
v___x_4481_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4480_);
if (v___x_4481_ == 0)
{
lean_object* v___x_4482_; uint8_t v___x_4483_; 
v___x_4482_ = l_Std_Http_Header_Name_server;
v___x_4483_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___x_4484_; uint8_t v___x_4485_; 
v___x_4484_ = l_Std_Http_Header_Name_expect;
v___x_4485_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4486_; uint8_t v___x_4487_; 
v___x_4486_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_namePragma___closed__0));
v___x_4487_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4486_);
if (v___x_4487_ == 0)
{
lean_object* v___x_4488_; 
v___x_4488_ = lean_box(0);
return v___x_4488_;
}
else
{
lean_object* v___x_4489_; 
v___x_4489_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__32));
return v___x_4489_;
}
}
else
{
lean_object* v___x_4490_; 
v___x_4490_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__33);
return v___x_4490_;
}
}
else
{
lean_object* v___x_4491_; 
v___x_4491_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__34);
return v___x_4491_;
}
}
else
{
lean_object* v___x_4492_; 
v___x_4492_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__35);
return v___x_4492_;
}
}
else
{
lean_object* v___x_4493_; 
v___x_4493_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__36);
return v___x_4493_;
}
}
else
{
lean_object* v___x_4494_; 
v___x_4494_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__37);
return v___x_4494_;
}
}
}
else
{
lean_object* v___x_4495_; uint8_t v___x_4496_; 
v___x_4495_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameRange___closed__0));
v___x_4496_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4495_);
if (v___x_4496_ == 0)
{
lean_object* v___x_4497_; 
v___x_4497_ = lean_box(0);
return v___x_4497_;
}
else
{
lean_object* v___x_4498_; 
v___x_4498_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__38));
return v___x_4498_;
}
}
}
else
{
lean_object* v___x_4499_; uint8_t v___x_4500_; 
v___x_4499_ = l_Std_Http_Header_Name_host;
v___x_4500_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4499_);
if (v___x_4500_ == 0)
{
lean_object* v___x_4501_; uint8_t v___x_4502_; 
v___x_4501_ = l_Std_Http_Header_Name_date;
v___x_4502_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4501_);
if (v___x_4502_ == 0)
{
lean_object* v___x_4503_; uint8_t v___x_4504_; 
v___x_4503_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameEtag___closed__0));
v___x_4504_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4503_);
if (v___x_4504_ == 0)
{
lean_object* v___x_4505_; uint8_t v___x_4506_; 
v___x_4505_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameVary___closed__0));
v___x_4506_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4505_);
if (v___x_4506_ == 0)
{
lean_object* v___x_4507_; 
v___x_4507_ = lean_box(0);
return v___x_4507_;
}
else
{
lean_object* v___x_4508_; 
v___x_4508_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__39));
return v___x_4508_;
}
}
else
{
lean_object* v___x_4509_; 
v___x_4509_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__40));
return v___x_4509_;
}
}
else
{
lean_object* v___x_4510_; 
v___x_4510_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__41);
return v___x_4510_;
}
}
else
{
lean_object* v___x_4511_; 
v___x_4511_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__42);
return v___x_4511_;
}
}
}
else
{
lean_object* v___x_4512_; uint8_t v___x_4513_; 
v___x_4512_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameDnt___closed__0));
v___x_4513_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4512_);
if (v___x_4513_ == 0)
{
lean_object* v___x_4514_; 
v___x_4514_ = lean_box(0);
return v___x_4514_;
}
else
{
lean_object* v___x_4515_; 
v___x_4515_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__43));
return v___x_4515_;
}
}
}
else
{
lean_object* v___x_4516_; uint8_t v___x_4517_; 
v___x_4516_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_4517_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___lam__0(v_a_4333_, v_start_4334_, v___x_4516_);
if (v___x_4517_ == 0)
{
lean_object* v___x_4518_; 
v___x_4518_ = lean_box(0);
return v___x_4518_;
}
else
{
lean_object* v___x_4519_; 
v___x_4519_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___closed__44));
return v___x_4519_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f___boxed(lean_object* v_a_4520_, lean_object* v_start_4521_, lean_object* v_n_4522_){
_start:
{
lean_object* v_res_4523_; 
v_res_4523_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4520_, v_start_4521_, v_n_4522_);
lean_dec(v_n_4522_);
lean_dec(v_start_4521_);
lean_dec_ref(v_a_4520_);
return v_res_4523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(lean_object* v_a_4524_, lean_object* v_start_4525_, lean_object* v_stop_4526_){
_start:
{
lean_object* v_n_4527_; lean_object* v___x_4528_; 
v_n_4527_ = lean_nat_sub(v_stop_4526_, v_start_4525_);
v___x_4528_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_knownName_x3f(v_a_4524_, v_start_4525_, v_n_4527_);
lean_dec(v_n_4527_);
if (!lean_is_scalar(v___x_4528_))
{
return v___x_4528_;
}
else
{
lean_object* v___x_4529_; lean_object* v___x_4530_; 
v___x_4529_ = l_ByteArray_extract(v_a_4524_, v_start_4525_, v_stop_4526_);
v___x_4530_ = l_Std_Http_Header_Name_ofAsciiBytes_x3f(v___x_4529_);
return v___x_4530_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f___boxed(lean_object* v_a_4531_, lean_object* v_start_4532_, lean_object* v_stop_4533_){
_start:
{
lean_object* v_res_4534_; 
v_res_4534_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_a_4531_, v_start_4532_, v_stop_4533_);
lean_dec(v_stop_4533_);
lean_dec(v_start_4532_);
lean_dec_ref(v_a_4531_);
return v_res_4534_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(lean_object* v_a_4537_, lean_object* v_start_4538_, lean_object* v_stop_4539_){
_start:
{
lean_object* v_stop_x27_4540_; uint8_t v___x_4541_; 
lean_inc(v_stop_4539_);
v_stop_x27_4540_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_trimWhitespaceEnd(v_a_4537_, v_start_4538_, v_stop_4539_);
v___x_4541_ = lean_nat_dec_eq(v_stop_x27_4540_, v_start_4538_);
if (v___x_4541_ == 0)
{
lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4542_ = l_ByteArray_extract(v_a_4537_, v_start_4538_, v_stop_x27_4540_);
lean_dec(v_stop_x27_4540_);
lean_inc_ref(v___x_4542_);
v___x_4543_ = l_Std_Http_Header_Value_ofAsciiBytes_x3f(v___x_4542_);
if (!lean_is_scalar(v___x_4543_))
{
lean_dec_ref(v___x_4542_);
lean_dec(v_stop_4539_);
return v___x_4543_;
}
else
{
uint8_t v___x_4544_; 
v___x_4544_ = lean_string_validate_utf8(v___x_4542_);
if (v___x_4544_ == 0)
{
lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; 
lean_dec_ref(v___x_4542_);
v___x_4545_ = l_ByteArray_extract(v_a_4537_, v_start_4538_, v_stop_4539_);
lean_dec(v_stop_4539_);
v___x_4546_ = lean_unsigned_to_nat(0u);
v___x_4547_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4548_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_4545_, v___x_4546_, v___x_4547_);
lean_dec_ref(v___x_4545_);
v___x_4549_ = lean_string_utf8_byte_size(v___x_4548_);
lean_inc_ref(v___x_4548_);
v___x_4550_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4550_, 0, v___x_4548_);
lean_ctor_set(v___x_4550_, 1, v___x_4546_);
lean_ctor_set(v___x_4550_, 2, v___x_4549_);
v___x_4551_ = l_String_Slice_Pos_revSkipWhile___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__0(v___x_4550_, v___x_4549_);
lean_dec_ref_known(v___x_4550_, 3);
v___x_4552_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4552_, 0, v___x_4548_);
lean_ctor_set(v___x_4552_, 1, v___x_4546_);
lean_ctor_set(v___x_4552_, 2, v___x_4551_);
v___x_4553_ = l_String_Slice_toString(v___x_4552_);
lean_dec_ref_known(v___x_4552_, 3);
v___x_4554_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4553_);
return v___x_4554_;
}
else
{
lean_object* v___x_4555_; lean_object* v___x_4556_; 
lean_dec(v_stop_4539_);
v___x_4555_ = lean_string_from_utf8_unchecked(v___x_4542_);
v___x_4556_ = l_Std_Http_Header_Value_ofString_x3f(v___x_4555_);
return v___x_4556_;
}
}
}
else
{
lean_object* v___x_4557_; 
lean_dec(v_stop_x27_4540_);
lean_dec(v_stop_4539_);
v___x_4557_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___closed__0));
return v___x_4557_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f___boxed(lean_object* v_a_4558_, lean_object* v_start_4559_, lean_object* v_stop_4560_){
_start:
{
lean_object* v_res_4561_; 
v_res_4561_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_a_4558_, v_start_4559_, v_stop_4560_);
lean_dec(v_start_4559_);
lean_dec_ref(v_a_4558_);
return v_res_4561_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField(lean_object* v_limits_4562_, lean_object* v_a_4563_){
_start:
{
lean_object* v_pos_4565_; lean_object* v_pos_4569_; lean_object* v_pos_4573_; lean_object* v___y_4577_; lean_object* v___y_4581_; lean_object* v___y_4582_; lean_object* v_pos_4583_; lean_object* v___y_4634_; lean_object* v___y_4635_; lean_object* v___y_4636_; lean_object* v___y_4637_; lean_object* v___y_4648_; lean_object* v___y_4649_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v___y_4652_; lean_object* v___y_4660_; lean_object* v___y_4661_; lean_object* v___y_4662_; lean_object* v___y_4663_; lean_object* v___y_4664_; lean_object* v___y_4665_; lean_object* v___y_4674_; lean_object* v___y_4675_; lean_object* v___y_4676_; lean_object* v___y_4677_; lean_object* v_lower_4678_; lean_object* v_upper_4679_; lean_object* v___y_4685_; lean_object* v___y_4686_; lean_object* v___y_4687_; lean_object* v___y_4688_; lean_object* v___y_4689_; lean_object* v___y_4690_; lean_object* v___y_4693_; lean_object* v___y_4694_; lean_object* v___y_4695_; lean_object* v___y_4696_; lean_object* v___y_4697_; lean_object* v___y_4702_; lean_object* v___y_4703_; lean_object* v___y_4704_; lean_object* v___y_4705_; lean_object* v___y_4706_; lean_object* v___y_4707_; lean_object* v___y_4715_; lean_object* v___y_4716_; lean_object* v___y_4717_; lean_object* v___y_4718_; lean_object* v___y_4719_; lean_object* v___y_4720_; lean_object* v___y_4729_; lean_object* v___y_4730_; lean_object* v___y_4731_; lean_object* v_array_4732_; lean_object* v_idx_4733_; lean_object* v___y_4738_; lean_object* v___y_4739_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v___y_4753_; lean_object* v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4756_; lean_object* v___y_4757_; lean_object* v___y_4758_; lean_object* v___y_4759_; lean_object* v___y_4766_; lean_object* v___y_4767_; lean_object* v___y_4768_; lean_object* v___y_4769_; lean_object* v___y_4770_; lean_object* v___y_4771_; lean_object* v___y_4772_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4783_; lean_object* v___y_4784_; lean_object* v___y_4785_; lean_object* v___y_4786_; lean_object* v_array_4787_; lean_object* v_idx_4788_; lean_object* v___y_4803_; lean_object* v___y_4804_; lean_object* v___y_4805_; uint32_t v___y_4806_; lean_object* v___y_4807_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; uint32_t v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4821_; lean_object* v___y_4827_; lean_object* v___y_4828_; lean_object* v___y_4829_; lean_object* v___y_4830_; lean_object* v___y_4831_; lean_object* v___y_4832_; lean_object* v_lower_4833_; lean_object* v_upper_4834_; lean_object* v___y_4877_; lean_object* v___y_4878_; lean_object* v___y_4879_; lean_object* v___y_4880_; lean_object* v___y_4881_; lean_object* v___y_4882_; lean_object* v___y_4883_; lean_object* v___y_4884_; lean_object* v___y_4887_; lean_object* v___y_4888_; lean_object* v___y_4889_; lean_object* v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; lean_object* v___y_4893_; lean_object* v___y_4902_; lean_object* v___y_4903_; lean_object* v___y_4904_; lean_object* v___y_4905_; lean_object* v___y_4906_; lean_object* v___y_4907_; lean_object* v___y_4908_; lean_object* v___y_4909_; lean_object* v___y_4917_; lean_object* v___y_4918_; lean_object* v___y_4919_; lean_object* v___y_4920_; lean_object* v___y_4921_; lean_object* v___y_4922_; lean_object* v___y_4923_; lean_object* v___y_4924_; lean_object* v_pos_4933_; lean_object* v_pos_4943_; lean_object* v_array_4965_; lean_object* v_idx_4966_; lean_object* v___x_4967_; uint8_t v___x_4968_; 
v_array_4965_ = lean_ctor_get(v_a_4563_, 0);
v_idx_4966_ = lean_ctor_get(v_a_4563_, 1);
v___x_4967_ = lean_byte_array_size(v_array_4965_);
v___x_4968_ = lean_nat_dec_lt(v_idx_4966_, v___x_4967_);
if (v___x_4968_ == 0)
{
v_pos_4933_ = v_a_4563_;
goto v___jp_4932_;
}
else
{
uint8_t v___x_4969_; uint8_t v___x_4970_; uint8_t v___x_4971_; 
v___x_4969_ = lean_byte_array_fget(v_array_4965_, v_idx_4966_);
v___x_4970_ = 13;
v___x_4971_ = lean_uint8_dec_eq(v___x_4969_, v___x_4970_);
if (v___x_4971_ == 0)
{
uint8_t v___x_4972_; uint8_t v___x_4973_; 
v___x_4972_ = 10;
v___x_4973_ = lean_uint8_dec_eq(v___x_4969_, v___x_4972_);
if (v___x_4973_ == 0)
{
v_pos_4933_ = v_a_4563_;
goto v___jp_4932_;
}
else
{
v_pos_4943_ = v_a_4563_;
goto v___jp_4942_;
}
}
else
{
v_pos_4943_ = v_a_4563_;
goto v___jp_4942_;
}
}
v___jp_4564_:
{
lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4566_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__1));
v___x_4567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4567_, 0, v_pos_4565_);
lean_ctor_set(v___x_4567_, 1, v___x_4566_);
return v___x_4567_;
}
v___jp_4568_:
{
lean_object* v___x_4570_; lean_object* v___x_4571_; 
v___x_4570_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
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
v___x_4578_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__3));
v___x_4579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4579_, 0, v___y_4577_);
lean_ctor_set(v___x_4579_, 1, v___x_4578_);
return v___x_4579_;
}
v___jp_4580_:
{
lean_object* v___x_4584_; lean_object* v___x_4585_; 
lean_inc_ref(v___y_4582_);
v___x_4584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4584_, 0, v___y_4582_);
v___x_4585_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4562_, v___x_4584_, v_pos_4583_);
lean_dec_ref_known(v___x_4584_, 1);
if (lean_ptr_tag(v___x_4585_) == 0)
{
lean_object* v_pos_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; 
v_pos_4586_ = lean_ctor_get(v___x_4585_, 0);
lean_inc(v_pos_4586_);
lean_dec_ref_known(v___x_4585_, 2);
v___x_4587_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4588_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4587_, v_pos_4586_);
if (lean_ptr_tag(v___x_4588_) == 0)
{
lean_object* v_pos_4589_; lean_object* v___x_4591_; uint8_t v_isShared_4592_; uint8_t v_isSharedCheck_4613_; 
v_pos_4589_ = lean_ctor_get(v___x_4588_, 0);
v_isSharedCheck_4613_ = !lean_is_exclusive(v___x_4588_);
if (v_isSharedCheck_4613_ == 0)
{
lean_object* v_unused_4614_; 
v_unused_4614_ = lean_ctor_get(v___x_4588_, 1);
lean_dec(v_unused_4614_);
v___x_4591_ = v___x_4588_;
v_isShared_4592_ = v_isSharedCheck_4613_;
goto v_resetjp_4590_;
}
else
{
lean_inc(v_pos_4589_);
lean_dec(v___x_4588_);
v___x_4591_ = lean_box(0);
v_isShared_4592_ = v_isSharedCheck_4613_;
goto v_resetjp_4590_;
}
v_resetjp_4590_:
{
lean_object* v_byteArray_4593_; lean_object* v_start_4594_; lean_object* v_stop_4595_; lean_object* v___x_4596_; 
v_byteArray_4593_ = lean_ctor_get(v___y_4581_, 0);
lean_inc_ref(v_byteArray_4593_);
v_start_4594_ = lean_ctor_get(v___y_4581_, 1);
lean_inc(v_start_4594_);
v_stop_4595_ = lean_ctor_get(v___y_4581_, 2);
lean_inc(v_stop_4595_);
lean_dec_ref(v___y_4581_);
v___x_4596_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameOfBytes_x3f(v_byteArray_4593_, v_start_4594_, v_stop_4595_);
lean_dec(v_stop_4595_);
lean_dec(v_start_4594_);
if (!lean_is_scalar(v___x_4596_))
{
lean_object* v_val_4597_; lean_object* v_start_4598_; lean_object* v_stop_4599_; lean_object* v___x_4600_; 
v_val_4597_ = lean_ctor_get(v___x_4596_, 0);
lean_inc(v_val_4597_);
lean_dec_ref_known(v___x_4596_, 1);
v_start_4598_ = lean_ctor_get(v___y_4582_, 1);
lean_inc(v_start_4598_);
v_stop_4599_ = lean_ctor_get(v___y_4582_, 2);
lean_inc(v_stop_4599_);
lean_dec_ref(v___y_4582_);
v___x_4600_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_valueOfBytes_x3f(v_byteArray_4593_, v_start_4598_, v_stop_4599_);
lean_dec(v_start_4598_);
lean_dec_ref(v_byteArray_4593_);
if (!lean_is_scalar(v___x_4600_))
{
lean_object* v_val_4601_; lean_object* v___x_4603_; uint8_t v_isShared_4604_; uint8_t v_isSharedCheck_4612_; 
v_val_4601_ = lean_ctor_get(v___x_4600_, 0);
v_isSharedCheck_4612_ = !lean_is_exclusive(v___x_4600_);
if (v_isSharedCheck_4612_ == 0)
{
v___x_4603_ = v___x_4600_;
v_isShared_4604_ = v_isSharedCheck_4612_;
goto v_resetjp_4602_;
}
else
{
lean_inc(v_val_4601_);
lean_dec(v___x_4600_);
v___x_4603_ = lean_box(0);
v_isShared_4604_ = v_isSharedCheck_4612_;
goto v_resetjp_4602_;
}
v_resetjp_4602_:
{
lean_object* v___x_4605_; lean_object* v___x_4607_; 
v___x_4605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4605_, 0, v_val_4597_);
lean_ctor_set(v___x_4605_, 1, v_val_4601_);
if (v_isShared_4604_ == 0)
{
lean_ctor_set(v___x_4603_, 0, v___x_4605_);
v___x_4607_ = v___x_4603_;
goto v_reusejp_4606_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v___x_4605_);
v___x_4607_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4606_;
}
v_reusejp_4606_:
{
lean_object* v___x_4609_; 
if (v_isShared_4592_ == 0)
{
lean_ctor_set(v___x_4591_, 1, v___x_4607_);
v___x_4609_ = v___x_4591_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v_pos_4589_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v___x_4607_);
v___x_4609_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
return v___x_4609_;
}
}
}
}
else
{
lean_dec(v_val_4597_);
lean_del_object(v___x_4591_);
v___y_4577_ = v_pos_4589_;
goto v___jp_4576_;
}
}
else
{
lean_dec_ref(v_byteArray_4593_);
lean_del_object(v___x_4591_);
lean_dec_ref(v___y_4582_);
v___y_4577_ = v_pos_4589_;
goto v___jp_4576_;
}
}
}
else
{
lean_object* v_pos_4615_; lean_object* v_err_4616_; lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4623_; 
lean_dec_ref(v___y_4582_);
lean_dec_ref(v___y_4581_);
v_pos_4615_ = lean_ctor_get(v___x_4588_, 0);
v_err_4616_ = lean_ctor_get(v___x_4588_, 1);
v_isSharedCheck_4623_ = !lean_is_exclusive(v___x_4588_);
if (v_isSharedCheck_4623_ == 0)
{
v___x_4618_ = v___x_4588_;
v_isShared_4619_ = v_isSharedCheck_4623_;
goto v_resetjp_4617_;
}
else
{
lean_inc(v_err_4616_);
lean_inc(v_pos_4615_);
lean_dec(v___x_4588_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4623_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
lean_object* v___x_4621_; 
if (v_isShared_4619_ == 0)
{
v___x_4621_ = v___x_4618_;
goto v_reusejp_4620_;
}
else
{
lean_object* v_reuseFailAlloc_4622_; 
v_reuseFailAlloc_4622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4622_, 0, v_pos_4615_);
lean_ctor_set(v_reuseFailAlloc_4622_, 1, v_err_4616_);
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
else
{
lean_object* v_pos_4624_; lean_object* v_err_4625_; lean_object* v___x_4627_; uint8_t v_isShared_4628_; uint8_t v_isSharedCheck_4632_; 
lean_dec_ref(v___y_4582_);
lean_dec_ref(v___y_4581_);
v_pos_4624_ = lean_ctor_get(v___x_4585_, 0);
v_err_4625_ = lean_ctor_get(v___x_4585_, 1);
v_isSharedCheck_4632_ = !lean_is_exclusive(v___x_4585_);
if (v_isSharedCheck_4632_ == 0)
{
v___x_4627_ = v___x_4585_;
v_isShared_4628_ = v_isSharedCheck_4632_;
goto v_resetjp_4626_;
}
else
{
lean_inc(v_err_4625_);
lean_inc(v_pos_4624_);
lean_dec(v___x_4585_);
v___x_4627_ = lean_box(0);
v_isShared_4628_ = v_isSharedCheck_4632_;
goto v_resetjp_4626_;
}
v_resetjp_4626_:
{
lean_object* v___x_4630_; 
if (v_isShared_4628_ == 0)
{
v___x_4630_ = v___x_4627_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4631_; 
v_reuseFailAlloc_4631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4631_, 0, v_pos_4624_);
lean_ctor_set(v_reuseFailAlloc_4631_, 1, v_err_4625_);
v___x_4630_ = v_reuseFailAlloc_4631_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
return v___x_4630_;
}
}
}
}
v___jp_4633_:
{
lean_object* v___x_4638_; lean_object* v___x_4639_; uint8_t v___x_4640_; 
lean_inc(v___y_4637_);
lean_inc_ref(v___y_4634_);
v___x_4638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4638_, 0, v___y_4634_);
lean_ctor_set(v___x_4638_, 1, v___y_4637_);
v___x_4639_ = lean_byte_array_size(v___y_4634_);
v___x_4640_ = lean_nat_dec_lt(v___y_4637_, v___x_4639_);
if (v___x_4640_ == 0)
{
lean_dec(v___y_4637_);
lean_dec_ref(v___y_4634_);
v___y_4581_ = v___y_4635_;
v___y_4582_ = v___y_4636_;
v_pos_4583_ = v___x_4638_;
goto v___jp_4580_;
}
else
{
uint8_t v___x_4641_; uint32_t v___x_4642_; uint32_t v___x_4643_; uint8_t v___x_4644_; 
v___x_4641_ = lean_byte_array_fget(v___y_4634_, v___y_4637_);
lean_dec(v___y_4637_);
lean_dec_ref(v___y_4634_);
v___x_4642_ = lean_uint8_to_uint32(v___x_4641_);
v___x_4643_ = 32;
v___x_4644_ = lean_uint32_dec_eq(v___x_4642_, v___x_4643_);
if (v___x_4644_ == 0)
{
uint32_t v___x_4645_; uint8_t v___x_4646_; 
v___x_4645_ = 9;
v___x_4646_ = lean_uint32_dec_eq(v___x_4642_, v___x_4645_);
if (v___x_4646_ == 0)
{
v___y_4581_ = v___y_4635_;
v___y_4582_ = v___y_4636_;
v_pos_4583_ = v___x_4638_;
goto v___jp_4580_;
}
else
{
lean_dec_ref(v___y_4636_);
lean_dec_ref(v___y_4635_);
v_pos_4573_ = v___x_4638_;
goto v___jp_4572_;
}
}
else
{
lean_dec_ref(v___y_4636_);
lean_dec_ref(v___y_4635_);
v_pos_4573_ = v___x_4638_;
goto v___jp_4572_;
}
}
}
v___jp_4647_:
{
lean_object* v___x_4653_; uint8_t v___x_4654_; 
v___x_4653_ = lean_byte_array_size(v___y_4648_);
v___x_4654_ = lean_nat_dec_le(v___x_4653_, v___y_4652_);
if (v___x_4654_ == 0)
{
lean_dec(v___y_4651_);
v___y_4634_ = v___y_4648_;
v___y_4635_ = v___y_4649_;
v___y_4636_ = v___y_4650_;
v___y_4637_ = v___y_4652_;
goto v___jp_4633_;
}
else
{
uint8_t v___x_4655_; 
v___x_4655_ = lean_nat_dec_lt(v___y_4652_, v___y_4651_);
lean_dec(v___y_4651_);
if (v___x_4655_ == 0)
{
v___y_4634_ = v___y_4648_;
v___y_4635_ = v___y_4649_;
v___y_4636_ = v___y_4650_;
v___y_4637_ = v___y_4652_;
goto v___jp_4633_;
}
else
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; 
lean_dec_ref(v___y_4650_);
lean_dec_ref(v___y_4649_);
v___x_4656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4656_, 0, v___y_4648_);
lean_ctor_set(v___x_4656_, 1, v___y_4652_);
v___x_4657_ = lean_box(0);
v___x_4658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4658_, 0, v___x_4656_);
lean_ctor_set(v___x_4658_, 1, v___x_4657_);
return v___x_4658_;
}
}
}
v___jp_4659_:
{
uint8_t v___x_4666_; 
v___x_4666_ = lean_nat_dec_le(v___y_4664_, v___y_4665_);
if (v___x_4666_ == 0)
{
lean_dec(v___y_4665_);
v___y_4648_ = v___y_4660_;
v___y_4649_ = v___y_4661_;
v___y_4650_ = v___y_4662_;
v___y_4651_ = v___y_4663_;
v___y_4652_ = v___y_4664_;
goto v___jp_4647_;
}
else
{
lean_object* v___x_4667_; uint8_t v___x_4668_; 
v___x_4667_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4668_ = lean_nat_dec_lt(v___y_4665_, v___x_4667_);
if (v___x_4668_ == 0)
{
lean_dec(v___y_4665_);
v___y_4648_ = v___y_4660_;
v___y_4649_ = v___y_4661_;
v___y_4650_ = v___y_4662_;
v___y_4651_ = v___y_4663_;
v___y_4652_ = v___y_4664_;
goto v___jp_4647_;
}
else
{
size_t v___x_4669_; size_t v___x_4670_; size_t v___x_4671_; lean_object* v___x_4672_; 
v___x_4669_ = lean_usize_of_nat(v___y_4664_);
lean_dec(v___y_4664_);
v___x_4670_ = lean_usize_of_nat(v___y_4665_);
lean_dec(v___y_4665_);
v___x_4671_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4660_, v___x_4669_, v___x_4670_);
v___x_4672_ = lean_usize_to_nat(v___x_4671_);
v___y_4648_ = v___y_4660_;
v___y_4649_ = v___y_4661_;
v___y_4650_ = v___y_4662_;
v___y_4651_ = v___y_4663_;
v___y_4652_ = v___x_4672_;
goto v___jp_4647_;
}
}
}
v___jp_4673_:
{
lean_object* v___x_4680_; lean_object* v_stop_4681_; lean_object* v___x_4682_; uint8_t v___x_4683_; 
lean_inc_ref(v___y_4674_);
v___x_4680_ = l_ByteArray_toByteSlice(v___y_4674_, v_lower_4678_, v_upper_4679_);
v_stop_4681_ = lean_nat_add(v___y_4677_, v___y_4675_);
v___x_4682_ = lean_byte_array_size(v___y_4674_);
v___x_4683_ = lean_nat_dec_le(v_stop_4681_, v___x_4682_);
if (v___x_4683_ == 0)
{
v___y_4660_ = v___y_4674_;
v___y_4661_ = v___y_4676_;
v___y_4662_ = v___x_4680_;
v___y_4663_ = v_stop_4681_;
v___y_4664_ = v___y_4677_;
v___y_4665_ = v___x_4682_;
goto v___jp_4659_;
}
else
{
lean_inc(v_stop_4681_);
v___y_4660_ = v___y_4674_;
v___y_4661_ = v___y_4676_;
v___y_4662_ = v___x_4680_;
v___y_4663_ = v_stop_4681_;
v___y_4664_ = v___y_4677_;
v___y_4665_ = v_stop_4681_;
goto v___jp_4659_;
}
}
v___jp_4684_:
{
uint8_t v___x_4691_; 
v___x_4691_ = lean_nat_dec_le(v___y_4689_, v___y_4685_);
if (v___x_4691_ == 0)
{
v___y_4674_ = v___y_4686_;
v___y_4675_ = v___y_4688_;
v___y_4676_ = v___y_4687_;
v___y_4677_ = v___y_4689_;
v_lower_4678_ = v___y_4690_;
v_upper_4679_ = v___y_4685_;
goto v___jp_4673_;
}
else
{
lean_dec(v___y_4685_);
lean_inc(v___y_4689_);
v___y_4674_ = v___y_4686_;
v___y_4675_ = v___y_4688_;
v___y_4676_ = v___y_4687_;
v___y_4677_ = v___y_4689_;
v_lower_4678_ = v___y_4690_;
v_upper_4679_ = v___y_4689_;
goto v___jp_4673_;
}
}
v___jp_4692_:
{
lean_object* v___x_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v___x_4698_ = lean_unsigned_to_nat(0u);
v___x_4699_ = lean_byte_array_size(v___y_4694_);
v___x_4700_ = lean_nat_dec_le(v___y_4693_, v___x_4698_);
if (v___x_4700_ == 0)
{
v___y_4685_ = v___x_4699_;
v___y_4686_ = v___y_4694_;
v___y_4687_ = v___y_4696_;
v___y_4688_ = v___y_4695_;
v___y_4689_ = v___y_4697_;
v___y_4690_ = v___y_4693_;
goto v___jp_4684_;
}
else
{
lean_dec(v___y_4693_);
v___y_4685_ = v___x_4699_;
v___y_4686_ = v___y_4694_;
v___y_4687_ = v___y_4696_;
v___y_4688_ = v___y_4695_;
v___y_4689_ = v___y_4697_;
v___y_4690_ = v___x_4698_;
goto v___jp_4684_;
}
}
v___jp_4701_:
{
lean_object* v___x_4708_; uint8_t v___x_4709_; 
v___x_4708_ = lean_byte_array_size(v___y_4703_);
v___x_4709_ = lean_nat_dec_le(v___x_4708_, v___y_4707_);
if (v___x_4709_ == 0)
{
lean_dec(v___y_4704_);
v___y_4693_ = v___y_4702_;
v___y_4694_ = v___y_4703_;
v___y_4695_ = v___y_4706_;
v___y_4696_ = v___y_4705_;
v___y_4697_ = v___y_4707_;
goto v___jp_4692_;
}
else
{
uint8_t v___x_4710_; 
v___x_4710_ = lean_nat_dec_lt(v___y_4707_, v___y_4704_);
lean_dec(v___y_4704_);
if (v___x_4710_ == 0)
{
v___y_4693_ = v___y_4702_;
v___y_4694_ = v___y_4703_;
v___y_4695_ = v___y_4706_;
v___y_4696_ = v___y_4705_;
v___y_4697_ = v___y_4707_;
goto v___jp_4692_;
}
else
{
lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; 
lean_dec_ref(v___y_4705_);
lean_dec(v___y_4702_);
v___x_4711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4711_, 0, v___y_4703_);
lean_ctor_set(v___x_4711_, 1, v___y_4707_);
v___x_4712_ = lean_box(0);
v___x_4713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4713_, 0, v___x_4711_);
lean_ctor_set(v___x_4713_, 1, v___x_4712_);
return v___x_4713_;
}
}
}
v___jp_4714_:
{
uint8_t v___x_4721_; 
v___x_4721_ = lean_nat_dec_le(v___y_4715_, v___y_4720_);
if (v___x_4721_ == 0)
{
lean_dec(v___y_4720_);
lean_inc(v___y_4715_);
v___y_4702_ = v___y_4715_;
v___y_4703_ = v___y_4716_;
v___y_4704_ = v___y_4717_;
v___y_4705_ = v___y_4719_;
v___y_4706_ = v___y_4718_;
v___y_4707_ = v___y_4715_;
goto v___jp_4701_;
}
else
{
lean_object* v___x_4722_; uint8_t v___x_4723_; 
v___x_4722_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4723_ = lean_nat_dec_lt(v___y_4720_, v___x_4722_);
if (v___x_4723_ == 0)
{
lean_dec(v___y_4720_);
lean_inc(v___y_4715_);
v___y_4702_ = v___y_4715_;
v___y_4703_ = v___y_4716_;
v___y_4704_ = v___y_4717_;
v___y_4705_ = v___y_4719_;
v___y_4706_ = v___y_4718_;
v___y_4707_ = v___y_4715_;
goto v___jp_4701_;
}
else
{
size_t v___x_4724_; size_t v___x_4725_; size_t v___x_4726_; lean_object* v___x_4727_; 
v___x_4724_ = lean_usize_of_nat(v___y_4715_);
v___x_4725_ = lean_usize_of_nat(v___y_4720_);
lean_dec(v___y_4720_);
v___x_4726_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_4716_, v___x_4724_, v___x_4725_);
v___x_4727_ = lean_usize_to_nat(v___x_4726_);
v___y_4702_ = v___y_4715_;
v___y_4703_ = v___y_4716_;
v___y_4704_ = v___y_4717_;
v___y_4705_ = v___y_4719_;
v___y_4706_ = v___y_4718_;
v___y_4707_ = v___x_4727_;
goto v___jp_4701_;
}
}
}
v___jp_4728_:
{
lean_object* v_stop_4734_; lean_object* v___x_4735_; uint8_t v___x_4736_; 
v_stop_4734_ = lean_nat_add(v_idx_4733_, v___y_4729_);
v___x_4735_ = lean_byte_array_size(v_array_4732_);
v___x_4736_ = lean_nat_dec_le(v_stop_4734_, v___x_4735_);
if (v___x_4736_ == 0)
{
v___y_4715_ = v_idx_4733_;
v___y_4716_ = v_array_4732_;
v___y_4717_ = v_stop_4734_;
v___y_4718_ = v___y_4730_;
v___y_4719_ = v___y_4731_;
v___y_4720_ = v___x_4735_;
goto v___jp_4714_;
}
else
{
lean_inc(v_stop_4734_);
v___y_4715_ = v_idx_4733_;
v___y_4716_ = v_array_4732_;
v___y_4717_ = v_stop_4734_;
v___y_4718_ = v___y_4730_;
v___y_4719_ = v___y_4731_;
v___y_4720_ = v_stop_4734_;
goto v___jp_4714_;
}
}
v___jp_4737_:
{
uint8_t v___x_4744_; 
v___x_4744_ = lean_nat_dec_lt(v___y_4739_, v___y_4742_);
lean_dec(v___y_4742_);
if (v___x_4744_ == 0)
{
v___y_4729_ = v___y_4738_;
v___y_4730_ = v___y_4741_;
v___y_4731_ = v___y_4740_;
v_array_4732_ = v___y_4743_;
v_idx_4733_ = v___y_4739_;
goto v___jp_4728_;
}
else
{
lean_object* v___x_4745_; uint8_t v___x_4746_; uint32_t v___x_4747_; uint32_t v___x_4748_; uint8_t v___x_4749_; 
lean_inc(v___y_4739_);
lean_inc_ref(v___y_4743_);
v___x_4745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4745_, 0, v___y_4743_);
lean_ctor_set(v___x_4745_, 1, v___y_4739_);
v___x_4746_ = lean_byte_array_fget(v___y_4743_, v___y_4739_);
v___x_4747_ = lean_uint8_to_uint32(v___x_4746_);
v___x_4748_ = 32;
v___x_4749_ = lean_uint32_dec_eq(v___x_4747_, v___x_4748_);
if (v___x_4749_ == 0)
{
uint32_t v___x_4750_; uint8_t v___x_4751_; 
v___x_4750_ = 9;
v___x_4751_ = lean_uint32_dec_eq(v___x_4747_, v___x_4750_);
if (v___x_4751_ == 0)
{
lean_dec_ref_known(v___x_4745_, 2);
v___y_4729_ = v___y_4738_;
v___y_4730_ = v___y_4741_;
v___y_4731_ = v___y_4740_;
v_array_4732_ = v___y_4743_;
v_idx_4733_ = v___y_4739_;
goto v___jp_4728_;
}
else
{
lean_dec_ref(v___y_4743_);
lean_dec_ref(v___y_4740_);
lean_dec(v___y_4739_);
v_pos_4569_ = v___x_4745_;
goto v___jp_4568_;
}
}
else
{
lean_dec_ref(v___y_4743_);
lean_dec_ref(v___y_4740_);
lean_dec(v___y_4739_);
v_pos_4569_ = v___x_4745_;
goto v___jp_4568_;
}
}
}
v___jp_4752_:
{
uint8_t v___x_4760_; 
v___x_4760_ = lean_nat_dec_le(v___y_4755_, v___y_4759_);
if (v___x_4760_ == 0)
{
lean_dec(v___y_4753_);
v___y_4738_ = v___y_4754_;
v___y_4739_ = v___y_4759_;
v___y_4740_ = v___y_4757_;
v___y_4741_ = v___y_4756_;
v___y_4742_ = v___y_4755_;
v___y_4743_ = v___y_4758_;
goto v___jp_4737_;
}
else
{
uint8_t v___x_4761_; 
v___x_4761_ = lean_nat_dec_lt(v___y_4759_, v___y_4753_);
lean_dec(v___y_4753_);
if (v___x_4761_ == 0)
{
v___y_4738_ = v___y_4754_;
v___y_4739_ = v___y_4759_;
v___y_4740_ = v___y_4757_;
v___y_4741_ = v___y_4756_;
v___y_4742_ = v___y_4755_;
v___y_4743_ = v___y_4758_;
goto v___jp_4737_;
}
else
{
lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; 
lean_dec_ref(v___y_4757_);
lean_dec(v___y_4755_);
v___x_4762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4762_, 0, v___y_4758_);
lean_ctor_set(v___x_4762_, 1, v___y_4759_);
v___x_4763_ = lean_box(0);
v___x_4764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4764_, 0, v___x_4762_);
lean_ctor_set(v___x_4764_, 1, v___x_4763_);
return v___x_4764_;
}
}
}
v___jp_4765_:
{
uint8_t v___x_4775_; 
v___x_4775_ = lean_nat_dec_lt(v___y_4769_, v___y_4774_);
lean_dec(v___y_4769_);
if (v___x_4775_ == 0)
{
lean_dec(v___y_4774_);
v___y_4753_ = v___y_4767_;
v___y_4754_ = v___y_4768_;
v___y_4755_ = v___y_4772_;
v___y_4756_ = v___y_4771_;
v___y_4757_ = v___y_4770_;
v___y_4758_ = v___y_4773_;
v___y_4759_ = v___y_4766_;
goto v___jp_4752_;
}
else
{
lean_object* v___x_4776_; uint8_t v___x_4777_; 
v___x_4776_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4777_ = lean_nat_dec_lt(v___y_4774_, v___x_4776_);
if (v___x_4777_ == 0)
{
lean_dec(v___y_4774_);
v___y_4753_ = v___y_4767_;
v___y_4754_ = v___y_4768_;
v___y_4755_ = v___y_4772_;
v___y_4756_ = v___y_4771_;
v___y_4757_ = v___y_4770_;
v___y_4758_ = v___y_4773_;
v___y_4759_ = v___y_4766_;
goto v___jp_4752_;
}
else
{
size_t v___x_4778_; size_t v___x_4779_; size_t v___x_4780_; lean_object* v___x_4781_; 
v___x_4778_ = lean_usize_of_nat(v___y_4766_);
lean_dec(v___y_4766_);
v___x_4779_ = lean_usize_of_nat(v___y_4774_);
lean_dec(v___y_4774_);
v___x_4780_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_4773_, v___x_4778_, v___x_4779_);
v___x_4781_ = lean_usize_to_nat(v___x_4780_);
v___y_4753_ = v___y_4767_;
v___y_4754_ = v___y_4768_;
v___y_4755_ = v___y_4772_;
v___y_4756_ = v___y_4771_;
v___y_4757_ = v___y_4770_;
v___y_4758_ = v___y_4773_;
v___y_4759_ = v___x_4781_;
goto v___jp_4752_;
}
}
}
v___jp_4782_:
{
lean_object* v___x_4789_; uint8_t v___x_4790_; 
v___x_4789_ = lean_byte_array_size(v_array_4787_);
v___x_4790_ = lean_nat_dec_lt(v_idx_4788_, v___x_4789_);
if (v___x_4790_ == 0)
{
lean_object* v___x_4791_; lean_object* v___x_4792_; 
lean_dec(v_idx_4788_);
lean_dec_ref(v_array_4787_);
lean_dec_ref(v___y_4784_);
v___x_4791_ = lean_box(0);
v___x_4792_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4792_, 0, v___y_4786_);
lean_ctor_set(v___x_4792_, 1, v___x_4791_);
return v___x_4792_;
}
else
{
uint8_t v___x_4793_; uint8_t v_got_4794_; uint8_t v___x_4795_; 
v___x_4793_ = 58;
v_got_4794_ = lean_byte_array_fget(v_array_4787_, v_idx_4788_);
v___x_4795_ = lean_uint8_dec_eq(v_got_4794_, v___x_4793_);
if (v___x_4795_ == 0)
{
lean_object* v___x_4796_; lean_object* v___x_4797_; 
lean_dec(v_idx_4788_);
lean_dec_ref(v_array_4787_);
lean_dec_ref(v___y_4784_);
v___x_4796_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_fieldLineWith___redArg___closed__6));
v___x_4797_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4797_, 0, v___y_4786_);
lean_ctor_set(v___x_4797_, 1, v___x_4796_);
return v___x_4797_;
}
else
{
lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v_stop_4800_; uint8_t v___x_4801_; 
lean_dec_ref(v___y_4786_);
v___x_4798_ = lean_unsigned_to_nat(1u);
v___x_4799_ = lean_nat_add(v_idx_4788_, v___x_4798_);
v_stop_4800_ = lean_nat_add(v___x_4799_, v___y_4785_);
v___x_4801_ = lean_nat_dec_le(v_stop_4800_, v___x_4789_);
if (v___x_4801_ == 0)
{
v___y_4766_ = v___x_4799_;
v___y_4767_ = v_stop_4800_;
v___y_4768_ = v___y_4783_;
v___y_4769_ = v_idx_4788_;
v___y_4770_ = v___y_4784_;
v___y_4771_ = v___y_4785_;
v___y_4772_ = v___x_4789_;
v___y_4773_ = v_array_4787_;
v___y_4774_ = v___x_4789_;
goto v___jp_4765_;
}
else
{
lean_inc(v_stop_4800_);
v___y_4766_ = v___x_4799_;
v___y_4767_ = v_stop_4800_;
v___y_4768_ = v___y_4783_;
v___y_4769_ = v_idx_4788_;
v___y_4770_ = v___y_4784_;
v___y_4771_ = v___y_4785_;
v___y_4772_ = v___x_4789_;
v___y_4773_ = v_array_4787_;
v___y_4774_ = v_stop_4800_;
goto v___jp_4765_;
}
}
}
}
v___jp_4802_:
{
uint32_t v___x_4810_; uint8_t v___x_4811_; 
v___x_4810_ = 97;
v___x_4811_ = lean_uint32_dec_le(v___x_4810_, v___y_4806_);
if (v___x_4811_ == 0)
{
v___y_4783_ = v___y_4804_;
v___y_4784_ = v___y_4808_;
v___y_4785_ = v___y_4807_;
v___y_4786_ = v___y_4803_;
v_array_4787_ = v___y_4809_;
v_idx_4788_ = v___y_4805_;
goto v___jp_4782_;
}
else
{
uint32_t v___x_4812_; uint8_t v___x_4813_; 
v___x_4812_ = 122;
v___x_4813_ = lean_uint32_dec_le(v___y_4806_, v___x_4812_);
if (v___x_4813_ == 0)
{
v___y_4783_ = v___y_4804_;
v___y_4784_ = v___y_4808_;
v___y_4785_ = v___y_4807_;
v___y_4786_ = v___y_4803_;
v_array_4787_ = v___y_4809_;
v_idx_4788_ = v___y_4805_;
goto v___jp_4782_;
}
else
{
lean_dec_ref(v___y_4809_);
lean_dec_ref(v___y_4808_);
lean_dec(v___y_4805_);
v_pos_4565_ = v___y_4803_;
goto v___jp_4564_;
}
}
}
v___jp_4814_:
{
uint32_t v___x_4822_; uint8_t v___x_4823_; 
v___x_4822_ = 65;
v___x_4823_ = lean_uint32_dec_le(v___x_4822_, v___y_4818_);
if (v___x_4823_ == 0)
{
v___y_4803_ = v___y_4815_;
v___y_4804_ = v___y_4816_;
v___y_4805_ = v___y_4817_;
v___y_4806_ = v___y_4818_;
v___y_4807_ = v___y_4820_;
v___y_4808_ = v___y_4819_;
v___y_4809_ = v___y_4821_;
goto v___jp_4802_;
}
else
{
uint32_t v___x_4824_; uint8_t v___x_4825_; 
v___x_4824_ = 90;
v___x_4825_ = lean_uint32_dec_le(v___y_4818_, v___x_4824_);
if (v___x_4825_ == 0)
{
v___y_4803_ = v___y_4815_;
v___y_4804_ = v___y_4816_;
v___y_4805_ = v___y_4817_;
v___y_4806_ = v___y_4818_;
v___y_4807_ = v___y_4820_;
v___y_4808_ = v___y_4819_;
v___y_4809_ = v___y_4821_;
goto v___jp_4802_;
}
else
{
lean_dec_ref(v___y_4821_);
lean_dec_ref(v___y_4819_);
lean_dec(v___y_4817_);
v_pos_4565_ = v___y_4815_;
goto v___jp_4564_;
}
}
}
v___jp_4826_:
{
lean_object* v___x_4835_; lean_object* v___x_4836_; uint8_t v___x_4837_; 
lean_inc_ref(v___y_4832_);
v___x_4835_ = l_ByteArray_toByteSlice(v___y_4832_, v_lower_4833_, v_upper_4834_);
v___x_4836_ = l_ByteSlice_size(v___x_4835_);
v___x_4837_ = lean_nat_dec_eq(v___x_4836_, v___y_4830_);
lean_dec(v___x_4836_);
if (v___x_4837_ == 0)
{
v___y_4783_ = v___y_4828_;
v___y_4784_ = v___x_4835_;
v___y_4785_ = v___y_4831_;
v___y_4786_ = v___y_4827_;
v_array_4787_ = v___y_4832_;
v_idx_4788_ = v___y_4829_;
goto v___jp_4782_;
}
else
{
lean_object* v___x_4838_; uint8_t v___x_4839_; 
v___x_4838_ = lean_byte_array_size(v___y_4832_);
v___x_4839_ = lean_nat_dec_lt(v___y_4829_, v___x_4838_);
if (v___x_4839_ == 0)
{
v___y_4783_ = v___y_4828_;
v___y_4784_ = v___x_4835_;
v___y_4785_ = v___y_4831_;
v___y_4786_ = v___y_4827_;
v_array_4787_ = v___y_4832_;
v_idx_4788_ = v___y_4829_;
goto v___jp_4782_;
}
else
{
uint8_t v___x_4840_; uint32_t v___x_4841_; uint32_t v___x_4842_; uint8_t v___x_4843_; 
v___x_4840_ = lean_byte_array_fget(v___y_4832_, v___y_4829_);
v___x_4841_ = lean_uint8_to_uint32(v___x_4840_);
v___x_4842_ = 33;
v___x_4843_ = lean_uint32_dec_eq(v___x_4841_, v___x_4842_);
if (v___x_4843_ == 0)
{
uint32_t v___x_4844_; uint8_t v___x_4845_; 
v___x_4844_ = 35;
v___x_4845_ = lean_uint32_dec_eq(v___x_4841_, v___x_4844_);
if (v___x_4845_ == 0)
{
uint32_t v___x_4846_; uint8_t v___x_4847_; 
v___x_4846_ = 36;
v___x_4847_ = lean_uint32_dec_eq(v___x_4841_, v___x_4846_);
if (v___x_4847_ == 0)
{
uint32_t v___x_4848_; uint8_t v___x_4849_; 
v___x_4848_ = 37;
v___x_4849_ = lean_uint32_dec_eq(v___x_4841_, v___x_4848_);
if (v___x_4849_ == 0)
{
uint32_t v___x_4850_; uint8_t v___x_4851_; 
v___x_4850_ = 38;
v___x_4851_ = lean_uint32_dec_eq(v___x_4841_, v___x_4850_);
if (v___x_4851_ == 0)
{
uint32_t v___x_4852_; uint8_t v___x_4853_; 
v___x_4852_ = 39;
v___x_4853_ = lean_uint32_dec_eq(v___x_4841_, v___x_4852_);
if (v___x_4853_ == 0)
{
uint32_t v___x_4854_; uint8_t v___x_4855_; 
v___x_4854_ = 42;
v___x_4855_ = lean_uint32_dec_eq(v___x_4841_, v___x_4854_);
if (v___x_4855_ == 0)
{
uint32_t v___x_4856_; uint8_t v___x_4857_; 
v___x_4856_ = 43;
v___x_4857_ = lean_uint32_dec_eq(v___x_4841_, v___x_4856_);
if (v___x_4857_ == 0)
{
uint32_t v___x_4858_; uint8_t v___x_4859_; 
v___x_4858_ = 45;
v___x_4859_ = lean_uint32_dec_eq(v___x_4841_, v___x_4858_);
if (v___x_4859_ == 0)
{
uint32_t v___x_4860_; uint8_t v___x_4861_; 
v___x_4860_ = 46;
v___x_4861_ = lean_uint32_dec_eq(v___x_4841_, v___x_4860_);
if (v___x_4861_ == 0)
{
uint32_t v___x_4862_; uint8_t v___x_4863_; 
v___x_4862_ = 94;
v___x_4863_ = lean_uint32_dec_eq(v___x_4841_, v___x_4862_);
if (v___x_4863_ == 0)
{
uint32_t v___x_4864_; uint8_t v___x_4865_; 
v___x_4864_ = 95;
v___x_4865_ = lean_uint32_dec_eq(v___x_4841_, v___x_4864_);
if (v___x_4865_ == 0)
{
uint32_t v___x_4866_; uint8_t v___x_4867_; 
v___x_4866_ = 96;
v___x_4867_ = lean_uint32_dec_eq(v___x_4841_, v___x_4866_);
if (v___x_4867_ == 0)
{
uint32_t v___x_4868_; uint8_t v___x_4869_; 
v___x_4868_ = 124;
v___x_4869_ = lean_uint32_dec_eq(v___x_4841_, v___x_4868_);
if (v___x_4869_ == 0)
{
uint32_t v___x_4870_; uint8_t v___x_4871_; 
v___x_4870_ = 126;
v___x_4871_ = lean_uint32_dec_eq(v___x_4841_, v___x_4870_);
if (v___x_4871_ == 0)
{
uint32_t v___x_4872_; uint8_t v___x_4873_; 
v___x_4872_ = 48;
v___x_4873_ = lean_uint32_dec_le(v___x_4872_, v___x_4841_);
if (v___x_4873_ == 0)
{
v___y_4815_ = v___y_4827_;
v___y_4816_ = v___y_4828_;
v___y_4817_ = v___y_4829_;
v___y_4818_ = v___x_4841_;
v___y_4819_ = v___x_4835_;
v___y_4820_ = v___y_4831_;
v___y_4821_ = v___y_4832_;
goto v___jp_4814_;
}
else
{
uint32_t v___x_4874_; uint8_t v___x_4875_; 
v___x_4874_ = 57;
v___x_4875_ = lean_uint32_dec_le(v___x_4841_, v___x_4874_);
if (v___x_4875_ == 0)
{
v___y_4815_ = v___y_4827_;
v___y_4816_ = v___y_4828_;
v___y_4817_ = v___y_4829_;
v___y_4818_ = v___x_4841_;
v___y_4819_ = v___x_4835_;
v___y_4820_ = v___y_4831_;
v___y_4821_ = v___y_4832_;
goto v___jp_4814_;
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
else
{
lean_dec_ref(v___x_4835_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4829_);
v_pos_4565_ = v___y_4827_;
goto v___jp_4564_;
}
}
}
}
v___jp_4876_:
{
uint8_t v___x_4885_; 
v___x_4885_ = lean_nat_dec_le(v___y_4879_, v___y_4883_);
if (v___x_4885_ == 0)
{
v___y_4827_ = v___y_4877_;
v___y_4828_ = v___y_4878_;
v___y_4829_ = v___y_4879_;
v___y_4830_ = v___y_4881_;
v___y_4831_ = v___y_4880_;
v___y_4832_ = v___y_4882_;
v_lower_4833_ = v___y_4884_;
v_upper_4834_ = v___y_4883_;
goto v___jp_4826_;
}
else
{
lean_dec(v___y_4883_);
lean_inc(v___y_4879_);
v___y_4827_ = v___y_4877_;
v___y_4828_ = v___y_4878_;
v___y_4829_ = v___y_4879_;
v___y_4830_ = v___y_4881_;
v___y_4831_ = v___y_4880_;
v___y_4832_ = v___y_4882_;
v_lower_4833_ = v___y_4884_;
v_upper_4834_ = v___y_4879_;
goto v___jp_4826_;
}
}
v___jp_4886_:
{
uint8_t v___x_4894_; 
v___x_4894_ = lean_nat_dec_eq(v___y_4889_, v___y_4893_);
if (v___x_4894_ == 0)
{
lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; uint8_t v___x_4898_; 
lean_dec_ref(v___y_4887_);
lean_inc(v___y_4889_);
lean_inc_ref(v___y_4892_);
v___x_4895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4895_, 0, v___y_4892_);
lean_ctor_set(v___x_4895_, 1, v___y_4889_);
v___x_4896_ = lean_unsigned_to_nat(0u);
v___x_4897_ = lean_byte_array_size(v___y_4892_);
v___x_4898_ = lean_nat_dec_le(v___y_4893_, v___x_4896_);
if (v___x_4898_ == 0)
{
v___y_4877_ = v___x_4895_;
v___y_4878_ = v___y_4888_;
v___y_4879_ = v___y_4889_;
v___y_4880_ = v___y_4890_;
v___y_4881_ = v___y_4891_;
v___y_4882_ = v___y_4892_;
v___y_4883_ = v___x_4897_;
v___y_4884_ = v___y_4893_;
goto v___jp_4876_;
}
else
{
lean_dec(v___y_4893_);
v___y_4877_ = v___x_4895_;
v___y_4878_ = v___y_4888_;
v___y_4879_ = v___y_4889_;
v___y_4880_ = v___y_4890_;
v___y_4881_ = v___y_4891_;
v___y_4882_ = v___y_4892_;
v___y_4883_ = v___x_4897_;
v___y_4884_ = v___x_4896_;
goto v___jp_4876_;
}
}
else
{
lean_object* v___x_4899_; lean_object* v___x_4900_; 
lean_dec(v___y_4893_);
lean_dec_ref(v___y_4892_);
lean_dec(v___y_4889_);
v___x_4899_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_4900_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4900_, 0, v___y_4887_);
lean_ctor_set(v___x_4900_, 1, v___x_4899_);
return v___x_4900_;
}
}
v___jp_4901_:
{
lean_object* v___x_4910_; uint8_t v___x_4911_; 
v___x_4910_ = lean_byte_array_size(v___y_4907_);
v___x_4911_ = lean_nat_dec_le(v___x_4910_, v___y_4909_);
if (v___x_4911_ == 0)
{
lean_dec(v___y_4904_);
v___y_4887_ = v___y_4902_;
v___y_4888_ = v___y_4903_;
v___y_4889_ = v___y_4909_;
v___y_4890_ = v___y_4906_;
v___y_4891_ = v___y_4905_;
v___y_4892_ = v___y_4907_;
v___y_4893_ = v___y_4908_;
goto v___jp_4886_;
}
else
{
uint8_t v___x_4912_; 
v___x_4912_ = lean_nat_dec_lt(v___y_4909_, v___y_4904_);
lean_dec(v___y_4904_);
if (v___x_4912_ == 0)
{
v___y_4887_ = v___y_4902_;
v___y_4888_ = v___y_4903_;
v___y_4889_ = v___y_4909_;
v___y_4890_ = v___y_4906_;
v___y_4891_ = v___y_4905_;
v___y_4892_ = v___y_4907_;
v___y_4893_ = v___y_4908_;
goto v___jp_4886_;
}
else
{
lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; 
lean_dec(v___y_4908_);
lean_dec_ref(v___y_4902_);
v___x_4913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4913_, 0, v___y_4907_);
lean_ctor_set(v___x_4913_, 1, v___y_4909_);
v___x_4914_ = lean_box(0);
v___x_4915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4915_, 0, v___x_4913_);
lean_ctor_set(v___x_4915_, 1, v___x_4914_);
return v___x_4915_;
}
}
}
v___jp_4916_:
{
uint8_t v___x_4925_; 
v___x_4925_ = lean_nat_dec_le(v___y_4923_, v___y_4924_);
if (v___x_4925_ == 0)
{
lean_dec(v___y_4924_);
lean_inc(v___y_4923_);
v___y_4902_ = v___y_4917_;
v___y_4903_ = v___y_4918_;
v___y_4904_ = v___y_4919_;
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___y_4923_;
goto v___jp_4901_;
}
else
{
lean_object* v___x_4926_; uint8_t v___x_4927_; 
v___x_4926_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_4927_ = lean_nat_dec_lt(v___y_4924_, v___x_4926_);
if (v___x_4927_ == 0)
{
lean_dec(v___y_4924_);
lean_inc(v___y_4923_);
v___y_4902_ = v___y_4917_;
v___y_4903_ = v___y_4918_;
v___y_4904_ = v___y_4919_;
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___y_4923_;
goto v___jp_4901_;
}
else
{
size_t v___x_4928_; size_t v___x_4929_; size_t v___x_4930_; lean_object* v___x_4931_; 
v___x_4928_ = lean_usize_of_nat(v___y_4923_);
v___x_4929_ = lean_usize_of_nat(v___y_4924_);
lean_dec(v___y_4924_);
v___x_4930_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_4922_, v___x_4928_, v___x_4929_);
v___x_4931_ = lean_usize_to_nat(v___x_4930_);
v___y_4902_ = v___y_4917_;
v___y_4903_ = v___y_4918_;
v___y_4904_ = v___y_4919_;
v___y_4905_ = v___y_4921_;
v___y_4906_ = v___y_4920_;
v___y_4907_ = v___y_4922_;
v___y_4908_ = v___y_4923_;
v___y_4909_ = v___x_4931_;
goto v___jp_4901_;
}
}
}
v___jp_4932_:
{
lean_object* v_maxHeaderNameLength_4934_; lean_object* v_maxHeaderValueLength_4935_; lean_object* v_maxSpaceSequence_4936_; lean_object* v_array_4937_; lean_object* v_idx_4938_; lean_object* v_stop_4939_; lean_object* v___x_4940_; uint8_t v___x_4941_; 
v_maxHeaderNameLength_4934_ = lean_ctor_get(v_limits_4562_, 8);
v_maxHeaderValueLength_4935_ = lean_ctor_get(v_limits_4562_, 9);
v_maxSpaceSequence_4936_ = lean_ctor_get(v_limits_4562_, 10);
v_array_4937_ = lean_ctor_get(v_pos_4933_, 0);
lean_inc_ref(v_array_4937_);
v_idx_4938_ = lean_ctor_get(v_pos_4933_, 1);
lean_inc(v_idx_4938_);
v_stop_4939_ = lean_nat_add(v_idx_4938_, v_maxHeaderNameLength_4934_);
v___x_4940_ = lean_byte_array_size(v_array_4937_);
v___x_4941_ = lean_nat_dec_le(v_stop_4939_, v___x_4940_);
if (v___x_4941_ == 0)
{
v___y_4917_ = v_pos_4933_;
v___y_4918_ = v_maxHeaderValueLength_4935_;
v___y_4919_ = v_stop_4939_;
v___y_4920_ = v_maxSpaceSequence_4936_;
v___y_4921_ = v_maxHeaderNameLength_4934_;
v___y_4922_ = v_array_4937_;
v___y_4923_ = v_idx_4938_;
v___y_4924_ = v___x_4940_;
goto v___jp_4916_;
}
else
{
lean_inc(v_stop_4939_);
v___y_4917_ = v_pos_4933_;
v___y_4918_ = v_maxHeaderValueLength_4935_;
v___y_4919_ = v_stop_4939_;
v___y_4920_ = v_maxSpaceSequence_4936_;
v___y_4921_ = v_maxHeaderNameLength_4934_;
v___y_4922_ = v_array_4937_;
v___y_4923_ = v_idx_4938_;
v___y_4924_ = v_stop_4939_;
goto v___jp_4916_;
}
}
v___jp_4942_:
{
lean_object* v___x_4944_; lean_object* v___x_4945_; 
v___x_4944_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4945_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4944_, v_pos_4943_);
if (lean_ptr_tag(v___x_4945_) == 0)
{
lean_object* v_pos_4946_; lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4954_; 
v_pos_4946_ = lean_ctor_get(v___x_4945_, 0);
v_isSharedCheck_4954_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4954_ == 0)
{
lean_object* v_unused_4955_; 
v_unused_4955_ = lean_ctor_get(v___x_4945_, 1);
lean_dec(v_unused_4955_);
v___x_4948_ = v___x_4945_;
v_isShared_4949_ = v_isSharedCheck_4954_;
goto v_resetjp_4947_;
}
else
{
lean_inc(v_pos_4946_);
lean_dec(v___x_4945_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4954_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4950_; lean_object* v___x_4952_; 
v___x_4950_ = lean_box(0);
if (v_isShared_4949_ == 0)
{
lean_ctor_set(v___x_4948_, 1, v___x_4950_);
v___x_4952_ = v___x_4948_;
goto v_reusejp_4951_;
}
else
{
lean_object* v_reuseFailAlloc_4953_; 
v_reuseFailAlloc_4953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4953_, 0, v_pos_4946_);
lean_ctor_set(v_reuseFailAlloc_4953_, 1, v___x_4950_);
v___x_4952_ = v_reuseFailAlloc_4953_;
goto v_reusejp_4951_;
}
v_reusejp_4951_:
{
return v___x_4952_;
}
}
}
else
{
lean_object* v_pos_4956_; lean_object* v_err_4957_; lean_object* v___x_4959_; uint8_t v_isShared_4960_; uint8_t v_isSharedCheck_4964_; 
v_pos_4956_ = lean_ctor_get(v___x_4945_, 0);
v_err_4957_ = lean_ctor_get(v___x_4945_, 1);
v_isSharedCheck_4964_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4964_ == 0)
{
v___x_4959_ = v___x_4945_;
v_isShared_4960_ = v_isSharedCheck_4964_;
goto v_resetjp_4958_;
}
else
{
lean_inc(v_err_4957_);
lean_inc(v_pos_4956_);
lean_dec(v___x_4945_);
v___x_4959_ = lean_box(0);
v_isShared_4960_ = v_isSharedCheck_4964_;
goto v_resetjp_4958_;
}
v_resetjp_4958_:
{
lean_object* v___x_4962_; 
if (v_isShared_4960_ == 0)
{
v___x_4962_ = v___x_4959_;
goto v_reusejp_4961_;
}
else
{
lean_object* v_reuseFailAlloc_4963_; 
v_reuseFailAlloc_4963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4963_, 0, v_pos_4956_);
lean_ctor_set(v_reuseFailAlloc_4963_, 1, v_err_4957_);
v___x_4962_ = v_reuseFailAlloc_4963_;
goto v_reusejp_4961_;
}
v_reusejp_4961_:
{
return v___x_4962_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseHeaderField___boxed(lean_object* v_limits_4974_, lean_object* v_a_4975_){
_start:
{
lean_object* v_res_4976_; 
v_res_4976_ = l_Std_Http_Protocol_H1_parseHeaderField(v_limits_4974_, v_a_4975_);
lean_dec_ref(v_limits_4974_);
return v_res_4976_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation(lean_object* v_limits_4977_, lean_object* v_a_4978_){
_start:
{
lean_object* v___y_4980_; lean_object* v___y_4981_; lean_object* v_pos_4991_; lean_object* v_res_4992_; lean_object* v_pos_5021_; lean_object* v___y_5025_; lean_object* v___y_5026_; lean_object* v___y_5027_; lean_object* v___y_5038_; lean_object* v___y_5039_; lean_object* v___y_5040_; lean_object* v___y_5041_; lean_object* v___y_5049_; lean_object* v___y_5050_; lean_object* v___y_5051_; lean_object* v___y_5052_; lean_object* v___y_5053_; lean_object* v_pos_5062_; lean_object* v_maxHeaderValueLength_5065_; lean_object* v_maxSpaceSequence_5066_; lean_object* v_array_5068_; lean_object* v_idx_5069_; lean_object* v_res_5070_; lean_object* v___y_5075_; lean_object* v___y_5076_; lean_object* v_lower_5077_; lean_object* v_upper_5078_; lean_object* v___y_5084_; lean_object* v___y_5085_; lean_object* v___y_5086_; lean_object* v___y_5087_; lean_object* v___y_5088_; lean_object* v___y_5091_; lean_object* v___y_5092_; lean_object* v___y_5093_; lean_object* v___y_5099_; lean_object* v___y_5100_; lean_object* v___y_5101_; lean_object* v___y_5102_; lean_object* v___y_5112_; lean_object* v___y_5113_; lean_object* v___y_5114_; lean_object* v___y_5115_; lean_object* v_array_5124_; lean_object* v_idx_5125_; lean_object* v_array_5129_; lean_object* v_idx_5130_; lean_object* v___x_5132_; uint8_t v_isShared_5133_; uint8_t v_isSharedCheck_5167_; 
v_maxHeaderValueLength_5065_ = lean_ctor_get(v_limits_4977_, 9);
v_maxSpaceSequence_5066_ = lean_ctor_get(v_limits_4977_, 10);
v_array_5129_ = lean_ctor_get(v_a_4978_, 0);
v_idx_5130_ = lean_ctor_get(v_a_4978_, 1);
v_isSharedCheck_5167_ = !lean_is_exclusive(v_a_4978_);
if (v_isSharedCheck_5167_ == 0)
{
v___x_5132_ = v_a_4978_;
v_isShared_5133_ = v_isSharedCheck_5167_;
goto v_resetjp_5131_;
}
else
{
lean_inc(v_idx_5130_);
lean_inc(v_array_5129_);
lean_dec(v_a_4978_);
v___x_5132_ = lean_box(0);
v_isShared_5133_ = v_isSharedCheck_5167_;
goto v_resetjp_5131_;
}
v___jp_4979_:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; 
v___x_4982_ = lean_unsigned_to_nat(0u);
v___x_4983_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_4984_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___y_4981_, v___x_4982_, v___x_4983_);
lean_dec_ref(v___y_4981_);
v___x_4985_ = lean_string_utf8_byte_size(v___x_4984_);
v___x_4986_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4986_, 0, v___x_4984_);
lean_ctor_set(v___x_4986_, 1, v___x_4982_);
lean_ctor_set(v___x_4986_, 2, v___x_4985_);
v___x_4987_ = l_String_Slice_trimAscii(v___x_4986_);
v___x_4988_ = l_String_Slice_toString(v___x_4987_);
lean_dec_ref(v___x_4987_);
v___x_4989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4989_, 0, v___y_4980_);
lean_ctor_set(v___x_4989_, 1, v___x_4988_);
return v___x_4989_;
}
v___jp_4990_:
{
lean_object* v___x_4993_; 
v___x_4993_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_checkFieldValueLength(v_limits_4977_, v_res_4992_, v_pos_4991_);
if (lean_ptr_tag(v___x_4993_) == 0)
{
lean_object* v_pos_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; 
v_pos_4994_ = lean_ctor_get(v___x_4993_, 0);
lean_inc(v_pos_4994_);
lean_dec_ref_known(v___x_4993_, 2);
v___x_4995_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_4996_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_4995_, v_pos_4994_);
if (lean_ptr_tag(v___x_4996_) == 0)
{
if (!lean_is_scalar(v_res_4992_))
{
lean_object* v_pos_4999_; lean_object* v_val_5000_; lean_object* v___x_5001_; 
v_pos_4999_ = lean_ctor_get(v___x_4996_, 0);
lean_inc(v_pos_4999_);
lean_dec_ref_known(v___x_4996_, 2);
v_val_5000_ = lean_ctor_get(v_res_4992_, 0);
lean_inc(v_val_5000_);
lean_dec_ref_known(v_res_4992_, 1);
v___x_5001_ = l_ByteSlice_toByteArray(v_val_5000_);
lean_dec(v_val_5000_);
v___y_4980_ = v_pos_4999_;
v___y_4981_ = v___x_5001_;
goto v___jp_4979_;
}
else
{
lean_object* v_pos_4997_; lean_object* v___x_4998_; 
v_pos_4997_ = lean_ctor_get(v___x_4996_, 0);
lean_inc(v_pos_4997_);
lean_dec_ref_known(v___x_4996_, 2);
v___x_4998_ = l_ByteArray_empty;
v___y_4980_ = v_pos_4997_;
v___y_4981_ = v___x_4998_;
goto v___jp_4979_;
}
}
else
{
lean_object* v_pos_5002_; lean_object* v_err_5003_; lean_object* v___x_5005_; uint8_t v_isShared_5006_; uint8_t v_isSharedCheck_5010_; 
lean_dec(v_res_4992_);
v_pos_5002_ = lean_ctor_get(v___x_4996_, 0);
v_err_5003_ = lean_ctor_get(v___x_4996_, 1);
v_isSharedCheck_5010_ = !lean_is_exclusive(v___x_4996_);
if (v_isSharedCheck_5010_ == 0)
{
v___x_5005_ = v___x_4996_;
v_isShared_5006_ = v_isSharedCheck_5010_;
goto v_resetjp_5004_;
}
else
{
lean_inc(v_err_5003_);
lean_inc(v_pos_5002_);
lean_dec(v___x_4996_);
v___x_5005_ = lean_box(0);
v_isShared_5006_ = v_isSharedCheck_5010_;
goto v_resetjp_5004_;
}
v_resetjp_5004_:
{
lean_object* v___x_5008_; 
if (v_isShared_5006_ == 0)
{
v___x_5008_ = v___x_5005_;
goto v_reusejp_5007_;
}
else
{
lean_object* v_reuseFailAlloc_5009_; 
v_reuseFailAlloc_5009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5009_, 0, v_pos_5002_);
lean_ctor_set(v_reuseFailAlloc_5009_, 1, v_err_5003_);
v___x_5008_ = v_reuseFailAlloc_5009_;
goto v_reusejp_5007_;
}
v_reusejp_5007_:
{
return v___x_5008_;
}
}
}
}
else
{
lean_object* v_pos_5011_; lean_object* v_err_5012_; lean_object* v___x_5014_; uint8_t v_isShared_5015_; uint8_t v_isSharedCheck_5019_; 
lean_dec(v_res_4992_);
v_pos_5011_ = lean_ctor_get(v___x_4993_, 0);
v_err_5012_ = lean_ctor_get(v___x_4993_, 1);
v_isSharedCheck_5019_ = !lean_is_exclusive(v___x_4993_);
if (v_isSharedCheck_5019_ == 0)
{
v___x_5014_ = v___x_4993_;
v_isShared_5015_ = v_isSharedCheck_5019_;
goto v_resetjp_5013_;
}
else
{
lean_inc(v_err_5012_);
lean_inc(v_pos_5011_);
lean_dec(v___x_4993_);
v___x_5014_ = lean_box(0);
v_isShared_5015_ = v_isSharedCheck_5019_;
goto v_resetjp_5013_;
}
v_resetjp_5013_:
{
lean_object* v___x_5017_; 
if (v_isShared_5015_ == 0)
{
v___x_5017_ = v___x_5014_;
goto v_reusejp_5016_;
}
else
{
lean_object* v_reuseFailAlloc_5018_; 
v_reuseFailAlloc_5018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5018_, 0, v_pos_5011_);
lean_ctor_set(v_reuseFailAlloc_5018_, 1, v_err_5012_);
v___x_5017_ = v_reuseFailAlloc_5018_;
goto v_reusejp_5016_;
}
v_reusejp_5016_:
{
return v___x_5017_;
}
}
}
}
v___jp_5020_:
{
lean_object* v___x_5022_; lean_object* v___x_5023_; 
v___x_5022_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5023_, 0, v_pos_5021_);
lean_ctor_set(v___x_5023_, 1, v___x_5022_);
return v___x_5023_;
}
v___jp_5024_:
{
lean_object* v___x_5028_; lean_object* v___x_5029_; uint8_t v___x_5030_; 
lean_inc(v___y_5027_);
lean_inc_ref(v___y_5026_);
v___x_5028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5028_, 0, v___y_5026_);
lean_ctor_set(v___x_5028_, 1, v___y_5027_);
v___x_5029_ = lean_byte_array_size(v___y_5026_);
v___x_5030_ = lean_nat_dec_lt(v___y_5027_, v___x_5029_);
if (v___x_5030_ == 0)
{
lean_dec(v___y_5027_);
lean_dec_ref(v___y_5026_);
v_pos_4991_ = v___x_5028_;
v_res_4992_ = v___y_5025_;
goto v___jp_4990_;
}
else
{
uint8_t v___x_5031_; uint32_t v___x_5032_; uint32_t v___x_5033_; uint8_t v___x_5034_; 
v___x_5031_ = lean_byte_array_fget(v___y_5026_, v___y_5027_);
lean_dec(v___y_5027_);
lean_dec_ref(v___y_5026_);
v___x_5032_ = lean_uint8_to_uint32(v___x_5031_);
v___x_5033_ = 32;
v___x_5034_ = lean_uint32_dec_eq(v___x_5032_, v___x_5033_);
if (v___x_5034_ == 0)
{
uint32_t v___x_5035_; uint8_t v___x_5036_; 
v___x_5035_ = 9;
v___x_5036_ = lean_uint32_dec_eq(v___x_5032_, v___x_5035_);
if (v___x_5036_ == 0)
{
v_pos_4991_ = v___x_5028_;
v_res_4992_ = v___y_5025_;
goto v___jp_4990_;
}
else
{
lean_dec(v___y_5025_);
v_pos_5021_ = v___x_5028_;
goto v___jp_5020_;
}
}
else
{
lean_dec(v___y_5025_);
v_pos_5021_ = v___x_5028_;
goto v___jp_5020_;
}
}
}
v___jp_5037_:
{
lean_object* v___x_5042_; uint8_t v___x_5043_; 
v___x_5042_ = lean_byte_array_size(v___y_5039_);
v___x_5043_ = lean_nat_dec_le(v___x_5042_, v___y_5041_);
if (v___x_5043_ == 0)
{
lean_dec(v___y_5040_);
v___y_5025_ = v___y_5038_;
v___y_5026_ = v___y_5039_;
v___y_5027_ = v___y_5041_;
goto v___jp_5024_;
}
else
{
uint8_t v___x_5044_; 
v___x_5044_ = lean_nat_dec_lt(v___y_5041_, v___y_5040_);
lean_dec(v___y_5040_);
if (v___x_5044_ == 0)
{
v___y_5025_ = v___y_5038_;
v___y_5026_ = v___y_5039_;
v___y_5027_ = v___y_5041_;
goto v___jp_5024_;
}
else
{
lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; 
lean_dec(v___y_5038_);
v___x_5045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5045_, 0, v___y_5039_);
lean_ctor_set(v___x_5045_, 1, v___y_5041_);
v___x_5046_ = lean_box(0);
v___x_5047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5045_);
lean_ctor_set(v___x_5047_, 1, v___x_5046_);
return v___x_5047_;
}
}
}
v___jp_5048_:
{
uint8_t v___x_5054_; 
v___x_5054_ = lean_nat_dec_le(v___y_5052_, v___y_5053_);
if (v___x_5054_ == 0)
{
lean_dec(v___y_5053_);
v___y_5038_ = v___y_5049_;
v___y_5039_ = v___y_5050_;
v___y_5040_ = v___y_5051_;
v___y_5041_ = v___y_5052_;
goto v___jp_5037_;
}
else
{
lean_object* v___x_5055_; uint8_t v___x_5056_; 
v___x_5055_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5056_ = lean_nat_dec_lt(v___y_5053_, v___x_5055_);
if (v___x_5056_ == 0)
{
lean_dec(v___y_5053_);
v___y_5038_ = v___y_5049_;
v___y_5039_ = v___y_5050_;
v___y_5040_ = v___y_5051_;
v___y_5041_ = v___y_5052_;
goto v___jp_5037_;
}
else
{
size_t v___x_5057_; size_t v___x_5058_; size_t v___x_5059_; lean_object* v___x_5060_; 
v___x_5057_ = lean_usize_of_nat(v___y_5052_);
lean_dec(v___y_5052_);
v___x_5058_ = lean_usize_of_nat(v___y_5053_);
lean_dec(v___y_5053_);
v___x_5059_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5050_, v___x_5057_, v___x_5058_);
v___x_5060_ = lean_usize_to_nat(v___x_5059_);
v___y_5038_ = v___y_5049_;
v___y_5039_ = v___y_5050_;
v___y_5040_ = v___y_5051_;
v___y_5041_ = v___x_5060_;
goto v___jp_5037_;
}
}
}
v___jp_5061_:
{
lean_object* v___x_5063_; lean_object* v___x_5064_; 
v___x_5063_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5064_, 0, v_pos_5062_);
lean_ctor_set(v___x_5064_, 1, v___x_5063_);
return v___x_5064_;
}
v___jp_5067_:
{
lean_object* v_stop_5071_; lean_object* v___x_5072_; uint8_t v___x_5073_; 
v_stop_5071_ = lean_nat_add(v_idx_5069_, v_maxSpaceSequence_5066_);
v___x_5072_ = lean_byte_array_size(v_array_5068_);
v___x_5073_ = lean_nat_dec_le(v_stop_5071_, v___x_5072_);
if (v___x_5073_ == 0)
{
v___y_5049_ = v_res_5070_;
v___y_5050_ = v_array_5068_;
v___y_5051_ = v_stop_5071_;
v___y_5052_ = v_idx_5069_;
v___y_5053_ = v___x_5072_;
goto v___jp_5048_;
}
else
{
lean_inc(v_stop_5071_);
v___y_5049_ = v_res_5070_;
v___y_5050_ = v_array_5068_;
v___y_5051_ = v_stop_5071_;
v___y_5052_ = v_idx_5069_;
v___y_5053_ = v_stop_5071_;
goto v___jp_5048_;
}
}
v___jp_5074_:
{
lean_object* v_array_5079_; lean_object* v_idx_5080_; lean_object* v___x_5081_; lean_object* v___x_5082_; 
v_array_5079_ = lean_ctor_get(v___y_5075_, 0);
lean_inc_ref(v_array_5079_);
v_idx_5080_ = lean_ctor_get(v___y_5075_, 1);
lean_inc(v_idx_5080_);
lean_dec_ref(v___y_5075_);
v___x_5081_ = l_ByteArray_toByteSlice(v___y_5076_, v_lower_5077_, v_upper_5078_);
v___x_5082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5082_, 0, v___x_5081_);
v_array_5068_ = v_array_5079_;
v_idx_5069_ = v_idx_5080_;
v_res_5070_ = v___x_5082_;
goto v___jp_5067_;
}
v___jp_5083_:
{
uint8_t v___x_5089_; 
v___x_5089_ = lean_nat_dec_le(v___y_5085_, v___y_5084_);
if (v___x_5089_ == 0)
{
lean_dec(v___y_5085_);
v___y_5075_ = v___y_5086_;
v___y_5076_ = v___y_5087_;
v_lower_5077_ = v___y_5088_;
v_upper_5078_ = v___y_5084_;
goto v___jp_5074_;
}
else
{
lean_dec(v___y_5084_);
v___y_5075_ = v___y_5086_;
v___y_5076_ = v___y_5087_;
v_lower_5077_ = v___y_5088_;
v_upper_5078_ = v___y_5085_;
goto v___jp_5074_;
}
}
v___jp_5090_:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; uint8_t v___x_5097_; 
lean_inc(v___y_5091_);
lean_inc_ref(v___y_5092_);
v___x_5094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5094_, 0, v___y_5092_);
lean_ctor_set(v___x_5094_, 1, v___y_5091_);
v___x_5095_ = lean_unsigned_to_nat(0u);
v___x_5096_ = lean_byte_array_size(v___y_5092_);
v___x_5097_ = lean_nat_dec_le(v___y_5093_, v___x_5095_);
if (v___x_5097_ == 0)
{
v___y_5084_ = v___x_5096_;
v___y_5085_ = v___y_5091_;
v___y_5086_ = v___x_5094_;
v___y_5087_ = v___y_5092_;
v___y_5088_ = v___y_5093_;
goto v___jp_5083_;
}
else
{
lean_dec(v___y_5093_);
v___y_5084_ = v___x_5096_;
v___y_5085_ = v___y_5091_;
v___y_5086_ = v___x_5094_;
v___y_5087_ = v___y_5092_;
v___y_5088_ = v___x_5095_;
goto v___jp_5083_;
}
}
v___jp_5098_:
{
lean_object* v___x_5103_; uint8_t v___x_5104_; 
v___x_5103_ = lean_byte_array_size(v___y_5100_);
v___x_5104_ = lean_nat_dec_le(v___x_5103_, v___y_5102_);
if (v___x_5104_ == 0)
{
lean_dec(v___y_5099_);
v___y_5091_ = v___y_5102_;
v___y_5092_ = v___y_5100_;
v___y_5093_ = v___y_5101_;
goto v___jp_5090_;
}
else
{
uint8_t v___x_5105_; 
v___x_5105_ = lean_nat_dec_lt(v___y_5102_, v___y_5099_);
lean_dec(v___y_5099_);
if (v___x_5105_ == 0)
{
v___y_5091_ = v___y_5102_;
v___y_5092_ = v___y_5100_;
v___y_5093_ = v___y_5101_;
goto v___jp_5090_;
}
else
{
uint8_t v___x_5106_; 
v___x_5106_ = lean_nat_dec_eq(v___y_5101_, v___y_5102_);
lean_dec(v___y_5101_);
if (v___x_5106_ == 0)
{
lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; 
v___x_5107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5107_, 0, v___y_5100_);
lean_ctor_set(v___x_5107_, 1, v___y_5102_);
v___x_5108_ = lean_box(0);
v___x_5109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5109_, 0, v___x_5107_);
lean_ctor_set(v___x_5109_, 1, v___x_5108_);
return v___x_5109_;
}
else
{
lean_object* v___x_5110_; 
v___x_5110_ = lean_box(0);
v_array_5068_ = v___y_5100_;
v_idx_5069_ = v___y_5102_;
v_res_5070_ = v___x_5110_;
goto v___jp_5067_;
}
}
}
}
v___jp_5111_:
{
uint8_t v___x_5116_; 
v___x_5116_ = lean_nat_dec_le(v___y_5114_, v___y_5115_);
if (v___x_5116_ == 0)
{
lean_dec(v___y_5115_);
lean_inc(v___y_5114_);
v___y_5099_ = v___y_5112_;
v___y_5100_ = v___y_5113_;
v___y_5101_ = v___y_5114_;
v___y_5102_ = v___y_5114_;
goto v___jp_5098_;
}
else
{
lean_object* v___x_5117_; uint8_t v___x_5118_; 
v___x_5117_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5118_ = lean_nat_dec_lt(v___y_5115_, v___x_5117_);
if (v___x_5118_ == 0)
{
lean_dec(v___y_5115_);
lean_inc(v___y_5114_);
v___y_5099_ = v___y_5112_;
v___y_5100_ = v___y_5113_;
v___y_5101_ = v___y_5114_;
v___y_5102_ = v___y_5114_;
goto v___jp_5098_;
}
else
{
size_t v___x_5119_; size_t v___x_5120_; size_t v___x_5121_; lean_object* v___x_5122_; 
v___x_5119_ = lean_usize_of_nat(v___y_5114_);
v___x_5120_ = lean_usize_of_nat(v___y_5115_);
lean_dec(v___y_5115_);
v___x_5121_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v___y_5113_, v___x_5119_, v___x_5120_);
v___x_5122_ = lean_usize_to_nat(v___x_5121_);
v___y_5099_ = v___y_5112_;
v___y_5100_ = v___y_5113_;
v___y_5101_ = v___y_5114_;
v___y_5102_ = v___x_5122_;
goto v___jp_5098_;
}
}
}
v___jp_5123_:
{
lean_object* v_stop_5126_; lean_object* v___x_5127_; uint8_t v___x_5128_; 
v_stop_5126_ = lean_nat_add(v_idx_5125_, v_maxHeaderValueLength_5065_);
v___x_5127_ = lean_byte_array_size(v_array_5124_);
v___x_5128_ = lean_nat_dec_le(v_stop_5126_, v___x_5127_);
if (v___x_5128_ == 0)
{
v___y_5112_ = v_stop_5126_;
v___y_5113_ = v_array_5124_;
v___y_5114_ = v_idx_5125_;
v___y_5115_ = v___x_5127_;
goto v___jp_5111_;
}
else
{
lean_inc(v_stop_5126_);
v___y_5112_ = v_stop_5126_;
v___y_5113_ = v_array_5124_;
v___y_5114_ = v_idx_5125_;
v___y_5115_ = v_stop_5126_;
goto v___jp_5111_;
}
}
v_resetjp_5131_:
{
lean_object* v___y_5135_; lean_object* v_stop_5147_; lean_object* v___y_5149_; lean_object* v___y_5157_; lean_object* v___x_5165_; uint8_t v___x_5166_; 
v_stop_5147_ = lean_nat_add(v_idx_5130_, v_maxSpaceSequence_5066_);
v___x_5165_ = lean_byte_array_size(v_array_5129_);
v___x_5166_ = lean_nat_dec_le(v_stop_5147_, v___x_5165_);
if (v___x_5166_ == 0)
{
v___y_5157_ = v___x_5165_;
goto v___jp_5156_;
}
else
{
lean_inc(v_stop_5147_);
v___y_5157_ = v_stop_5147_;
goto v___jp_5156_;
}
v___jp_5134_:
{
lean_object* v___x_5136_; uint8_t v___x_5137_; 
v___x_5136_ = lean_byte_array_size(v_array_5129_);
v___x_5137_ = lean_nat_dec_lt(v___y_5135_, v___x_5136_);
if (v___x_5137_ == 0)
{
lean_del_object(v___x_5132_);
v_array_5124_ = v_array_5129_;
v_idx_5125_ = v___y_5135_;
goto v___jp_5123_;
}
else
{
lean_object* v___x_5139_; 
lean_inc(v___y_5135_);
lean_inc_ref(v_array_5129_);
if (v_isShared_5133_ == 0)
{
lean_ctor_set(v___x_5132_, 1, v___y_5135_);
v___x_5139_ = v___x_5132_;
goto v_reusejp_5138_;
}
else
{
lean_object* v_reuseFailAlloc_5146_; 
v_reuseFailAlloc_5146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5146_, 0, v_array_5129_);
lean_ctor_set(v_reuseFailAlloc_5146_, 1, v___y_5135_);
v___x_5139_ = v_reuseFailAlloc_5146_;
goto v_reusejp_5138_;
}
v_reusejp_5138_:
{
uint8_t v___x_5140_; uint32_t v___x_5141_; uint32_t v___x_5142_; uint8_t v___x_5143_; 
v___x_5140_ = lean_byte_array_fget(v_array_5129_, v___y_5135_);
v___x_5141_ = lean_uint8_to_uint32(v___x_5140_);
v___x_5142_ = 32;
v___x_5143_ = lean_uint32_dec_eq(v___x_5141_, v___x_5142_);
if (v___x_5143_ == 0)
{
uint32_t v___x_5144_; uint8_t v___x_5145_; 
v___x_5144_ = 9;
v___x_5145_ = lean_uint32_dec_eq(v___x_5141_, v___x_5144_);
if (v___x_5145_ == 0)
{
lean_dec_ref(v___x_5139_);
v_array_5124_ = v_array_5129_;
v_idx_5125_ = v___y_5135_;
goto v___jp_5123_;
}
else
{
lean_dec(v___y_5135_);
lean_dec_ref(v_array_5129_);
v_pos_5062_ = v___x_5139_;
goto v___jp_5061_;
}
}
else
{
lean_dec(v___y_5135_);
lean_dec_ref(v_array_5129_);
v_pos_5062_ = v___x_5139_;
goto v___jp_5061_;
}
}
}
}
v___jp_5148_:
{
lean_object* v___x_5150_; uint8_t v___x_5151_; 
v___x_5150_ = lean_byte_array_size(v_array_5129_);
v___x_5151_ = lean_nat_dec_le(v___x_5150_, v___y_5149_);
if (v___x_5151_ == 0)
{
lean_dec(v_stop_5147_);
v___y_5135_ = v___y_5149_;
goto v___jp_5134_;
}
else
{
uint8_t v___x_5152_; 
v___x_5152_ = lean_nat_dec_lt(v___y_5149_, v_stop_5147_);
lean_dec(v_stop_5147_);
if (v___x_5152_ == 0)
{
v___y_5135_ = v___y_5149_;
goto v___jp_5134_;
}
else
{
lean_object* v___x_5153_; lean_object* v___x_5154_; lean_object* v___x_5155_; 
lean_del_object(v___x_5132_);
v___x_5153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5153_, 0, v_array_5129_);
lean_ctor_set(v___x_5153_, 1, v___y_5149_);
v___x_5154_ = lean_box(0);
v___x_5155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5155_, 0, v___x_5153_);
lean_ctor_set(v___x_5155_, 1, v___x_5154_);
return v___x_5155_;
}
}
}
v___jp_5156_:
{
uint8_t v___x_5158_; 
v___x_5158_ = lean_nat_dec_le(v_idx_5130_, v___y_5157_);
if (v___x_5158_ == 0)
{
lean_dec(v___y_5157_);
v___y_5149_ = v_idx_5130_;
goto v___jp_5148_;
}
else
{
lean_object* v___x_5159_; uint8_t v___x_5160_; 
v___x_5159_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5160_ = lean_nat_dec_lt(v___y_5157_, v___x_5159_);
if (v___x_5160_ == 0)
{
lean_dec(v___y_5157_);
v___y_5149_ = v_idx_5130_;
goto v___jp_5148_;
}
else
{
size_t v___x_5161_; size_t v___x_5162_; size_t v___x_5163_; lean_object* v___x_5164_; 
v___x_5161_ = lean_usize_of_nat(v_idx_5130_);
lean_dec(v_idx_5130_);
v___x_5162_ = lean_usize_of_nat(v___y_5157_);
lean_dec(v___y_5157_);
v___x_5163_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5129_, v___x_5161_, v___x_5162_);
v___x_5164_ = lean_usize_to_nat(v___x_5163_);
v___y_5149_ = v___x_5164_;
goto v___jp_5148_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseObsFoldContinuation___boxed(lean_object* v_limits_5168_, lean_object* v_a_5169_){
_start:
{
lean_object* v_res_5170_; 
v_res_5170_ = l_Std_Http_Protocol_H1_parseObsFoldContinuation(v_limits_5168_, v_a_5169_);
lean_dec_ref(v_limits_5168_);
return v_res_5170_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair(lean_object* v_a_5175_){
_start:
{
lean_object* v_array_5176_; lean_object* v_idx_5177_; lean_object* v___x_5178_; uint8_t v___x_5179_; 
v_array_5176_ = lean_ctor_get(v_a_5175_, 0);
v_idx_5177_ = lean_ctor_get(v_a_5175_, 1);
v___x_5178_ = lean_byte_array_size(v_array_5176_);
v___x_5179_ = lean_nat_dec_lt(v_idx_5177_, v___x_5178_);
if (v___x_5179_ == 0)
{
lean_object* v___x_5180_; lean_object* v___x_5181_; 
v___x_5180_ = lean_box(0);
v___x_5181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5181_, 0, v_a_5175_);
lean_ctor_set(v___x_5181_, 1, v___x_5180_);
return v___x_5181_;
}
else
{
uint8_t v___x_5182_; uint8_t v_got_5183_; uint8_t v___x_5184_; 
v___x_5182_ = 92;
v_got_5183_ = lean_byte_array_fget(v_array_5176_, v_idx_5177_);
v___x_5184_ = lean_uint8_dec_eq(v_got_5183_, v___x_5182_);
if (v___x_5184_ == 0)
{
lean_object* v___x_5185_; lean_object* v___x_5186_; 
v___x_5185_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__1));
v___x_5186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5186_, 0, v_a_5175_);
lean_ctor_set(v___x_5186_, 1, v___x_5185_);
return v___x_5186_;
}
else
{
lean_object* v___x_5188_; uint8_t v_isShared_5189_; uint8_t v_isSharedCheck_5220_; 
lean_inc(v_idx_5177_);
lean_inc_ref(v_array_5176_);
v_isSharedCheck_5220_ = !lean_is_exclusive(v_a_5175_);
if (v_isSharedCheck_5220_ == 0)
{
lean_object* v_unused_5221_; lean_object* v_unused_5222_; 
v_unused_5221_ = lean_ctor_get(v_a_5175_, 1);
lean_dec(v_unused_5221_);
v_unused_5222_ = lean_ctor_get(v_a_5175_, 0);
lean_dec(v_unused_5222_);
v___x_5188_ = v_a_5175_;
v_isShared_5189_ = v_isSharedCheck_5220_;
goto v_resetjp_5187_;
}
else
{
lean_dec(v_a_5175_);
v___x_5188_ = lean_box(0);
v_isShared_5189_ = v_isSharedCheck_5220_;
goto v_resetjp_5187_;
}
v_resetjp_5187_:
{
lean_object* v___x_5190_; lean_object* v___x_5191_; uint8_t v___x_5192_; 
v___x_5190_ = lean_unsigned_to_nat(1u);
v___x_5191_ = lean_nat_add(v_idx_5177_, v___x_5190_);
lean_dec(v_idx_5177_);
v___x_5192_ = lean_nat_dec_lt(v___x_5191_, v___x_5178_);
if (v___x_5192_ == 0)
{
lean_object* v___x_5194_; 
if (v_isShared_5189_ == 0)
{
lean_ctor_set(v___x_5188_, 1, v___x_5191_);
v___x_5194_ = v___x_5188_;
goto v_reusejp_5193_;
}
else
{
lean_object* v_reuseFailAlloc_5197_; 
v_reuseFailAlloc_5197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5197_, 0, v_array_5176_);
lean_ctor_set(v_reuseFailAlloc_5197_, 1, v___x_5191_);
v___x_5194_ = v_reuseFailAlloc_5197_;
goto v_reusejp_5193_;
}
v_reusejp_5193_:
{
lean_object* v___x_5195_; lean_object* v___x_5196_; 
v___x_5195_ = lean_box(0);
v___x_5196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5196_, 0, v___x_5194_);
lean_ctor_set(v___x_5196_, 1, v___x_5195_);
return v___x_5196_;
}
}
else
{
uint8_t v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5201_; 
v___x_5198_ = lean_byte_array_fget(v_array_5176_, v___x_5191_);
v___x_5199_ = lean_nat_add(v___x_5191_, v___x_5190_);
lean_dec(v___x_5191_);
if (v_isShared_5189_ == 0)
{
lean_ctor_set(v___x_5188_, 1, v___x_5199_);
v___x_5201_ = v___x_5188_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5219_; 
v_reuseFailAlloc_5219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5219_, 0, v_array_5176_);
lean_ctor_set(v_reuseFailAlloc_5219_, 1, v___x_5199_);
v___x_5201_ = v_reuseFailAlloc_5219_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
lean_object* v___x_5202_; lean_object* v___x_5203_; uint32_t v___x_5204_; uint32_t v___x_5211_; uint8_t v___x_5212_; 
v___x_5202_ = lean_box(v___x_5198_);
lean_inc_ref(v___x_5201_);
v___x_5203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5203_, 0, v___x_5201_);
lean_ctor_set(v___x_5203_, 1, v___x_5202_);
v___x_5204_ = lean_uint8_to_uint32(v___x_5198_);
v___x_5211_ = 9;
v___x_5212_ = lean_uint32_dec_eq(v___x_5204_, v___x_5211_);
if (v___x_5212_ == 0)
{
uint32_t v___x_5213_; uint8_t v___x_5214_; 
v___x_5213_ = 32;
v___x_5214_ = lean_uint32_dec_eq(v___x_5204_, v___x_5213_);
if (v___x_5214_ == 0)
{
uint32_t v___x_5215_; uint8_t v___x_5216_; 
v___x_5215_ = 33;
v___x_5216_ = lean_uint32_dec_le(v___x_5215_, v___x_5204_);
if (v___x_5216_ == 0)
{
lean_dec_ref_known(v___x_5203_, 2);
goto v___jp_5205_;
}
else
{
uint32_t v___x_5217_; uint8_t v___x_5218_; 
v___x_5217_ = 126;
v___x_5218_ = lean_uint32_dec_le(v___x_5204_, v___x_5217_);
if (v___x_5218_ == 0)
{
lean_dec_ref_known(v___x_5203_, 2);
goto v___jp_5205_;
}
else
{
lean_dec_ref(v___x_5201_);
return v___x_5203_;
}
}
}
else
{
lean_dec_ref(v___x_5201_);
return v___x_5203_;
}
}
else
{
lean_dec_ref(v___x_5201_);
return v___x_5203_;
}
v___jp_5205_:
{
lean_object* v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___x_5210_; 
v___x_5206_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5207_ = l_Char_quote(v___x_5204_);
v___x_5208_ = lean_string_append(v___x_5206_, v___x_5207_);
lean_dec_ref(v___x_5207_);
v___x_5209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5209_, 0, v___x_5208_);
v___x_5210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5210_, 0, v___x_5201_);
lean_ctor_set(v___x_5210_, 1, v___x_5209_);
return v___x_5210_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(lean_object* v_maxLength_5227_, lean_object* v_buf_5228_, lean_object* v_length_5229_, lean_object* v_a_5230_){
_start:
{
lean_object* v_array_5231_; lean_object* v_idx_5232_; lean_object* v___x_5233_; uint8_t v___x_5234_; 
v_array_5231_ = lean_ctor_get(v_a_5230_, 0);
v_idx_5232_ = lean_ctor_get(v_a_5230_, 1);
v___x_5233_ = lean_byte_array_size(v_array_5231_);
v___x_5234_ = lean_nat_dec_lt(v_idx_5232_, v___x_5233_);
if (v___x_5234_ == 0)
{
lean_object* v___x_5235_; lean_object* v___x_5236_; 
lean_dec(v_length_5229_);
lean_dec_ref(v_buf_5228_);
v___x_5235_ = lean_box(0);
v___x_5236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5236_, 0, v_a_5230_);
lean_ctor_set(v___x_5236_, 1, v___x_5235_);
return v___x_5236_;
}
else
{
lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5313_; 
lean_inc(v_idx_5232_);
lean_inc_ref(v_array_5231_);
v_isSharedCheck_5313_ = !lean_is_exclusive(v_a_5230_);
if (v_isSharedCheck_5313_ == 0)
{
lean_object* v_unused_5314_; lean_object* v_unused_5315_; 
v_unused_5314_ = lean_ctor_get(v_a_5230_, 1);
lean_dec(v_unused_5314_);
v_unused_5315_ = lean_ctor_get(v_a_5230_, 0);
lean_dec(v_unused_5315_);
v___x_5238_ = v_a_5230_;
v_isShared_5239_ = v_isSharedCheck_5313_;
goto v_resetjp_5237_;
}
else
{
lean_dec(v_a_5230_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5313_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
uint8_t v_c_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v_it_x27_5244_; 
v_c_5240_ = lean_byte_array_fget(v_array_5231_, v_idx_5232_);
v___x_5241_ = lean_unsigned_to_nat(1u);
v___x_5242_ = lean_nat_add(v_idx_5232_, v___x_5241_);
lean_dec(v_idx_5232_);
lean_inc(v___x_5242_);
lean_inc_ref(v_array_5231_);
if (v_isShared_5239_ == 0)
{
lean_ctor_set(v___x_5238_, 1, v___x_5242_);
v_it_x27_5244_ = v___x_5238_;
goto v_reusejp_5243_;
}
else
{
lean_object* v_reuseFailAlloc_5312_; 
v_reuseFailAlloc_5312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5312_, 0, v_array_5231_);
lean_ctor_set(v_reuseFailAlloc_5312_, 1, v___x_5242_);
v_it_x27_5244_ = v_reuseFailAlloc_5312_;
goto v_reusejp_5243_;
}
v_reusejp_5243_:
{
uint8_t v___x_5261_; uint8_t v___x_5262_; 
v___x_5261_ = 34;
v___x_5262_ = lean_uint8_dec_eq(v_c_5240_, v___x_5261_);
if (v___x_5262_ == 0)
{
uint8_t v___x_5263_; uint8_t v___x_5264_; 
v___x_5263_ = 92;
v___x_5264_ = lean_uint8_dec_eq(v_c_5240_, v___x_5263_);
if (v___x_5264_ == 0)
{
uint32_t v___x_5265_; uint32_t v___x_5271_; uint8_t v___x_5272_; 
lean_dec(v___x_5242_);
lean_dec_ref(v_array_5231_);
v___x_5265_ = lean_uint8_to_uint32(v_c_5240_);
v___x_5271_ = 9;
v___x_5272_ = lean_uint32_dec_eq(v___x_5265_, v___x_5271_);
if (v___x_5272_ == 0)
{
uint32_t v___x_5273_; uint8_t v___x_5274_; 
v___x_5273_ = 32;
v___x_5274_ = lean_uint32_dec_eq(v___x_5265_, v___x_5273_);
if (v___x_5274_ == 0)
{
uint32_t v___x_5275_; uint8_t v___x_5276_; 
v___x_5275_ = 33;
v___x_5276_ = lean_uint32_dec_eq(v___x_5265_, v___x_5275_);
if (v___x_5276_ == 0)
{
uint32_t v___x_5277_; uint8_t v___x_5278_; 
v___x_5277_ = 35;
v___x_5278_ = lean_uint32_dec_le(v___x_5277_, v___x_5265_);
if (v___x_5278_ == 0)
{
goto v___jp_5266_;
}
else
{
uint32_t v___x_5279_; uint8_t v___x_5280_; 
v___x_5279_ = 91;
v___x_5280_ = lean_uint32_dec_le(v___x_5265_, v___x_5279_);
if (v___x_5280_ == 0)
{
goto v___jp_5266_;
}
else
{
goto v___jp_5245_;
}
}
}
else
{
goto v___jp_5245_;
}
}
else
{
goto v___jp_5245_;
}
}
else
{
goto v___jp_5245_;
}
v___jp_5266_:
{
uint32_t v___x_5267_; uint8_t v___x_5268_; 
v___x_5267_ = 93;
v___x_5268_ = lean_uint32_dec_le(v___x_5267_, v___x_5265_);
if (v___x_5268_ == 0)
{
goto v___jp_5252_;
}
else
{
uint32_t v___x_5269_; uint8_t v___x_5270_; 
v___x_5269_ = 126;
v___x_5270_ = lean_uint32_dec_le(v___x_5265_, v___x_5269_);
if (v___x_5270_ == 0)
{
goto v___jp_5252_;
}
else
{
goto v___jp_5245_;
}
}
}
}
else
{
uint8_t v___x_5281_; 
v___x_5281_ = lean_nat_dec_lt(v___x_5242_, v___x_5233_);
if (v___x_5281_ == 0)
{
lean_object* v___x_5282_; lean_object* v___x_5283_; 
lean_dec(v___x_5242_);
lean_dec_ref(v_array_5231_);
lean_dec(v_length_5229_);
lean_dec_ref(v_buf_5228_);
v___x_5282_ = lean_box(0);
v___x_5283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5283_, 0, v_it_x27_5244_);
lean_ctor_set(v___x_5283_, 1, v___x_5282_);
return v___x_5283_;
}
else
{
uint8_t v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; uint32_t v___x_5294_; uint32_t v___x_5303_; uint8_t v___x_5304_; 
lean_dec_ref(v_it_x27_5244_);
v___x_5284_ = lean_byte_array_fget(v_array_5231_, v___x_5242_);
v___x_5285_ = lean_nat_add(v___x_5242_, v___x_5241_);
lean_dec(v___x_5242_);
v___x_5286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5286_, 0, v_array_5231_);
lean_ctor_set(v___x_5286_, 1, v___x_5285_);
v___x_5294_ = lean_uint8_to_uint32(v___x_5284_);
v___x_5303_ = 9;
v___x_5304_ = lean_uint32_dec_eq(v___x_5294_, v___x_5303_);
if (v___x_5304_ == 0)
{
uint32_t v___x_5305_; uint8_t v___x_5306_; 
v___x_5305_ = 32;
v___x_5306_ = lean_uint32_dec_eq(v___x_5294_, v___x_5305_);
if (v___x_5306_ == 0)
{
uint32_t v___x_5307_; uint8_t v___x_5308_; 
v___x_5307_ = 33;
v___x_5308_ = lean_uint32_dec_le(v___x_5307_, v___x_5294_);
if (v___x_5308_ == 0)
{
goto v___jp_5295_;
}
else
{
uint32_t v___x_5309_; uint8_t v___x_5310_; 
v___x_5309_ = 126;
v___x_5310_ = lean_uint32_dec_le(v___x_5294_, v___x_5309_);
if (v___x_5310_ == 0)
{
goto v___jp_5295_;
}
else
{
goto v___jp_5287_;
}
}
}
else
{
goto v___jp_5287_;
}
}
else
{
goto v___jp_5287_;
}
v___jp_5287_:
{
lean_object* v___x_5288_; uint8_t v___x_5289_; 
v___x_5288_ = lean_nat_add(v_length_5229_, v___x_5241_);
lean_dec(v_length_5229_);
v___x_5289_ = lean_nat_dec_lt(v_maxLength_5227_, v___x_5288_);
if (v___x_5289_ == 0)
{
lean_object* v___x_5290_; 
v___x_5290_ = lean_byte_array_push(v_buf_5228_, v___x_5284_);
v_buf_5228_ = v___x_5290_;
v_length_5229_ = v___x_5288_;
v_a_5230_ = v___x_5286_;
goto _start;
}
else
{
lean_object* v___x_5292_; lean_object* v___x_5293_; 
lean_dec(v___x_5288_);
lean_dec_ref(v_buf_5228_);
v___x_5292_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5286_);
lean_ctor_set(v___x_5293_, 1, v___x_5292_);
return v___x_5293_;
}
}
v___jp_5295_:
{
uint8_t v___x_5296_; uint8_t v___x_5297_; 
v___x_5296_ = 128;
v___x_5297_ = lean_uint8_dec_le(v___x_5296_, v___x_5284_);
if (v___x_5297_ == 0)
{
lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; 
lean_dec(v_length_5229_);
lean_dec_ref(v_buf_5228_);
v___x_5298_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedPair___closed__2));
v___x_5299_ = l_Char_quote(v___x_5294_);
v___x_5300_ = lean_string_append(v___x_5298_, v___x_5299_);
lean_dec_ref(v___x_5299_);
v___x_5301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5301_, 0, v___x_5300_);
v___x_5302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5302_, 0, v___x_5286_);
lean_ctor_set(v___x_5302_, 1, v___x_5301_);
return v___x_5302_;
}
else
{
goto v___jp_5287_;
}
}
}
}
}
else
{
lean_object* v___x_5311_; 
lean_dec(v___x_5242_);
lean_dec_ref(v_array_5231_);
lean_dec(v_length_5229_);
v___x_5311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5311_, 0, v_it_x27_5244_);
lean_ctor_set(v___x_5311_, 1, v_buf_5228_);
return v___x_5311_;
}
v___jp_5245_:
{
lean_object* v___x_5246_; uint8_t v___x_5247_; 
v___x_5246_ = lean_nat_add(v_length_5229_, v___x_5241_);
lean_dec(v_length_5229_);
v___x_5247_ = lean_nat_dec_lt(v_maxLength_5227_, v___x_5246_);
if (v___x_5247_ == 0)
{
lean_object* v___x_5248_; 
v___x_5248_ = lean_byte_array_push(v_buf_5228_, v_c_5240_);
v_buf_5228_ = v___x_5248_;
v_length_5229_ = v___x_5246_;
v_a_5230_ = v_it_x27_5244_;
goto _start;
}
else
{
lean_object* v___x_5250_; lean_object* v___x_5251_; 
lean_dec(v___x_5246_);
lean_dec_ref(v_buf_5228_);
v___x_5250_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__1));
v___x_5251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5251_, 0, v_it_x27_5244_);
lean_ctor_set(v___x_5251_, 1, v___x_5250_);
return v___x_5251_;
}
}
v___jp_5252_:
{
uint8_t v___x_5253_; uint8_t v___x_5254_; 
v___x_5253_ = 128;
v___x_5254_ = lean_uint8_dec_le(v___x_5253_, v_c_5240_);
if (v___x_5254_ == 0)
{
lean_object* v___x_5255_; uint32_t v___x_5256_; lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; 
lean_dec(v_length_5229_);
lean_dec_ref(v_buf_5228_);
v___x_5255_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___closed__2));
v___x_5256_ = lean_uint8_to_uint32(v_c_5240_);
v___x_5257_ = l_Char_quote(v___x_5256_);
v___x_5258_ = lean_string_append(v___x_5255_, v___x_5257_);
lean_dec_ref(v___x_5257_);
v___x_5259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5259_, 0, v___x_5258_);
v___x_5260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5260_, 0, v_it_x27_5244_);
lean_ctor_set(v___x_5260_, 1, v___x_5259_);
return v___x_5260_;
}
else
{
goto v___jp_5245_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop___boxed(lean_object* v_maxLength_5316_, lean_object* v_buf_5317_, lean_object* v_length_5318_, lean_object* v_a_5319_){
_start:
{
lean_object* v_res_5320_; 
v_res_5320_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5316_, v_buf_5317_, v_length_5318_, v_a_5319_);
lean_dec(v_maxLength_5316_);
return v_res_5320_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(lean_object* v_maxLength_5324_, lean_object* v_a_5325_){
_start:
{
lean_object* v_array_5326_; lean_object* v_idx_5327_; lean_object* v___x_5328_; uint8_t v___x_5329_; 
v_array_5326_ = lean_ctor_get(v_a_5325_, 0);
v_idx_5327_ = lean_ctor_get(v_a_5325_, 1);
v___x_5328_ = lean_byte_array_size(v_array_5326_);
v___x_5329_ = lean_nat_dec_lt(v_idx_5327_, v___x_5328_);
if (v___x_5329_ == 0)
{
lean_object* v___x_5330_; lean_object* v___x_5331_; 
v___x_5330_ = lean_box(0);
v___x_5331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5331_, 0, v_a_5325_);
lean_ctor_set(v___x_5331_, 1, v___x_5330_);
return v___x_5331_;
}
else
{
uint8_t v___x_5332_; uint8_t v_got_5333_; uint8_t v___x_5334_; 
v___x_5332_ = 34;
v_got_5333_ = lean_byte_array_fget(v_array_5326_, v_idx_5327_);
v___x_5334_ = lean_uint8_dec_eq(v_got_5333_, v___x_5332_);
if (v___x_5334_ == 0)
{
lean_object* v___x_5335_; lean_object* v___x_5336_; 
v___x_5335_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___closed__1));
v___x_5336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5336_, 0, v_a_5325_);
lean_ctor_set(v___x_5336_, 1, v___x_5335_);
return v___x_5336_;
}
else
{
lean_object* v___x_5338_; uint8_t v_isShared_5339_; uint8_t v_isSharedCheck_5348_; 
lean_inc(v_idx_5327_);
lean_inc_ref(v_array_5326_);
v_isSharedCheck_5348_ = !lean_is_exclusive(v_a_5325_);
if (v_isSharedCheck_5348_ == 0)
{
lean_object* v_unused_5349_; lean_object* v_unused_5350_; 
v_unused_5349_ = lean_ctor_get(v_a_5325_, 1);
lean_dec(v_unused_5349_);
v_unused_5350_ = lean_ctor_get(v_a_5325_, 0);
lean_dec(v_unused_5350_);
v___x_5338_ = v_a_5325_;
v_isShared_5339_ = v_isSharedCheck_5348_;
goto v_resetjp_5337_;
}
else
{
lean_dec(v_a_5325_);
v___x_5338_ = lean_box(0);
v_isShared_5339_ = v_isSharedCheck_5348_;
goto v_resetjp_5337_;
}
v_resetjp_5337_:
{
lean_object* v___x_5340_; lean_object* v___x_5341_; lean_object* v___x_5343_; 
v___x_5340_ = lean_unsigned_to_nat(1u);
v___x_5341_ = lean_nat_add(v_idx_5327_, v___x_5340_);
lean_dec(v_idx_5327_);
if (v_isShared_5339_ == 0)
{
lean_ctor_set(v___x_5338_, 1, v___x_5341_);
v___x_5343_ = v___x_5338_;
goto v_reusejp_5342_;
}
else
{
lean_object* v_reuseFailAlloc_5347_; 
v_reuseFailAlloc_5347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5347_, 0, v_array_5326_);
lean_ctor_set(v_reuseFailAlloc_5347_, 1, v___x_5341_);
v___x_5343_ = v_reuseFailAlloc_5347_;
goto v_reusejp_5342_;
}
v_reusejp_5342_:
{
lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5344_ = l_ByteArray_empty;
v___x_5345_ = lean_unsigned_to_nat(0u);
v___x_5346_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString_loop(v_maxLength_5324_, v___x_5344_, v___x_5345_, v___x_5343_);
return v___x_5346_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString___boxed(lean_object* v_maxLength_5351_, lean_object* v_a_5352_){
_start:
{
lean_object* v_res_5353_; 
v_res_5353_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxLength_5351_, v_a_5352_);
lean_dec(v_maxLength_5351_);
return v_res_5353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(lean_object* v_limits_5363_, lean_object* v_a_5364_){
_start:
{
lean_object* v_pos_5366_; lean_object* v_pos_5370_; lean_object* v___y_5374_; lean_object* v_pos_5375_; lean_object* v___y_5381_; lean_object* v___y_5385_; lean_object* v_pos_5386_; lean_object* v_res_5387_; lean_object* v___y_5415_; lean_object* v___y_5416_; lean_object* v___y_5417_; lean_object* v_lower_5418_; lean_object* v_upper_5419_; lean_object* v___y_5427_; lean_object* v___y_5428_; lean_object* v___y_5429_; lean_object* v___y_5430_; lean_object* v___y_5431_; lean_object* v___y_5432_; lean_object* v___y_5435_; lean_object* v___y_5436_; lean_object* v___y_5437_; lean_object* v___y_5438_; lean_object* v___y_5439_; lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5461_; lean_object* v___y_5462_; lean_object* v___y_5463_; lean_object* v___y_5464_; lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v_pos_5475_; lean_object* v_maxSpaceSequence_5478_; lean_object* v_maxChunkExtNameLength_5479_; lean_object* v_maxChunkExtValueLength_5480_; lean_object* v___y_5482_; lean_object* v_pos_5483_; lean_object* v___y_5490_; lean_object* v_pos_5491_; lean_object* v_array_5492_; lean_object* v_idx_5493_; lean_object* v___y_5524_; lean_object* v___y_5525_; lean_object* v___y_5526_; lean_object* v___y_5527_; lean_object* v___y_5537_; lean_object* v___y_5538_; lean_object* v___y_5539_; lean_object* v___y_5540_; lean_object* v___y_5541_; lean_object* v___y_5548_; lean_object* v___y_5549_; lean_object* v___y_5550_; lean_object* v___y_5551_; lean_object* v___y_5552_; lean_object* v___y_5553_; lean_object* v___y_5554_; lean_object* v___y_5563_; lean_object* v___y_5564_; lean_object* v_pos_5565_; lean_object* v_array_5566_; lean_object* v_idx_5567_; lean_object* v___y_5580_; lean_object* v___y_5581_; lean_object* v___y_5582_; lean_object* v___y_5583_; lean_object* v___y_5594_; lean_object* v___y_5595_; lean_object* v___y_5596_; lean_object* v___y_5597_; lean_object* v___y_5598_; lean_object* v___y_5606_; lean_object* v___y_5607_; lean_object* v___y_5608_; lean_object* v___y_5609_; lean_object* v___y_5610_; lean_object* v___y_5611_; lean_object* v_pos_5620_; lean_object* v_res_5621_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v_lower_5652_; lean_object* v_upper_5653_; lean_object* v___y_5661_; lean_object* v___y_5662_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5680_; lean_object* v___y_5681_; lean_object* v___y_5682_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v___y_5692_; lean_object* v___y_5693_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; lean_object* v_pos_5705_; lean_object* v_array_5706_; lean_object* v_idx_5707_; lean_object* v___y_5712_; lean_object* v___y_5713_; lean_object* v___y_5714_; lean_object* v___y_5724_; lean_object* v___y_5725_; lean_object* v___y_5726_; lean_object* v___y_5727_; lean_object* v___y_5734_; lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v_array_5747_; lean_object* v_idx_5748_; lean_object* v___x_5750_; uint8_t v_isShared_5751_; uint8_t v_isSharedCheck_5801_; 
v_maxSpaceSequence_5478_ = lean_ctor_get(v_limits_5363_, 10);
v_maxChunkExtNameLength_5479_ = lean_ctor_get(v_limits_5363_, 13);
v_maxChunkExtValueLength_5480_ = lean_ctor_get(v_limits_5363_, 14);
v_array_5747_ = lean_ctor_get(v_a_5364_, 0);
v_idx_5748_ = lean_ctor_get(v_a_5364_, 1);
v_isSharedCheck_5801_ = !lean_is_exclusive(v_a_5364_);
if (v_isSharedCheck_5801_ == 0)
{
v___x_5750_ = v_a_5364_;
v_isShared_5751_ = v_isSharedCheck_5801_;
goto v_resetjp_5749_;
}
else
{
lean_inc(v_idx_5748_);
lean_inc(v_array_5747_);
lean_dec(v_a_5364_);
v___x_5750_ = lean_box(0);
v_isShared_5751_ = v_isSharedCheck_5801_;
goto v_resetjp_5749_;
}
v___jp_5365_:
{
lean_object* v___x_5367_; lean_object* v___x_5368_; 
v___x_5367_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5368_, 0, v_pos_5366_);
lean_ctor_set(v___x_5368_, 1, v___x_5367_);
return v___x_5368_;
}
v___jp_5369_:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; 
v___x_5371_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5372_, 0, v_pos_5370_);
lean_ctor_set(v___x_5372_, 1, v___x_5371_);
return v___x_5372_;
}
v___jp_5373_:
{
lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; 
v___x_5376_ = lean_box(0);
v___x_5377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5377_, 0, v___y_5374_);
lean_ctor_set(v___x_5377_, 1, v___x_5376_);
v___x_5378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5378_, 0, v___x_5377_);
v___x_5379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5379_, 0, v_pos_5375_);
lean_ctor_set(v___x_5379_, 1, v___x_5378_);
return v___x_5379_;
}
v___jp_5380_:
{
lean_object* v___x_5382_; lean_object* v___x_5383_; 
v___x_5382_ = lean_box(0);
v___x_5383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5383_, 0, v___y_5381_);
lean_ctor_set(v___x_5383_, 1, v___x_5382_);
return v___x_5383_;
}
v___jp_5384_:
{
lean_object* v___x_5388_; 
v___x_5388_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5387_, v_pos_5386_);
lean_dec(v_res_5387_);
if (lean_ptr_tag(v___x_5388_) == 0)
{
lean_object* v_pos_5389_; lean_object* v_res_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5404_; 
v_pos_5389_ = lean_ctor_get(v___x_5388_, 0);
v_res_5390_ = lean_ctor_get(v___x_5388_, 1);
v_isSharedCheck_5404_ = !lean_is_exclusive(v___x_5388_);
if (v_isSharedCheck_5404_ == 0)
{
v___x_5392_ = v___x_5388_;
v_isShared_5393_ = v_isSharedCheck_5404_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_res_5390_);
lean_inc(v_pos_5389_);
lean_dec(v___x_5388_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5404_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5394_; 
v___x_5394_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v_res_5390_);
if (lean_obj_tag(v___x_5394_) == 1)
{
lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5398_; 
v___x_5395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5395_, 0, v___y_5385_);
lean_ctor_set(v___x_5395_, 1, v___x_5394_);
v___x_5396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5396_, 0, v___x_5395_);
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 1, v___x_5396_);
v___x_5398_ = v___x_5392_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v_pos_5389_);
lean_ctor_set(v_reuseFailAlloc_5399_, 1, v___x_5396_);
v___x_5398_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
return v___x_5398_;
}
}
else
{
lean_object* v___x_5400_; lean_object* v___x_5402_; 
lean_dec(v___x_5394_);
lean_dec_ref(v___y_5385_);
v___x_5400_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__1));
if (v_isShared_5393_ == 0)
{
lean_ctor_set_tag(v___x_5392_, 1);
lean_ctor_set(v___x_5392_, 1, v___x_5400_);
v___x_5402_ = v___x_5392_;
goto v_reusejp_5401_;
}
else
{
lean_object* v_reuseFailAlloc_5403_; 
v_reuseFailAlloc_5403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5403_, 0, v_pos_5389_);
lean_ctor_set(v_reuseFailAlloc_5403_, 1, v___x_5400_);
v___x_5402_ = v_reuseFailAlloc_5403_;
goto v_reusejp_5401_;
}
v_reusejp_5401_:
{
return v___x_5402_;
}
}
}
}
else
{
lean_object* v_pos_5405_; lean_object* v_err_5406_; lean_object* v___x_5408_; uint8_t v_isShared_5409_; uint8_t v_isSharedCheck_5413_; 
lean_dec_ref(v___y_5385_);
v_pos_5405_ = lean_ctor_get(v___x_5388_, 0);
v_err_5406_ = lean_ctor_get(v___x_5388_, 1);
v_isSharedCheck_5413_ = !lean_is_exclusive(v___x_5388_);
if (v_isSharedCheck_5413_ == 0)
{
v___x_5408_ = v___x_5388_;
v_isShared_5409_ = v_isSharedCheck_5413_;
goto v_resetjp_5407_;
}
else
{
lean_inc(v_err_5406_);
lean_inc(v_pos_5405_);
lean_dec(v___x_5388_);
v___x_5408_ = lean_box(0);
v_isShared_5409_ = v_isSharedCheck_5413_;
goto v_resetjp_5407_;
}
v_resetjp_5407_:
{
lean_object* v___x_5411_; 
if (v_isShared_5409_ == 0)
{
v___x_5411_ = v___x_5408_;
goto v_reusejp_5410_;
}
else
{
lean_object* v_reuseFailAlloc_5412_; 
v_reuseFailAlloc_5412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5412_, 0, v_pos_5405_);
lean_ctor_set(v_reuseFailAlloc_5412_, 1, v_err_5406_);
v___x_5411_ = v_reuseFailAlloc_5412_;
goto v_reusejp_5410_;
}
v_reusejp_5410_:
{
return v___x_5411_;
}
}
}
}
v___jp_5414_:
{
lean_object* v___x_5420_; lean_object* v___x_5421_; uint8_t v___x_5422_; 
v___x_5420_ = l_ByteArray_toByteSlice(v___y_5415_, v_lower_5418_, v_upper_5419_);
v___x_5421_ = l_ByteSlice_toByteArray(v___x_5420_);
lean_dec_ref(v___x_5420_);
v___x_5422_ = lean_string_validate_utf8(v___x_5421_);
if (v___x_5422_ == 0)
{
lean_object* v___x_5423_; 
lean_dec_ref(v___x_5421_);
v___x_5423_ = lean_box(0);
v___y_5385_ = v___y_5416_;
v_pos_5386_ = v___y_5417_;
v_res_5387_ = v___x_5423_;
goto v___jp_5384_;
}
else
{
lean_object* v___x_5424_; lean_object* v___x_5425_; 
v___x_5424_ = lean_string_from_utf8_unchecked(v___x_5421_);
v___x_5425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5425_, 0, v___x_5424_);
v___y_5385_ = v___y_5416_;
v_pos_5386_ = v___y_5417_;
v_res_5387_ = v___x_5425_;
goto v___jp_5384_;
}
}
v___jp_5426_:
{
uint8_t v___x_5433_; 
v___x_5433_ = lean_nat_dec_le(v___y_5427_, v___y_5430_);
if (v___x_5433_ == 0)
{
lean_dec(v___y_5427_);
v___y_5415_ = v___y_5428_;
v___y_5416_ = v___y_5429_;
v___y_5417_ = v___y_5431_;
v_lower_5418_ = v___y_5432_;
v_upper_5419_ = v___y_5430_;
goto v___jp_5414_;
}
else
{
lean_dec(v___y_5430_);
v___y_5415_ = v___y_5428_;
v___y_5416_ = v___y_5429_;
v___y_5417_ = v___y_5431_;
v_lower_5418_ = v___y_5432_;
v_upper_5419_ = v___y_5427_;
goto v___jp_5414_;
}
}
v___jp_5434_:
{
uint8_t v___x_5440_; 
v___x_5440_ = lean_nat_dec_eq(v___y_5435_, v___y_5439_);
if (v___x_5440_ == 0)
{
lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; uint8_t v___x_5444_; 
lean_dec_ref(v___y_5438_);
lean_inc(v___y_5435_);
lean_inc_ref(v___y_5436_);
v___x_5441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5441_, 0, v___y_5436_);
lean_ctor_set(v___x_5441_, 1, v___y_5435_);
v___x_5442_ = lean_unsigned_to_nat(0u);
v___x_5443_ = lean_byte_array_size(v___y_5436_);
v___x_5444_ = lean_nat_dec_le(v___y_5439_, v___x_5442_);
if (v___x_5444_ == 0)
{
v___y_5427_ = v___y_5435_;
v___y_5428_ = v___y_5436_;
v___y_5429_ = v___y_5437_;
v___y_5430_ = v___x_5443_;
v___y_5431_ = v___x_5441_;
v___y_5432_ = v___y_5439_;
goto v___jp_5426_;
}
else
{
lean_dec(v___y_5439_);
v___y_5427_ = v___y_5435_;
v___y_5428_ = v___y_5436_;
v___y_5429_ = v___y_5437_;
v___y_5430_ = v___x_5443_;
v___y_5431_ = v___x_5441_;
v___y_5432_ = v___x_5442_;
goto v___jp_5426_;
}
}
else
{
lean_object* v___x_5445_; lean_object* v___x_5446_; 
lean_dec(v___y_5439_);
lean_dec_ref(v___y_5437_);
lean_dec_ref(v___y_5436_);
lean_dec(v___y_5435_);
v___x_5445_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5446_, 0, v___y_5438_);
lean_ctor_set(v___x_5446_, 1, v___x_5445_);
return v___x_5446_;
}
}
v___jp_5447_:
{
lean_object* v___x_5454_; uint8_t v___x_5455_; 
v___x_5454_ = lean_byte_array_size(v___y_5448_);
v___x_5455_ = lean_nat_dec_le(v___x_5454_, v___y_5453_);
if (v___x_5455_ == 0)
{
lean_dec(v___y_5450_);
v___y_5435_ = v___y_5453_;
v___y_5436_ = v___y_5448_;
v___y_5437_ = v___y_5449_;
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5452_;
goto v___jp_5434_;
}
else
{
uint8_t v___x_5456_; 
v___x_5456_ = lean_nat_dec_lt(v___y_5453_, v___y_5450_);
lean_dec(v___y_5450_);
if (v___x_5456_ == 0)
{
v___y_5435_ = v___y_5453_;
v___y_5436_ = v___y_5448_;
v___y_5437_ = v___y_5449_;
v___y_5438_ = v___y_5451_;
v___y_5439_ = v___y_5452_;
goto v___jp_5434_;
}
else
{
lean_object* v___x_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; 
lean_dec(v___y_5452_);
lean_dec_ref(v___y_5451_);
lean_dec_ref(v___y_5449_);
v___x_5457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5457_, 0, v___y_5448_);
lean_ctor_set(v___x_5457_, 1, v___y_5453_);
v___x_5458_ = lean_box(0);
v___x_5459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5459_, 0, v___x_5457_);
lean_ctor_set(v___x_5459_, 1, v___x_5458_);
return v___x_5459_;
}
}
}
v___jp_5460_:
{
uint8_t v___x_5467_; 
v___x_5467_ = lean_nat_dec_le(v___y_5465_, v___y_5466_);
if (v___x_5467_ == 0)
{
lean_dec(v___y_5466_);
lean_inc(v___y_5465_);
v___y_5448_ = v___y_5461_;
v___y_5449_ = v___y_5462_;
v___y_5450_ = v___y_5463_;
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___y_5465_;
goto v___jp_5447_;
}
else
{
lean_object* v___x_5468_; uint8_t v___x_5469_; 
v___x_5468_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5469_ = lean_nat_dec_lt(v___y_5466_, v___x_5468_);
if (v___x_5469_ == 0)
{
lean_dec(v___y_5466_);
lean_inc(v___y_5465_);
v___y_5448_ = v___y_5461_;
v___y_5449_ = v___y_5462_;
v___y_5450_ = v___y_5463_;
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___y_5465_;
goto v___jp_5447_;
}
else
{
size_t v___x_5470_; size_t v___x_5471_; size_t v___x_5472_; lean_object* v___x_5473_; 
v___x_5470_ = lean_usize_of_nat(v___y_5465_);
v___x_5471_ = lean_usize_of_nat(v___y_5466_);
lean_dec(v___y_5466_);
v___x_5472_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5461_, v___x_5470_, v___x_5471_);
v___x_5473_ = lean_usize_to_nat(v___x_5472_);
v___y_5448_ = v___y_5461_;
v___y_5449_ = v___y_5462_;
v___y_5450_ = v___y_5463_;
v___y_5451_ = v___y_5464_;
v___y_5452_ = v___y_5465_;
v___y_5453_ = v___x_5473_;
goto v___jp_5447_;
}
}
}
v___jp_5474_:
{
lean_object* v___x_5476_; lean_object* v___x_5477_; 
v___x_5476_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_ows___closed__1));
v___x_5477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5477_, 0, v_pos_5475_);
lean_ctor_set(v___x_5477_, 1, v___x_5476_);
return v___x_5477_;
}
v___jp_5481_:
{
lean_object* v_array_5484_; lean_object* v_idx_5485_; lean_object* v_stop_5486_; lean_object* v___x_5487_; uint8_t v___x_5488_; 
v_array_5484_ = lean_ctor_get(v_pos_5483_, 0);
lean_inc_ref(v_array_5484_);
v_idx_5485_ = lean_ctor_get(v_pos_5483_, 1);
lean_inc(v_idx_5485_);
v_stop_5486_ = lean_nat_add(v_idx_5485_, v_maxChunkExtValueLength_5480_);
v___x_5487_ = lean_byte_array_size(v_array_5484_);
v___x_5488_ = lean_nat_dec_le(v_stop_5486_, v___x_5487_);
if (v___x_5488_ == 0)
{
v___y_5461_ = v_array_5484_;
v___y_5462_ = v___y_5482_;
v___y_5463_ = v_stop_5486_;
v___y_5464_ = v_pos_5483_;
v___y_5465_ = v_idx_5485_;
v___y_5466_ = v___x_5487_;
goto v___jp_5460_;
}
else
{
lean_inc(v_stop_5486_);
v___y_5461_ = v_array_5484_;
v___y_5462_ = v___y_5482_;
v___y_5463_ = v_stop_5486_;
v___y_5464_ = v_pos_5483_;
v___y_5465_ = v_idx_5485_;
v___y_5466_ = v_stop_5486_;
goto v___jp_5460_;
}
}
v___jp_5489_:
{
lean_object* v___x_5494_; uint8_t v___x_5495_; 
v___x_5494_ = lean_byte_array_size(v_array_5492_);
v___x_5495_ = lean_nat_dec_lt(v_idx_5493_, v___x_5494_);
if (v___x_5495_ == 0)
{
lean_dec(v_idx_5493_);
lean_dec_ref(v_array_5492_);
v___y_5482_ = v___y_5490_;
v_pos_5483_ = v_pos_5491_;
goto v___jp_5481_;
}
else
{
uint8_t v___x_5496_; uint8_t v___x_5497_; uint8_t v___x_5498_; 
v___x_5496_ = lean_byte_array_fget(v_array_5492_, v_idx_5493_);
lean_dec(v_idx_5493_);
lean_dec_ref(v_array_5492_);
v___x_5497_ = 34;
v___x_5498_ = lean_uint8_dec_eq(v___x_5496_, v___x_5497_);
if (v___x_5498_ == 0)
{
v___y_5482_ = v___y_5490_;
v_pos_5483_ = v_pos_5491_;
goto v___jp_5481_;
}
else
{
lean_object* v___x_5499_; 
v___x_5499_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseQuotedString(v_maxChunkExtValueLength_5480_, v_pos_5491_);
if (lean_ptr_tag(v___x_5499_) == 0)
{
lean_object* v_pos_5500_; lean_object* v_res_5501_; lean_object* v___x_5503_; uint8_t v_isShared_5504_; uint8_t v_isSharedCheck_5513_; 
v_pos_5500_ = lean_ctor_get(v___x_5499_, 0);
v_res_5501_ = lean_ctor_get(v___x_5499_, 1);
v_isSharedCheck_5513_ = !lean_is_exclusive(v___x_5499_);
if (v_isSharedCheck_5513_ == 0)
{
v___x_5503_ = v___x_5499_;
v_isShared_5504_ = v_isSharedCheck_5513_;
goto v_resetjp_5502_;
}
else
{
lean_inc(v_res_5501_);
lean_inc(v_pos_5500_);
lean_dec(v___x_5499_);
v___x_5503_ = lean_box(0);
v_isShared_5504_ = v_isSharedCheck_5513_;
goto v_resetjp_5502_;
}
v_resetjp_5502_:
{
uint8_t v___x_5505_; 
v___x_5505_ = lean_string_validate_utf8(v_res_5501_);
if (v___x_5505_ == 0)
{
lean_del_object(v___x_5503_);
lean_dec(v_res_5501_);
lean_dec_ref(v___y_5490_);
v___y_5381_ = v_pos_5500_;
goto v___jp_5380_;
}
else
{
lean_object* v___x_5506_; lean_object* v___x_5507_; 
v___x_5506_ = lean_string_from_utf8_unchecked(v_res_5501_);
v___x_5507_ = l_Std_Http_Chunk_ExtensionValue_ofString_x3f(v___x_5506_);
if (!lean_is_scalar(v___x_5507_))
{
lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5511_; 
v___x_5508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5508_, 0, v___y_5490_);
lean_ctor_set(v___x_5508_, 1, v___x_5507_);
v___x_5509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5509_, 0, v___x_5508_);
if (v_isShared_5504_ == 0)
{
lean_ctor_set(v___x_5503_, 1, v___x_5509_);
v___x_5511_ = v___x_5503_;
goto v_reusejp_5510_;
}
else
{
lean_object* v_reuseFailAlloc_5512_; 
v_reuseFailAlloc_5512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5512_, 0, v_pos_5500_);
lean_ctor_set(v_reuseFailAlloc_5512_, 1, v___x_5509_);
v___x_5511_ = v_reuseFailAlloc_5512_;
goto v_reusejp_5510_;
}
v_reusejp_5510_:
{
return v___x_5511_;
}
}
else
{
lean_del_object(v___x_5503_);
lean_dec_ref(v___y_5490_);
v___y_5381_ = v_pos_5500_;
goto v___jp_5380_;
}
}
}
}
else
{
lean_object* v_pos_5514_; lean_object* v_err_5515_; lean_object* v___x_5517_; uint8_t v_isShared_5518_; uint8_t v_isSharedCheck_5522_; 
lean_dec_ref(v___y_5490_);
v_pos_5514_ = lean_ctor_get(v___x_5499_, 0);
v_err_5515_ = lean_ctor_get(v___x_5499_, 1);
v_isSharedCheck_5522_ = !lean_is_exclusive(v___x_5499_);
if (v_isSharedCheck_5522_ == 0)
{
v___x_5517_ = v___x_5499_;
v_isShared_5518_ = v_isSharedCheck_5522_;
goto v_resetjp_5516_;
}
else
{
lean_inc(v_err_5515_);
lean_inc(v_pos_5514_);
lean_dec(v___x_5499_);
v___x_5517_ = lean_box(0);
v_isShared_5518_ = v_isSharedCheck_5522_;
goto v_resetjp_5516_;
}
v_resetjp_5516_:
{
lean_object* v___x_5520_; 
if (v_isShared_5518_ == 0)
{
v___x_5520_ = v___x_5517_;
goto v_reusejp_5519_;
}
else
{
lean_object* v_reuseFailAlloc_5521_; 
v_reuseFailAlloc_5521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5521_, 0, v_pos_5514_);
lean_ctor_set(v_reuseFailAlloc_5521_, 1, v_err_5515_);
v___x_5520_ = v_reuseFailAlloc_5521_;
goto v_reusejp_5519_;
}
v_reusejp_5519_:
{
return v___x_5520_;
}
}
}
}
}
}
v___jp_5523_:
{
lean_object* v___x_5528_; uint8_t v___x_5529_; 
lean_inc(v___y_5527_);
lean_inc_ref(v___y_5525_);
v___x_5528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5528_, 0, v___y_5525_);
lean_ctor_set(v___x_5528_, 1, v___y_5527_);
v___x_5529_ = lean_nat_dec_lt(v___y_5527_, v___y_5524_);
lean_dec(v___y_5524_);
if (v___x_5529_ == 0)
{
v___y_5490_ = v___y_5526_;
v_pos_5491_ = v___x_5528_;
v_array_5492_ = v___y_5525_;
v_idx_5493_ = v___y_5527_;
goto v___jp_5489_;
}
else
{
uint8_t v___x_5530_; uint32_t v___x_5531_; uint32_t v___x_5532_; uint8_t v___x_5533_; 
v___x_5530_ = lean_byte_array_fget(v___y_5525_, v___y_5527_);
v___x_5531_ = lean_uint8_to_uint32(v___x_5530_);
v___x_5532_ = 32;
v___x_5533_ = lean_uint32_dec_eq(v___x_5531_, v___x_5532_);
if (v___x_5533_ == 0)
{
uint32_t v___x_5534_; uint8_t v___x_5535_; 
v___x_5534_ = 9;
v___x_5535_ = lean_uint32_dec_eq(v___x_5531_, v___x_5534_);
if (v___x_5535_ == 0)
{
v___y_5490_ = v___y_5526_;
v_pos_5491_ = v___x_5528_;
v_array_5492_ = v___y_5525_;
v_idx_5493_ = v___y_5527_;
goto v___jp_5489_;
}
else
{
lean_dec(v___y_5527_);
lean_dec_ref(v___y_5526_);
lean_dec_ref(v___y_5525_);
v_pos_5475_ = v___x_5528_;
goto v___jp_5474_;
}
}
else
{
lean_dec(v___y_5527_);
lean_dec_ref(v___y_5526_);
lean_dec_ref(v___y_5525_);
v_pos_5475_ = v___x_5528_;
goto v___jp_5474_;
}
}
}
v___jp_5536_:
{
uint8_t v___x_5542_; 
v___x_5542_ = lean_nat_dec_le(v___y_5538_, v___y_5541_);
if (v___x_5542_ == 0)
{
lean_dec(v___y_5540_);
v___y_5524_ = v___y_5538_;
v___y_5525_ = v___y_5537_;
v___y_5526_ = v___y_5539_;
v___y_5527_ = v___y_5541_;
goto v___jp_5523_;
}
else
{
uint8_t v___x_5543_; 
v___x_5543_ = lean_nat_dec_lt(v___y_5541_, v___y_5540_);
lean_dec(v___y_5540_);
if (v___x_5543_ == 0)
{
v___y_5524_ = v___y_5538_;
v___y_5525_ = v___y_5537_;
v___y_5526_ = v___y_5539_;
v___y_5527_ = v___y_5541_;
goto v___jp_5523_;
}
else
{
lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; 
lean_dec_ref(v___y_5539_);
lean_dec(v___y_5538_);
v___x_5544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5544_, 0, v___y_5537_);
lean_ctor_set(v___x_5544_, 1, v___y_5541_);
v___x_5545_ = lean_box(0);
v___x_5546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5546_, 0, v___x_5544_);
lean_ctor_set(v___x_5546_, 1, v___x_5545_);
return v___x_5546_;
}
}
}
v___jp_5547_:
{
uint8_t v___x_5555_; 
v___x_5555_ = lean_nat_dec_lt(v___y_5552_, v___y_5554_);
lean_dec(v___y_5552_);
if (v___x_5555_ == 0)
{
lean_dec(v___y_5554_);
v___y_5537_ = v___y_5549_;
v___y_5538_ = v___y_5548_;
v___y_5539_ = v___y_5551_;
v___y_5540_ = v___y_5553_;
v___y_5541_ = v___y_5550_;
goto v___jp_5536_;
}
else
{
lean_object* v___x_5556_; uint8_t v___x_5557_; 
v___x_5556_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5557_ = lean_nat_dec_lt(v___y_5554_, v___x_5556_);
if (v___x_5557_ == 0)
{
lean_dec(v___y_5554_);
v___y_5537_ = v___y_5549_;
v___y_5538_ = v___y_5548_;
v___y_5539_ = v___y_5551_;
v___y_5540_ = v___y_5553_;
v___y_5541_ = v___y_5550_;
goto v___jp_5536_;
}
else
{
size_t v___x_5558_; size_t v___x_5559_; size_t v___x_5560_; lean_object* v___x_5561_; 
v___x_5558_ = lean_usize_of_nat(v___y_5550_);
lean_dec(v___y_5550_);
v___x_5559_ = lean_usize_of_nat(v___y_5554_);
lean_dec(v___y_5554_);
v___x_5560_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5549_, v___x_5558_, v___x_5559_);
v___x_5561_ = lean_usize_to_nat(v___x_5560_);
v___y_5537_ = v___y_5549_;
v___y_5538_ = v___y_5548_;
v___y_5539_ = v___y_5551_;
v___y_5540_ = v___y_5553_;
v___y_5541_ = v___x_5561_;
goto v___jp_5536_;
}
}
}
v___jp_5562_:
{
lean_object* v___x_5568_; uint8_t v___x_5569_; 
v___x_5568_ = lean_byte_array_size(v_array_5566_);
v___x_5569_ = lean_nat_dec_lt(v_idx_5567_, v___x_5568_);
if (v___x_5569_ == 0)
{
lean_object* v___x_5570_; lean_object* v___x_5571_; 
lean_dec(v_idx_5567_);
lean_dec_ref(v_array_5566_);
lean_dec_ref(v___y_5564_);
lean_dec_ref(v___y_5563_);
v___x_5570_ = lean_box(0);
v___x_5571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5571_, 0, v_pos_5565_);
lean_ctor_set(v___x_5571_, 1, v___x_5570_);
return v___x_5571_;
}
else
{
uint8_t v___x_5572_; uint8_t v_got_5573_; uint8_t v___x_5574_; 
lean_dec_ref(v_pos_5565_);
v___x_5572_ = 61;
v_got_5573_ = lean_byte_array_fget(v_array_5566_, v_idx_5567_);
v___x_5574_ = lean_uint8_dec_eq(v_got_5573_, v___x_5572_);
if (v___x_5574_ == 0)
{
lean_dec(v_idx_5567_);
lean_dec_ref(v_array_5566_);
v___y_5374_ = v___y_5563_;
v_pos_5375_ = v___y_5564_;
goto v___jp_5373_;
}
else
{
lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v_stop_5577_; uint8_t v___x_5578_; 
lean_dec_ref(v___y_5564_);
v___x_5575_ = lean_unsigned_to_nat(1u);
v___x_5576_ = lean_nat_add(v_idx_5567_, v___x_5575_);
v_stop_5577_ = lean_nat_add(v___x_5576_, v_maxSpaceSequence_5478_);
v___x_5578_ = lean_nat_dec_le(v_stop_5577_, v___x_5568_);
if (v___x_5578_ == 0)
{
v___y_5548_ = v___x_5568_;
v___y_5549_ = v_array_5566_;
v___y_5550_ = v___x_5576_;
v___y_5551_ = v___y_5563_;
v___y_5552_ = v_idx_5567_;
v___y_5553_ = v_stop_5577_;
v___y_5554_ = v___x_5568_;
goto v___jp_5547_;
}
else
{
lean_inc(v_stop_5577_);
v___y_5548_ = v___x_5568_;
v___y_5549_ = v_array_5566_;
v___y_5550_ = v___x_5576_;
v___y_5551_ = v___y_5563_;
v___y_5552_ = v_idx_5567_;
v___y_5553_ = v_stop_5577_;
v___y_5554_ = v_stop_5577_;
goto v___jp_5547_;
}
}
}
}
v___jp_5579_:
{
lean_object* v___x_5584_; lean_object* v___x_5585_; uint8_t v___x_5586_; 
lean_inc(v___y_5582_);
lean_inc_ref(v___y_5583_);
v___x_5584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5584_, 0, v___y_5583_);
lean_ctor_set(v___x_5584_, 1, v___y_5582_);
v___x_5585_ = lean_byte_array_size(v___y_5583_);
v___x_5586_ = lean_nat_dec_lt(v___y_5582_, v___x_5585_);
if (v___x_5586_ == 0)
{
v___y_5563_ = v___y_5581_;
v___y_5564_ = v___y_5580_;
v_pos_5565_ = v___x_5584_;
v_array_5566_ = v___y_5583_;
v_idx_5567_ = v___y_5582_;
goto v___jp_5562_;
}
else
{
uint8_t v___x_5587_; uint32_t v___x_5588_; uint32_t v___x_5589_; uint8_t v___x_5590_; 
v___x_5587_ = lean_byte_array_fget(v___y_5583_, v___y_5582_);
v___x_5588_ = lean_uint8_to_uint32(v___x_5587_);
v___x_5589_ = 32;
v___x_5590_ = lean_uint32_dec_eq(v___x_5588_, v___x_5589_);
if (v___x_5590_ == 0)
{
uint32_t v___x_5591_; uint8_t v___x_5592_; 
v___x_5591_ = 9;
v___x_5592_ = lean_uint32_dec_eq(v___x_5588_, v___x_5591_);
if (v___x_5592_ == 0)
{
v___y_5563_ = v___y_5581_;
v___y_5564_ = v___y_5580_;
v_pos_5565_ = v___x_5584_;
v_array_5566_ = v___y_5583_;
v_idx_5567_ = v___y_5582_;
goto v___jp_5562_;
}
else
{
lean_dec_ref_known(v___x_5584_, 2);
lean_dec_ref(v___y_5583_);
lean_dec(v___y_5582_);
v___y_5374_ = v___y_5581_;
v_pos_5375_ = v___y_5580_;
goto v___jp_5373_;
}
}
else
{
lean_dec_ref_known(v___x_5584_, 2);
lean_dec_ref(v___y_5583_);
lean_dec(v___y_5582_);
v___y_5374_ = v___y_5581_;
v_pos_5375_ = v___y_5580_;
goto v___jp_5373_;
}
}
}
v___jp_5593_:
{
lean_object* v___x_5599_; uint8_t v___x_5600_; 
v___x_5599_ = lean_byte_array_size(v___y_5597_);
v___x_5600_ = lean_nat_dec_le(v___x_5599_, v___y_5598_);
if (v___x_5600_ == 0)
{
lean_dec(v___y_5596_);
v___y_5580_ = v___y_5595_;
v___y_5581_ = v___y_5594_;
v___y_5582_ = v___y_5598_;
v___y_5583_ = v___y_5597_;
goto v___jp_5579_;
}
else
{
uint8_t v___x_5601_; 
v___x_5601_ = lean_nat_dec_lt(v___y_5598_, v___y_5596_);
lean_dec(v___y_5596_);
if (v___x_5601_ == 0)
{
v___y_5580_ = v___y_5595_;
v___y_5581_ = v___y_5594_;
v___y_5582_ = v___y_5598_;
v___y_5583_ = v___y_5597_;
goto v___jp_5579_;
}
else
{
lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; 
lean_dec_ref(v___y_5595_);
lean_dec_ref(v___y_5594_);
v___x_5602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5602_, 0, v___y_5597_);
lean_ctor_set(v___x_5602_, 1, v___y_5598_);
v___x_5603_ = lean_box(0);
v___x_5604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5604_, 0, v___x_5602_);
lean_ctor_set(v___x_5604_, 1, v___x_5603_);
return v___x_5604_;
}
}
}
v___jp_5605_:
{
uint8_t v___x_5612_; 
v___x_5612_ = lean_nat_dec_le(v___y_5609_, v___y_5611_);
if (v___x_5612_ == 0)
{
lean_dec(v___y_5611_);
v___y_5594_ = v___y_5607_;
v___y_5595_ = v___y_5606_;
v___y_5596_ = v___y_5608_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___y_5609_;
goto v___jp_5593_;
}
else
{
lean_object* v___x_5613_; uint8_t v___x_5614_; 
v___x_5613_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5614_ = lean_nat_dec_lt(v___y_5611_, v___x_5613_);
if (v___x_5614_ == 0)
{
lean_dec(v___y_5611_);
v___y_5594_ = v___y_5607_;
v___y_5595_ = v___y_5606_;
v___y_5596_ = v___y_5608_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___y_5609_;
goto v___jp_5593_;
}
else
{
size_t v___x_5615_; size_t v___x_5616_; size_t v___x_5617_; lean_object* v___x_5618_; 
v___x_5615_ = lean_usize_of_nat(v___y_5609_);
lean_dec(v___y_5609_);
v___x_5616_ = lean_usize_of_nat(v___y_5611_);
lean_dec(v___y_5611_);
v___x_5617_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5610_, v___x_5615_, v___x_5616_);
v___x_5618_ = lean_usize_to_nat(v___x_5617_);
v___y_5594_ = v___y_5607_;
v___y_5595_ = v___y_5606_;
v___y_5596_ = v___y_5608_;
v___y_5597_ = v___y_5610_;
v___y_5598_ = v___x_5618_;
goto v___jp_5593_;
}
}
}
v___jp_5619_:
{
lean_object* v___x_5622_; 
v___x_5622_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_liftOption___redArg(v_res_5621_, v_pos_5620_);
lean_dec(v_res_5621_);
if (lean_ptr_tag(v___x_5622_) == 0)
{
lean_object* v_pos_5623_; lean_object* v_res_5624_; lean_object* v___x_5626_; uint8_t v_isShared_5627_; uint8_t v_isSharedCheck_5639_; 
v_pos_5623_ = lean_ctor_get(v___x_5622_, 0);
v_res_5624_ = lean_ctor_get(v___x_5622_, 1);
v_isSharedCheck_5639_ = !lean_is_exclusive(v___x_5622_);
if (v_isSharedCheck_5639_ == 0)
{
v___x_5626_ = v___x_5622_;
v_isShared_5627_ = v_isSharedCheck_5639_;
goto v_resetjp_5625_;
}
else
{
lean_inc(v_res_5624_);
lean_inc(v_pos_5623_);
lean_dec(v___x_5622_);
v___x_5626_ = lean_box(0);
v_isShared_5627_ = v_isSharedCheck_5639_;
goto v_resetjp_5625_;
}
v_resetjp_5625_:
{
lean_object* v___x_5628_; 
v___x_5628_ = l_Std_Http_Chunk_ExtensionName_ofString_x3f(v_res_5624_);
if (lean_obj_tag(v___x_5628_) == 1)
{
lean_object* v_val_5629_; lean_object* v_array_5630_; lean_object* v_idx_5631_; lean_object* v_stop_5632_; lean_object* v___x_5633_; uint8_t v___x_5634_; 
lean_del_object(v___x_5626_);
v_val_5629_ = lean_ctor_get(v___x_5628_, 0);
lean_inc(v_val_5629_);
lean_dec_ref_known(v___x_5628_, 1);
v_array_5630_ = lean_ctor_get(v_pos_5623_, 0);
lean_inc_ref(v_array_5630_);
v_idx_5631_ = lean_ctor_get(v_pos_5623_, 1);
lean_inc(v_idx_5631_);
v_stop_5632_ = lean_nat_add(v_idx_5631_, v_maxSpaceSequence_5478_);
v___x_5633_ = lean_byte_array_size(v_array_5630_);
v___x_5634_ = lean_nat_dec_le(v_stop_5632_, v___x_5633_);
if (v___x_5634_ == 0)
{
v___y_5606_ = v_pos_5623_;
v___y_5607_ = v_val_5629_;
v___y_5608_ = v_stop_5632_;
v___y_5609_ = v_idx_5631_;
v___y_5610_ = v_array_5630_;
v___y_5611_ = v___x_5633_;
goto v___jp_5605_;
}
else
{
lean_inc(v_stop_5632_);
v___y_5606_ = v_pos_5623_;
v___y_5607_ = v_val_5629_;
v___y_5608_ = v_stop_5632_;
v___y_5609_ = v_idx_5631_;
v___y_5610_ = v_array_5630_;
v___y_5611_ = v_stop_5632_;
goto v___jp_5605_;
}
}
else
{
lean_object* v___x_5635_; lean_object* v___x_5637_; 
lean_dec(v___x_5628_);
v___x_5635_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__3));
if (v_isShared_5627_ == 0)
{
lean_ctor_set_tag(v___x_5626_, 1);
lean_ctor_set(v___x_5626_, 1, v___x_5635_);
v___x_5637_ = v___x_5626_;
goto v_reusejp_5636_;
}
else
{
lean_object* v_reuseFailAlloc_5638_; 
v_reuseFailAlloc_5638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5638_, 0, v_pos_5623_);
lean_ctor_set(v_reuseFailAlloc_5638_, 1, v___x_5635_);
v___x_5637_ = v_reuseFailAlloc_5638_;
goto v_reusejp_5636_;
}
v_reusejp_5636_:
{
return v___x_5637_;
}
}
}
}
else
{
lean_object* v_pos_5640_; lean_object* v_err_5641_; lean_object* v___x_5643_; uint8_t v_isShared_5644_; uint8_t v_isSharedCheck_5648_; 
v_pos_5640_ = lean_ctor_get(v___x_5622_, 0);
v_err_5641_ = lean_ctor_get(v___x_5622_, 1);
v_isSharedCheck_5648_ = !lean_is_exclusive(v___x_5622_);
if (v_isSharedCheck_5648_ == 0)
{
v___x_5643_ = v___x_5622_;
v_isShared_5644_ = v_isSharedCheck_5648_;
goto v_resetjp_5642_;
}
else
{
lean_inc(v_err_5641_);
lean_inc(v_pos_5640_);
lean_dec(v___x_5622_);
v___x_5643_ = lean_box(0);
v_isShared_5644_ = v_isSharedCheck_5648_;
goto v_resetjp_5642_;
}
v_resetjp_5642_:
{
lean_object* v___x_5646_; 
if (v_isShared_5644_ == 0)
{
v___x_5646_ = v___x_5643_;
goto v_reusejp_5645_;
}
else
{
lean_object* v_reuseFailAlloc_5647_; 
v_reuseFailAlloc_5647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5647_, 0, v_pos_5640_);
lean_ctor_set(v_reuseFailAlloc_5647_, 1, v_err_5641_);
v___x_5646_ = v_reuseFailAlloc_5647_;
goto v_reusejp_5645_;
}
v_reusejp_5645_:
{
return v___x_5646_;
}
}
}
}
v___jp_5649_:
{
lean_object* v___x_5654_; lean_object* v___x_5655_; uint8_t v___x_5656_; 
v___x_5654_ = l_ByteArray_toByteSlice(v___y_5651_, v_lower_5652_, v_upper_5653_);
v___x_5655_ = l_ByteSlice_toByteArray(v___x_5654_);
lean_dec_ref(v___x_5654_);
v___x_5656_ = lean_string_validate_utf8(v___x_5655_);
if (v___x_5656_ == 0)
{
lean_object* v___x_5657_; 
lean_dec_ref(v___x_5655_);
v___x_5657_ = lean_box(0);
v_pos_5620_ = v___y_5650_;
v_res_5621_ = v___x_5657_;
goto v___jp_5619_;
}
else
{
lean_object* v___x_5658_; lean_object* v___x_5659_; 
v___x_5658_ = lean_string_from_utf8_unchecked(v___x_5655_);
v___x_5659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5659_, 0, v___x_5658_);
v_pos_5620_ = v___y_5650_;
v_res_5621_ = v___x_5659_;
goto v___jp_5619_;
}
}
v___jp_5660_:
{
uint8_t v___x_5666_; 
v___x_5666_ = lean_nat_dec_le(v___y_5661_, v___y_5664_);
if (v___x_5666_ == 0)
{
lean_dec(v___y_5661_);
v___y_5650_ = v___y_5663_;
v___y_5651_ = v___y_5662_;
v_lower_5652_ = v___y_5665_;
v_upper_5653_ = v___y_5664_;
goto v___jp_5649_;
}
else
{
lean_dec(v___y_5664_);
v___y_5650_ = v___y_5663_;
v___y_5651_ = v___y_5662_;
v_lower_5652_ = v___y_5665_;
v_upper_5653_ = v___y_5661_;
goto v___jp_5649_;
}
}
v___jp_5667_:
{
uint8_t v___x_5672_; 
v___x_5672_ = lean_nat_dec_eq(v___y_5670_, v___y_5668_);
if (v___x_5672_ == 0)
{
lean_object* v___x_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; uint8_t v___x_5676_; 
lean_dec_ref(v___y_5669_);
lean_inc(v___y_5670_);
lean_inc_ref(v___y_5671_);
v___x_5673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5673_, 0, v___y_5671_);
lean_ctor_set(v___x_5673_, 1, v___y_5670_);
v___x_5674_ = lean_unsigned_to_nat(0u);
v___x_5675_ = lean_byte_array_size(v___y_5671_);
v___x_5676_ = lean_nat_dec_le(v___y_5668_, v___x_5674_);
if (v___x_5676_ == 0)
{
v___y_5661_ = v___y_5670_;
v___y_5662_ = v___y_5671_;
v___y_5663_ = v___x_5673_;
v___y_5664_ = v___x_5675_;
v___y_5665_ = v___y_5668_;
goto v___jp_5660_;
}
else
{
lean_dec(v___y_5668_);
v___y_5661_ = v___y_5670_;
v___y_5662_ = v___y_5671_;
v___y_5663_ = v___x_5673_;
v___y_5664_ = v___x_5675_;
v___y_5665_ = v___x_5674_;
goto v___jp_5660_;
}
}
else
{
lean_object* v___x_5677_; lean_object* v___x_5678_; 
lean_dec_ref(v___y_5671_);
lean_dec(v___y_5670_);
lean_dec(v___y_5668_);
v___x_5677_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_takeRunUpTo1___closed__1));
v___x_5678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5678_, 0, v___y_5669_);
lean_ctor_set(v___x_5678_, 1, v___x_5677_);
return v___x_5678_;
}
}
v___jp_5679_:
{
lean_object* v___x_5685_; uint8_t v___x_5686_; 
v___x_5685_ = lean_byte_array_size(v___y_5683_);
v___x_5686_ = lean_nat_dec_le(v___x_5685_, v___y_5684_);
if (v___x_5686_ == 0)
{
lean_dec(v___y_5680_);
v___y_5668_ = v___y_5681_;
v___y_5669_ = v___y_5682_;
v___y_5670_ = v___y_5684_;
v___y_5671_ = v___y_5683_;
goto v___jp_5667_;
}
else
{
uint8_t v___x_5687_; 
v___x_5687_ = lean_nat_dec_lt(v___y_5684_, v___y_5680_);
lean_dec(v___y_5680_);
if (v___x_5687_ == 0)
{
v___y_5668_ = v___y_5681_;
v___y_5669_ = v___y_5682_;
v___y_5670_ = v___y_5684_;
v___y_5671_ = v___y_5683_;
goto v___jp_5667_;
}
else
{
lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; 
lean_dec_ref(v___y_5682_);
lean_dec(v___y_5681_);
v___x_5688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5688_, 0, v___y_5683_);
lean_ctor_set(v___x_5688_, 1, v___y_5684_);
v___x_5689_ = lean_box(0);
v___x_5690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5690_, 0, v___x_5688_);
lean_ctor_set(v___x_5690_, 1, v___x_5689_);
return v___x_5690_;
}
}
}
v___jp_5691_:
{
uint8_t v___x_5697_; 
v___x_5697_ = lean_nat_dec_le(v___y_5693_, v___y_5696_);
if (v___x_5697_ == 0)
{
lean_dec(v___y_5696_);
lean_inc(v___y_5693_);
v___y_5680_ = v___y_5692_;
v___y_5681_ = v___y_5693_;
v___y_5682_ = v___y_5694_;
v___y_5683_ = v___y_5695_;
v___y_5684_ = v___y_5693_;
goto v___jp_5679_;
}
else
{
lean_object* v___x_5698_; uint8_t v___x_5699_; 
v___x_5698_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5699_ = lean_nat_dec_lt(v___y_5696_, v___x_5698_);
if (v___x_5699_ == 0)
{
lean_dec(v___y_5696_);
lean_inc(v___y_5693_);
v___y_5680_ = v___y_5692_;
v___y_5681_ = v___y_5693_;
v___y_5682_ = v___y_5694_;
v___y_5683_ = v___y_5695_;
v___y_5684_ = v___y_5693_;
goto v___jp_5679_;
}
else
{
size_t v___x_5700_; size_t v___x_5701_; size_t v___x_5702_; lean_object* v___x_5703_; 
v___x_5700_ = lean_usize_of_nat(v___y_5693_);
v___x_5701_ = lean_usize_of_nat(v___y_5696_);
lean_dec(v___y_5696_);
v___x_5702_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseMethod_unrecognized_spec__0___redArg(v___y_5695_, v___x_5700_, v___x_5701_);
v___x_5703_ = lean_usize_to_nat(v___x_5702_);
v___y_5680_ = v___y_5692_;
v___y_5681_ = v___y_5693_;
v___y_5682_ = v___y_5694_;
v___y_5683_ = v___y_5695_;
v___y_5684_ = v___x_5703_;
goto v___jp_5679_;
}
}
}
v___jp_5704_:
{
lean_object* v_stop_5708_; lean_object* v___x_5709_; uint8_t v___x_5710_; 
v_stop_5708_ = lean_nat_add(v_idx_5707_, v_maxChunkExtNameLength_5479_);
v___x_5709_ = lean_byte_array_size(v_array_5706_);
v___x_5710_ = lean_nat_dec_le(v_stop_5708_, v___x_5709_);
if (v___x_5710_ == 0)
{
v___y_5692_ = v_stop_5708_;
v___y_5693_ = v_idx_5707_;
v___y_5694_ = v_pos_5705_;
v___y_5695_ = v_array_5706_;
v___y_5696_ = v___x_5709_;
goto v___jp_5691_;
}
else
{
lean_inc(v_stop_5708_);
v___y_5692_ = v_stop_5708_;
v___y_5693_ = v_idx_5707_;
v___y_5694_ = v_pos_5705_;
v___y_5695_ = v_array_5706_;
v___y_5696_ = v_stop_5708_;
goto v___jp_5691_;
}
}
v___jp_5711_:
{
lean_object* v___x_5715_; uint8_t v___x_5716_; 
lean_inc(v___y_5714_);
lean_inc_ref(v___y_5713_);
v___x_5715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5715_, 0, v___y_5713_);
lean_ctor_set(v___x_5715_, 1, v___y_5714_);
v___x_5716_ = lean_nat_dec_lt(v___y_5714_, v___y_5712_);
lean_dec(v___y_5712_);
if (v___x_5716_ == 0)
{
v_pos_5705_ = v___x_5715_;
v_array_5706_ = v___y_5713_;
v_idx_5707_ = v___y_5714_;
goto v___jp_5704_;
}
else
{
uint8_t v___x_5717_; uint32_t v___x_5718_; uint32_t v___x_5719_; uint8_t v___x_5720_; 
v___x_5717_ = lean_byte_array_fget(v___y_5713_, v___y_5714_);
v___x_5718_ = lean_uint8_to_uint32(v___x_5717_);
v___x_5719_ = 32;
v___x_5720_ = lean_uint32_dec_eq(v___x_5718_, v___x_5719_);
if (v___x_5720_ == 0)
{
uint32_t v___x_5721_; uint8_t v___x_5722_; 
v___x_5721_ = 9;
v___x_5722_ = lean_uint32_dec_eq(v___x_5718_, v___x_5721_);
if (v___x_5722_ == 0)
{
v_pos_5705_ = v___x_5715_;
v_array_5706_ = v___y_5713_;
v_idx_5707_ = v___y_5714_;
goto v___jp_5704_;
}
else
{
lean_dec(v___y_5714_);
lean_dec_ref(v___y_5713_);
v_pos_5370_ = v___x_5715_;
goto v___jp_5369_;
}
}
else
{
lean_dec(v___y_5714_);
lean_dec_ref(v___y_5713_);
v_pos_5370_ = v___x_5715_;
goto v___jp_5369_;
}
}
}
v___jp_5723_:
{
uint8_t v___x_5728_; 
v___x_5728_ = lean_nat_dec_le(v___y_5724_, v___y_5727_);
if (v___x_5728_ == 0)
{
lean_dec(v___y_5726_);
v___y_5712_ = v___y_5724_;
v___y_5713_ = v___y_5725_;
v___y_5714_ = v___y_5727_;
goto v___jp_5711_;
}
else
{
uint8_t v___x_5729_; 
v___x_5729_ = lean_nat_dec_lt(v___y_5727_, v___y_5726_);
lean_dec(v___y_5726_);
if (v___x_5729_ == 0)
{
v___y_5712_ = v___y_5724_;
v___y_5713_ = v___y_5725_;
v___y_5714_ = v___y_5727_;
goto v___jp_5711_;
}
else
{
lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; 
lean_dec(v___y_5724_);
v___x_5730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5730_, 0, v___y_5725_);
lean_ctor_set(v___x_5730_, 1, v___y_5727_);
v___x_5731_ = lean_box(0);
v___x_5732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5732_, 0, v___x_5730_);
lean_ctor_set(v___x_5732_, 1, v___x_5731_);
return v___x_5732_;
}
}
}
v___jp_5733_:
{
uint8_t v___x_5740_; 
v___x_5740_ = lean_nat_dec_lt(v___y_5738_, v___y_5739_);
lean_dec(v___y_5738_);
if (v___x_5740_ == 0)
{
lean_dec(v___y_5739_);
v___y_5724_ = v___y_5734_;
v___y_5725_ = v___y_5735_;
v___y_5726_ = v___y_5736_;
v___y_5727_ = v___y_5737_;
goto v___jp_5723_;
}
else
{
lean_object* v___x_5741_; uint8_t v___x_5742_; 
v___x_5741_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5742_ = lean_nat_dec_lt(v___y_5739_, v___x_5741_);
if (v___x_5742_ == 0)
{
lean_dec(v___y_5739_);
v___y_5724_ = v___y_5734_;
v___y_5725_ = v___y_5735_;
v___y_5726_ = v___y_5736_;
v___y_5727_ = v___y_5737_;
goto v___jp_5723_;
}
else
{
size_t v___x_5743_; size_t v___x_5744_; size_t v___x_5745_; lean_object* v___x_5746_; 
v___x_5743_ = lean_usize_of_nat(v___y_5737_);
lean_dec(v___y_5737_);
v___x_5744_ = lean_usize_of_nat(v___y_5739_);
lean_dec(v___y_5739_);
v___x_5745_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v___y_5735_, v___x_5743_, v___x_5744_);
v___x_5746_ = lean_usize_to_nat(v___x_5745_);
v___y_5724_ = v___y_5734_;
v___y_5725_ = v___y_5735_;
v___y_5726_ = v___y_5736_;
v___y_5727_ = v___x_5746_;
goto v___jp_5723_;
}
}
}
v_resetjp_5749_:
{
lean_object* v_pos_5753_; lean_object* v_idx_5754_; lean_object* v___y_5769_; lean_object* v_stop_5781_; lean_object* v___y_5783_; lean_object* v___y_5791_; lean_object* v___x_5799_; uint8_t v___x_5800_; 
v_stop_5781_ = lean_nat_add(v_idx_5748_, v_maxSpaceSequence_5478_);
v___x_5799_ = lean_byte_array_size(v_array_5747_);
v___x_5800_ = lean_nat_dec_le(v_stop_5781_, v___x_5799_);
if (v___x_5800_ == 0)
{
v___y_5791_ = v___x_5799_;
goto v___jp_5790_;
}
else
{
lean_inc(v_stop_5781_);
v___y_5791_ = v_stop_5781_;
goto v___jp_5790_;
}
v___jp_5752_:
{
lean_object* v___x_5755_; uint8_t v___x_5756_; 
v___x_5755_ = lean_byte_array_size(v_array_5747_);
v___x_5756_ = lean_nat_dec_lt(v_idx_5754_, v___x_5755_);
if (v___x_5756_ == 0)
{
lean_object* v___x_5757_; lean_object* v___x_5758_; 
lean_dec(v_idx_5754_);
lean_dec_ref(v_array_5747_);
v___x_5757_ = lean_box(0);
v___x_5758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5758_, 0, v_pos_5753_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
return v___x_5758_;
}
else
{
uint8_t v___x_5759_; uint8_t v_got_5760_; uint8_t v___x_5761_; 
v___x_5759_ = 59;
v_got_5760_ = lean_byte_array_fget(v_array_5747_, v_idx_5754_);
v___x_5761_ = lean_uint8_dec_eq(v_got_5760_, v___x_5759_);
if (v___x_5761_ == 0)
{
lean_object* v___x_5762_; lean_object* v___x_5763_; 
lean_dec(v_idx_5754_);
lean_dec_ref(v_array_5747_);
v___x_5762_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___closed__5));
v___x_5763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5763_, 0, v_pos_5753_);
lean_ctor_set(v___x_5763_, 1, v___x_5762_);
return v___x_5763_;
}
else
{
lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v_stop_5766_; uint8_t v___x_5767_; 
lean_dec_ref(v_pos_5753_);
v___x_5764_ = lean_unsigned_to_nat(1u);
v___x_5765_ = lean_nat_add(v_idx_5754_, v___x_5764_);
v_stop_5766_ = lean_nat_add(v___x_5765_, v_maxSpaceSequence_5478_);
v___x_5767_ = lean_nat_dec_le(v_stop_5766_, v___x_5755_);
if (v___x_5767_ == 0)
{
v___y_5734_ = v___x_5755_;
v___y_5735_ = v_array_5747_;
v___y_5736_ = v_stop_5766_;
v___y_5737_ = v___x_5765_;
v___y_5738_ = v_idx_5754_;
v___y_5739_ = v___x_5755_;
goto v___jp_5733_;
}
else
{
lean_inc(v_stop_5766_);
v___y_5734_ = v___x_5755_;
v___y_5735_ = v_array_5747_;
v___y_5736_ = v_stop_5766_;
v___y_5737_ = v___x_5765_;
v___y_5738_ = v_idx_5754_;
v___y_5739_ = v_stop_5766_;
goto v___jp_5733_;
}
}
}
}
v___jp_5768_:
{
lean_object* v___x_5771_; 
lean_inc(v___y_5769_);
lean_inc_ref(v_array_5747_);
if (v_isShared_5751_ == 0)
{
lean_ctor_set(v___x_5750_, 1, v___y_5769_);
v___x_5771_ = v___x_5750_;
goto v_reusejp_5770_;
}
else
{
lean_object* v_reuseFailAlloc_5780_; 
v_reuseFailAlloc_5780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5780_, 0, v_array_5747_);
lean_ctor_set(v_reuseFailAlloc_5780_, 1, v___y_5769_);
v___x_5771_ = v_reuseFailAlloc_5780_;
goto v_reusejp_5770_;
}
v_reusejp_5770_:
{
lean_object* v___x_5772_; uint8_t v___x_5773_; 
v___x_5772_ = lean_byte_array_size(v_array_5747_);
v___x_5773_ = lean_nat_dec_lt(v___y_5769_, v___x_5772_);
if (v___x_5773_ == 0)
{
v_pos_5753_ = v___x_5771_;
v_idx_5754_ = v___y_5769_;
goto v___jp_5752_;
}
else
{
uint8_t v___x_5774_; uint32_t v___x_5775_; uint32_t v___x_5776_; uint8_t v___x_5777_; 
v___x_5774_ = lean_byte_array_fget(v_array_5747_, v___y_5769_);
v___x_5775_ = lean_uint8_to_uint32(v___x_5774_);
v___x_5776_ = 32;
v___x_5777_ = lean_uint32_dec_eq(v___x_5775_, v___x_5776_);
if (v___x_5777_ == 0)
{
uint32_t v___x_5778_; uint8_t v___x_5779_; 
v___x_5778_ = 9;
v___x_5779_ = lean_uint32_dec_eq(v___x_5775_, v___x_5778_);
if (v___x_5779_ == 0)
{
v_pos_5753_ = v___x_5771_;
v_idx_5754_ = v___y_5769_;
goto v___jp_5752_;
}
else
{
lean_dec(v___y_5769_);
lean_dec_ref(v_array_5747_);
v_pos_5366_ = v___x_5771_;
goto v___jp_5365_;
}
}
else
{
lean_dec(v___y_5769_);
lean_dec_ref(v_array_5747_);
v_pos_5366_ = v___x_5771_;
goto v___jp_5365_;
}
}
}
}
v___jp_5782_:
{
lean_object* v___x_5784_; uint8_t v___x_5785_; 
v___x_5784_ = lean_byte_array_size(v_array_5747_);
v___x_5785_ = lean_nat_dec_le(v___x_5784_, v___y_5783_);
if (v___x_5785_ == 0)
{
lean_dec(v_stop_5781_);
v___y_5769_ = v___y_5783_;
goto v___jp_5768_;
}
else
{
uint8_t v___x_5786_; 
v___x_5786_ = lean_nat_dec_lt(v___y_5783_, v_stop_5781_);
lean_dec(v_stop_5781_);
if (v___x_5786_ == 0)
{
v___y_5769_ = v___y_5783_;
goto v___jp_5768_;
}
else
{
lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; 
lean_del_object(v___x_5750_);
v___x_5787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5787_, 0, v_array_5747_);
lean_ctor_set(v___x_5787_, 1, v___y_5783_);
v___x_5788_ = lean_box(0);
v___x_5789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5789_, 0, v___x_5787_);
lean_ctor_set(v___x_5789_, 1, v___x_5788_);
return v___x_5789_;
}
}
}
v___jp_5790_:
{
uint8_t v___x_5792_; 
v___x_5792_ = lean_nat_dec_le(v_idx_5748_, v___y_5791_);
if (v___x_5792_ == 0)
{
lean_dec(v___y_5791_);
v___y_5783_ = v_idx_5748_;
goto v___jp_5782_;
}
else
{
lean_object* v___x_5793_; uint8_t v___x_5794_; 
v___x_5793_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_5794_ = lean_nat_dec_lt(v___y_5791_, v___x_5793_);
if (v___x_5794_ == 0)
{
lean_dec(v___y_5791_);
v___y_5783_ = v_idx_5748_;
goto v___jp_5782_;
}
else
{
size_t v___x_5795_; size_t v___x_5796_; size_t v___x_5797_; lean_object* v___x_5798_; 
v___x_5795_ = lean_usize_of_nat(v_idx_5748_);
lean_dec(v_idx_5748_);
v___x_5796_ = lean_usize_of_nat(v___y_5791_);
lean_dec(v___y_5791_);
v___x_5797_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__1___redArg(v_array_5747_, v___x_5795_, v___x_5796_);
v___x_5798_ = lean_usize_to_nat(v___x_5797_);
v___y_5783_ = v___x_5798_;
goto v___jp_5782_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt___boxed(lean_object* v_limits_5802_, lean_object* v_a_5803_){
_start:
{
lean_object* v_res_5804_; 
v_res_5804_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5802_, v_a_5803_);
lean_dec_ref(v_limits_5802_);
return v_res_5804_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0(lean_object* v_limits_5805_, lean_object* v___y_5806_){
_start:
{
lean_object* v___x_5807_; 
v___x_5807_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseChunkExt(v_limits_5805_, v___y_5806_);
if (lean_ptr_tag(v___x_5807_) == 0)
{
lean_object* v_pos_5808_; lean_object* v_res_5809_; lean_object* v___x_5811_; uint8_t v_isShared_5812_; uint8_t v_isSharedCheck_5817_; 
v_pos_5808_ = lean_ctor_get(v___x_5807_, 0);
v_res_5809_ = lean_ctor_get(v___x_5807_, 1);
v_isSharedCheck_5817_ = !lean_is_exclusive(v___x_5807_);
if (v_isSharedCheck_5817_ == 0)
{
v___x_5811_ = v___x_5807_;
v_isShared_5812_ = v_isSharedCheck_5817_;
goto v_resetjp_5810_;
}
else
{
lean_inc(v_res_5809_);
lean_inc(v_pos_5808_);
lean_dec(v___x_5807_);
v___x_5811_ = lean_box(0);
v_isShared_5812_ = v_isSharedCheck_5817_;
goto v_resetjp_5810_;
}
v_resetjp_5810_:
{
lean_object* v___x_5813_; lean_object* v___x_5815_; 
v___x_5813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5813_, 0, v_res_5809_);
if (v_isShared_5812_ == 0)
{
lean_ctor_set(v___x_5811_, 1, v___x_5813_);
v___x_5815_ = v___x_5811_;
goto v_reusejp_5814_;
}
else
{
lean_object* v_reuseFailAlloc_5816_; 
v_reuseFailAlloc_5816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5816_, 0, v_pos_5808_);
lean_ctor_set(v_reuseFailAlloc_5816_, 1, v___x_5813_);
v___x_5815_ = v_reuseFailAlloc_5816_;
goto v_reusejp_5814_;
}
v_reusejp_5814_:
{
return v___x_5815_;
}
}
}
else
{
lean_object* v_pos_5818_; lean_object* v_err_5819_; lean_object* v___x_5821_; uint8_t v_isShared_5822_; uint8_t v_isSharedCheck_5826_; 
v_pos_5818_ = lean_ctor_get(v___x_5807_, 0);
v_err_5819_ = lean_ctor_get(v___x_5807_, 1);
v_isSharedCheck_5826_ = !lean_is_exclusive(v___x_5807_);
if (v_isSharedCheck_5826_ == 0)
{
v___x_5821_ = v___x_5807_;
v_isShared_5822_ = v_isSharedCheck_5826_;
goto v_resetjp_5820_;
}
else
{
lean_inc(v_err_5819_);
lean_inc(v_pos_5818_);
lean_dec(v___x_5807_);
v___x_5821_ = lean_box(0);
v_isShared_5822_ = v_isSharedCheck_5826_;
goto v_resetjp_5820_;
}
v_resetjp_5820_:
{
lean_object* v___x_5824_; 
if (v_isShared_5822_ == 0)
{
v___x_5824_ = v___x_5821_;
goto v_reusejp_5823_;
}
else
{
lean_object* v_reuseFailAlloc_5825_; 
v_reuseFailAlloc_5825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5825_, 0, v_pos_5818_);
lean_ctor_set(v_reuseFailAlloc_5825_, 1, v_err_5819_);
v___x_5824_ = v_reuseFailAlloc_5825_;
goto v_reusejp_5823_;
}
v_reusejp_5823_:
{
return v___x_5824_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed(lean_object* v_limits_5827_, lean_object* v___y_5828_){
_start:
{
lean_object* v_res_5829_; 
v_res_5829_ = l_Std_Http_Protocol_H1_parseChunkSize___lam__0(v_limits_5827_, v___y_5828_);
lean_dec_ref(v_limits_5827_);
return v_res_5829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(lean_object* v_as_5830_, size_t v_i_5831_, size_t v_stop_5832_, lean_object* v_b_5833_){
_start:
{
lean_object* v___y_5835_; uint8_t v___x_5839_; 
v___x_5839_ = lean_usize_dec_eq(v_i_5831_, v_stop_5832_);
if (v___x_5839_ == 0)
{
lean_object* v___x_5840_; 
v___x_5840_ = lean_array_uget_borrowed(v_as_5830_, v_i_5831_);
if (!lean_is_scalar(v___x_5840_))
{
lean_object* v_val_5841_; lean_object* v___x_5842_; 
v_val_5841_ = lean_ctor_get(v___x_5840_, 0);
lean_inc(v_val_5841_);
v___x_5842_ = lean_array_push(v_b_5833_, v_val_5841_);
v___y_5835_ = v___x_5842_;
goto v___jp_5834_;
}
else
{
v___y_5835_ = v_b_5833_;
goto v___jp_5834_;
}
}
else
{
return v_b_5833_;
}
v___jp_5834_:
{
size_t v___x_5836_; size_t v___x_5837_; 
v___x_5836_ = ((size_t)1ULL);
v___x_5837_ = lean_usize_add(v_i_5831_, v___x_5836_);
v_i_5831_ = v___x_5837_;
v_b_5833_ = v___y_5835_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0___boxed(lean_object* v_as_5843_, lean_object* v_i_5844_, lean_object* v_stop_5845_, lean_object* v_b_5846_){
_start:
{
size_t v_i_boxed_5847_; size_t v_stop_boxed_5848_; lean_object* v_res_5849_; 
v_i_boxed_5847_ = lean_unbox_usize(v_i_5844_);
lean_dec(v_i_5844_);
v_stop_boxed_5848_ = lean_unbox_usize(v_stop_5845_);
lean_dec(v_stop_5845_);
v_res_5849_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5843_, v_i_boxed_5847_, v_stop_boxed_5848_, v_b_5846_);
lean_dec_ref(v_as_5843_);
return v_res_5849_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(lean_object* v_as_5852_, lean_object* v_start_5853_, lean_object* v_stop_5854_){
_start:
{
lean_object* v___x_5855_; uint8_t v___x_5856_; 
v___x_5855_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___closed__0));
v___x_5856_ = lean_nat_dec_lt(v_start_5853_, v_stop_5854_);
if (v___x_5856_ == 0)
{
return v___x_5855_;
}
else
{
lean_object* v___x_5857_; uint8_t v___x_5858_; 
v___x_5857_ = lean_array_get_size(v_as_5852_);
v___x_5858_ = lean_nat_dec_le(v_stop_5854_, v___x_5857_);
if (v___x_5858_ == 0)
{
uint8_t v___x_5859_; 
v___x_5859_ = lean_nat_dec_lt(v_start_5853_, v___x_5857_);
if (v___x_5859_ == 0)
{
return v___x_5855_;
}
else
{
size_t v___x_5860_; size_t v___x_5861_; lean_object* v___x_5862_; 
v___x_5860_ = lean_usize_of_nat(v_start_5853_);
v___x_5861_ = lean_usize_of_nat(v___x_5857_);
v___x_5862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5852_, v___x_5860_, v___x_5861_, v___x_5855_);
return v___x_5862_;
}
}
else
{
size_t v___x_5863_; size_t v___x_5864_; lean_object* v___x_5865_; 
v___x_5863_ = lean_usize_of_nat(v_start_5853_);
v___x_5864_ = lean_usize_of_nat(v_stop_5854_);
v___x_5865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0_spec__0(v_as_5852_, v___x_5863_, v___x_5864_, v___x_5855_);
return v___x_5865_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0___boxed(lean_object* v_as_5866_, lean_object* v_start_5867_, lean_object* v_stop_5868_){
_start:
{
lean_object* v_res_5869_; 
v_res_5869_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_as_5866_, v_start_5867_, v_stop_5868_);
lean_dec(v_stop_5868_);
lean_dec(v_start_5867_);
lean_dec_ref(v_as_5866_);
return v_res_5869_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSize(lean_object* v_limits_5870_, lean_object* v_a_5871_){
_start:
{
lean_object* v___x_5872_; 
v___x_5872_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_hex(v_a_5871_);
if (lean_ptr_tag(v___x_5872_) == 0)
{
lean_object* v_pos_5873_; lean_object* v_res_5874_; lean_object* v_maxChunkExtensions_5875_; lean_object* v___f_5876_; lean_object* v___x_5877_; 
v_pos_5873_ = lean_ctor_get(v___x_5872_, 0);
lean_inc(v_pos_5873_);
v_res_5874_ = lean_ctor_get(v___x_5872_, 1);
lean_inc(v_res_5874_);
lean_dec_ref_known(v___x_5872_, 2);
v_maxChunkExtensions_5875_ = lean_ctor_get(v_limits_5870_, 12);
lean_inc(v_maxChunkExtensions_5875_);
v___f_5876_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseChunkSize___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5876_, 0, v_limits_5870_);
v___x_5877_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___f_5876_, v_maxChunkExtensions_5875_, v_pos_5873_);
lean_dec(v_maxChunkExtensions_5875_);
if (lean_ptr_tag(v___x_5877_) == 0)
{
lean_object* v_pos_5878_; lean_object* v_res_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; 
v_pos_5878_ = lean_ctor_get(v___x_5877_, 0);
lean_inc(v_pos_5878_);
v_res_5879_ = lean_ctor_get(v___x_5877_, 1);
lean_inc(v_res_5879_);
lean_dec_ref_known(v___x_5877_, 2);
v___x_5880_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_5881_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_5880_, v_pos_5878_);
if (lean_ptr_tag(v___x_5881_) == 0)
{
lean_object* v_pos_5882_; lean_object* v___x_5884_; uint8_t v_isShared_5885_; uint8_t v_isSharedCheck_5893_; 
v_pos_5882_ = lean_ctor_get(v___x_5881_, 0);
v_isSharedCheck_5893_ = !lean_is_exclusive(v___x_5881_);
if (v_isSharedCheck_5893_ == 0)
{
lean_object* v_unused_5894_; 
v_unused_5894_ = lean_ctor_get(v___x_5881_, 1);
lean_dec(v_unused_5894_);
v___x_5884_ = v___x_5881_;
v_isShared_5885_ = v_isSharedCheck_5893_;
goto v_resetjp_5883_;
}
else
{
lean_inc(v_pos_5882_);
lean_dec(v___x_5881_);
v___x_5884_ = lean_box(0);
v_isShared_5885_ = v_isSharedCheck_5893_;
goto v_resetjp_5883_;
}
v_resetjp_5883_:
{
lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5891_; 
v___x_5886_ = lean_unsigned_to_nat(0u);
v___x_5887_ = lean_array_get_size(v_res_5879_);
v___x_5888_ = l_Array_filterMapM___at___00Std_Http_Protocol_H1_parseChunkSize_spec__0(v_res_5879_, v___x_5886_, v___x_5887_);
lean_dec(v_res_5879_);
v___x_5889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5889_, 0, v_res_5874_);
lean_ctor_set(v___x_5889_, 1, v___x_5888_);
if (v_isShared_5885_ == 0)
{
lean_ctor_set(v___x_5884_, 1, v___x_5889_);
v___x_5891_ = v___x_5884_;
goto v_reusejp_5890_;
}
else
{
lean_object* v_reuseFailAlloc_5892_; 
v_reuseFailAlloc_5892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5892_, 0, v_pos_5882_);
lean_ctor_set(v_reuseFailAlloc_5892_, 1, v___x_5889_);
v___x_5891_ = v_reuseFailAlloc_5892_;
goto v_reusejp_5890_;
}
v_reusejp_5890_:
{
return v___x_5891_;
}
}
}
else
{
lean_object* v_pos_5895_; lean_object* v_err_5896_; lean_object* v___x_5898_; uint8_t v_isShared_5899_; uint8_t v_isSharedCheck_5903_; 
lean_dec(v_res_5879_);
lean_dec(v_res_5874_);
v_pos_5895_ = lean_ctor_get(v___x_5881_, 0);
v_err_5896_ = lean_ctor_get(v___x_5881_, 1);
v_isSharedCheck_5903_ = !lean_is_exclusive(v___x_5881_);
if (v_isSharedCheck_5903_ == 0)
{
v___x_5898_ = v___x_5881_;
v_isShared_5899_ = v_isSharedCheck_5903_;
goto v_resetjp_5897_;
}
else
{
lean_inc(v_err_5896_);
lean_inc(v_pos_5895_);
lean_dec(v___x_5881_);
v___x_5898_ = lean_box(0);
v_isShared_5899_ = v_isSharedCheck_5903_;
goto v_resetjp_5897_;
}
v_resetjp_5897_:
{
lean_object* v___x_5901_; 
if (v_isShared_5899_ == 0)
{
v___x_5901_ = v___x_5898_;
goto v_reusejp_5900_;
}
else
{
lean_object* v_reuseFailAlloc_5902_; 
v_reuseFailAlloc_5902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5902_, 0, v_pos_5895_);
lean_ctor_set(v_reuseFailAlloc_5902_, 1, v_err_5896_);
v___x_5901_ = v_reuseFailAlloc_5902_;
goto v_reusejp_5900_;
}
v_reusejp_5900_:
{
return v___x_5901_;
}
}
}
}
else
{
lean_object* v_pos_5904_; lean_object* v_err_5905_; lean_object* v___x_5907_; uint8_t v_isShared_5908_; uint8_t v_isSharedCheck_5912_; 
lean_dec(v_res_5874_);
v_pos_5904_ = lean_ctor_get(v___x_5877_, 0);
v_err_5905_ = lean_ctor_get(v___x_5877_, 1);
v_isSharedCheck_5912_ = !lean_is_exclusive(v___x_5877_);
if (v_isSharedCheck_5912_ == 0)
{
v___x_5907_ = v___x_5877_;
v_isShared_5908_ = v_isSharedCheck_5912_;
goto v_resetjp_5906_;
}
else
{
lean_inc(v_err_5905_);
lean_inc(v_pos_5904_);
lean_dec(v___x_5877_);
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
lean_dec_ref(v_limits_5870_);
v_pos_5913_ = lean_ctor_get(v___x_5872_, 0);
v_err_5914_ = lean_ctor_get(v___x_5872_, 1);
v_isSharedCheck_5921_ = !lean_is_exclusive(v___x_5872_);
if (v_isSharedCheck_5921_ == 0)
{
v___x_5916_ = v___x_5872_;
v_isShared_5917_ = v_isSharedCheck_5921_;
goto v_resetjp_5915_;
}
else
{
lean_inc(v_err_5914_);
lean_inc(v_pos_5913_);
lean_dec(v___x_5872_);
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
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(lean_object* v_x_5922_){
_start:
{
lean_object* v___x_5923_; 
v___x_5923_ = lean_obj_tag_nat(v_x_5922_);
return v___x_5923_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl___boxed(lean_object* v_x_5924_){
_start:
{
lean_object* v_res_5925_; 
v_res_5925_ = l_Std_Http_Protocol_H1_TakeResult_ctorIdx___impl(v_x_5924_);
lean_dec_ref(v_x_5924_);
return v_res_5925_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(lean_object* v_t_5926_, lean_object* v_k_5927_){
_start:
{
if (lean_ptr_tag(v_t_5926_) == 0)
{
lean_object* v_data_5928_; lean_object* v___x_5929_; 
v_data_5928_ = lean_ctor_get(v_t_5926_, 0);
lean_inc_ref(v_data_5928_);
lean_dec_ref_known(v_t_5926_, 1);
v___x_5929_ = lean_apply_1(v_k_5927_, v_data_5928_);
return v___x_5929_;
}
else
{
lean_object* v_data_5930_; lean_object* v_remaining_5931_; lean_object* v___x_5932_; 
v_data_5930_ = lean_ctor_get(v_t_5926_, 0);
lean_inc_ref(v_data_5930_);
v_remaining_5931_ = lean_ctor_get(v_t_5926_, 1);
lean_inc(v_remaining_5931_);
lean_dec_ref_known(v_t_5926_, 2);
v___x_5932_ = lean_apply_2(v_k_5927_, v_data_5930_, v_remaining_5931_);
return v___x_5932_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim(lean_object* v_motive_5933_, lean_object* v_ctorIdx_5934_, lean_object* v_t_5935_, lean_object* v_h_5936_, lean_object* v_k_5937_){
_start:
{
lean_object* v___x_5938_; 
v___x_5938_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5935_, v_k_5937_);
return v___x_5938_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_ctorElim___boxed(lean_object* v_motive_5939_, lean_object* v_ctorIdx_5940_, lean_object* v_t_5941_, lean_object* v_h_5942_, lean_object* v_k_5943_){
_start:
{
lean_object* v_res_5944_; 
v_res_5944_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim(v_motive_5939_, v_ctorIdx_5940_, v_t_5941_, v_h_5942_, v_k_5943_);
lean_dec(v_ctorIdx_5940_);
return v_res_5944_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim___redArg(lean_object* v_t_5945_, lean_object* v_complete_5946_){
_start:
{
lean_object* v___x_5947_; 
v___x_5947_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5945_, v_complete_5946_);
return v___x_5947_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_complete_elim(lean_object* v_motive_5948_, lean_object* v_t_5949_, lean_object* v_h_5950_, lean_object* v_complete_5951_){
_start:
{
lean_object* v___x_5952_; 
v___x_5952_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5949_, v_complete_5951_);
return v___x_5952_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim___redArg(lean_object* v_t_5953_, lean_object* v_incomplete_5954_){
_start:
{
lean_object* v___x_5955_; 
v___x_5955_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5953_, v_incomplete_5954_);
return v___x_5955_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_TakeResult_incomplete_elim(lean_object* v_motive_5956_, lean_object* v_t_5957_, lean_object* v_h_5958_, lean_object* v_incomplete_5959_){
_start:
{
lean_object* v___x_5960_; 
v___x_5960_ = l_Std_Http_Protocol_H1_TakeResult_ctorElim___redArg(v_t_5957_, v_incomplete_5959_);
return v___x_5960_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkPartial(lean_object* v_limits_5961_, lean_object* v_a_5962_){
_start:
{
lean_object* v___x_5963_; 
v___x_5963_ = l_Std_Http_Protocol_H1_parseChunkSize(v_limits_5961_, v_a_5962_);
if (lean_ptr_tag(v___x_5963_) == 0)
{
lean_object* v_res_5964_; lean_object* v_pos_5965_; lean_object* v___x_5967_; uint8_t v_isShared_5968_; uint8_t v_isSharedCheck_6005_; 
v_res_5964_ = lean_ctor_get(v___x_5963_, 1);
v_pos_5965_ = lean_ctor_get(v___x_5963_, 0);
v_isSharedCheck_6005_ = !lean_is_exclusive(v___x_5963_);
if (v_isSharedCheck_6005_ == 0)
{
v___x_5967_ = v___x_5963_;
v_isShared_5968_ = v_isSharedCheck_6005_;
goto v_resetjp_5966_;
}
else
{
lean_inc(v_res_5964_);
lean_inc(v_pos_5965_);
lean_dec(v___x_5963_);
v___x_5967_ = lean_box(0);
v_isShared_5968_ = v_isSharedCheck_6005_;
goto v_resetjp_5966_;
}
v_resetjp_5966_:
{
lean_object* v_fst_5969_; lean_object* v_snd_5970_; lean_object* v___x_5972_; uint8_t v_isShared_5973_; uint8_t v_isSharedCheck_6004_; 
v_fst_5969_ = lean_ctor_get(v_res_5964_, 0);
v_snd_5970_ = lean_ctor_get(v_res_5964_, 1);
v_isSharedCheck_6004_ = !lean_is_exclusive(v_res_5964_);
if (v_isSharedCheck_6004_ == 0)
{
v___x_5972_ = v_res_5964_;
v_isShared_5973_ = v_isSharedCheck_6004_;
goto v_resetjp_5971_;
}
else
{
lean_inc(v_snd_5970_);
lean_inc(v_fst_5969_);
lean_dec(v_res_5964_);
v___x_5972_ = lean_box(0);
v_isShared_5973_ = v_isSharedCheck_6004_;
goto v_resetjp_5971_;
}
v_resetjp_5971_:
{
lean_object* v___x_5974_; uint8_t v___x_5975_; 
v___x_5974_ = lean_unsigned_to_nat(0u);
v___x_5975_ = lean_nat_dec_eq(v_fst_5969_, v___x_5974_);
if (v___x_5975_ == 0)
{
lean_object* v___x_5976_; 
lean_del_object(v___x_5967_);
v___x_5976_ = l_Std_Internal_Parsec_ByteArray_take(v_fst_5969_, v_pos_5965_);
if (lean_ptr_tag(v___x_5976_) == 0)
{
lean_object* v_pos_5977_; lean_object* v_res_5978_; lean_object* v___x_5980_; uint8_t v_isShared_5981_; uint8_t v_isSharedCheck_5990_; 
v_pos_5977_ = lean_ctor_get(v___x_5976_, 0);
v_res_5978_ = lean_ctor_get(v___x_5976_, 1);
v_isSharedCheck_5990_ = !lean_is_exclusive(v___x_5976_);
if (v_isSharedCheck_5990_ == 0)
{
v___x_5980_ = v___x_5976_;
v_isShared_5981_ = v_isSharedCheck_5990_;
goto v_resetjp_5979_;
}
else
{
lean_inc(v_res_5978_);
lean_inc(v_pos_5977_);
lean_dec(v___x_5976_);
v___x_5980_ = lean_box(0);
v_isShared_5981_ = v_isSharedCheck_5990_;
goto v_resetjp_5979_;
}
v_resetjp_5979_:
{
lean_object* v___x_5983_; 
if (v_isShared_5973_ == 0)
{
lean_ctor_set(v___x_5972_, 1, v_res_5978_);
lean_ctor_set(v___x_5972_, 0, v_snd_5970_);
v___x_5983_ = v___x_5972_;
goto v_reusejp_5982_;
}
else
{
lean_object* v_reuseFailAlloc_5989_; 
v_reuseFailAlloc_5989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5989_, 0, v_snd_5970_);
lean_ctor_set(v_reuseFailAlloc_5989_, 1, v_res_5978_);
v___x_5983_ = v_reuseFailAlloc_5989_;
goto v_reusejp_5982_;
}
v_reusejp_5982_:
{
lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5987_; 
v___x_5984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5984_, 0, v_fst_5969_);
lean_ctor_set(v___x_5984_, 1, v___x_5983_);
v___x_5985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5985_, 0, v___x_5984_);
if (v_isShared_5981_ == 0)
{
lean_ctor_set(v___x_5980_, 1, v___x_5985_);
v___x_5987_ = v___x_5980_;
goto v_reusejp_5986_;
}
else
{
lean_object* v_reuseFailAlloc_5988_; 
v_reuseFailAlloc_5988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5988_, 0, v_pos_5977_);
lean_ctor_set(v_reuseFailAlloc_5988_, 1, v___x_5985_);
v___x_5987_ = v_reuseFailAlloc_5988_;
goto v_reusejp_5986_;
}
v_reusejp_5986_:
{
return v___x_5987_;
}
}
}
}
else
{
lean_object* v_pos_5991_; lean_object* v_err_5992_; lean_object* v___x_5994_; uint8_t v_isShared_5995_; uint8_t v_isSharedCheck_5999_; 
lean_del_object(v___x_5972_);
lean_dec(v_snd_5970_);
lean_dec(v_fst_5969_);
v_pos_5991_ = lean_ctor_get(v___x_5976_, 0);
v_err_5992_ = lean_ctor_get(v___x_5976_, 1);
v_isSharedCheck_5999_ = !lean_is_exclusive(v___x_5976_);
if (v_isSharedCheck_5999_ == 0)
{
v___x_5994_ = v___x_5976_;
v_isShared_5995_ = v_isSharedCheck_5999_;
goto v_resetjp_5993_;
}
else
{
lean_inc(v_err_5992_);
lean_inc(v_pos_5991_);
lean_dec(v___x_5976_);
v___x_5994_ = lean_box(0);
v_isShared_5995_ = v_isSharedCheck_5999_;
goto v_resetjp_5993_;
}
v_resetjp_5993_:
{
lean_object* v___x_5997_; 
if (v_isShared_5995_ == 0)
{
v___x_5997_ = v___x_5994_;
goto v_reusejp_5996_;
}
else
{
lean_object* v_reuseFailAlloc_5998_; 
v_reuseFailAlloc_5998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5998_, 0, v_pos_5991_);
lean_ctor_set(v_reuseFailAlloc_5998_, 1, v_err_5992_);
v___x_5997_ = v_reuseFailAlloc_5998_;
goto v_reusejp_5996_;
}
v_reusejp_5996_:
{
return v___x_5997_;
}
}
}
}
else
{
lean_object* v___x_6000_; lean_object* v___x_6002_; 
lean_del_object(v___x_5972_);
lean_dec(v_snd_5970_);
lean_dec(v_fst_5969_);
v___x_6000_ = lean_box(0);
if (v_isShared_5968_ == 0)
{
lean_ctor_set(v___x_5967_, 1, v___x_6000_);
v___x_6002_ = v___x_5967_;
goto v_reusejp_6001_;
}
else
{
lean_object* v_reuseFailAlloc_6003_; 
v_reuseFailAlloc_6003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6003_, 0, v_pos_5965_);
lean_ctor_set(v_reuseFailAlloc_6003_, 1, v___x_6000_);
v___x_6002_ = v_reuseFailAlloc_6003_;
goto v_reusejp_6001_;
}
v_reusejp_6001_:
{
return v___x_6002_;
}
}
}
}
}
else
{
lean_object* v_pos_6006_; lean_object* v_err_6007_; lean_object* v___x_6009_; uint8_t v_isShared_6010_; uint8_t v_isSharedCheck_6014_; 
v_pos_6006_ = lean_ctor_get(v___x_5963_, 0);
v_err_6007_ = lean_ctor_get(v___x_5963_, 1);
v_isSharedCheck_6014_ = !lean_is_exclusive(v___x_5963_);
if (v_isSharedCheck_6014_ == 0)
{
v___x_6009_ = v___x_5963_;
v_isShared_6010_ = v_isSharedCheck_6014_;
goto v_resetjp_6008_;
}
else
{
lean_inc(v_err_6007_);
lean_inc(v_pos_6006_);
lean_dec(v___x_5963_);
v___x_6009_ = lean_box(0);
v_isShared_6010_ = v_isSharedCheck_6014_;
goto v_resetjp_6008_;
}
v_resetjp_6008_:
{
lean_object* v___x_6012_; 
if (v_isShared_6010_ == 0)
{
v___x_6012_ = v___x_6009_;
goto v_reusejp_6011_;
}
else
{
lean_object* v_reuseFailAlloc_6013_; 
v_reuseFailAlloc_6013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6013_, 0, v_pos_6006_);
lean_ctor_set(v_reuseFailAlloc_6013_, 1, v_err_6007_);
v___x_6012_ = v_reuseFailAlloc_6013_;
goto v_reusejp_6011_;
}
v_reusejp_6011_:
{
return v___x_6012_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData(lean_object* v_size_6015_, lean_object* v_it_6016_){
_start:
{
lean_object* v___x_6017_; lean_object* v___x_6018_; uint8_t v___x_6019_; 
v___x_6017_ = l_ByteArray_Iterator_remainingBytes(v_it_6016_);
v___x_6018_ = lean_unsigned_to_nat(0u);
v___x_6019_ = lean_nat_dec_eq(v___x_6017_, v___x_6018_);
if (v___x_6019_ == 0)
{
uint8_t v___x_6020_; 
v___x_6020_ = lean_nat_dec_lt(v___x_6017_, v_size_6015_);
if (v___x_6020_ == 0)
{
lean_object* v_array_6021_; lean_object* v_idx_6022_; lean_object* v___x_6024_; uint8_t v_isShared_6025_; uint8_t v_isSharedCheck_6041_; 
lean_dec(v___x_6017_);
v_array_6021_ = lean_ctor_get(v_it_6016_, 0);
v_idx_6022_ = lean_ctor_get(v_it_6016_, 1);
v_isSharedCheck_6041_ = !lean_is_exclusive(v_it_6016_);
if (v_isSharedCheck_6041_ == 0)
{
v___x_6024_ = v_it_6016_;
v_isShared_6025_ = v_isSharedCheck_6041_;
goto v_resetjp_6023_;
}
else
{
lean_inc(v_idx_6022_);
lean_inc(v_array_6021_);
lean_dec(v_it_6016_);
v___x_6024_ = lean_box(0);
v_isShared_6025_ = v_isSharedCheck_6041_;
goto v_resetjp_6023_;
}
v_resetjp_6023_:
{
lean_object* v___x_6026_; lean_object* v___x_6028_; 
v___x_6026_ = lean_nat_add(v_idx_6022_, v_size_6015_);
lean_inc(v___x_6026_);
lean_inc_ref(v_array_6021_);
if (v_isShared_6025_ == 0)
{
lean_ctor_set(v___x_6024_, 1, v___x_6026_);
v___x_6028_ = v___x_6024_;
goto v_reusejp_6027_;
}
else
{
lean_object* v_reuseFailAlloc_6040_; 
v_reuseFailAlloc_6040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6040_, 0, v_array_6021_);
lean_ctor_set(v_reuseFailAlloc_6040_, 1, v___x_6026_);
v___x_6028_ = v_reuseFailAlloc_6040_;
goto v_reusejp_6027_;
}
v_reusejp_6027_:
{
lean_object* v_lower_6030_; lean_object* v_upper_6031_; lean_object* v___x_6035_; lean_object* v___y_6037_; uint8_t v___x_6039_; 
v___x_6035_ = lean_byte_array_size(v_array_6021_);
v___x_6039_ = lean_nat_dec_le(v_idx_6022_, v___x_6018_);
if (v___x_6039_ == 0)
{
v___y_6037_ = v_idx_6022_;
goto v___jp_6036_;
}
else
{
lean_dec(v_idx_6022_);
v___y_6037_ = v___x_6018_;
goto v___jp_6036_;
}
v___jp_6029_:
{
lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; 
v___x_6032_ = l_ByteArray_toByteSlice(v_array_6021_, v_lower_6030_, v_upper_6031_);
v___x_6033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6033_, 0, v___x_6032_);
v___x_6034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6034_, 0, v___x_6028_);
lean_ctor_set(v___x_6034_, 1, v___x_6033_);
return v___x_6034_;
}
v___jp_6036_:
{
uint8_t v___x_6038_; 
v___x_6038_ = lean_nat_dec_le(v___x_6026_, v___x_6035_);
if (v___x_6038_ == 0)
{
lean_dec(v___x_6026_);
v_lower_6030_ = v___y_6037_;
v_upper_6031_ = v___x_6035_;
goto v___jp_6029_;
}
else
{
v_lower_6030_ = v___y_6037_;
v_upper_6031_ = v___x_6026_;
goto v___jp_6029_;
}
}
}
}
}
else
{
lean_object* v_array_6042_; lean_object* v_idx_6043_; lean_object* v___x_6045_; uint8_t v_isShared_6046_; uint8_t v_isSharedCheck_6063_; 
v_array_6042_ = lean_ctor_get(v_it_6016_, 0);
v_idx_6043_ = lean_ctor_get(v_it_6016_, 1);
v_isSharedCheck_6063_ = !lean_is_exclusive(v_it_6016_);
if (v_isSharedCheck_6063_ == 0)
{
v___x_6045_ = v_it_6016_;
v_isShared_6046_ = v_isSharedCheck_6063_;
goto v_resetjp_6044_;
}
else
{
lean_inc(v_idx_6043_);
lean_inc(v_array_6042_);
lean_dec(v_it_6016_);
v___x_6045_ = lean_box(0);
v_isShared_6046_ = v_isSharedCheck_6063_;
goto v_resetjp_6044_;
}
v_resetjp_6044_:
{
lean_object* v___x_6047_; lean_object* v___x_6049_; 
v___x_6047_ = lean_nat_add(v_idx_6043_, v___x_6017_);
lean_inc(v___x_6047_);
lean_inc_ref(v_array_6042_);
if (v_isShared_6046_ == 0)
{
lean_ctor_set(v___x_6045_, 1, v___x_6047_);
v___x_6049_ = v___x_6045_;
goto v_reusejp_6048_;
}
else
{
lean_object* v_reuseFailAlloc_6062_; 
v_reuseFailAlloc_6062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6062_, 0, v_array_6042_);
lean_ctor_set(v_reuseFailAlloc_6062_, 1, v___x_6047_);
v___x_6049_ = v_reuseFailAlloc_6062_;
goto v_reusejp_6048_;
}
v_reusejp_6048_:
{
lean_object* v_lower_6051_; lean_object* v_upper_6052_; lean_object* v___x_6057_; lean_object* v___y_6059_; uint8_t v___x_6061_; 
v___x_6057_ = lean_byte_array_size(v_array_6042_);
v___x_6061_ = lean_nat_dec_le(v_idx_6043_, v___x_6018_);
if (v___x_6061_ == 0)
{
v___y_6059_ = v_idx_6043_;
goto v___jp_6058_;
}
else
{
lean_dec(v_idx_6043_);
v___y_6059_ = v___x_6018_;
goto v___jp_6058_;
}
v___jp_6050_:
{
lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v___x_6056_; 
v___x_6053_ = l_ByteArray_toByteSlice(v_array_6042_, v_lower_6051_, v_upper_6052_);
v___x_6054_ = lean_nat_sub(v_size_6015_, v___x_6017_);
lean_dec(v___x_6017_);
v___x_6055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6053_);
lean_ctor_set(v___x_6055_, 1, v___x_6054_);
v___x_6056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6056_, 0, v___x_6049_);
lean_ctor_set(v___x_6056_, 1, v___x_6055_);
return v___x_6056_;
}
v___jp_6058_:
{
uint8_t v___x_6060_; 
v___x_6060_ = lean_nat_dec_le(v___x_6047_, v___x_6057_);
if (v___x_6060_ == 0)
{
lean_dec(v___x_6047_);
v_lower_6051_ = v___y_6059_;
v_upper_6052_ = v___x_6057_;
goto v___jp_6050_;
}
else
{
v_lower_6051_ = v___y_6059_;
v_upper_6052_ = v___x_6047_;
goto v___jp_6050_;
}
}
}
}
}
}
else
{
lean_object* v___x_6064_; lean_object* v___x_6065_; 
lean_dec(v___x_6017_);
v___x_6064_ = lean_box(0);
v___x_6065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6065_, 0, v_it_6016_);
lean_ctor_set(v___x_6065_, 1, v___x_6064_);
return v___x_6065_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseFixedSizeData___boxed(lean_object* v_size_6066_, lean_object* v_it_6067_){
_start:
{
lean_object* v_res_6068_; 
v_res_6068_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6066_, v_it_6067_);
lean_dec(v_size_6066_);
return v_res_6068_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData(lean_object* v_size_6069_, lean_object* v_a_6070_){
_start:
{
lean_object* v___x_6071_; 
v___x_6071_ = l_Std_Http_Protocol_H1_parseFixedSizeData(v_size_6069_, v_a_6070_);
if (lean_ptr_tag(v___x_6071_) == 0)
{
lean_object* v_res_6072_; 
v_res_6072_ = lean_ctor_get(v___x_6071_, 1);
if (lean_obj_tag(v_res_6072_) == 0)
{
lean_object* v_pos_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; 
lean_inc_ref(v_res_6072_);
v_pos_6073_ = lean_ctor_get(v___x_6071_, 0);
lean_inc(v_pos_6073_);
lean_dec_ref_known(v___x_6071_, 2);
v___x_6074_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6075_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6074_, v_pos_6073_);
if (lean_ptr_tag(v___x_6075_) == 0)
{
lean_object* v_pos_6076_; lean_object* v___x_6078_; uint8_t v_isShared_6079_; uint8_t v_isSharedCheck_6083_; 
v_pos_6076_ = lean_ctor_get(v___x_6075_, 0);
v_isSharedCheck_6083_ = !lean_is_exclusive(v___x_6075_);
if (v_isSharedCheck_6083_ == 0)
{
lean_object* v_unused_6084_; 
v_unused_6084_ = lean_ctor_get(v___x_6075_, 1);
lean_dec(v_unused_6084_);
v___x_6078_ = v___x_6075_;
v_isShared_6079_ = v_isSharedCheck_6083_;
goto v_resetjp_6077_;
}
else
{
lean_inc(v_pos_6076_);
lean_dec(v___x_6075_);
v___x_6078_ = lean_box(0);
v_isShared_6079_ = v_isSharedCheck_6083_;
goto v_resetjp_6077_;
}
v_resetjp_6077_:
{
lean_object* v___x_6081_; 
if (v_isShared_6079_ == 0)
{
lean_ctor_set(v___x_6078_, 1, v_res_6072_);
v___x_6081_ = v___x_6078_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6082_; 
v_reuseFailAlloc_6082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6082_, 0, v_pos_6076_);
lean_ctor_set(v_reuseFailAlloc_6082_, 1, v_res_6072_);
v___x_6081_ = v_reuseFailAlloc_6082_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
return v___x_6081_;
}
}
}
else
{
lean_object* v_pos_6085_; lean_object* v_err_6086_; lean_object* v___x_6088_; uint8_t v_isShared_6089_; uint8_t v_isSharedCheck_6093_; 
lean_dec_ref_known(v_res_6072_, 1);
v_pos_6085_ = lean_ctor_get(v___x_6075_, 0);
v_err_6086_ = lean_ctor_get(v___x_6075_, 1);
v_isSharedCheck_6093_ = !lean_is_exclusive(v___x_6075_);
if (v_isSharedCheck_6093_ == 0)
{
v___x_6088_ = v___x_6075_;
v_isShared_6089_ = v_isSharedCheck_6093_;
goto v_resetjp_6087_;
}
else
{
lean_inc(v_err_6086_);
lean_inc(v_pos_6085_);
lean_dec(v___x_6075_);
v___x_6088_ = lean_box(0);
v_isShared_6089_ = v_isSharedCheck_6093_;
goto v_resetjp_6087_;
}
v_resetjp_6087_:
{
lean_object* v___x_6091_; 
if (v_isShared_6089_ == 0)
{
v___x_6091_ = v___x_6088_;
goto v_reusejp_6090_;
}
else
{
lean_object* v_reuseFailAlloc_6092_; 
v_reuseFailAlloc_6092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6092_, 0, v_pos_6085_);
lean_ctor_set(v_reuseFailAlloc_6092_, 1, v_err_6086_);
v___x_6091_ = v_reuseFailAlloc_6092_;
goto v_reusejp_6090_;
}
v_reusejp_6090_:
{
return v___x_6091_;
}
}
}
}
else
{
return v___x_6071_;
}
}
else
{
return v___x_6071_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseChunkSizedData___boxed(lean_object* v_size_6094_, lean_object* v_a_6095_){
_start:
{
lean_object* v_res_6096_; 
v_res_6096_ = l_Std_Http_Protocol_H1_parseChunkSizedData(v_size_6094_, v_a_6095_);
lean_dec(v_size_6094_);
return v_res_6096_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Protocol_H1_isFramingTrailerField_spec__0(lean_object* v_s_6097_, lean_object* v_p_6098_){
_start:
{
lean_object* v___y_6100_; lean_object* v___y_6101_; uint32_t v___y_6105_; lean_object* v___x_6117_; uint8_t v_decide_6118_; 
v___x_6117_ = lean_string_utf8_byte_size(v_s_6097_);
v_decide_6118_ = lean_nat_dec_eq(v_p_6098_, v___x_6117_);
if (v_decide_6118_ == 0)
{
uint32_t v___x_6119_; uint32_t v___x_6120_; uint8_t v___x_6121_; 
v___x_6119_ = lean_string_utf8_get_fast(v_s_6097_, v_p_6098_);
v___x_6120_ = 65;
v___x_6121_ = lean_uint32_dec_le(v___x_6120_, v___x_6119_);
if (v___x_6121_ == 0)
{
v___y_6105_ = v___x_6119_;
goto v___jp_6104_;
}
else
{
uint32_t v___x_6122_; uint8_t v___x_6123_; 
v___x_6122_ = 90;
v___x_6123_ = lean_uint32_dec_le(v___x_6119_, v___x_6122_);
if (v___x_6123_ == 0)
{
v___y_6105_ = v___x_6119_;
goto v___jp_6104_;
}
else
{
uint32_t v___x_6124_; uint32_t v___x_6125_; 
v___x_6124_ = 32;
v___x_6125_ = lean_uint32_add(v___x_6119_, v___x_6124_);
v___y_6105_ = v___x_6125_;
goto v___jp_6104_;
}
}
}
else
{
lean_dec(v_p_6098_);
return v_s_6097_;
}
v___jp_6099_:
{
lean_object* v___x_6102_; 
v___x_6102_ = lean_nat_add(v_p_6098_, v___y_6101_);
lean_dec(v_p_6098_);
v_s_6097_ = v___y_6100_;
v_p_6098_ = v___x_6102_;
goto _start;
}
v___jp_6104_:
{
lean_object* v___x_6106_; uint32_t v___x_6107_; uint8_t v___x_6108_; 
lean_inc(v_p_6098_);
v___x_6106_ = lean_string_utf8_set(v_s_6097_, v_p_6098_, v___y_6105_);
v___x_6107_ = 127;
v___x_6108_ = lean_uint32_dec_le(v___y_6105_, v___x_6107_);
if (v___x_6108_ == 0)
{
uint32_t v___x_6109_; uint8_t v___x_6110_; 
v___x_6109_ = 2047;
v___x_6110_ = lean_uint32_dec_le(v___y_6105_, v___x_6109_);
if (v___x_6110_ == 0)
{
uint32_t v___x_6111_; uint8_t v___x_6112_; 
v___x_6111_ = 65535;
v___x_6112_ = lean_uint32_dec_le(v___y_6105_, v___x_6111_);
if (v___x_6112_ == 0)
{
lean_object* v___x_6113_; 
v___x_6113_ = lean_unsigned_to_nat(4u);
v___y_6100_ = v___x_6106_;
v___y_6101_ = v___x_6113_;
goto v___jp_6099_;
}
else
{
lean_object* v___x_6114_; 
v___x_6114_ = lean_unsigned_to_nat(3u);
v___y_6100_ = v___x_6106_;
v___y_6101_ = v___x_6114_;
goto v___jp_6099_;
}
}
else
{
lean_object* v___x_6115_; 
v___x_6115_ = lean_unsigned_to_nat(2u);
v___y_6100_ = v___x_6106_;
v___y_6101_ = v___x_6115_;
goto v___jp_6099_;
}
}
else
{
lean_object* v___x_6116_; 
v___x_6116_ = lean_unsigned_to_nat(1u);
v___y_6100_ = v___x_6106_;
v___y_6101_ = v___x_6116_;
goto v___jp_6099_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isFramingTrailerField(lean_object* v_name_6130_){
_start:
{
lean_object* v___x_6131_; lean_object* v_n_6132_; lean_object* v___x_6133_; uint8_t v___x_6134_; 
v___x_6131_ = lean_unsigned_to_nat(0u);
v_n_6132_ = l_String_mapAux___at___00Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6130_, v___x_6131_);
v___x_6133_ = ((lean_object*)(l_Std_Http_Protocol_H1_isFramingTrailerField___closed__0));
v___x_6134_ = lean_string_dec_eq(v_n_6132_, v___x_6133_);
if (v___x_6134_ == 0)
{
lean_object* v___x_6135_; uint8_t v___x_6136_; 
v___x_6135_ = ((lean_object*)(l_Std_Http_Protocol_H1_isFramingTrailerField___closed__1));
v___x_6136_ = lean_string_dec_eq(v_n_6132_, v___x_6135_);
if (v___x_6136_ == 0)
{
lean_object* v___x_6137_; uint8_t v___x_6138_; 
v___x_6137_ = ((lean_object*)(l_Std_Http_Protocol_H1_isFramingTrailerField___closed__2));
v___x_6138_ = lean_string_dec_eq(v_n_6132_, v___x_6137_);
if (v___x_6138_ == 0)
{
lean_object* v___x_6139_; uint8_t v___x_6140_; 
v___x_6139_ = ((lean_object*)(l_Std_Http_Protocol_H1_isFramingTrailerField___closed__3));
v___x_6140_ = lean_string_dec_eq(v_n_6132_, v___x_6139_);
if (v___x_6140_ == 0)
{
lean_object* v___x_6141_; uint8_t v___x_6142_; 
v___x_6141_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTe___closed__0));
v___x_6142_ = lean_string_dec_eq(v_n_6132_, v___x_6141_);
if (v___x_6142_ == 0)
{
lean_object* v___x_6143_; uint8_t v___x_6144_; 
v___x_6143_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameUpgrade___closed__0));
v___x_6144_ = lean_string_dec_eq(v_n_6132_, v___x_6143_);
if (v___x_6144_ == 0)
{
lean_object* v___x_6145_; uint8_t v___x_6146_; 
v___x_6145_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameTrailer___closed__0));
v___x_6146_ = lean_string_dec_eq(v_n_6132_, v___x_6145_);
lean_dec_ref(v_n_6132_);
return v___x_6146_;
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6144_;
}
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6142_;
}
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6140_;
}
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6138_;
}
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6136_;
}
}
else
{
lean_dec_ref(v_n_6132_);
return v___x_6134_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isFramingTrailerField___boxed(lean_object* v_name_6147_){
_start:
{
uint8_t v_res_6148_; lean_object* v_r_6149_; 
v_res_6148_ = l_Std_Http_Protocol_H1_isFramingTrailerField(v_name_6147_);
v_r_6149_ = lean_box(v_res_6148_);
return v_r_6149_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isForbiddenTrailerField(lean_object* v_name_6154_){
_start:
{
lean_object* v___x_6155_; lean_object* v_n_6156_; uint8_t v___x_6157_; 
v___x_6155_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_name_6154_);
v_n_6156_ = l_String_mapAux___at___00Std_Http_Protocol_H1_isFramingTrailerField_spec__0(v_name_6154_, v___x_6155_);
v___x_6157_ = l_Std_Http_Protocol_H1_isFramingTrailerField(v_name_6154_);
if (v___x_6157_ == 0)
{
lean_object* v___x_6158_; uint8_t v___x_6159_; 
v___x_6158_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__0));
v___x_6159_ = lean_string_dec_eq(v_n_6156_, v___x_6158_);
if (v___x_6159_ == 0)
{
lean_object* v___x_6160_; uint8_t v___x_6161_; 
v___x_6160_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__1));
v___x_6161_ = lean_string_dec_eq(v_n_6156_, v___x_6160_);
if (v___x_6161_ == 0)
{
lean_object* v___x_6162_; uint8_t v___x_6163_; 
v___x_6162_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__2));
v___x_6163_ = lean_string_dec_eq(v_n_6156_, v___x_6162_);
if (v___x_6163_ == 0)
{
lean_object* v___x_6164_; uint8_t v___x_6165_; 
v___x_6164_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_nameCacheControl___closed__0));
v___x_6165_ = lean_string_dec_eq(v_n_6156_, v___x_6164_);
if (v___x_6165_ == 0)
{
lean_object* v___x_6166_; uint8_t v___x_6167_; 
v___x_6166_ = ((lean_object*)(l_Std_Http_Protocol_H1_isForbiddenTrailerField___closed__3));
v___x_6167_ = lean_string_dec_eq(v_n_6156_, v___x_6166_);
lean_dec_ref(v_n_6156_);
return v___x_6167_;
}
else
{
lean_dec_ref(v_n_6156_);
return v___x_6165_;
}
}
else
{
lean_dec_ref(v_n_6156_);
return v___x_6163_;
}
}
else
{
lean_dec_ref(v_n_6156_);
return v___x_6161_;
}
}
else
{
lean_dec_ref(v_n_6156_);
return v___x_6159_;
}
}
else
{
lean_dec_ref(v_n_6156_);
return v___x_6157_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isForbiddenTrailerField___boxed(lean_object* v_name_6168_){
_start:
{
uint8_t v_res_6169_; lean_object* v_r_6170_; 
v_res_6169_ = l_Std_Http_Protocol_H1_isForbiddenTrailerField(v_name_6168_);
v_r_6170_ = lean_box(v_res_6169_);
return v_r_6170_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader(lean_object* v_limits_6172_, uint8_t v_strict_6173_, lean_object* v_a_6174_){
_start:
{
lean_object* v___x_6175_; 
v___x_6175_ = l_Std_Http_Protocol_H1_parseSingleHeader(v_limits_6172_, v_a_6174_);
if (lean_ptr_tag(v___x_6175_) == 0)
{
lean_object* v_res_6176_; 
v_res_6176_ = lean_ctor_get(v___x_6175_, 1);
lean_inc(v_res_6176_);
if (lean_obj_tag(v_res_6176_) == 1)
{
lean_object* v_val_6177_; lean_object* v___x_6179_; uint8_t v_isShared_6180_; uint8_t v_isSharedCheck_6198_; 
v_val_6177_ = lean_ctor_get(v_res_6176_, 0);
v_isSharedCheck_6198_ = !lean_is_exclusive(v_res_6176_);
if (v_isSharedCheck_6198_ == 0)
{
v___x_6179_ = v_res_6176_;
v_isShared_6180_ = v_isSharedCheck_6198_;
goto v_resetjp_6178_;
}
else
{
lean_inc(v_val_6177_);
lean_dec(v_res_6176_);
v___x_6179_ = lean_box(0);
v_isShared_6180_ = v_isSharedCheck_6198_;
goto v_resetjp_6178_;
}
v_resetjp_6178_:
{
if (v_strict_6173_ == 0)
{
lean_del_object(v___x_6179_);
lean_dec(v_val_6177_);
return v___x_6175_;
}
else
{
lean_object* v_pos_6181_; lean_object* v_fst_6182_; uint8_t v___x_6183_; 
v_pos_6181_ = lean_ctor_get(v___x_6175_, 0);
v_fst_6182_ = lean_ctor_get(v_val_6177_, 0);
lean_inc_n(v_fst_6182_, 2);
lean_dec(v_val_6177_);
v___x_6183_ = l_Std_Http_Protocol_H1_isFramingTrailerField(v_fst_6182_);
if (v___x_6183_ == 0)
{
lean_dec(v_fst_6182_);
lean_del_object(v___x_6179_);
return v___x_6175_;
}
else
{
lean_object* v___x_6185_; uint8_t v_isShared_6186_; uint8_t v_isSharedCheck_6195_; 
lean_inc(v_pos_6181_);
v_isSharedCheck_6195_ = !lean_is_exclusive(v___x_6175_);
if (v_isSharedCheck_6195_ == 0)
{
lean_object* v_unused_6196_; lean_object* v_unused_6197_; 
v_unused_6196_ = lean_ctor_get(v___x_6175_, 1);
lean_dec(v_unused_6196_);
v_unused_6197_ = lean_ctor_get(v___x_6175_, 0);
lean_dec(v_unused_6197_);
v___x_6185_ = v___x_6175_;
v_isShared_6186_ = v_isSharedCheck_6195_;
goto v_resetjp_6184_;
}
else
{
lean_dec(v___x_6175_);
v___x_6185_ = lean_box(0);
v_isShared_6186_ = v_isSharedCheck_6195_;
goto v_resetjp_6184_;
}
v_resetjp_6184_:
{
lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6190_; 
v___x_6187_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseTrailerHeader___closed__0));
v___x_6188_ = lean_string_append(v___x_6187_, v_fst_6182_);
lean_dec(v_fst_6182_);
if (v_isShared_6180_ == 0)
{
lean_ctor_set(v___x_6179_, 0, v___x_6188_);
v___x_6190_ = v___x_6179_;
goto v_reusejp_6189_;
}
else
{
lean_object* v_reuseFailAlloc_6194_; 
v_reuseFailAlloc_6194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6194_, 0, v___x_6188_);
v___x_6190_ = v_reuseFailAlloc_6194_;
goto v_reusejp_6189_;
}
v_reusejp_6189_:
{
lean_object* v___x_6192_; 
if (v_isShared_6186_ == 0)
{
lean_ctor_set_tag(v___x_6185_, 1);
lean_ctor_set(v___x_6185_, 1, v___x_6190_);
v___x_6192_ = v___x_6185_;
goto v_reusejp_6191_;
}
else
{
lean_object* v_reuseFailAlloc_6193_; 
v_reuseFailAlloc_6193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6193_, 0, v_pos_6181_);
lean_ctor_set(v_reuseFailAlloc_6193_, 1, v___x_6190_);
v___x_6192_ = v_reuseFailAlloc_6193_;
goto v_reusejp_6191_;
}
v_reusejp_6191_:
{
return v___x_6192_;
}
}
}
}
}
}
}
else
{
lean_dec(v_res_6176_);
return v___x_6175_;
}
}
else
{
return v___x_6175_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailerHeader___boxed(lean_object* v_limits_6199_, lean_object* v_strict_6200_, lean_object* v_a_6201_){
_start:
{
uint8_t v_strict_boxed_6202_; lean_object* v_res_6203_; 
v_strict_boxed_6202_ = lean_unbox(v_strict_6200_);
v_res_6203_ = l_Std_Http_Protocol_H1_parseTrailerHeader(v_limits_6199_, v_strict_boxed_6202_, v_a_6201_);
lean_dec_ref(v_limits_6199_);
return v_res_6203_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseTrailers(lean_object* v_limits_6204_, lean_object* v_a_6205_){
_start:
{
lean_object* v_maxTrailerHeaders_6206_; uint8_t v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; 
v_maxTrailerHeaders_6206_ = lean_ctor_get(v_limits_6204_, 20);
lean_inc(v_maxTrailerHeaders_6206_);
v___x_6207_ = 1;
v___x_6208_ = lean_box(v___x_6207_);
v___x_6209_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_parseTrailerHeader___boxed), 3, 2);
lean_closure_set(v___x_6209_, 0, v_limits_6204_);
lean_closure_set(v___x_6209_, 1, v___x_6208_);
v___x_6210_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_manyItems___redArg(v___x_6209_, v_maxTrailerHeaders_6206_, v_a_6205_);
lean_dec(v_maxTrailerHeaders_6206_);
if (lean_ptr_tag(v___x_6210_) == 0)
{
lean_object* v_pos_6211_; lean_object* v_res_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; 
v_pos_6211_ = lean_ctor_get(v___x_6210_, 0);
lean_inc(v_pos_6211_);
v_res_6212_ = lean_ctor_get(v___x_6210_, 1);
lean_inc(v_res_6212_);
lean_dec_ref_known(v___x_6210_, 2);
v___x_6213_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6214_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6213_, v_pos_6211_);
if (lean_ptr_tag(v___x_6214_) == 0)
{
lean_object* v_pos_6215_; lean_object* v___x_6217_; uint8_t v_isShared_6218_; uint8_t v_isSharedCheck_6222_; 
v_pos_6215_ = lean_ctor_get(v___x_6214_, 0);
v_isSharedCheck_6222_ = !lean_is_exclusive(v___x_6214_);
if (v_isSharedCheck_6222_ == 0)
{
lean_object* v_unused_6223_; 
v_unused_6223_ = lean_ctor_get(v___x_6214_, 1);
lean_dec(v_unused_6223_);
v___x_6217_ = v___x_6214_;
v_isShared_6218_ = v_isSharedCheck_6222_;
goto v_resetjp_6216_;
}
else
{
lean_inc(v_pos_6215_);
lean_dec(v___x_6214_);
v___x_6217_ = lean_box(0);
v_isShared_6218_ = v_isSharedCheck_6222_;
goto v_resetjp_6216_;
}
v_resetjp_6216_:
{
lean_object* v___x_6220_; 
if (v_isShared_6218_ == 0)
{
lean_ctor_set(v___x_6217_, 1, v_res_6212_);
v___x_6220_ = v___x_6217_;
goto v_reusejp_6219_;
}
else
{
lean_object* v_reuseFailAlloc_6221_; 
v_reuseFailAlloc_6221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6221_, 0, v_pos_6215_);
lean_ctor_set(v_reuseFailAlloc_6221_, 1, v_res_6212_);
v___x_6220_ = v_reuseFailAlloc_6221_;
goto v_reusejp_6219_;
}
v_reusejp_6219_:
{
return v___x_6220_;
}
}
}
else
{
lean_object* v_pos_6224_; lean_object* v_err_6225_; lean_object* v___x_6227_; uint8_t v_isShared_6228_; uint8_t v_isSharedCheck_6232_; 
lean_dec(v_res_6212_);
v_pos_6224_ = lean_ctor_get(v___x_6214_, 0);
v_err_6225_ = lean_ctor_get(v___x_6214_, 1);
v_isSharedCheck_6232_ = !lean_is_exclusive(v___x_6214_);
if (v_isSharedCheck_6232_ == 0)
{
v___x_6227_ = v___x_6214_;
v_isShared_6228_ = v_isSharedCheck_6232_;
goto v_resetjp_6226_;
}
else
{
lean_inc(v_err_6225_);
lean_inc(v_pos_6224_);
lean_dec(v___x_6214_);
v___x_6227_ = lean_box(0);
v_isShared_6228_ = v_isSharedCheck_6232_;
goto v_resetjp_6226_;
}
v_resetjp_6226_:
{
lean_object* v___x_6230_; 
if (v_isShared_6228_ == 0)
{
v___x_6230_ = v___x_6227_;
goto v_reusejp_6229_;
}
else
{
lean_object* v_reuseFailAlloc_6231_; 
v_reuseFailAlloc_6231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6231_, 0, v_pos_6224_);
lean_ctor_set(v_reuseFailAlloc_6231_, 1, v_err_6225_);
v___x_6230_ = v_reuseFailAlloc_6231_;
goto v_reusejp_6229_;
}
v_reusejp_6229_:
{
return v___x_6230_;
}
}
}
}
else
{
return v___x_6210_;
}
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(uint8_t v_c_6233_){
_start:
{
uint32_t v___x_6234_; uint32_t v___x_6242_; uint8_t v___x_6243_; 
v___x_6234_ = lean_uint8_to_uint32(v_c_6233_);
v___x_6242_ = 33;
v___x_6243_ = lean_uint32_dec_le(v___x_6242_, v___x_6234_);
if (v___x_6243_ == 0)
{
goto v___jp_6235_;
}
else
{
uint32_t v___x_6244_; uint8_t v___x_6245_; 
v___x_6244_ = 126;
v___x_6245_ = lean_uint32_dec_le(v___x_6234_, v___x_6244_);
if (v___x_6245_ == 0)
{
goto v___jp_6235_;
}
else
{
return v___x_6245_;
}
}
v___jp_6235_:
{
uint32_t v___x_6236_; uint8_t v___x_6237_; 
v___x_6236_ = 128;
v___x_6237_ = lean_uint32_dec_le(v___x_6236_, v___x_6234_);
if (v___x_6237_ == 0)
{
uint32_t v___x_6238_; uint8_t v___x_6239_; 
v___x_6238_ = 32;
v___x_6239_ = lean_uint32_dec_eq(v___x_6234_, v___x_6238_);
if (v___x_6239_ == 0)
{
uint32_t v___x_6240_; uint8_t v___x_6241_; 
v___x_6240_ = 9;
v___x_6241_ = lean_uint32_dec_eq(v___x_6234_, v___x_6240_);
return v___x_6241_;
}
else
{
return v___x_6239_;
}
}
else
{
return v___x_6237_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte___boxed(lean_object* v_c_6246_){
_start:
{
uint8_t v_c_boxed_6247_; uint8_t v_res_6248_; lean_object* v_r_6249_; 
v_c_boxed_6247_ = lean_unbox(v_c_6246_);
v_res_6248_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_isReasonPhraseByte(v_c_boxed_6247_);
v_r_6249_ = lean_box(v_res_6248_);
return v_r_6249_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(uint8_t v___y_6250_){
_start:
{
uint32_t v___x_6251_; uint32_t v___x_6259_; uint8_t v___x_6260_; 
v___x_6251_ = lean_uint8_to_uint32(v___y_6250_);
v___x_6259_ = 33;
v___x_6260_ = lean_uint32_dec_le(v___x_6259_, v___x_6251_);
if (v___x_6260_ == 0)
{
goto v___jp_6252_;
}
else
{
uint32_t v___x_6261_; uint8_t v___x_6262_; 
v___x_6261_ = 126;
v___x_6262_ = lean_uint32_dec_le(v___x_6251_, v___x_6261_);
if (v___x_6262_ == 0)
{
goto v___jp_6252_;
}
else
{
return v___x_6262_;
}
}
v___jp_6252_:
{
uint32_t v___x_6253_; uint8_t v___x_6254_; 
v___x_6253_ = 128;
v___x_6254_ = lean_uint32_dec_le(v___x_6253_, v___x_6251_);
if (v___x_6254_ == 0)
{
uint32_t v___x_6255_; uint8_t v___x_6256_; 
v___x_6255_ = 32;
v___x_6256_ = lean_uint32_dec_eq(v___x_6251_, v___x_6255_);
if (v___x_6256_ == 0)
{
uint32_t v___x_6257_; uint8_t v___x_6258_; 
v___x_6257_ = 9;
v___x_6258_ = lean_uint32_dec_eq(v___x_6251_, v___x_6257_);
return v___x_6258_;
}
else
{
return v___x_6256_;
}
}
else
{
return v___x_6254_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0___boxed(lean_object* v___y_6263_){
_start:
{
uint8_t v___y_373__boxed_6264_; uint8_t v_res_6265_; lean_object* v_r_6266_; 
v___y_373__boxed_6264_ = lean_unbox(v___y_6263_);
v_res_6265_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___lam__0(v___y_373__boxed_6264_);
v_r_6266_ = lean_box(v_res_6265_);
return v_r_6266_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(lean_object* v_limits_6268_, lean_object* v_a_6269_){
_start:
{
lean_object* v___y_6271_; lean_object* v___y_6272_; lean_object* v_maxReasonPhraseLength_6278_; lean_object* v_array_6279_; lean_object* v_idx_6280_; lean_object* v___x_6282_; uint8_t v_isShared_6283_; uint8_t v_isSharedCheck_6342_; 
v_maxReasonPhraseLength_6278_ = lean_ctor_get(v_limits_6268_, 19);
v_array_6279_ = lean_ctor_get(v_a_6269_, 0);
v_idx_6280_ = lean_ctor_get(v_a_6269_, 1);
v_isSharedCheck_6342_ = !lean_is_exclusive(v_a_6269_);
if (v_isSharedCheck_6342_ == 0)
{
v___x_6282_ = v_a_6269_;
v_isShared_6283_ = v_isSharedCheck_6342_;
goto v_resetjp_6281_;
}
else
{
lean_inc(v_idx_6280_);
lean_inc(v_array_6279_);
lean_dec(v_a_6269_);
v___x_6282_ = lean_box(0);
v_isShared_6283_ = v_isSharedCheck_6342_;
goto v_resetjp_6281_;
}
v___jp_6270_:
{
lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; 
v___x_6273_ = l_ByteSlice_toByteArray(v___y_6271_);
lean_dec_ref(v___y_6271_);
v___x_6274_ = lean_unsigned_to_nat(0u);
v___x_6275_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___x_6276_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_6273_, v___x_6274_, v___x_6275_);
lean_dec_ref(v___x_6273_);
v___x_6277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6277_, 0, v___y_6272_);
lean_ctor_set(v___x_6277_, 1, v___x_6276_);
return v___x_6277_;
}
v_resetjp_6281_:
{
lean_object* v___f_6284_; lean_object* v___y_6286_; lean_object* v_lower_6287_; lean_object* v_upper_6288_; lean_object* v___y_6309_; lean_object* v___y_6310_; lean_object* v___y_6311_; lean_object* v___y_6312_; lean_object* v___y_6315_; lean_object* v_stop_6322_; lean_object* v___y_6324_; lean_object* v___y_6332_; lean_object* v___x_6340_; uint8_t v___x_6341_; 
v___f_6284_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___closed__0));
v_stop_6322_ = lean_nat_add(v_idx_6280_, v_maxReasonPhraseLength_6278_);
v___x_6340_ = lean_byte_array_size(v_array_6279_);
v___x_6341_ = lean_nat_dec_le(v_stop_6322_, v___x_6340_);
if (v___x_6341_ == 0)
{
v___y_6332_ = v___x_6340_;
goto v___jp_6331_;
}
else
{
lean_inc(v_stop_6322_);
v___y_6332_ = v_stop_6322_;
goto v___jp_6331_;
}
v___jp_6285_:
{
lean_object* v___x_6289_; lean_object* v___x_6290_; uint8_t v___x_6291_; 
v___x_6289_ = l_ByteArray_toByteSlice(v_array_6279_, v_lower_6287_, v_upper_6288_);
v___x_6290_ = l_ByteSlice_size(v___x_6289_);
v___x_6291_ = lean_nat_dec_eq(v___x_6290_, v_maxReasonPhraseLength_6278_);
lean_dec(v___x_6290_);
if (v___x_6291_ == 0)
{
v___y_6271_ = v___x_6289_;
v___y_6272_ = v___y_6286_;
goto v___jp_6270_;
}
else
{
lean_object* v___x_6292_; lean_object* v___x_6293_; lean_object* v_snd_6294_; lean_object* v_snd_6295_; uint8_t v___x_6296_; 
v___x_6292_ = lean_unsigned_to_nat(0u);
v___x_6293_ = l___private_Std_Internal_Parsec_ByteArray_0__Std_Internal_Parsec_ByteArray_scanWhile(v___f_6284_, v___x_6292_, v___y_6286_);
v_snd_6294_ = lean_ctor_get(v___x_6293_, 1);
lean_inc(v_snd_6294_);
lean_dec_ref(v___x_6293_);
v_snd_6295_ = lean_ctor_get(v_snd_6294_, 1);
v___x_6296_ = lean_unbox(v_snd_6295_);
if (v___x_6296_ == 0)
{
lean_object* v_fst_6297_; 
v_fst_6297_ = lean_ctor_get(v_snd_6294_, 0);
lean_inc(v_fst_6297_);
lean_dec(v_snd_6294_);
v___y_6271_ = v___x_6289_;
v___y_6272_ = v_fst_6297_;
goto v___jp_6270_;
}
else
{
lean_object* v_fst_6298_; lean_object* v___x_6300_; uint8_t v_isShared_6301_; uint8_t v_isSharedCheck_6306_; 
lean_dec_ref(v___x_6289_);
v_fst_6298_ = lean_ctor_get(v_snd_6294_, 0);
v_isSharedCheck_6306_ = !lean_is_exclusive(v_snd_6294_);
if (v_isSharedCheck_6306_ == 0)
{
lean_object* v_unused_6307_; 
v_unused_6307_ = lean_ctor_get(v_snd_6294_, 1);
lean_dec(v_unused_6307_);
v___x_6300_ = v_snd_6294_;
v_isShared_6301_ = v_isSharedCheck_6306_;
goto v_resetjp_6299_;
}
else
{
lean_inc(v_fst_6298_);
lean_dec(v_snd_6294_);
v___x_6300_ = lean_box(0);
v_isShared_6301_ = v_isSharedCheck_6306_;
goto v_resetjp_6299_;
}
v_resetjp_6299_:
{
lean_object* v___x_6302_; lean_object* v___x_6304_; 
v___x_6302_ = lean_box(0);
if (v_isShared_6301_ == 0)
{
lean_ctor_set_tag(v___x_6300_, 1);
lean_ctor_set(v___x_6300_, 1, v___x_6302_);
v___x_6304_ = v___x_6300_;
goto v_reusejp_6303_;
}
else
{
lean_object* v_reuseFailAlloc_6305_; 
v_reuseFailAlloc_6305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6305_, 0, v_fst_6298_);
lean_ctor_set(v_reuseFailAlloc_6305_, 1, v___x_6302_);
v___x_6304_ = v_reuseFailAlloc_6305_;
goto v_reusejp_6303_;
}
v_reusejp_6303_:
{
return v___x_6304_;
}
}
}
}
}
v___jp_6308_:
{
uint8_t v___x_6313_; 
v___x_6313_ = lean_nat_dec_le(v___y_6310_, v___y_6311_);
if (v___x_6313_ == 0)
{
lean_dec(v___y_6310_);
v___y_6286_ = v___y_6309_;
v_lower_6287_ = v___y_6312_;
v_upper_6288_ = v___y_6311_;
goto v___jp_6285_;
}
else
{
lean_dec(v___y_6311_);
v___y_6286_ = v___y_6309_;
v_lower_6287_ = v___y_6312_;
v_upper_6288_ = v___y_6310_;
goto v___jp_6285_;
}
}
v___jp_6314_:
{
lean_object* v___x_6317_; 
lean_inc(v___y_6315_);
lean_inc_ref(v_array_6279_);
if (v_isShared_6283_ == 0)
{
lean_ctor_set(v___x_6282_, 1, v___y_6315_);
v___x_6317_ = v___x_6282_;
goto v_reusejp_6316_;
}
else
{
lean_object* v_reuseFailAlloc_6321_; 
v_reuseFailAlloc_6321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6321_, 0, v_array_6279_);
lean_ctor_set(v_reuseFailAlloc_6321_, 1, v___y_6315_);
v___x_6317_ = v_reuseFailAlloc_6321_;
goto v_reusejp_6316_;
}
v_reusejp_6316_:
{
lean_object* v___x_6318_; lean_object* v___x_6319_; uint8_t v___x_6320_; 
v___x_6318_ = lean_unsigned_to_nat(0u);
v___x_6319_ = lean_byte_array_size(v_array_6279_);
v___x_6320_ = lean_nat_dec_le(v_idx_6280_, v___x_6318_);
if (v___x_6320_ == 0)
{
v___y_6309_ = v___x_6317_;
v___y_6310_ = v___y_6315_;
v___y_6311_ = v___x_6319_;
v___y_6312_ = v_idx_6280_;
goto v___jp_6308_;
}
else
{
lean_dec(v_idx_6280_);
v___y_6309_ = v___x_6317_;
v___y_6310_ = v___y_6315_;
v___y_6311_ = v___x_6319_;
v___y_6312_ = v___x_6318_;
goto v___jp_6308_;
}
}
}
v___jp_6323_:
{
lean_object* v___x_6325_; uint8_t v___x_6326_; 
v___x_6325_ = lean_byte_array_size(v_array_6279_);
v___x_6326_ = lean_nat_dec_le(v___x_6325_, v___y_6324_);
if (v___x_6326_ == 0)
{
lean_dec(v_stop_6322_);
v___y_6315_ = v___y_6324_;
goto v___jp_6314_;
}
else
{
uint8_t v___x_6327_; 
v___x_6327_ = lean_nat_dec_lt(v___y_6324_, v_stop_6322_);
lean_dec(v_stop_6322_);
if (v___x_6327_ == 0)
{
v___y_6315_ = v___y_6324_;
goto v___jp_6314_;
}
else
{
lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; 
lean_del_object(v___x_6282_);
lean_dec(v_idx_6280_);
v___x_6328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6328_, 0, v_array_6279_);
lean_ctor_set(v___x_6328_, 1, v___y_6324_);
v___x_6329_ = lean_box(0);
v___x_6330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6330_, 0, v___x_6328_);
lean_ctor_set(v___x_6330_, 1, v___x_6329_);
return v___x_6330_;
}
}
}
v___jp_6331_:
{
uint8_t v___x_6333_; 
v___x_6333_ = lean_nat_dec_le(v_idx_6280_, v___y_6332_);
if (v___x_6333_ == 0)
{
lean_dec(v___y_6332_);
lean_inc(v_idx_6280_);
v___y_6324_ = v_idx_6280_;
goto v___jp_6323_;
}
else
{
lean_object* v___x_6334_; uint8_t v___x_6335_; 
v___x_6334_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUpTo___closed__0);
v___x_6335_ = lean_nat_dec_lt(v___y_6332_, v___x_6334_);
if (v___x_6335_ == 0)
{
lean_dec(v___y_6332_);
lean_inc(v_idx_6280_);
v___y_6324_ = v_idx_6280_;
goto v___jp_6323_;
}
else
{
size_t v___x_6336_; size_t v___x_6337_; size_t v___x_6338_; lean_object* v___x_6339_; 
v___x_6336_ = lean_usize_of_nat(v_idx_6280_);
v___x_6337_ = lean_usize_of_nat(v___y_6332_);
lean_dec(v___y_6332_);
v___x_6338_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_scanUSize___at___00Std_Http_Protocol_H1_parseSingleHeader_spec__2___redArg(v_array_6279_, v___x_6336_, v___x_6337_);
v___x_6339_ = lean_usize_to_nat(v___x_6338_);
v___y_6324_ = v___x_6339_;
goto v___jp_6323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase___boxed(lean_object* v_limits_6343_, lean_object* v_a_6344_){
_start:
{
lean_object* v_res_6345_; 
v_res_6345_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6343_, v_a_6344_);
lean_dec_ref(v_limits_6343_);
return v_res_6345_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(lean_object* v_x_6346_){
_start:
{
if (!lean_is_scalar(v_x_6346_))
{
lean_object* v_head_6348_; lean_object* v_tail_6349_; uint32_t v___x_6355_; uint32_t v___x_6356_; uint8_t v___x_6357_; 
v_head_6348_ = lean_ctor_get(v_x_6346_, 0);
v_tail_6349_ = lean_ctor_get(v_x_6346_, 1);
v___x_6355_ = 9;
v___x_6356_ = lean_unbox_uint32(v_head_6348_);
v___x_6357_ = lean_uint32_dec_eq(v___x_6356_, v___x_6355_);
if (v___x_6357_ == 0)
{
uint32_t v___x_6358_; uint32_t v___x_6359_; uint8_t v___x_6360_; 
v___x_6358_ = 32;
v___x_6359_ = lean_unbox_uint32(v_head_6348_);
v___x_6360_ = lean_uint32_dec_eq(v___x_6359_, v___x_6358_);
if (v___x_6360_ == 0)
{
uint32_t v___x_6361_; uint32_t v___x_6362_; uint8_t v___x_6363_; 
v___x_6361_ = 33;
v___x_6362_ = lean_unbox_uint32(v_head_6348_);
v___x_6363_ = lean_uint32_dec_le(v___x_6361_, v___x_6362_);
if (v___x_6363_ == 0)
{
goto v___jp_6350_;
}
else
{
uint32_t v___x_6364_; uint32_t v___x_6365_; uint8_t v___x_6366_; 
v___x_6364_ = 126;
v___x_6365_ = lean_unbox_uint32(v_head_6348_);
v___x_6366_ = lean_uint32_dec_le(v___x_6365_, v___x_6364_);
if (v___x_6366_ == 0)
{
goto v___jp_6350_;
}
else
{
v_x_6346_ = v_tail_6349_;
goto _start;
}
}
}
else
{
v_x_6346_ = v_tail_6349_;
goto _start;
}
}
else
{
v_x_6346_ = v_tail_6349_;
goto _start;
}
v___jp_6350_:
{
uint32_t v___x_6351_; uint32_t v___x_6352_; uint8_t v___x_6353_; 
v___x_6351_ = 128;
v___x_6352_ = lean_unbox_uint32(v_head_6348_);
v___x_6353_ = lean_uint32_dec_le(v___x_6351_, v___x_6352_);
if (v___x_6353_ == 0)
{
return v___x_6353_;
}
else
{
v_x_6346_ = v_tail_6349_;
goto _start;
}
}
}
else
{
uint8_t v___x_6347_; 
v___x_6347_ = 1;
return v___x_6347_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0___boxed(lean_object* v_x_6370_){
_start:
{
uint8_t v_res_6371_; lean_object* v_r_6372_; 
v_res_6371_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v_x_6370_);
lean_dec(v_x_6370_);
v_r_6372_ = lean_box(v_res_6371_);
return v_r_6372_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(lean_object* v_limits_6376_, lean_object* v_a_6377_){
_start:
{
lean_object* v___y_6382_; lean_object* v___y_6386_; lean_object* v_array_6389_; lean_object* v_idx_6390_; lean_object* v___x_6391_; uint8_t v___x_6392_; 
v_array_6389_ = lean_ctor_get(v_a_6377_, 0);
v_idx_6390_ = lean_ctor_get(v_a_6377_, 1);
v___x_6391_ = lean_byte_array_size(v_array_6389_);
v___x_6392_ = lean_nat_dec_lt(v_idx_6390_, v___x_6391_);
if (v___x_6392_ == 0)
{
lean_object* v___x_6393_; lean_object* v___x_6394_; 
v___x_6393_ = lean_box(0);
v___x_6394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6394_, 0, v_a_6377_);
lean_ctor_set(v___x_6394_, 1, v___x_6393_);
return v___x_6394_;
}
else
{
uint8_t v_c_6395_; uint8_t v___x_6396_; uint8_t v___x_6397_; 
v_c_6395_ = lean_byte_array_fget(v_array_6389_, v_idx_6390_);
v___x_6396_ = 48;
v___x_6397_ = lean_uint8_dec_le(v___x_6396_, v_c_6395_);
if (v___x_6397_ == 0)
{
goto v___jp_6378_;
}
else
{
uint8_t v___x_6398_; uint8_t v___x_6399_; 
v___x_6398_ = 57;
v___x_6399_ = lean_uint8_dec_le(v_c_6395_, v___x_6398_);
if (v___x_6399_ == 0)
{
goto v___jp_6378_;
}
else
{
lean_object* v___x_6401_; uint8_t v_isShared_6402_; uint8_t v_isSharedCheck_6499_; 
lean_inc(v_idx_6390_);
lean_inc_ref(v_array_6389_);
v_isSharedCheck_6499_ = !lean_is_exclusive(v_a_6377_);
if (v_isSharedCheck_6499_ == 0)
{
lean_object* v_unused_6500_; lean_object* v_unused_6501_; 
v_unused_6500_ = lean_ctor_get(v_a_6377_, 1);
lean_dec(v_unused_6500_);
v_unused_6501_ = lean_ctor_get(v_a_6377_, 0);
lean_dec(v_unused_6501_);
v___x_6401_ = v_a_6377_;
v_isShared_6402_ = v_isSharedCheck_6499_;
goto v_resetjp_6400_;
}
else
{
lean_dec(v_a_6377_);
v___x_6401_ = lean_box(0);
v_isShared_6402_ = v_isSharedCheck_6499_;
goto v_resetjp_6400_;
}
v_resetjp_6400_:
{
lean_object* v___x_6403_; lean_object* v___x_6404_; lean_object* v_it_x27_6406_; 
v___x_6403_ = lean_unsigned_to_nat(1u);
v___x_6404_ = lean_nat_add(v_idx_6390_, v___x_6403_);
lean_dec(v_idx_6390_);
lean_inc(v___x_6404_);
lean_inc_ref(v_array_6389_);
if (v_isShared_6402_ == 0)
{
lean_ctor_set(v___x_6401_, 1, v___x_6404_);
v_it_x27_6406_ = v___x_6401_;
goto v_reusejp_6405_;
}
else
{
lean_object* v_reuseFailAlloc_6498_; 
v_reuseFailAlloc_6498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6498_, 0, v_array_6389_);
lean_ctor_set(v_reuseFailAlloc_6498_, 1, v___x_6404_);
v_it_x27_6406_ = v_reuseFailAlloc_6498_;
goto v_reusejp_6405_;
}
v_reusejp_6405_:
{
uint8_t v___x_6410_; 
v___x_6410_ = lean_nat_dec_lt(v___x_6404_, v___x_6391_);
if (v___x_6410_ == 0)
{
lean_object* v___x_6411_; lean_object* v___x_6412_; 
lean_dec(v___x_6404_);
lean_dec_ref(v_array_6389_);
v___x_6411_ = lean_box(0);
v___x_6412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6412_, 0, v_it_x27_6406_);
lean_ctor_set(v___x_6412_, 1, v___x_6411_);
return v___x_6412_;
}
else
{
uint8_t v_c_6413_; uint8_t v___x_6414_; 
v_c_6413_ = lean_byte_array_fget(v_array_6389_, v___x_6404_);
v___x_6414_ = lean_uint8_dec_le(v___x_6396_, v_c_6413_);
if (v___x_6414_ == 0)
{
lean_dec(v___x_6404_);
lean_dec_ref(v_array_6389_);
goto v___jp_6407_;
}
else
{
uint8_t v___x_6415_; 
v___x_6415_ = lean_uint8_dec_le(v_c_6413_, v___x_6398_);
if (v___x_6415_ == 0)
{
lean_dec(v___x_6404_);
lean_dec_ref(v_array_6389_);
goto v___jp_6407_;
}
else
{
lean_object* v___x_6416_; lean_object* v_it_x27_6417_; uint8_t v___x_6421_; 
lean_dec_ref(v_it_x27_6406_);
v___x_6416_ = lean_nat_add(v___x_6404_, v___x_6403_);
lean_dec(v___x_6404_);
lean_inc(v___x_6416_);
lean_inc_ref(v_array_6389_);
v_it_x27_6417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6417_, 0, v_array_6389_);
lean_ctor_set(v_it_x27_6417_, 1, v___x_6416_);
v___x_6421_ = lean_nat_dec_lt(v___x_6416_, v___x_6391_);
if (v___x_6421_ == 0)
{
lean_object* v___x_6422_; lean_object* v___x_6423_; 
lean_dec(v___x_6416_);
lean_dec_ref(v_array_6389_);
v___x_6422_ = lean_box(0);
v___x_6423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6423_, 0, v_it_x27_6417_);
lean_ctor_set(v___x_6423_, 1, v___x_6422_);
return v___x_6423_;
}
else
{
uint8_t v_c_6424_; uint8_t v___x_6425_; 
v_c_6424_ = lean_byte_array_fget(v_array_6389_, v___x_6416_);
v___x_6425_ = lean_uint8_dec_le(v___x_6396_, v_c_6424_);
if (v___x_6425_ == 0)
{
lean_dec(v___x_6416_);
lean_dec_ref(v_array_6389_);
goto v___jp_6418_;
}
else
{
uint8_t v___x_6426_; 
v___x_6426_ = lean_uint8_dec_le(v_c_6424_, v___x_6398_);
if (v___x_6426_ == 0)
{
lean_dec(v___x_6416_);
lean_dec_ref(v_array_6389_);
goto v___jp_6418_;
}
else
{
lean_object* v___x_6427_; uint32_t v___x_6428_; uint32_t v___x_6429_; lean_object* v___x_6430_; lean_object* v_it_x27_6431_; uint32_t v___x_6432_; lean_object* v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; lean_object* v___x_6439_; lean_object* v___x_6440_; lean_object* v___x_6441_; lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___y_6446_; lean_object* v___y_6447_; lean_object* v_pos_6478_; lean_object* v_idx_6479_; lean_object* v_err_6480_; uint8_t v___x_6484_; 
lean_dec_ref_known(v_it_x27_6417_, 2);
v___x_6427_ = lean_unsigned_to_nat(48u);
v___x_6428_ = lean_uint8_to_uint32(v_c_6395_);
v___x_6429_ = lean_uint8_to_uint32(v_c_6413_);
v___x_6430_ = lean_nat_add(v___x_6416_, v___x_6403_);
lean_dec(v___x_6416_);
lean_inc(v___x_6430_);
lean_inc_ref(v_array_6389_);
v_it_x27_6431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_6431_, 0, v_array_6389_);
lean_ctor_set(v_it_x27_6431_, 1, v___x_6430_);
v___x_6432_ = lean_uint8_to_uint32(v_c_6424_);
v___x_6433_ = lean_uint32_to_nat(v___x_6428_);
v___x_6434_ = lean_nat_sub(v___x_6433_, v___x_6427_);
lean_dec(v___x_6433_);
v___x_6435_ = lean_unsigned_to_nat(100u);
v___x_6436_ = lean_nat_mul(v___x_6434_, v___x_6435_);
lean_dec(v___x_6434_);
v___x_6437_ = lean_uint32_to_nat(v___x_6429_);
v___x_6438_ = lean_nat_sub(v___x_6437_, v___x_6427_);
lean_dec(v___x_6437_);
v___x_6439_ = lean_unsigned_to_nat(10u);
v___x_6440_ = lean_nat_mul(v___x_6438_, v___x_6439_);
lean_dec(v___x_6438_);
v___x_6441_ = lean_nat_add(v___x_6436_, v___x_6440_);
lean_dec(v___x_6440_);
lean_dec(v___x_6436_);
v___x_6442_ = lean_uint32_to_nat(v___x_6432_);
v___x_6443_ = lean_nat_sub(v___x_6442_, v___x_6427_);
lean_dec(v___x_6442_);
v___x_6444_ = lean_nat_add(v___x_6441_, v___x_6443_);
lean_dec(v___x_6443_);
lean_dec(v___x_6441_);
v___x_6484_ = lean_nat_dec_lt(v___x_6430_, v___x_6391_);
if (v___x_6484_ == 0)
{
lean_object* v___x_6485_; 
lean_dec_ref(v_array_6389_);
v___x_6485_ = lean_box(0);
lean_inc(v___x_6430_);
v_pos_6478_ = v_it_x27_6431_;
v_idx_6479_ = v___x_6430_;
v_err_6480_ = v___x_6485_;
goto v___jp_6477_;
}
else
{
uint8_t v___x_6486_; uint8_t v_got_6487_; uint8_t v___x_6488_; 
v___x_6486_ = 32;
v_got_6487_ = lean_byte_array_fget(v_array_6389_, v___x_6430_);
v___x_6488_ = lean_uint8_dec_eq(v_got_6487_, v___x_6486_);
if (v___x_6488_ == 0)
{
lean_object* v___x_6489_; 
lean_dec_ref(v_array_6389_);
v___x_6489_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
lean_inc(v___x_6430_);
v_pos_6478_ = v_it_x27_6431_;
v_idx_6479_ = v___x_6430_;
v_err_6480_ = v___x_6489_;
goto v___jp_6477_;
}
else
{
lean_object* v___x_6490_; lean_object* v___x_6491_; lean_object* v___x_6492_; 
lean_dec_ref_known(v_it_x27_6431_, 2);
v___x_6490_ = lean_nat_add(v___x_6430_, v___x_6403_);
v___x_6491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6491_, 0, v_array_6389_);
lean_ctor_set(v___x_6491_, 1, v___x_6490_);
v___x_6492_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseReasonPhrase(v_limits_6376_, v___x_6491_);
if (lean_ptr_tag(v___x_6492_) == 0)
{
lean_object* v_pos_6493_; lean_object* v_res_6494_; 
lean_dec(v___x_6430_);
v_pos_6493_ = lean_ctor_get(v___x_6492_, 0);
lean_inc(v_pos_6493_);
v_res_6494_ = lean_ctor_get(v___x_6492_, 1);
lean_inc(v_res_6494_);
lean_dec_ref_known(v___x_6492_, 2);
v___y_6446_ = v_pos_6493_;
v___y_6447_ = v_res_6494_;
goto v___jp_6445_;
}
else
{
lean_object* v_pos_6495_; lean_object* v___x_6496_; lean_object* v_idx_6497_; 
v_pos_6495_ = lean_ctor_get(v___x_6492_, 0);
lean_inc(v_pos_6495_);
lean_dec_ref_known(v___x_6492_, 2);
v___x_6496_ = lean_box(0);
v_idx_6497_ = lean_ctor_get(v_pos_6495_, 1);
lean_inc(v_idx_6497_);
v_pos_6478_ = v_pos_6495_;
v_idx_6479_ = v_idx_6497_;
v_err_6480_ = v___x_6496_;
goto v___jp_6477_;
}
}
}
v___jp_6445_:
{
lean_object* v___x_6448_; lean_object* v___x_6449_; 
v___x_6448_ = lean_obj_once(&l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1, &l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1_once, _init_l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_crlf___closed__1);
v___x_6449_ = l_Std_Internal_Parsec_ByteArray_skipBytes(v___x_6448_, v___y_6446_);
if (lean_ptr_tag(v___x_6449_) == 0)
{
lean_object* v_pos_6450_; lean_object* v___x_6452_; uint8_t v_isShared_6453_; uint8_t v_isSharedCheck_6466_; 
v_pos_6450_ = lean_ctor_get(v___x_6449_, 0);
v_isSharedCheck_6466_ = !lean_is_exclusive(v___x_6449_);
if (v_isSharedCheck_6466_ == 0)
{
lean_object* v_unused_6467_; 
v_unused_6467_ = lean_ctor_get(v___x_6449_, 1);
lean_dec(v_unused_6467_);
v___x_6452_ = v___x_6449_;
v_isShared_6453_ = v_isSharedCheck_6466_;
goto v_resetjp_6451_;
}
else
{
lean_inc(v_pos_6450_);
lean_dec(v___x_6449_);
v___x_6452_ = lean_box(0);
v_isShared_6453_ = v_isSharedCheck_6466_;
goto v_resetjp_6451_;
}
v_resetjp_6451_:
{
uint8_t v___x_6454_; 
v___x_6454_ = lean_nat_dec_lt(v___x_6444_, v___x_6435_);
if (v___x_6454_ == 0)
{
lean_object* v___x_6455_; uint8_t v___x_6456_; 
v___x_6455_ = lean_unsigned_to_nat(600u);
v___x_6456_ = lean_nat_dec_le(v___x_6455_, v___x_6444_);
if (v___x_6456_ == 0)
{
lean_object* v___x_6457_; uint8_t v___x_6458_; 
lean_inc_ref(v___y_6447_);
v___x_6457_ = l_String_toListImpl(v___y_6447_);
v___x_6458_ = l_List_all___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode_spec__0(v___x_6457_);
lean_dec(v___x_6457_);
if (v___x_6458_ == 0)
{
lean_del_object(v___x_6452_);
lean_dec_ref(v___y_6447_);
lean_dec(v___x_6444_);
v___y_6386_ = v_pos_6450_;
goto v___jp_6385_;
}
else
{
lean_object* v___x_6459_; uint16_t v___x_6460_; lean_object* v___x_6461_; 
v___x_6459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6459_, 0, v___y_6447_);
v___x_6460_ = lean_uint16_of_nat(v___x_6444_);
lean_dec(v___x_6444_);
v___x_6461_ = l_Std_Http_Status_ofCode(v___x_6459_, v___x_6460_);
if (lean_obj_tag(v___x_6461_) == 1)
{
lean_object* v_val_6462_; lean_object* v___x_6464_; 
v_val_6462_ = lean_ctor_get(v___x_6461_, 0);
lean_inc(v_val_6462_);
lean_dec_ref_known(v___x_6461_, 1);
if (v_isShared_6453_ == 0)
{
lean_ctor_set(v___x_6452_, 1, v_val_6462_);
v___x_6464_ = v___x_6452_;
goto v_reusejp_6463_;
}
else
{
lean_object* v_reuseFailAlloc_6465_; 
v_reuseFailAlloc_6465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6465_, 0, v_pos_6450_);
lean_ctor_set(v_reuseFailAlloc_6465_, 1, v_val_6462_);
v___x_6464_ = v_reuseFailAlloc_6465_;
goto v_reusejp_6463_;
}
v_reusejp_6463_:
{
return v___x_6464_;
}
}
else
{
lean_dec(v___x_6461_);
lean_del_object(v___x_6452_);
v___y_6386_ = v_pos_6450_;
goto v___jp_6385_;
}
}
}
else
{
lean_del_object(v___x_6452_);
lean_dec_ref(v___y_6447_);
lean_dec(v___x_6444_);
v___y_6382_ = v_pos_6450_;
goto v___jp_6381_;
}
}
else
{
lean_del_object(v___x_6452_);
lean_dec_ref(v___y_6447_);
lean_dec(v___x_6444_);
v___y_6382_ = v_pos_6450_;
goto v___jp_6381_;
}
}
}
else
{
lean_object* v_pos_6468_; lean_object* v_err_6469_; lean_object* v___x_6471_; uint8_t v_isShared_6472_; uint8_t v_isSharedCheck_6476_; 
lean_dec_ref(v___y_6447_);
lean_dec(v___x_6444_);
v_pos_6468_ = lean_ctor_get(v___x_6449_, 0);
v_err_6469_ = lean_ctor_get(v___x_6449_, 1);
v_isSharedCheck_6476_ = !lean_is_exclusive(v___x_6449_);
if (v_isSharedCheck_6476_ == 0)
{
v___x_6471_ = v___x_6449_;
v_isShared_6472_ = v_isSharedCheck_6476_;
goto v_resetjp_6470_;
}
else
{
lean_inc(v_err_6469_);
lean_inc(v_pos_6468_);
lean_dec(v___x_6449_);
v___x_6471_ = lean_box(0);
v_isShared_6472_ = v_isSharedCheck_6476_;
goto v_resetjp_6470_;
}
v_resetjp_6470_:
{
lean_object* v___x_6474_; 
if (v_isShared_6472_ == 0)
{
v___x_6474_ = v___x_6471_;
goto v_reusejp_6473_;
}
else
{
lean_object* v_reuseFailAlloc_6475_; 
v_reuseFailAlloc_6475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6475_, 0, v_pos_6468_);
lean_ctor_set(v_reuseFailAlloc_6475_, 1, v_err_6469_);
v___x_6474_ = v_reuseFailAlloc_6475_;
goto v_reusejp_6473_;
}
v_reusejp_6473_:
{
return v___x_6474_;
}
}
}
}
v___jp_6477_:
{
uint8_t v___x_6481_; 
v___x_6481_ = lean_nat_dec_eq(v___x_6430_, v_idx_6479_);
lean_dec(v_idx_6479_);
lean_dec(v___x_6430_);
if (v___x_6481_ == 0)
{
lean_object* v___x_6482_; 
lean_dec(v___x_6444_);
lean_inc(v_err_6480_);
v___x_6482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6482_, 0, v_pos_6478_);
lean_ctor_set(v___x_6482_, 1, v_err_6480_);
return v___x_6482_;
}
else
{
lean_object* v___x_6483_; 
v___x_6483_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseSingleHeader___closed__0));
v___y_6446_ = v_pos_6478_;
v___y_6447_ = v___x_6483_;
goto v___jp_6445_;
}
}
}
}
}
v___jp_6418_:
{
lean_object* v___x_6419_; lean_object* v___x_6420_; 
v___x_6419_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6420_, 0, v_it_x27_6417_);
lean_ctor_set(v___x_6420_, 1, v___x_6419_);
return v___x_6420_;
}
}
}
}
v___jp_6407_:
{
lean_object* v___x_6408_; lean_object* v___x_6409_; 
v___x_6408_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6409_, 0, v_it_x27_6406_);
lean_ctor_set(v___x_6409_, 1, v___x_6408_);
return v___x_6409_;
}
}
}
}
}
}
v___jp_6378_:
{
lean_object* v___x_6379_; lean_object* v___x_6380_; 
v___x_6379_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber___closed__3));
v___x_6380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6380_, 0, v_a_6377_);
lean_ctor_set(v___x_6380_, 1, v___x_6379_);
return v___x_6380_;
}
v___jp_6381_:
{
lean_object* v___x_6383_; lean_object* v___x_6384_; 
v___x_6383_ = lean_box(52);
v___x_6384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6384_, 0, v___y_6382_);
lean_ctor_set(v___x_6384_, 1, v___x_6383_);
return v___x_6384_;
}
v___jp_6385_:
{
lean_object* v___x_6387_; lean_object* v___x_6388_; 
v___x_6387_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___closed__1));
v___x_6388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6388_, 0, v___y_6386_);
lean_ctor_set(v___x_6388_, 1, v___x_6387_);
return v___x_6388_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode___boxed(lean_object* v_limits_6502_, lean_object* v_a_6503_){
_start:
{
lean_object* v_res_6504_; 
v_res_6504_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6502_, v_a_6503_);
lean_dec_ref(v_limits_6502_);
return v_res_6504_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine(lean_object* v_limits_6505_, lean_object* v_a_6506_){
_start:
{
lean_object* v___x_6507_; 
v___x_6507_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6506_);
if (lean_ptr_tag(v___x_6507_) == 0)
{
lean_object* v_pos_6508_; lean_object* v_res_6509_; lean_object* v___x_6511_; uint8_t v_isShared_6512_; uint8_t v_isSharedCheck_6583_; 
v_pos_6508_ = lean_ctor_get(v___x_6507_, 0);
v_res_6509_ = lean_ctor_get(v___x_6507_, 1);
v_isSharedCheck_6583_ = !lean_is_exclusive(v___x_6507_);
if (v_isSharedCheck_6583_ == 0)
{
v___x_6511_ = v___x_6507_;
v_isShared_6512_ = v_isSharedCheck_6583_;
goto v_resetjp_6510_;
}
else
{
lean_inc(v_res_6509_);
lean_inc(v_pos_6508_);
lean_dec(v___x_6507_);
v___x_6511_ = lean_box(0);
v_isShared_6512_ = v_isSharedCheck_6583_;
goto v_resetjp_6510_;
}
v_resetjp_6510_:
{
lean_object* v_array_6513_; lean_object* v_idx_6514_; lean_object* v___x_6515_; uint8_t v___x_6516_; 
v_array_6513_ = lean_ctor_get(v_pos_6508_, 0);
v_idx_6514_ = lean_ctor_get(v_pos_6508_, 1);
v___x_6515_ = lean_byte_array_size(v_array_6513_);
v___x_6516_ = lean_nat_dec_lt(v_idx_6514_, v___x_6515_);
if (v___x_6516_ == 0)
{
lean_object* v___x_6517_; lean_object* v___x_6519_; 
lean_dec(v_res_6509_);
v___x_6517_ = lean_box(0);
if (v_isShared_6512_ == 0)
{
lean_ctor_set_tag(v___x_6511_, 1);
lean_ctor_set(v___x_6511_, 1, v___x_6517_);
v___x_6519_ = v___x_6511_;
goto v_reusejp_6518_;
}
else
{
lean_object* v_reuseFailAlloc_6520_; 
v_reuseFailAlloc_6520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6520_, 0, v_pos_6508_);
lean_ctor_set(v_reuseFailAlloc_6520_, 1, v___x_6517_);
v___x_6519_ = v_reuseFailAlloc_6520_;
goto v_reusejp_6518_;
}
v_reusejp_6518_:
{
return v___x_6519_;
}
}
else
{
uint8_t v___x_6521_; uint8_t v_got_6522_; uint8_t v___x_6523_; 
v___x_6521_ = 32;
v_got_6522_ = lean_byte_array_fget(v_array_6513_, v_idx_6514_);
v___x_6523_ = lean_uint8_dec_eq(v_got_6522_, v___x_6521_);
if (v___x_6523_ == 0)
{
lean_object* v___x_6524_; lean_object* v___x_6526_; 
lean_dec(v_res_6509_);
v___x_6524_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6512_ == 0)
{
lean_ctor_set_tag(v___x_6511_, 1);
lean_ctor_set(v___x_6511_, 1, v___x_6524_);
v___x_6526_ = v___x_6511_;
goto v_reusejp_6525_;
}
else
{
lean_object* v_reuseFailAlloc_6527_; 
v_reuseFailAlloc_6527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6527_, 0, v_pos_6508_);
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
lean_object* v___x_6529_; uint8_t v_isShared_6530_; uint8_t v_isSharedCheck_6580_; 
lean_inc(v_idx_6514_);
lean_inc_ref(v_array_6513_);
v_isSharedCheck_6580_ = !lean_is_exclusive(v_pos_6508_);
if (v_isSharedCheck_6580_ == 0)
{
lean_object* v_unused_6581_; lean_object* v_unused_6582_; 
v_unused_6581_ = lean_ctor_get(v_pos_6508_, 1);
lean_dec(v_unused_6581_);
v_unused_6582_ = lean_ctor_get(v_pos_6508_, 0);
lean_dec(v_unused_6582_);
v___x_6529_ = v_pos_6508_;
v_isShared_6530_ = v_isSharedCheck_6580_;
goto v_resetjp_6528_;
}
else
{
lean_dec(v_pos_6508_);
v___x_6529_ = lean_box(0);
v_isShared_6530_ = v_isSharedCheck_6580_;
goto v_resetjp_6528_;
}
v_resetjp_6528_:
{
lean_object* v_fst_6531_; lean_object* v_snd_6532_; lean_object* v___x_6534_; uint8_t v_isShared_6535_; uint8_t v_isSharedCheck_6579_; 
v_fst_6531_ = lean_ctor_get(v_res_6509_, 0);
v_snd_6532_ = lean_ctor_get(v_res_6509_, 1);
v_isSharedCheck_6579_ = !lean_is_exclusive(v_res_6509_);
if (v_isSharedCheck_6579_ == 0)
{
v___x_6534_ = v_res_6509_;
v_isShared_6535_ = v_isSharedCheck_6579_;
goto v_resetjp_6533_;
}
else
{
lean_inc(v_snd_6532_);
lean_inc(v_fst_6531_);
lean_dec(v_res_6509_);
v___x_6534_ = lean_box(0);
v_isShared_6535_ = v_isSharedCheck_6579_;
goto v_resetjp_6533_;
}
v_resetjp_6533_:
{
lean_object* v___x_6536_; lean_object* v___x_6537_; lean_object* v___x_6539_; 
v___x_6536_ = lean_unsigned_to_nat(1u);
v___x_6537_ = lean_nat_add(v_idx_6514_, v___x_6536_);
lean_dec(v_idx_6514_);
if (v_isShared_6530_ == 0)
{
lean_ctor_set(v___x_6529_, 1, v___x_6537_);
v___x_6539_ = v___x_6529_;
goto v_reusejp_6538_;
}
else
{
lean_object* v_reuseFailAlloc_6578_; 
v_reuseFailAlloc_6578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6578_, 0, v_array_6513_);
lean_ctor_set(v_reuseFailAlloc_6578_, 1, v___x_6537_);
v___x_6539_ = v_reuseFailAlloc_6578_;
goto v_reusejp_6538_;
}
v_reusejp_6538_:
{
lean_object* v___x_6540_; 
v___x_6540_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6505_, v___x_6539_);
if (lean_ptr_tag(v___x_6540_) == 0)
{
lean_object* v_pos_6541_; lean_object* v_res_6542_; lean_object* v___x_6544_; uint8_t v_isShared_6545_; uint8_t v_isSharedCheck_6568_; 
v_pos_6541_ = lean_ctor_get(v___x_6540_, 0);
v_res_6542_ = lean_ctor_get(v___x_6540_, 1);
v_isSharedCheck_6568_ = !lean_is_exclusive(v___x_6540_);
if (v_isSharedCheck_6568_ == 0)
{
v___x_6544_ = v___x_6540_;
v_isShared_6545_ = v_isSharedCheck_6568_;
goto v_resetjp_6543_;
}
else
{
lean_inc(v_res_6542_);
lean_inc(v_pos_6541_);
lean_dec(v___x_6540_);
v___x_6544_ = lean_box(0);
v_isShared_6545_ = v_isSharedCheck_6568_;
goto v_resetjp_6543_;
}
v_resetjp_6543_:
{
uint8_t v___x_6551_; 
v___x_6551_ = lean_nat_dec_eq(v_fst_6531_, v___x_6536_);
lean_dec(v_fst_6531_);
if (v___x_6551_ == 0)
{
lean_del_object(v___x_6534_);
goto v___jp_6552_;
}
else
{
uint8_t v___x_6561_; 
v___x_6561_ = lean_nat_dec_le(v___x_6536_, v_snd_6532_);
if (v___x_6561_ == 0)
{
lean_del_object(v___x_6534_);
goto v___jp_6552_;
}
else
{
uint8_t v___x_6562_; lean_object* v___x_6563_; lean_object* v___x_6564_; lean_object* v___x_6566_; 
lean_del_object(v___x_6544_);
lean_dec(v_snd_6532_);
lean_del_object(v___x_6511_);
v___x_6562_ = 1;
v___x_6563_ = l_Std_Http_Headers_empty;
v___x_6564_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6564_, 0, v_res_6542_);
lean_ctor_set(v___x_6564_, 1, v___x_6563_);
lean_ctor_set_uint8(v___x_6564_, sizeof(void*)*2, v___x_6562_);
if (v_isShared_6535_ == 0)
{
lean_ctor_set(v___x_6534_, 1, v___x_6564_);
lean_ctor_set(v___x_6534_, 0, v_pos_6541_);
v___x_6566_ = v___x_6534_;
goto v_reusejp_6565_;
}
else
{
lean_object* v_reuseFailAlloc_6567_; 
v_reuseFailAlloc_6567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6567_, 0, v_pos_6541_);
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
v___jp_6546_:
{
lean_object* v___x_6547_; lean_object* v___x_6549_; 
v___x_6547_ = ((lean_object*)(l_Std_Http_Protocol_H1_parseRequestLine___closed__1));
if (v_isShared_6545_ == 0)
{
lean_ctor_set_tag(v___x_6544_, 1);
lean_ctor_set(v___x_6544_, 1, v___x_6547_);
v___x_6549_ = v___x_6544_;
goto v_reusejp_6548_;
}
else
{
lean_object* v_reuseFailAlloc_6550_; 
v_reuseFailAlloc_6550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6550_, 0, v_pos_6541_);
lean_ctor_set(v_reuseFailAlloc_6550_, 1, v___x_6547_);
v___x_6549_ = v_reuseFailAlloc_6550_;
goto v_reusejp_6548_;
}
v_reusejp_6548_:
{
return v___x_6549_;
}
}
v___jp_6552_:
{
if (v___x_6551_ == 0)
{
lean_dec(v_res_6542_);
lean_dec(v_snd_6532_);
lean_del_object(v___x_6511_);
goto v___jp_6546_;
}
else
{
lean_object* v___x_6553_; uint8_t v___x_6554_; 
v___x_6553_ = lean_unsigned_to_nat(0u);
v___x_6554_ = lean_nat_dec_eq(v_snd_6532_, v___x_6553_);
lean_dec(v_snd_6532_);
if (v___x_6554_ == 0)
{
lean_dec(v_res_6542_);
lean_del_object(v___x_6511_);
goto v___jp_6546_;
}
else
{
uint8_t v___x_6555_; lean_object* v___x_6556_; lean_object* v___x_6557_; lean_object* v___x_6559_; 
lean_del_object(v___x_6544_);
v___x_6555_ = 0;
v___x_6556_ = l_Std_Http_Headers_empty;
v___x_6557_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6557_, 0, v_res_6542_);
lean_ctor_set(v___x_6557_, 1, v___x_6556_);
lean_ctor_set_uint8(v___x_6557_, sizeof(void*)*2, v___x_6555_);
if (v_isShared_6512_ == 0)
{
lean_ctor_set(v___x_6511_, 1, v___x_6557_);
lean_ctor_set(v___x_6511_, 0, v_pos_6541_);
v___x_6559_ = v___x_6511_;
goto v_reusejp_6558_;
}
else
{
lean_object* v_reuseFailAlloc_6560_; 
v_reuseFailAlloc_6560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6560_, 0, v_pos_6541_);
lean_ctor_set(v_reuseFailAlloc_6560_, 1, v___x_6557_);
v___x_6559_ = v_reuseFailAlloc_6560_;
goto v_reusejp_6558_;
}
v_reusejp_6558_:
{
return v___x_6559_;
}
}
}
}
}
}
else
{
lean_object* v_pos_6569_; lean_object* v_err_6570_; lean_object* v___x_6572_; uint8_t v_isShared_6573_; uint8_t v_isSharedCheck_6577_; 
lean_del_object(v___x_6534_);
lean_dec(v_snd_6532_);
lean_dec(v_fst_6531_);
lean_del_object(v___x_6511_);
v_pos_6569_ = lean_ctor_get(v___x_6540_, 0);
v_err_6570_ = lean_ctor_get(v___x_6540_, 1);
v_isSharedCheck_6577_ = !lean_is_exclusive(v___x_6540_);
if (v_isSharedCheck_6577_ == 0)
{
v___x_6572_ = v___x_6540_;
v_isShared_6573_ = v_isSharedCheck_6577_;
goto v_resetjp_6571_;
}
else
{
lean_inc(v_err_6570_);
lean_inc(v_pos_6569_);
lean_dec(v___x_6540_);
v___x_6572_ = lean_box(0);
v_isShared_6573_ = v_isSharedCheck_6577_;
goto v_resetjp_6571_;
}
v_resetjp_6571_:
{
lean_object* v___x_6575_; 
if (v_isShared_6573_ == 0)
{
v___x_6575_ = v___x_6572_;
goto v_reusejp_6574_;
}
else
{
lean_object* v_reuseFailAlloc_6576_; 
v_reuseFailAlloc_6576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6576_, 0, v_pos_6569_);
lean_ctor_set(v_reuseFailAlloc_6576_, 1, v_err_6570_);
v___x_6575_ = v_reuseFailAlloc_6576_;
goto v_reusejp_6574_;
}
v_reusejp_6574_:
{
return v___x_6575_;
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
lean_object* v_pos_6584_; lean_object* v_err_6585_; lean_object* v___x_6587_; uint8_t v_isShared_6588_; uint8_t v_isSharedCheck_6592_; 
v_pos_6584_ = lean_ctor_get(v___x_6507_, 0);
v_err_6585_ = lean_ctor_get(v___x_6507_, 1);
v_isSharedCheck_6592_ = !lean_is_exclusive(v___x_6507_);
if (v_isSharedCheck_6592_ == 0)
{
v___x_6587_ = v___x_6507_;
v_isShared_6588_ = v_isSharedCheck_6592_;
goto v_resetjp_6586_;
}
else
{
lean_inc(v_err_6585_);
lean_inc(v_pos_6584_);
lean_dec(v___x_6507_);
v___x_6587_ = lean_box(0);
v_isShared_6588_ = v_isSharedCheck_6592_;
goto v_resetjp_6586_;
}
v_resetjp_6586_:
{
lean_object* v___x_6590_; 
if (v_isShared_6588_ == 0)
{
v___x_6590_ = v___x_6587_;
goto v_reusejp_6589_;
}
else
{
lean_object* v_reuseFailAlloc_6591_; 
v_reuseFailAlloc_6591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6591_, 0, v_pos_6584_);
lean_ctor_set(v_reuseFailAlloc_6591_, 1, v_err_6585_);
v___x_6590_ = v_reuseFailAlloc_6591_;
goto v_reusejp_6589_;
}
v_reusejp_6589_:
{
return v___x_6590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLine___boxed(lean_object* v_limits_6593_, lean_object* v_a_6594_){
_start:
{
lean_object* v_res_6595_; 
v_res_6595_ = l_Std_Http_Protocol_H1_parseStatusLine(v_limits_6593_, v_a_6594_);
lean_dec_ref(v_limits_6593_);
return v_res_6595_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion(lean_object* v_limits_6596_, lean_object* v_a_6597_){
_start:
{
lean_object* v___x_6598_; 
v___x_6598_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseHttpVersionNumber(v_a_6597_);
if (lean_ptr_tag(v___x_6598_) == 0)
{
lean_object* v_pos_6599_; lean_object* v_res_6600_; lean_object* v___x_6602_; uint8_t v_isShared_6603_; uint8_t v_isSharedCheck_6663_; 
v_pos_6599_ = lean_ctor_get(v___x_6598_, 0);
v_res_6600_ = lean_ctor_get(v___x_6598_, 1);
v_isSharedCheck_6663_ = !lean_is_exclusive(v___x_6598_);
if (v_isSharedCheck_6663_ == 0)
{
v___x_6602_ = v___x_6598_;
v_isShared_6603_ = v_isSharedCheck_6663_;
goto v_resetjp_6601_;
}
else
{
lean_inc(v_res_6600_);
lean_inc(v_pos_6599_);
lean_dec(v___x_6598_);
v___x_6602_ = lean_box(0);
v_isShared_6603_ = v_isSharedCheck_6663_;
goto v_resetjp_6601_;
}
v_resetjp_6601_:
{
lean_object* v_array_6604_; lean_object* v_idx_6605_; lean_object* v___x_6606_; uint8_t v___x_6607_; 
v_array_6604_ = lean_ctor_get(v_pos_6599_, 0);
v_idx_6605_ = lean_ctor_get(v_pos_6599_, 1);
v___x_6606_ = lean_byte_array_size(v_array_6604_);
v___x_6607_ = lean_nat_dec_lt(v_idx_6605_, v___x_6606_);
if (v___x_6607_ == 0)
{
lean_object* v___x_6608_; lean_object* v___x_6610_; 
lean_dec(v_res_6600_);
v___x_6608_ = lean_box(0);
if (v_isShared_6603_ == 0)
{
lean_ctor_set_tag(v___x_6602_, 1);
lean_ctor_set(v___x_6602_, 1, v___x_6608_);
v___x_6610_ = v___x_6602_;
goto v_reusejp_6609_;
}
else
{
lean_object* v_reuseFailAlloc_6611_; 
v_reuseFailAlloc_6611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6611_, 0, v_pos_6599_);
lean_ctor_set(v_reuseFailAlloc_6611_, 1, v___x_6608_);
v___x_6610_ = v_reuseFailAlloc_6611_;
goto v_reusejp_6609_;
}
v_reusejp_6609_:
{
return v___x_6610_;
}
}
else
{
uint8_t v___x_6612_; uint8_t v_got_6613_; uint8_t v___x_6614_; 
v___x_6612_ = 32;
v_got_6613_ = lean_byte_array_fget(v_array_6604_, v_idx_6605_);
v___x_6614_ = lean_uint8_dec_eq(v_got_6613_, v___x_6612_);
if (v___x_6614_ == 0)
{
lean_object* v___x_6615_; lean_object* v___x_6617_; 
lean_dec(v_res_6600_);
v___x_6615_ = ((lean_object*)(l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_sp___closed__1));
if (v_isShared_6603_ == 0)
{
lean_ctor_set_tag(v___x_6602_, 1);
lean_ctor_set(v___x_6602_, 1, v___x_6615_);
v___x_6617_ = v___x_6602_;
goto v_reusejp_6616_;
}
else
{
lean_object* v_reuseFailAlloc_6618_; 
v_reuseFailAlloc_6618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6618_, 0, v_pos_6599_);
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
lean_object* v___x_6620_; uint8_t v_isShared_6621_; uint8_t v_isSharedCheck_6660_; 
lean_inc(v_idx_6605_);
lean_inc_ref(v_array_6604_);
lean_del_object(v___x_6602_);
v_isSharedCheck_6660_ = !lean_is_exclusive(v_pos_6599_);
if (v_isSharedCheck_6660_ == 0)
{
lean_object* v_unused_6661_; lean_object* v_unused_6662_; 
v_unused_6661_ = lean_ctor_get(v_pos_6599_, 1);
lean_dec(v_unused_6661_);
v_unused_6662_ = lean_ctor_get(v_pos_6599_, 0);
lean_dec(v_unused_6662_);
v___x_6620_ = v_pos_6599_;
v_isShared_6621_ = v_isSharedCheck_6660_;
goto v_resetjp_6619_;
}
else
{
lean_dec(v_pos_6599_);
v___x_6620_ = lean_box(0);
v_isShared_6621_ = v_isSharedCheck_6660_;
goto v_resetjp_6619_;
}
v_resetjp_6619_:
{
lean_object* v_fst_6622_; lean_object* v_snd_6623_; lean_object* v___x_6625_; uint8_t v_isShared_6626_; uint8_t v_isSharedCheck_6659_; 
v_fst_6622_ = lean_ctor_get(v_res_6600_, 0);
v_snd_6623_ = lean_ctor_get(v_res_6600_, 1);
v_isSharedCheck_6659_ = !lean_is_exclusive(v_res_6600_);
if (v_isSharedCheck_6659_ == 0)
{
v___x_6625_ = v_res_6600_;
v_isShared_6626_ = v_isSharedCheck_6659_;
goto v_resetjp_6624_;
}
else
{
lean_inc(v_snd_6623_);
lean_inc(v_fst_6622_);
lean_dec(v_res_6600_);
v___x_6625_ = lean_box(0);
v_isShared_6626_ = v_isSharedCheck_6659_;
goto v_resetjp_6624_;
}
v_resetjp_6624_:
{
lean_object* v___x_6627_; lean_object* v___x_6628_; lean_object* v___x_6630_; 
v___x_6627_ = lean_unsigned_to_nat(1u);
v___x_6628_ = lean_nat_add(v_idx_6605_, v___x_6627_);
lean_dec(v_idx_6605_);
if (v_isShared_6621_ == 0)
{
lean_ctor_set(v___x_6620_, 1, v___x_6628_);
v___x_6630_ = v___x_6620_;
goto v_reusejp_6629_;
}
else
{
lean_object* v_reuseFailAlloc_6658_; 
v_reuseFailAlloc_6658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6658_, 0, v_array_6604_);
lean_ctor_set(v_reuseFailAlloc_6658_, 1, v___x_6628_);
v___x_6630_ = v_reuseFailAlloc_6658_;
goto v_reusejp_6629_;
}
v_reusejp_6629_:
{
lean_object* v___x_6631_; 
v___x_6631_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_parseStatusCode(v_limits_6596_, v___x_6630_);
if (lean_ptr_tag(v___x_6631_) == 0)
{
lean_object* v_pos_6632_; lean_object* v_res_6633_; lean_object* v___x_6635_; uint8_t v_isShared_6636_; uint8_t v_isSharedCheck_6648_; 
v_pos_6632_ = lean_ctor_get(v___x_6631_, 0);
v_res_6633_ = lean_ctor_get(v___x_6631_, 1);
v_isSharedCheck_6648_ = !lean_is_exclusive(v___x_6631_);
if (v_isSharedCheck_6648_ == 0)
{
v___x_6635_ = v___x_6631_;
v_isShared_6636_ = v_isSharedCheck_6648_;
goto v_resetjp_6634_;
}
else
{
lean_inc(v_res_6633_);
lean_inc(v_pos_6632_);
lean_dec(v___x_6631_);
v___x_6635_ = lean_box(0);
v_isShared_6636_ = v_isSharedCheck_6648_;
goto v_resetjp_6634_;
}
v_resetjp_6634_:
{
lean_object* v___y_6638_; uint8_t v___x_6646_; 
v___x_6646_ = lean_nat_dec_eq(v_fst_6622_, v___x_6627_);
if (v___x_6646_ == 0)
{
v___y_6638_ = v_snd_6623_;
goto v___jp_6637_;
}
else
{
uint8_t v___x_6647_; 
v___x_6647_ = lean_nat_dec_le(v_snd_6623_, v___x_6627_);
if (v___x_6647_ == 0)
{
lean_dec(v_snd_6623_);
v___y_6638_ = v___x_6627_;
goto v___jp_6637_;
}
else
{
v___y_6638_ = v_snd_6623_;
goto v___jp_6637_;
}
}
v___jp_6637_:
{
lean_object* v___x_6639_; lean_object* v___x_6641_; 
v___x_6639_ = l_Std_Http_Version_ofNumber_x3f(v_fst_6622_, v___y_6638_);
lean_dec(v___y_6638_);
lean_dec(v_fst_6622_);
if (v_isShared_6626_ == 0)
{
lean_ctor_set(v___x_6625_, 1, v___x_6639_);
lean_ctor_set(v___x_6625_, 0, v_res_6633_);
v___x_6641_ = v___x_6625_;
goto v_reusejp_6640_;
}
else
{
lean_object* v_reuseFailAlloc_6645_; 
v_reuseFailAlloc_6645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6645_, 0, v_res_6633_);
lean_ctor_set(v_reuseFailAlloc_6645_, 1, v___x_6639_);
v___x_6641_ = v_reuseFailAlloc_6645_;
goto v_reusejp_6640_;
}
v_reusejp_6640_:
{
lean_object* v___x_6643_; 
if (v_isShared_6636_ == 0)
{
lean_ctor_set(v___x_6635_, 1, v___x_6641_);
v___x_6643_ = v___x_6635_;
goto v_reusejp_6642_;
}
else
{
lean_object* v_reuseFailAlloc_6644_; 
v_reuseFailAlloc_6644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6644_, 0, v_pos_6632_);
lean_ctor_set(v_reuseFailAlloc_6644_, 1, v___x_6641_);
v___x_6643_ = v_reuseFailAlloc_6644_;
goto v_reusejp_6642_;
}
v_reusejp_6642_:
{
return v___x_6643_;
}
}
}
}
}
else
{
lean_object* v_pos_6649_; lean_object* v_err_6650_; lean_object* v___x_6652_; uint8_t v_isShared_6653_; uint8_t v_isSharedCheck_6657_; 
lean_del_object(v___x_6625_);
lean_dec(v_snd_6623_);
lean_dec(v_fst_6622_);
v_pos_6649_ = lean_ctor_get(v___x_6631_, 0);
v_err_6650_ = lean_ctor_get(v___x_6631_, 1);
v_isSharedCheck_6657_ = !lean_is_exclusive(v___x_6631_);
if (v_isSharedCheck_6657_ == 0)
{
v___x_6652_ = v___x_6631_;
v_isShared_6653_ = v_isSharedCheck_6657_;
goto v_resetjp_6651_;
}
else
{
lean_inc(v_err_6650_);
lean_inc(v_pos_6649_);
lean_dec(v___x_6631_);
v___x_6652_ = lean_box(0);
v_isShared_6653_ = v_isSharedCheck_6657_;
goto v_resetjp_6651_;
}
v_resetjp_6651_:
{
lean_object* v___x_6655_; 
if (v_isShared_6653_ == 0)
{
v___x_6655_ = v___x_6652_;
goto v_reusejp_6654_;
}
else
{
lean_object* v_reuseFailAlloc_6656_; 
v_reuseFailAlloc_6656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6656_, 0, v_pos_6649_);
lean_ctor_set(v_reuseFailAlloc_6656_, 1, v_err_6650_);
v___x_6655_ = v_reuseFailAlloc_6656_;
goto v_reusejp_6654_;
}
v_reusejp_6654_:
{
return v___x_6655_;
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
lean_object* v_pos_6664_; lean_object* v_err_6665_; lean_object* v___x_6667_; uint8_t v_isShared_6668_; uint8_t v_isSharedCheck_6672_; 
v_pos_6664_ = lean_ctor_get(v___x_6598_, 0);
v_err_6665_ = lean_ctor_get(v___x_6598_, 1);
v_isSharedCheck_6672_ = !lean_is_exclusive(v___x_6598_);
if (v_isSharedCheck_6672_ == 0)
{
v___x_6667_ = v___x_6598_;
v_isShared_6668_ = v_isSharedCheck_6672_;
goto v_resetjp_6666_;
}
else
{
lean_inc(v_err_6665_);
lean_inc(v_pos_6664_);
lean_dec(v___x_6598_);
v___x_6667_ = lean_box(0);
v_isShared_6668_ = v_isSharedCheck_6672_;
goto v_resetjp_6666_;
}
v_resetjp_6666_:
{
lean_object* v___x_6670_; 
if (v_isShared_6668_ == 0)
{
v___x_6670_ = v___x_6667_;
goto v_reusejp_6669_;
}
else
{
lean_object* v_reuseFailAlloc_6671_; 
v_reuseFailAlloc_6671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6671_, 0, v_pos_6664_);
lean_ctor_set(v_reuseFailAlloc_6671_, 1, v_err_6665_);
v___x_6670_ = v_reuseFailAlloc_6671_;
goto v_reusejp_6669_;
}
v_reusejp_6669_:
{
return v___x_6670_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_parseStatusLineRawVersion___boxed(lean_object* v_limits_6673_, lean_object* v_a_6674_){
_start:
{
lean_object* v_res_6675_; 
v_res_6675_ = l_Std_Http_Protocol_H1_parseStatusLineRawVersion(v_limits_6673_, v_a_6674_);
lean_dec_ref(v_limits_6673_);
return v_res_6675_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(lean_object* v_a_6676_, lean_object* v_i_6677_){
_start:
{
lean_object* v___x_6682_; uint8_t v___x_6683_; 
v___x_6682_ = lean_byte_array_size(v_a_6676_);
v___x_6683_ = lean_nat_dec_lt(v_i_6677_, v___x_6682_);
if (v___x_6683_ == 0)
{
lean_object* v___x_6684_; 
lean_dec(v_i_6677_);
v___x_6684_ = lean_box(0);
return v___x_6684_;
}
else
{
uint8_t v___x_6685_; uint8_t v___x_6686_; uint8_t v___x_6687_; 
v___x_6685_ = lean_byte_array_fget(v_a_6676_, v_i_6677_);
v___x_6686_ = 13;
v___x_6687_ = lean_uint8_dec_eq(v___x_6685_, v___x_6686_);
if (v___x_6687_ == 0)
{
uint8_t v___x_6688_; uint8_t v___x_6689_; 
v___x_6688_ = 10;
v___x_6689_ = lean_uint8_dec_eq(v___x_6685_, v___x_6688_);
if (v___x_6689_ == 0)
{
lean_object* v___x_6690_; 
v___x_6690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6690_, 0, v_i_6677_);
return v___x_6690_;
}
else
{
goto v___jp_6678_;
}
}
else
{
goto v___jp_6678_;
}
}
v___jp_6678_:
{
lean_object* v___x_6679_; lean_object* v___x_6680_; 
v___x_6679_ = lean_unsigned_to_nat(1u);
v___x_6680_ = lean_nat_add(v_i_6677_, v___x_6679_);
lean_dec(v_i_6677_);
v_i_6677_ = v___x_6680_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0___boxed(lean_object* v_a_6691_, lean_object* v_i_6692_){
_start:
{
lean_object* v_res_6693_; 
v_res_6693_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_a_6691_, v_i_6692_);
lean_dec_ref(v_a_6691_);
return v_res_6693_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyLineEndsLeft(lean_object* v_input_6694_){
_start:
{
lean_object* v_array_6695_; lean_object* v_idx_6696_; lean_object* v___x_6697_; 
v_array_6695_ = lean_ctor_get(v_input_6694_, 0);
lean_inc_ref(v_array_6695_);
v_idx_6696_ = lean_ctor_get(v_input_6694_, 1);
lean_inc(v_idx_6696_);
lean_dec_ref(v_input_6694_);
v___x_6697_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_Protocol_H1_onlyLineEndsLeft_spec__0(v_array_6695_, v_idx_6696_);
lean_dec_ref(v_array_6695_);
if (!lean_is_scalar(v___x_6697_))
{
uint8_t v___x_6699_; 
lean_dec_ref_known(v___x_6697_, 1);
v___x_6699_ = 0;
return v___x_6699_;
}
else
{
uint8_t v___x_6698_; 
v___x_6698_ = 1;
return v___x_6698_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyLineEndsLeft___boxed(lean_object* v_input_6700_){
_start:
{
uint8_t v_res_6701_; lean_object* v_r_6702_; 
v_res_6701_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6700_);
v_r_6702_ = lean_box(v_res_6701_);
return v_r_6702_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(uint8_t v_x_6703_){
_start:
{
uint8_t v___x_6704_; uint8_t v___x_6705_; 
v___x_6704_ = 10;
v___x_6705_ = lean_uint8_dec_eq(v_x_6703_, v___x_6704_);
return v___x_6705_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1___boxed(lean_object* v_x_6706_){
_start:
{
uint8_t v_x_402__boxed_6707_; uint8_t v_res_6708_; lean_object* v_r_6709_; 
v_x_402__boxed_6707_ = lean_unbox(v_x_6706_);
v_res_6708_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v_x_402__boxed_6707_);
v_r_6709_ = lean_box(v_res_6708_);
return v_r_6709_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(lean_object* v_bytes_6710_, lean_object* v_i_6711_, lean_object* v_fuel_6712_){
_start:
{
lean_object* v_zero_6713_; uint8_t v_isZero_6714_; 
v_zero_6713_ = lean_unsigned_to_nat(0u);
v_isZero_6714_ = lean_nat_dec_eq(v_fuel_6712_, v_zero_6713_);
if (v_isZero_6714_ == 1)
{
lean_dec(v_fuel_6712_);
return v_i_6711_;
}
else
{
uint8_t v___x_6715_; 
v___x_6715_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6710_, v_i_6711_);
if (v___x_6715_ == 0)
{
lean_dec(v_fuel_6712_);
return v_i_6711_;
}
else
{
lean_object* v_one_6716_; lean_object* v_n_6717_; uint8_t v___x_6718_; uint8_t v___x_6719_; 
v_one_6716_ = lean_unsigned_to_nat(1u);
v_n_6717_ = lean_nat_sub(v_fuel_6712_, v_one_6716_);
lean_dec(v_fuel_6712_);
v___x_6718_ = lean_byte_array_fget(v_bytes_6710_, v_i_6711_);
v___x_6719_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6718_);
if (v___x_6719_ == 0)
{
uint8_t v___x_6720_; uint8_t v___x_6721_; 
v___x_6720_ = 13;
v___x_6721_ = lean_uint8_dec_eq(v___x_6718_, v___x_6720_);
if (v___x_6721_ == 0)
{
lean_dec(v_n_6717_);
return v_i_6711_;
}
else
{
lean_object* v___x_6722_; uint8_t v___x_6723_; 
v___x_6722_ = lean_nat_add(v_i_6711_, v_one_6716_);
v___x_6723_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_originForm_x3f___lam__0(v_bytes_6710_, v___x_6722_);
if (v___x_6723_ == 0)
{
lean_dec(v___x_6722_);
lean_dec(v_n_6717_);
return v_i_6711_;
}
else
{
uint8_t v___x_6724_; uint8_t v___x_6725_; 
v___x_6724_ = lean_byte_array_fget(v_bytes_6710_, v___x_6722_);
lean_dec(v___x_6722_);
v___x_6725_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___lam__1(v___x_6724_);
if (v___x_6725_ == 0)
{
lean_dec(v_n_6717_);
return v_i_6711_;
}
else
{
lean_object* v___x_6726_; lean_object* v___x_6727_; 
v___x_6726_ = lean_unsigned_to_nat(2u);
v___x_6727_ = lean_nat_add(v_i_6711_, v___x_6726_);
lean_dec(v_i_6711_);
v_i_6711_ = v___x_6727_;
v_fuel_6712_ = v_n_6717_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_6729_; 
v___x_6729_ = lean_nat_add(v_i_6711_, v_one_6716_);
lean_dec(v_i_6711_);
v_i_6711_ = v___x_6729_;
v_fuel_6712_ = v_n_6717_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go___boxed(lean_object* v_bytes_6731_, lean_object* v_i_6732_, lean_object* v_fuel_6733_){
_start:
{
lean_object* v_res_6734_; 
v_res_6734_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_bytes_6731_, v_i_6732_, v_fuel_6733_);
lean_dec_ref(v_bytes_6731_);
return v_res_6734_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_skipEmptyLines(lean_object* v_input_6735_){
_start:
{
lean_object* v_array_6736_; lean_object* v_idx_6737_; lean_object* v___x_6738_; lean_object* v___x_6740_; uint8_t v_isShared_6741_; uint8_t v_isSharedCheck_6748_; 
v_array_6736_ = lean_ctor_get(v_input_6735_, 0);
lean_inc_ref(v_array_6736_);
v_idx_6737_ = lean_ctor_get(v_input_6735_, 1);
lean_inc(v_idx_6737_);
v___x_6738_ = l_ByteArray_Iterator_remainingBytes(v_input_6735_);
v_isSharedCheck_6748_ = !lean_is_exclusive(v_input_6735_);
if (v_isSharedCheck_6748_ == 0)
{
lean_object* v_unused_6749_; lean_object* v_unused_6750_; 
v_unused_6749_ = lean_ctor_get(v_input_6735_, 1);
lean_dec(v_unused_6749_);
v_unused_6750_ = lean_ctor_get(v_input_6735_, 0);
lean_dec(v_unused_6750_);
v___x_6740_ = v_input_6735_;
v_isShared_6741_ = v_isSharedCheck_6748_;
goto v_resetjp_6739_;
}
else
{
lean_dec(v_input_6735_);
v___x_6740_ = lean_box(0);
v_isShared_6741_ = v_isSharedCheck_6748_;
goto v_resetjp_6739_;
}
v_resetjp_6739_:
{
lean_object* v___x_6742_; lean_object* v___x_6743_; lean_object* v___x_6744_; lean_object* v___x_6746_; 
lean_inc(v_idx_6737_);
v___x_6742_ = l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_skipEmptyLines_go(v_array_6736_, v_idx_6737_, v___x_6738_);
v___x_6743_ = lean_nat_sub(v___x_6742_, v_idx_6737_);
lean_dec(v___x_6742_);
v___x_6744_ = lean_nat_add(v_idx_6737_, v___x_6743_);
lean_dec(v___x_6743_);
lean_dec(v_idx_6737_);
if (v_isShared_6741_ == 0)
{
lean_ctor_set(v___x_6740_, 1, v___x_6744_);
v___x_6746_ = v___x_6740_;
goto v_reusejp_6745_;
}
else
{
lean_object* v_reuseFailAlloc_6747_; 
v_reuseFailAlloc_6747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6747_, 0, v_array_6736_);
lean_ctor_set(v_reuseFailAlloc_6747_, 1, v___x_6744_);
v___x_6746_ = v_reuseFailAlloc_6747_;
goto v_reusejp_6745_;
}
v_reusejp_6745_:
{
return v___x_6746_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_isLoneCR(lean_object* v_input_6751_){
_start:
{
uint8_t v___y_6753_; lean_object* v___x_6756_; lean_object* v___x_6757_; uint8_t v___x_6758_; 
v___x_6756_ = l_ByteArray_Iterator_remainingBytes(v_input_6751_);
v___x_6757_ = lean_unsigned_to_nat(1u);
v___x_6758_ = lean_nat_dec_eq(v___x_6756_, v___x_6757_);
lean_dec(v___x_6756_);
if (v___x_6758_ == 0)
{
return v___x_6758_;
}
else
{
lean_object* v_array_6759_; lean_object* v_idx_6760_; lean_object* v___x_6761_; uint8_t v___x_6762_; 
v_array_6759_ = lean_ctor_get(v_input_6751_, 0);
v_idx_6760_ = lean_ctor_get(v_input_6751_, 1);
v___x_6761_ = lean_byte_array_size(v_array_6759_);
v___x_6762_ = lean_nat_dec_lt(v_idx_6760_, v___x_6761_);
if (v___x_6762_ == 0)
{
uint8_t v___x_6763_; 
v___x_6763_ = 0;
v___y_6753_ = v___x_6763_;
goto v___jp_6752_;
}
else
{
uint8_t v___x_6764_; 
v___x_6764_ = lean_byte_array_fget(v_array_6759_, v_idx_6760_);
v___y_6753_ = v___x_6764_;
goto v___jp_6752_;
}
}
v___jp_6752_:
{
uint8_t v___x_6754_; uint8_t v___x_6755_; 
v___x_6754_ = 13;
v___x_6755_ = lean_uint8_dec_eq(v___y_6753_, v___x_6754_);
return v___x_6755_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_isLoneCR___boxed(lean_object* v_input_6765_){
_start:
{
uint8_t v_res_6766_; lean_object* v_r_6767_; 
v_res_6766_ = l_Std_Http_Protocol_H1_isLoneCR(v_input_6765_);
lean_dec_ref(v_input_6765_);
v_r_6767_ = lean_box(v_res_6766_);
return v_r_6767_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(lean_object* v_config_6768_, lean_object* v_input_6769_){
_start:
{
uint8_t v___x_6770_; 
lean_inc_ref(v_input_6769_);
v___x_6770_ = l_Std_Http_Protocol_H1_onlyLineEndsLeft(v_input_6769_);
if (v___x_6770_ == 0)
{
lean_dec_ref(v_input_6769_);
return v___x_6770_;
}
else
{
lean_object* v___x_6771_; 
v___x_6771_ = l_Std_Http_Protocol_H1_parseRequestLineRawVersion(v_config_6768_, v_input_6769_);
if (lean_ptr_tag(v___x_6771_) == 1)
{
lean_object* v_err_6772_; 
v_err_6772_ = lean_ctor_get(v___x_6771_, 1);
lean_inc(v_err_6772_);
lean_dec_ref_known(v___x_6771_, 2);
if (lean_obj_tag(v_err_6772_) == 0)
{
return v___x_6770_;
}
else
{
uint8_t v___x_6773_; 
lean_dec(v_err_6772_);
v___x_6773_ = 0;
return v___x_6773_;
}
}
else
{
uint8_t v___x_6774_; 
lean_dec_ref(v___x_6771_);
v___x_6774_ = 0;
return v___x_6774_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_onlyEmptyLinesLeft___boxed(lean_object* v_config_6775_, lean_object* v_input_6776_){
_start:
{
uint8_t v_res_6777_; lean_object* v_r_6778_; 
v_res_6777_ = l_Std_Http_Protocol_H1_onlyEmptyLinesLeft(v_config_6775_, v_input_6776_);
lean_dec_ref(v_config_6775_);
v_r_6778_ = lean_box(v_res_6777_);
return v_r_6778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(lean_object* v_input_6785_, lean_object* v_range_6786_, lean_object* v_b_6787_, lean_object* v_i_6788_){
_start:
{
lean_object* v_stop_6789_; lean_object* v_step_6790_; lean_object* v___y_6792_; uint8_t v___x_6799_; 
v_stop_6789_ = lean_ctor_get(v_range_6786_, 1);
v_step_6790_ = lean_ctor_get(v_range_6786_, 2);
v___x_6799_ = lean_nat_dec_lt(v_i_6788_, v_stop_6789_);
if (v___x_6799_ == 0)
{
lean_dec(v_i_6788_);
return v_b_6787_;
}
else
{
lean_object* v_array_6800_; lean_object* v_idx_6801_; lean_object* v___x_6802_; lean_object* v___y_6804_; lean_object* v___x_6815_; lean_object* v___x_6816_; uint8_t v___x_6817_; 
v_array_6800_ = lean_ctor_get(v_input_6785_, 0);
v_idx_6801_ = lean_ctor_get(v_input_6785_, 1);
v___x_6802_ = lean_unsigned_to_nat(1u);
v___x_6815_ = lean_nat_add(v_idx_6801_, v_b_6787_);
v___x_6816_ = lean_byte_array_size(v_array_6800_);
v___x_6817_ = lean_nat_dec_lt(v___x_6815_, v___x_6816_);
if (v___x_6817_ == 0)
{
lean_object* v___x_6818_; 
lean_dec(v___x_6815_);
v___x_6818_ = lean_box(0);
v___y_6804_ = v___x_6818_;
goto v___jp_6803_;
}
else
{
uint8_t v___x_6819_; lean_object* v___x_6820_; lean_object* v___x_6821_; 
v___x_6819_ = lean_byte_array_fget(v_array_6800_, v___x_6815_);
lean_dec(v___x_6815_);
v___x_6820_ = lean_box(v___x_6819_);
v___x_6821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6821_, 0, v___x_6820_);
v___y_6804_ = v___x_6821_;
goto v___jp_6803_;
}
v___jp_6803_:
{
lean_object* v___x_6805_; uint8_t v___x_6806_; 
v___x_6805_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__1));
v___x_6806_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6804_, v___x_6805_);
lean_dec(v___y_6804_);
if (v___x_6806_ == 0)
{
lean_dec(v_i_6788_);
return v_b_6787_;
}
else
{
lean_object* v___x_6807_; lean_object* v___x_6808_; lean_object* v___x_6809_; uint8_t v___x_6810_; 
v___x_6807_ = lean_nat_add(v_idx_6801_, v_b_6787_);
v___x_6808_ = lean_nat_add(v___x_6807_, v___x_6802_);
lean_dec(v___x_6807_);
v___x_6809_ = lean_byte_array_size(v_array_6800_);
v___x_6810_ = lean_nat_dec_lt(v___x_6808_, v___x_6809_);
if (v___x_6810_ == 0)
{
lean_object* v___x_6811_; 
lean_dec(v___x_6808_);
v___x_6811_ = lean_box(0);
v___y_6792_ = v___x_6811_;
goto v___jp_6791_;
}
else
{
uint8_t v___x_6812_; lean_object* v___x_6813_; lean_object* v___x_6814_; 
v___x_6812_ = lean_byte_array_fget(v_array_6800_, v___x_6808_);
lean_dec(v___x_6808_);
v___x_6813_ = lean_box(v___x_6812_);
v___x_6814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6814_, 0, v___x_6813_);
v___y_6792_ = v___x_6814_;
goto v___jp_6791_;
}
}
}
}
v___jp_6791_:
{
lean_object* v___x_6793_; uint8_t v___x_6794_; 
v___x_6793_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___closed__0));
v___x_6794_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6792_, v___x_6793_);
lean_dec(v___y_6792_);
if (v___x_6794_ == 0)
{
lean_dec(v_i_6788_);
return v_b_6787_;
}
else
{
lean_object* v___x_6795_; lean_object* v___x_6796_; lean_object* v___x_6797_; 
v___x_6795_ = lean_unsigned_to_nat(2u);
v___x_6796_ = lean_nat_add(v_b_6787_, v___x_6795_);
lean_dec(v_b_6787_);
v___x_6797_ = lean_nat_add(v_i_6788_, v_step_6790_);
lean_dec(v_i_6788_);
v_b_6787_ = v___x_6796_;
v_i_6788_ = v___x_6797_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg___boxed(lean_object* v_input_6822_, lean_object* v_range_6823_, lean_object* v_b_6824_, lean_object* v_i_6825_){
_start:
{
lean_object* v_res_6826_; 
v_res_6826_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6822_, v_range_6823_, v_b_6824_, v_i_6825_);
lean_dec_ref(v_range_6823_);
lean_dec_ref(v_input_6822_);
return v_res_6826_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes(lean_object* v_config_6827_, lean_object* v_input_6828_){
_start:
{
lean_object* v_maxLeadingEmptyLines_6829_; lean_object* v_n_6830_; lean_object* v___x_6831_; lean_object* v___x_6832_; lean_object* v___x_6833_; 
v_maxLeadingEmptyLines_6829_ = lean_ctor_get(v_config_6827_, 11);
v_n_6830_ = lean_unsigned_to_nat(0u);
v___x_6831_ = lean_unsigned_to_nat(1u);
lean_inc(v_maxLeadingEmptyLines_6829_);
v___x_6832_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6832_, 0, v_n_6830_);
lean_ctor_set(v___x_6832_, 1, v_maxLeadingEmptyLines_6829_);
lean_ctor_set(v___x_6832_, 2, v___x_6831_);
v___x_6833_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6828_, v___x_6832_, v_n_6830_, v_n_6830_);
lean_dec_ref_known(v___x_6832_, 3);
return v___x_6833_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_leadingEmptyLineBytes___boxed(lean_object* v_config_6834_, lean_object* v_input_6835_){
_start:
{
lean_object* v_res_6836_; 
v_res_6836_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6834_, v_input_6835_);
lean_dec_ref(v_input_6835_);
lean_dec_ref(v_config_6834_);
return v_res_6836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(lean_object* v_input_6837_, lean_object* v_range_6838_, lean_object* v_b_6839_, lean_object* v_i_6840_, lean_object* v_hs_6841_, lean_object* v_hl_6842_){
_start:
{
lean_object* v___x_6843_; 
v___x_6843_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___redArg(v_input_6837_, v_range_6838_, v_b_6839_, v_i_6840_);
return v___x_6843_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0___boxed(lean_object* v_input_6844_, lean_object* v_range_6845_, lean_object* v_b_6846_, lean_object* v_i_6847_, lean_object* v_hs_6848_, lean_object* v_hl_6849_){
_start:
{
lean_object* v_res_6850_; 
v_res_6850_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Std_Http_Protocol_H1_leadingEmptyLineBytes_spec__0(v_input_6844_, v_range_6845_, v_b_6846_, v_i_6847_, v_hs_6848_, v_hl_6849_);
lean_dec_ref(v_range_6845_);
lean_dec_ref(v_input_6844_);
return v_res_6850_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_startsWithHead(lean_object* v_config_6866_, lean_object* v_input_6867_){
_start:
{
lean_object* v___y_6869_; lean_object* v_array_6872_; lean_object* v_idx_6873_; lean_object* v___x_6874_; lean_object* v_s_6875_; lean_object* v___y_6877_; lean_object* v___y_6889_; lean_object* v___y_6901_; lean_object* v___y_6913_; lean_object* v___x_6924_; uint8_t v___x_6925_; 
v_array_6872_ = lean_ctor_get(v_input_6867_, 0);
v_idx_6873_ = lean_ctor_get(v_input_6867_, 1);
v___x_6874_ = l_Std_Http_Protocol_H1_leadingEmptyLineBytes(v_config_6866_, v_input_6867_);
v_s_6875_ = lean_nat_add(v_idx_6873_, v___x_6874_);
lean_dec(v___x_6874_);
v___x_6924_ = lean_byte_array_size(v_array_6872_);
v___x_6925_ = lean_nat_dec_lt(v_s_6875_, v___x_6924_);
if (v___x_6925_ == 0)
{
lean_object* v___x_6926_; 
v___x_6926_ = lean_box(0);
v___y_6913_ = v___x_6926_;
goto v___jp_6912_;
}
else
{
uint8_t v___x_6927_; lean_object* v___x_6928_; lean_object* v___x_6929_; 
v___x_6927_ = lean_byte_array_fget(v_array_6872_, v_s_6875_);
v___x_6928_ = lean_box(v___x_6927_);
v___x_6929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6929_, 0, v___x_6928_);
v___y_6913_ = v___x_6929_;
goto v___jp_6912_;
}
v___jp_6868_:
{
lean_object* v___x_6870_; uint8_t v___x_6871_; 
v___x_6870_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__0));
v___x_6871_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6869_, v___x_6870_);
lean_dec(v___y_6869_);
return v___x_6871_;
}
v___jp_6876_:
{
lean_object* v___x_6878_; uint8_t v___x_6879_; 
v___x_6878_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__1));
v___x_6879_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6877_, v___x_6878_);
lean_dec(v___y_6877_);
if (v___x_6879_ == 0)
{
lean_dec(v_s_6875_);
return v___x_6879_;
}
else
{
lean_object* v___x_6880_; lean_object* v___x_6881_; lean_object* v___x_6882_; uint8_t v___x_6883_; 
v___x_6880_ = lean_unsigned_to_nat(4u);
v___x_6881_ = lean_nat_add(v_s_6875_, v___x_6880_);
lean_dec(v_s_6875_);
v___x_6882_ = lean_byte_array_size(v_array_6872_);
v___x_6883_ = lean_nat_dec_lt(v___x_6881_, v___x_6882_);
if (v___x_6883_ == 0)
{
lean_object* v___x_6884_; 
lean_dec(v___x_6881_);
v___x_6884_ = lean_box(0);
v___y_6869_ = v___x_6884_;
goto v___jp_6868_;
}
else
{
uint8_t v___x_6885_; lean_object* v___x_6886_; lean_object* v___x_6887_; 
v___x_6885_ = lean_byte_array_fget(v_array_6872_, v___x_6881_);
lean_dec(v___x_6881_);
v___x_6886_ = lean_box(v___x_6885_);
v___x_6887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6887_, 0, v___x_6886_);
v___y_6869_ = v___x_6887_;
goto v___jp_6868_;
}
}
}
v___jp_6888_:
{
lean_object* v___x_6890_; uint8_t v___x_6891_; 
v___x_6890_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__2));
v___x_6891_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6889_, v___x_6890_);
lean_dec(v___y_6889_);
if (v___x_6891_ == 0)
{
lean_dec(v_s_6875_);
return v___x_6891_;
}
else
{
lean_object* v___x_6892_; lean_object* v___x_6893_; lean_object* v___x_6894_; uint8_t v___x_6895_; 
v___x_6892_ = lean_unsigned_to_nat(3u);
v___x_6893_ = lean_nat_add(v_s_6875_, v___x_6892_);
v___x_6894_ = lean_byte_array_size(v_array_6872_);
v___x_6895_ = lean_nat_dec_lt(v___x_6893_, v___x_6894_);
if (v___x_6895_ == 0)
{
lean_object* v___x_6896_; 
lean_dec(v___x_6893_);
v___x_6896_ = lean_box(0);
v___y_6877_ = v___x_6896_;
goto v___jp_6876_;
}
else
{
uint8_t v___x_6897_; lean_object* v___x_6898_; lean_object* v___x_6899_; 
v___x_6897_ = lean_byte_array_fget(v_array_6872_, v___x_6893_);
lean_dec(v___x_6893_);
v___x_6898_ = lean_box(v___x_6897_);
v___x_6899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6899_, 0, v___x_6898_);
v___y_6877_ = v___x_6899_;
goto v___jp_6876_;
}
}
}
v___jp_6900_:
{
lean_object* v___x_6902_; uint8_t v___x_6903_; 
v___x_6902_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__3));
v___x_6903_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6901_, v___x_6902_);
lean_dec(v___y_6901_);
if (v___x_6903_ == 0)
{
lean_dec(v_s_6875_);
return v___x_6903_;
}
else
{
lean_object* v___x_6904_; lean_object* v___x_6905_; lean_object* v___x_6906_; uint8_t v___x_6907_; 
v___x_6904_ = lean_unsigned_to_nat(2u);
v___x_6905_ = lean_nat_add(v_s_6875_, v___x_6904_);
v___x_6906_ = lean_byte_array_size(v_array_6872_);
v___x_6907_ = lean_nat_dec_lt(v___x_6905_, v___x_6906_);
if (v___x_6907_ == 0)
{
lean_object* v___x_6908_; 
lean_dec(v___x_6905_);
v___x_6908_ = lean_box(0);
v___y_6889_ = v___x_6908_;
goto v___jp_6888_;
}
else
{
uint8_t v___x_6909_; lean_object* v___x_6910_; lean_object* v___x_6911_; 
v___x_6909_ = lean_byte_array_fget(v_array_6872_, v___x_6905_);
lean_dec(v___x_6905_);
v___x_6910_ = lean_box(v___x_6909_);
v___x_6911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6911_, 0, v___x_6910_);
v___y_6889_ = v___x_6911_;
goto v___jp_6888_;
}
}
}
v___jp_6912_:
{
lean_object* v___x_6914_; uint8_t v___x_6915_; 
v___x_6914_ = ((lean_object*)(l_Std_Http_Protocol_H1_startsWithHead___closed__4));
v___x_6915_ = l_instBEqOption_beq___at___00__private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_bytesAt_spec__0(v___y_6913_, v___x_6914_);
lean_dec(v___y_6913_);
if (v___x_6915_ == 0)
{
lean_dec(v_s_6875_);
return v___x_6915_;
}
else
{
lean_object* v___x_6916_; lean_object* v___x_6917_; lean_object* v___x_6918_; uint8_t v___x_6919_; 
v___x_6916_ = lean_unsigned_to_nat(1u);
v___x_6917_ = lean_nat_add(v_s_6875_, v___x_6916_);
v___x_6918_ = lean_byte_array_size(v_array_6872_);
v___x_6919_ = lean_nat_dec_lt(v___x_6917_, v___x_6918_);
if (v___x_6919_ == 0)
{
lean_object* v___x_6920_; 
lean_dec(v___x_6917_);
v___x_6920_ = lean_box(0);
v___y_6901_ = v___x_6920_;
goto v___jp_6900_;
}
else
{
uint8_t v___x_6921_; lean_object* v___x_6922_; lean_object* v___x_6923_; 
v___x_6921_ = lean_byte_array_fget(v_array_6872_, v___x_6917_);
lean_dec(v___x_6917_);
v___x_6922_ = lean_box(v___x_6921_);
v___x_6923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6923_, 0, v___x_6922_);
v___y_6901_ = v___x_6923_;
goto v___jp_6900_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_startsWithHead___boxed(lean_object* v_config_6930_, lean_object* v_input_6931_){
_start:
{
uint8_t v_res_6932_; lean_object* v_r_6933_; 
v_res_6932_ = l_Std_Http_Protocol_H1_startsWithHead(v_config_6930_, v_input_6931_);
lean_dec_ref(v_input_6931_);
lean_dec_ref(v_config_6930_);
v_r_6933_ = lean_box(v_res_6932_);
return v_r_6933_;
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
