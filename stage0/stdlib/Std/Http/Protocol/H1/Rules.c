// Lean compiler output
// Module: Std.Http.Protocol.H1.Rules
// Imports: import Init.Data.Array public import Std.Internal.Parsec public import Std.Http.Data public import Std.Http.Protocol.H1.Config public import Std.Http.Protocol.H1.Message public import Std.Http.Protocol.H1.Error public import Std.Http.Protocol.H1.Host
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Std_Http_Header_Name_contentLength;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Std_Http_Header_Host_parse(lean_object*);
uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object*, lean_object*);
uint8_t l_Std_Http_URI_instDecidableEqPort_decEq(lean_object*, lean_object*);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t l_Std_Http_Protocol_H1_Host_isValid(lean_object*);
lean_object* l_Std_Http_Protocol_H1_Message_Head_headers(uint8_t, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Header_Name_host;
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_Std_Http_Header_Name_transferEncoding;
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize(uint8_t, lean_object*, uint8_t);
lean_object* l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(lean_object*);
uint8_t l_Std_Http_Protocol_H1_Message_Head_version(uint8_t, lean_object*);
uint8_t l_Std_Http_instBEqVersion_beq(uint8_t, uint8_t);
uint8_t l_Std_Http_instBEqMethod_beq(uint8_t, uint8_t);
uint16_t l_Std_Http_Status_toCode(lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
uint8_t lean_uint16_dec_le(uint16_t, uint16_t);
uint8_t lean_uint16_dec_lt(uint16_t, uint16_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Std_Http_instBEqStatus_beq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_fixed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_fixed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_chunked_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_chunked_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_eof_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_eof_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseMustNotHaveBody(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseMustNotHaveBody___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseOmitsContent(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseOmitsContent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_isValidRequestTargetForMethod(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_isValidRequestTargetForMethod___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_isDefaultTunnelPort(uint16_t);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_isDefaultTunnelPort___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hostAuthorityMatchesConnectAuthority(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hostAuthorityMatchesConnectAuthority___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__1_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__2_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__3_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__4_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__5_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__6_value;
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__7 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__7_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__1_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__2_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__8 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__8_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__8_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__3_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__4_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__5_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__6_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__9 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__9_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__9_value),((lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__7_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__10 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__10_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__1_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__2_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "http"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__3_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "https"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__4_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_startsTunnel(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_startsTunnel___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasFramingHeaders(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__1_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__1_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseForbidsFramingHeaders(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseForbidsFramingHeaders___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "Content-Length or Transfer-Encoding contradicts the body"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 13}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Rules_framingMismatchError = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_framingMismatchError___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "the HTTP/1.1 request has no Host field"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 13}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__1_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__1_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__2_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "the request has more than one Host field"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__3_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 13}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__3_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__4_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__4_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__5_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "the request target form is not allowed for "};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__6_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ACL"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__7 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__7_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "BASELINE-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__8 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__8_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "BIND"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__9 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__9_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CHECKIN"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__10 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__10_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__11 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__11_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CONNECT"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__12 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__12_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "COPY"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__13 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__13_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DELETE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__14 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__14_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "GET"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__15 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__15_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__16 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__16_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "LABEL"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__17 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__17_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LINK"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__18 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__18_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LOCK"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__19 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__19_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MERGE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__20 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__20_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKACTIVITY"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__21 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__21_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MKCALENDAR"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__22 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__22_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "MKCOL"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__23 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__23_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "MKREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__24 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__24_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MKWORKSPACE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__25 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__25_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "MOVE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__26 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__26_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "OPTIONS"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__27 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__27_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ORDERPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__28 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__28_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__29 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__29_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "POST"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__30 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__30_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PRI"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__31 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__31_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "PROPFIND"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__32 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__32_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "PROPPATCH"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__33 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__33_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "PUT"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__34 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__34_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "QUERY"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__35 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__35_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REBIND"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__36 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__36_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "REPORT"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__37 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__37_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "SEARCH"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__38 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__38_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "TRACE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__39 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__39_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNBIND"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__40 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__40_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "UNCHECKOUT"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__41 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__41_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLINK"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__42 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__42_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UNLOCK"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__43 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__43_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UPDATE"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__44 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__44_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "UPDATEREDIRECTREF"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__45 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__45_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "VERSION-CONTROL"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__46 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__46_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "an HTTP/1.1 connection sends only HTTP/1.0 and HTTP/1.1 requests"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__47 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__47_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 13}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__47_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__48 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__48_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__48_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__49 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__49_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_errorResponseStatus(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_errorResponseStatus___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "uri too long"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unrecognized method"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___boxed(lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "header name too long"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "header value too long"};
static const lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
lean_object* v_n_7_; lean_object* v___x_8_; 
v_n_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_n_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_n_7_);
return v___x_8_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_fixed_elim___redArg(lean_object* v_t_21_, lean_object* v_fixed_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_21_, v_fixed_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_fixed_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_fixed_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_25_, v_fixed_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_chunked_elim___redArg(lean_object* v_t_29_, lean_object* v_chunked_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_29_, v_chunked_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_chunked_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_chunked_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_33_, v_chunked_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_eof_elim___redArg(lean_object* v_t_37_, lean_object* v_eof_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_37_, v_eof_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_BodyMode_eof_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_eof_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Std_Http_Protocol_H1_Rules_BodyMode_ctorElim___redArg(v_t_41_, v_eof_43_);
return v___x_44_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseMustNotHaveBody(lean_object* v_status_45_){
_start:
{
uint16_t v___x_46_; lean_object* v_code_47_; lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_46_ = l_Std_Http_Status_toCode(v_status_45_);
v_code_47_ = lean_uint16_to_nat(v___x_46_);
v___x_53_ = lean_unsigned_to_nat(100u);
v___x_54_ = lean_nat_dec_le(v___x_53_, v_code_47_);
if (v___x_54_ == 0)
{
goto v___jp_48_;
}
else
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = lean_unsigned_to_nat(200u);
v___x_56_ = lean_nat_dec_lt(v_code_47_, v___x_55_);
if (v___x_56_ == 0)
{
goto v___jp_48_;
}
else
{
return v___x_56_;
}
}
v___jp_48_:
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = lean_unsigned_to_nat(204u);
v___x_50_ = lean_nat_dec_eq(v_code_47_, v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; uint8_t v___x_52_; 
v___x_51_ = lean_unsigned_to_nat(304u);
v___x_52_ = lean_nat_dec_eq(v_code_47_, v___x_51_);
return v___x_52_;
}
else
{
return v___x_50_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseMustNotHaveBody___boxed(lean_object* v_status_57_){
_start:
{
uint8_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = l_Std_Http_Protocol_H1_Rules_responseMustNotHaveBody(v_status_57_);
lean_dec(v_status_57_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseOmitsContent(lean_object* v_status_60_){
_start:
{
uint16_t v___x_61_; lean_object* v_code_62_; lean_object* v___x_70_; uint8_t v___x_71_; 
v___x_61_ = l_Std_Http_Status_toCode(v_status_60_);
v_code_62_ = lean_uint16_to_nat(v___x_61_);
v___x_70_ = lean_unsigned_to_nat(100u);
v___x_71_ = lean_nat_dec_le(v___x_70_, v_code_62_);
if (v___x_71_ == 0)
{
goto v___jp_63_;
}
else
{
lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(200u);
v___x_73_ = lean_nat_dec_lt(v_code_62_, v___x_72_);
if (v___x_73_ == 0)
{
goto v___jp_63_;
}
else
{
return v___x_73_;
}
}
v___jp_63_:
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = lean_unsigned_to_nat(204u);
v___x_65_ = lean_nat_dec_eq(v_code_62_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_unsigned_to_nat(304u);
v___x_67_ = lean_nat_dec_eq(v_code_62_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_68_ = lean_box(9);
v___x_69_ = l_Std_Http_instBEqStatus_beq(v_status_60_, v___x_68_);
return v___x_69_;
}
else
{
return v___x_67_;
}
}
else
{
return v___x_65_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseOmitsContent___boxed(lean_object* v_status_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l_Std_Http_Protocol_H1_Rules_responseOmitsContent(v_status_74_);
lean_dec(v_status_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_isValidRequestTargetForMethod(lean_object* v_message_77_){
_start:
{
uint8_t v_method_78_; 
v_method_78_ = lean_ctor_get_uint8(v_message_77_, sizeof(void*)*2);
switch(v_method_78_)
{
case 5:
{
lean_object* v_uri_79_; 
v_uri_79_ = lean_ctor_get(v_message_77_, 0);
if (lean_obj_tag(v_uri_79_) == 2)
{
uint8_t v___x_80_; 
v___x_80_ = 1;
return v___x_80_;
}
else
{
uint8_t v___x_81_; 
v___x_81_ = 0;
return v___x_81_;
}
}
case 20:
{
lean_object* v_uri_82_; 
v_uri_82_ = lean_ctor_get(v_message_77_, 0);
if (lean_obj_tag(v_uri_82_) == 2)
{
uint8_t v___x_83_; 
v___x_83_ = 0;
return v___x_83_;
}
else
{
uint8_t v___x_84_; 
v___x_84_ = 1;
return v___x_84_;
}
}
default: 
{
lean_object* v_uri_85_; 
v_uri_85_ = lean_ctor_get(v_message_77_, 0);
switch(lean_obj_tag(v_uri_85_))
{
case 2:
{
uint8_t v___x_86_; 
v___x_86_ = 0;
return v___x_86_;
}
case 3:
{
uint8_t v___x_87_; 
v___x_87_ = 0;
return v___x_87_;
}
default: 
{
uint8_t v___x_88_; 
v___x_88_ = 1;
return v___x_88_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_isValidRequestTargetForMethod___boxed(lean_object* v_message_89_){
_start:
{
uint8_t v_res_90_; lean_object* v_r_91_; 
v_res_90_ = l_Std_Http_Protocol_H1_Rules_isValidRequestTargetForMethod(v_message_89_);
lean_dec_ref(v_message_89_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_isDefaultTunnelPort(uint16_t v_port_92_){
_start:
{
uint16_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 80;
v___x_94_ = lean_uint16_dec_eq(v_port_92_, v___x_93_);
if (v___x_94_ == 0)
{
uint16_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 443;
v___x_96_ = lean_uint16_dec_eq(v_port_92_, v___x_95_);
return v___x_96_;
}
else
{
return v___x_94_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_isDefaultTunnelPort___boxed(lean_object* v_port_97_){
_start:
{
uint16_t v_port_boxed_98_; uint8_t v_res_99_; lean_object* v_r_100_; 
v_port_boxed_98_ = lean_unbox(v_port_97_);
v_res_99_ = l_Std_Http_Protocol_H1_Rules_isDefaultTunnelPort(v_port_boxed_98_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hostAuthorityMatchesConnectAuthority(lean_object* v_authority_101_, lean_object* v_hostHeader_102_){
_start:
{
lean_object* v_host_103_; lean_object* v_port_104_; lean_object* v_host_105_; lean_object* v_port_106_; uint8_t v___x_107_; 
v_host_103_ = lean_ctor_get(v_authority_101_, 1);
v_port_104_ = lean_ctor_get(v_authority_101_, 2);
v_host_105_ = lean_ctor_get(v_hostHeader_102_, 0);
v_port_106_ = lean_ctor_get(v_hostHeader_102_, 1);
v___x_107_ = l_Std_Http_URI_instBEqHost_beq(v_host_103_, v_host_105_);
if (v___x_107_ == 0)
{
return v___x_107_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_104_, v_port_106_);
if (v___x_108_ == 0)
{
if (lean_obj_tag(v_port_104_) == 2)
{
if (lean_obj_tag(v_port_106_) == 0)
{
uint16_t v_port_109_; uint16_t v___x_110_; uint8_t v___x_111_; 
v_port_109_ = lean_ctor_get_uint16(v_port_104_, 0);
v___x_110_ = 80;
v___x_111_ = lean_uint16_dec_eq(v_port_109_, v___x_110_);
if (v___x_111_ == 0)
{
uint16_t v___x_112_; uint8_t v___x_113_; 
v___x_112_ = 443;
v___x_113_ = lean_uint16_dec_eq(v_port_109_, v___x_112_);
return v___x_113_;
}
else
{
return v___x_111_;
}
}
else
{
return v___x_108_;
}
}
else
{
return v___x_108_;
}
}
else
{
return v___x_108_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hostAuthorityMatchesConnectAuthority___boxed(lean_object* v_authority_114_, lean_object* v_hostHeader_115_){
_start:
{
uint8_t v_res_116_; lean_object* v_r_117_; 
v_res_116_ = l_Std_Http_Protocol_H1_Rules_hostAuthorityMatchesConnectAuthority(v_authority_114_, v_hostHeader_115_);
lean_dec_ref(v_hostHeader_115_);
lean_dec_ref(v_authority_114_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0(lean_object* v___x_118_, lean_object* v_x1_119_, lean_object* v_x2_120_){
_start:
{
lean_object* v_fst_121_; lean_object* v_snd_122_; uint8_t v___x_123_; 
v_fst_121_ = lean_ctor_get(v_x2_120_, 0);
lean_inc(v_fst_121_);
v_snd_122_ = lean_ctor_get(v_x2_120_, 1);
lean_inc(v_snd_122_);
lean_dec_ref(v_x2_120_);
v___x_123_ = lean_string_dec_eq(v_fst_121_, v___x_118_);
lean_dec(v_fst_121_);
if (v___x_123_ == 0)
{
lean_dec(v_snd_122_);
return v_x1_119_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_array_push(v_x1_119_, v_snd_122_);
return v___x_124_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0___boxed(lean_object* v___x_125_, lean_object* v_x1_126_, lean_object* v_x2_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0(v___x_125_, v_x1_126_, v_x2_127_);
lean_dec_ref(v___x_125_);
return v_res_128_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11(void){
_start:
{
lean_object* v___x_150_; lean_object* v___f_151_; 
v___x_150_ = l_Std_Http_Header_Name_host;
v___f_151_ = lean_alloc_closure((void*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___lam__0___boxed), 3, 1);
lean_closure_set(v___f_151_, 0, v___x_150_);
return v___f_151_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader(lean_object* v_message_152_){
_start:
{
lean_object* v___y_154_; uint8_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_180_ = 0;
v___x_181_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_180_, v_message_152_);
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0));
v___x_184_ = lean_array_get_size(v___x_181_);
v___x_185_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__10));
v___x_186_ = lean_nat_dec_lt(v___x_182_, v___x_184_);
if (v___x_186_ == 0)
{
lean_dec_ref(v___x_181_);
v___y_154_ = v___x_183_;
goto v___jp_153_;
}
else
{
lean_object* v___f_187_; size_t v___x_188_; size_t v___x_189_; lean_object* v___x_190_; 
v___f_187_ = lean_obj_once(&l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11, &l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11_once, _init_l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__11);
v___x_188_ = ((size_t)0ULL);
v___x_189_ = lean_usize_of_nat(v___x_184_);
v___x_190_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_185_, v___f_187_, v___x_181_, v___x_188_, v___x_189_, v___x_183_);
v___y_154_ = v___x_190_;
goto v___jp_153_;
}
v___jp_153_:
{
lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_155_ = lean_array_get_size(v___y_154_);
v___x_156_ = lean_unsigned_to_nat(0u);
v___x_157_ = lean_nat_dec_eq(v___x_155_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_158_ = lean_unsigned_to_nat(1u);
v___x_159_ = lean_nat_dec_eq(v___x_155_, v___x_158_);
if (v___x_159_ == 0)
{
lean_dec_ref(v___y_154_);
return v___x_159_;
}
else
{
lean_object* v_uri_160_; lean_object* v___x_161_; 
v_uri_160_ = lean_ctor_get(v_message_152_, 0);
v___x_161_ = lean_array_fget(v___y_154_, v___x_156_);
lean_dec_ref(v___y_154_);
if (lean_obj_tag(v_uri_160_) == 2)
{
lean_object* v_authority_162_; lean_object* v___x_163_; 
v_authority_162_ = lean_ctor_get(v_uri_160_, 0);
v___x_163_ = l_Std_Http_Header_Host_parse(v___x_161_);
if (!lean_is_scalar(v___x_163_))
{
lean_object* v_val_164_; lean_object* v_host_165_; lean_object* v_port_166_; lean_object* v_host_167_; lean_object* v_port_168_; uint8_t v___x_169_; 
v_val_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_val_164_);
lean_dec_ref_known(v___x_163_, 1);
v_host_165_ = lean_ctor_get(v_authority_162_, 1);
v_port_166_ = lean_ctor_get(v_authority_162_, 2);
v_host_167_ = lean_ctor_get(v_val_164_, 0);
lean_inc(v_host_167_);
v_port_168_ = lean_ctor_get(v_val_164_, 1);
lean_inc(v_port_168_);
lean_dec(v_val_164_);
v___x_169_ = l_Std_Http_URI_instBEqHost_beq(v_host_165_, v_host_167_);
lean_dec(v_host_167_);
if (v___x_169_ == 0)
{
lean_dec(v_port_168_);
return v___x_169_;
}
else
{
uint8_t v___x_170_; 
v___x_170_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_166_, v_port_168_);
if (v___x_170_ == 0)
{
if (lean_obj_tag(v_port_166_) == 2)
{
if (lean_obj_tag(v_port_168_) == 0)
{
uint16_t v_port_171_; uint16_t v___x_172_; uint8_t v___x_173_; 
v_port_171_ = lean_ctor_get_uint16(v_port_166_, 0);
v___x_172_ = 80;
v___x_173_ = lean_uint16_dec_eq(v_port_171_, v___x_172_);
if (v___x_173_ == 0)
{
uint16_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = 443;
v___x_175_ = lean_uint16_dec_eq(v_port_171_, v___x_174_);
return v___x_175_;
}
else
{
return v___x_173_;
}
}
else
{
lean_dec(v_port_168_);
return v___x_170_;
}
}
else
{
lean_dec(v_port_168_);
return v___x_170_;
}
}
else
{
lean_dec(v_port_168_);
return v___x_170_;
}
}
}
else
{
return v___x_157_;
}
}
else
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = lean_string_utf8_byte_size(v___x_161_);
v___x_177_ = lean_nat_dec_eq(v___x_176_, v___x_156_);
if (v___x_177_ == 0)
{
uint8_t v___x_178_; 
v___x_178_ = l_Std_Http_Protocol_H1_Host_isValid(v___x_161_);
return v___x_178_;
}
else
{
lean_dec(v___x_161_);
return v___x_177_;
}
}
}
}
else
{
uint8_t v___x_179_; 
lean_dec_ref(v___y_154_);
v___x_179_ = 0;
return v___x_179_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___boxed(lean_object* v_message_191_){
_start:
{
uint8_t v_res_192_; lean_object* v_r_193_; 
v_res_192_ = l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader(v_message_191_);
lean_dec_ref(v_message_191_);
v_r_193_ = lean_box(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3(lean_object* v_as_194_, size_t v_i_195_, size_t v_stop_196_, lean_object* v_b_197_){
_start:
{
lean_object* v___y_199_; uint8_t v___x_203_; 
v___x_203_ = lean_usize_dec_eq(v_i_195_, v_stop_196_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v_fst_205_; lean_object* v_snd_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_204_ = lean_array_uget_borrowed(v_as_194_, v_i_195_);
v_fst_205_ = lean_ctor_get(v___x_204_, 0);
v_snd_206_ = lean_ctor_get(v___x_204_, 1);
v___x_207_ = l_Std_Http_Header_Name_transferEncoding;
v___x_208_ = lean_string_dec_eq(v_fst_205_, v___x_207_);
if (v___x_208_ == 0)
{
v___y_199_ = v_b_197_;
goto v___jp_198_;
}
else
{
lean_object* v___x_209_; 
lean_inc(v_snd_206_);
v___x_209_ = lean_array_push(v_b_197_, v_snd_206_);
v___y_199_ = v___x_209_;
goto v___jp_198_;
}
}
else
{
return v_b_197_;
}
v___jp_198_:
{
size_t v___x_200_; size_t v___x_201_; 
v___x_200_ = ((size_t)1ULL);
v___x_201_ = lean_usize_add(v_i_195_, v___x_200_);
v_i_195_ = v___x_201_;
v_b_197_ = v___y_199_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3___boxed(lean_object* v_as_210_, lean_object* v_i_211_, lean_object* v_stop_212_, lean_object* v_b_213_){
_start:
{
size_t v_i_boxed_214_; size_t v_stop_boxed_215_; lean_object* v_res_216_; 
v_i_boxed_214_ = lean_unbox_usize(v_i_211_);
lean_dec(v_i_211_);
v_stop_boxed_215_ = lean_unbox_usize(v_stop_212_);
lean_dec(v_stop_212_);
v_res_216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3(v_as_210_, v_i_boxed_214_, v_stop_boxed_215_, v_b_213_);
lean_dec_ref(v_as_210_);
return v_res_216_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5(lean_object* v_as_217_, size_t v_i_218_, size_t v_stop_219_){
_start:
{
uint8_t v___x_220_; 
v___x_220_ = lean_usize_dec_eq(v_i_218_, v_stop_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v_fst_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_221_ = lean_array_uget_borrowed(v_as_217_, v_i_218_);
v_fst_222_ = lean_ctor_get(v___x_221_, 0);
v___x_223_ = l_Std_Http_Header_Name_host;
v___x_224_ = lean_string_dec_eq(v_fst_222_, v___x_223_);
if (v___x_224_ == 0)
{
size_t v___x_225_; size_t v___x_226_; 
v___x_225_ = ((size_t)1ULL);
v___x_226_ = lean_usize_add(v_i_218_, v___x_225_);
v_i_218_ = v___x_226_;
goto _start;
}
else
{
return v___x_224_;
}
}
else
{
uint8_t v___x_228_; 
v___x_228_ = 0;
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5___boxed(lean_object* v_as_229_, lean_object* v_i_230_, lean_object* v_stop_231_){
_start:
{
size_t v_i_boxed_232_; size_t v_stop_boxed_233_; uint8_t v_res_234_; lean_object* v_r_235_; 
v_i_boxed_232_ = lean_unbox_usize(v_i_230_);
lean_dec(v_i_230_);
v_stop_boxed_233_ = lean_unbox_usize(v_stop_231_);
lean_dec(v_stop_231_);
v_res_234_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5(v_as_229_, v_i_boxed_232_, v_stop_boxed_233_);
lean_dec_ref(v_as_229_);
v_r_235_ = lean_box(v_res_234_);
return v_r_235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4(lean_object* v_as_236_, size_t v_i_237_, size_t v_stop_238_, lean_object* v_b_239_){
_start:
{
lean_object* v___y_241_; uint8_t v___x_245_; 
v___x_245_ = lean_usize_dec_eq(v_i_237_, v_stop_238_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v_fst_247_; lean_object* v_snd_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_246_ = lean_array_uget_borrowed(v_as_236_, v_i_237_);
v_fst_247_ = lean_ctor_get(v___x_246_, 0);
v_snd_248_ = lean_ctor_get(v___x_246_, 1);
v___x_249_ = l_Std_Http_Header_Name_host;
v___x_250_ = lean_string_dec_eq(v_fst_247_, v___x_249_);
if (v___x_250_ == 0)
{
v___y_241_ = v_b_239_;
goto v___jp_240_;
}
else
{
lean_object* v___x_251_; 
lean_inc(v_snd_248_);
v___x_251_ = lean_array_push(v_b_239_, v_snd_248_);
v___y_241_ = v___x_251_;
goto v___jp_240_;
}
}
else
{
return v_b_239_;
}
v___jp_240_:
{
size_t v___x_242_; size_t v___x_243_; 
v___x_242_ = ((size_t)1ULL);
v___x_243_ = lean_usize_add(v_i_237_, v___x_242_);
v_i_237_ = v___x_243_;
v_b_239_ = v___y_241_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4___boxed(lean_object* v_as_252_, lean_object* v_i_253_, lean_object* v_stop_254_, lean_object* v_b_255_){
_start:
{
size_t v_i_boxed_256_; size_t v_stop_boxed_257_; lean_object* v_res_258_; 
v_i_boxed_256_ = lean_unbox_usize(v_i_253_);
lean_dec(v_i_253_);
v_stop_boxed_257_ = lean_unbox_usize(v_stop_254_);
lean_dec(v_stop_254_);
v_res_258_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4(v_as_252_, v_i_boxed_256_, v_stop_boxed_257_, v_b_255_);
lean_dec_ref(v_as_252_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__0(lean_object* v_s_259_, lean_object* v_p_260_){
_start:
{
lean_object* v___y_262_; lean_object* v___y_263_; uint32_t v___y_267_; lean_object* v___x_279_; uint8_t v_decide_280_; 
v___x_279_ = lean_string_utf8_byte_size(v_s_259_);
v_decide_280_ = lean_nat_dec_eq(v_p_260_, v___x_279_);
if (v_decide_280_ == 0)
{
uint32_t v___x_281_; uint32_t v___x_282_; uint8_t v___x_283_; 
v___x_281_ = lean_string_utf8_get_fast(v_s_259_, v_p_260_);
v___x_282_ = 65;
v___x_283_ = lean_uint32_dec_le(v___x_282_, v___x_281_);
if (v___x_283_ == 0)
{
v___y_267_ = v___x_281_;
goto v___jp_266_;
}
else
{
uint32_t v___x_284_; uint8_t v___x_285_; 
v___x_284_ = 90;
v___x_285_ = lean_uint32_dec_le(v___x_281_, v___x_284_);
if (v___x_285_ == 0)
{
v___y_267_ = v___x_281_;
goto v___jp_266_;
}
else
{
uint32_t v___x_286_; uint32_t v___x_287_; 
v___x_286_ = 32;
v___x_287_ = lean_uint32_add(v___x_281_, v___x_286_);
v___y_267_ = v___x_287_;
goto v___jp_266_;
}
}
}
else
{
lean_dec(v_p_260_);
return v_s_259_;
}
v___jp_261_:
{
lean_object* v___x_264_; 
v___x_264_ = lean_nat_add(v_p_260_, v___y_263_);
lean_dec(v_p_260_);
v_s_259_ = v___y_262_;
v_p_260_ = v___x_264_;
goto _start;
}
v___jp_266_:
{
lean_object* v___x_268_; uint32_t v___x_269_; uint8_t v___x_270_; 
lean_inc(v_p_260_);
v___x_268_ = lean_string_utf8_set(v_s_259_, v_p_260_, v___y_267_);
v___x_269_ = 127;
v___x_270_ = lean_uint32_dec_le(v___y_267_, v___x_269_);
if (v___x_270_ == 0)
{
uint32_t v___x_271_; uint8_t v___x_272_; 
v___x_271_ = 2047;
v___x_272_ = lean_uint32_dec_le(v___y_267_, v___x_271_);
if (v___x_272_ == 0)
{
uint32_t v___x_273_; uint8_t v___x_274_; 
v___x_273_ = 65535;
v___x_274_ = lean_uint32_dec_le(v___y_267_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; 
v___x_275_ = lean_unsigned_to_nat(4u);
v___y_262_ = v___x_268_;
v___y_263_ = v___x_275_;
goto v___jp_261_;
}
else
{
lean_object* v___x_276_; 
v___x_276_ = lean_unsigned_to_nat(3u);
v___y_262_ = v___x_268_;
v___y_263_ = v___x_276_;
goto v___jp_261_;
}
}
else
{
lean_object* v___x_277_; 
v___x_277_ = lean_unsigned_to_nat(2u);
v___y_262_ = v___x_268_;
v___y_263_ = v___x_277_;
goto v___jp_261_;
}
}
else
{
lean_object* v___x_278_; 
v___x_278_ = lean_unsigned_to_nat(1u);
v___y_262_ = v___x_268_;
v___y_263_ = v___x_278_;
goto v___jp_261_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1(lean_object* v_v_288_, lean_object* v_as_289_, size_t v_i_290_, size_t v_stop_291_){
_start:
{
uint8_t v___x_292_; 
v___x_292_ = lean_usize_dec_eq(v_i_290_, v_stop_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_293_ = lean_array_uget_borrowed(v_as_289_, v_i_290_);
v___x_294_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_293_);
v___x_295_ = l_String_mapAux___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__0(v___x_293_, v___x_294_);
v___x_296_ = lean_string_dec_eq(v___x_295_, v_v_288_);
lean_dec_ref(v___x_295_);
if (v___x_296_ == 0)
{
size_t v___x_297_; size_t v___x_298_; 
v___x_297_ = ((size_t)1ULL);
v___x_298_ = lean_usize_add(v_i_290_, v___x_297_);
v_i_290_ = v___x_298_;
goto _start;
}
else
{
return v___x_296_;
}
}
else
{
uint8_t v___x_300_; 
v___x_300_ = 0;
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1___boxed(lean_object* v_v_301_, lean_object* v_as_302_, lean_object* v_i_303_, lean_object* v_stop_304_){
_start:
{
size_t v_i_boxed_305_; size_t v_stop_boxed_306_; uint8_t v_res_307_; lean_object* v_r_308_; 
v_i_boxed_305_ = lean_unbox_usize(v_i_303_);
lean_dec(v_i_303_);
v_stop_boxed_306_ = lean_unbox_usize(v_stop_304_);
lean_dec(v_stop_304_);
v_res_307_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1(v_v_301_, v_as_302_, v_i_boxed_305_, v_stop_boxed_306_);
lean_dec_ref(v_as_302_);
lean_dec_ref(v_v_301_);
v_r_308_ = lean_box(v_res_307_);
return v_r_308_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2(lean_object* v_config_309_, uint8_t v___y_310_, lean_object* v_as_311_, size_t v_i_312_, size_t v_stop_313_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = lean_usize_dec_eq(v_i_312_, v_stop_313_);
if (v___x_318_ == 0)
{
lean_object* v_acceptedTransferCodings_319_; uint8_t v___x_320_; uint8_t v___y_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v_acceptedTransferCodings_319_ = lean_ctor_get(v_config_309_, 21);
v___x_320_ = 1;
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = lean_array_get_size(v_acceptedTransferCodings_319_);
v___x_325_ = lean_nat_dec_lt(v___x_323_, v___x_324_);
if (v___x_325_ == 0)
{
v___y_322_ = v___y_310_;
goto v___jp_321_;
}
else
{
if (v___x_325_ == 0)
{
v___y_322_ = v___y_310_;
goto v___jp_321_;
}
else
{
lean_object* v___x_326_; size_t v___x_327_; size_t v___x_328_; uint8_t v___x_329_; 
v___x_326_ = lean_array_uget_borrowed(v_as_311_, v_i_312_);
v___x_327_ = ((size_t)0ULL);
v___x_328_ = lean_usize_of_nat(v___x_324_);
v___x_329_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__1(v___x_326_, v_acceptedTransferCodings_319_, v___x_327_, v___x_328_);
if (v___x_329_ == 0)
{
v___y_322_ = v___y_310_;
goto v___jp_321_;
}
else
{
goto v___jp_314_;
}
}
}
v___jp_321_:
{
if (v___y_322_ == 0)
{
goto v___jp_314_;
}
else
{
return v___x_320_;
}
}
}
else
{
uint8_t v___x_330_; 
v___x_330_ = 0;
return v___x_330_;
}
v___jp_314_:
{
size_t v___x_315_; size_t v___x_316_; 
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_add(v_i_312_, v___x_315_);
v_i_312_ = v___x_316_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2___boxed(lean_object* v_config_331_, lean_object* v___y_332_, lean_object* v_as_333_, lean_object* v_i_334_, lean_object* v_stop_335_){
_start:
{
uint8_t v___y_2848__boxed_336_; size_t v_i_boxed_337_; size_t v_stop_boxed_338_; uint8_t v_res_339_; lean_object* v_r_340_; 
v___y_2848__boxed_336_ = lean_unbox(v___y_332_);
v_i_boxed_337_ = lean_unbox_usize(v_i_334_);
lean_dec(v_i_334_);
v_stop_boxed_338_ = lean_unbox_usize(v_stop_335_);
lean_dec(v_stop_335_);
v_res_339_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2(v_config_331_, v___y_2848__boxed_336_, v_as_333_, v_i_boxed_337_, v_stop_boxed_338_);
lean_dec_ref(v_as_333_);
lean_dec_ref(v_config_331_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead(lean_object* v_config_349_, lean_object* v_message_350_){
_start:
{
uint8_t v___y_358_; lean_object* v___y_359_; uint8_t v___y_373_; uint8_t v___y_402_; lean_object* v_authority_403_; uint8_t v_method_409_; lean_object* v_uri_410_; uint8_t v___y_412_; uint8_t v___y_421_; uint8_t v___y_422_; uint8_t v___y_424_; lean_object* v___y_425_; uint8_t v___y_450_; uint8_t v___y_461_; 
v_method_409_ = lean_ctor_get_uint8(v_message_350_, sizeof(void*)*2);
v_uri_410_ = lean_ctor_get(v_message_350_, 0);
switch(v_method_409_)
{
case 5:
{
if (lean_obj_tag(v_uri_410_) == 2)
{
uint8_t v___x_473_; 
v___x_473_ = 1;
v___y_461_ = v___x_473_;
goto v___jp_460_;
}
else
{
goto v___jp_407_;
}
}
case 20:
{
if (lean_obj_tag(v_uri_410_) == 2)
{
goto v___jp_407_;
}
else
{
uint8_t v___x_474_; 
v___x_474_ = 1;
v___y_461_ = v___x_474_;
goto v___jp_460_;
}
}
default: 
{
switch(lean_obj_tag(v_uri_410_))
{
case 2:
{
goto v___jp_407_;
}
case 3:
{
goto v___jp_407_;
}
default: 
{
uint8_t v___x_475_; 
v___x_475_ = 1;
v___y_461_ = v___x_475_;
goto v___jp_460_;
}
}
}
}
v___jp_351_:
{
lean_object* v___x_352_; 
v___x_352_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_352_;
}
v___jp_353_:
{
lean_object* v___x_354_; 
v___x_354_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_354_;
}
v___jp_355_:
{
lean_object* v___x_356_; 
v___x_356_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__1));
return v___x_356_;
}
v___jp_357_:
{
lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_360_ = lean_array_get_size(v___y_359_);
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = lean_nat_dec_eq(v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
v___x_363_ = l_Std_Http_Header_TransferEncoding_parseFieldLines_x3f(v___y_359_);
lean_dec_ref(v___y_359_);
if (!lean_is_scalar(v___x_363_))
{
lean_object* v_val_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_val_364_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_val_364_);
lean_dec_ref_known(v___x_363_, 1);
v___x_365_ = lean_array_pop(v_val_364_);
v___x_366_ = lean_array_get_size(v___x_365_);
v___x_367_ = lean_nat_dec_lt(v___x_361_, v___x_366_);
if (v___x_367_ == 0)
{
lean_dec_ref(v___x_365_);
goto v___jp_355_;
}
else
{
if (v___x_367_ == 0)
{
lean_dec_ref(v___x_365_);
goto v___jp_355_;
}
else
{
size_t v___x_368_; size_t v___x_369_; uint8_t v___x_370_; 
v___x_368_ = ((size_t)0ULL);
v___x_369_ = lean_usize_of_nat(v___x_366_);
v___x_370_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__2(v_config_349_, v___y_358_, v___x_365_, v___x_368_, v___x_369_);
lean_dec_ref(v___x_365_);
if (v___x_370_ == 0)
{
goto v___jp_355_;
}
else
{
lean_object* v___x_371_; 
v___x_371_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__2));
return v___x_371_;
}
}
}
}
else
{
goto v___jp_353_;
}
}
else
{
lean_dec_ref(v___y_359_);
goto v___jp_353_;
}
}
v___jp_372_:
{
uint8_t v___x_374_; lean_object* v___x_375_; 
v___x_374_ = 0;
v___x_375_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v___x_374_, v_message_350_, v___y_373_);
if (!lean_is_scalar(v___x_375_))
{
lean_object* v_val_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_400_; 
v_val_377_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_400_ == 0)
{
v___x_379_ = v___x_375_;
v_isShared_380_ = v_isSharedCheck_400_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_val_377_);
lean_dec(v___x_375_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_400_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
if (!lean_is_scalar(v_val_377_))
{
lean_object* v_n_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_399_; 
v_n_389_ = lean_ctor_get(v_val_377_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v_val_377_);
if (v_isSharedCheck_399_ == 0)
{
v___x_391_ = v_val_377_;
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_n_389_);
lean_dec(v_val_377_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_399_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set_tag(v___x_391_, 0);
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_n_389_);
v___x_394_ = v_reuseFailAlloc_398_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_396_; 
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_394_);
v___x_396_ = v___x_379_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_394_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
lean_del_object(v___x_379_);
v___x_381_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_374_, v_message_350_);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0));
v___x_384_ = lean_array_get_size(v___x_381_);
v___x_385_ = lean_nat_dec_lt(v___x_382_, v___x_384_);
if (v___x_385_ == 0)
{
lean_dec_ref(v___x_381_);
v___y_358_ = v___y_373_;
v___y_359_ = v___x_383_;
goto v___jp_357_;
}
else
{
size_t v___x_386_; size_t v___x_387_; lean_object* v___x_388_; 
v___x_386_ = ((size_t)0ULL);
v___x_387_ = lean_usize_of_nat(v___x_384_);
v___x_388_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3(v___x_381_, v___x_386_, v___x_387_, v___x_383_);
lean_dec_ref(v___x_381_);
v___y_358_ = v___y_373_;
v___y_359_ = v___x_388_;
goto v___jp_357_;
}
}
}
}
else
{
lean_object* v___x_376_; 
v___x_376_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_376_;
}
}
v___jp_401_:
{
if (!lean_is_scalar(v_authority_403_))
{
lean_object* v_val_404_; lean_object* v_userInfo_405_; 
v_val_404_ = lean_ctor_get(v_authority_403_, 0);
v_userInfo_405_ = lean_ctor_get(v_val_404_, 0);
if (!lean_is_scalar(v_userInfo_405_))
{
lean_object* v___x_406_; 
v___x_406_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_406_;
}
else
{
v___y_373_ = v___y_402_;
goto v___jp_372_;
}
}
else
{
v___y_373_ = v___y_402_;
goto v___jp_372_;
}
}
v___jp_407_:
{
lean_object* v___x_408_; 
v___x_408_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_408_;
}
v___jp_411_:
{
if (lean_obj_tag(v_uri_410_) == 1)
{
lean_object* v_uri_413_; lean_object* v_scheme_414_; lean_object* v_authority_415_; lean_object* v___x_416_; uint8_t v___x_417_; 
v_uri_413_ = lean_ctor_get(v_uri_410_, 0);
v_scheme_414_ = lean_ctor_get(v_uri_413_, 0);
v_authority_415_ = lean_ctor_get(v_uri_413_, 1);
v___x_416_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__3));
v___x_417_ = lean_string_dec_eq(v_scheme_414_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__4));
v___x_419_ = lean_string_dec_eq(v_scheme_414_, v___x_418_);
if (v___x_419_ == 0)
{
v___y_373_ = v___y_412_;
goto v___jp_372_;
}
else
{
v___y_402_ = v___y_412_;
v_authority_403_ = v_authority_415_;
goto v___jp_401_;
}
}
else
{
v___y_402_ = v___y_412_;
v_authority_403_ = v_authority_415_;
goto v___jp_401_;
}
}
else
{
v___y_373_ = v___y_412_;
goto v___jp_372_;
}
}
v___jp_420_:
{
if (v___y_422_ == 0)
{
goto v___jp_351_;
}
else
{
v___y_412_ = v___y_421_;
goto v___jp_411_;
}
}
v___jp_423_:
{
lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v___x_428_; 
v___x_426_ = lean_array_get_size(v___y_425_);
v___x_427_ = lean_unsigned_to_nat(0u);
v___x_428_ = lean_nat_dec_eq(v___x_426_, v___x_427_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_429_ = lean_unsigned_to_nat(1u);
v___x_430_ = lean_nat_dec_eq(v___x_426_, v___x_429_);
if (v___x_430_ == 0)
{
lean_dec_ref(v___y_425_);
goto v___jp_351_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = lean_array_fget(v___y_425_, v___x_427_);
lean_dec_ref(v___y_425_);
if (lean_obj_tag(v_uri_410_) == 2)
{
lean_object* v_authority_432_; lean_object* v___x_433_; 
v_authority_432_ = lean_ctor_get(v_uri_410_, 0);
v___x_433_ = l_Std_Http_Header_Host_parse(v___x_431_);
if (!lean_is_scalar(v___x_433_))
{
lean_object* v_val_434_; lean_object* v_host_435_; lean_object* v_port_436_; lean_object* v_host_437_; lean_object* v_port_438_; uint8_t v___x_439_; 
v_val_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_val_434_);
lean_dec_ref_known(v___x_433_, 1);
v_host_435_ = lean_ctor_get(v_authority_432_, 1);
v_port_436_ = lean_ctor_get(v_authority_432_, 2);
v_host_437_ = lean_ctor_get(v_val_434_, 0);
lean_inc(v_host_437_);
v_port_438_ = lean_ctor_get(v_val_434_, 1);
lean_inc(v_port_438_);
lean_dec(v_val_434_);
v___x_439_ = l_Std_Http_URI_instBEqHost_beq(v_host_435_, v_host_437_);
lean_dec(v_host_437_);
if (v___x_439_ == 0)
{
lean_dec(v_port_438_);
goto v___jp_351_;
}
else
{
uint8_t v___x_440_; 
v___x_440_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_436_, v_port_438_);
if (v___x_440_ == 0)
{
if (lean_obj_tag(v_port_436_) == 2)
{
if (lean_obj_tag(v_port_438_) == 0)
{
uint16_t v_port_441_; uint16_t v___x_442_; uint8_t v___x_443_; 
v_port_441_ = lean_ctor_get_uint16(v_port_436_, 0);
v___x_442_ = 80;
v___x_443_ = lean_uint16_dec_eq(v_port_441_, v___x_442_);
if (v___x_443_ == 0)
{
uint16_t v___x_444_; uint8_t v___x_445_; 
v___x_444_ = 443;
v___x_445_ = lean_uint16_dec_eq(v_port_441_, v___x_444_);
v___y_421_ = v___y_424_;
v___y_422_ = v___x_445_;
goto v___jp_420_;
}
else
{
v___y_412_ = v___y_424_;
goto v___jp_411_;
}
}
else
{
lean_dec(v_port_438_);
goto v___jp_351_;
}
}
else
{
lean_dec(v_port_438_);
goto v___jp_351_;
}
}
else
{
lean_dec(v_port_438_);
v___y_412_ = v___y_424_;
goto v___jp_411_;
}
}
}
else
{
goto v___jp_351_;
}
}
else
{
lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_446_ = lean_string_utf8_byte_size(v___x_431_);
v___x_447_ = lean_nat_dec_eq(v___x_446_, v___x_427_);
if (v___x_447_ == 0)
{
uint8_t v___x_448_; 
v___x_448_ = l_Std_Http_Protocol_H1_Host_isValid(v___x_431_);
v___y_421_ = v___y_424_;
v___y_422_ = v___x_448_;
goto v___jp_420_;
}
else
{
lean_dec(v___x_431_);
v___y_412_ = v___y_424_;
goto v___jp_411_;
}
}
}
}
else
{
lean_dec_ref(v___y_425_);
goto v___jp_351_;
}
}
v___jp_449_:
{
uint8_t v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_451_ = 0;
v___x_452_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_451_, v_message_350_);
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0));
v___x_455_ = lean_array_get_size(v___x_452_);
v___x_456_ = lean_nat_dec_lt(v___x_453_, v___x_455_);
if (v___x_456_ == 0)
{
lean_dec_ref(v___x_452_);
v___y_424_ = v___y_450_;
v___y_425_ = v___x_454_;
goto v___jp_423_;
}
else
{
size_t v___x_457_; size_t v___x_458_; lean_object* v___x_459_; 
v___x_457_ = ((size_t)0ULL);
v___x_458_ = lean_usize_of_nat(v___x_455_);
v___x_459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4(v___x_452_, v___x_457_, v___x_458_, v___x_454_);
lean_dec_ref(v___x_452_);
v___y_424_ = v___y_450_;
v___y_425_ = v___x_459_;
goto v___jp_423_;
}
}
v___jp_460_:
{
uint8_t v___x_462_; uint8_t v___x_463_; uint8_t v___x_464_; uint8_t v___x_465_; 
v___x_462_ = 0;
v___x_463_ = l_Std_Http_Protocol_H1_Message_Head_version(v___x_462_, v_message_350_);
v___x_464_ = 1;
v___x_465_ = l_Std_Http_instBEqVersion_beq(v___x_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_466_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_462_, v_message_350_);
v___x_467_ = lean_unsigned_to_nat(0u);
v___x_468_ = lean_array_get_size(v___x_466_);
v___x_469_ = lean_nat_dec_lt(v___x_467_, v___x_468_);
if (v___x_469_ == 0)
{
lean_dec_ref(v___x_466_);
v___y_412_ = v___y_461_;
goto v___jp_411_;
}
else
{
size_t v___x_470_; size_t v___x_471_; uint8_t v___x_472_; 
v___x_470_ = ((size_t)0ULL);
v___x_471_ = lean_usize_of_nat(v___x_468_);
v___x_472_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__5(v___x_466_, v___x_470_, v___x_471_);
lean_dec_ref(v___x_466_);
if (v___x_472_ == 0)
{
v___y_412_ = v___y_461_;
goto v___jp_411_;
}
else
{
v___y_450_ = v___y_461_;
goto v___jp_449_;
}
}
}
else
{
v___y_450_ = v___y_461_;
goto v___jp_449_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___boxed(lean_object* v_config_476_, lean_object* v_message_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead(v_config_476_, v_message_477_);
lean_dec_ref(v_message_477_);
lean_dec_ref(v_config_476_);
return v_res_478_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_startsTunnel(uint8_t v_method_479_, lean_object* v_status_480_){
_start:
{
uint8_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = 5;
v___x_482_ = l_Std_Http_instBEqMethod_beq(v_method_479_, v___x_481_);
if (v___x_482_ == 0)
{
return v___x_482_;
}
else
{
uint16_t v___x_483_; uint16_t v___x_484_; uint8_t v___x_485_; 
v___x_483_ = 200;
v___x_484_ = l_Std_Http_Status_toCode(v_status_480_);
v___x_485_ = lean_uint16_dec_le(v___x_483_, v___x_484_);
if (v___x_485_ == 0)
{
return v___x_485_;
}
else
{
uint16_t v___x_486_; uint8_t v___x_487_; 
v___x_486_ = 300;
v___x_487_ = lean_uint16_dec_lt(v___x_484_, v___x_486_);
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_startsTunnel___boxed(lean_object* v_method_488_, lean_object* v_status_489_){
_start:
{
uint8_t v_method_boxed_490_; uint8_t v_res_491_; lean_object* v_r_492_; 
v_method_boxed_490_ = lean_unbox(v_method_488_);
v_res_491_ = l_Std_Http_Protocol_H1_Rules_startsTunnel(v_method_boxed_490_, v_status_489_);
lean_dec(v_status_489_);
v_r_492_ = lean_box(v_res_491_);
return v_r_492_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0(lean_object* v_x_493_){
_start:
{
lean_object* v_fst_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v_fst_494_ = lean_ctor_get(v_x_493_, 0);
v___x_495_ = l_Std_Http_Header_Name_contentLength;
v___x_496_ = lean_string_dec_eq(v_fst_494_, v___x_495_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = l_Std_Http_Header_Name_transferEncoding;
v___x_498_ = lean_string_dec_eq(v_fst_494_, v___x_497_);
return v___x_498_;
}
else
{
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0___boxed(lean_object* v_x_499_){
_start:
{
uint8_t v_res_500_; lean_object* v_r_501_; 
v_res_500_ = l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___lam__0(v_x_499_);
lean_dec_ref(v_x_499_);
v_r_501_ = lean_box(v_res_500_);
return v_r_501_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasFramingHeaders(uint8_t v_dir_503_, lean_object* v_message_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_505_ = l_Std_Http_Protocol_H1_Message_Head_headers(v_dir_503_, v_message_504_);
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_array_get_size(v___x_505_);
v___x_508_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__10));
v___x_509_ = lean_nat_dec_lt(v___x_506_, v___x_507_);
if (v___x_509_ == 0)
{
lean_dec_ref(v___x_505_);
return v___x_509_;
}
else
{
if (v___x_509_ == 0)
{
lean_dec_ref(v___x_505_);
return v___x_509_;
}
else
{
lean_object* v___f_510_; size_t v___x_511_; size_t v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v___f_510_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___closed__0));
v___x_511_ = ((size_t)0ULL);
v___x_512_ = lean_usize_of_nat(v___x_507_);
v___x_513_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_508_, v___f_510_, v___x_505_, v___x_511_, v___x_512_);
v___x_514_ = lean_unbox(v___x_513_);
lean_dec(v___x_513_);
return v___x_514_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasFramingHeaders___boxed(lean_object* v_dir_515_, lean_object* v_message_516_){
_start:
{
uint8_t v_dir_boxed_517_; uint8_t v_res_518_; lean_object* v_r_519_; 
v_dir_boxed_517_ = lean_unbox(v_dir_515_);
v_res_518_ = l_Std_Http_Protocol_H1_Rules_hasFramingHeaders(v_dir_boxed_517_, v_message_516_);
lean_dec(v_message_516_);
v_r_519_ = lean_box(v_res_518_);
return v_r_519_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0(lean_object* v_x_520_, lean_object* v_x_521_){
_start:
{
if (!lean_is_scalar(v_x_520_))
{
if (!lean_is_scalar(v_x_521_))
{
lean_object* v_val_525_; uint8_t v___x_526_; 
v_val_525_ = lean_ctor_get(v_x_521_, 0);
v___x_526_ = lean_unbox(v_val_525_);
if (v___x_526_ == 0)
{
lean_object* v_val_527_; uint8_t v___x_528_; 
v_val_527_ = lean_ctor_get(v_x_520_, 0);
v___x_528_ = lean_unbox(v_val_527_);
if (v___x_528_ == 0)
{
uint8_t v___x_529_; 
v___x_529_ = 1;
return v___x_529_;
}
else
{
uint8_t v___x_530_; 
v___x_530_ = lean_unbox(v_val_525_);
return v___x_530_;
}
}
else
{
lean_object* v_val_531_; uint8_t v___x_532_; 
v_val_531_ = lean_ctor_get(v_x_520_, 0);
v___x_532_ = lean_unbox(v_val_531_);
return v___x_532_;
}
}
else
{
uint8_t v___x_524_; 
v___x_524_ = 0;
return v___x_524_;
}
}
else
{
if (!lean_is_scalar(v_x_521_))
{
uint8_t v___x_523_; 
v___x_523_ = 0;
return v___x_523_;
}
else
{
uint8_t v___x_522_; 
v___x_522_ = 1;
return v___x_522_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0___boxed(lean_object* v_x_533_, lean_object* v_x_534_){
_start:
{
uint8_t v_res_535_; lean_object* v_r_536_; 
v_res_535_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0(v_x_533_, v_x_534_);
lean_dec(v_x_534_);
lean_dec(v_x_533_);
v_r_536_ = lean_box(v_res_535_);
return v_r_536_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1(lean_object* v_as_537_, size_t v_i_538_, size_t v_stop_539_){
_start:
{
uint8_t v___x_540_; 
v___x_540_ = lean_usize_dec_eq(v_i_538_, v_stop_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; lean_object* v_fst_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_541_ = lean_array_uget_borrowed(v_as_537_, v_i_538_);
v_fst_542_ = lean_ctor_get(v___x_541_, 0);
v___x_543_ = l_Std_Http_Header_Name_contentLength;
v___x_544_ = lean_string_dec_eq(v_fst_542_, v___x_543_);
if (v___x_544_ == 0)
{
size_t v___x_545_; size_t v___x_546_; 
v___x_545_ = ((size_t)1ULL);
v___x_546_ = lean_usize_add(v_i_538_, v___x_545_);
v_i_538_ = v___x_546_;
goto _start;
}
else
{
return v___x_544_;
}
}
else
{
uint8_t v___x_548_; 
v___x_548_ = 0;
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1___boxed(lean_object* v_as_549_, lean_object* v_i_550_, lean_object* v_stop_551_){
_start:
{
size_t v_i_boxed_552_; size_t v_stop_boxed_553_; uint8_t v_res_554_; lean_object* v_r_555_; 
v_i_boxed_552_ = lean_unbox_usize(v_i_550_);
lean_dec(v_i_550_);
v_stop_boxed_553_ = lean_unbox_usize(v_stop_551_);
lean_dec(v_stop_551_);
v_res_554_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1(v_as_549_, v_i_boxed_552_, v_stop_boxed_553_);
lean_dec_ref(v_as_549_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding(lean_object* v_message_556_){
_start:
{
lean_object* v___y_558_; uint8_t v___x_577_; uint8_t v___x_578_; uint8_t v___x_579_; uint8_t v___x_580_; 
v___x_577_ = 1;
v___x_578_ = l_Std_Http_Protocol_H1_Message_Head_version(v___x_577_, v_message_556_);
v___x_579_ = 1;
v___x_580_ = l_Std_Http_instBEqVersion_beq(v___x_578_, v___x_579_);
if (v___x_580_ == 0)
{
return v___x_580_;
}
else
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_581_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_577_, v_message_556_);
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_array_get_size(v___x_581_);
v___x_584_ = lean_nat_dec_lt(v___x_582_, v___x_583_);
if (v___x_584_ == 0)
{
lean_dec_ref(v___x_581_);
goto v___jp_567_;
}
else
{
size_t v___x_585_; size_t v___x_586_; uint8_t v___x_587_; 
v___x_585_ = ((size_t)0ULL);
v___x_586_ = lean_usize_of_nat(v___x_583_);
v___x_587_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__1(v___x_581_, v___x_585_, v___x_586_);
lean_dec_ref(v___x_581_);
if (v___x_587_ == 0)
{
goto v___jp_567_;
}
else
{
uint8_t v___x_588_; 
v___x_588_ = 0;
return v___x_588_;
}
}
}
v___jp_557_:
{
lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v___x_559_ = lean_array_get_size(v___y_558_);
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_nat_dec_eq(v___x_559_, v___x_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_562_ = l_Std_Http_Header_TransferEncoding_finalCodingIsChunked_x3f(v___y_558_);
lean_dec_ref(v___y_558_);
v___x_563_ = lean_box(v___x_561_);
v___x_564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
v___x_565_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding_spec__0(v___x_562_, v___x_564_);
lean_dec_ref_known(v___x_564_, 1);
lean_dec(v___x_562_);
return v___x_565_;
}
else
{
uint8_t v___x_566_; 
lean_dec_ref(v___y_558_);
v___x_566_ = 0;
return v___x_566_;
}
}
v___jp_567_:
{
uint8_t v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v___x_568_ = 1;
v___x_569_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_568_, v_message_556_);
v___x_570_ = lean_unsigned_to_nat(0u);
v___x_571_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0));
v___x_572_ = lean_array_get_size(v___x_569_);
v___x_573_ = lean_nat_dec_lt(v___x_570_, v___x_572_);
if (v___x_573_ == 0)
{
lean_dec_ref(v___x_569_);
v___y_558_ = v___x_571_;
goto v___jp_557_;
}
else
{
size_t v___x_574_; size_t v___x_575_; lean_object* v___x_576_; 
v___x_574_ = ((size_t)0ULL);
v___x_575_ = lean_usize_of_nat(v___x_572_);
v___x_576_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__3(v___x_569_, v___x_574_, v___x_575_, v___x_571_);
lean_dec_ref(v___x_569_);
v___y_558_ = v___x_576_;
goto v___jp_557_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding___boxed(lean_object* v_message_589_){
_start:
{
uint8_t v_res_590_; lean_object* v_r_591_; 
v_res_590_ = l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding(v_message_589_);
lean_dec_ref(v_message_589_);
v_r_591_ = lean_box(v_res_590_);
return v_r_591_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0(lean_object* v_as_592_, size_t v_i_593_, size_t v_stop_594_){
_start:
{
uint8_t v___x_595_; 
v___x_595_ = lean_usize_dec_eq(v_i_593_, v_stop_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v_fst_597_; uint8_t v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_596_ = lean_array_uget_borrowed(v_as_592_, v_i_593_);
v_fst_597_ = lean_ctor_get(v___x_596_, 0);
v___x_598_ = 1;
v___x_599_ = l_Std_Http_Header_Name_contentLength;
v___x_600_ = lean_string_dec_eq(v_fst_597_, v___x_599_);
if (v___x_600_ == 0)
{
lean_object* v___x_601_; uint8_t v___x_602_; 
v___x_601_ = l_Std_Http_Header_Name_transferEncoding;
v___x_602_ = lean_string_dec_eq(v_fst_597_, v___x_601_);
if (v___x_602_ == 0)
{
size_t v___x_603_; size_t v___x_604_; 
v___x_603_ = ((size_t)1ULL);
v___x_604_ = lean_usize_add(v_i_593_, v___x_603_);
v_i_593_ = v___x_604_;
goto _start;
}
else
{
return v___x_598_;
}
}
else
{
return v___x_598_;
}
}
else
{
uint8_t v___x_606_; 
v___x_606_ = 0;
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0___boxed(lean_object* v_as_607_, lean_object* v_i_608_, lean_object* v_stop_609_){
_start:
{
size_t v_i_boxed_610_; size_t v_stop_boxed_611_; uint8_t v_res_612_; lean_object* v_r_613_; 
v_i_boxed_610_ = lean_unbox_usize(v_i_608_);
lean_dec(v_i_608_);
v_stop_boxed_611_ = lean_unbox_usize(v_stop_609_);
lean_dec(v_stop_609_);
v_res_612_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0(v_as_607_, v_i_boxed_610_, v_stop_boxed_611_);
lean_dec_ref(v_as_607_);
v_r_613_ = lean_box(v_res_612_);
return v_r_613_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead(uint8_t v_requestMethod_620_, lean_object* v_message_621_){
_start:
{
uint8_t v___y_625_; uint8_t v___x_656_; uint8_t v___x_657_; 
v___x_656_ = 9;
v___x_657_ = l_Std_Http_instBEqMethod_beq(v_requestMethod_620_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v_status_658_; uint16_t v___x_659_; lean_object* v_code_660_; lean_object* v___x_672_; uint8_t v___x_673_; 
v_status_658_ = lean_ctor_get(v_message_621_, 0);
v___x_659_ = l_Std_Http_Status_toCode(v_status_658_);
v_code_660_ = lean_uint16_to_nat(v___x_659_);
v___x_672_ = lean_unsigned_to_nat(100u);
v___x_673_ = lean_nat_dec_le(v___x_672_, v_code_660_);
if (v___x_673_ == 0)
{
goto v___jp_661_;
}
else
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = lean_unsigned_to_nat(200u);
v___x_675_ = lean_nat_dec_lt(v_code_660_, v___x_674_);
if (v___x_675_ == 0)
{
goto v___jp_661_;
}
else
{
goto v___jp_654_;
}
}
v___jp_661_:
{
lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_662_ = lean_unsigned_to_nat(204u);
v___x_663_ = lean_nat_dec_eq(v_code_660_, v___x_662_);
if (v___x_663_ == 0)
{
lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_664_ = lean_unsigned_to_nat(304u);
v___x_665_ = lean_nat_dec_eq(v_code_660_, v___x_664_);
if (v___x_665_ == 0)
{
uint8_t v___x_666_; uint8_t v___x_667_; 
v___x_666_ = 5;
v___x_667_ = l_Std_Http_instBEqMethod_beq(v_requestMethod_620_, v___x_666_);
if (v___x_667_ == 0)
{
v___y_625_ = v___x_667_;
goto v___jp_624_;
}
else
{
uint16_t v___x_668_; uint8_t v___x_669_; 
v___x_668_ = 200;
v___x_669_ = lean_uint16_dec_le(v___x_668_, v___x_659_);
if (v___x_669_ == 0)
{
v___y_625_ = v___x_669_;
goto v___jp_624_;
}
else
{
uint16_t v___x_670_; uint8_t v___x_671_; 
v___x_670_ = 300;
v___x_671_ = lean_uint16_dec_lt(v___x_659_, v___x_670_);
if (v___x_671_ == 0)
{
v___y_625_ = v___x_671_;
goto v___jp_624_;
}
else
{
goto v___jp_654_;
}
}
}
}
else
{
goto v___jp_654_;
}
}
else
{
goto v___jp_654_;
}
}
}
else
{
goto v___jp_654_;
}
v___jp_622_:
{
lean_object* v___x_623_; 
v___x_623_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__0));
return v___x_623_;
}
v___jp_624_:
{
uint8_t v___x_626_; lean_object* v___x_627_; 
v___x_626_ = 1;
v___x_627_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v___x_626_, v_message_621_, v___y_625_);
if (!lean_is_scalar(v___x_627_))
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_653_; 
v_val_637_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_653_ == 0)
{
v___x_639_ = v___x_627_;
v_isShared_640_ = v_isSharedCheck_653_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v___x_627_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_653_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
if (!lean_is_scalar(v_val_637_))
{
lean_object* v_n_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_652_; 
v_n_642_ = lean_ctor_get(v_val_637_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v_val_637_);
if (v_isSharedCheck_652_ == 0)
{
v___x_644_ = v_val_637_;
v_isShared_645_ = v_isSharedCheck_652_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_n_642_);
lean_dec(v_val_637_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_652_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set_tag(v___x_644_, 0);
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_n_642_);
v___x_647_ = v_reuseFailAlloc_651_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_object* v___x_649_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_647_);
v___x_649_ = v___x_639_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
else
{
lean_object* v___x_641_; 
lean_del_object(v___x_639_);
v___x_641_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__1));
return v___x_641_;
}
}
}
else
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; 
v___x_628_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_626_, v_message_621_);
v___x_629_ = lean_unsigned_to_nat(0u);
v___x_630_ = lean_array_get_size(v___x_628_);
v___x_631_ = lean_nat_dec_lt(v___x_629_, v___x_630_);
if (v___x_631_ == 0)
{
lean_dec_ref(v___x_628_);
goto v___jp_622_;
}
else
{
size_t v___x_632_; size_t v___x_633_; uint8_t v___x_634_; 
v___x_632_ = ((size_t)0ULL);
v___x_633_ = lean_usize_of_nat(v___x_630_);
v___x_634_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_Protocol_H1_Rules_checkSendingMessageHead_spec__0(v___x_628_, v___x_632_, v___x_633_);
lean_dec_ref(v___x_628_);
if (v___x_634_ == 0)
{
goto v___jp_622_;
}
else
{
if (v___y_625_ == 0)
{
uint8_t v___x_635_; 
v___x_635_ = l_Std_Http_Protocol_H1_Rules_hasCloseDelimitedCoding(v_message_621_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; 
v___x_636_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkReceivingMessageHead___closed__0));
return v___x_636_;
}
else
{
goto v___jp_622_;
}
}
else
{
goto v___jp_622_;
}
}
}
}
}
v___jp_654_:
{
lean_object* v___x_655_; 
v___x_655_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___closed__2));
return v___x_655_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead___boxed(lean_object* v_requestMethod_676_, lean_object* v_message_677_){
_start:
{
uint8_t v_requestMethod_boxed_678_; lean_object* v_res_679_; 
v_requestMethod_boxed_678_ = lean_unbox(v_requestMethod_676_);
v_res_679_ = l_Std_Http_Protocol_H1_Rules_checkSendingMessageHead(v_requestMethod_boxed_678_, v_message_677_);
lean_dec_ref(v_message_677_);
return v_res_679_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Rules_responseForbidsFramingHeaders(lean_object* v_status_680_){
_start:
{
uint16_t v___x_681_; lean_object* v_code_682_; lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_681_ = l_Std_Http_Status_toCode(v_status_680_);
v_code_682_ = lean_uint16_to_nat(v___x_681_);
v___x_686_ = lean_unsigned_to_nat(100u);
v___x_687_ = lean_nat_dec_le(v___x_686_, v_code_682_);
if (v___x_687_ == 0)
{
goto v___jp_683_;
}
else
{
lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_688_ = lean_unsigned_to_nat(200u);
v___x_689_ = lean_nat_dec_lt(v_code_682_, v___x_688_);
if (v___x_689_ == 0)
{
goto v___jp_683_;
}
else
{
return v___x_689_;
}
}
v___jp_683_:
{
lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_684_ = lean_unsigned_to_nat(204u);
v___x_685_ = lean_nat_dec_eq(v_code_682_, v___x_684_);
return v___x_685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_responseForbidsFramingHeaders___boxed(lean_object* v_status_690_){
_start:
{
uint8_t v_res_691_; lean_object* v_r_692_; 
v_res_691_ = l_Std_Http_Protocol_H1_Rules_responseForbidsFramingHeaders(v_status_690_);
lean_dec(v_status_690_);
v_r_692_ = lean_box(v_res_691_);
return v_r_692_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f(lean_object* v_head_753_){
_start:
{
uint8_t v___y_755_; lean_object* v___y_756_; lean_object* v___y_757_; lean_object* v___y_766_; lean_object* v___y_767_; uint8_t v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; uint8_t v___x_822_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_833_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v___x_822_ = 0;
v___x_837_ = l_Std_Http_Protocol_H1_Message_Head_headers(v___x_822_, v_head_753_);
v___x_838_ = lean_unsigned_to_nat(0u);
v___x_839_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_hasSingleAcceptedHostHeader___closed__0));
v___x_840_ = lean_array_get_size(v___x_837_);
v___x_841_ = lean_nat_dec_lt(v___x_838_, v___x_840_);
if (v___x_841_ == 0)
{
lean_dec_ref(v___x_837_);
v___y_833_ = v___x_839_;
goto v___jp_832_;
}
else
{
size_t v___x_842_; size_t v___x_843_; lean_object* v___x_844_; 
v___x_842_ = ((size_t)0ULL);
v___x_843_ = lean_usize_of_nat(v___x_840_);
v___x_844_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Rules_checkReceivingMessageHead_spec__4(v___x_837_, v___x_842_, v___x_843_, v___x_839_);
lean_dec_ref(v___x_837_);
v___y_833_ = v___x_844_;
goto v___jp_832_;
}
v___jp_754_:
{
lean_object* v___x_758_; uint8_t v___x_759_; 
v___x_758_ = lean_unsigned_to_nat(1u);
v___x_759_ = lean_nat_dec_lt(v___x_758_, v___y_756_);
if (v___x_759_ == 0)
{
uint8_t v___x_760_; 
v___x_760_ = lean_nat_dec_eq(v___y_756_, v___y_757_);
lean_dec(v___y_757_);
lean_dec(v___y_756_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; 
v___x_761_ = lean_box(0);
return v___x_761_;
}
else
{
if (v___y_755_ == 0)
{
lean_object* v___x_762_; 
v___x_762_ = lean_box(0);
return v___x_762_;
}
else
{
lean_object* v___x_763_; 
v___x_763_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__2));
return v___x_763_;
}
}
}
else
{
lean_object* v___x_764_; 
lean_dec(v___y_757_);
lean_dec(v___y_756_);
v___x_764_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__5));
return v___x_764_;
}
}
v___jp_765_:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
lean_inc_ref(v___y_766_);
v___x_768_ = lean_string_append(v___y_766_, v___y_767_);
v___x_769_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
v___x_770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
return v___x_770_;
}
v___jp_771_:
{
uint8_t v_method_772_; lean_object* v___x_773_; 
v_method_772_ = lean_ctor_get_uint8(v_head_753_, sizeof(void*)*2);
v___x_773_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__6));
switch(v_method_772_)
{
case 0:
{
lean_object* v___x_774_; 
v___x_774_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__7));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_774_;
goto v___jp_765_;
}
case 1:
{
lean_object* v___x_775_; 
v___x_775_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__8));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_775_;
goto v___jp_765_;
}
case 2:
{
lean_object* v___x_776_; 
v___x_776_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__9));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_776_;
goto v___jp_765_;
}
case 3:
{
lean_object* v___x_777_; 
v___x_777_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__10));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_777_;
goto v___jp_765_;
}
case 4:
{
lean_object* v___x_778_; 
v___x_778_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__11));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_778_;
goto v___jp_765_;
}
case 5:
{
lean_object* v___x_779_; 
v___x_779_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__12));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_779_;
goto v___jp_765_;
}
case 6:
{
lean_object* v___x_780_; 
v___x_780_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__13));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_780_;
goto v___jp_765_;
}
case 7:
{
lean_object* v___x_781_; 
v___x_781_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__14));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_781_;
goto v___jp_765_;
}
case 8:
{
lean_object* v___x_782_; 
v___x_782_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__15));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_782_;
goto v___jp_765_;
}
case 9:
{
lean_object* v___x_783_; 
v___x_783_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__16));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_783_;
goto v___jp_765_;
}
case 10:
{
lean_object* v___x_784_; 
v___x_784_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__17));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_784_;
goto v___jp_765_;
}
case 11:
{
lean_object* v___x_785_; 
v___x_785_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__18));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_785_;
goto v___jp_765_;
}
case 12:
{
lean_object* v___x_786_; 
v___x_786_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__19));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_786_;
goto v___jp_765_;
}
case 13:
{
lean_object* v___x_787_; 
v___x_787_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__20));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_787_;
goto v___jp_765_;
}
case 14:
{
lean_object* v___x_788_; 
v___x_788_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__21));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_788_;
goto v___jp_765_;
}
case 15:
{
lean_object* v___x_789_; 
v___x_789_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__22));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_789_;
goto v___jp_765_;
}
case 16:
{
lean_object* v___x_790_; 
v___x_790_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__23));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_790_;
goto v___jp_765_;
}
case 17:
{
lean_object* v___x_791_; 
v___x_791_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__24));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_791_;
goto v___jp_765_;
}
case 18:
{
lean_object* v___x_792_; 
v___x_792_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__25));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_792_;
goto v___jp_765_;
}
case 19:
{
lean_object* v___x_793_; 
v___x_793_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__26));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_793_;
goto v___jp_765_;
}
case 20:
{
lean_object* v___x_794_; 
v___x_794_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__27));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_794_;
goto v___jp_765_;
}
case 21:
{
lean_object* v___x_795_; 
v___x_795_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__28));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_795_;
goto v___jp_765_;
}
case 22:
{
lean_object* v___x_796_; 
v___x_796_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__29));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_796_;
goto v___jp_765_;
}
case 23:
{
lean_object* v___x_797_; 
v___x_797_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__30));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_797_;
goto v___jp_765_;
}
case 24:
{
lean_object* v___x_798_; 
v___x_798_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__31));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_798_;
goto v___jp_765_;
}
case 25:
{
lean_object* v___x_799_; 
v___x_799_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__32));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_799_;
goto v___jp_765_;
}
case 26:
{
lean_object* v___x_800_; 
v___x_800_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__33));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_800_;
goto v___jp_765_;
}
case 27:
{
lean_object* v___x_801_; 
v___x_801_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__34));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_801_;
goto v___jp_765_;
}
case 28:
{
lean_object* v___x_802_; 
v___x_802_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__35));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_802_;
goto v___jp_765_;
}
case 29:
{
lean_object* v___x_803_; 
v___x_803_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__36));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_803_;
goto v___jp_765_;
}
case 30:
{
lean_object* v___x_804_; 
v___x_804_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__37));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_804_;
goto v___jp_765_;
}
case 31:
{
lean_object* v___x_805_; 
v___x_805_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__38));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_805_;
goto v___jp_765_;
}
case 32:
{
lean_object* v___x_806_; 
v___x_806_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__39));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_806_;
goto v___jp_765_;
}
case 33:
{
lean_object* v___x_807_; 
v___x_807_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__40));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_807_;
goto v___jp_765_;
}
case 34:
{
lean_object* v___x_808_; 
v___x_808_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__41));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_808_;
goto v___jp_765_;
}
case 35:
{
lean_object* v___x_809_; 
v___x_809_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__42));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_809_;
goto v___jp_765_;
}
case 36:
{
lean_object* v___x_810_; 
v___x_810_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__43));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_810_;
goto v___jp_765_;
}
case 37:
{
lean_object* v___x_811_; 
v___x_811_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__44));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_811_;
goto v___jp_765_;
}
case 38:
{
lean_object* v___x_812_; 
v___x_812_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__45));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_812_;
goto v___jp_765_;
}
case 39:
{
lean_object* v___x_813_; 
v___x_813_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__46));
v___y_766_ = v___x_773_;
v___y_767_ = v___x_813_;
goto v___jp_765_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_814_:
{
uint8_t v_method_818_; 
v_method_818_ = lean_ctor_get_uint8(v_head_753_, sizeof(void*)*2);
switch(v_method_818_)
{
case 5:
{
lean_object* v_uri_819_; 
v_uri_819_ = lean_ctor_get(v_head_753_, 0);
if (lean_obj_tag(v_uri_819_) == 2)
{
v___y_755_ = v___y_815_;
v___y_756_ = v___y_816_;
v___y_757_ = v___y_817_;
goto v___jp_754_;
}
else
{
lean_dec(v___y_817_);
lean_dec(v___y_816_);
goto v___jp_771_;
}
}
case 20:
{
lean_object* v_uri_820_; 
v_uri_820_ = lean_ctor_get(v_head_753_, 0);
if (lean_obj_tag(v_uri_820_) == 2)
{
lean_dec(v___y_817_);
lean_dec(v___y_816_);
goto v___jp_771_;
}
else
{
v___y_755_ = v___y_815_;
v___y_756_ = v___y_816_;
v___y_757_ = v___y_817_;
goto v___jp_754_;
}
}
default: 
{
lean_object* v_uri_821_; 
v_uri_821_ = lean_ctor_get(v_head_753_, 0);
switch(lean_obj_tag(v_uri_821_))
{
case 2:
{
lean_dec(v___y_817_);
lean_dec(v___y_816_);
goto v___jp_771_;
}
case 3:
{
lean_dec(v___y_817_);
lean_dec(v___y_816_);
goto v___jp_771_;
}
default: 
{
v___y_755_ = v___y_815_;
v___y_756_ = v___y_816_;
v___y_757_ = v___y_817_;
goto v___jp_754_;
}
}
}
}
}
v___jp_823_:
{
uint8_t v___x_826_; uint8_t v___x_827_; uint8_t v___x_828_; 
v___x_826_ = l_Std_Http_Protocol_H1_Message_Head_version(v___x_822_, v_head_753_);
v___x_827_ = 1;
v___x_828_ = l_Std_Http_instBEqVersion_beq(v___x_826_, v___x_827_);
if (v___x_828_ == 0)
{
uint8_t v___x_829_; uint8_t v___x_830_; 
v___x_829_ = 0;
v___x_830_ = l_Std_Http_instBEqVersion_beq(v___x_826_, v___x_829_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; 
lean_dec(v___y_825_);
lean_dec(v___y_824_);
v___x_831_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___closed__49));
return v___x_831_;
}
else
{
v___y_815_ = v___x_828_;
v___y_816_ = v___y_825_;
v___y_817_ = v___y_824_;
goto v___jp_814_;
}
}
else
{
v___y_815_ = v___x_828_;
v___y_816_ = v___y_825_;
v___y_817_ = v___y_824_;
goto v___jp_814_;
}
}
v___jp_832_:
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_834_ = lean_array_get_size(v___y_833_);
lean_dec_ref(v___y_833_);
v___x_835_ = lean_unsigned_to_nat(0u);
v___x_836_ = lean_nat_dec_eq(v___x_834_, v___x_835_);
if (v___x_836_ == 0)
{
v___y_824_ = v___x_835_;
v___y_825_ = v___x_834_;
goto v___jp_823_;
}
else
{
v___y_824_ = v___x_835_;
v___y_825_ = v___x_835_;
goto v___jp_823_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f___boxed(lean_object* v_head_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Std_Http_Protocol_H1_Rules_requestHeadError_x3f(v_head_845_);
lean_dec_ref(v_head_845_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_errorResponseStatus(lean_object* v_error_847_){
_start:
{
switch(lean_obj_tag(v_error_847_))
{
case 5:
{
lean_object* v___x_848_; 
v___x_848_ = lean_box(57);
return v___x_848_;
}
case 6:
{
lean_object* v___x_849_; 
v___x_849_ = lean_box(53);
return v___x_849_;
}
case 7:
{
lean_object* v___x_850_; 
v___x_850_ = lean_box(53);
return v___x_850_;
}
case 3:
{
lean_object* v___x_851_; 
v___x_851_ = lean_box(36);
return v___x_851_;
}
case 4:
{
lean_object* v___x_852_; 
v___x_852_ = lean_box(37);
return v___x_852_;
}
case 11:
{
lean_object* v___x_853_; 
v___x_853_ = lean_box(50);
return v___x_853_;
}
case 12:
{
lean_object* v___x_854_; 
v___x_854_ = lean_box(50);
return v___x_854_;
}
default: 
{
lean_object* v___x_855_; 
v___x_855_ = lean_box(23);
return v___x_855_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_errorResponseStatus___boxed(lean_object* v_error_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Std_Http_Protocol_H1_Rules_errorResponseStatus(v_error_856_);
lean_dec(v_error_856_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError(lean_object* v_x_860_){
_start:
{
if (lean_obj_tag(v_x_860_) == 1)
{
lean_object* v_s_861_; lean_object* v___x_862_; uint8_t v___x_863_; 
v_s_861_ = lean_ctor_get(v_x_860_, 0);
v___x_862_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__0));
v___x_863_ = lean_string_dec_eq(v_s_861_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_864_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___closed__1));
v___x_865_ = lean_string_dec_eq(v_s_861_, v___x_864_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; 
v___x_866_ = lean_box(10);
return v___x_866_;
}
else
{
lean_object* v___x_867_; 
v___x_867_ = lean_box(7);
return v___x_867_;
}
}
else
{
lean_object* v___x_868_; 
v___x_868_ = lean_box(4);
return v___x_868_;
}
}
else
{
lean_object* v___x_869_; 
v___x_869_ = lean_box(10);
return v___x_869_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError___boxed(lean_object* v_x_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Std_Http_Protocol_H1_Rules_classifyStartLineHardError(v_x_870_);
lean_dec(v_x_870_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError(lean_object* v_x_874_){
_start:
{
if (lean_obj_tag(v_x_874_) == 1)
{
lean_object* v_s_875_; lean_object* v___x_876_; uint8_t v___x_877_; 
v_s_875_ = lean_ctor_get(v_x_874_, 0);
v___x_876_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__0));
v___x_877_ = lean_string_dec_eq(v_s_875_, v___x_876_);
if (v___x_877_ == 0)
{
lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_878_ = ((lean_object*)(l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___closed__1));
v___x_879_ = lean_string_dec_eq(v_s_875_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; 
v___x_880_ = lean_box(10);
return v___x_880_;
}
else
{
lean_object* v___x_881_; 
v___x_881_ = lean_box(12);
return v___x_881_;
}
}
else
{
lean_object* v___x_882_; 
v___x_882_ = lean_box(12);
return v___x_882_;
}
}
else
{
lean_object* v___x_883_; 
v___x_883_ = lean_box(10);
return v___x_883_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError___boxed(lean_object* v_x_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_Std_Http_Protocol_H1_Rules_classifyFieldLineHardError(v_x_884_);
lean_dec(v_x_884_);
return v_res_885_;
}
}
lean_object* runtime_initialize_Init_Data_Array(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Config(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Message(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Error(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1_Host(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Rules(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Host(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Rules(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array(uint8_t builtin);
lean_object* initialize_Std_Internal_Parsec(uint8_t builtin);
lean_object* initialize_Std_Http_Data(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Config(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Message(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Error(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1_Host(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Rules(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Parsec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1_Host(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Rules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Rules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Rules(builtin);
}
#ifdef __cplusplus
}
#endif
