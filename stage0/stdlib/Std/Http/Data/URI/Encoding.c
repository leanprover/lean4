// Lean compiler output
// Module: Std.Http.Data.URI.Encoding
// Imports: import Init.Grind import Init.While import Init.Data.SInt.Lemmas import Init.Data.UInt.Lemmas import Init.Data.UInt.Bitwise import Init.Data.Array.Lemmas public import Init.Data.String.Basic import Init.Data.String.Lossy public import Std.Http.Internal.Char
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
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
extern lean_object* l_ByteArray_empty;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint8_t lean_uint8_add(uint8_t, uint8_t);
uint8_t lean_uint8_shift_left(uint8_t, uint8_t);
uint8_t lean_string_validate_utf8(lean_object*);
uint8_t lean_uint8_shift_right(uint8_t, uint8_t);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
uint8_t lean_uint8_land(uint8_t, uint8_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
lean_object* lean_string_to_utf8(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_ByteArray_decEq___boxed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_byte_array_mk(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_ByteArray_hash___boxed(lean_object*);
lean_object* l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_isEncodedChar(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_isEncodedChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_isEncodedQueryChar(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_isEncodedQueryChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedChars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedChars___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_isValidPercentEncoding(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_isValidPercentEncoding___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_hexDigit(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encodeEscaping(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Std.Http.Data.URI.Encoding"};
static const lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0_value;
static const lean_string_object l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Std.Http.URI.EncodedString.ofByteArray!"};
static const lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__1 = (const lean_object*)&l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__1_value;
static const lean_string_object l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid encoded string"};
static const lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__2 = (const lean_object*)&l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__2_value;
static lean_once_cell_t l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedString_instToString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedString_instToString___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_instToString___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_EncodedString_decodeLossy___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_decodeLossy___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ByteArray_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ByteArray_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Std.Http.URI.EncodedQueryString.ofByteArray!"};
static const lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__0_value;
static const lean_string_object l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "invalid encoded query string"};
static const lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__1 = (const lean_object*)&l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__1_value;
static lean_once_cell_t l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_encode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__1_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringEncodedQueryString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___boxed(lean_object*);
static const lean_sarray_object l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + 1, .m_other = 1, .m_tag = 248}, .m_size = 1, .m_capacity = 1, .m_data = {0}};
static const lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1;
static const lean_sarray_object l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + 1, .m_other = 1, .m_tag = 248}, .m_size = 1, .m_capacity = 1, .m_data = {1}};
static const lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2 = (const lean_object*)&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3;
LEAN_EXPORT uint64_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg();
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedSegment_encode___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedSegment_encode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedSegment_encode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedSegment_encode___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedSegment_encode___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedFragment_encode___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedFragment_encode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedFragment_encode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedFragment_encode___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedFragment_encode___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedUserInfo_encode___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedUserInfo_encode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedUserInfo_encode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedUserInfo_encode___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedUserInfo_encode___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_encode___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedQueryParam_encode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedQueryParam_encode___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedQueryParam_encode___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedQueryParam_encode___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0 = (const lean_object*)&l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x21(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_fromString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_isEncodedChar(lean_object* v_rule_1_, uint8_t v_c_2_){
_start:
{
uint8_t v___x_16_; uint8_t v___x_17_; 
v___x_16_ = 128;
v___x_17_ = lean_uint8_dec_lt(v_c_2_, v___x_16_);
if (v___x_17_ == 0)
{
lean_dec_ref(v_rule_1_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_18_ = lean_box(v_c_2_);
v___x_19_ = lean_apply_1(v_rule_1_, v___x_18_);
v___x_20_ = lean_unbox(v___x_19_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 48;
v___x_22_ = lean_uint8_dec_le(v___x_21_, v_c_2_);
if (v___x_22_ == 0)
{
goto v___jp_11_;
}
else
{
uint8_t v___x_23_; uint8_t v___x_24_; 
v___x_23_ = 57;
v___x_24_ = lean_uint8_dec_le(v_c_2_, v___x_23_);
if (v___x_24_ == 0)
{
goto v___jp_11_;
}
else
{
return v___x_24_;
}
}
}
else
{
uint8_t v___x_25_; 
v___x_25_ = lean_unbox(v___x_19_);
return v___x_25_;
}
}
v___jp_3_:
{
uint8_t v___x_4_; uint8_t v___x_5_; 
v___x_4_ = 37;
v___x_5_ = lean_uint8_dec_eq(v_c_2_, v___x_4_);
return v___x_5_;
}
v___jp_6_:
{
uint8_t v___x_7_; uint8_t v___x_8_; 
v___x_7_ = 65;
v___x_8_ = lean_uint8_dec_le(v___x_7_, v_c_2_);
if (v___x_8_ == 0)
{
goto v___jp_3_;
}
else
{
uint8_t v___x_9_; uint8_t v___x_10_; 
v___x_9_ = 70;
v___x_10_ = lean_uint8_dec_le(v_c_2_, v___x_9_);
if (v___x_10_ == 0)
{
goto v___jp_3_;
}
else
{
return v___x_10_;
}
}
}
v___jp_11_:
{
uint8_t v___x_12_; uint8_t v___x_13_; 
v___x_12_ = 97;
v___x_13_ = lean_uint8_dec_le(v___x_12_, v_c_2_);
if (v___x_13_ == 0)
{
goto v___jp_6_;
}
else
{
uint8_t v___x_14_; uint8_t v___x_15_; 
v___x_14_ = 102;
v___x_15_ = lean_uint8_dec_le(v_c_2_, v___x_14_);
if (v___x_15_ == 0)
{
goto v___jp_6_;
}
else
{
return v___x_15_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_isEncodedChar___boxed(lean_object* v_rule_26_, lean_object* v_c_27_){
_start:
{
uint8_t v_c_boxed_28_; uint8_t v_res_29_; lean_object* v_r_30_; 
v_c_boxed_28_ = lean_unbox(v_c_27_);
v_res_29_ = l_Std_Http_URI_isEncodedChar(v_rule_26_, v_c_boxed_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_isEncodedQueryChar(lean_object* v_rule_31_, uint8_t v_c_32_){
_start:
{
uint8_t v___x_33_; 
v___x_33_ = l_Std_Http_URI_isEncodedChar(v_rule_31_, v_c_32_);
if (v___x_33_ == 0)
{
uint8_t v___x_34_; uint8_t v___x_35_; 
v___x_34_ = 43;
v___x_35_ = lean_uint8_dec_eq(v_c_32_, v___x_34_);
return v___x_35_;
}
else
{
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_isEncodedQueryChar___boxed(lean_object* v_rule_36_, lean_object* v_c_37_){
_start:
{
uint8_t v_c_boxed_38_; uint8_t v_res_39_; lean_object* v_r_40_; 
v_c_boxed_38_ = lean_unbox(v_c_37_);
v_res_39_ = l_Std_Http_URI_isEncodedQueryChar(v_rule_36_, v_c_boxed_38_);
v_r_40_ = lean_box(v_res_39_);
return v_r_40_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0(lean_object* v_s_41_, lean_object* v_r_42_, lean_object* v_i_43_, lean_object* v_h_44_){
_start:
{
uint8_t v___x_45_; uint8_t v___x_46_; 
v___x_45_ = lean_byte_array_fget(v_s_41_, v_i_43_);
v___x_46_ = l_Std_Http_URI_isEncodedChar(v_r_42_, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0___boxed(lean_object* v_s_47_, lean_object* v_r_48_, lean_object* v_i_49_, lean_object* v_h_50_){
_start:
{
uint8_t v_res_51_; lean_object* v_r_52_; 
v_res_51_ = l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0(v_s_47_, v_r_48_, v_i_49_, v_h_50_);
lean_dec(v_i_49_);
lean_dec_ref(v_s_47_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedChars(lean_object* v_r_53_, lean_object* v_s_54_){
_start:
{
lean_object* v___f_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
lean_inc_ref(v_s_54_);
v___f_55_ = lean_alloc_closure((void*)(l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0___boxed), 4, 2);
lean_closure_set(v___f_55_, 0, v_s_54_);
lean_closure_set(v___f_55_, 1, v_r_53_);
v___x_56_ = lean_byte_array_size(v_s_54_);
lean_dec_ref(v_s_54_);
v___x_57_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop(v___x_56_, v___f_55_, v___x_56_, lean_box(0));
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedChars___boxed(lean_object* v_r_58_, lean_object* v_s_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_Std_Http_URI_instDecidableIsAllowedEncodedChars(v_r_58_, v_s_59_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0(lean_object* v_s_62_, lean_object* v_r_63_, lean_object* v_i_64_, lean_object* v_h_65_){
_start:
{
uint8_t v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_byte_array_fget(v_s_62_, v_i_64_);
v___x_67_ = l_Std_Http_URI_isEncodedQueryChar(v_r_63_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0___boxed(lean_object* v_s_68_, lean_object* v_r_69_, lean_object* v_i_70_, lean_object* v_h_71_){
_start:
{
uint8_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0(v_s_68_, v_r_69_, v_i_70_, v_h_71_);
lean_dec(v_i_70_);
lean_dec_ref(v_s_68_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars(lean_object* v_r_74_, lean_object* v_s_75_){
_start:
{
lean_object* v___f_76_; lean_object* v___x_77_; uint8_t v___x_78_; 
lean_inc_ref(v_s_75_);
v___f_76_ = lean_alloc_closure((void*)(l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0___boxed), 4, 2);
lean_closure_set(v___f_76_, 0, v_s_75_);
lean_closure_set(v___f_76_, 1, v_r_74_);
v___x_77_ = lean_byte_array_size(v_s_75_);
lean_dec_ref(v_s_75_);
v___x_78_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop(v___x_77_, v___f_76_, v___x_77_, lean_box(0));
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___boxed(lean_object* v_r_79_, lean_object* v_s_80_){
_start:
{
uint8_t v_res_81_; lean_object* v_r_82_; 
v_res_81_ = l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars(v_r_79_, v_s_80_);
v_r_82_ = lean_box(v_res_81_);
return v_r_82_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(lean_object* v_ba_83_, lean_object* v_i_84_){
_start:
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = lean_byte_array_size(v_ba_83_);
v___x_90_ = lean_nat_dec_lt(v_i_84_, v___x_89_);
if (v___x_90_ == 0)
{
uint8_t v___x_91_; 
lean_dec(v_i_84_);
v___x_91_ = 1;
return v___x_91_;
}
else
{
uint8_t v_c_92_; uint8_t v___x_93_; uint8_t v___x_94_; 
v_c_92_ = lean_byte_array_fget(v_ba_83_, v_i_84_);
v___x_93_ = 37;
v___x_94_ = lean_uint8_dec_eq(v_c_92_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(1u);
v___x_96_ = lean_nat_add(v_i_84_, v___x_95_);
lean_dec(v_i_84_);
v_i_84_ = v___x_96_;
goto _start;
}
else
{
lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_98_ = lean_unsigned_to_nat(2u);
v___x_99_ = lean_nat_add(v_i_84_, v___x_98_);
v___x_100_ = lean_nat_dec_lt(v___x_99_, v___x_89_);
if (v___x_100_ == 0)
{
lean_dec(v___x_99_);
lean_dec(v_i_84_);
return v___x_100_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v_d1_103_; uint8_t v_d2_104_; uint8_t v___x_130_; uint8_t v___x_131_; 
v___x_101_ = lean_unsigned_to_nat(1u);
v___x_102_ = lean_nat_add(v_i_84_, v___x_101_);
v_d1_103_ = lean_byte_array_fget(v_ba_83_, v___x_102_);
lean_dec(v___x_102_);
v_d2_104_ = lean_byte_array_fget(v_ba_83_, v___x_99_);
lean_dec(v___x_99_);
v___x_130_ = 48;
v___x_131_ = lean_uint8_dec_le(v___x_130_, v_d1_103_);
if (v___x_131_ == 0)
{
goto v___jp_125_;
}
else
{
uint8_t v___x_132_; uint8_t v___x_133_; 
v___x_132_ = 57;
v___x_133_ = lean_uint8_dec_le(v_d1_103_, v___x_132_);
if (v___x_133_ == 0)
{
goto v___jp_125_;
}
else
{
goto v___jp_115_;
}
}
v___jp_105_:
{
uint8_t v___x_106_; uint8_t v___x_107_; 
v___x_106_ = 65;
v___x_107_ = lean_uint8_dec_le(v___x_106_, v_d2_104_);
if (v___x_107_ == 0)
{
lean_dec(v_i_84_);
return v___x_107_;
}
else
{
uint8_t v___x_108_; uint8_t v___x_109_; 
v___x_108_ = 70;
v___x_109_ = lean_uint8_dec_le(v_d2_104_, v___x_108_);
if (v___x_109_ == 0)
{
lean_dec(v_i_84_);
return v___x_109_;
}
else
{
goto v___jp_85_;
}
}
}
v___jp_110_:
{
uint8_t v___x_111_; uint8_t v___x_112_; 
v___x_111_ = 97;
v___x_112_ = lean_uint8_dec_le(v___x_111_, v_d2_104_);
if (v___x_112_ == 0)
{
goto v___jp_105_;
}
else
{
uint8_t v___x_113_; uint8_t v___x_114_; 
v___x_113_ = 102;
v___x_114_ = lean_uint8_dec_le(v_d2_104_, v___x_113_);
if (v___x_114_ == 0)
{
goto v___jp_105_;
}
else
{
goto v___jp_85_;
}
}
}
v___jp_115_:
{
uint8_t v___x_116_; uint8_t v___x_117_; 
v___x_116_ = 48;
v___x_117_ = lean_uint8_dec_le(v___x_116_, v_d2_104_);
if (v___x_117_ == 0)
{
goto v___jp_110_;
}
else
{
uint8_t v___x_118_; uint8_t v___x_119_; 
v___x_118_ = 57;
v___x_119_ = lean_uint8_dec_le(v_d2_104_, v___x_118_);
if (v___x_119_ == 0)
{
goto v___jp_110_;
}
else
{
goto v___jp_85_;
}
}
}
v___jp_120_:
{
uint8_t v___x_121_; uint8_t v___x_122_; 
v___x_121_ = 65;
v___x_122_ = lean_uint8_dec_le(v___x_121_, v_d1_103_);
if (v___x_122_ == 0)
{
lean_dec(v_i_84_);
return v___x_122_;
}
else
{
uint8_t v___x_123_; uint8_t v___x_124_; 
v___x_123_ = 70;
v___x_124_ = lean_uint8_dec_le(v_d1_103_, v___x_123_);
if (v___x_124_ == 0)
{
lean_dec(v_i_84_);
return v___x_124_;
}
else
{
goto v___jp_115_;
}
}
}
v___jp_125_:
{
uint8_t v___x_126_; uint8_t v___x_127_; 
v___x_126_ = 97;
v___x_127_ = lean_uint8_dec_le(v___x_126_, v_d1_103_);
if (v___x_127_ == 0)
{
goto v___jp_120_;
}
else
{
uint8_t v___x_128_; uint8_t v___x_129_; 
v___x_128_ = 102;
v___x_129_ = lean_uint8_dec_le(v_d1_103_, v___x_128_);
if (v___x_129_ == 0)
{
goto v___jp_120_;
}
else
{
goto v___jp_115_;
}
}
}
}
}
}
v___jp_85_:
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = lean_unsigned_to_nat(3u);
v___x_87_ = lean_nat_add(v_i_84_, v___x_86_);
lean_dec(v_i_84_);
v_i_84_ = v___x_87_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop___boxed(lean_object* v_ba_134_, lean_object* v_i_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(v_ba_134_, v_i_135_);
lean_dec_ref(v_ba_134_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_isValidPercentEncoding(lean_object* v_ba_138_){
_start:
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = lean_unsigned_to_nat(0u);
v___x_140_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(v_ba_138_, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_isValidPercentEncoding___boxed(lean_object* v_ba_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_141_);
lean_dec_ref(v_ba_141_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_hexDigit(uint8_t v_n_144_){
_start:
{
uint8_t v___x_145_; uint8_t v___x_146_; 
v___x_145_ = 10;
v___x_146_ = lean_uint8_dec_lt(v_n_144_, v___x_145_);
if (v___x_146_ == 0)
{
uint8_t v___x_147_; uint8_t v___x_148_; uint8_t v___x_149_; 
v___x_147_ = lean_uint8_sub(v_n_144_, v___x_145_);
v___x_148_ = 65;
v___x_149_ = lean_uint8_add(v___x_147_, v___x_148_);
return v___x_149_;
}
else
{
uint8_t v___x_150_; uint8_t v___x_151_; 
v___x_150_ = 48;
v___x_151_ = lean_uint8_add(v_n_144_, v___x_150_);
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigit___boxed(lean_object* v_n_152_){
_start:
{
uint8_t v_n_boxed_153_; uint8_t v_res_154_; lean_object* v_r_155_; 
v_n_boxed_153_ = lean_unbox(v_n_152_);
v_res_154_ = l_Std_Http_URI_hexDigit(v_n_boxed_153_);
v_r_155_ = lean_box(v_res_154_);
return v_r_155_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f(uint8_t v_c_156_){
_start:
{
uint8_t v___x_179_; uint8_t v___x_180_; 
v___x_179_ = 48;
v___x_180_ = lean_uint8_dec_le(v___x_179_, v_c_156_);
if (v___x_180_ == 0)
{
goto v___jp_169_;
}
else
{
uint8_t v___x_181_; uint8_t v___x_182_; 
v___x_181_ = 57;
v___x_182_ = lean_uint8_dec_le(v_c_156_, v___x_181_);
if (v___x_182_ == 0)
{
goto v___jp_169_;
}
else
{
uint8_t v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_183_ = lean_uint8_sub(v_c_156_, v___x_179_);
v___x_184_ = lean_box(v___x_183_);
v___x_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
return v___x_185_;
}
}
v___jp_157_:
{
uint8_t v___x_158_; uint8_t v___x_159_; 
v___x_158_ = 65;
v___x_159_ = lean_uint8_dec_le(v___x_158_, v_c_156_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; 
v___x_160_ = lean_box(0);
return v___x_160_;
}
else
{
uint8_t v___x_161_; uint8_t v___x_162_; 
v___x_161_ = 70;
v___x_162_ = lean_uint8_dec_le(v_c_156_, v___x_161_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; 
v___x_163_ = lean_box(0);
return v___x_163_;
}
else
{
uint8_t v___x_164_; uint8_t v___x_165_; uint8_t v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_164_ = lean_uint8_sub(v_c_156_, v___x_158_);
v___x_165_ = 10;
v___x_166_ = lean_uint8_add(v___x_164_, v___x_165_);
v___x_167_ = lean_box(v___x_166_);
v___x_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
return v___x_168_;
}
}
}
v___jp_169_:
{
uint8_t v___x_170_; uint8_t v___x_171_; 
v___x_170_ = 97;
v___x_171_ = lean_uint8_dec_le(v___x_170_, v_c_156_);
if (v___x_171_ == 0)
{
goto v___jp_157_;
}
else
{
uint8_t v___x_172_; uint8_t v___x_173_; 
v___x_172_ = 102;
v___x_173_ = lean_uint8_dec_le(v_c_156_, v___x_172_);
if (v___x_173_ == 0)
{
goto v___jp_157_;
}
else
{
uint8_t v___x_174_; uint8_t v___x_175_; uint8_t v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_174_ = lean_uint8_sub(v_c_156_, v___x_170_);
v___x_175_ = 10;
v___x_176_ = lean_uint8_add(v___x_174_, v___x_175_);
v___x_177_ = lean_box(v___x_176_);
v___x_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
return v___x_178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f___boxed(lean_object* v_c_186_){
_start:
{
uint8_t v_c_boxed_187_; lean_object* v_res_188_; 
v_c_boxed_187_ = lean_unbox(v_c_186_);
v_res_188_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v_c_boxed_187_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg(){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_ByteArray_empty;
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg___boxed(lean_object* v___dummy_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Std_Http_URI_EncodedString_empty___redArg();
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty(lean_object* v_r_193_){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l_ByteArray_empty;
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___boxed(lean_object* v_r_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_Std_Http_URI_EncodedString_empty(v_r_195_);
lean_dec_ref(v_r_195_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg(){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_ByteArray_empty;
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg___boxed(lean_object* v___dummy_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Std_Http_URI_EncodedString_instInhabited___redArg();
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited(lean_object* v_r_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_ByteArray_empty;
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___boxed(lean_object* v_r_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Std_Http_URI_EncodedString_instInhabited(v_r_203_);
lean_dec_ref(v_r_203_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg(lean_object* v_s_205_, uint8_t v_c_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = lean_byte_array_push(v_s_205_, v_c_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg___boxed(lean_object* v_s_208_, lean_object* v_c_209_){
_start:
{
uint8_t v_c_boxed_210_; lean_object* v_res_211_; 
v_c_boxed_210_ = lean_unbox(v_c_209_);
v_res_211_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg(v_s_208_, v_c_boxed_210_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push(lean_object* v_r_212_, lean_object* v_s_213_, uint8_t v_c_214_, lean_object* v_h_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = lean_byte_array_push(v_s_213_, v_c_214_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___boxed(lean_object* v_r_217_, lean_object* v_s_218_, lean_object* v_c_219_, lean_object* v_h_220_){
_start:
{
uint8_t v_c_boxed_221_; lean_object* v_res_222_; 
v_c_boxed_221_ = lean_unbox(v_c_219_);
v_res_222_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push(v_r_217_, v_s_218_, v_c_boxed_221_, v_h_220_);
lean_dec_ref(v_r_217_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(uint8_t v_b_223_, lean_object* v_s_224_){
_start:
{
uint8_t v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; uint8_t v___x_228_; uint8_t v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; uint8_t v___x_232_; uint8_t v___x_233_; lean_object* v_ba_234_; 
v___x_225_ = 37;
v___x_226_ = lean_byte_array_push(v_s_224_, v___x_225_);
v___x_227_ = 4;
v___x_228_ = lean_uint8_shift_right(v_b_223_, v___x_227_);
v___x_229_ = l_Std_Http_URI_hexDigit(v___x_228_);
v___x_230_ = lean_byte_array_push(v___x_226_, v___x_229_);
v___x_231_ = 15;
v___x_232_ = lean_uint8_land(v_b_223_, v___x_231_);
v___x_233_ = l_Std_Http_URI_hexDigit(v___x_232_);
v_ba_234_ = lean_byte_array_push(v___x_230_, v___x_233_);
return v_ba_234_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg___boxed(lean_object* v_b_235_, lean_object* v_s_236_){
_start:
{
uint8_t v_b_boxed_237_; lean_object* v_res_238_; 
v_b_boxed_237_ = lean_unbox(v_b_235_);
v_res_238_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v_b_boxed_237_, v_s_236_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex(lean_object* v_r_239_, uint8_t v_b_240_, lean_object* v_s_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v_b_240_, v_s_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___boxed(lean_object* v_r_243_, lean_object* v_b_244_, lean_object* v_s_245_){
_start:
{
uint8_t v_b_boxed_246_; lean_object* v_res_247_; 
v_b_boxed_246_ = lean_unbox(v_b_244_);
v_res_247_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex(v_r_243_, v_b_boxed_246_, v_s_245_);
lean_dec_ref(v_r_243_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(lean_object* v_r_248_, lean_object* v_as_249_, size_t v_i_250_, size_t v_stop_251_, lean_object* v_b_252_){
_start:
{
lean_object* v___y_254_; uint8_t v___x_258_; 
v___x_258_ = lean_usize_dec_eq(v_i_250_, v_stop_251_);
if (v___x_258_ == 0)
{
uint8_t v___x_259_; uint8_t v___x_260_; uint8_t v___x_261_; 
v___x_259_ = lean_byte_array_uget(v_as_249_, v_i_250_);
v___x_260_ = 128;
v___x_261_ = lean_uint8_dec_lt(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
v___x_262_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_259_, v_b_252_);
v___y_254_ = v___x_262_;
goto v___jp_253_;
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_263_ = lean_box(v___x_259_);
lean_inc_ref(v_r_248_);
v___x_264_ = lean_apply_1(v_r_248_, v___x_263_);
v___x_265_ = lean_unbox(v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; 
v___x_266_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_259_, v_b_252_);
v___y_254_ = v___x_266_;
goto v___jp_253_;
}
else
{
lean_object* v___x_267_; 
v___x_267_ = lean_byte_array_push(v_b_252_, v___x_259_);
v___y_254_ = v___x_267_;
goto v___jp_253_;
}
}
}
else
{
lean_dec_ref(v_r_248_);
return v_b_252_;
}
v___jp_253_:
{
size_t v___x_255_; size_t v___x_256_; 
v___x_255_ = ((size_t)1ULL);
v___x_256_ = lean_usize_add(v_i_250_, v___x_255_);
v_i_250_ = v___x_256_;
v_b_252_ = v___y_254_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0___boxed(lean_object* v_r_268_, lean_object* v_as_269_, lean_object* v_i_270_, lean_object* v_stop_271_, lean_object* v_b_272_){
_start:
{
size_t v_i_boxed_273_; size_t v_stop_boxed_274_; lean_object* v_res_275_; 
v_i_boxed_273_ = lean_unbox_usize(v_i_270_);
lean_dec(v_i_270_);
v_stop_boxed_274_ = lean_unbox_usize(v_stop_271_);
lean_dec(v_stop_271_);
v_res_275_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(v_r_268_, v_as_269_, v_i_boxed_273_, v_stop_boxed_274_, v_b_272_);
lean_dec_ref(v_as_269_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encode(lean_object* v_r_276_, lean_object* v_s_277_){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_278_ = l_ByteArray_empty;
v___x_279_ = lean_string_to_utf8(v_s_277_);
v___x_280_ = lean_unsigned_to_nat(0u);
v___x_281_ = lean_byte_array_size(v___x_279_);
v___x_282_ = lean_nat_dec_lt(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
lean_dec_ref(v___x_279_);
lean_dec_ref(v_r_276_);
return v___x_278_;
}
else
{
size_t v___x_283_; size_t v___x_284_; lean_object* v___x_285_; 
v___x_283_ = ((size_t)0ULL);
v___x_284_ = lean_usize_of_nat(v___x_281_);
v___x_285_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(v_r_276_, v___x_279_, v___x_283_, v___x_284_, v___x_278_);
lean_dec_ref(v___x_279_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(lean_object* v_r_286_, lean_object* v_escape_287_, lean_object* v_as_288_, size_t v_i_289_, size_t v_stop_290_, lean_object* v_b_291_){
_start:
{
lean_object* v___y_293_; uint8_t v___x_297_; 
v___x_297_ = lean_usize_dec_eq(v_i_289_, v_stop_290_);
if (v___x_297_ == 0)
{
uint8_t v___x_298_; uint8_t v___x_299_; uint8_t v___x_300_; 
v___x_298_ = lean_byte_array_uget(v_as_288_, v_i_289_);
v___x_299_ = 128;
v___x_300_ = lean_uint8_dec_lt(v___x_298_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; 
v___x_301_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_298_, v_b_291_);
v___y_293_ = v___x_301_;
goto v___jp_292_;
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_box(v___x_298_);
lean_inc_ref(v_r_286_);
v___x_303_ = lean_apply_1(v_r_286_, v___x_302_);
v___x_304_ = lean_unbox(v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
v___x_305_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_298_, v_b_291_);
v___y_293_ = v___x_305_;
goto v___jp_292_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_box(v___x_298_);
lean_inc_ref(v_escape_287_);
v___x_307_ = lean_apply_1(v_escape_287_, v___x_306_);
v___x_308_ = lean_unbox(v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
v___x_309_ = lean_byte_array_push(v_b_291_, v___x_298_);
v___y_293_ = v___x_309_;
goto v___jp_292_;
}
else
{
lean_object* v___x_310_; 
v___x_310_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_298_, v_b_291_);
v___y_293_ = v___x_310_;
goto v___jp_292_;
}
}
}
}
else
{
lean_dec_ref(v_escape_287_);
lean_dec_ref(v_r_286_);
return v_b_291_;
}
v___jp_292_:
{
size_t v___x_294_; size_t v___x_295_; 
v___x_294_ = ((size_t)1ULL);
v___x_295_ = lean_usize_add(v_i_289_, v___x_294_);
v_i_289_ = v___x_295_;
v_b_291_ = v___y_293_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0___boxed(lean_object* v_r_311_, lean_object* v_escape_312_, lean_object* v_as_313_, lean_object* v_i_314_, lean_object* v_stop_315_, lean_object* v_b_316_){
_start:
{
size_t v_i_boxed_317_; size_t v_stop_boxed_318_; lean_object* v_res_319_; 
v_i_boxed_317_ = lean_unbox_usize(v_i_314_);
lean_dec(v_i_314_);
v_stop_boxed_318_ = lean_unbox_usize(v_stop_315_);
lean_dec(v_stop_315_);
v_res_319_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(v_r_311_, v_escape_312_, v_as_313_, v_i_boxed_317_, v_stop_boxed_318_, v_b_316_);
lean_dec_ref(v_as_313_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encodeEscaping(lean_object* v_r_320_, lean_object* v_s_321_, lean_object* v_escape_322_){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_323_ = l_ByteArray_empty;
v___x_324_ = lean_string_to_utf8(v_s_321_);
v___x_325_ = lean_unsigned_to_nat(0u);
v___x_326_ = lean_byte_array_size(v___x_324_);
v___x_327_ = lean_nat_dec_lt(v___x_325_, v___x_326_);
if (v___x_327_ == 0)
{
lean_dec_ref(v___x_324_);
lean_dec_ref(v_escape_322_);
lean_dec_ref(v_r_320_);
return v___x_323_;
}
else
{
size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v___x_328_ = ((size_t)0ULL);
v___x_329_ = lean_usize_of_nat(v___x_326_);
v___x_330_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(v_r_320_, v_escape_322_, v___x_324_, v___x_328_, v___x_329_, v___x_323_);
lean_dec_ref(v___x_324_);
return v___x_330_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(lean_object* v_ba_331_, lean_object* v_r_332_, lean_object* v_n_333_, lean_object* v_i_334_){
_start:
{
lean_object* v_zero_335_; uint8_t v_isZero_336_; 
v_zero_335_ = lean_unsigned_to_nat(0u);
v_isZero_336_ = lean_nat_dec_eq(v_i_334_, v_zero_335_);
if (v_isZero_336_ == 1)
{
lean_dec(v_i_334_);
lean_dec_ref(v_r_332_);
return v_isZero_336_;
}
else
{
lean_object* v_one_337_; lean_object* v_n_338_; lean_object* v___x_339_; lean_object* v___x_340_; uint8_t v___x_341_; uint8_t v___x_342_; 
v_one_337_ = lean_unsigned_to_nat(1u);
v_n_338_ = lean_nat_sub(v_i_334_, v_one_337_);
lean_dec(v_i_334_);
v___x_339_ = lean_nat_add(v_n_338_, v_one_337_);
v___x_340_ = lean_nat_sub(v_n_333_, v___x_339_);
lean_dec(v___x_339_);
v___x_341_ = lean_byte_array_fget(v_ba_331_, v___x_340_);
lean_dec(v___x_340_);
lean_inc_ref(v_r_332_);
v___x_342_ = l_Std_Http_URI_isEncodedChar(v_r_332_, v___x_341_);
if (v___x_342_ == 0)
{
lean_dec(v_n_338_);
lean_dec_ref(v_r_332_);
return v___x_342_;
}
else
{
v_i_334_ = v_n_338_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object* v_ba_344_, lean_object* v_r_345_, lean_object* v_n_346_, lean_object* v_i_347_){
_start:
{
uint8_t v_res_348_; lean_object* v_r_349_; 
v_res_348_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_344_, v_r_345_, v_n_346_, v_i_347_);
lean_dec(v_n_346_);
lean_dec_ref(v_ba_344_);
v_r_349_ = lean_box(v_res_348_);
return v_r_349_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x3f(lean_object* v_r_350_, lean_object* v_ba_351_){
_start:
{
lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_352_ = lean_byte_array_size(v_ba_351_);
v___x_353_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_351_, v_r_350_, v___x_352_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; 
lean_dec_ref(v_ba_351_);
v___x_354_ = lean_box(0);
return v___x_354_;
}
else
{
uint8_t v___x_355_; 
v___x_355_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_351_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; 
lean_dec_ref(v_ba_351_);
v___x_356_ = lean_box(0);
return v___x_356_;
}
else
{
lean_object* v___x_357_; 
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v_ba_351_);
return v___x_357_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(lean_object* v_ba_358_, lean_object* v_r_359_, lean_object* v_n_360_, lean_object* v_i_361_, lean_object* v_a_362_){
_start:
{
uint8_t v___x_363_; 
v___x_363_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_358_, v_r_359_, v_n_360_, v_i_361_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___boxed(lean_object* v_ba_364_, lean_object* v_r_365_, lean_object* v_n_366_, lean_object* v_i_367_, lean_object* v_a_368_){
_start:
{
uint8_t v_res_369_; lean_object* v_r_370_; 
v_res_369_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(v_ba_364_, v_r_365_, v_n_366_, v_i_367_, v_a_368_);
lean_dec(v_n_366_);
lean_dec_ref(v_ba_364_);
v_r_370_ = lean_box(v_res_369_);
return v_r_370_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(lean_object* v_msg_371_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = l_ByteArray_empty;
v___x_373_ = lean_panic_fn_borrowed(v___x_372_, v_msg_371_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0(lean_object* v_r_374_, lean_object* v_msg_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(v_msg_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___boxed(lean_object* v_r_377_, lean_object* v_msg_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0(v_r_377_, v_msg_378_);
lean_dec_ref(v_r_377_);
return v_res_379_;
}
}
static lean_object* _init_l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_383_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__2));
v___x_384_ = lean_unsigned_to_nat(12u);
v___x_385_ = lean_unsigned_to_nat(342u);
v___x_386_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__1));
v___x_387_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0));
v___x_388_ = l_mkPanicMessageWithDecl(v___x_387_, v___x_386_, v___x_385_, v___x_384_, v___x_383_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21(lean_object* v_r_389_, lean_object* v_ba_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v_r_389_, v_ba_390_);
if (lean_obj_tag(v___x_391_) == 0)
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = lean_obj_once(&l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3, &l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3_once, _init_l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3);
v___x_393_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(v___x_392_);
return v___x_393_;
}
else
{
lean_object* v_val_394_; 
v_val_394_ = lean_ctor_get(v___x_391_, 0);
lean_inc(v_val_394_);
lean_dec_ref_known(v___x_391_, 1);
return v_val_394_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x3f(lean_object* v_r_395_, lean_object* v_s_396_){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = lean_string_to_utf8(v_s_396_);
v___x_398_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v_r_395_, v___x_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x21(lean_object* v_r_399_, lean_object* v_s_400_){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_string_to_utf8(v_s_400_);
v___x_402_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v_r_399_, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg(lean_object* v_ba_403_){
_start:
{
lean_inc_ref(v_ba_403_);
return v_ba_403_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg___boxed(lean_object* v_ba_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Std_Http_URI_EncodedString_new___redArg(v_ba_404_);
lean_dec_ref(v_ba_404_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new(lean_object* v_r_406_, lean_object* v_ba_407_, lean_object* v_valid_408_, lean_object* v___validEncoding_409_){
_start:
{
lean_inc_ref(v_ba_407_);
return v_ba_407_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___boxed(lean_object* v_r_410_, lean_object* v_ba_411_, lean_object* v_valid_412_, lean_object* v___validEncoding_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Std_Http_URI_EncodedString_new(v_r_410_, v_ba_411_, v_valid_412_, v___validEncoding_413_);
lean_dec_ref(v_ba_411_);
lean_dec_ref(v_r_410_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___lam__0(lean_object* v_es_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = lean_string_from_utf8_unchecked(v_es_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg(){
_start:
{
lean_object* v___f_419_; 
v___f_419_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instToString___redArg___closed__0));
return v___f_419_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___boxed(lean_object* v___dummy_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Std_Http_URI_EncodedString_instToString___redArg();
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString(lean_object* v_r_422_){
_start:
{
lean_object* v___f_423_; 
v___f_423_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instToString___redArg___closed__0));
return v___f_423_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___boxed(lean_object* v_r_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Std_Http_URI_EncodedString_instToString(v_r_424_);
lean_dec_ref(v_r_424_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(lean_object* v_len_426_, lean_object* v_rawBytes_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_fst_429_; lean_object* v_snd_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_488_; 
v_fst_429_ = lean_ctor_get(v_a_428_, 0);
v_snd_430_ = lean_ctor_get(v_a_428_, 1);
v_isSharedCheck_488_ = !lean_is_exclusive(v_a_428_);
if (v_isSharedCheck_488_ == 0)
{
v___x_432_ = v_a_428_;
v_isShared_433_ = v_isSharedCheck_488_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_snd_430_);
lean_inc(v_fst_429_);
lean_dec(v_a_428_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_488_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
uint8_t v___x_434_; 
v___x_434_ = lean_nat_dec_lt(v_snd_430_, v_len_426_);
if (v___x_434_ == 0)
{
lean_object* v___x_436_; 
if (v_isShared_433_ == 0)
{
v___x_436_ = v___x_432_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_fst_429_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_snd_430_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
else
{
uint8_t v_percent_438_; uint8_t v___x_439_; uint8_t v___x_448_; 
v_percent_438_ = 37;
v___x_439_ = lean_byte_array_fget(v_rawBytes_427_, v_snd_430_);
v___x_448_ = lean_uint8_dec_eq(v___x_439_, v_percent_438_);
if (v___x_448_ == 0)
{
goto v___jp_440_;
}
else
{
lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_449_ = lean_unsigned_to_nat(1u);
v___x_450_ = lean_nat_add(v_snd_430_, v___x_449_);
v___x_451_ = lean_nat_dec_lt(v___x_450_, v_len_426_);
if (v___x_451_ == 0)
{
lean_dec(v___x_450_);
goto v___jp_440_;
}
else
{
uint8_t v___x_452_; lean_object* v___x_453_; 
lean_del_object(v___x_432_);
v___x_452_ = lean_byte_array_fget(v_rawBytes_427_, v___x_450_);
lean_dec(v___x_450_);
v___x_453_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_452_);
if (lean_obj_tag(v___x_453_) == 1)
{
lean_object* v_val_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v_val_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v___x_453_, 1);
v___x_455_ = lean_unsigned_to_nat(2u);
v___x_456_ = lean_nat_add(v_snd_430_, v___x_455_);
v___x_457_ = lean_nat_dec_lt(v___x_456_, v_len_426_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
lean_dec(v_val_454_);
lean_dec(v_snd_430_);
v___x_458_ = lean_byte_array_push(v_fst_429_, v___x_439_);
v___x_459_ = lean_byte_array_push(v___x_458_, v___x_452_);
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___x_456_);
v_a_428_ = v___x_460_;
goto _start;
}
else
{
uint8_t v___x_462_; lean_object* v___x_463_; 
v___x_462_ = lean_byte_array_fget(v_rawBytes_427_, v___x_456_);
lean_dec(v___x_456_);
v___x_463_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_462_);
if (lean_obj_tag(v___x_463_) == 1)
{
lean_object* v_val_464_; uint8_t v___x_465_; uint8_t v___x_466_; uint8_t v___x_467_; uint8_t v___x_468_; uint8_t v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_val_464_ = lean_ctor_get(v___x_463_, 0);
lean_inc(v_val_464_);
lean_dec_ref_known(v___x_463_, 1);
v___x_465_ = 4;
v___x_466_ = lean_unbox(v_val_454_);
lean_dec(v_val_454_);
v___x_467_ = lean_uint8_shift_left(v___x_466_, v___x_465_);
v___x_468_ = lean_unbox(v_val_464_);
lean_dec(v_val_464_);
v___x_469_ = lean_uint8_add(v___x_467_, v___x_468_);
v___x_470_ = lean_byte_array_push(v_fst_429_, v___x_469_);
v___x_471_ = lean_unsigned_to_nat(3u);
v___x_472_ = lean_nat_add(v_snd_430_, v___x_471_);
lean_dec(v_snd_430_);
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_470_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v_a_428_ = v___x_473_;
goto _start;
}
else
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
lean_dec(v___x_463_);
lean_dec(v_val_454_);
v___x_475_ = lean_byte_array_push(v_fst_429_, v___x_439_);
v___x_476_ = lean_byte_array_push(v___x_475_, v___x_452_);
v___x_477_ = lean_byte_array_push(v___x_476_, v___x_462_);
v___x_478_ = lean_unsigned_to_nat(3u);
v___x_479_ = lean_nat_add(v_snd_430_, v___x_478_);
lean_dec(v_snd_430_);
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_477_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
v_a_428_ = v___x_480_;
goto _start;
}
}
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
lean_dec(v___x_453_);
v___x_482_ = lean_byte_array_push(v_fst_429_, v___x_439_);
v___x_483_ = lean_byte_array_push(v___x_482_, v___x_452_);
v___x_484_ = lean_unsigned_to_nat(2u);
v___x_485_ = lean_nat_add(v_snd_430_, v___x_484_);
lean_dec(v_snd_430_);
v___x_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_486_, 0, v___x_483_);
lean_ctor_set(v___x_486_, 1, v___x_485_);
v_a_428_ = v___x_486_;
goto _start;
}
}
}
v___jp_440_:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_441_ = lean_byte_array_push(v_fst_429_, v___x_439_);
v___x_442_ = lean_unsigned_to_nat(1u);
v___x_443_ = lean_nat_add(v_snd_430_, v___x_442_);
lean_dec(v_snd_430_);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v___x_443_);
lean_ctor_set(v___x_432_, 0, v___x_441_);
v___x_445_ = v___x_432_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_441_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_443_);
v___x_445_ = v_reuseFailAlloc_447_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
v_a_428_ = v___x_445_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg___boxed(lean_object* v_len_489_, lean_object* v_rawBytes_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_489_, v_rawBytes_490_, v_a_491_);
lean_dec_ref(v_rawBytes_490_);
lean_dec(v_len_489_);
return v_res_492_;
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0(void){
_start:
{
lean_object* v_i_493_; lean_object* v_decoded_494_; lean_object* v___x_495_; 
v_i_493_ = lean_unsigned_to_nat(0u);
v_decoded_494_ = l_ByteArray_empty;
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v_decoded_494_);
lean_ctor_set(v___x_495_, 1, v_i_493_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(lean_object* v_es_496_){
_start:
{
lean_object* v_len_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v_fst_500_; 
v_len_497_ = lean_byte_array_size(v_es_496_);
v___x_498_ = lean_obj_once(&l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0, &l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0_once, _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0);
v___x_499_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_497_, v_es_496_, v___x_498_);
v_fst_500_ = lean_ctor_get(v___x_499_, 0);
lean_inc(v_fst_500_);
lean_dec_ref(v___x_499_);
return v_fst_500_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___boxed(lean_object* v_es_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_501_);
lean_dec_ref(v_es_501_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes(lean_object* v_r_503_, lean_object* v_es_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___boxed(lean_object* v_r_506_, lean_object* v_es_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes(v_r_506_, v_es_507_);
lean_dec_ref(v_es_507_);
lean_dec_ref(v_r_506_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0(lean_object* v_len_509_, lean_object* v_rawBytes_510_, lean_object* v_inst_511_, lean_object* v_a_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_509_, v_rawBytes_510_, v_a_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___boxed(lean_object* v_len_514_, lean_object* v_rawBytes_515_, lean_object* v_inst_516_, lean_object* v_a_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0(v_len_514_, v_rawBytes_515_, v_inst_516_, v_a_517_);
lean_dec_ref(v_rawBytes_515_);
lean_dec(v_len_514_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg(lean_object* v_es_519_){
_start:
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_519_);
v___x_521_ = lean_string_validate_utf8(v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; 
lean_dec(v___x_520_);
v___x_522_ = lean_box(0);
return v___x_522_;
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_string_from_utf8_unchecked(v___x_520_);
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg___boxed(lean_object* v_es_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_Std_Http_URI_EncodedString_decode___redArg(v_es_525_);
lean_dec_ref(v_es_525_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode(lean_object* v_r_527_, lean_object* v_es_528_){
_start:
{
lean_object* v___x_529_; 
v___x_529_ = l_Std_Http_URI_EncodedString_decode___redArg(v_es_528_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___boxed(lean_object* v_r_530_, lean_object* v_es_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_Http_URI_EncodedString_decode(v_r_530_, v_es_531_);
lean_dec_ref(v_es_531_);
lean_dec_ref(v_r_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg(lean_object* v_es_534_){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_535_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_534_);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = ((lean_object*)(l_Std_Http_URI_EncodedString_decodeLossy___redArg___closed__0));
v___x_538_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_535_, v___x_536_, v___x_537_);
lean_dec(v___x_535_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg___boxed(lean_object* v_es_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_es_539_);
lean_dec_ref(v_es_539_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy(lean_object* v_r_541_, lean_object* v_es_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_es_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___boxed(lean_object* v_r_544_, lean_object* v_es_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Std_Http_URI_EncodedString_decodeLossy(v_r_544_, v_es_545_);
lean_dec_ref(v_es_545_);
lean_dec_ref(v_r_544_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0(lean_object* v_es_547_, lean_object* v_n_548_){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_string_from_utf8_unchecked(v_es_547_);
v___x_550_ = l_String_quote(v___x_549_);
v___x_551_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed(lean_object* v_es_552_, lean_object* v_n_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0(v_es_552_, v_n_553_);
lean_dec(v_n_553_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg(){
_start:
{
lean_object* v___f_557_; 
v___f_557_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_557_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___boxed(lean_object* v___dummy_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Std_Http_URI_EncodedString_instRepr___redArg();
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr(lean_object* v_r_560_){
_start:
{
lean_object* v___f_561_; 
v___f_561_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_561_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___boxed(lean_object* v_r_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_Std_Http_URI_EncodedString_instRepr(v_r_562_);
lean_dec_ref(v_r_562_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg(){
_start:
{
lean_object* v___f_566_; 
v___f_566_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_566_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg___boxed(lean_object* v___dummy_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Std_Http_URI_EncodedString_instBEq___redArg();
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq(lean_object* v_r_569_){
_start:
{
lean_object* v___f_570_; 
v___f_570_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_570_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___boxed(lean_object* v_r_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_Std_Http_URI_EncodedString_instBEq(v_r_571_);
lean_dec_ref(v_r_571_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg(){
_start:
{
lean_object* v___f_575_; 
v___f_575_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_575_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg___boxed(lean_object* v___dummy_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Std_Http_URI_EncodedString_instHashable___redArg();
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable(lean_object* v_r_578_){
_start:
{
lean_object* v___f_579_; 
v___f_579_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_579_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___boxed(lean_object* v_r_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Std_Http_URI_EncodedString_instHashable(v_r_580_);
lean_dec_ref(v_r_580_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg(){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_ByteArray_empty;
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg___boxed(lean_object* v___dummy_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Std_Http_URI_EncodedQueryString_empty___redArg();
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty(lean_object* v_r_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_ByteArray_empty;
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___boxed(lean_object* v_r_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Std_Http_URI_EncodedQueryString_empty(v_r_588_);
lean_dec_ref(v_r_588_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg(){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_ByteArray_empty;
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg___boxed(lean_object* v___dummy_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Std_Http_URI_EncodedQueryString_instInhabited___redArg();
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited(lean_object* v_r_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_ByteArray_empty;
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___boxed(lean_object* v_r_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Std_Http_URI_EncodedQueryString_instInhabited(v_r_596_);
lean_dec_ref(v_r_596_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg(lean_object* v_s_598_, uint8_t v_c_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = lean_byte_array_push(v_s_598_, v_c_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg___boxed(lean_object* v_s_601_, lean_object* v_c_602_){
_start:
{
uint8_t v_c_boxed_603_; lean_object* v_res_604_; 
v_c_boxed_603_ = lean_unbox(v_c_602_);
v_res_604_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg(v_s_601_, v_c_boxed_603_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push(lean_object* v_r_605_, lean_object* v_s_606_, uint8_t v_c_607_, lean_object* v_h_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = lean_byte_array_push(v_s_606_, v_c_607_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___boxed(lean_object* v_r_610_, lean_object* v_s_611_, lean_object* v_c_612_, lean_object* v_h_613_){
_start:
{
uint8_t v_c_boxed_614_; lean_object* v_res_615_; 
v_c_boxed_614_ = lean_unbox(v_c_612_);
v_res_615_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push(v_r_610_, v_s_611_, v_c_boxed_614_, v_h_613_);
lean_dec_ref(v_r_610_);
return v_res_615_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(lean_object* v_ba_616_, lean_object* v_r_617_, lean_object* v_n_618_, lean_object* v_i_619_){
_start:
{
lean_object* v_zero_620_; uint8_t v_isZero_621_; 
v_zero_620_ = lean_unsigned_to_nat(0u);
v_isZero_621_ = lean_nat_dec_eq(v_i_619_, v_zero_620_);
if (v_isZero_621_ == 1)
{
lean_dec(v_i_619_);
lean_dec_ref(v_r_617_);
return v_isZero_621_;
}
else
{
lean_object* v_one_622_; lean_object* v_n_623_; lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v___x_626_; uint8_t v___x_627_; 
v_one_622_ = lean_unsigned_to_nat(1u);
v_n_623_ = lean_nat_sub(v_i_619_, v_one_622_);
lean_dec(v_i_619_);
v___x_624_ = lean_nat_add(v_n_623_, v_one_622_);
v___x_625_ = lean_nat_sub(v_n_618_, v___x_624_);
lean_dec(v___x_624_);
v___x_626_ = lean_byte_array_fget(v_ba_616_, v___x_625_);
lean_dec(v___x_625_);
lean_inc_ref(v_r_617_);
v___x_627_ = l_Std_Http_URI_isEncodedQueryChar(v_r_617_, v___x_626_);
if (v___x_627_ == 0)
{
lean_dec(v_n_623_);
lean_dec_ref(v_r_617_);
return v___x_627_;
}
else
{
v_i_619_ = v_n_623_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object* v_ba_629_, lean_object* v_r_630_, lean_object* v_n_631_, lean_object* v_i_632_){
_start:
{
uint8_t v_res_633_; lean_object* v_r_634_; 
v_res_633_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_629_, v_r_630_, v_n_631_, v_i_632_);
lean_dec(v_n_631_);
lean_dec_ref(v_ba_629_);
v_r_634_ = lean_box(v_res_633_);
return v_r_634_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(lean_object* v_ba_635_, lean_object* v_r_636_){
_start:
{
lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_637_ = lean_byte_array_size(v_ba_635_);
v___x_638_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_635_, v_r_636_, v___x_637_, v___x_637_);
if (v___x_638_ == 0)
{
lean_object* v___x_639_; 
lean_dec_ref(v_ba_635_);
v___x_639_ = lean_box(0);
return v___x_639_;
}
else
{
uint8_t v___x_640_; 
v___x_640_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_635_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; 
lean_dec_ref(v_ba_635_);
v___x_641_ = lean_box(0);
return v___x_641_;
}
else
{
lean_object* v___x_642_; 
v___x_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_642_, 0, v_ba_635_);
return v___x_642_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(lean_object* v_ba_643_, lean_object* v_r_644_, lean_object* v_n_645_, lean_object* v_i_646_, lean_object* v_a_647_){
_start:
{
uint8_t v___x_648_; 
v___x_648_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_643_, v_r_644_, v_n_645_, v_i_646_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___boxed(lean_object* v_ba_649_, lean_object* v_r_650_, lean_object* v_n_651_, lean_object* v_i_652_, lean_object* v_a_653_){
_start:
{
uint8_t v_res_654_; lean_object* v_r_655_; 
v_res_654_ = l___private_Init_Data_Nat_Lemmas_0__Nat_allLTTR_loop___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(v_ba_649_, v_r_650_, v_n_651_, v_i_652_, v_a_653_);
lean_dec(v_n_651_);
lean_dec_ref(v_ba_649_);
v_r_655_ = lean_box(v_res_654_);
return v_r_655_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(lean_object* v_msg_656_){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = l_ByteArray_empty;
v___x_658_ = lean_panic_fn_borrowed(v___x_657_, v_msg_656_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0(lean_object* v_r_659_, lean_object* v_msg_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(v_msg_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___boxed(lean_object* v_r_662_, lean_object* v_msg_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0(v_r_662_, v_msg_663_);
lean_dec_ref(v_r_662_);
return v_res_664_;
}
}
static lean_object* _init_l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_667_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__1));
v___x_668_ = lean_unsigned_to_nat(12u);
v___x_669_ = lean_unsigned_to_nat(474u);
v___x_670_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__0));
v___x_671_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0));
v___x_672_ = l_mkPanicMessageWithDecl(v___x_671_, v___x_670_, v___x_669_, v___x_668_, v___x_667_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(lean_object* v_ba_673_, lean_object* v_r_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v_ba_673_, v_r_674_);
if (lean_obj_tag(v___x_675_) == 0)
{
lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_676_ = lean_obj_once(&l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2, &l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2_once, _init_l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2);
v___x_677_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(v___x_676_);
return v___x_677_;
}
else
{
lean_object* v_val_678_; 
v_val_678_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_val_678_);
lean_dec_ref_known(v___x_675_, 1);
return v_val_678_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x3f(lean_object* v_s_679_, lean_object* v_r_680_){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_681_ = lean_string_to_utf8(v_s_679_);
v___x_682_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v___x_681_, v_r_680_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x21(lean_object* v_s_683_, lean_object* v_r_684_){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_string_to_utf8(v_s_683_);
v___x_686_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(v___x_685_, v_r_684_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg(lean_object* v_ba_687_){
_start:
{
lean_inc_ref(v_ba_687_);
return v_ba_687_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg___boxed(lean_object* v_ba_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Std_Http_URI_EncodedQueryString_new___redArg(v_ba_688_);
lean_dec_ref(v_ba_688_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new(lean_object* v_r_690_, lean_object* v_ba_691_, lean_object* v_valid_692_, lean_object* v___validEncoding_693_){
_start:
{
lean_inc_ref(v_ba_691_);
return v_ba_691_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___boxed(lean_object* v_r_694_, lean_object* v_ba_695_, lean_object* v_valid_696_, lean_object* v___validEncoding_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_Http_URI_EncodedQueryString_new(v_r_694_, v_ba_695_, v_valid_696_, v___validEncoding_697_);
lean_dec_ref(v_ba_695_);
lean_dec_ref(v_r_694_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(uint8_t v_b_699_, lean_object* v_s_700_){
_start:
{
uint8_t v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; uint8_t v___x_704_; uint8_t v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; uint8_t v___x_708_; uint8_t v___x_709_; lean_object* v_ba_710_; 
v___x_701_ = 37;
v___x_702_ = lean_byte_array_push(v_s_700_, v___x_701_);
v___x_703_ = 4;
v___x_704_ = lean_uint8_shift_right(v_b_699_, v___x_703_);
v___x_705_ = l_Std_Http_URI_hexDigit(v___x_704_);
v___x_706_ = lean_byte_array_push(v___x_702_, v___x_705_);
v___x_707_ = 15;
v___x_708_ = lean_uint8_land(v_b_699_, v___x_707_);
v___x_709_ = l_Std_Http_URI_hexDigit(v___x_708_);
v_ba_710_ = lean_byte_array_push(v___x_706_, v___x_709_);
return v_ba_710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg___boxed(lean_object* v_b_711_, lean_object* v_s_712_){
_start:
{
uint8_t v_b_boxed_713_; lean_object* v_res_714_; 
v_b_boxed_713_ = lean_unbox(v_b_711_);
v_res_714_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v_b_boxed_713_, v_s_712_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex(lean_object* v_r_715_, uint8_t v_b_716_, lean_object* v_s_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v_b_716_, v_s_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___boxed(lean_object* v_r_719_, lean_object* v_b_720_, lean_object* v_s_721_){
_start:
{
uint8_t v_b_boxed_722_; lean_object* v_res_723_; 
v_b_boxed_722_ = lean_unbox(v_b_720_);
v_res_723_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex(v_r_719_, v_b_boxed_722_, v_s_721_);
lean_dec_ref(v_r_719_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(lean_object* v_r_724_, lean_object* v_as_725_, size_t v_i_726_, size_t v_stop_727_, lean_object* v_b_728_){
_start:
{
lean_object* v___y_730_; uint8_t v___x_734_; 
v___x_734_ = lean_usize_dec_eq(v_i_726_, v_stop_727_);
if (v___x_734_ == 0)
{
uint8_t v___x_735_; uint8_t v___x_736_; uint8_t v___x_742_; 
v___x_735_ = lean_byte_array_uget(v_as_725_, v_i_726_);
v___x_736_ = 43;
v___x_742_ = lean_uint8_dec_eq(v___x_735_, v___x_736_);
if (v___x_742_ == 0)
{
uint8_t v___x_743_; uint8_t v___x_744_; 
v___x_743_ = 128;
v___x_744_ = lean_uint8_dec_lt(v___x_735_, v___x_743_);
if (v___x_744_ == 0)
{
goto v___jp_737_;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_745_ = lean_box(v___x_735_);
lean_inc_ref(v_r_724_);
v___x_746_ = lean_apply_1(v_r_724_, v___x_745_);
v___x_747_ = lean_unbox(v___x_746_);
if (v___x_747_ == 0)
{
goto v___jp_737_;
}
else
{
lean_object* v___x_748_; 
v___x_748_ = lean_byte_array_push(v_b_728_, v___x_735_);
v___y_730_ = v___x_748_;
goto v___jp_729_;
}
}
}
else
{
lean_object* v___x_749_; 
v___x_749_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v___x_735_, v_b_728_);
v___y_730_ = v___x_749_;
goto v___jp_729_;
}
v___jp_737_:
{
uint8_t v___x_738_; uint8_t v___x_739_; 
v___x_738_ = 32;
v___x_739_ = lean_uint8_dec_eq(v___x_735_, v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; 
v___x_740_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v___x_735_, v_b_728_);
v___y_730_ = v___x_740_;
goto v___jp_729_;
}
else
{
lean_object* v___x_741_; 
v___x_741_ = lean_byte_array_push(v_b_728_, v___x_736_);
v___y_730_ = v___x_741_;
goto v___jp_729_;
}
}
}
else
{
lean_dec_ref(v_r_724_);
return v_b_728_;
}
v___jp_729_:
{
size_t v___x_731_; size_t v___x_732_; 
v___x_731_ = ((size_t)1ULL);
v___x_732_ = lean_usize_add(v_i_726_, v___x_731_);
v_i_726_ = v___x_732_;
v_b_728_ = v___y_730_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0___boxed(lean_object* v_r_750_, lean_object* v_as_751_, lean_object* v_i_752_, lean_object* v_stop_753_, lean_object* v_b_754_){
_start:
{
size_t v_i_boxed_755_; size_t v_stop_boxed_756_; lean_object* v_res_757_; 
v_i_boxed_755_ = lean_unbox_usize(v_i_752_);
lean_dec(v_i_752_);
v_stop_boxed_756_ = lean_unbox_usize(v_stop_753_);
lean_dec(v_stop_753_);
v_res_757_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(v_r_750_, v_as_751_, v_i_boxed_755_, v_stop_boxed_756_, v_b_754_);
lean_dec_ref(v_as_751_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_encode(lean_object* v_s_758_, lean_object* v_r_759_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_760_ = l_ByteArray_empty;
v___x_761_ = lean_string_to_utf8(v_s_758_);
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = lean_byte_array_size(v___x_761_);
v___x_764_ = lean_nat_dec_lt(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_dec_ref(v___x_761_);
lean_dec_ref(v_r_759_);
return v___x_760_;
}
else
{
size_t v___x_765_; size_t v___x_766_; lean_object* v___x_767_; 
v___x_765_ = ((size_t)0ULL);
v___x_766_ = lean_usize_of_nat(v___x_763_);
v___x_767_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(v_r_759_, v___x_761_, v___x_765_, v___x_766_, v___x_760_);
lean_dec_ref(v___x_761_);
return v___x_767_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___redArg(lean_object* v_es_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_string_from_utf8_unchecked(v_es_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString(lean_object* v_r_770_, lean_object* v_es_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = lean_string_from_utf8_unchecked(v_es_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___boxed(lean_object* v_r_773_, lean_object* v_es_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_Std_Http_URI_EncodedQueryString_toString(v_r_773_, v_es_774_);
lean_dec_ref(v_r_773_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(lean_object* v_len_776_, lean_object* v_rawBytes_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_fst_779_; lean_object* v_snd_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_846_; 
v_fst_779_ = lean_ctor_get(v_a_778_, 0);
v_snd_780_ = lean_ctor_get(v_a_778_, 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v_a_778_);
if (v_isSharedCheck_846_ == 0)
{
v___x_782_ = v_a_778_;
v_isShared_783_ = v_isSharedCheck_846_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_snd_780_);
lean_inc(v_fst_779_);
lean_dec(v_a_778_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_846_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
uint8_t v___x_784_; 
v___x_784_ = lean_nat_dec_lt(v_snd_780_, v_len_776_);
if (v___x_784_ == 0)
{
lean_object* v___x_786_; 
if (v_isShared_783_ == 0)
{
v___x_786_ = v___x_782_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_fst_779_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_snd_780_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
else
{
uint8_t v_plus_788_; uint8_t v___x_789_; uint8_t v___x_798_; 
v_plus_788_ = 43;
v___x_789_ = lean_byte_array_fget(v_rawBytes_777_, v_snd_780_);
v___x_798_ = lean_uint8_dec_eq(v___x_789_, v_plus_788_);
if (v___x_798_ == 0)
{
uint8_t v_percent_799_; uint8_t v___x_800_; 
v_percent_799_ = 37;
v___x_800_ = lean_uint8_dec_eq(v___x_789_, v_percent_799_);
if (v___x_800_ == 0)
{
goto v___jp_790_;
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_801_ = lean_unsigned_to_nat(1u);
v___x_802_ = lean_nat_add(v_snd_780_, v___x_801_);
v___x_803_ = lean_nat_dec_lt(v___x_802_, v_len_776_);
if (v___x_803_ == 0)
{
lean_dec(v___x_802_);
goto v___jp_790_;
}
else
{
uint8_t v___x_804_; lean_object* v___x_805_; 
lean_del_object(v___x_782_);
v___x_804_ = lean_byte_array_fget(v_rawBytes_777_, v___x_802_);
lean_dec(v___x_802_);
v___x_805_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_804_);
if (lean_obj_tag(v___x_805_) == 1)
{
lean_object* v_val_806_; lean_object* v___x_807_; lean_object* v___x_808_; uint8_t v___x_809_; 
v_val_806_ = lean_ctor_get(v___x_805_, 0);
lean_inc(v_val_806_);
lean_dec_ref_known(v___x_805_, 1);
v___x_807_ = lean_unsigned_to_nat(2u);
v___x_808_ = lean_nat_add(v_snd_780_, v___x_807_);
v___x_809_ = lean_nat_dec_lt(v___x_808_, v_len_776_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
lean_dec(v_val_806_);
lean_dec(v_snd_780_);
v___x_810_ = lean_byte_array_push(v_fst_779_, v___x_789_);
v___x_811_ = lean_byte_array_push(v___x_810_, v___x_804_);
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
lean_ctor_set(v___x_812_, 1, v___x_808_);
v_a_778_ = v___x_812_;
goto _start;
}
else
{
uint8_t v___x_814_; lean_object* v___x_815_; 
v___x_814_ = lean_byte_array_fget(v_rawBytes_777_, v___x_808_);
lean_dec(v___x_808_);
v___x_815_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_814_);
if (lean_obj_tag(v___x_815_) == 1)
{
lean_object* v_val_816_; uint8_t v___x_817_; uint8_t v___x_818_; uint8_t v___x_819_; uint8_t v___x_820_; uint8_t v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v_val_816_ = lean_ctor_get(v___x_815_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v___x_815_, 1);
v___x_817_ = 4;
v___x_818_ = lean_unbox(v_val_806_);
lean_dec(v_val_806_);
v___x_819_ = lean_uint8_shift_left(v___x_818_, v___x_817_);
v___x_820_ = lean_unbox(v_val_816_);
lean_dec(v_val_816_);
v___x_821_ = lean_uint8_add(v___x_819_, v___x_820_);
v___x_822_ = lean_byte_array_push(v_fst_779_, v___x_821_);
v___x_823_ = lean_unsigned_to_nat(3u);
v___x_824_ = lean_nat_add(v_snd_780_, v___x_823_);
lean_dec(v_snd_780_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_822_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v_a_778_ = v___x_825_;
goto _start;
}
else
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
lean_dec(v___x_815_);
lean_dec(v_val_806_);
v___x_827_ = lean_byte_array_push(v_fst_779_, v___x_789_);
v___x_828_ = lean_byte_array_push(v___x_827_, v___x_804_);
v___x_829_ = lean_byte_array_push(v___x_828_, v___x_814_);
v___x_830_ = lean_unsigned_to_nat(3u);
v___x_831_ = lean_nat_add(v_snd_780_, v___x_830_);
lean_dec(v_snd_780_);
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_829_);
lean_ctor_set(v___x_832_, 1, v___x_831_);
v_a_778_ = v___x_832_;
goto _start;
}
}
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
lean_dec(v___x_805_);
v___x_834_ = lean_byte_array_push(v_fst_779_, v___x_789_);
v___x_835_ = lean_byte_array_push(v___x_834_, v___x_804_);
v___x_836_ = lean_unsigned_to_nat(2u);
v___x_837_ = lean_nat_add(v_snd_780_, v___x_836_);
lean_dec(v_snd_780_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_835_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v_a_778_ = v___x_838_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
lean_del_object(v___x_782_);
v___x_840_ = 32;
v___x_841_ = lean_byte_array_push(v_fst_779_, v___x_840_);
v___x_842_ = lean_unsigned_to_nat(1u);
v___x_843_ = lean_nat_add(v_snd_780_, v___x_842_);
lean_dec(v_snd_780_);
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v___x_841_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v_a_778_ = v___x_844_;
goto _start;
}
v___jp_790_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_791_ = lean_byte_array_push(v_fst_779_, v___x_789_);
v___x_792_ = lean_unsigned_to_nat(1u);
v___x_793_ = lean_nat_add(v_snd_780_, v___x_792_);
lean_dec(v_snd_780_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 1, v___x_793_);
lean_ctor_set(v___x_782_, 0, v___x_791_);
v___x_795_ = v___x_782_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v___x_793_);
v___x_795_ = v_reuseFailAlloc_797_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
v_a_778_ = v___x_795_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg___boxed(lean_object* v_len_847_, lean_object* v_rawBytes_848_, lean_object* v_a_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_847_, v_rawBytes_848_, v_a_849_);
lean_dec_ref(v_rawBytes_848_);
lean_dec(v_len_847_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg(lean_object* v_es_851_){
_start:
{
lean_object* v_len_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v_fst_855_; uint8_t v___x_856_; 
v_len_852_ = lean_byte_array_size(v_es_851_);
v___x_853_ = lean_obj_once(&l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0, &l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0_once, _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0);
v___x_854_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_852_, v_es_851_, v___x_853_);
v_fst_855_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_fst_855_);
lean_dec_ref(v___x_854_);
v___x_856_ = lean_string_validate_utf8(v_fst_855_);
if (v___x_856_ == 0)
{
lean_object* v___x_857_; 
lean_dec(v_fst_855_);
v___x_857_ = lean_box(0);
return v___x_857_;
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = lean_string_from_utf8_unchecked(v_fst_855_);
v___x_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
return v___x_859_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg___boxed(lean_object* v_es_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_es_860_);
lean_dec_ref(v_es_860_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode(lean_object* v_r_862_, lean_object* v_es_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_es_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___boxed(lean_object* v_r_865_, lean_object* v_es_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_Std_Http_URI_EncodedQueryString_decode(v_r_865_, v_es_866_);
lean_dec_ref(v_es_866_);
lean_dec_ref(v_r_865_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0(lean_object* v_len_868_, lean_object* v_rawBytes_869_, lean_object* v_inst_870_, lean_object* v_a_871_){
_start:
{
lean_object* v___x_872_; 
v___x_872_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_868_, v_rawBytes_869_, v_a_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___boxed(lean_object* v_len_873_, lean_object* v_rawBytes_874_, lean_object* v_inst_875_, lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0(v_len_873_, v_rawBytes_874_, v_inst_875_, v_a_876_);
lean_dec_ref(v_rawBytes_874_);
lean_dec(v_len_873_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(lean_object* v_key_878_, lean_object* v_j_879_, uint8_t v_b_880_){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_881_ = lean_string_utf8_byte_size(v_key_878_);
v___x_882_ = lean_unsigned_to_nat(1u);
v___x_883_ = lean_nat_add(v_j_879_, v___x_882_);
v___x_884_ = lean_nat_dec_le(v___x_883_, v___x_881_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; 
lean_dec(v___x_883_);
lean_dec(v_j_879_);
v___x_885_ = lean_box(0);
return v___x_885_;
}
else
{
uint8_t v___x_886_; uint8_t v___x_887_; 
v___x_886_ = lean_string_get_byte_fast(v_key_878_, v_j_879_);
v___x_887_ = lean_uint8_dec_eq(v___x_886_, v_b_880_);
if (v___x_887_ == 0)
{
lean_object* v___x_888_; 
lean_dec(v___x_883_);
v___x_888_ = lean_box(0);
return v___x_888_;
}
else
{
lean_object* v___x_889_; 
v___x_889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_883_);
return v___x_889_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0___boxed(lean_object* v_key_890_, lean_object* v_j_891_, lean_object* v_b_892_){
_start:
{
uint8_t v_b_boxed_893_; lean_object* v_res_894_; 
v_b_boxed_893_ = lean_unbox(v_b_892_);
v_res_894_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_890_, v_j_891_, v_b_boxed_893_);
lean_dec_ref(v_key_890_);
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(lean_object* v_len_898_, lean_object* v_rawBytes_899_, lean_object* v_key_900_, lean_object* v_a_901_){
_start:
{
lean_object* v_snd_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_984_; 
v_snd_902_ = lean_ctor_get(v_a_901_, 1);
v_isSharedCheck_984_ = !lean_is_exclusive(v_a_901_);
if (v_isSharedCheck_984_ == 0)
{
lean_object* v_unused_985_; 
v_unused_985_ = lean_ctor_get(v_a_901_, 0);
lean_dec(v_unused_985_);
v___x_904_ = v_a_901_;
v_isShared_905_ = v_isSharedCheck_984_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_snd_902_);
lean_dec(v_a_901_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_984_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v_fst_906_; lean_object* v_snd_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_983_; 
v_fst_906_ = lean_ctor_get(v_snd_902_, 0);
v_snd_907_ = lean_ctor_get(v_snd_902_, 1);
v_isSharedCheck_983_ = !lean_is_exclusive(v_snd_902_);
if (v_isSharedCheck_983_ == 0)
{
v___x_909_ = v_snd_902_;
v_isShared_910_ = v_isSharedCheck_983_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_snd_907_);
lean_inc(v_fst_906_);
lean_dec(v_snd_902_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_983_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_919_; lean_object* v_fst_921_; lean_object* v_snd_922_; uint8_t v___x_926_; 
v___x_919_ = lean_box(0);
v___x_926_ = lean_nat_dec_lt(v_fst_906_, v_len_898_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___x_928_; 
lean_del_object(v___x_909_);
lean_del_object(v___x_904_);
v___x_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_927_, 0, v_fst_906_);
lean_ctor_set(v___x_927_, 1, v_snd_907_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_919_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
return v___x_928_;
}
else
{
uint8_t v_plus_929_; uint8_t v___x_930_; uint8_t v___x_936_; 
v_plus_929_ = 43;
v___x_930_ = lean_byte_array_fget(v_rawBytes_899_, v_fst_906_);
v___x_936_ = lean_uint8_dec_eq(v___x_930_, v_plus_929_);
if (v___x_936_ == 0)
{
uint8_t v_percent_937_; uint8_t v___x_938_; 
v_percent_937_ = 37;
v___x_938_ = lean_uint8_dec_eq(v___x_930_, v_percent_937_);
if (v___x_938_ == 0)
{
goto v___jp_931_;
}
else
{
lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_939_ = lean_unsigned_to_nat(1u);
v___x_940_ = lean_nat_add(v_fst_906_, v___x_939_);
v___x_941_ = lean_nat_dec_lt(v___x_940_, v_len_898_);
if (v___x_941_ == 0)
{
lean_dec(v___x_940_);
goto v___jp_931_;
}
else
{
uint8_t v___x_942_; lean_object* v___x_943_; 
v___x_942_ = lean_byte_array_fget(v_rawBytes_899_, v___x_940_);
lean_dec(v___x_940_);
v___x_943_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_942_);
if (lean_obj_tag(v___x_943_) == 0)
{
lean_object* v___x_944_; 
lean_inc(v_snd_907_);
v___x_944_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_930_);
if (lean_obj_tag(v___x_944_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_945_; lean_object* v___x_946_; 
v_val_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_val_945_);
lean_dec_ref_known(v___x_944_, 1);
v___x_946_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_val_945_, v___x_942_);
if (lean_obj_tag(v___x_946_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_del_object(v___x_904_);
v_val_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_val_947_);
lean_dec_ref_known(v___x_946_, 1);
v___x_948_ = lean_unsigned_to_nat(2u);
v___x_949_ = lean_nat_add(v_fst_906_, v___x_948_);
lean_dec(v_fst_906_);
v_fst_921_ = v_val_947_;
v_snd_922_ = v___x_949_;
goto v___jp_920_;
}
}
}
else
{
lean_object* v_val_950_; lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; 
v_val_950_ = lean_ctor_get(v___x_943_, 0);
lean_inc(v_val_950_);
lean_dec_ref_known(v___x_943_, 1);
v___x_951_ = lean_unsigned_to_nat(2u);
v___x_952_ = lean_nat_add(v_fst_906_, v___x_951_);
v___x_953_ = lean_nat_dec_lt(v___x_952_, v_len_898_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; 
lean_dec(v_val_950_);
lean_inc(v_snd_907_);
v___x_954_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_930_);
if (lean_obj_tag(v___x_954_) == 0)
{
lean_dec(v___x_952_);
goto v___jp_911_;
}
else
{
lean_object* v_val_955_; lean_object* v___x_956_; 
v_val_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_val_955_);
lean_dec_ref_known(v___x_954_, 1);
v___x_956_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_val_955_, v___x_942_);
if (lean_obj_tag(v___x_956_) == 0)
{
lean_dec(v___x_952_);
goto v___jp_911_;
}
else
{
lean_object* v_val_957_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_dec(v_fst_906_);
lean_del_object(v___x_904_);
v_val_957_ = lean_ctor_get(v___x_956_, 0);
lean_inc(v_val_957_);
lean_dec_ref_known(v___x_956_, 1);
v_fst_921_ = v_val_957_;
v_snd_922_ = v___x_952_;
goto v___jp_920_;
}
}
}
else
{
uint8_t v___x_958_; lean_object* v___x_959_; 
v___x_958_ = lean_byte_array_fget(v_rawBytes_899_, v___x_952_);
lean_dec(v___x_952_);
v___x_959_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_958_);
if (lean_obj_tag(v___x_959_) == 0)
{
lean_object* v___x_960_; 
lean_dec(v_val_950_);
lean_inc(v_snd_907_);
v___x_960_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_930_);
if (lean_obj_tag(v___x_960_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_961_; lean_object* v___x_962_; 
v_val_961_ = lean_ctor_get(v___x_960_, 0);
lean_inc(v_val_961_);
lean_dec_ref_known(v___x_960_, 1);
v___x_962_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_val_961_, v___x_942_);
if (lean_obj_tag(v___x_962_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_963_; lean_object* v___x_964_; 
v_val_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_val_963_);
lean_dec_ref_known(v___x_962_, 1);
v___x_964_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_val_963_, v___x_958_);
if (lean_obj_tag(v___x_964_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_del_object(v___x_904_);
v_val_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v___x_964_, 1);
v___x_966_ = lean_unsigned_to_nat(3u);
v___x_967_ = lean_nat_add(v_fst_906_, v___x_966_);
lean_dec(v_fst_906_);
v_fst_921_ = v_val_965_;
v_snd_922_ = v___x_967_;
goto v___jp_920_;
}
}
}
}
else
{
lean_object* v_val_968_; uint8_t v___x_969_; uint8_t v___x_970_; uint8_t v___x_971_; uint8_t v___x_972_; uint8_t v___x_973_; lean_object* v___x_974_; 
v_val_968_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_val_968_);
lean_dec_ref_known(v___x_959_, 1);
v___x_969_ = 4;
v___x_970_ = lean_unbox(v_val_950_);
lean_dec(v_val_950_);
v___x_971_ = lean_uint8_shift_left(v___x_970_, v___x_969_);
v___x_972_ = lean_unbox(v_val_968_);
lean_dec(v_val_968_);
v___x_973_ = lean_uint8_add(v___x_971_, v___x_972_);
lean_inc(v_snd_907_);
v___x_974_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_973_);
if (lean_obj_tag(v___x_974_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_975_; lean_object* v___x_976_; lean_object* v___x_977_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_del_object(v___x_904_);
v_val_975_ = lean_ctor_get(v___x_974_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v___x_974_, 1);
v___x_976_ = lean_unsigned_to_nat(3u);
v___x_977_ = lean_nat_add(v_fst_906_, v___x_976_);
lean_dec(v_fst_906_);
v_fst_921_ = v_val_975_;
v_snd_922_ = v___x_977_;
goto v___jp_920_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_978_; lean_object* v___x_979_; 
v___x_978_ = 32;
lean_inc(v_snd_907_);
v___x_979_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_978_);
if (lean_obj_tag(v___x_979_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_del_object(v___x_904_);
v_val_980_ = lean_ctor_get(v___x_979_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v___x_979_, 1);
v___x_981_ = lean_unsigned_to_nat(1u);
v___x_982_ = lean_nat_add(v_fst_906_, v___x_981_);
lean_dec(v_fst_906_);
v_fst_921_ = v_val_980_;
v_snd_922_ = v___x_982_;
goto v___jp_920_;
}
}
v___jp_931_:
{
lean_object* v___x_932_; 
lean_inc(v_snd_907_);
v___x_932_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_900_, v_snd_907_, v___x_930_);
if (lean_obj_tag(v___x_932_) == 0)
{
goto v___jp_911_;
}
else
{
lean_object* v_val_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
lean_del_object(v___x_909_);
lean_dec(v_snd_907_);
lean_del_object(v___x_904_);
v_val_933_ = lean_ctor_get(v___x_932_, 0);
lean_inc(v_val_933_);
lean_dec_ref_known(v___x_932_, 1);
v___x_934_ = lean_unsigned_to_nat(1u);
v___x_935_ = lean_nat_add(v_fst_906_, v___x_934_);
lean_dec(v_fst_906_);
v_fst_921_ = v_val_933_;
v_snd_922_ = v___x_935_;
goto v___jp_920_;
}
}
}
v___jp_911_:
{
lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_912_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___closed__0));
if (v_isShared_910_ == 0)
{
v___x_914_ = v___x_909_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_fst_906_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_snd_907_);
v___x_914_ = v_reuseFailAlloc_918_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 1, v___x_914_);
lean_ctor_set(v___x_904_, 0, v___x_912_);
v___x_916_ = v___x_904_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_912_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
v___jp_920_:
{
lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_923_, 0, v_snd_922_);
lean_ctor_set(v___x_923_, 1, v_fst_921_);
v___x_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_924_, 0, v___x_919_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
v_a_901_ = v___x_924_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___boxed(lean_object* v_len_986_, lean_object* v_rawBytes_987_, lean_object* v_key_988_, lean_object* v_a_989_){
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_986_, v_rawBytes_987_, v_key_988_, v_a_989_);
lean_dec_ref(v_key_988_);
lean_dec_ref(v_rawBytes_987_);
lean_dec(v_len_986_);
return v_res_990_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(lean_object* v_es_996_, lean_object* v_key_997_){
_start:
{
lean_object* v_len_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_fst_1001_; 
v_len_998_ = lean_byte_array_size(v_es_996_);
v___x_999_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__1));
v___x_1000_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_998_, v_es_996_, v_key_997_, v___x_999_);
v_fst_1001_ = lean_ctor_get(v___x_1000_, 0);
if (lean_obj_tag(v_fst_1001_) == 0)
{
lean_object* v_snd_1002_; lean_object* v_snd_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; 
v_snd_1002_ = lean_ctor_get(v___x_1000_, 1);
lean_inc(v_snd_1002_);
lean_dec_ref(v___x_1000_);
v_snd_1003_ = lean_ctor_get(v_snd_1002_, 1);
lean_inc(v_snd_1003_);
lean_dec(v_snd_1002_);
v___x_1004_ = lean_string_utf8_byte_size(v_key_997_);
v___x_1005_ = lean_nat_dec_eq(v_snd_1003_, v___x_1004_);
lean_dec(v_snd_1003_);
return v___x_1005_;
}
else
{
lean_object* v_val_1006_; uint8_t v___x_1007_; 
lean_inc_ref(v_fst_1001_);
lean_dec_ref(v___x_1000_);
v_val_1006_ = lean_ctor_get(v_fst_1001_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v_fst_1001_, 1);
v___x_1007_ = lean_unbox(v_val_1006_);
lean_dec(v_val_1006_);
return v___x_1007_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___boxed(lean_object* v_es_1008_, lean_object* v_key_1009_){
_start:
{
uint8_t v_res_1010_; lean_object* v_r_1011_; 
v_res_1010_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_es_1008_, v_key_1009_);
lean_dec_ref(v_key_1009_);
lean_dec_ref(v_es_1008_);
v_r_1011_ = lean_box(v_res_1010_);
return v_r_1011_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo(lean_object* v_r_1012_, lean_object* v_es_1013_, lean_object* v_key_1014_){
_start:
{
uint8_t v___x_1015_; 
v___x_1015_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_es_1013_, v_key_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___boxed(lean_object* v_r_1016_, lean_object* v_es_1017_, lean_object* v_key_1018_){
_start:
{
uint8_t v_res_1019_; lean_object* v_r_1020_; 
v_res_1019_ = l_Std_Http_URI_EncodedQueryString_decodesTo(v_r_1016_, v_es_1017_, v_key_1018_);
lean_dec_ref(v_key_1018_);
lean_dec_ref(v_es_1017_);
lean_dec_ref(v_r_1016_);
v_r_1020_ = lean_box(v_res_1019_);
return v_r_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0(lean_object* v_len_1021_, lean_object* v_rawBytes_1022_, lean_object* v_key_1023_, lean_object* v_inst_1024_, lean_object* v_a_1025_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_1021_, v_rawBytes_1022_, v_key_1023_, v_a_1025_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___boxed(lean_object* v_len_1027_, lean_object* v_rawBytes_1028_, lean_object* v_key_1029_, lean_object* v_inst_1030_, lean_object* v_a_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0(v_len_1027_, v_rawBytes_1028_, v_key_1029_, v_inst_1030_, v_a_1031_);
lean_dec_ref(v_key_1029_);
lean_dec_ref(v_rawBytes_1028_);
lean_dec(v_len_1027_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringEncodedQueryString(lean_object* v_r_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_alloc_closure((void*)(l_Std_Http_URI_EncodedQueryString_toString___boxed), 2, 1);
lean_closure_set(v___x_1034_, 0, v_r_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1036_; 
v___f_1036_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_1036_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg___boxed(lean_object* v___dummy_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Std_Http_URI_instReprEncodedQueryString___redArg();
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString(lean_object* v_r_1039_){
_start:
{
lean_object* v___f_1040_; 
v___f_1040_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_1040_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___boxed(lean_object* v_r_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Std_Http_URI_instReprEncodedQueryString(v_r_1041_);
lean_dec_ref(v_r_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1044_; 
v___f_1044_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_1044_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg___boxed(lean_object* v___dummy_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Std_Http_URI_instBEqEncodedQueryString___redArg();
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString(lean_object* v_r_1047_){
_start:
{
lean_object* v___f_1048_; 
v___f_1048_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_1048_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___boxed(lean_object* v_r_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_Std_Http_URI_instBEqEncodedQueryString(v_r_1049_);
lean_dec_ref(v_r_1049_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1052_; 
v___f_1052_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_1052_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg___boxed(lean_object* v___dummy_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_Std_Http_URI_instHashableEncodedQueryString___redArg();
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString(lean_object* v_r_1055_){
_start:
{
lean_object* v___f_1056_; 
v___f_1056_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___boxed(lean_object* v_r_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Std_Http_URI_instHashableEncodedQueryString(v_r_1057_);
lean_dec_ref(v_r_1057_);
return v_res_1058_;
}
}
static uint64_t _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1065_; uint64_t v___x_1066_; 
v___x_1065_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__0));
v___x_1066_ = lean_byte_array_hash(v___x_1065_);
return v___x_1066_;
}
}
static lean_object* _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2));
v___x_1074_ = lean_byte_array_size(v___x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT uint64_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0(lean_object* v_x_1075_){
_start:
{
if (lean_obj_tag(v_x_1075_) == 0)
{
uint64_t v___x_1076_; 
v___x_1076_ = lean_uint64_once(&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1, &l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1_once, _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1);
return v___x_1076_;
}
else
{
lean_object* v_val_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; lean_object* v___x_1083_; uint64_t v___x_1084_; 
v_val_1077_ = lean_ctor_get(v_x_1075_, 0);
v___x_1078_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2));
v___x_1079_ = lean_unsigned_to_nat(0u);
v___x_1080_ = lean_obj_once(&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3, &l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3_once, _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3);
v___x_1081_ = lean_byte_array_size(v_val_1077_);
v___x_1082_ = 0;
v___x_1083_ = lean_byte_array_copy_slice(v_val_1077_, v___x_1079_, v___x_1078_, v___x_1080_, v___x_1081_, v___x_1082_);
v___x_1084_ = lean_byte_array_hash(v___x_1083_);
lean_dec_ref(v___x_1083_);
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___boxed(lean_object* v_x_1085_){
_start:
{
uint64_t v_res_1086_; lean_object* v_r_1087_; 
v_res_1086_ = l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0(v_x_1085_);
lean_dec(v_x_1085_);
v_r_1087_ = lean_box_uint64(v_res_1086_);
return v_r_1087_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1090_; 
v___f_1090_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0));
return v___f_1090_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___boxed(lean_object* v___dummy_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg();
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString(lean_object* v_r_1093_){
_start:
{
lean_object* v___f_1094_; 
v___f_1094_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0));
return v___f_1094_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___boxed(lean_object* v_r_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Std_Http_URI_instHashableOptionEncodedQueryString(v_r_1095_);
lean_dec_ref(v_r_1095_);
return v_res_1096_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedSegment_encode___lam__0(uint8_t v___y_1097_){
_start:
{
uint8_t v___x_1143_; uint8_t v___x_1144_; 
v___x_1143_ = 48;
v___x_1144_ = lean_uint8_dec_le(v___x_1143_, v___y_1097_);
if (v___x_1144_ == 0)
{
goto v___jp_1138_;
}
else
{
uint8_t v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = 57;
v___x_1146_ = lean_uint8_dec_le(v___y_1097_, v___x_1145_);
if (v___x_1146_ == 0)
{
goto v___jp_1138_;
}
else
{
return v___x_1146_;
}
}
v___jp_1098_:
{
uint8_t v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = 45;
v___x_1100_ = lean_uint8_dec_eq(v___y_1097_, v___x_1099_);
if (v___x_1100_ == 0)
{
uint8_t v___x_1101_; uint8_t v___x_1102_; 
v___x_1101_ = 46;
v___x_1102_ = lean_uint8_dec_eq(v___y_1097_, v___x_1101_);
if (v___x_1102_ == 0)
{
uint8_t v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = 95;
v___x_1104_ = lean_uint8_dec_eq(v___y_1097_, v___x_1103_);
if (v___x_1104_ == 0)
{
uint8_t v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = 126;
v___x_1106_ = lean_uint8_dec_eq(v___y_1097_, v___x_1105_);
if (v___x_1106_ == 0)
{
uint8_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = 33;
v___x_1108_ = lean_uint8_dec_eq(v___y_1097_, v___x_1107_);
if (v___x_1108_ == 0)
{
uint8_t v___x_1109_; uint8_t v___x_1110_; 
v___x_1109_ = 36;
v___x_1110_ = lean_uint8_dec_eq(v___y_1097_, v___x_1109_);
if (v___x_1110_ == 0)
{
uint8_t v___x_1111_; uint8_t v___x_1112_; 
v___x_1111_ = 38;
v___x_1112_ = lean_uint8_dec_eq(v___y_1097_, v___x_1111_);
if (v___x_1112_ == 0)
{
uint8_t v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = 39;
v___x_1114_ = lean_uint8_dec_eq(v___y_1097_, v___x_1113_);
if (v___x_1114_ == 0)
{
uint8_t v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = 40;
v___x_1116_ = lean_uint8_dec_eq(v___y_1097_, v___x_1115_);
if (v___x_1116_ == 0)
{
uint8_t v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = 41;
v___x_1118_ = lean_uint8_dec_eq(v___y_1097_, v___x_1117_);
if (v___x_1118_ == 0)
{
uint8_t v___x_1119_; uint8_t v___x_1120_; 
v___x_1119_ = 42;
v___x_1120_ = lean_uint8_dec_eq(v___y_1097_, v___x_1119_);
if (v___x_1120_ == 0)
{
uint8_t v___x_1121_; uint8_t v___x_1122_; 
v___x_1121_ = 43;
v___x_1122_ = lean_uint8_dec_eq(v___y_1097_, v___x_1121_);
if (v___x_1122_ == 0)
{
uint8_t v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = 44;
v___x_1124_ = lean_uint8_dec_eq(v___y_1097_, v___x_1123_);
if (v___x_1124_ == 0)
{
uint8_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1125_ = 59;
v___x_1126_ = lean_uint8_dec_eq(v___y_1097_, v___x_1125_);
if (v___x_1126_ == 0)
{
uint8_t v___x_1127_; uint8_t v___x_1128_; 
v___x_1127_ = 61;
v___x_1128_ = lean_uint8_dec_eq(v___y_1097_, v___x_1127_);
if (v___x_1128_ == 0)
{
uint8_t v___x_1129_; uint8_t v___x_1130_; 
v___x_1129_ = 58;
v___x_1130_ = lean_uint8_dec_eq(v___y_1097_, v___x_1129_);
if (v___x_1130_ == 0)
{
uint8_t v___x_1131_; uint8_t v___x_1132_; 
v___x_1131_ = 64;
v___x_1132_ = lean_uint8_dec_eq(v___y_1097_, v___x_1131_);
return v___x_1132_;
}
else
{
return v___x_1130_;
}
}
else
{
return v___x_1128_;
}
}
else
{
return v___x_1126_;
}
}
else
{
return v___x_1124_;
}
}
else
{
return v___x_1122_;
}
}
else
{
return v___x_1120_;
}
}
else
{
return v___x_1118_;
}
}
else
{
return v___x_1116_;
}
}
else
{
return v___x_1114_;
}
}
else
{
return v___x_1112_;
}
}
else
{
return v___x_1110_;
}
}
else
{
return v___x_1108_;
}
}
else
{
return v___x_1106_;
}
}
else
{
return v___x_1104_;
}
}
else
{
return v___x_1102_;
}
}
else
{
return v___x_1100_;
}
}
v___jp_1133_:
{
uint8_t v___x_1134_; uint8_t v___x_1135_; 
v___x_1134_ = 65;
v___x_1135_ = lean_uint8_dec_le(v___x_1134_, v___y_1097_);
if (v___x_1135_ == 0)
{
goto v___jp_1098_;
}
else
{
uint8_t v___x_1136_; uint8_t v___x_1137_; 
v___x_1136_ = 90;
v___x_1137_ = lean_uint8_dec_le(v___y_1097_, v___x_1136_);
if (v___x_1137_ == 0)
{
goto v___jp_1098_;
}
else
{
return v___x_1137_;
}
}
}
v___jp_1138_:
{
uint8_t v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = 97;
v___x_1140_ = lean_uint8_dec_le(v___x_1139_, v___y_1097_);
if (v___x_1140_ == 0)
{
goto v___jp_1133_;
}
else
{
uint8_t v___x_1141_; uint8_t v___x_1142_; 
v___x_1141_ = 122;
v___x_1142_ = lean_uint8_dec_le(v___y_1097_, v___x_1141_);
if (v___x_1142_ == 0)
{
goto v___jp_1133_;
}
else
{
return v___x_1142_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode___lam__0___boxed(lean_object* v___y_1147_){
_start:
{
uint8_t v___y_265__boxed_1148_; uint8_t v_res_1149_; lean_object* v_r_1150_; 
v___y_265__boxed_1148_ = lean_unbox(v___y_1147_);
v_res_1149_ = l_Std_Http_URI_EncodedSegment_encode___lam__0(v___y_265__boxed_1148_);
v_r_1150_ = lean_box(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode(lean_object* v_s_1152_){
_start:
{
lean_object* v___f_1153_; lean_object* v___x_1154_; 
v___f_1153_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1154_ = l_Std_Http_URI_EncodedString_encode(v___f_1153_, v_s_1152_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object* v_ba_1155_){
_start:
{
lean_object* v___f_1156_; lean_object* v___x_1157_; 
v___f_1156_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1157_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1156_, v_ba_1155_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x21(lean_object* v_ba_1158_){
_start:
{
lean_object* v___f_1159_; lean_object* v___x_1160_; 
v___f_1159_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1160_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1159_, v_ba_1158_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode(lean_object* v_segment_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Std_Http_URI_EncodedString_decode___redArg(v_segment_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode___boxed(lean_object* v_segment_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_Std_Http_URI_EncodedSegment_decode(v_segment_1163_);
lean_dec_ref(v_segment_1163_);
return v_res_1164_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedFragment_encode___lam__0(uint8_t v___y_1165_){
_start:
{
uint8_t v___x_1215_; uint8_t v___x_1216_; 
v___x_1215_ = 48;
v___x_1216_ = lean_uint8_dec_le(v___x_1215_, v___y_1165_);
if (v___x_1216_ == 0)
{
goto v___jp_1210_;
}
else
{
uint8_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = 57;
v___x_1218_ = lean_uint8_dec_le(v___y_1165_, v___x_1217_);
if (v___x_1218_ == 0)
{
goto v___jp_1210_;
}
else
{
return v___x_1218_;
}
}
v___jp_1166_:
{
uint8_t v___x_1167_; uint8_t v___x_1168_; 
v___x_1167_ = 45;
v___x_1168_ = lean_uint8_dec_eq(v___y_1165_, v___x_1167_);
if (v___x_1168_ == 0)
{
uint8_t v___x_1169_; uint8_t v___x_1170_; 
v___x_1169_ = 46;
v___x_1170_ = lean_uint8_dec_eq(v___y_1165_, v___x_1169_);
if (v___x_1170_ == 0)
{
uint8_t v___x_1171_; uint8_t v___x_1172_; 
v___x_1171_ = 95;
v___x_1172_ = lean_uint8_dec_eq(v___y_1165_, v___x_1171_);
if (v___x_1172_ == 0)
{
uint8_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1173_ = 126;
v___x_1174_ = lean_uint8_dec_eq(v___y_1165_, v___x_1173_);
if (v___x_1174_ == 0)
{
uint8_t v___x_1175_; uint8_t v___x_1176_; 
v___x_1175_ = 33;
v___x_1176_ = lean_uint8_dec_eq(v___y_1165_, v___x_1175_);
if (v___x_1176_ == 0)
{
uint8_t v___x_1177_; uint8_t v___x_1178_; 
v___x_1177_ = 36;
v___x_1178_ = lean_uint8_dec_eq(v___y_1165_, v___x_1177_);
if (v___x_1178_ == 0)
{
uint8_t v___x_1179_; uint8_t v___x_1180_; 
v___x_1179_ = 38;
v___x_1180_ = lean_uint8_dec_eq(v___y_1165_, v___x_1179_);
if (v___x_1180_ == 0)
{
uint8_t v___x_1181_; uint8_t v___x_1182_; 
v___x_1181_ = 39;
v___x_1182_ = lean_uint8_dec_eq(v___y_1165_, v___x_1181_);
if (v___x_1182_ == 0)
{
uint8_t v___x_1183_; uint8_t v___x_1184_; 
v___x_1183_ = 40;
v___x_1184_ = lean_uint8_dec_eq(v___y_1165_, v___x_1183_);
if (v___x_1184_ == 0)
{
uint8_t v___x_1185_; uint8_t v___x_1186_; 
v___x_1185_ = 41;
v___x_1186_ = lean_uint8_dec_eq(v___y_1165_, v___x_1185_);
if (v___x_1186_ == 0)
{
uint8_t v___x_1187_; uint8_t v___x_1188_; 
v___x_1187_ = 42;
v___x_1188_ = lean_uint8_dec_eq(v___y_1165_, v___x_1187_);
if (v___x_1188_ == 0)
{
uint8_t v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = 43;
v___x_1190_ = lean_uint8_dec_eq(v___y_1165_, v___x_1189_);
if (v___x_1190_ == 0)
{
uint8_t v___x_1191_; uint8_t v___x_1192_; 
v___x_1191_ = 44;
v___x_1192_ = lean_uint8_dec_eq(v___y_1165_, v___x_1191_);
if (v___x_1192_ == 0)
{
uint8_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = 59;
v___x_1194_ = lean_uint8_dec_eq(v___y_1165_, v___x_1193_);
if (v___x_1194_ == 0)
{
uint8_t v___x_1195_; uint8_t v___x_1196_; 
v___x_1195_ = 61;
v___x_1196_ = lean_uint8_dec_eq(v___y_1165_, v___x_1195_);
if (v___x_1196_ == 0)
{
uint8_t v___x_1197_; uint8_t v___x_1198_; 
v___x_1197_ = 58;
v___x_1198_ = lean_uint8_dec_eq(v___y_1165_, v___x_1197_);
if (v___x_1198_ == 0)
{
uint8_t v___x_1199_; uint8_t v___x_1200_; 
v___x_1199_ = 64;
v___x_1200_ = lean_uint8_dec_eq(v___y_1165_, v___x_1199_);
if (v___x_1200_ == 0)
{
uint8_t v___x_1201_; uint8_t v___x_1202_; 
v___x_1201_ = 47;
v___x_1202_ = lean_uint8_dec_eq(v___y_1165_, v___x_1201_);
if (v___x_1202_ == 0)
{
uint8_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = 63;
v___x_1204_ = lean_uint8_dec_eq(v___y_1165_, v___x_1203_);
return v___x_1204_;
}
else
{
return v___x_1202_;
}
}
else
{
return v___x_1200_;
}
}
else
{
return v___x_1198_;
}
}
else
{
return v___x_1196_;
}
}
else
{
return v___x_1194_;
}
}
else
{
return v___x_1192_;
}
}
else
{
return v___x_1190_;
}
}
else
{
return v___x_1188_;
}
}
else
{
return v___x_1186_;
}
}
else
{
return v___x_1184_;
}
}
else
{
return v___x_1182_;
}
}
else
{
return v___x_1180_;
}
}
else
{
return v___x_1178_;
}
}
else
{
return v___x_1176_;
}
}
else
{
return v___x_1174_;
}
}
else
{
return v___x_1172_;
}
}
else
{
return v___x_1170_;
}
}
else
{
return v___x_1168_;
}
}
v___jp_1205_:
{
uint8_t v___x_1206_; uint8_t v___x_1207_; 
v___x_1206_ = 65;
v___x_1207_ = lean_uint8_dec_le(v___x_1206_, v___y_1165_);
if (v___x_1207_ == 0)
{
goto v___jp_1166_;
}
else
{
uint8_t v___x_1208_; uint8_t v___x_1209_; 
v___x_1208_ = 90;
v___x_1209_ = lean_uint8_dec_le(v___y_1165_, v___x_1208_);
if (v___x_1209_ == 0)
{
goto v___jp_1166_;
}
else
{
return v___x_1209_;
}
}
}
v___jp_1210_:
{
uint8_t v___x_1211_; uint8_t v___x_1212_; 
v___x_1211_ = 97;
v___x_1212_ = lean_uint8_dec_le(v___x_1211_, v___y_1165_);
if (v___x_1212_ == 0)
{
goto v___jp_1205_;
}
else
{
uint8_t v___x_1213_; uint8_t v___x_1214_; 
v___x_1213_ = 122;
v___x_1214_ = lean_uint8_dec_le(v___y_1165_, v___x_1213_);
if (v___x_1214_ == 0)
{
goto v___jp_1205_;
}
else
{
return v___x_1214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode___lam__0___boxed(lean_object* v___y_1219_){
_start:
{
uint8_t v___y_289__boxed_1220_; uint8_t v_res_1221_; lean_object* v_r_1222_; 
v___y_289__boxed_1220_ = lean_unbox(v___y_1219_);
v_res_1221_ = l_Std_Http_URI_EncodedFragment_encode___lam__0(v___y_289__boxed_1220_);
v_r_1222_ = lean_box(v_res_1221_);
return v_r_1222_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode(lean_object* v_s_1224_){
_start:
{
lean_object* v___f_1225_; lean_object* v___x_1226_; 
v___f_1225_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1226_ = l_Std_Http_URI_EncodedString_encode(v___f_1225_, v_s_1224_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(lean_object* v_ba_1227_){
_start:
{
lean_object* v___f_1228_; lean_object* v___x_1229_; 
v___f_1228_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1229_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1228_, v_ba_1227_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x21(lean_object* v_ba_1230_){
_start:
{
lean_object* v___f_1231_; lean_object* v___x_1232_; 
v___f_1231_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1232_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1231_, v_ba_1230_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode(lean_object* v_fragment_1233_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Std_Http_URI_EncodedString_decode___redArg(v_fragment_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode___boxed(lean_object* v_fragment_1235_){
_start:
{
lean_object* v_res_1236_; 
v_res_1236_ = l_Std_Http_URI_EncodedFragment_decode(v_fragment_1235_);
lean_dec_ref(v_fragment_1235_);
return v_res_1236_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedUserInfo_encode___lam__0(uint8_t v___y_1237_){
_start:
{
uint8_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = 48;
v___x_1282_ = lean_uint8_dec_le(v___x_1281_, v___y_1237_);
if (v___x_1282_ == 0)
{
goto v___jp_1276_;
}
else
{
uint8_t v___x_1283_; uint8_t v___x_1284_; 
v___x_1283_ = 57;
v___x_1284_ = lean_uint8_dec_le(v___y_1237_, v___x_1283_);
if (v___x_1284_ == 0)
{
goto v___jp_1276_;
}
else
{
return v___x_1284_;
}
}
v___jp_1238_:
{
uint8_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 45;
v___x_1240_ = lean_uint8_dec_eq(v___y_1237_, v___x_1239_);
if (v___x_1240_ == 0)
{
uint8_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = 46;
v___x_1242_ = lean_uint8_dec_eq(v___y_1237_, v___x_1241_);
if (v___x_1242_ == 0)
{
uint8_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = 95;
v___x_1244_ = lean_uint8_dec_eq(v___y_1237_, v___x_1243_);
if (v___x_1244_ == 0)
{
uint8_t v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = 126;
v___x_1246_ = lean_uint8_dec_eq(v___y_1237_, v___x_1245_);
if (v___x_1246_ == 0)
{
uint8_t v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = 33;
v___x_1248_ = lean_uint8_dec_eq(v___y_1237_, v___x_1247_);
if (v___x_1248_ == 0)
{
uint8_t v___x_1249_; uint8_t v___x_1250_; 
v___x_1249_ = 36;
v___x_1250_ = lean_uint8_dec_eq(v___y_1237_, v___x_1249_);
if (v___x_1250_ == 0)
{
uint8_t v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = 38;
v___x_1252_ = lean_uint8_dec_eq(v___y_1237_, v___x_1251_);
if (v___x_1252_ == 0)
{
uint8_t v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = 39;
v___x_1254_ = lean_uint8_dec_eq(v___y_1237_, v___x_1253_);
if (v___x_1254_ == 0)
{
uint8_t v___x_1255_; uint8_t v___x_1256_; 
v___x_1255_ = 40;
v___x_1256_ = lean_uint8_dec_eq(v___y_1237_, v___x_1255_);
if (v___x_1256_ == 0)
{
uint8_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = 41;
v___x_1258_ = lean_uint8_dec_eq(v___y_1237_, v___x_1257_);
if (v___x_1258_ == 0)
{
uint8_t v___x_1259_; uint8_t v___x_1260_; 
v___x_1259_ = 42;
v___x_1260_ = lean_uint8_dec_eq(v___y_1237_, v___x_1259_);
if (v___x_1260_ == 0)
{
uint8_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1261_ = 43;
v___x_1262_ = lean_uint8_dec_eq(v___y_1237_, v___x_1261_);
if (v___x_1262_ == 0)
{
uint8_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = 44;
v___x_1264_ = lean_uint8_dec_eq(v___y_1237_, v___x_1263_);
if (v___x_1264_ == 0)
{
uint8_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = 59;
v___x_1266_ = lean_uint8_dec_eq(v___y_1237_, v___x_1265_);
if (v___x_1266_ == 0)
{
uint8_t v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = 61;
v___x_1268_ = lean_uint8_dec_eq(v___y_1237_, v___x_1267_);
if (v___x_1268_ == 0)
{
uint8_t v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = 58;
v___x_1270_ = lean_uint8_dec_eq(v___y_1237_, v___x_1269_);
return v___x_1270_;
}
else
{
return v___x_1268_;
}
}
else
{
return v___x_1266_;
}
}
else
{
return v___x_1264_;
}
}
else
{
return v___x_1262_;
}
}
else
{
return v___x_1260_;
}
}
else
{
return v___x_1258_;
}
}
else
{
return v___x_1256_;
}
}
else
{
return v___x_1254_;
}
}
else
{
return v___x_1252_;
}
}
else
{
return v___x_1250_;
}
}
else
{
return v___x_1248_;
}
}
else
{
return v___x_1246_;
}
}
else
{
return v___x_1244_;
}
}
else
{
return v___x_1242_;
}
}
else
{
return v___x_1240_;
}
}
v___jp_1271_:
{
uint8_t v___x_1272_; uint8_t v___x_1273_; 
v___x_1272_ = 65;
v___x_1273_ = lean_uint8_dec_le(v___x_1272_, v___y_1237_);
if (v___x_1273_ == 0)
{
goto v___jp_1238_;
}
else
{
uint8_t v___x_1274_; uint8_t v___x_1275_; 
v___x_1274_ = 90;
v___x_1275_ = lean_uint8_dec_le(v___y_1237_, v___x_1274_);
if (v___x_1275_ == 0)
{
goto v___jp_1238_;
}
else
{
return v___x_1275_;
}
}
}
v___jp_1276_:
{
uint8_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = 97;
v___x_1278_ = lean_uint8_dec_le(v___x_1277_, v___y_1237_);
if (v___x_1278_ == 0)
{
goto v___jp_1271_;
}
else
{
uint8_t v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = 122;
v___x_1280_ = lean_uint8_dec_le(v___y_1237_, v___x_1279_);
if (v___x_1280_ == 0)
{
goto v___jp_1271_;
}
else
{
return v___x_1280_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode___lam__0___boxed(lean_object* v___y_1285_){
_start:
{
uint8_t v___y_253__boxed_1286_; uint8_t v_res_1287_; lean_object* v_r_1288_; 
v___y_253__boxed_1286_ = lean_unbox(v___y_1285_);
v_res_1287_ = l_Std_Http_URI_EncodedUserInfo_encode___lam__0(v___y_253__boxed_1286_);
v_r_1288_ = lean_box(v_res_1287_);
return v_r_1288_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode(lean_object* v_s_1290_){
_start:
{
lean_object* v___f_1291_; lean_object* v___x_1292_; 
v___f_1291_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1292_ = l_Std_Http_URI_EncodedString_encode(v___f_1291_, v_s_1290_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(lean_object* v_ba_1293_){
_start:
{
lean_object* v___f_1294_; lean_object* v___x_1295_; 
v___f_1294_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1295_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1294_, v_ba_1293_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x21(lean_object* v_ba_1296_){
_start:
{
lean_object* v___f_1297_; lean_object* v___x_1298_; 
v___f_1297_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1298_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1297_, v_ba_1296_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode(lean_object* v_userInfo_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = l_Std_Http_URI_EncodedString_decode___redArg(v_userInfo_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode___boxed(lean_object* v_userInfo_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_Std_Http_URI_EncodedUserInfo_decode(v_userInfo_1301_);
lean_dec_ref(v_userInfo_1301_);
return v_res_1302_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_encode___lam__0(uint8_t v___y_1303_){
_start:
{
uint8_t v___x_1360_; uint8_t v___x_1361_; 
v___x_1360_ = 48;
v___x_1361_ = lean_uint8_dec_le(v___x_1360_, v___y_1303_);
if (v___x_1361_ == 0)
{
goto v___jp_1355_;
}
else
{
uint8_t v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = 57;
v___x_1363_ = lean_uint8_dec_le(v___y_1303_, v___x_1362_);
if (v___x_1363_ == 0)
{
goto v___jp_1355_;
}
else
{
goto v___jp_1304_;
}
}
v___jp_1304_:
{
uint8_t v___x_1305_; uint8_t v___x_1306_; 
v___x_1305_ = 38;
v___x_1306_ = lean_uint8_dec_eq(v___y_1303_, v___x_1305_);
if (v___x_1306_ == 0)
{
uint8_t v___x_1307_; uint8_t v___x_1308_; 
v___x_1307_ = 61;
v___x_1308_ = lean_uint8_dec_eq(v___y_1303_, v___x_1307_);
if (v___x_1308_ == 0)
{
uint8_t v___x_1309_; 
v___x_1309_ = 1;
return v___x_1309_;
}
else
{
return v___x_1306_;
}
}
else
{
uint8_t v___x_1310_; 
v___x_1310_ = 0;
return v___x_1310_;
}
}
v___jp_1311_:
{
uint8_t v___x_1312_; uint8_t v___x_1313_; 
v___x_1312_ = 45;
v___x_1313_ = lean_uint8_dec_eq(v___y_1303_, v___x_1312_);
if (v___x_1313_ == 0)
{
uint8_t v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = 46;
v___x_1315_ = lean_uint8_dec_eq(v___y_1303_, v___x_1314_);
if (v___x_1315_ == 0)
{
uint8_t v___x_1316_; uint8_t v___x_1317_; 
v___x_1316_ = 95;
v___x_1317_ = lean_uint8_dec_eq(v___y_1303_, v___x_1316_);
if (v___x_1317_ == 0)
{
uint8_t v___x_1318_; uint8_t v___x_1319_; 
v___x_1318_ = 126;
v___x_1319_ = lean_uint8_dec_eq(v___y_1303_, v___x_1318_);
if (v___x_1319_ == 0)
{
uint8_t v___x_1320_; uint8_t v___x_1321_; 
v___x_1320_ = 33;
v___x_1321_ = lean_uint8_dec_eq(v___y_1303_, v___x_1320_);
if (v___x_1321_ == 0)
{
uint8_t v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = 36;
v___x_1323_ = lean_uint8_dec_eq(v___y_1303_, v___x_1322_);
if (v___x_1323_ == 0)
{
uint8_t v___x_1324_; uint8_t v___x_1325_; 
v___x_1324_ = 38;
v___x_1325_ = lean_uint8_dec_eq(v___y_1303_, v___x_1324_);
if (v___x_1325_ == 0)
{
uint8_t v___x_1326_; uint8_t v___x_1327_; 
v___x_1326_ = 39;
v___x_1327_ = lean_uint8_dec_eq(v___y_1303_, v___x_1326_);
if (v___x_1327_ == 0)
{
uint8_t v___x_1328_; uint8_t v___x_1329_; 
v___x_1328_ = 40;
v___x_1329_ = lean_uint8_dec_eq(v___y_1303_, v___x_1328_);
if (v___x_1329_ == 0)
{
uint8_t v___x_1330_; uint8_t v___x_1331_; 
v___x_1330_ = 41;
v___x_1331_ = lean_uint8_dec_eq(v___y_1303_, v___x_1330_);
if (v___x_1331_ == 0)
{
uint8_t v___x_1332_; uint8_t v___x_1333_; 
v___x_1332_ = 42;
v___x_1333_ = lean_uint8_dec_eq(v___y_1303_, v___x_1332_);
if (v___x_1333_ == 0)
{
uint8_t v___x_1334_; uint8_t v___x_1335_; 
v___x_1334_ = 43;
v___x_1335_ = lean_uint8_dec_eq(v___y_1303_, v___x_1334_);
if (v___x_1335_ == 0)
{
uint8_t v___x_1336_; uint8_t v___x_1337_; 
v___x_1336_ = 44;
v___x_1337_ = lean_uint8_dec_eq(v___y_1303_, v___x_1336_);
if (v___x_1337_ == 0)
{
uint8_t v___x_1338_; uint8_t v___x_1339_; 
v___x_1338_ = 59;
v___x_1339_ = lean_uint8_dec_eq(v___y_1303_, v___x_1338_);
if (v___x_1339_ == 0)
{
uint8_t v___x_1340_; uint8_t v___x_1341_; 
v___x_1340_ = 61;
v___x_1341_ = lean_uint8_dec_eq(v___y_1303_, v___x_1340_);
if (v___x_1341_ == 0)
{
uint8_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = 58;
v___x_1343_ = lean_uint8_dec_eq(v___y_1303_, v___x_1342_);
if (v___x_1343_ == 0)
{
uint8_t v___x_1344_; uint8_t v___x_1345_; 
v___x_1344_ = 64;
v___x_1345_ = lean_uint8_dec_eq(v___y_1303_, v___x_1344_);
if (v___x_1345_ == 0)
{
uint8_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = 47;
v___x_1347_ = lean_uint8_dec_eq(v___y_1303_, v___x_1346_);
if (v___x_1347_ == 0)
{
uint8_t v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = 63;
v___x_1349_ = lean_uint8_dec_eq(v___y_1303_, v___x_1348_);
if (v___x_1349_ == 0)
{
return v___x_1349_;
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
}
v___jp_1350_:
{
uint8_t v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = 65;
v___x_1352_ = lean_uint8_dec_le(v___x_1351_, v___y_1303_);
if (v___x_1352_ == 0)
{
goto v___jp_1311_;
}
else
{
uint8_t v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = 90;
v___x_1354_ = lean_uint8_dec_le(v___y_1303_, v___x_1353_);
if (v___x_1354_ == 0)
{
goto v___jp_1311_;
}
else
{
goto v___jp_1304_;
}
}
}
v___jp_1355_:
{
uint8_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1356_ = 97;
v___x_1357_ = lean_uint8_dec_le(v___x_1356_, v___y_1303_);
if (v___x_1357_ == 0)
{
goto v___jp_1350_;
}
else
{
uint8_t v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = 122;
v___x_1359_ = lean_uint8_dec_le(v___y_1303_, v___x_1358_);
if (v___x_1359_ == 0)
{
goto v___jp_1350_;
}
else
{
goto v___jp_1304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode___lam__0___boxed(lean_object* v___y_1364_){
_start:
{
uint8_t v___y_625__boxed_1365_; uint8_t v_res_1366_; lean_object* v_r_1367_; 
v___y_625__boxed_1365_ = lean_unbox(v___y_1364_);
v_res_1366_ = l_Std_Http_URI_EncodedQueryParam_encode___lam__0(v___y_625__boxed_1365_);
v_r_1367_ = lean_box(v_res_1366_);
return v_r_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode(lean_object* v_s_1369_){
_start:
{
lean_object* v___f_1370_; lean_object* v_encoded_1371_; 
v___f_1370_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_encode___closed__0));
v_encoded_1371_ = l_Std_Http_URI_EncodedQueryString_encode(v_s_1369_, v___f_1370_);
return v_encoded_1371_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0(uint8_t v___y_1372_){
_start:
{
uint8_t v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = 48;
v___x_1428_ = lean_uint8_dec_le(v___x_1427_, v___y_1372_);
if (v___x_1428_ == 0)
{
goto v___jp_1422_;
}
else
{
uint8_t v___x_1429_; uint8_t v___x_1430_; 
v___x_1429_ = 57;
v___x_1430_ = lean_uint8_dec_le(v___y_1372_, v___x_1429_);
if (v___x_1430_ == 0)
{
goto v___jp_1422_;
}
else
{
goto v___jp_1373_;
}
}
v___jp_1373_:
{
uint8_t v___x_1374_; uint8_t v___x_1375_; 
v___x_1374_ = 38;
v___x_1375_ = lean_uint8_dec_eq(v___y_1372_, v___x_1374_);
if (v___x_1375_ == 0)
{
uint8_t v___x_1376_; 
v___x_1376_ = 1;
return v___x_1376_;
}
else
{
uint8_t v___x_1377_; 
v___x_1377_ = 0;
return v___x_1377_;
}
}
v___jp_1378_:
{
uint8_t v___x_1379_; uint8_t v___x_1380_; 
v___x_1379_ = 45;
v___x_1380_ = lean_uint8_dec_eq(v___y_1372_, v___x_1379_);
if (v___x_1380_ == 0)
{
uint8_t v___x_1381_; uint8_t v___x_1382_; 
v___x_1381_ = 46;
v___x_1382_ = lean_uint8_dec_eq(v___y_1372_, v___x_1381_);
if (v___x_1382_ == 0)
{
uint8_t v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = 95;
v___x_1384_ = lean_uint8_dec_eq(v___y_1372_, v___x_1383_);
if (v___x_1384_ == 0)
{
uint8_t v___x_1385_; uint8_t v___x_1386_; 
v___x_1385_ = 126;
v___x_1386_ = lean_uint8_dec_eq(v___y_1372_, v___x_1385_);
if (v___x_1386_ == 0)
{
uint8_t v___x_1387_; uint8_t v___x_1388_; 
v___x_1387_ = 33;
v___x_1388_ = lean_uint8_dec_eq(v___y_1372_, v___x_1387_);
if (v___x_1388_ == 0)
{
uint8_t v___x_1389_; uint8_t v___x_1390_; 
v___x_1389_ = 36;
v___x_1390_ = lean_uint8_dec_eq(v___y_1372_, v___x_1389_);
if (v___x_1390_ == 0)
{
uint8_t v___x_1391_; uint8_t v___x_1392_; 
v___x_1391_ = 38;
v___x_1392_ = lean_uint8_dec_eq(v___y_1372_, v___x_1391_);
if (v___x_1392_ == 0)
{
uint8_t v___x_1393_; uint8_t v___x_1394_; 
v___x_1393_ = 39;
v___x_1394_ = lean_uint8_dec_eq(v___y_1372_, v___x_1393_);
if (v___x_1394_ == 0)
{
uint8_t v___x_1395_; uint8_t v___x_1396_; 
v___x_1395_ = 40;
v___x_1396_ = lean_uint8_dec_eq(v___y_1372_, v___x_1395_);
if (v___x_1396_ == 0)
{
uint8_t v___x_1397_; uint8_t v___x_1398_; 
v___x_1397_ = 41;
v___x_1398_ = lean_uint8_dec_eq(v___y_1372_, v___x_1397_);
if (v___x_1398_ == 0)
{
uint8_t v___x_1399_; uint8_t v___x_1400_; 
v___x_1399_ = 42;
v___x_1400_ = lean_uint8_dec_eq(v___y_1372_, v___x_1399_);
if (v___x_1400_ == 0)
{
uint8_t v___x_1401_; uint8_t v___x_1402_; 
v___x_1401_ = 43;
v___x_1402_ = lean_uint8_dec_eq(v___y_1372_, v___x_1401_);
if (v___x_1402_ == 0)
{
uint8_t v___x_1403_; uint8_t v___x_1404_; 
v___x_1403_ = 44;
v___x_1404_ = lean_uint8_dec_eq(v___y_1372_, v___x_1403_);
if (v___x_1404_ == 0)
{
uint8_t v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = 59;
v___x_1406_ = lean_uint8_dec_eq(v___y_1372_, v___x_1405_);
if (v___x_1406_ == 0)
{
uint8_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1407_ = 61;
v___x_1408_ = lean_uint8_dec_eq(v___y_1372_, v___x_1407_);
if (v___x_1408_ == 0)
{
uint8_t v___x_1409_; uint8_t v___x_1410_; 
v___x_1409_ = 58;
v___x_1410_ = lean_uint8_dec_eq(v___y_1372_, v___x_1409_);
if (v___x_1410_ == 0)
{
uint8_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1411_ = 64;
v___x_1412_ = lean_uint8_dec_eq(v___y_1372_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1413_ = 47;
v___x_1414_ = lean_uint8_dec_eq(v___y_1372_, v___x_1413_);
if (v___x_1414_ == 0)
{
uint8_t v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = 63;
v___x_1416_ = lean_uint8_dec_eq(v___y_1372_, v___x_1415_);
if (v___x_1416_ == 0)
{
return v___x_1416_;
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
else
{
goto v___jp_1373_;
}
}
v___jp_1417_:
{
uint8_t v___x_1418_; uint8_t v___x_1419_; 
v___x_1418_ = 65;
v___x_1419_ = lean_uint8_dec_le(v___x_1418_, v___y_1372_);
if (v___x_1419_ == 0)
{
goto v___jp_1378_;
}
else
{
uint8_t v___x_1420_; uint8_t v___x_1421_; 
v___x_1420_ = 90;
v___x_1421_ = lean_uint8_dec_le(v___y_1372_, v___x_1420_);
if (v___x_1421_ == 0)
{
goto v___jp_1378_;
}
else
{
goto v___jp_1373_;
}
}
}
v___jp_1422_:
{
uint8_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = 97;
v___x_1424_ = lean_uint8_dec_le(v___x_1423_, v___y_1372_);
if (v___x_1424_ == 0)
{
goto v___jp_1417_;
}
else
{
uint8_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1425_ = 122;
v___x_1426_ = lean_uint8_dec_le(v___y_1372_, v___x_1425_);
if (v___x_1426_ == 0)
{
goto v___jp_1417_;
}
else
{
goto v___jp_1373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0___boxed(lean_object* v___y_1431_){
_start:
{
uint8_t v___y_322__boxed_1432_; uint8_t v_res_1433_; lean_object* v_r_1434_; 
v___y_322__boxed_1432_ = lean_unbox(v___y_1431_);
v_res_1433_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0(v___y_322__boxed_1432_);
v_r_1434_ = lean_box(v_res_1433_);
return v_r_1434_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(lean_object* v_ba_1436_){
_start:
{
lean_object* v___f_1437_; lean_object* v___x_1438_; 
v___f_1437_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1438_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v_ba_1436_, v___f_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x21(lean_object* v_ba_1439_){
_start:
{
lean_object* v___f_1440_; lean_object* v___x_1441_; 
v___f_1440_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1441_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(v_ba_1439_, v___f_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_fromString_x3f(lean_object* v_s_1442_){
_start:
{
lean_object* v___f_1443_; lean_object* v___x_1444_; 
v___f_1443_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1444_ = l_Std_Http_URI_EncodedQueryString_ofString_x3f(v_s_1442_, v___f_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode(lean_object* v_param_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_param_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode___boxed(lean_object* v_param_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l_Std_Http_URI_EncodedQueryParam_decode(v_param_1447_);
lean_dec_ref(v_param_1447_);
return v_res_1448_;
}
}
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Bitwise(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lossy(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal_Char(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_URI_Encoding(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Bitwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_URI_Encoding(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Bitwise(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lossy(uint8_t builtin);
lean_object* initialize_Std_Http_Internal_Char(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_URI_Encoding(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Bitwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lossy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Encoding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_URI_Encoding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_URI_Encoding(builtin);
}
#ifdef __cplusplus
}
#endif
