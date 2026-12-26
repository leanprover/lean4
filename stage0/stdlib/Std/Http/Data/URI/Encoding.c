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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_nat_log2(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Nat_allLTTR_split___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v___f_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; 
lean_inc_ref(v_s_54_);
v___f_55_ = lean_alloc_closure((void*)(l_Std_Http_URI_instDecidableIsAllowedEncodedChars___lam__0___boxed), 4, 2);
lean_closure_set(v___f_55_, 0, v_s_54_);
lean_closure_set(v___f_55_, 1, v_r_53_);
v___x_56_ = lean_byte_array_size(v_s_54_);
lean_dec_ref(v_s_54_);
v___x_57_ = lean_nat_log2(v___x_56_);
v___x_58_ = lean_unsigned_to_nat(0u);
v___x_59_ = l_Nat_allLTTR_split___redArg(v___f_55_, v___x_57_, v___x_56_, v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedChars___boxed(lean_object* v_r_60_, lean_object* v_s_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = l_Std_Http_URI_instDecidableIsAllowedEncodedChars(v_r_60_, v_s_61_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0(lean_object* v_s_64_, lean_object* v_r_65_, lean_object* v_i_66_, lean_object* v_h_67_){
_start:
{
uint8_t v___x_68_; uint8_t v___x_69_; 
v___x_68_ = lean_byte_array_fget(v_s_64_, v_i_66_);
v___x_69_ = l_Std_Http_URI_isEncodedQueryChar(v_r_65_, v___x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0___boxed(lean_object* v_s_70_, lean_object* v_r_71_, lean_object* v_i_72_, lean_object* v_h_73_){
_start:
{
uint8_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0(v_s_70_, v_r_71_, v_i_72_, v_h_73_);
lean_dec(v_i_72_);
lean_dec_ref(v_s_70_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars(lean_object* v_r_76_, lean_object* v_s_77_){
_start:
{
lean_object* v___f_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
lean_inc_ref(v_s_77_);
v___f_78_ = lean_alloc_closure((void*)(l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___lam__0___boxed), 4, 2);
lean_closure_set(v___f_78_, 0, v_s_77_);
lean_closure_set(v___f_78_, 1, v_r_76_);
v___x_79_ = lean_byte_array_size(v_s_77_);
lean_dec_ref(v_s_77_);
v___x_80_ = lean_nat_log2(v___x_79_);
v___x_81_ = lean_unsigned_to_nat(0u);
v___x_82_ = l_Nat_allLTTR_split___redArg(v___f_78_, v___x_80_, v___x_79_, v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars___boxed(lean_object* v_r_83_, lean_object* v_s_84_){
_start:
{
uint8_t v_res_85_; lean_object* v_r_86_; 
v_res_85_ = l_Std_Http_URI_instDecidableIsAllowedEncodedQueryChars(v_r_83_, v_s_84_);
v_r_86_ = lean_box(v_res_85_);
return v_r_86_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(lean_object* v_ba_87_, lean_object* v_i_88_){
_start:
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = lean_byte_array_size(v_ba_87_);
v___x_94_ = lean_nat_dec_lt(v_i_88_, v___x_93_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; 
lean_dec(v_i_88_);
v___x_95_ = 1;
return v___x_95_;
}
else
{
uint8_t v_c_96_; uint8_t v___x_97_; uint8_t v___x_98_; 
v_c_96_ = lean_byte_array_fget(v_ba_87_, v_i_88_);
v___x_97_ = 37;
v___x_98_ = lean_uint8_dec_eq(v_c_96_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = lean_unsigned_to_nat(1u);
v___x_100_ = lean_nat_add(v_i_88_, v___x_99_);
lean_dec(v_i_88_);
v_i_88_ = v___x_100_;
goto _start;
}
else
{
lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(2u);
v___x_103_ = lean_nat_add(v_i_88_, v___x_102_);
v___x_104_ = lean_nat_dec_lt(v___x_103_, v___x_93_);
if (v___x_104_ == 0)
{
lean_dec(v___x_103_);
lean_dec(v_i_88_);
return v___x_104_;
}
else
{
lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v_d1_107_; uint8_t v_d2_108_; uint8_t v___x_134_; uint8_t v___x_135_; 
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_add(v_i_88_, v___x_105_);
v_d1_107_ = lean_byte_array_fget(v_ba_87_, v___x_106_);
lean_dec(v___x_106_);
v_d2_108_ = lean_byte_array_fget(v_ba_87_, v___x_103_);
lean_dec(v___x_103_);
v___x_134_ = 48;
v___x_135_ = lean_uint8_dec_le(v___x_134_, v_d1_107_);
if (v___x_135_ == 0)
{
goto v___jp_129_;
}
else
{
uint8_t v___x_136_; uint8_t v___x_137_; 
v___x_136_ = 57;
v___x_137_ = lean_uint8_dec_le(v_d1_107_, v___x_136_);
if (v___x_137_ == 0)
{
goto v___jp_129_;
}
else
{
goto v___jp_119_;
}
}
v___jp_109_:
{
uint8_t v___x_110_; uint8_t v___x_111_; 
v___x_110_ = 65;
v___x_111_ = lean_uint8_dec_le(v___x_110_, v_d2_108_);
if (v___x_111_ == 0)
{
lean_dec(v_i_88_);
return v___x_111_;
}
else
{
uint8_t v___x_112_; uint8_t v___x_113_; 
v___x_112_ = 70;
v___x_113_ = lean_uint8_dec_le(v_d2_108_, v___x_112_);
if (v___x_113_ == 0)
{
lean_dec(v_i_88_);
return v___x_113_;
}
else
{
goto v___jp_89_;
}
}
}
v___jp_114_:
{
uint8_t v___x_115_; uint8_t v___x_116_; 
v___x_115_ = 97;
v___x_116_ = lean_uint8_dec_le(v___x_115_, v_d2_108_);
if (v___x_116_ == 0)
{
goto v___jp_109_;
}
else
{
uint8_t v___x_117_; uint8_t v___x_118_; 
v___x_117_ = 102;
v___x_118_ = lean_uint8_dec_le(v_d2_108_, v___x_117_);
if (v___x_118_ == 0)
{
goto v___jp_109_;
}
else
{
goto v___jp_89_;
}
}
}
v___jp_119_:
{
uint8_t v___x_120_; uint8_t v___x_121_; 
v___x_120_ = 48;
v___x_121_ = lean_uint8_dec_le(v___x_120_, v_d2_108_);
if (v___x_121_ == 0)
{
goto v___jp_114_;
}
else
{
uint8_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 57;
v___x_123_ = lean_uint8_dec_le(v_d2_108_, v___x_122_);
if (v___x_123_ == 0)
{
goto v___jp_114_;
}
else
{
goto v___jp_89_;
}
}
}
v___jp_124_:
{
uint8_t v___x_125_; uint8_t v___x_126_; 
v___x_125_ = 65;
v___x_126_ = lean_uint8_dec_le(v___x_125_, v_d1_107_);
if (v___x_126_ == 0)
{
lean_dec(v_i_88_);
return v___x_126_;
}
else
{
uint8_t v___x_127_; uint8_t v___x_128_; 
v___x_127_ = 70;
v___x_128_ = lean_uint8_dec_le(v_d1_107_, v___x_127_);
if (v___x_128_ == 0)
{
lean_dec(v_i_88_);
return v___x_128_;
}
else
{
goto v___jp_119_;
}
}
}
v___jp_129_:
{
uint8_t v___x_130_; uint8_t v___x_131_; 
v___x_130_ = 97;
v___x_131_ = lean_uint8_dec_le(v___x_130_, v_d1_107_);
if (v___x_131_ == 0)
{
goto v___jp_124_;
}
else
{
uint8_t v___x_132_; uint8_t v___x_133_; 
v___x_132_ = 102;
v___x_133_ = lean_uint8_dec_le(v_d1_107_, v___x_132_);
if (v___x_133_ == 0)
{
goto v___jp_124_;
}
else
{
goto v___jp_119_;
}
}
}
}
}
}
v___jp_89_:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(3u);
v___x_91_ = lean_nat_add(v_i_88_, v___x_90_);
lean_dec(v_i_88_);
v_i_88_ = v___x_91_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop___boxed(lean_object* v_ba_138_, lean_object* v_i_139_){
_start:
{
uint8_t v_res_140_; lean_object* v_r_141_; 
v_res_140_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(v_ba_138_, v_i_139_);
lean_dec_ref(v_ba_138_);
v_r_141_ = lean_box(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_isValidPercentEncoding(lean_object* v_ba_142_){
_start:
{
lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_isValidPercentEncoding_loop(v_ba_142_, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_isValidPercentEncoding___boxed(lean_object* v_ba_145_){
_start:
{
uint8_t v_res_146_; lean_object* v_r_147_; 
v_res_146_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_145_);
lean_dec_ref(v_ba_145_);
v_r_147_ = lean_box(v_res_146_);
return v_r_147_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_hexDigit(uint8_t v_n_148_){
_start:
{
uint8_t v___x_149_; uint8_t v___x_150_; 
v___x_149_ = 10;
v___x_150_ = lean_uint8_dec_lt(v_n_148_, v___x_149_);
if (v___x_150_ == 0)
{
uint8_t v___x_151_; uint8_t v___x_152_; uint8_t v___x_153_; 
v___x_151_ = lean_uint8_sub(v_n_148_, v___x_149_);
v___x_152_ = 65;
v___x_153_ = lean_uint8_add(v___x_151_, v___x_152_);
return v___x_153_;
}
else
{
uint8_t v___x_154_; uint8_t v___x_155_; 
v___x_154_ = 48;
v___x_155_ = lean_uint8_add(v_n_148_, v___x_154_);
return v___x_155_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigit___boxed(lean_object* v_n_156_){
_start:
{
uint8_t v_n_boxed_157_; uint8_t v_res_158_; lean_object* v_r_159_; 
v_n_boxed_157_ = lean_unbox(v_n_156_);
v_res_158_ = l_Std_Http_URI_hexDigit(v_n_boxed_157_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f(uint8_t v_c_160_){
_start:
{
uint8_t v___x_183_; uint8_t v___x_184_; 
v___x_183_ = 48;
v___x_184_ = lean_uint8_dec_le(v___x_183_, v_c_160_);
if (v___x_184_ == 0)
{
goto v___jp_173_;
}
else
{
uint8_t v___x_185_; uint8_t v___x_186_; 
v___x_185_ = 57;
v___x_186_ = lean_uint8_dec_le(v_c_160_, v___x_185_);
if (v___x_186_ == 0)
{
goto v___jp_173_;
}
else
{
uint8_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_187_ = lean_uint8_sub(v_c_160_, v___x_183_);
v___x_188_ = lean_box(v___x_187_);
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
return v___x_189_;
}
}
v___jp_161_:
{
uint8_t v___x_162_; uint8_t v___x_163_; 
v___x_162_ = 65;
v___x_163_ = lean_uint8_dec_le(v___x_162_, v_c_160_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; 
v___x_164_ = lean_box(0);
return v___x_164_;
}
else
{
uint8_t v___x_165_; uint8_t v___x_166_; 
v___x_165_ = 70;
v___x_166_ = lean_uint8_dec_le(v_c_160_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
v___x_167_ = lean_box(0);
return v___x_167_;
}
else
{
uint8_t v___x_168_; uint8_t v___x_169_; uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_168_ = lean_uint8_sub(v_c_160_, v___x_162_);
v___x_169_ = 10;
v___x_170_ = lean_uint8_add(v___x_168_, v___x_169_);
v___x_171_ = lean_box(v___x_170_);
v___x_172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
return v___x_172_;
}
}
}
v___jp_173_:
{
uint8_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = 97;
v___x_175_ = lean_uint8_dec_le(v___x_174_, v_c_160_);
if (v___x_175_ == 0)
{
goto v___jp_161_;
}
else
{
uint8_t v___x_176_; uint8_t v___x_177_; 
v___x_176_ = 102;
v___x_177_ = lean_uint8_dec_le(v_c_160_, v___x_176_);
if (v___x_177_ == 0)
{
goto v___jp_161_;
}
else
{
uint8_t v___x_178_; uint8_t v___x_179_; uint8_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_178_ = lean_uint8_sub(v_c_160_, v___x_174_);
v___x_179_ = 10;
v___x_180_ = lean_uint8_add(v___x_178_, v___x_179_);
v___x_181_ = lean_box(v___x_180_);
v___x_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
return v___x_182_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_hexDigitToUInt8_x3f___boxed(lean_object* v_c_190_){
_start:
{
uint8_t v_c_boxed_191_; lean_object* v_res_192_; 
v_c_boxed_191_ = lean_unbox(v_c_190_);
v_res_192_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v_c_boxed_191_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg(){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = l_ByteArray_empty;
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___redArg___boxed(lean_object* v___dummy_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_Std_Http_URI_EncodedString_empty___redArg();
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty(lean_object* v_r_197_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_ByteArray_empty;
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_empty___boxed(lean_object* v_r_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Std_Http_URI_EncodedString_empty(v_r_199_);
lean_dec_ref(v_r_199_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg(){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_ByteArray_empty;
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___redArg___boxed(lean_object* v___dummy_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Std_Http_URI_EncodedString_instInhabited___redArg();
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited(lean_object* v_r_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_ByteArray_empty;
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instInhabited___boxed(lean_object* v_r_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Std_Http_URI_EncodedString_instInhabited(v_r_207_);
lean_dec_ref(v_r_207_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg(lean_object* v_s_209_, uint8_t v_c_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = lean_byte_array_push(v_s_209_, v_c_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg___boxed(lean_object* v_s_212_, lean_object* v_c_213_){
_start:
{
uint8_t v_c_boxed_214_; lean_object* v_res_215_; 
v_c_boxed_214_ = lean_unbox(v_c_213_);
v_res_215_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___redArg(v_s_212_, v_c_boxed_214_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push(lean_object* v_r_216_, lean_object* v_s_217_, uint8_t v_c_218_, lean_object* v_h_219_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_byte_array_push(v_s_217_, v_c_218_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push___boxed(lean_object* v_r_221_, lean_object* v_s_222_, lean_object* v_c_223_, lean_object* v_h_224_){
_start:
{
uint8_t v_c_boxed_225_; lean_object* v_res_226_; 
v_c_boxed_225_ = lean_unbox(v_c_223_);
v_res_226_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_push(v_r_221_, v_s_222_, v_c_boxed_225_, v_h_224_);
lean_dec_ref(v_r_221_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(uint8_t v_b_227_, lean_object* v_s_228_){
_start:
{
uint8_t v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; uint8_t v___x_232_; uint8_t v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; uint8_t v___x_236_; uint8_t v___x_237_; lean_object* v_ba_238_; 
v___x_229_ = 37;
v___x_230_ = lean_byte_array_push(v_s_228_, v___x_229_);
v___x_231_ = 4;
v___x_232_ = lean_uint8_shift_right(v_b_227_, v___x_231_);
v___x_233_ = l_Std_Http_URI_hexDigit(v___x_232_);
v___x_234_ = lean_byte_array_push(v___x_230_, v___x_233_);
v___x_235_ = 15;
v___x_236_ = lean_uint8_land(v_b_227_, v___x_235_);
v___x_237_ = l_Std_Http_URI_hexDigit(v___x_236_);
v_ba_238_ = lean_byte_array_push(v___x_234_, v___x_237_);
return v_ba_238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg___boxed(lean_object* v_b_239_, lean_object* v_s_240_){
_start:
{
uint8_t v_b_boxed_241_; lean_object* v_res_242_; 
v_b_boxed_241_ = lean_unbox(v_b_239_);
v_res_242_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v_b_boxed_241_, v_s_240_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex(lean_object* v_r_243_, uint8_t v_b_244_, lean_object* v_s_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v_b_244_, v_s_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___boxed(lean_object* v_r_247_, lean_object* v_b_248_, lean_object* v_s_249_){
_start:
{
uint8_t v_b_boxed_250_; lean_object* v_res_251_; 
v_b_boxed_250_ = lean_unbox(v_b_248_);
v_res_251_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex(v_r_247_, v_b_boxed_250_, v_s_249_);
lean_dec_ref(v_r_247_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(lean_object* v_r_252_, lean_object* v_as_253_, size_t v_i_254_, size_t v_stop_255_, lean_object* v_b_256_){
_start:
{
lean_object* v___y_258_; uint8_t v___x_262_; 
v___x_262_ = lean_usize_dec_eq(v_i_254_, v_stop_255_);
if (v___x_262_ == 0)
{
uint8_t v___x_263_; uint8_t v___x_264_; uint8_t v___x_265_; 
v___x_263_ = lean_byte_array_uget(v_as_253_, v_i_254_);
v___x_264_ = 128;
v___x_265_ = lean_uint8_dec_lt(v___x_263_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; 
v___x_266_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_263_, v_b_256_);
v___y_258_ = v___x_266_;
goto v___jp_257_;
}
else
{
lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_267_ = lean_box(v___x_263_);
lean_inc_ref(v_r_252_);
v___x_268_ = lean_apply_1(v_r_252_, v___x_267_);
v___x_269_ = lean_unbox(v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_263_, v_b_256_);
v___y_258_ = v___x_270_;
goto v___jp_257_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = lean_byte_array_push(v_b_256_, v___x_263_);
v___y_258_ = v___x_271_;
goto v___jp_257_;
}
}
}
else
{
lean_dec_ref(v_r_252_);
return v_b_256_;
}
v___jp_257_:
{
size_t v___x_259_; size_t v___x_260_; 
v___x_259_ = ((size_t)1ULL);
v___x_260_ = lean_usize_add(v_i_254_, v___x_259_);
v_i_254_ = v___x_260_;
v_b_256_ = v___y_258_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0___boxed(lean_object* v_r_272_, lean_object* v_as_273_, lean_object* v_i_274_, lean_object* v_stop_275_, lean_object* v_b_276_){
_start:
{
size_t v_i_boxed_277_; size_t v_stop_boxed_278_; lean_object* v_res_279_; 
v_i_boxed_277_ = lean_unbox_usize(v_i_274_);
lean_dec(v_i_274_);
v_stop_boxed_278_ = lean_unbox_usize(v_stop_275_);
lean_dec(v_stop_275_);
v_res_279_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(v_r_272_, v_as_273_, v_i_boxed_277_, v_stop_boxed_278_, v_b_276_);
lean_dec_ref(v_as_273_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encode(lean_object* v_r_280_, lean_object* v_s_281_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_282_ = l_ByteArray_empty;
v___x_283_ = lean_string_to_utf8(v_s_281_);
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_byte_array_size(v___x_283_);
v___x_286_ = lean_nat_dec_lt(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_dec_ref(v___x_283_);
lean_dec_ref(v_r_280_);
return v___x_282_;
}
else
{
size_t v___x_287_; size_t v___x_288_; lean_object* v___x_289_; 
v___x_287_ = ((size_t)0ULL);
v___x_288_ = lean_usize_of_nat(v___x_285_);
v___x_289_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encode_spec__0(v_r_280_, v___x_283_, v___x_287_, v___x_288_, v___x_282_);
lean_dec_ref(v___x_283_);
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(lean_object* v_r_290_, lean_object* v_escape_291_, lean_object* v_as_292_, size_t v_i_293_, size_t v_stop_294_, lean_object* v_b_295_){
_start:
{
lean_object* v___y_297_; uint8_t v___x_301_; 
v___x_301_ = lean_usize_dec_eq(v_i_293_, v_stop_294_);
if (v___x_301_ == 0)
{
uint8_t v___x_302_; uint8_t v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_byte_array_uget(v_as_292_, v_i_293_);
v___x_303_ = 128;
v___x_304_ = lean_uint8_dec_lt(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
v___x_305_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_302_, v_b_295_);
v___y_297_ = v___x_305_;
goto v___jp_296_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_box(v___x_302_);
lean_inc_ref(v_r_290_);
v___x_307_ = lean_apply_1(v_r_290_, v___x_306_);
v___x_308_ = lean_unbox(v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
v___x_309_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_302_, v_b_295_);
v___y_297_ = v___x_309_;
goto v___jp_296_;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_310_ = lean_box(v___x_302_);
lean_inc_ref(v_escape_291_);
v___x_311_ = lean_apply_1(v_escape_291_, v___x_310_);
v___x_312_ = lean_unbox(v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; 
v___x_313_ = lean_byte_array_push(v_b_295_, v___x_302_);
v___y_297_ = v___x_313_;
goto v___jp_296_;
}
else
{
lean_object* v___x_314_; 
v___x_314_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_byteToHex___redArg(v___x_302_, v_b_295_);
v___y_297_ = v___x_314_;
goto v___jp_296_;
}
}
}
}
else
{
lean_dec_ref(v_escape_291_);
lean_dec_ref(v_r_290_);
return v_b_295_;
}
v___jp_296_:
{
size_t v___x_298_; size_t v___x_299_; 
v___x_298_ = ((size_t)1ULL);
v___x_299_ = lean_usize_add(v_i_293_, v___x_298_);
v_i_293_ = v___x_299_;
v_b_295_ = v___y_297_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0___boxed(lean_object* v_r_315_, lean_object* v_escape_316_, lean_object* v_as_317_, lean_object* v_i_318_, lean_object* v_stop_319_, lean_object* v_b_320_){
_start:
{
size_t v_i_boxed_321_; size_t v_stop_boxed_322_; lean_object* v_res_323_; 
v_i_boxed_321_ = lean_unbox_usize(v_i_318_);
lean_dec(v_i_318_);
v_stop_boxed_322_ = lean_unbox_usize(v_stop_319_);
lean_dec(v_stop_319_);
v_res_323_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(v_r_315_, v_escape_316_, v_as_317_, v_i_boxed_321_, v_stop_boxed_322_, v_b_320_);
lean_dec_ref(v_as_317_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_encodeEscaping(lean_object* v_r_324_, lean_object* v_s_325_, lean_object* v_escape_326_){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_327_ = l_ByteArray_empty;
v___x_328_ = lean_string_to_utf8(v_s_325_);
v___x_329_ = lean_unsigned_to_nat(0u);
v___x_330_ = lean_byte_array_size(v___x_328_);
v___x_331_ = lean_nat_dec_lt(v___x_329_, v___x_330_);
if (v___x_331_ == 0)
{
lean_dec_ref(v___x_328_);
lean_dec_ref(v_escape_326_);
lean_dec_ref(v_r_324_);
return v___x_327_;
}
else
{
size_t v___x_332_; size_t v___x_333_; lean_object* v___x_334_; 
v___x_332_ = ((size_t)0ULL);
v___x_333_ = lean_usize_of_nat(v___x_330_);
v___x_334_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedString_encodeEscaping_spec__0(v_r_324_, v_escape_326_, v___x_328_, v___x_332_, v___x_333_, v___x_327_);
lean_dec_ref(v___x_328_);
return v___x_334_;
}
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(lean_object* v_ba_335_, lean_object* v_r_336_, lean_object* v_x_337_, lean_object* v_x_338_){
_start:
{
lean_object* v_zero_339_; uint8_t v_isZero_340_; 
v_zero_339_ = lean_unsigned_to_nat(0u);
v_isZero_340_ = lean_nat_dec_eq(v_x_337_, v_zero_339_);
if (v_isZero_340_ == 1)
{
lean_dec(v_x_338_);
lean_dec(v_x_337_);
lean_dec_ref(v_r_336_);
return v_isZero_340_;
}
else
{
uint8_t v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_byte_array_fget(v_ba_335_, v_x_338_);
lean_inc_ref(v_r_336_);
v___x_342_ = l_Std_Http_URI_isEncodedChar(v_r_336_, v___x_341_);
if (v___x_342_ == 0)
{
lean_dec(v_x_338_);
lean_dec(v_x_337_);
lean_dec_ref(v_r_336_);
return v___x_342_;
}
else
{
lean_object* v_one_343_; lean_object* v_n_344_; lean_object* v___x_345_; 
v_one_343_ = lean_unsigned_to_nat(1u);
v_n_344_ = lean_nat_sub(v_x_337_, v_one_343_);
lean_dec(v_x_337_);
v___x_345_ = lean_nat_add(v_x_338_, v_one_343_);
lean_dec(v_x_338_);
v_x_337_ = v_n_344_;
v_x_338_ = v___x_345_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_ba_347_, lean_object* v_r_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
uint8_t v_res_351_; lean_object* v_r_352_; 
v_res_351_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_347_, v_r_348_, v_x_349_, v_x_350_);
lean_dec_ref(v_ba_347_);
v_r_352_ = lean_box(v_res_351_);
return v_r_352_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(lean_object* v_ba_353_, lean_object* v_r_354_, lean_object* v_n_355_, lean_object* v_x_356_, lean_object* v_x_357_, lean_object* v_x_358_){
_start:
{
lean_object* v_zero_359_; uint8_t v_isZero_360_; 
v_zero_359_ = lean_unsigned_to_nat(0u);
v_isZero_360_ = lean_nat_dec_eq(v_x_356_, v_zero_359_);
if (v_isZero_360_ == 1)
{
uint8_t v___x_361_; 
lean_dec(v_x_356_);
v___x_361_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_353_, v_r_354_, v_x_357_, v_x_358_);
return v___x_361_;
}
else
{
lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_362_ = lean_unsigned_to_nat(64u);
v___x_363_ = lean_nat_dec_le(v_x_357_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v_one_364_; lean_object* v_n_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_one_364_ = lean_unsigned_to_nat(1u);
v_n_365_ = lean_nat_sub(v_x_356_, v_one_364_);
lean_dec(v_x_356_);
v___x_366_ = lean_nat_shiftr(v_x_357_, v_one_364_);
lean_inc(v_x_358_);
lean_inc(v___x_366_);
lean_inc(v_n_365_);
lean_inc_ref(v_r_354_);
v___x_367_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_353_, v_r_354_, v_n_355_, v_n_365_, v___x_366_, v_x_358_);
if (v___x_367_ == 0)
{
lean_dec(v___x_366_);
lean_dec(v_n_365_);
lean_dec(v_x_358_);
lean_dec(v_x_357_);
lean_dec_ref(v_r_354_);
return v___x_363_;
}
else
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = lean_nat_sub(v_x_357_, v___x_366_);
lean_dec(v_x_357_);
v___x_369_ = lean_nat_add(v_x_358_, v___x_366_);
lean_dec(v___x_366_);
lean_dec(v_x_358_);
v_x_356_ = v_n_365_;
v_x_357_ = v___x_368_;
v_x_358_ = v___x_369_;
goto _start;
}
}
else
{
uint8_t v___x_371_; 
lean_dec(v_x_356_);
v___x_371_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_353_, v_r_354_, v_x_357_, v_x_358_);
return v___x_371_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object* v_ba_372_, lean_object* v_r_373_, lean_object* v_n_374_, lean_object* v_x_375_, lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
uint8_t v_res_378_; lean_object* v_r_379_; 
v_res_378_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_372_, v_r_373_, v_n_374_, v_x_375_, v_x_376_, v_x_377_);
lean_dec(v_n_374_);
lean_dec_ref(v_ba_372_);
v_r_379_ = lean_box(v_res_378_);
return v_r_379_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x3f(lean_object* v_r_380_, lean_object* v_ba_381_){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_382_ = lean_byte_array_size(v_ba_381_);
v___x_383_ = lean_nat_log2(v___x_382_);
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_381_, v_r_380_, v___x_382_, v___x_383_, v___x_382_, v___x_384_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
lean_dec_ref(v_ba_381_);
v___x_386_ = lean_box(0);
return v___x_386_;
}
else
{
uint8_t v___x_387_; 
v___x_387_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_381_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; 
lean_dec_ref(v_ba_381_);
v___x_388_ = lean_box(0);
return v___x_388_;
}
else
{
lean_object* v___x_389_; 
v___x_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_389_, 0, v_ba_381_);
return v___x_389_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(lean_object* v_ba_390_, lean_object* v_r_391_, lean_object* v_n_392_, lean_object* v_x_393_, lean_object* v_x_394_, lean_object* v_x_395_, lean_object* v_x_396_){
_start:
{
uint8_t v___x_397_; 
v___x_397_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___redArg(v_ba_390_, v_r_391_, v_n_392_, v_x_393_, v_x_394_, v_x_395_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0___boxed(lean_object* v_ba_398_, lean_object* v_r_399_, lean_object* v_n_400_, lean_object* v_x_401_, lean_object* v_x_402_, lean_object* v_x_403_, lean_object* v_x_404_){
_start:
{
uint8_t v_res_405_; lean_object* v_r_406_; 
v_res_405_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0(v_ba_398_, v_r_399_, v_n_400_, v_x_401_, v_x_402_, v_x_403_, v_x_404_);
lean_dec(v_n_400_);
lean_dec_ref(v_ba_398_);
v_r_406_ = lean_box(v_res_405_);
return v_r_406_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0(lean_object* v_ba_407_, lean_object* v_r_408_, lean_object* v_n_409_, lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_){
_start:
{
uint8_t v___x_413_; 
v___x_413_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_407_, v_r_408_, v_x_410_, v_x_411_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0___boxed(lean_object* v_ba_414_, lean_object* v_r_415_, lean_object* v_n_416_, lean_object* v_x_417_, lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedString_ofByteArray_x3f_spec__0_spec__0(v_ba_414_, v_r_415_, v_n_416_, v_x_417_, v_x_418_, v_x_419_);
lean_dec(v_n_416_);
lean_dec_ref(v_ba_414_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(lean_object* v_msg_422_){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = l_ByteArray_empty;
v___x_424_ = lean_panic_fn_borrowed(v___x_423_, v_msg_422_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0(lean_object* v_r_425_, lean_object* v_msg_426_){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(v_msg_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___boxed(lean_object* v_r_428_, lean_object* v_msg_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0(v_r_428_, v_msg_429_);
lean_dec_ref(v_r_428_);
return v_res_430_;
}
}
static lean_object* _init_l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_434_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__2));
v___x_435_ = lean_unsigned_to_nat(12u);
v___x_436_ = lean_unsigned_to_nat(342u);
v___x_437_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__1));
v___x_438_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0));
v___x_439_ = l_mkPanicMessageWithDecl(v___x_438_, v___x_437_, v___x_436_, v___x_435_, v___x_434_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofByteArray_x21(lean_object* v_r_440_, lean_object* v_ba_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v_r_440_, v_ba_441_);
if (lean_obj_tag(v___x_442_) == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_obj_once(&l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3, &l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3_once, _init_l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__3);
v___x_444_ = l_panic___at___00Std_Http_URI_EncodedString_ofByteArray_x21_spec__0___redArg(v___x_443_);
return v___x_444_;
}
else
{
lean_object* v_val_445_; 
v_val_445_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___x_442_, 1);
return v_val_445_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x3f(lean_object* v_r_446_, lean_object* v_s_447_){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = lean_string_to_utf8(v_s_447_);
v___x_449_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v_r_446_, v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_ofString_x21(lean_object* v_r_450_, lean_object* v_s_451_){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = lean_string_to_utf8(v_s_451_);
v___x_453_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v_r_450_, v___x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg(lean_object* v_ba_454_){
_start:
{
lean_inc_ref(v_ba_454_);
return v_ba_454_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___redArg___boxed(lean_object* v_ba_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Std_Http_URI_EncodedString_new___redArg(v_ba_455_);
lean_dec_ref(v_ba_455_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new(lean_object* v_r_457_, lean_object* v_ba_458_, lean_object* v_valid_459_, lean_object* v___validEncoding_460_){
_start:
{
lean_inc_ref(v_ba_458_);
return v_ba_458_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_new___boxed(lean_object* v_r_461_, lean_object* v_ba_462_, lean_object* v_valid_463_, lean_object* v___validEncoding_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Std_Http_URI_EncodedString_new(v_r_461_, v_ba_462_, v_valid_463_, v___validEncoding_464_);
lean_dec_ref(v_ba_462_);
lean_dec_ref(v_r_461_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___lam__0(lean_object* v_es_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_string_from_utf8_unchecked(v_es_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg(){
_start:
{
lean_object* v___f_470_; 
v___f_470_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instToString___redArg___closed__0));
return v___f_470_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___redArg___boxed(lean_object* v___dummy_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Std_Http_URI_EncodedString_instToString___redArg();
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString(lean_object* v_r_473_){
_start:
{
lean_object* v___f_474_; 
v___f_474_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instToString___redArg___closed__0));
return v___f_474_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instToString___boxed(lean_object* v_r_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Std_Http_URI_EncodedString_instToString(v_r_475_);
lean_dec_ref(v_r_475_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(lean_object* v_len_477_, lean_object* v_rawBytes_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_fst_480_; lean_object* v_snd_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_539_; 
v_fst_480_ = lean_ctor_get(v_a_479_, 0);
v_snd_481_ = lean_ctor_get(v_a_479_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v_a_479_);
if (v_isSharedCheck_539_ == 0)
{
v___x_483_ = v_a_479_;
v_isShared_484_ = v_isSharedCheck_539_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_snd_481_);
lean_inc(v_fst_480_);
lean_dec(v_a_479_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_539_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
uint8_t v___x_485_; 
v___x_485_ = lean_nat_dec_lt(v_snd_481_, v_len_477_);
if (v___x_485_ == 0)
{
lean_object* v___x_487_; 
if (v_isShared_484_ == 0)
{
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_fst_480_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_snd_481_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
else
{
uint8_t v_percent_489_; uint8_t v___x_490_; uint8_t v___x_499_; 
v_percent_489_ = 37;
v___x_490_ = lean_byte_array_fget(v_rawBytes_478_, v_snd_481_);
v___x_499_ = lean_uint8_dec_eq(v___x_490_, v_percent_489_);
if (v___x_499_ == 0)
{
goto v___jp_491_;
}
else
{
lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_500_ = lean_unsigned_to_nat(1u);
v___x_501_ = lean_nat_add(v_snd_481_, v___x_500_);
v___x_502_ = lean_nat_dec_lt(v___x_501_, v_len_477_);
if (v___x_502_ == 0)
{
lean_dec(v___x_501_);
goto v___jp_491_;
}
else
{
uint8_t v___x_503_; lean_object* v___x_504_; 
lean_del_object(v___x_483_);
v___x_503_ = lean_byte_array_fget(v_rawBytes_478_, v___x_501_);
lean_dec(v___x_501_);
v___x_504_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_503_);
if (lean_obj_tag(v___x_504_) == 1)
{
lean_object* v_val_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v_val_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_val_505_);
lean_dec_ref_known(v___x_504_, 1);
v___x_506_ = lean_unsigned_to_nat(2u);
v___x_507_ = lean_nat_add(v_snd_481_, v___x_506_);
v___x_508_ = lean_nat_dec_lt(v___x_507_, v_len_477_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
lean_dec(v_val_505_);
lean_dec(v_snd_481_);
v___x_509_ = lean_byte_array_push(v_fst_480_, v___x_490_);
v___x_510_ = lean_byte_array_push(v___x_509_, v___x_503_);
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
lean_ctor_set(v___x_511_, 1, v___x_507_);
v_a_479_ = v___x_511_;
goto _start;
}
else
{
uint8_t v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_byte_array_fget(v_rawBytes_478_, v___x_507_);
lean_dec(v___x_507_);
v___x_514_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_513_);
if (lean_obj_tag(v___x_514_) == 1)
{
lean_object* v_val_515_; uint8_t v___x_516_; uint8_t v___x_517_; uint8_t v___x_518_; uint8_t v___x_519_; uint8_t v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v_val_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v___x_514_, 1);
v___x_516_ = 4;
v___x_517_ = lean_unbox(v_val_505_);
lean_dec(v_val_505_);
v___x_518_ = lean_uint8_shift_left(v___x_517_, v___x_516_);
v___x_519_ = lean_unbox(v_val_515_);
lean_dec(v_val_515_);
v___x_520_ = lean_uint8_add(v___x_518_, v___x_519_);
v___x_521_ = lean_byte_array_push(v_fst_480_, v___x_520_);
v___x_522_ = lean_unsigned_to_nat(3u);
v___x_523_ = lean_nat_add(v_snd_481_, v___x_522_);
lean_dec(v_snd_481_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_521_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v_a_479_ = v___x_524_;
goto _start;
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
lean_dec(v___x_514_);
lean_dec(v_val_505_);
v___x_526_ = lean_byte_array_push(v_fst_480_, v___x_490_);
v___x_527_ = lean_byte_array_push(v___x_526_, v___x_503_);
v___x_528_ = lean_byte_array_push(v___x_527_, v___x_513_);
v___x_529_ = lean_unsigned_to_nat(3u);
v___x_530_ = lean_nat_add(v_snd_481_, v___x_529_);
lean_dec(v_snd_481_);
v___x_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_528_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
v_a_479_ = v___x_531_;
goto _start;
}
}
}
else
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
lean_dec(v___x_504_);
v___x_533_ = lean_byte_array_push(v_fst_480_, v___x_490_);
v___x_534_ = lean_byte_array_push(v___x_533_, v___x_503_);
v___x_535_ = lean_unsigned_to_nat(2u);
v___x_536_ = lean_nat_add(v_snd_481_, v___x_535_);
lean_dec(v_snd_481_);
v___x_537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_537_, 0, v___x_534_);
lean_ctor_set(v___x_537_, 1, v___x_536_);
v_a_479_ = v___x_537_;
goto _start;
}
}
}
v___jp_491_:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_496_; 
v___x_492_ = lean_byte_array_push(v_fst_480_, v___x_490_);
v___x_493_ = lean_unsigned_to_nat(1u);
v___x_494_ = lean_nat_add(v_snd_481_, v___x_493_);
lean_dec(v_snd_481_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v___x_494_);
lean_ctor_set(v___x_483_, 0, v___x_492_);
v___x_496_ = v___x_483_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v___x_494_);
v___x_496_ = v_reuseFailAlloc_498_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
v_a_479_ = v___x_496_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg___boxed(lean_object* v_len_540_, lean_object* v_rawBytes_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_540_, v_rawBytes_541_, v_a_542_);
lean_dec_ref(v_rawBytes_541_);
lean_dec(v_len_540_);
return v_res_543_;
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0(void){
_start:
{
lean_object* v_i_544_; lean_object* v_decoded_545_; lean_object* v___x_546_; 
v_i_544_ = lean_unsigned_to_nat(0u);
v_decoded_545_ = l_ByteArray_empty;
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v_decoded_545_);
lean_ctor_set(v___x_546_, 1, v_i_544_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(lean_object* v_es_547_){
_start:
{
lean_object* v_len_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v_fst_551_; 
v_len_548_ = lean_byte_array_size(v_es_547_);
v___x_549_ = lean_obj_once(&l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0, &l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0_once, _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0);
v___x_550_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_548_, v_es_547_, v___x_549_);
v_fst_551_ = lean_ctor_get(v___x_550_, 0);
lean_inc(v_fst_551_);
lean_dec_ref(v___x_550_);
return v_fst_551_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___boxed(lean_object* v_es_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_552_);
lean_dec_ref(v_es_552_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes(lean_object* v_r_554_, lean_object* v_es_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___boxed(lean_object* v_r_557_, lean_object* v_es_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes(v_r_557_, v_es_558_);
lean_dec_ref(v_es_558_);
lean_dec_ref(v_r_557_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0(lean_object* v_len_560_, lean_object* v_rawBytes_561_, lean_object* v_inst_562_, lean_object* v_a_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___redArg(v_len_560_, v_rawBytes_561_, v_a_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0___boxed(lean_object* v_len_565_, lean_object* v_rawBytes_566_, lean_object* v_inst_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes_spec__0(v_len_565_, v_rawBytes_566_, v_inst_567_, v_a_568_);
lean_dec_ref(v_rawBytes_566_);
lean_dec(v_len_565_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg(lean_object* v_es_570_){
_start:
{
lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_571_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_570_);
v___x_572_ = lean_string_validate_utf8(v___x_571_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; 
lean_dec(v___x_571_);
v___x_573_ = lean_box(0);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_string_from_utf8_unchecked(v___x_571_);
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v___x_574_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___redArg___boxed(lean_object* v_es_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Std_Http_URI_EncodedString_decode___redArg(v_es_576_);
lean_dec_ref(v_es_576_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode(lean_object* v_r_578_, lean_object* v_es_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Std_Http_URI_EncodedString_decode___redArg(v_es_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decode___boxed(lean_object* v_r_581_, lean_object* v_es_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_Http_URI_EncodedString_decode(v_r_581_, v_es_582_);
lean_dec_ref(v_es_582_);
lean_dec_ref(v_r_581_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg(lean_object* v_es_585_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_586_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg(v_es_585_);
v___x_587_ = lean_unsigned_to_nat(0u);
v___x_588_ = ((lean_object*)(l_Std_Http_URI_EncodedString_decodeLossy___redArg___closed__0));
v___x_589_ = l___private_Init_Data_String_Lossy_0__String_fromUTF8Lossy_go(v___x_586_, v___x_587_, v___x_588_);
lean_dec(v___x_586_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___redArg___boxed(lean_object* v_es_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_es_590_);
lean_dec_ref(v_es_590_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy(lean_object* v_r_592_, lean_object* v_es_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_Std_Http_URI_EncodedString_decodeLossy___redArg(v_es_593_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_decodeLossy___boxed(lean_object* v_r_595_, lean_object* v_es_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Std_Http_URI_EncodedString_decodeLossy(v_r_595_, v_es_596_);
lean_dec_ref(v_es_596_);
lean_dec_ref(v_r_595_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0(lean_object* v_es_598_, lean_object* v_n_599_){
_start:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_600_ = lean_string_from_utf8_unchecked(v_es_598_);
v___x_601_ = l_String_quote(v___x_600_);
v___x_602_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed(lean_object* v_es_603_, lean_object* v_n_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0(v_es_603_, v_n_604_);
lean_dec(v_n_604_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg(){
_start:
{
lean_object* v___f_608_; 
v___f_608_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_608_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___boxed(lean_object* v___dummy_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_Std_Http_URI_EncodedString_instRepr___redArg();
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr(lean_object* v_r_611_){
_start:
{
lean_object* v___f_612_; 
v___f_612_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_612_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instRepr___boxed(lean_object* v_r_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Std_Http_URI_EncodedString_instRepr(v_r_613_);
lean_dec_ref(v_r_613_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg(){
_start:
{
lean_object* v___f_617_; 
v___f_617_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___redArg___boxed(lean_object* v___dummy_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Std_Http_URI_EncodedString_instBEq___redArg();
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq(lean_object* v_r_620_){
_start:
{
lean_object* v___f_621_; 
v___f_621_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_621_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instBEq___boxed(lean_object* v_r_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_Http_URI_EncodedString_instBEq(v_r_622_);
lean_dec_ref(v_r_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg(){
_start:
{
lean_object* v___f_626_; 
v___f_626_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___redArg___boxed(lean_object* v___dummy_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Std_Http_URI_EncodedString_instHashable___redArg();
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable(lean_object* v_r_629_){
_start:
{
lean_object* v___f_630_; 
v___f_630_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_630_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedString_instHashable___boxed(lean_object* v_r_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Std_Http_URI_EncodedString_instHashable(v_r_631_);
lean_dec_ref(v_r_631_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg(){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_ByteArray_empty;
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___redArg___boxed(lean_object* v___dummy_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_Http_URI_EncodedQueryString_empty___redArg();
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty(lean_object* v_r_637_){
_start:
{
lean_object* v___x_638_; 
v___x_638_ = l_ByteArray_empty;
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_empty___boxed(lean_object* v_r_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Std_Http_URI_EncodedQueryString_empty(v_r_639_);
lean_dec_ref(v_r_639_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg(){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_ByteArray_empty;
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___redArg___boxed(lean_object* v___dummy_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Std_Http_URI_EncodedQueryString_instInhabited___redArg();
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited(lean_object* v_r_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_ByteArray_empty;
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_instInhabited___boxed(lean_object* v_r_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l_Std_Http_URI_EncodedQueryString_instInhabited(v_r_647_);
lean_dec_ref(v_r_647_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg(lean_object* v_s_649_, uint8_t v_c_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = lean_byte_array_push(v_s_649_, v_c_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg___boxed(lean_object* v_s_652_, lean_object* v_c_653_){
_start:
{
uint8_t v_c_boxed_654_; lean_object* v_res_655_; 
v_c_boxed_654_ = lean_unbox(v_c_653_);
v_res_655_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___redArg(v_s_652_, v_c_boxed_654_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push(lean_object* v_r_656_, lean_object* v_s_657_, uint8_t v_c_658_, lean_object* v_h_659_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = lean_byte_array_push(v_s_657_, v_c_658_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push___boxed(lean_object* v_r_661_, lean_object* v_s_662_, lean_object* v_c_663_, lean_object* v_h_664_){
_start:
{
uint8_t v_c_boxed_665_; lean_object* v_res_666_; 
v_c_boxed_665_ = lean_unbox(v_c_663_);
v_res_666_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_push(v_r_661_, v_s_662_, v_c_boxed_665_, v_h_664_);
lean_dec_ref(v_r_661_);
return v_res_666_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(lean_object* v_ba_667_, lean_object* v_r_668_, lean_object* v_x_669_, lean_object* v_x_670_){
_start:
{
lean_object* v_zero_671_; uint8_t v_isZero_672_; 
v_zero_671_ = lean_unsigned_to_nat(0u);
v_isZero_672_ = lean_nat_dec_eq(v_x_669_, v_zero_671_);
if (v_isZero_672_ == 1)
{
lean_dec(v_x_670_);
lean_dec(v_x_669_);
lean_dec_ref(v_r_668_);
return v_isZero_672_;
}
else
{
uint8_t v___x_673_; uint8_t v___x_674_; 
v___x_673_ = lean_byte_array_fget(v_ba_667_, v_x_670_);
lean_inc_ref(v_r_668_);
v___x_674_ = l_Std_Http_URI_isEncodedQueryChar(v_r_668_, v___x_673_);
if (v___x_674_ == 0)
{
lean_dec(v_x_670_);
lean_dec(v_x_669_);
lean_dec_ref(v_r_668_);
return v___x_674_;
}
else
{
lean_object* v_one_675_; lean_object* v_n_676_; lean_object* v___x_677_; 
v_one_675_ = lean_unsigned_to_nat(1u);
v_n_676_ = lean_nat_sub(v_x_669_, v_one_675_);
lean_dec(v_x_669_);
v___x_677_ = lean_nat_add(v_x_670_, v_one_675_);
lean_dec(v_x_670_);
v_x_669_ = v_n_676_;
v_x_670_ = v___x_677_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_ba_679_, lean_object* v_r_680_, lean_object* v_x_681_, lean_object* v_x_682_){
_start:
{
uint8_t v_res_683_; lean_object* v_r_684_; 
v_res_683_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_679_, v_r_680_, v_x_681_, v_x_682_);
lean_dec_ref(v_ba_679_);
v_r_684_ = lean_box(v_res_683_);
return v_r_684_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(lean_object* v_ba_685_, lean_object* v_r_686_, lean_object* v_n_687_, lean_object* v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
lean_object* v_zero_691_; uint8_t v_isZero_692_; 
v_zero_691_ = lean_unsigned_to_nat(0u);
v_isZero_692_ = lean_nat_dec_eq(v_x_688_, v_zero_691_);
if (v_isZero_692_ == 1)
{
uint8_t v___x_693_; 
lean_dec(v_x_688_);
v___x_693_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_685_, v_r_686_, v_x_689_, v_x_690_);
return v___x_693_;
}
else
{
lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_694_ = lean_unsigned_to_nat(64u);
v___x_695_ = lean_nat_dec_le(v_x_689_, v___x_694_);
if (v___x_695_ == 0)
{
lean_object* v_one_696_; lean_object* v_n_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_one_696_ = lean_unsigned_to_nat(1u);
v_n_697_ = lean_nat_sub(v_x_688_, v_one_696_);
lean_dec(v_x_688_);
v___x_698_ = lean_nat_shiftr(v_x_689_, v_one_696_);
lean_inc(v_x_690_);
lean_inc(v___x_698_);
lean_inc(v_n_697_);
lean_inc_ref(v_r_686_);
v___x_699_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_685_, v_r_686_, v_n_687_, v_n_697_, v___x_698_, v_x_690_);
if (v___x_699_ == 0)
{
lean_dec(v___x_698_);
lean_dec(v_n_697_);
lean_dec(v_x_690_);
lean_dec(v_x_689_);
lean_dec_ref(v_r_686_);
return v___x_695_;
}
else
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = lean_nat_sub(v_x_689_, v___x_698_);
lean_dec(v_x_689_);
v___x_701_ = lean_nat_add(v_x_690_, v___x_698_);
lean_dec(v___x_698_);
lean_dec(v_x_690_);
v_x_688_ = v_n_697_;
v_x_689_ = v___x_700_;
v_x_690_ = v___x_701_;
goto _start;
}
}
else
{
uint8_t v___x_703_; 
lean_dec(v_x_688_);
v___x_703_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_685_, v_r_686_, v_x_689_, v_x_690_);
return v___x_703_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg___boxed(lean_object* v_ba_704_, lean_object* v_r_705_, lean_object* v_n_706_, lean_object* v_x_707_, lean_object* v_x_708_, lean_object* v_x_709_){
_start:
{
uint8_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_704_, v_r_705_, v_n_706_, v_x_707_, v_x_708_, v_x_709_);
lean_dec(v_n_706_);
lean_dec_ref(v_ba_704_);
v_r_711_ = lean_box(v_res_710_);
return v_r_711_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(lean_object* v_ba_712_, lean_object* v_r_713_){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_714_ = lean_byte_array_size(v_ba_712_);
v___x_715_ = lean_nat_log2(v___x_714_);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_712_, v_r_713_, v___x_714_, v___x_715_, v___x_714_, v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; 
lean_dec_ref(v_ba_712_);
v___x_718_ = lean_box(0);
return v___x_718_;
}
else
{
uint8_t v___x_719_; 
v___x_719_ = l_Std_Http_URI_isValidPercentEncoding(v_ba_712_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
lean_dec_ref(v_ba_712_);
v___x_720_ = lean_box(0);
return v___x_720_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_721_, 0, v_ba_712_);
return v___x_721_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(lean_object* v_ba_722_, lean_object* v_r_723_, lean_object* v_n_724_, lean_object* v_x_725_, lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___redArg(v_ba_722_, v_r_723_, v_n_724_, v_x_725_, v_x_726_, v_x_727_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0___boxed(lean_object* v_ba_730_, lean_object* v_r_731_, lean_object* v_n_732_, lean_object* v_x_733_, lean_object* v_x_734_, lean_object* v_x_735_, lean_object* v_x_736_){
_start:
{
uint8_t v_res_737_; lean_object* v_r_738_; 
v_res_737_ = l_Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0(v_ba_730_, v_r_731_, v_n_732_, v_x_733_, v_x_734_, v_x_735_, v_x_736_);
lean_dec(v_n_732_);
lean_dec_ref(v_ba_730_);
v_r_738_ = lean_box(v_res_737_);
return v_r_738_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0(lean_object* v_ba_739_, lean_object* v_r_740_, lean_object* v_n_741_, lean_object* v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_){
_start:
{
uint8_t v___x_745_; 
v___x_745_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___redArg(v_ba_739_, v_r_740_, v_x_742_, v_x_743_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0___boxed(lean_object* v_ba_746_, lean_object* v_r_747_, lean_object* v_n_748_, lean_object* v_x_749_, lean_object* v_x_750_, lean_object* v_x_751_){
_start:
{
uint8_t v_res_752_; lean_object* v_r_753_; 
v_res_752_ = l_Nat_allLTTR_loop___at___00Nat_allLTTR_split___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x3f_spec__0_spec__0(v_ba_746_, v_r_747_, v_n_748_, v_x_749_, v_x_750_, v_x_751_);
lean_dec(v_n_748_);
lean_dec_ref(v_ba_746_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(lean_object* v_msg_754_){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = l_ByteArray_empty;
v___x_756_ = lean_panic_fn_borrowed(v___x_755_, v_msg_754_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0(lean_object* v_r_757_, lean_object* v_msg_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(v_msg_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___boxed(lean_object* v_r_760_, lean_object* v_msg_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0(v_r_760_, v_msg_761_);
lean_dec_ref(v_r_760_);
return v_res_762_;
}
}
static lean_object* _init_l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2(void){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_765_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__1));
v___x_766_ = lean_unsigned_to_nat(12u);
v___x_767_ = lean_unsigned_to_nat(474u);
v___x_768_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__0));
v___x_769_ = ((lean_object*)(l_Std_Http_URI_EncodedString_ofByteArray_x21___closed__0));
v___x_770_ = l_mkPanicMessageWithDecl(v___x_769_, v___x_768_, v___x_767_, v___x_766_, v___x_765_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(lean_object* v_ba_771_, lean_object* v_r_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v_ba_771_, v_r_772_);
if (lean_obj_tag(v___x_773_) == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = lean_obj_once(&l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2, &l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2_once, _init_l_Std_Http_URI_EncodedQueryString_ofByteArray_x21___closed__2);
v___x_775_ = l_panic___at___00Std_Http_URI_EncodedQueryString_ofByteArray_x21_spec__0___redArg(v___x_774_);
return v___x_775_;
}
else
{
lean_object* v_val_776_; 
v_val_776_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v___x_773_, 1);
return v_val_776_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x3f(lean_object* v_s_777_, lean_object* v_r_778_){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = lean_string_to_utf8(v_s_777_);
v___x_780_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v___x_779_, v_r_778_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_ofString_x21(lean_object* v_s_781_, lean_object* v_r_782_){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_string_to_utf8(v_s_781_);
v___x_784_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(v___x_783_, v_r_782_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg(lean_object* v_ba_785_){
_start:
{
lean_inc_ref(v_ba_785_);
return v_ba_785_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___redArg___boxed(lean_object* v_ba_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Std_Http_URI_EncodedQueryString_new___redArg(v_ba_786_);
lean_dec_ref(v_ba_786_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new(lean_object* v_r_788_, lean_object* v_ba_789_, lean_object* v_valid_790_, lean_object* v___validEncoding_791_){
_start:
{
lean_inc_ref(v_ba_789_);
return v_ba_789_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_new___boxed(lean_object* v_r_792_, lean_object* v_ba_793_, lean_object* v_valid_794_, lean_object* v___validEncoding_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l_Std_Http_URI_EncodedQueryString_new(v_r_792_, v_ba_793_, v_valid_794_, v___validEncoding_795_);
lean_dec_ref(v_ba_793_);
lean_dec_ref(v_r_792_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(uint8_t v_b_797_, lean_object* v_s_798_){
_start:
{
uint8_t v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; uint8_t v___x_802_; uint8_t v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; uint8_t v___x_806_; uint8_t v___x_807_; lean_object* v_ba_808_; 
v___x_799_ = 37;
v___x_800_ = lean_byte_array_push(v_s_798_, v___x_799_);
v___x_801_ = 4;
v___x_802_ = lean_uint8_shift_right(v_b_797_, v___x_801_);
v___x_803_ = l_Std_Http_URI_hexDigit(v___x_802_);
v___x_804_ = lean_byte_array_push(v___x_800_, v___x_803_);
v___x_805_ = 15;
v___x_806_ = lean_uint8_land(v_b_797_, v___x_805_);
v___x_807_ = l_Std_Http_URI_hexDigit(v___x_806_);
v_ba_808_ = lean_byte_array_push(v___x_804_, v___x_807_);
return v_ba_808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg___boxed(lean_object* v_b_809_, lean_object* v_s_810_){
_start:
{
uint8_t v_b_boxed_811_; lean_object* v_res_812_; 
v_b_boxed_811_ = lean_unbox(v_b_809_);
v_res_812_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v_b_boxed_811_, v_s_810_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex(lean_object* v_r_813_, uint8_t v_b_814_, lean_object* v_s_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v_b_814_, v_s_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___boxed(lean_object* v_r_817_, lean_object* v_b_818_, lean_object* v_s_819_){
_start:
{
uint8_t v_b_boxed_820_; lean_object* v_res_821_; 
v_b_boxed_820_ = lean_unbox(v_b_818_);
v_res_821_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex(v_r_817_, v_b_boxed_820_, v_s_819_);
lean_dec_ref(v_r_817_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(lean_object* v_r_822_, lean_object* v_as_823_, size_t v_i_824_, size_t v_stop_825_, lean_object* v_b_826_){
_start:
{
lean_object* v___y_828_; uint8_t v___x_832_; 
v___x_832_ = lean_usize_dec_eq(v_i_824_, v_stop_825_);
if (v___x_832_ == 0)
{
uint8_t v___x_833_; uint8_t v___x_834_; uint8_t v___x_840_; 
v___x_833_ = lean_byte_array_uget(v_as_823_, v_i_824_);
v___x_834_ = 43;
v___x_840_ = lean_uint8_dec_eq(v___x_833_, v___x_834_);
if (v___x_840_ == 0)
{
uint8_t v___x_841_; uint8_t v___x_842_; 
v___x_841_ = 128;
v___x_842_ = lean_uint8_dec_lt(v___x_833_, v___x_841_);
if (v___x_842_ == 0)
{
goto v___jp_835_;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v___x_843_ = lean_box(v___x_833_);
lean_inc_ref(v_r_822_);
v___x_844_ = lean_apply_1(v_r_822_, v___x_843_);
v___x_845_ = lean_unbox(v___x_844_);
if (v___x_845_ == 0)
{
goto v___jp_835_;
}
else
{
lean_object* v___x_846_; 
v___x_846_ = lean_byte_array_push(v_b_826_, v___x_833_);
v___y_828_ = v___x_846_;
goto v___jp_827_;
}
}
}
else
{
lean_object* v___x_847_; 
v___x_847_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v___x_833_, v_b_826_);
v___y_828_ = v___x_847_;
goto v___jp_827_;
}
v___jp_835_:
{
uint8_t v___x_836_; uint8_t v___x_837_; 
v___x_836_ = 32;
v___x_837_ = lean_uint8_dec_eq(v___x_833_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
v___x_838_ = l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedQueryString_byteToHex___redArg(v___x_833_, v_b_826_);
v___y_828_ = v___x_838_;
goto v___jp_827_;
}
else
{
lean_object* v___x_839_; 
v___x_839_ = lean_byte_array_push(v_b_826_, v___x_834_);
v___y_828_ = v___x_839_;
goto v___jp_827_;
}
}
}
else
{
lean_dec_ref(v_r_822_);
return v_b_826_;
}
v___jp_827_:
{
size_t v___x_829_; size_t v___x_830_; 
v___x_829_ = ((size_t)1ULL);
v___x_830_ = lean_usize_add(v_i_824_, v___x_829_);
v_i_824_ = v___x_830_;
v_b_826_ = v___y_828_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0___boxed(lean_object* v_r_848_, lean_object* v_as_849_, lean_object* v_i_850_, lean_object* v_stop_851_, lean_object* v_b_852_){
_start:
{
size_t v_i_boxed_853_; size_t v_stop_boxed_854_; lean_object* v_res_855_; 
v_i_boxed_853_ = lean_unbox_usize(v_i_850_);
lean_dec(v_i_850_);
v_stop_boxed_854_ = lean_unbox_usize(v_stop_851_);
lean_dec(v_stop_851_);
v_res_855_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(v_r_848_, v_as_849_, v_i_boxed_853_, v_stop_boxed_854_, v_b_852_);
lean_dec_ref(v_as_849_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_encode(lean_object* v_s_856_, lean_object* v_r_857_){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_858_ = l_ByteArray_empty;
v___x_859_ = lean_string_to_utf8(v_s_856_);
v___x_860_ = lean_unsigned_to_nat(0u);
v___x_861_ = lean_byte_array_size(v___x_859_);
v___x_862_ = lean_nat_dec_lt(v___x_860_, v___x_861_);
if (v___x_862_ == 0)
{
lean_dec_ref(v___x_859_);
lean_dec_ref(v_r_857_);
return v___x_858_;
}
else
{
size_t v___x_863_; size_t v___x_864_; lean_object* v___x_865_; 
v___x_863_ = ((size_t)0ULL);
v___x_864_ = lean_usize_of_nat(v___x_861_);
v___x_865_ = l_ByteArray_foldlMUnsafe_fold___at___00Std_Http_URI_EncodedQueryString_encode_spec__0(v_r_857_, v___x_859_, v___x_863_, v___x_864_, v___x_858_);
lean_dec_ref(v___x_859_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___redArg(lean_object* v_es_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = lean_string_from_utf8_unchecked(v_es_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString(lean_object* v_r_868_, lean_object* v_es_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = lean_string_from_utf8_unchecked(v_es_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_toString___boxed(lean_object* v_r_871_, lean_object* v_es_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Std_Http_URI_EncodedQueryString_toString(v_r_871_, v_es_872_);
lean_dec_ref(v_r_871_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(lean_object* v_len_874_, lean_object* v_rawBytes_875_, lean_object* v_a_876_){
_start:
{
lean_object* v_fst_877_; lean_object* v_snd_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_944_; 
v_fst_877_ = lean_ctor_get(v_a_876_, 0);
v_snd_878_ = lean_ctor_get(v_a_876_, 1);
v_isSharedCheck_944_ = !lean_is_exclusive(v_a_876_);
if (v_isSharedCheck_944_ == 0)
{
v___x_880_ = v_a_876_;
v_isShared_881_ = v_isSharedCheck_944_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_snd_878_);
lean_inc(v_fst_877_);
lean_dec(v_a_876_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_944_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
uint8_t v___x_882_; 
v___x_882_ = lean_nat_dec_lt(v_snd_878_, v_len_874_);
if (v___x_882_ == 0)
{
lean_object* v___x_884_; 
if (v_isShared_881_ == 0)
{
v___x_884_ = v___x_880_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_fst_877_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_snd_878_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
else
{
uint8_t v_plus_886_; uint8_t v___x_887_; uint8_t v___x_896_; 
v_plus_886_ = 43;
v___x_887_ = lean_byte_array_fget(v_rawBytes_875_, v_snd_878_);
v___x_896_ = lean_uint8_dec_eq(v___x_887_, v_plus_886_);
if (v___x_896_ == 0)
{
uint8_t v_percent_897_; uint8_t v___x_898_; 
v_percent_897_ = 37;
v___x_898_ = lean_uint8_dec_eq(v___x_887_, v_percent_897_);
if (v___x_898_ == 0)
{
goto v___jp_888_;
}
else
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = lean_nat_add(v_snd_878_, v___x_899_);
v___x_901_ = lean_nat_dec_lt(v___x_900_, v_len_874_);
if (v___x_901_ == 0)
{
lean_dec(v___x_900_);
goto v___jp_888_;
}
else
{
uint8_t v___x_902_; lean_object* v___x_903_; 
lean_del_object(v___x_880_);
v___x_902_ = lean_byte_array_fget(v_rawBytes_875_, v___x_900_);
lean_dec(v___x_900_);
v___x_903_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_902_);
if (lean_obj_tag(v___x_903_) == 1)
{
lean_object* v_val_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_val_904_ = lean_ctor_get(v___x_903_, 0);
lean_inc(v_val_904_);
lean_dec_ref_known(v___x_903_, 1);
v___x_905_ = lean_unsigned_to_nat(2u);
v___x_906_ = lean_nat_add(v_snd_878_, v___x_905_);
v___x_907_ = lean_nat_dec_lt(v___x_906_, v_len_874_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec(v_val_904_);
lean_dec(v_snd_878_);
v___x_908_ = lean_byte_array_push(v_fst_877_, v___x_887_);
v___x_909_ = lean_byte_array_push(v___x_908_, v___x_902_);
v___x_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_909_);
lean_ctor_set(v___x_910_, 1, v___x_906_);
v_a_876_ = v___x_910_;
goto _start;
}
else
{
uint8_t v___x_912_; lean_object* v___x_913_; 
v___x_912_ = lean_byte_array_fget(v_rawBytes_875_, v___x_906_);
lean_dec(v___x_906_);
v___x_913_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_912_);
if (lean_obj_tag(v___x_913_) == 1)
{
lean_object* v_val_914_; uint8_t v___x_915_; uint8_t v___x_916_; uint8_t v___x_917_; uint8_t v___x_918_; uint8_t v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v_val_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_val_914_);
lean_dec_ref_known(v___x_913_, 1);
v___x_915_ = 4;
v___x_916_ = lean_unbox(v_val_904_);
lean_dec(v_val_904_);
v___x_917_ = lean_uint8_shift_left(v___x_916_, v___x_915_);
v___x_918_ = lean_unbox(v_val_914_);
lean_dec(v_val_914_);
v___x_919_ = lean_uint8_add(v___x_917_, v___x_918_);
v___x_920_ = lean_byte_array_push(v_fst_877_, v___x_919_);
v___x_921_ = lean_unsigned_to_nat(3u);
v___x_922_ = lean_nat_add(v_snd_878_, v___x_921_);
lean_dec(v_snd_878_);
v___x_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_920_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v_a_876_ = v___x_923_;
goto _start;
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
lean_dec(v___x_913_);
lean_dec(v_val_904_);
v___x_925_ = lean_byte_array_push(v_fst_877_, v___x_887_);
v___x_926_ = lean_byte_array_push(v___x_925_, v___x_902_);
v___x_927_ = lean_byte_array_push(v___x_926_, v___x_912_);
v___x_928_ = lean_unsigned_to_nat(3u);
v___x_929_ = lean_nat_add(v_snd_878_, v___x_928_);
lean_dec(v_snd_878_);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_927_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v_a_876_ = v___x_930_;
goto _start;
}
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
lean_dec(v___x_903_);
v___x_932_ = lean_byte_array_push(v_fst_877_, v___x_887_);
v___x_933_ = lean_byte_array_push(v___x_932_, v___x_902_);
v___x_934_ = lean_unsigned_to_nat(2u);
v___x_935_ = lean_nat_add(v_snd_878_, v___x_934_);
lean_dec(v_snd_878_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_933_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v_a_876_ = v___x_936_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
lean_del_object(v___x_880_);
v___x_938_ = 32;
v___x_939_ = lean_byte_array_push(v_fst_877_, v___x_938_);
v___x_940_ = lean_unsigned_to_nat(1u);
v___x_941_ = lean_nat_add(v_snd_878_, v___x_940_);
lean_dec(v_snd_878_);
v___x_942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_939_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v_a_876_ = v___x_942_;
goto _start;
}
v___jp_888_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_889_ = lean_byte_array_push(v_fst_877_, v___x_887_);
v___x_890_ = lean_unsigned_to_nat(1u);
v___x_891_ = lean_nat_add(v_snd_878_, v___x_890_);
lean_dec(v_snd_878_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 1, v___x_891_);
lean_ctor_set(v___x_880_, 0, v___x_889_);
v___x_893_ = v___x_880_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v___x_891_);
v___x_893_ = v_reuseFailAlloc_895_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
v_a_876_ = v___x_893_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg___boxed(lean_object* v_len_945_, lean_object* v_rawBytes_946_, lean_object* v_a_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_945_, v_rawBytes_946_, v_a_947_);
lean_dec_ref(v_rawBytes_946_);
lean_dec(v_len_945_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg(lean_object* v_es_949_){
_start:
{
lean_object* v_len_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v_fst_953_; uint8_t v___x_954_; 
v_len_950_ = lean_byte_array_size(v_es_949_);
v___x_951_ = lean_obj_once(&l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0, &l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0_once, _init_l___private_Std_Http_Data_URI_Encoding_0__Std_Http_URI_EncodedString_decodeBytes___redArg___closed__0);
v___x_952_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_950_, v_es_949_, v___x_951_);
v_fst_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_fst_953_);
lean_dec_ref(v___x_952_);
v___x_954_ = lean_string_validate_utf8(v_fst_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; 
lean_dec(v_fst_953_);
v___x_955_ = lean_box(0);
return v___x_955_;
}
else
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = lean_string_from_utf8_unchecked(v_fst_953_);
v___x_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
return v___x_957_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___redArg___boxed(lean_object* v_es_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_es_958_);
lean_dec_ref(v_es_958_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode(lean_object* v_r_960_, lean_object* v_es_961_){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_es_961_);
return v___x_962_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decode___boxed(lean_object* v_r_963_, lean_object* v_es_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l_Std_Http_URI_EncodedQueryString_decode(v_r_963_, v_es_964_);
lean_dec_ref(v_es_964_);
lean_dec_ref(v_r_963_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0(lean_object* v_len_966_, lean_object* v_rawBytes_967_, lean_object* v_inst_968_, lean_object* v_a_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___redArg(v_len_966_, v_rawBytes_967_, v_a_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0___boxed(lean_object* v_len_971_, lean_object* v_rawBytes_972_, lean_object* v_inst_973_, lean_object* v_a_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decode_spec__0(v_len_971_, v_rawBytes_972_, v_inst_973_, v_a_974_);
lean_dec_ref(v_rawBytes_972_);
lean_dec(v_len_971_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(lean_object* v_key_976_, lean_object* v_j_977_, uint8_t v_b_978_){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
v___x_979_ = lean_string_utf8_byte_size(v_key_976_);
v___x_980_ = lean_unsigned_to_nat(1u);
v___x_981_ = lean_nat_add(v_j_977_, v___x_980_);
v___x_982_ = lean_nat_dec_le(v___x_981_, v___x_979_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; 
lean_dec(v___x_981_);
lean_dec(v_j_977_);
v___x_983_ = lean_box(0);
return v___x_983_;
}
else
{
uint8_t v___x_984_; uint8_t v___x_985_; 
v___x_984_ = lean_string_get_byte_fast(v_key_976_, v_j_977_);
v___x_985_ = lean_uint8_dec_eq(v___x_984_, v_b_978_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; 
lean_dec(v___x_981_);
v___x_986_ = lean_box(0);
return v___x_986_;
}
else
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_981_);
return v___x_987_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0___boxed(lean_object* v_key_988_, lean_object* v_j_989_, lean_object* v_b_990_){
_start:
{
uint8_t v_b_boxed_991_; lean_object* v_res_992_; 
v_b_boxed_991_ = lean_unbox(v_b_990_);
v_res_992_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_988_, v_j_989_, v_b_boxed_991_);
lean_dec_ref(v_key_988_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(lean_object* v_len_996_, lean_object* v_rawBytes_997_, lean_object* v_key_998_, lean_object* v_a_999_){
_start:
{
lean_object* v_snd_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1082_; 
v_snd_1000_ = lean_ctor_get(v_a_999_, 1);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_a_999_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v_a_999_, 0);
lean_dec(v_unused_1083_);
v___x_1002_ = v_a_999_;
v_isShared_1003_ = v_isSharedCheck_1082_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_snd_1000_);
lean_dec(v_a_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1082_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v_fst_1004_; lean_object* v_snd_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1081_; 
v_fst_1004_ = lean_ctor_get(v_snd_1000_, 0);
v_snd_1005_ = lean_ctor_get(v_snd_1000_, 1);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_snd_1000_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1007_ = v_snd_1000_;
v_isShared_1008_ = v_isSharedCheck_1081_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_snd_1005_);
lean_inc(v_fst_1004_);
lean_dec(v_snd_1000_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1081_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1017_; lean_object* v_fst_1019_; lean_object* v_snd_1020_; uint8_t v___x_1024_; 
v___x_1017_ = lean_box(0);
v___x_1024_ = lean_nat_dec_lt(v_fst_1004_, v_len_996_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_del_object(v___x_1007_);
lean_del_object(v___x_1002_);
v___x_1025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1025_, 0, v_fst_1004_);
lean_ctor_set(v___x_1025_, 1, v_snd_1005_);
v___x_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1017_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
return v___x_1026_;
}
else
{
uint8_t v_plus_1027_; uint8_t v___x_1028_; uint8_t v___x_1034_; 
v_plus_1027_ = 43;
v___x_1028_ = lean_byte_array_fget(v_rawBytes_997_, v_fst_1004_);
v___x_1034_ = lean_uint8_dec_eq(v___x_1028_, v_plus_1027_);
if (v___x_1034_ == 0)
{
uint8_t v_percent_1035_; uint8_t v___x_1036_; 
v_percent_1035_ = 37;
v___x_1036_ = lean_uint8_dec_eq(v___x_1028_, v_percent_1035_);
if (v___x_1036_ == 0)
{
goto v___jp_1029_;
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1037_ = lean_unsigned_to_nat(1u);
v___x_1038_ = lean_nat_add(v_fst_1004_, v___x_1037_);
v___x_1039_ = lean_nat_dec_lt(v___x_1038_, v_len_996_);
if (v___x_1039_ == 0)
{
lean_dec(v___x_1038_);
goto v___jp_1029_;
}
else
{
uint8_t v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = lean_byte_array_fget(v_rawBytes_997_, v___x_1038_);
lean_dec(v___x_1038_);
v___x_1041_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_1040_);
if (lean_obj_tag(v___x_1041_) == 0)
{
lean_object* v___x_1042_; 
lean_inc(v_snd_1005_);
v___x_1042_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1028_);
if (lean_obj_tag(v___x_1042_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1043_; lean_object* v___x_1044_; 
v_val_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc(v_val_1043_);
lean_dec_ref_known(v___x_1042_, 1);
v___x_1044_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_val_1043_, v___x_1040_);
if (lean_obj_tag(v___x_1044_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_del_object(v___x_1002_);
v_val_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_val_1045_);
lean_dec_ref_known(v___x_1044_, 1);
v___x_1046_ = lean_unsigned_to_nat(2u);
v___x_1047_ = lean_nat_add(v_fst_1004_, v___x_1046_);
lean_dec(v_fst_1004_);
v_fst_1019_ = v_val_1045_;
v_snd_1020_ = v___x_1047_;
goto v___jp_1018_;
}
}
}
else
{
lean_object* v_val_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v_val_1048_ = lean_ctor_get(v___x_1041_, 0);
lean_inc(v_val_1048_);
lean_dec_ref_known(v___x_1041_, 1);
v___x_1049_ = lean_unsigned_to_nat(2u);
v___x_1050_ = lean_nat_add(v_fst_1004_, v___x_1049_);
v___x_1051_ = lean_nat_dec_lt(v___x_1050_, v_len_996_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; 
lean_dec(v_val_1048_);
lean_inc(v_snd_1005_);
v___x_1052_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1028_);
if (lean_obj_tag(v___x_1052_) == 0)
{
lean_dec(v___x_1050_);
goto v___jp_1009_;
}
else
{
lean_object* v_val_1053_; lean_object* v___x_1054_; 
v_val_1053_ = lean_ctor_get(v___x_1052_, 0);
lean_inc(v_val_1053_);
lean_dec_ref_known(v___x_1052_, 1);
v___x_1054_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_val_1053_, v___x_1040_);
if (lean_obj_tag(v___x_1054_) == 0)
{
lean_dec(v___x_1050_);
goto v___jp_1009_;
}
else
{
lean_object* v_val_1055_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_dec(v_fst_1004_);
lean_del_object(v___x_1002_);
v_val_1055_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_val_1055_);
lean_dec_ref_known(v___x_1054_, 1);
v_fst_1019_ = v_val_1055_;
v_snd_1020_ = v___x_1050_;
goto v___jp_1018_;
}
}
}
else
{
uint8_t v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = lean_byte_array_fget(v_rawBytes_997_, v___x_1050_);
lean_dec(v___x_1050_);
v___x_1057_ = l_Std_Http_URI_hexDigitToUInt8_x3f(v___x_1056_);
if (lean_obj_tag(v___x_1057_) == 0)
{
lean_object* v___x_1058_; 
lean_dec(v_val_1048_);
lean_inc(v_snd_1005_);
v___x_1058_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1028_);
if (lean_obj_tag(v___x_1058_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1059_; lean_object* v___x_1060_; 
v_val_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc(v_val_1059_);
lean_dec_ref_known(v___x_1058_, 1);
v___x_1060_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_val_1059_, v___x_1040_);
if (lean_obj_tag(v___x_1060_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1061_; lean_object* v___x_1062_; 
v_val_1061_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_val_1061_);
lean_dec_ref_known(v___x_1060_, 1);
v___x_1062_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_val_1061_, v___x_1056_);
if (lean_obj_tag(v___x_1062_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_del_object(v___x_1002_);
v_val_1063_ = lean_ctor_get(v___x_1062_, 0);
lean_inc(v_val_1063_);
lean_dec_ref_known(v___x_1062_, 1);
v___x_1064_ = lean_unsigned_to_nat(3u);
v___x_1065_ = lean_nat_add(v_fst_1004_, v___x_1064_);
lean_dec(v_fst_1004_);
v_fst_1019_ = v_val_1063_;
v_snd_1020_ = v___x_1065_;
goto v___jp_1018_;
}
}
}
}
else
{
lean_object* v_val_1066_; uint8_t v___x_1067_; uint8_t v___x_1068_; uint8_t v___x_1069_; uint8_t v___x_1070_; uint8_t v___x_1071_; lean_object* v___x_1072_; 
v_val_1066_ = lean_ctor_get(v___x_1057_, 0);
lean_inc(v_val_1066_);
lean_dec_ref_known(v___x_1057_, 1);
v___x_1067_ = 4;
v___x_1068_ = lean_unbox(v_val_1048_);
lean_dec(v_val_1048_);
v___x_1069_ = lean_uint8_shift_left(v___x_1068_, v___x_1067_);
v___x_1070_ = lean_unbox(v_val_1066_);
lean_dec(v_val_1066_);
v___x_1071_ = lean_uint8_add(v___x_1069_, v___x_1070_);
lean_inc(v_snd_1005_);
v___x_1072_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1071_);
if (lean_obj_tag(v___x_1072_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_del_object(v___x_1002_);
v_val_1073_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_val_1073_);
lean_dec_ref_known(v___x_1072_, 1);
v___x_1074_ = lean_unsigned_to_nat(3u);
v___x_1075_ = lean_nat_add(v_fst_1004_, v___x_1074_);
lean_dec(v_fst_1004_);
v_fst_1019_ = v_val_1073_;
v_snd_1020_ = v___x_1075_;
goto v___jp_1018_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = 32;
lean_inc(v_snd_1005_);
v___x_1077_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1076_);
if (lean_obj_tag(v___x_1077_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_del_object(v___x_1002_);
v_val_1078_ = lean_ctor_get(v___x_1077_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v___x_1077_, 1);
v___x_1079_ = lean_unsigned_to_nat(1u);
v___x_1080_ = lean_nat_add(v_fst_1004_, v___x_1079_);
lean_dec(v_fst_1004_);
v_fst_1019_ = v_val_1078_;
v_snd_1020_ = v___x_1080_;
goto v___jp_1018_;
}
}
v___jp_1029_:
{
lean_object* v___x_1030_; 
lean_inc(v_snd_1005_);
v___x_1030_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___lam__0(v_key_998_, v_snd_1005_, v___x_1028_);
if (lean_obj_tag(v___x_1030_) == 0)
{
goto v___jp_1009_;
}
else
{
lean_object* v_val_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
lean_del_object(v___x_1007_);
lean_dec(v_snd_1005_);
lean_del_object(v___x_1002_);
v_val_1031_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_val_1031_);
lean_dec_ref_known(v___x_1030_, 1);
v___x_1032_ = lean_unsigned_to_nat(1u);
v___x_1033_ = lean_nat_add(v_fst_1004_, v___x_1032_);
lean_dec(v_fst_1004_);
v_fst_1019_ = v_val_1031_;
v_snd_1020_ = v___x_1033_;
goto v___jp_1018_;
}
}
}
v___jp_1009_:
{
lean_object* v___x_1010_; lean_object* v___x_1012_; 
v___x_1010_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___closed__0));
if (v_isShared_1008_ == 0)
{
v___x_1012_ = v___x_1007_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_fst_1004_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v_snd_1005_);
v___x_1012_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
lean_object* v___x_1014_; 
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 1, v___x_1012_);
lean_ctor_set(v___x_1002_, 0, v___x_1010_);
v___x_1014_ = v___x_1002_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
}
v___jp_1018_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_snd_1020_);
lean_ctor_set(v___x_1021_, 1, v_fst_1019_);
v___x_1022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1017_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v_a_999_ = v___x_1022_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg___boxed(lean_object* v_len_1084_, lean_object* v_rawBytes_1085_, lean_object* v_key_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_1084_, v_rawBytes_1085_, v_key_1086_, v_a_1087_);
lean_dec_ref(v_key_1086_);
lean_dec_ref(v_rawBytes_1085_);
lean_dec(v_len_1084_);
return v_res_1088_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(lean_object* v_es_1094_, lean_object* v_key_1095_){
_start:
{
lean_object* v_len_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v_fst_1099_; 
v_len_1096_ = lean_byte_array_size(v_es_1094_);
v___x_1097_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___closed__1));
v___x_1098_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_1096_, v_es_1094_, v_key_1095_, v___x_1097_);
v_fst_1099_ = lean_ctor_get(v___x_1098_, 0);
if (lean_obj_tag(v_fst_1099_) == 0)
{
lean_object* v_snd_1100_; lean_object* v_snd_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_snd_1100_ = lean_ctor_get(v___x_1098_, 1);
lean_inc(v_snd_1100_);
lean_dec_ref(v___x_1098_);
v_snd_1101_ = lean_ctor_get(v_snd_1100_, 1);
lean_inc(v_snd_1101_);
lean_dec(v_snd_1100_);
v___x_1102_ = lean_string_utf8_byte_size(v_key_1095_);
v___x_1103_ = lean_nat_dec_eq(v_snd_1101_, v___x_1102_);
lean_dec(v_snd_1101_);
return v___x_1103_;
}
else
{
lean_object* v_val_1104_; uint8_t v___x_1105_; 
lean_inc_ref(v_fst_1099_);
lean_dec_ref(v___x_1098_);
v_val_1104_ = lean_ctor_get(v_fst_1099_, 0);
lean_inc(v_val_1104_);
lean_dec_ref_known(v_fst_1099_, 1);
v___x_1105_ = lean_unbox(v_val_1104_);
lean_dec(v_val_1104_);
return v___x_1105_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___redArg___boxed(lean_object* v_es_1106_, lean_object* v_key_1107_){
_start:
{
uint8_t v_res_1108_; lean_object* v_r_1109_; 
v_res_1108_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_es_1106_, v_key_1107_);
lean_dec_ref(v_key_1107_);
lean_dec_ref(v_es_1106_);
v_r_1109_ = lean_box(v_res_1108_);
return v_r_1109_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo(lean_object* v_r_1110_, lean_object* v_es_1111_, lean_object* v_key_1112_){
_start:
{
uint8_t v___x_1113_; 
v___x_1113_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_es_1111_, v_key_1112_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryString_decodesTo___boxed(lean_object* v_r_1114_, lean_object* v_es_1115_, lean_object* v_key_1116_){
_start:
{
uint8_t v_res_1117_; lean_object* v_r_1118_; 
v_res_1117_ = l_Std_Http_URI_EncodedQueryString_decodesTo(v_r_1114_, v_es_1115_, v_key_1116_);
lean_dec_ref(v_key_1116_);
lean_dec_ref(v_es_1115_);
lean_dec_ref(v_r_1114_);
v_r_1118_ = lean_box(v_res_1117_);
return v_r_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0(lean_object* v_len_1119_, lean_object* v_rawBytes_1120_, lean_object* v_key_1121_, lean_object* v_inst_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v___x_1124_; 
v___x_1124_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___redArg(v_len_1119_, v_rawBytes_1120_, v_key_1121_, v_a_1123_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0___boxed(lean_object* v_len_1125_, lean_object* v_rawBytes_1126_, lean_object* v_key_1127_, lean_object* v_inst_1128_, lean_object* v_a_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l___private_Init_While_0__repeatM_erased___at___00Std_Http_URI_EncodedQueryString_decodesTo_spec__0(v_len_1125_, v_rawBytes_1126_, v_key_1127_, v_inst_1128_, v_a_1129_);
lean_dec_ref(v_key_1127_);
lean_dec_ref(v_rawBytes_1126_);
lean_dec(v_len_1125_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringEncodedQueryString(lean_object* v_r_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_alloc_closure((void*)(l_Std_Http_URI_EncodedQueryString_toString___boxed), 2, 1);
lean_closure_set(v___x_1132_, 0, v_r_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1134_; 
v___f_1134_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___redArg___boxed(lean_object* v___dummy_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l_Std_Http_URI_instReprEncodedQueryString___redArg();
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString(lean_object* v_r_1137_){
_start:
{
lean_object* v___f_1138_; 
v___f_1138_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instRepr___redArg___closed__0));
return v___f_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprEncodedQueryString___boxed(lean_object* v_r_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Std_Http_URI_instReprEncodedQueryString(v_r_1139_);
lean_dec_ref(v_r_1139_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1142_; 
v___f_1142_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___redArg___boxed(lean_object* v___dummy_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_Std_Http_URI_instBEqEncodedQueryString___redArg();
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString(lean_object* v_r_1145_){
_start:
{
lean_object* v___f_1146_; 
v___f_1146_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instBEq___redArg___closed__0));
return v___f_1146_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqEncodedQueryString___boxed(lean_object* v_r_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l_Std_Http_URI_instBEqEncodedQueryString(v_r_1147_);
lean_dec_ref(v_r_1147_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1150_; 
v___f_1150_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___redArg___boxed(lean_object* v___dummy_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Std_Http_URI_instHashableEncodedQueryString___redArg();
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString(lean_object* v_r_1153_){
_start:
{
lean_object* v___f_1154_; 
v___f_1154_ = ((lean_object*)(l_Std_Http_URI_EncodedString_instHashable___redArg___closed__0));
return v___f_1154_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableEncodedQueryString___boxed(lean_object* v_r_1155_){
_start:
{
lean_object* v_res_1156_; 
v_res_1156_ = l_Std_Http_URI_instHashableEncodedQueryString(v_r_1155_);
lean_dec_ref(v_r_1155_);
return v_res_1156_;
}
}
static uint64_t _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1163_; uint64_t v___x_1164_; 
v___x_1163_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__0));
v___x_1164_ = lean_byte_array_hash(v___x_1163_);
return v___x_1164_;
}
}
static lean_object* _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1171_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2));
v___x_1172_ = lean_byte_array_size(v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT uint64_t l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0(lean_object* v_x_1173_){
_start:
{
if (lean_obj_tag(v_x_1173_) == 0)
{
uint64_t v___x_1174_; 
v___x_1174_ = lean_uint64_once(&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1, &l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1_once, _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__1);
return v___x_1174_;
}
else
{
lean_object* v_val_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; uint64_t v___x_1182_; 
v_val_1175_ = lean_ctor_get(v_x_1173_, 0);
v___x_1176_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__2));
v___x_1177_ = lean_unsigned_to_nat(0u);
v___x_1178_ = lean_obj_once(&l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3, &l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3_once, _init_l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___closed__3);
v___x_1179_ = lean_byte_array_size(v_val_1175_);
v___x_1180_ = 0;
v___x_1181_ = lean_byte_array_copy_slice(v_val_1175_, v___x_1177_, v___x_1176_, v___x_1178_, v___x_1179_, v___x_1180_);
v___x_1182_ = lean_byte_array_hash(v___x_1181_);
lean_dec_ref(v___x_1181_);
return v___x_1182_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0___boxed(lean_object* v_x_1183_){
_start:
{
uint64_t v_res_1184_; lean_object* v_r_1185_; 
v_res_1184_ = l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___lam__0(v_x_1183_);
lean_dec(v_x_1183_);
v_r_1185_ = lean_box_uint64(v_res_1184_);
return v_r_1185_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg(){
_start:
{
lean_object* v___f_1188_; 
v___f_1188_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0));
return v___f_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___boxed(lean_object* v___dummy_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg();
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString(lean_object* v_r_1191_){
_start:
{
lean_object* v___f_1192_; 
v___f_1192_ = ((lean_object*)(l_Std_Http_URI_instHashableOptionEncodedQueryString___redArg___closed__0));
return v___f_1192_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instHashableOptionEncodedQueryString___boxed(lean_object* v_r_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Std_Http_URI_instHashableOptionEncodedQueryString(v_r_1193_);
lean_dec_ref(v_r_1193_);
return v_res_1194_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedSegment_encode___lam__0(uint8_t v___y_1195_){
_start:
{
uint8_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = 48;
v___x_1242_ = lean_uint8_dec_le(v___x_1241_, v___y_1195_);
if (v___x_1242_ == 0)
{
goto v___jp_1236_;
}
else
{
uint8_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = 57;
v___x_1244_ = lean_uint8_dec_le(v___y_1195_, v___x_1243_);
if (v___x_1244_ == 0)
{
goto v___jp_1236_;
}
else
{
return v___x_1244_;
}
}
v___jp_1196_:
{
uint8_t v___x_1197_; uint8_t v___x_1198_; 
v___x_1197_ = 45;
v___x_1198_ = lean_uint8_dec_eq(v___y_1195_, v___x_1197_);
if (v___x_1198_ == 0)
{
uint8_t v___x_1199_; uint8_t v___x_1200_; 
v___x_1199_ = 46;
v___x_1200_ = lean_uint8_dec_eq(v___y_1195_, v___x_1199_);
if (v___x_1200_ == 0)
{
uint8_t v___x_1201_; uint8_t v___x_1202_; 
v___x_1201_ = 95;
v___x_1202_ = lean_uint8_dec_eq(v___y_1195_, v___x_1201_);
if (v___x_1202_ == 0)
{
uint8_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = 126;
v___x_1204_ = lean_uint8_dec_eq(v___y_1195_, v___x_1203_);
if (v___x_1204_ == 0)
{
uint8_t v___x_1205_; uint8_t v___x_1206_; 
v___x_1205_ = 33;
v___x_1206_ = lean_uint8_dec_eq(v___y_1195_, v___x_1205_);
if (v___x_1206_ == 0)
{
uint8_t v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = 36;
v___x_1208_ = lean_uint8_dec_eq(v___y_1195_, v___x_1207_);
if (v___x_1208_ == 0)
{
uint8_t v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = 38;
v___x_1210_ = lean_uint8_dec_eq(v___y_1195_, v___x_1209_);
if (v___x_1210_ == 0)
{
uint8_t v___x_1211_; uint8_t v___x_1212_; 
v___x_1211_ = 39;
v___x_1212_ = lean_uint8_dec_eq(v___y_1195_, v___x_1211_);
if (v___x_1212_ == 0)
{
uint8_t v___x_1213_; uint8_t v___x_1214_; 
v___x_1213_ = 40;
v___x_1214_ = lean_uint8_dec_eq(v___y_1195_, v___x_1213_);
if (v___x_1214_ == 0)
{
uint8_t v___x_1215_; uint8_t v___x_1216_; 
v___x_1215_ = 41;
v___x_1216_ = lean_uint8_dec_eq(v___y_1195_, v___x_1215_);
if (v___x_1216_ == 0)
{
uint8_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = 42;
v___x_1218_ = lean_uint8_dec_eq(v___y_1195_, v___x_1217_);
if (v___x_1218_ == 0)
{
uint8_t v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = 43;
v___x_1220_ = lean_uint8_dec_eq(v___y_1195_, v___x_1219_);
if (v___x_1220_ == 0)
{
uint8_t v___x_1221_; uint8_t v___x_1222_; 
v___x_1221_ = 44;
v___x_1222_ = lean_uint8_dec_eq(v___y_1195_, v___x_1221_);
if (v___x_1222_ == 0)
{
uint8_t v___x_1223_; uint8_t v___x_1224_; 
v___x_1223_ = 59;
v___x_1224_ = lean_uint8_dec_eq(v___y_1195_, v___x_1223_);
if (v___x_1224_ == 0)
{
uint8_t v___x_1225_; uint8_t v___x_1226_; 
v___x_1225_ = 61;
v___x_1226_ = lean_uint8_dec_eq(v___y_1195_, v___x_1225_);
if (v___x_1226_ == 0)
{
uint8_t v___x_1227_; uint8_t v___x_1228_; 
v___x_1227_ = 58;
v___x_1228_ = lean_uint8_dec_eq(v___y_1195_, v___x_1227_);
if (v___x_1228_ == 0)
{
uint8_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1229_ = 64;
v___x_1230_ = lean_uint8_dec_eq(v___y_1195_, v___x_1229_);
return v___x_1230_;
}
else
{
return v___x_1228_;
}
}
else
{
return v___x_1226_;
}
}
else
{
return v___x_1224_;
}
}
else
{
return v___x_1222_;
}
}
else
{
return v___x_1220_;
}
}
else
{
return v___x_1218_;
}
}
else
{
return v___x_1216_;
}
}
else
{
return v___x_1214_;
}
}
else
{
return v___x_1212_;
}
}
else
{
return v___x_1210_;
}
}
else
{
return v___x_1208_;
}
}
else
{
return v___x_1206_;
}
}
else
{
return v___x_1204_;
}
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
v___jp_1231_:
{
uint8_t v___x_1232_; uint8_t v___x_1233_; 
v___x_1232_ = 65;
v___x_1233_ = lean_uint8_dec_le(v___x_1232_, v___y_1195_);
if (v___x_1233_ == 0)
{
goto v___jp_1196_;
}
else
{
uint8_t v___x_1234_; uint8_t v___x_1235_; 
v___x_1234_ = 90;
v___x_1235_ = lean_uint8_dec_le(v___y_1195_, v___x_1234_);
if (v___x_1235_ == 0)
{
goto v___jp_1196_;
}
else
{
return v___x_1235_;
}
}
}
v___jp_1236_:
{
uint8_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = 97;
v___x_1238_ = lean_uint8_dec_le(v___x_1237_, v___y_1195_);
if (v___x_1238_ == 0)
{
goto v___jp_1231_;
}
else
{
uint8_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 122;
v___x_1240_ = lean_uint8_dec_le(v___y_1195_, v___x_1239_);
if (v___x_1240_ == 0)
{
goto v___jp_1231_;
}
else
{
return v___x_1240_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode___lam__0___boxed(lean_object* v___y_1245_){
_start:
{
uint8_t v___y_265__boxed_1246_; uint8_t v_res_1247_; lean_object* v_r_1248_; 
v___y_265__boxed_1246_ = lean_unbox(v___y_1245_);
v_res_1247_ = l_Std_Http_URI_EncodedSegment_encode___lam__0(v___y_265__boxed_1246_);
v_r_1248_ = lean_box(v_res_1247_);
return v_r_1248_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_encode(lean_object* v_s_1250_){
_start:
{
lean_object* v___f_1251_; lean_object* v___x_1252_; 
v___f_1251_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1252_ = l_Std_Http_URI_EncodedString_encode(v___f_1251_, v_s_1250_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x3f(lean_object* v_ba_1253_){
_start:
{
lean_object* v___f_1254_; lean_object* v___x_1255_; 
v___f_1254_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1255_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1254_, v_ba_1253_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_ofByteArray_x21(lean_object* v_ba_1256_){
_start:
{
lean_object* v___f_1257_; lean_object* v___x_1258_; 
v___f_1257_ = ((lean_object*)(l_Std_Http_URI_EncodedSegment_encode___closed__0));
v___x_1258_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1257_, v_ba_1256_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode(lean_object* v_segment_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l_Std_Http_URI_EncodedString_decode___redArg(v_segment_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedSegment_decode___boxed(lean_object* v_segment_1261_){
_start:
{
lean_object* v_res_1262_; 
v_res_1262_ = l_Std_Http_URI_EncodedSegment_decode(v_segment_1261_);
lean_dec_ref(v_segment_1261_);
return v_res_1262_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedFragment_encode___lam__0(uint8_t v___y_1263_){
_start:
{
uint8_t v___x_1313_; uint8_t v___x_1314_; 
v___x_1313_ = 48;
v___x_1314_ = lean_uint8_dec_le(v___x_1313_, v___y_1263_);
if (v___x_1314_ == 0)
{
goto v___jp_1308_;
}
else
{
uint8_t v___x_1315_; uint8_t v___x_1316_; 
v___x_1315_ = 57;
v___x_1316_ = lean_uint8_dec_le(v___y_1263_, v___x_1315_);
if (v___x_1316_ == 0)
{
goto v___jp_1308_;
}
else
{
return v___x_1316_;
}
}
v___jp_1264_:
{
uint8_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = 45;
v___x_1266_ = lean_uint8_dec_eq(v___y_1263_, v___x_1265_);
if (v___x_1266_ == 0)
{
uint8_t v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = 46;
v___x_1268_ = lean_uint8_dec_eq(v___y_1263_, v___x_1267_);
if (v___x_1268_ == 0)
{
uint8_t v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = 95;
v___x_1270_ = lean_uint8_dec_eq(v___y_1263_, v___x_1269_);
if (v___x_1270_ == 0)
{
uint8_t v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = 126;
v___x_1272_ = lean_uint8_dec_eq(v___y_1263_, v___x_1271_);
if (v___x_1272_ == 0)
{
uint8_t v___x_1273_; uint8_t v___x_1274_; 
v___x_1273_ = 33;
v___x_1274_ = lean_uint8_dec_eq(v___y_1263_, v___x_1273_);
if (v___x_1274_ == 0)
{
uint8_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = 36;
v___x_1276_ = lean_uint8_dec_eq(v___y_1263_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = 38;
v___x_1278_ = lean_uint8_dec_eq(v___y_1263_, v___x_1277_);
if (v___x_1278_ == 0)
{
uint8_t v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = 39;
v___x_1280_ = lean_uint8_dec_eq(v___y_1263_, v___x_1279_);
if (v___x_1280_ == 0)
{
uint8_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = 40;
v___x_1282_ = lean_uint8_dec_eq(v___y_1263_, v___x_1281_);
if (v___x_1282_ == 0)
{
uint8_t v___x_1283_; uint8_t v___x_1284_; 
v___x_1283_ = 41;
v___x_1284_ = lean_uint8_dec_eq(v___y_1263_, v___x_1283_);
if (v___x_1284_ == 0)
{
uint8_t v___x_1285_; uint8_t v___x_1286_; 
v___x_1285_ = 42;
v___x_1286_ = lean_uint8_dec_eq(v___y_1263_, v___x_1285_);
if (v___x_1286_ == 0)
{
uint8_t v___x_1287_; uint8_t v___x_1288_; 
v___x_1287_ = 43;
v___x_1288_ = lean_uint8_dec_eq(v___y_1263_, v___x_1287_);
if (v___x_1288_ == 0)
{
uint8_t v___x_1289_; uint8_t v___x_1290_; 
v___x_1289_ = 44;
v___x_1290_ = lean_uint8_dec_eq(v___y_1263_, v___x_1289_);
if (v___x_1290_ == 0)
{
uint8_t v___x_1291_; uint8_t v___x_1292_; 
v___x_1291_ = 59;
v___x_1292_ = lean_uint8_dec_eq(v___y_1263_, v___x_1291_);
if (v___x_1292_ == 0)
{
uint8_t v___x_1293_; uint8_t v___x_1294_; 
v___x_1293_ = 61;
v___x_1294_ = lean_uint8_dec_eq(v___y_1263_, v___x_1293_);
if (v___x_1294_ == 0)
{
uint8_t v___x_1295_; uint8_t v___x_1296_; 
v___x_1295_ = 58;
v___x_1296_ = lean_uint8_dec_eq(v___y_1263_, v___x_1295_);
if (v___x_1296_ == 0)
{
uint8_t v___x_1297_; uint8_t v___x_1298_; 
v___x_1297_ = 64;
v___x_1298_ = lean_uint8_dec_eq(v___y_1263_, v___x_1297_);
if (v___x_1298_ == 0)
{
uint8_t v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = 47;
v___x_1300_ = lean_uint8_dec_eq(v___y_1263_, v___x_1299_);
if (v___x_1300_ == 0)
{
uint8_t v___x_1301_; uint8_t v___x_1302_; 
v___x_1301_ = 63;
v___x_1302_ = lean_uint8_dec_eq(v___y_1263_, v___x_1301_);
return v___x_1302_;
}
else
{
return v___x_1300_;
}
}
else
{
return v___x_1298_;
}
}
else
{
return v___x_1296_;
}
}
else
{
return v___x_1294_;
}
}
else
{
return v___x_1292_;
}
}
else
{
return v___x_1290_;
}
}
else
{
return v___x_1288_;
}
}
else
{
return v___x_1286_;
}
}
else
{
return v___x_1284_;
}
}
else
{
return v___x_1282_;
}
}
else
{
return v___x_1280_;
}
}
else
{
return v___x_1278_;
}
}
else
{
return v___x_1276_;
}
}
else
{
return v___x_1274_;
}
}
else
{
return v___x_1272_;
}
}
else
{
return v___x_1270_;
}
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
v___jp_1303_:
{
uint8_t v___x_1304_; uint8_t v___x_1305_; 
v___x_1304_ = 65;
v___x_1305_ = lean_uint8_dec_le(v___x_1304_, v___y_1263_);
if (v___x_1305_ == 0)
{
goto v___jp_1264_;
}
else
{
uint8_t v___x_1306_; uint8_t v___x_1307_; 
v___x_1306_ = 90;
v___x_1307_ = lean_uint8_dec_le(v___y_1263_, v___x_1306_);
if (v___x_1307_ == 0)
{
goto v___jp_1264_;
}
else
{
return v___x_1307_;
}
}
}
v___jp_1308_:
{
uint8_t v___x_1309_; uint8_t v___x_1310_; 
v___x_1309_ = 97;
v___x_1310_ = lean_uint8_dec_le(v___x_1309_, v___y_1263_);
if (v___x_1310_ == 0)
{
goto v___jp_1303_;
}
else
{
uint8_t v___x_1311_; uint8_t v___x_1312_; 
v___x_1311_ = 122;
v___x_1312_ = lean_uint8_dec_le(v___y_1263_, v___x_1311_);
if (v___x_1312_ == 0)
{
goto v___jp_1303_;
}
else
{
return v___x_1312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode___lam__0___boxed(lean_object* v___y_1317_){
_start:
{
uint8_t v___y_289__boxed_1318_; uint8_t v_res_1319_; lean_object* v_r_1320_; 
v___y_289__boxed_1318_ = lean_unbox(v___y_1317_);
v_res_1319_ = l_Std_Http_URI_EncodedFragment_encode___lam__0(v___y_289__boxed_1318_);
v_r_1320_ = lean_box(v_res_1319_);
return v_r_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_encode(lean_object* v_s_1322_){
_start:
{
lean_object* v___f_1323_; lean_object* v___x_1324_; 
v___f_1323_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1324_ = l_Std_Http_URI_EncodedString_encode(v___f_1323_, v_s_1322_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x3f(lean_object* v_ba_1325_){
_start:
{
lean_object* v___f_1326_; lean_object* v___x_1327_; 
v___f_1326_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1327_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1326_, v_ba_1325_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_ofByteArray_x21(lean_object* v_ba_1328_){
_start:
{
lean_object* v___f_1329_; lean_object* v___x_1330_; 
v___f_1329_ = ((lean_object*)(l_Std_Http_URI_EncodedFragment_encode___closed__0));
v___x_1330_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1329_, v_ba_1328_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode(lean_object* v_fragment_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Std_Http_URI_EncodedString_decode___redArg(v_fragment_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedFragment_decode___boxed(lean_object* v_fragment_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l_Std_Http_URI_EncodedFragment_decode(v_fragment_1333_);
lean_dec_ref(v_fragment_1333_);
return v_res_1334_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedUserInfo_encode___lam__0(uint8_t v___y_1335_){
_start:
{
uint8_t v___x_1379_; uint8_t v___x_1380_; 
v___x_1379_ = 48;
v___x_1380_ = lean_uint8_dec_le(v___x_1379_, v___y_1335_);
if (v___x_1380_ == 0)
{
goto v___jp_1374_;
}
else
{
uint8_t v___x_1381_; uint8_t v___x_1382_; 
v___x_1381_ = 57;
v___x_1382_ = lean_uint8_dec_le(v___y_1335_, v___x_1381_);
if (v___x_1382_ == 0)
{
goto v___jp_1374_;
}
else
{
return v___x_1382_;
}
}
v___jp_1336_:
{
uint8_t v___x_1337_; uint8_t v___x_1338_; 
v___x_1337_ = 45;
v___x_1338_ = lean_uint8_dec_eq(v___y_1335_, v___x_1337_);
if (v___x_1338_ == 0)
{
uint8_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = 46;
v___x_1340_ = lean_uint8_dec_eq(v___y_1335_, v___x_1339_);
if (v___x_1340_ == 0)
{
uint8_t v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = 95;
v___x_1342_ = lean_uint8_dec_eq(v___y_1335_, v___x_1341_);
if (v___x_1342_ == 0)
{
uint8_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = 126;
v___x_1344_ = lean_uint8_dec_eq(v___y_1335_, v___x_1343_);
if (v___x_1344_ == 0)
{
uint8_t v___x_1345_; uint8_t v___x_1346_; 
v___x_1345_ = 33;
v___x_1346_ = lean_uint8_dec_eq(v___y_1335_, v___x_1345_);
if (v___x_1346_ == 0)
{
uint8_t v___x_1347_; uint8_t v___x_1348_; 
v___x_1347_ = 36;
v___x_1348_ = lean_uint8_dec_eq(v___y_1335_, v___x_1347_);
if (v___x_1348_ == 0)
{
uint8_t v___x_1349_; uint8_t v___x_1350_; 
v___x_1349_ = 38;
v___x_1350_ = lean_uint8_dec_eq(v___y_1335_, v___x_1349_);
if (v___x_1350_ == 0)
{
uint8_t v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = 39;
v___x_1352_ = lean_uint8_dec_eq(v___y_1335_, v___x_1351_);
if (v___x_1352_ == 0)
{
uint8_t v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = 40;
v___x_1354_ = lean_uint8_dec_eq(v___y_1335_, v___x_1353_);
if (v___x_1354_ == 0)
{
uint8_t v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = 41;
v___x_1356_ = lean_uint8_dec_eq(v___y_1335_, v___x_1355_);
if (v___x_1356_ == 0)
{
uint8_t v___x_1357_; uint8_t v___x_1358_; 
v___x_1357_ = 42;
v___x_1358_ = lean_uint8_dec_eq(v___y_1335_, v___x_1357_);
if (v___x_1358_ == 0)
{
uint8_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1359_ = 43;
v___x_1360_ = lean_uint8_dec_eq(v___y_1335_, v___x_1359_);
if (v___x_1360_ == 0)
{
uint8_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = 44;
v___x_1362_ = lean_uint8_dec_eq(v___y_1335_, v___x_1361_);
if (v___x_1362_ == 0)
{
uint8_t v___x_1363_; uint8_t v___x_1364_; 
v___x_1363_ = 59;
v___x_1364_ = lean_uint8_dec_eq(v___y_1335_, v___x_1363_);
if (v___x_1364_ == 0)
{
uint8_t v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = 61;
v___x_1366_ = lean_uint8_dec_eq(v___y_1335_, v___x_1365_);
if (v___x_1366_ == 0)
{
uint8_t v___x_1367_; uint8_t v___x_1368_; 
v___x_1367_ = 58;
v___x_1368_ = lean_uint8_dec_eq(v___y_1335_, v___x_1367_);
return v___x_1368_;
}
else
{
return v___x_1366_;
}
}
else
{
return v___x_1364_;
}
}
else
{
return v___x_1362_;
}
}
else
{
return v___x_1360_;
}
}
else
{
return v___x_1358_;
}
}
else
{
return v___x_1356_;
}
}
else
{
return v___x_1354_;
}
}
else
{
return v___x_1352_;
}
}
else
{
return v___x_1350_;
}
}
else
{
return v___x_1348_;
}
}
else
{
return v___x_1346_;
}
}
else
{
return v___x_1344_;
}
}
else
{
return v___x_1342_;
}
}
else
{
return v___x_1340_;
}
}
else
{
return v___x_1338_;
}
}
v___jp_1369_:
{
uint8_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = 65;
v___x_1371_ = lean_uint8_dec_le(v___x_1370_, v___y_1335_);
if (v___x_1371_ == 0)
{
goto v___jp_1336_;
}
else
{
uint8_t v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = 90;
v___x_1373_ = lean_uint8_dec_le(v___y_1335_, v___x_1372_);
if (v___x_1373_ == 0)
{
goto v___jp_1336_;
}
else
{
return v___x_1373_;
}
}
}
v___jp_1374_:
{
uint8_t v___x_1375_; uint8_t v___x_1376_; 
v___x_1375_ = 97;
v___x_1376_ = lean_uint8_dec_le(v___x_1375_, v___y_1335_);
if (v___x_1376_ == 0)
{
goto v___jp_1369_;
}
else
{
uint8_t v___x_1377_; uint8_t v___x_1378_; 
v___x_1377_ = 122;
v___x_1378_ = lean_uint8_dec_le(v___y_1335_, v___x_1377_);
if (v___x_1378_ == 0)
{
goto v___jp_1369_;
}
else
{
return v___x_1378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode___lam__0___boxed(lean_object* v___y_1383_){
_start:
{
uint8_t v___y_253__boxed_1384_; uint8_t v_res_1385_; lean_object* v_r_1386_; 
v___y_253__boxed_1384_ = lean_unbox(v___y_1383_);
v_res_1385_ = l_Std_Http_URI_EncodedUserInfo_encode___lam__0(v___y_253__boxed_1384_);
v_r_1386_ = lean_box(v_res_1385_);
return v_r_1386_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_encode(lean_object* v_s_1388_){
_start:
{
lean_object* v___f_1389_; lean_object* v___x_1390_; 
v___f_1389_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1390_ = l_Std_Http_URI_EncodedString_encode(v___f_1389_, v_s_1388_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x3f(lean_object* v_ba_1391_){
_start:
{
lean_object* v___f_1392_; lean_object* v___x_1393_; 
v___f_1392_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1393_ = l_Std_Http_URI_EncodedString_ofByteArray_x3f(v___f_1392_, v_ba_1391_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_ofByteArray_x21(lean_object* v_ba_1394_){
_start:
{
lean_object* v___f_1395_; lean_object* v___x_1396_; 
v___f_1395_ = ((lean_object*)(l_Std_Http_URI_EncodedUserInfo_encode___closed__0));
v___x_1396_ = l_Std_Http_URI_EncodedString_ofByteArray_x21(v___f_1395_, v_ba_1394_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode(lean_object* v_userInfo_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Std_Http_URI_EncodedString_decode___redArg(v_userInfo_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedUserInfo_decode___boxed(lean_object* v_userInfo_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l_Std_Http_URI_EncodedUserInfo_decode(v_userInfo_1399_);
lean_dec_ref(v_userInfo_1399_);
return v_res_1400_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_encode___lam__0(uint8_t v___y_1401_){
_start:
{
uint8_t v___x_1458_; uint8_t v___x_1459_; 
v___x_1458_ = 48;
v___x_1459_ = lean_uint8_dec_le(v___x_1458_, v___y_1401_);
if (v___x_1459_ == 0)
{
goto v___jp_1453_;
}
else
{
uint8_t v___x_1460_; uint8_t v___x_1461_; 
v___x_1460_ = 57;
v___x_1461_ = lean_uint8_dec_le(v___y_1401_, v___x_1460_);
if (v___x_1461_ == 0)
{
goto v___jp_1453_;
}
else
{
goto v___jp_1402_;
}
}
v___jp_1402_:
{
uint8_t v___x_1403_; uint8_t v___x_1404_; 
v___x_1403_ = 38;
v___x_1404_ = lean_uint8_dec_eq(v___y_1401_, v___x_1403_);
if (v___x_1404_ == 0)
{
uint8_t v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = 61;
v___x_1406_ = lean_uint8_dec_eq(v___y_1401_, v___x_1405_);
if (v___x_1406_ == 0)
{
uint8_t v___x_1407_; 
v___x_1407_ = 1;
return v___x_1407_;
}
else
{
return v___x_1404_;
}
}
else
{
uint8_t v___x_1408_; 
v___x_1408_ = 0;
return v___x_1408_;
}
}
v___jp_1409_:
{
uint8_t v___x_1410_; uint8_t v___x_1411_; 
v___x_1410_ = 45;
v___x_1411_ = lean_uint8_dec_eq(v___y_1401_, v___x_1410_);
if (v___x_1411_ == 0)
{
uint8_t v___x_1412_; uint8_t v___x_1413_; 
v___x_1412_ = 46;
v___x_1413_ = lean_uint8_dec_eq(v___y_1401_, v___x_1412_);
if (v___x_1413_ == 0)
{
uint8_t v___x_1414_; uint8_t v___x_1415_; 
v___x_1414_ = 95;
v___x_1415_ = lean_uint8_dec_eq(v___y_1401_, v___x_1414_);
if (v___x_1415_ == 0)
{
uint8_t v___x_1416_; uint8_t v___x_1417_; 
v___x_1416_ = 126;
v___x_1417_ = lean_uint8_dec_eq(v___y_1401_, v___x_1416_);
if (v___x_1417_ == 0)
{
uint8_t v___x_1418_; uint8_t v___x_1419_; 
v___x_1418_ = 33;
v___x_1419_ = lean_uint8_dec_eq(v___y_1401_, v___x_1418_);
if (v___x_1419_ == 0)
{
uint8_t v___x_1420_; uint8_t v___x_1421_; 
v___x_1420_ = 36;
v___x_1421_ = lean_uint8_dec_eq(v___y_1401_, v___x_1420_);
if (v___x_1421_ == 0)
{
uint8_t v___x_1422_; uint8_t v___x_1423_; 
v___x_1422_ = 38;
v___x_1423_ = lean_uint8_dec_eq(v___y_1401_, v___x_1422_);
if (v___x_1423_ == 0)
{
uint8_t v___x_1424_; uint8_t v___x_1425_; 
v___x_1424_ = 39;
v___x_1425_ = lean_uint8_dec_eq(v___y_1401_, v___x_1424_);
if (v___x_1425_ == 0)
{
uint8_t v___x_1426_; uint8_t v___x_1427_; 
v___x_1426_ = 40;
v___x_1427_ = lean_uint8_dec_eq(v___y_1401_, v___x_1426_);
if (v___x_1427_ == 0)
{
uint8_t v___x_1428_; uint8_t v___x_1429_; 
v___x_1428_ = 41;
v___x_1429_ = lean_uint8_dec_eq(v___y_1401_, v___x_1428_);
if (v___x_1429_ == 0)
{
uint8_t v___x_1430_; uint8_t v___x_1431_; 
v___x_1430_ = 42;
v___x_1431_ = lean_uint8_dec_eq(v___y_1401_, v___x_1430_);
if (v___x_1431_ == 0)
{
uint8_t v___x_1432_; uint8_t v___x_1433_; 
v___x_1432_ = 43;
v___x_1433_ = lean_uint8_dec_eq(v___y_1401_, v___x_1432_);
if (v___x_1433_ == 0)
{
uint8_t v___x_1434_; uint8_t v___x_1435_; 
v___x_1434_ = 44;
v___x_1435_ = lean_uint8_dec_eq(v___y_1401_, v___x_1434_);
if (v___x_1435_ == 0)
{
uint8_t v___x_1436_; uint8_t v___x_1437_; 
v___x_1436_ = 59;
v___x_1437_ = lean_uint8_dec_eq(v___y_1401_, v___x_1436_);
if (v___x_1437_ == 0)
{
uint8_t v___x_1438_; uint8_t v___x_1439_; 
v___x_1438_ = 61;
v___x_1439_ = lean_uint8_dec_eq(v___y_1401_, v___x_1438_);
if (v___x_1439_ == 0)
{
uint8_t v___x_1440_; uint8_t v___x_1441_; 
v___x_1440_ = 58;
v___x_1441_ = lean_uint8_dec_eq(v___y_1401_, v___x_1440_);
if (v___x_1441_ == 0)
{
uint8_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1442_ = 64;
v___x_1443_ = lean_uint8_dec_eq(v___y_1401_, v___x_1442_);
if (v___x_1443_ == 0)
{
uint8_t v___x_1444_; uint8_t v___x_1445_; 
v___x_1444_ = 47;
v___x_1445_ = lean_uint8_dec_eq(v___y_1401_, v___x_1444_);
if (v___x_1445_ == 0)
{
uint8_t v___x_1446_; uint8_t v___x_1447_; 
v___x_1446_ = 63;
v___x_1447_ = lean_uint8_dec_eq(v___y_1401_, v___x_1446_);
if (v___x_1447_ == 0)
{
return v___x_1447_;
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
else
{
goto v___jp_1402_;
}
}
v___jp_1448_:
{
uint8_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1449_ = 65;
v___x_1450_ = lean_uint8_dec_le(v___x_1449_, v___y_1401_);
if (v___x_1450_ == 0)
{
goto v___jp_1409_;
}
else
{
uint8_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = 90;
v___x_1452_ = lean_uint8_dec_le(v___y_1401_, v___x_1451_);
if (v___x_1452_ == 0)
{
goto v___jp_1409_;
}
else
{
goto v___jp_1402_;
}
}
}
v___jp_1453_:
{
uint8_t v___x_1454_; uint8_t v___x_1455_; 
v___x_1454_ = 97;
v___x_1455_ = lean_uint8_dec_le(v___x_1454_, v___y_1401_);
if (v___x_1455_ == 0)
{
goto v___jp_1448_;
}
else
{
uint8_t v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = 122;
v___x_1457_ = lean_uint8_dec_le(v___y_1401_, v___x_1456_);
if (v___x_1457_ == 0)
{
goto v___jp_1448_;
}
else
{
goto v___jp_1402_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode___lam__0___boxed(lean_object* v___y_1462_){
_start:
{
uint8_t v___y_625__boxed_1463_; uint8_t v_res_1464_; lean_object* v_r_1465_; 
v___y_625__boxed_1463_ = lean_unbox(v___y_1462_);
v_res_1464_ = l_Std_Http_URI_EncodedQueryParam_encode___lam__0(v___y_625__boxed_1463_);
v_r_1465_ = lean_box(v_res_1464_);
return v_r_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_encode(lean_object* v_s_1467_){
_start:
{
lean_object* v___f_1468_; lean_object* v_encoded_1469_; 
v___f_1468_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_encode___closed__0));
v_encoded_1469_ = l_Std_Http_URI_EncodedQueryString_encode(v_s_1467_, v___f_1468_);
return v_encoded_1469_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0(uint8_t v___y_1470_){
_start:
{
uint8_t v___x_1525_; uint8_t v___x_1526_; 
v___x_1525_ = 48;
v___x_1526_ = lean_uint8_dec_le(v___x_1525_, v___y_1470_);
if (v___x_1526_ == 0)
{
goto v___jp_1520_;
}
else
{
uint8_t v___x_1527_; uint8_t v___x_1528_; 
v___x_1527_ = 57;
v___x_1528_ = lean_uint8_dec_le(v___y_1470_, v___x_1527_);
if (v___x_1528_ == 0)
{
goto v___jp_1520_;
}
else
{
goto v___jp_1471_;
}
}
v___jp_1471_:
{
uint8_t v___x_1472_; uint8_t v___x_1473_; 
v___x_1472_ = 38;
v___x_1473_ = lean_uint8_dec_eq(v___y_1470_, v___x_1472_);
if (v___x_1473_ == 0)
{
uint8_t v___x_1474_; 
v___x_1474_ = 1;
return v___x_1474_;
}
else
{
uint8_t v___x_1475_; 
v___x_1475_ = 0;
return v___x_1475_;
}
}
v___jp_1476_:
{
uint8_t v___x_1477_; uint8_t v___x_1478_; 
v___x_1477_ = 45;
v___x_1478_ = lean_uint8_dec_eq(v___y_1470_, v___x_1477_);
if (v___x_1478_ == 0)
{
uint8_t v___x_1479_; uint8_t v___x_1480_; 
v___x_1479_ = 46;
v___x_1480_ = lean_uint8_dec_eq(v___y_1470_, v___x_1479_);
if (v___x_1480_ == 0)
{
uint8_t v___x_1481_; uint8_t v___x_1482_; 
v___x_1481_ = 95;
v___x_1482_ = lean_uint8_dec_eq(v___y_1470_, v___x_1481_);
if (v___x_1482_ == 0)
{
uint8_t v___x_1483_; uint8_t v___x_1484_; 
v___x_1483_ = 126;
v___x_1484_ = lean_uint8_dec_eq(v___y_1470_, v___x_1483_);
if (v___x_1484_ == 0)
{
uint8_t v___x_1485_; uint8_t v___x_1486_; 
v___x_1485_ = 33;
v___x_1486_ = lean_uint8_dec_eq(v___y_1470_, v___x_1485_);
if (v___x_1486_ == 0)
{
uint8_t v___x_1487_; uint8_t v___x_1488_; 
v___x_1487_ = 36;
v___x_1488_ = lean_uint8_dec_eq(v___y_1470_, v___x_1487_);
if (v___x_1488_ == 0)
{
uint8_t v___x_1489_; uint8_t v___x_1490_; 
v___x_1489_ = 38;
v___x_1490_ = lean_uint8_dec_eq(v___y_1470_, v___x_1489_);
if (v___x_1490_ == 0)
{
uint8_t v___x_1491_; uint8_t v___x_1492_; 
v___x_1491_ = 39;
v___x_1492_ = lean_uint8_dec_eq(v___y_1470_, v___x_1491_);
if (v___x_1492_ == 0)
{
uint8_t v___x_1493_; uint8_t v___x_1494_; 
v___x_1493_ = 40;
v___x_1494_ = lean_uint8_dec_eq(v___y_1470_, v___x_1493_);
if (v___x_1494_ == 0)
{
uint8_t v___x_1495_; uint8_t v___x_1496_; 
v___x_1495_ = 41;
v___x_1496_ = lean_uint8_dec_eq(v___y_1470_, v___x_1495_);
if (v___x_1496_ == 0)
{
uint8_t v___x_1497_; uint8_t v___x_1498_; 
v___x_1497_ = 42;
v___x_1498_ = lean_uint8_dec_eq(v___y_1470_, v___x_1497_);
if (v___x_1498_ == 0)
{
uint8_t v___x_1499_; uint8_t v___x_1500_; 
v___x_1499_ = 43;
v___x_1500_ = lean_uint8_dec_eq(v___y_1470_, v___x_1499_);
if (v___x_1500_ == 0)
{
uint8_t v___x_1501_; uint8_t v___x_1502_; 
v___x_1501_ = 44;
v___x_1502_ = lean_uint8_dec_eq(v___y_1470_, v___x_1501_);
if (v___x_1502_ == 0)
{
uint8_t v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = 59;
v___x_1504_ = lean_uint8_dec_eq(v___y_1470_, v___x_1503_);
if (v___x_1504_ == 0)
{
uint8_t v___x_1505_; uint8_t v___x_1506_; 
v___x_1505_ = 61;
v___x_1506_ = lean_uint8_dec_eq(v___y_1470_, v___x_1505_);
if (v___x_1506_ == 0)
{
uint8_t v___x_1507_; uint8_t v___x_1508_; 
v___x_1507_ = 58;
v___x_1508_ = lean_uint8_dec_eq(v___y_1470_, v___x_1507_);
if (v___x_1508_ == 0)
{
uint8_t v___x_1509_; uint8_t v___x_1510_; 
v___x_1509_ = 64;
v___x_1510_ = lean_uint8_dec_eq(v___y_1470_, v___x_1509_);
if (v___x_1510_ == 0)
{
uint8_t v___x_1511_; uint8_t v___x_1512_; 
v___x_1511_ = 47;
v___x_1512_ = lean_uint8_dec_eq(v___y_1470_, v___x_1511_);
if (v___x_1512_ == 0)
{
uint8_t v___x_1513_; uint8_t v___x_1514_; 
v___x_1513_ = 63;
v___x_1514_ = lean_uint8_dec_eq(v___y_1470_, v___x_1513_);
if (v___x_1514_ == 0)
{
return v___x_1514_;
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
else
{
goto v___jp_1471_;
}
}
v___jp_1515_:
{
uint8_t v___x_1516_; uint8_t v___x_1517_; 
v___x_1516_ = 65;
v___x_1517_ = lean_uint8_dec_le(v___x_1516_, v___y_1470_);
if (v___x_1517_ == 0)
{
goto v___jp_1476_;
}
else
{
uint8_t v___x_1518_; uint8_t v___x_1519_; 
v___x_1518_ = 90;
v___x_1519_ = lean_uint8_dec_le(v___y_1470_, v___x_1518_);
if (v___x_1519_ == 0)
{
goto v___jp_1476_;
}
else
{
goto v___jp_1471_;
}
}
}
v___jp_1520_:
{
uint8_t v___x_1521_; uint8_t v___x_1522_; 
v___x_1521_ = 97;
v___x_1522_ = lean_uint8_dec_le(v___x_1521_, v___y_1470_);
if (v___x_1522_ == 0)
{
goto v___jp_1515_;
}
else
{
uint8_t v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = 122;
v___x_1524_ = lean_uint8_dec_le(v___y_1470_, v___x_1523_);
if (v___x_1524_ == 0)
{
goto v___jp_1515_;
}
else
{
goto v___jp_1471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0___boxed(lean_object* v___y_1529_){
_start:
{
uint8_t v___y_322__boxed_1530_; uint8_t v_res_1531_; lean_object* v_r_1532_; 
v___y_322__boxed_1530_ = lean_unbox(v___y_1529_);
v_res_1531_ = l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___lam__0(v___y_322__boxed_1530_);
v_r_1532_ = lean_box(v_res_1531_);
return v_r_1532_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f(lean_object* v_ba_1534_){
_start:
{
lean_object* v___f_1535_; lean_object* v___x_1536_; 
v___f_1535_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1536_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x3f(v_ba_1534_, v___f_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_ofByteArray_x21(lean_object* v_ba_1537_){
_start:
{
lean_object* v___f_1538_; lean_object* v___x_1539_; 
v___f_1538_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1539_ = l_Std_Http_URI_EncodedQueryString_ofByteArray_x21(v_ba_1537_, v___f_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_fromString_x3f(lean_object* v_s_1540_){
_start:
{
lean_object* v___f_1541_; lean_object* v___x_1542_; 
v___f_1541_ = ((lean_object*)(l_Std_Http_URI_EncodedQueryParam_ofByteArray_x3f___closed__0));
v___x_1542_ = l_Std_Http_URI_EncodedQueryString_ofString_x3f(v_s_1540_, v___f_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode(lean_object* v_param_1543_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = l_Std_Http_URI_EncodedQueryString_decode___redArg(v_param_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_EncodedQueryParam_decode___boxed(lean_object* v_param_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Std_Http_URI_EncodedQueryParam_decode(v_param_1545_);
lean_dec_ref(v_param_1545_);
return v_res_1546_;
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
