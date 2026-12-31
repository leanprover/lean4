// Lean compiler output
// Module: Std.Http.Data.URI.Basic
// Imports: import Init.Data.ToString import Std.Data.HashSet.Basic public import Std.Net public import Std.Http.Internal public import Std.Http.Data.URI.Encoding public import Init.Data.String.Search public import Init.Data.String.Length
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
uint8_t l_Std_Http_Internal_instDecidableIsLowerCase(lean_object*);
lean_object* l_String_toListImpl(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_byte_array_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Std_Net_instDecidableEqIPv4Addr_decEq(lean_object*, lean_object*);
uint8_t l_Std_Net_instDecidableEqIPv6Addr_decEq(lean_object*, lean_object*);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_uv_ntop_v4(lean_object*);
lean_object* lean_uv_ntop_v6(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Std_Http_URI_EncodedSegment_encode(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_ByteArray_empty;
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Std_Http_URI_EncodedQueryParam_encode(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_uv_pton_v4(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_getLast_x3f___redArg(lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Http_Internal_Char_isUserInfoChar___boxed(lean_object*);
lean_object* l_Std_Http_URI_EncodedSegment_decode(lean_object*);
extern lean_object* l_Std_Net_instInhabitedIPv4Addr_default;
lean_object* l_Std_Http_URI_EncodedFragment_encode(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Option_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instReprTupleOfRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Prod_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_repr___redArg(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedUserInfo_decode(lean_object*);
lean_object* l_Std_Http_URI_EncodedQueryParam_decode(lean_object*);
lean_object* l_Std_Http_URI_EncodedString_encodeEscaping(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_URI_EncodedUserInfo_encode(lean_object*);
lean_object* l_ByteArray_decEq___boxed(lean_object*, lean_object*);
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
static const lean_string_object l_Std_Http_URI_instInhabitedScheme___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "http"};
static const lean_object* l_Std_Http_URI_instInhabitedScheme___closed__0 = (const lean_object*)&l_Std_Http_URI_instInhabitedScheme___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedScheme = (const lean_object*)&l_Std_Http_URI_instInhabitedScheme___closed__0_value;
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_URI_Scheme_ofString_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_Scheme_ofString_x21_spec__0(lean_object*);
static const lean_string_object l_Std_Http_URI_Scheme_ofString_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Http.Data.URI.Basic"};
static const lean_object* l_Std_Http_URI_Scheme_ofString_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_Scheme_ofString_x21___closed__0_value;
static const lean_string_object l_Std_Http_URI_Scheme_ofString_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Std.Http.URI.Scheme.ofString!"};
static const lean_object* l_Std_Http_URI_Scheme_ofString_x21___closed__1 = (const lean_object*)&l_Std_Http_URI_Scheme_ofString_x21___closed__1_value;
static const lean_string_object l_Std_Http_URI_Scheme_ofString_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid URI scheme: "};
static const lean_object* l_Std_Http_URI_Scheme_ofString_x21___closed__2 = (const lean_object*)&l_Std_Http_URI_Scheme_ofString_x21___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofString_x21(lean_object*);
static const lean_string_object l_Std_Http_URI_Scheme_defaultPort___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "https"};
static const lean_object* l_Std_Http_URI_Scheme_defaultPort___closed__0 = (const lean_object*)&l_Std_Http_URI_Scheme_defaultPort___closed__0_value;
LEAN_EXPORT uint16_t l_Std_Http_URI_Scheme_defaultPort(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_defaultPort___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofPort(uint16_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofPort___boxed(lean_object*);
static lean_once_cell_t l_Std_Http_URI_instInhabitedUserInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instInhabitedUserInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedUserInfo_default;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedUserInfo;
static const lean_string_object l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_URI_instReprUserInfo_repr_spec__1(lean_object*);
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "username"};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__3_value),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7;
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__8_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9_value;
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "password"};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__10 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__10_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__10_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__11 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__11_value;
static const lean_string_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__12 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__12_value;
static lean_once_cell_t l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13;
static lean_once_cell_t l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15_value;
static const lean_ctor_object l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__12_value)}};
static const lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprUserInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprUserInfo_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprUserInfo___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprUserInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprUserInfo = (const lean_object*)&l_Std_Http_URI_instReprUserInfo___closed__0_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqUserInfo_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqUserInfo_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqUserInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqUserInfo_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqUserInfo___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqUserInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqUserInfo = (const lean_object*)&l_Std_Http_URI_instBEqUserInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_UserInfo_ofStrings___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_ofStrings___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_UserInfo_ofStrings___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_UserInfo_ofStrings___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_UserInfo_ofStrings___closed__0 = (const lean_object*)&l_Std_Http_URI_UserInfo_ofStrings___closed__0_value;
static const lean_closure_object l_Std_Http_URI_UserInfo_ofStrings___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Char_isUserInfoChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_UserInfo_ofStrings___closed__1 = (const lean_object*)&l_Std_Http_URI_UserInfo_ofStrings___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_ofStrings(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_username_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_username_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_password_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_password_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_isValidDomainLabel(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_isValidDomainLabel___boxed(lean_object*);
static const lean_string_object l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg___closed__0 = (const lean_object*)&l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_endsInNumber_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_endsInNumber_spec__2___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_endsInNumber_spec__0___boxed(lean_object*);
static const lean_array_object l_Std_Http_URI_endsInNumber___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_endsInNumber___closed__0 = (const lean_object*)&l_Std_Http_URI_endsInNumber___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_endsInNumber___boxed__const__1;
LEAN_EXPORT uint8_t l_Std_Http_URI_endsInNumber(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_endsInNumber___boxed(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_DomainName_ofString_x3f(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_name_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_name_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv4_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv4_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv6_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv6_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_empty_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_empty_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_URI_instInhabitedHost_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instInhabitedHost_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedHost_default;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedHost;
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqHost_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqHost_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqHost___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqHost___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqHost = (const lean_object*)&l_Std_Http_URI_instBEqHost___closed__0_value;
static const lean_string_object l_Std_Http_URI_instReprHost___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Std.Http.URI.Host."};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_URI_instReprHost___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__1_value;
static const lean_string_object l_Std_Http_URI_instReprHost___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ipv4"};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__2_value;
static const lean_string_object l_Std_Http_URI_instReprHost___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ipv6"};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__3_value;
static const lean_string_object l_Std_Http_URI_instReprHost___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Http.URI.Host.empty"};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__4 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_instReprHost___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__4_value)}};
static const lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__5 = (const lean_object*)&l_Std_Http_URI_instReprHost___lam__0___closed__5_value;
static lean_once_cell_t l_Std_Http_URI_instReprHost___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__6;
static lean_once_cell_t l_Std_Http_URI_instReprHost___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprHost___lam__0___closed__7;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprHost___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprHost___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprHost___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprHost___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprHost___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprHost = (const lean_object*)&l_Std_Http_URI_instReprHost___closed__0_value;
static const lean_string_object l_Std_Http_URI_instToStringHost___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Http_URI_instToStringHost___lam__0___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringHost___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_URI_instToStringHost___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Http_URI_instToStringHost___lam__0___closed__1 = (const lean_object*)&l_Std_Http_URI_instToStringHost___lam__0___closed__1_value;
static const lean_string_object l_Std_Http_URI_instToStringHost___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_URI_instToStringHost___lam__0___closed__2 = (const lean_object*)&l_Std_Http_URI_instToStringHost___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringHost___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringHost___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_instToStringHost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instToStringHost___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringHost___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringHost___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instToStringHost = (const lean_object*)&l_Std_Http_URI_instToStringHost___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedPort_default;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedPort;
static const lean_string_object l_Std_Http_URI_instReprPort_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Http.URI.Port.empty"};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instReprPort_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__0_value)}};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__1_value;
static const lean_string_object l_Std_Http_URI_instReprPort_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Std.Http.URI.Port.omitted"};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_instReprPort_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__2_value)}};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__3_value;
static const lean_string_object l_Std_Http_URI_instReprPort_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.Http.URI.Port.value"};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__4 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_instReprPort_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__4_value)}};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__5 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__5_value;
static const lean_ctor_object l_Std_Http_URI_instReprPort_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_URI_instReprPort_repr___closed__6 = (const lean_object*)&l_Std_Http_URI_instReprPort_repr___closed__6_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPort_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPort_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprPort___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprPort_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprPort___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprPort___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprPort = (const lean_object*)&l_Std_Http_URI_instReprPort___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableEqPort_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableEqPort_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableEqPort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableEqPort___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Http_URI_instInhabitedAuthority_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instInhabitedAuthority_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedAuthority_default;
LEAN_EXPORT lean_object* l_Std_Http_URI_instInhabitedAuthority;
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "userInfo"};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "host"};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__5_value;
static lean_once_cell_t l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6;
static const lean_string_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "port"};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__7 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__7_value;
static const lean_ctor_object l_Std_Http_URI_instReprAuthority_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__7_value)}};
static const lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__8_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprAuthority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprAuthority_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprAuthority___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprAuthority___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprAuthority = (const lean_object*)&l_Std_Http_URI_instReprAuthority___closed__0_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqAuthority_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqAuthority_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqAuthority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqAuthority_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqAuthority___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqAuthority___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqAuthority = (const lean_object*)&l_Std_Http_URI_instBEqAuthority___closed__0_value;
static const lean_string_object l_Std_Http_URI_instToStringAuthority___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Http_URI_instToStringAuthority___lam__0___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringAuthority___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_URI_instToStringAuthority___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_Std_Http_URI_instToStringAuthority___lam__0___closed__1 = (const lean_object*)&l_Std_Http_URI_instToStringAuthority___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringAuthority___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_URI_instToStringAuthority___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instToStringAuthority___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringAuthority___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringAuthority___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instToStringAuthority = (const lean_object*)&l_Std_Http_URI_instToStringAuthority___closed__0_value;
static const lean_array_object l_Std_Http_URI_instInhabitedPath_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_instInhabitedPath_default___closed__0 = (const lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instInhabitedPath_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_URI_instInhabitedPath_default___closed__1 = (const lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedPath_default = (const lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedPath = (const lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1_value;
static lean_once_cell_t l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2;
static lean_once_cell_t l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3;
static const lean_ctor_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__4 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__4_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringHost___lam__0___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__5 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__5_value;
static const lean_string_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__6 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__6_value;
static const lean_ctor_object l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__6_value)}};
static const lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__7_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Http_URI_instReprPath_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "segments"};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instReprPath_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_URI_instReprPath_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_URI_instReprPath_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Http_URI_instReprPath_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "absolute"};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__4 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Http_URI_instReprPath_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Http_URI_instReprPath_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_URI_instReprPath_repr___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprPath_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprPath___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprPath___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprPath = (const lean_object*)&l_Std_Http_URI_instReprPath___closed__0_value;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqPath_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqPath_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqPath_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqPath___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqPath___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqPath = (const lean_object*)&l_Std_Http_URI_instBEqPath___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringPath___lam__0(lean_object*);
static const lean_string_object l_Std_Http_URI_instToStringPath___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__0_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__1 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__1_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__2 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__2_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__3 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__3_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__4 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__4_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__5 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__5_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__6 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__6_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__7 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__7_value;
static const lean_ctor_object l_Std_Http_URI_instToStringPath___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__1_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__2_value)}};
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__8 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__8_value;
static const lean_ctor_object l_Std_Http_URI_instToStringPath___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__8_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__3_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__4_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__5_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__6_value)}};
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__9 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__9_value;
static const lean_ctor_object l_Std_Http_URI_instToStringPath___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__9_value),((lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__7_value)}};
static const lean_object* l_Std_Http_URI_instToStringPath___lam__1___closed__10 = (const lean_object*)&l_Std_Http_URI_instToStringPath___lam__1___closed__10_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringPath___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instToStringPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instToStringPath___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instToStringPath___closed__0 = (const lean_object*)&l_Std_Http_URI_instToStringPath___closed__0_value;
static const lean_closure_object l_Std_Http_URI_instToStringPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instToStringPath___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringPath___closed__0_value)} };
static const lean_object* l_Std_Http_URI_instToStringPath___closed__1 = (const lean_object*)&l_Std_Http_URI_instToStringPath___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instToStringPath = (const lean_object*)&l_Std_Http_URI_instToStringPath___closed__1_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_Path_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Path_render___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "./"};
static const lean_object* l_Std_Http_URI_Path_render___closed__0 = (const lean_object*)&l_Std_Http_URI_Path_render___closed__0_value;
static const lean_string_object l_Std_Http_URI_Path_render___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "/."};
static const lean_object* l_Std_Http_URI_Path_render___closed__1 = (const lean_object*)&l_Std_Http_URI_Path_render___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_render(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_render___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parent(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_join(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_join___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_appendEncoded(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ".."};
static const lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___closed__0 = (const lean_object*)&l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_normalize(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_toDecodedSegments(lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_EncodedString_instRepr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__0_value;
static const lean_closure_object l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_repr___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__0_value)} };
static const lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__1_value;
static const lean_closure_object l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instReprTupleOfRepr___redArg___lam__0, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__1_value)} };
static const lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__2 = (const lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__2_value;
static const lean_closure_object l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Prod_repr___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__0_value),((lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__2_value)} };
static const lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__3 = (const lean_object*)&l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2;
static lean_once_cell_t l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3;
static const lean_ctor_object l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__4 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__1_value)}};
static const lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_URI_instReprQuery_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprQuery___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprQuery___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprQuery___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprQuery = (const lean_object*)&l_Std_Http_URI_instReprQuery___closed__0_value;
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_Http_URI_instInhabitedQuery___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_instInhabitedQuery___aux__1___closed__0 = (const lean_object*)&l_Std_Http_URI_instInhabitedQuery___aux__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedQuery___aux__1 = (const lean_object*)&l_Std_Http_URI_instInhabitedQuery___aux__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedQuery = (const lean_object*)&l_Std_Http_URI_instInhabitedQuery___aux__1___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___aux__1___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___aux__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqQuery___aux__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ByteArray_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqQuery___aux__1___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqQuery___aux__1___closed__0_value;
static const lean_closure_object l_Std_Http_URI_instBEqQuery___aux__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqQuery___aux__1___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_URI_instBEqQuery___aux__1___closed__0_value)} };
static const lean_object* l_Std_Http_URI_instBEqQuery___aux__1___closed__1 = (const lean_object*)&l_Std_Http_URI_instBEqQuery___aux__1___closed__1_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___aux__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqQuery___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqQuery___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqQuery___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqQuery = (const lean_object*)&l_Std_Http_URI_instBEqQuery___closed__0_value;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Http_URI_Query_names___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_Query_names___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_names___closed__0_value;
static lean_once_cell_t l_Std_Http_URI_Query_names___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_Query_names___closed__1;
static lean_once_cell_t l_Std_Http_URI_Query_names___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_Query_names___closed__2;
static lean_once_cell_t l_Std_Http_URI_Query_names___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_URI_Query_names___closed__3;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_names(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_names___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_values(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toArray(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Query_formatQueryParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_Std_Http_URI_Query_formatQueryParam___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_formatQueryParam___closed__0_value;
static const lean_string_object l_Std_Http_URI_Query_formatQueryParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "%3D"};
static const lean_object* l_Std_Http_URI_Query_formatQueryParam___closed__1 = (const lean_object*)&l_Std_Http_URI_Query_formatQueryParam___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_formatQueryParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findEncoded_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findEncoded_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Query_nameIs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Query_nameIs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAllEncoded(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAllEncoded___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAll___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_insertEncoded(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Http_URI_Query_empty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_Query_empty___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_empty___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Query_empty = (const lean_object*)&l_Std_Http_URI_Query_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_ofList(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_Query_containsEncoded(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_containsEncoded___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_Query_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_eraseEncoded(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_eraseEncoded___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_erase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_erase___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_URI_Query_get___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_URI_instToStringHost___lam__0___closed__2_value)}};
static const lean_object* l_Std_Http_URI_Query_get___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_get___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_getD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_getD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_set(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_set___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Query_toRawString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "&"};
static const lean_object* l_Std_Http_URI_Query_toRawString___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_toRawString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toRawString(lean_object*);
LEAN_EXPORT const lean_object* l_Std_Http_URI_Query_instEmptyCollection = (const lean_object*)&l_Std_Http_URI_Query_empty___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instSingletonProdString___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_URI_Query_instSingletonProdString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Query_instSingletonProdString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_Query_instSingletonProdString___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_instSingletonProdString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Query_instSingletonProdString = (const lean_object*)&l_Std_Http_URI_Query_instSingletonProdString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instInsertProdString___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_Query_instInsertProdString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Query_instInsertProdString___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_Query_instInsertProdString___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_instInsertProdString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Query_instInsertProdString = (const lean_object*)&l_Std_Http_URI_Query_instInsertProdString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instToString___lam__0(lean_object*);
static const lean_string_object l_Std_Http_URI_Query_instToString___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_Std_Http_URI_Query_instToString___lam__1___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_instToString___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instToString___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_Query_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Query_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_Query_instToString___closed__0 = (const lean_object*)&l_Std_Http_URI_Query_instToString___closed__0_value;
static const lean_closure_object l_Std_Http_URI_Query_instToString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Query_instToString___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Http_URI_Query_instToString___closed__0_value)} };
static const lean_object* l_Std_Http_URI_Query_instToString___closed__1 = (const lean_object*)&l_Std_Http_URI_Query_instToString___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Query_instToString = (const lean_object*)&l_Std_Http_URI_Query_instToString___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Std_Http_URI_Query_formatOption_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_formatOption(lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_instReprURI_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scheme"};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__2 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__2_value),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__3 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__3_value;
static lean_once_cell_t l_Std_Http_instReprURI_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instReprURI_repr___redArg___closed__4;
static const lean_string_object l_Std_Http_instReprURI_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "authority"};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__5 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__6 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Http_instReprURI_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instReprURI_repr___redArg___closed__7;
static const lean_string_object l_Std_Http_instReprURI_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "path"};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__8 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__8_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__9 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__9_value;
static const lean_string_object l_Std_Http_instReprURI_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "query"};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__10 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__10_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__10_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__11 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__11_value;
static lean_once_cell_t l_Std_Http_instReprURI_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_instReprURI_repr___redArg___closed__12;
static const lean_string_object l_Std_Http_instReprURI_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fragment"};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__13 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__13_value;
static const lean_ctor_object l_Std_Http_instReprURI_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__13_value)}};
static const lean_object* l_Std_Http_instReprURI_repr___redArg___closed__14 = (const lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__14_value;
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instReprURI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instReprURI_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instReprURI___closed__0 = (const lean_object*)&l_Std_Http_instReprURI___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instReprURI = (const lean_object*)&l_Std_Http_instReprURI___closed__0_value;
static const lean_ctor_object l_Std_Http_instInhabitedURI_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instInhabitedScheme___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_instInhabitedURI_default___closed__0 = (const lean_object*)&l_Std_Http_instInhabitedURI_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedURI_default = (const lean_object*)&l_Std_Http_instInhabitedURI_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedURI = (const lean_object*)&l_Std_Http_instInhabitedURI_default___closed__0_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_instBEqURI_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instBEqURI_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instBEqURI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instBEqURI_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instBEqURI___closed__0 = (const lean_object*)&l_Std_Http_instBEqURI___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instBEqURI = (const lean_object*)&l_Std_Http_instBEqURI___closed__0_value;
static const lean_string_object l_Std_Http_instToStringURI___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Std_Http_instToStringURI___lam__0___closed__0 = (const lean_object*)&l_Std_Http_instToStringURI___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_instToStringURI___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "//"};
static const lean_object* l_Std_Http_instToStringURI___lam__0___closed__1 = (const lean_object*)&l_Std_Http_instToStringURI___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_instToStringURI___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_instToStringURI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instToStringURI___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instToStringURI___closed__0 = (const lean_object*)&l_Std_Http_instToStringURI___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instToStringURI = (const lean_object*)&l_Std_Http_instToStringURI___closed__0_value;
static const lean_array_object l_Std_Http_URI_instInhabitedBuilder_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_URI_instInhabitedBuilder_default___closed__0 = (const lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instInhabitedBuilder_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 0, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__0_value),((lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_URI_instInhabitedBuilder_default___closed__1 = (const lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedBuilder_default = (const lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedBuilder = (const lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Builder_empty = (const lean_object*)&l_Std_Http_URI_instInhabitedBuilder_default___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setScheme_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_Builder_setScheme_x21_spec__0(lean_object*);
static const lean_string_object l_Std_Http_URI_Builder_setScheme_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Std.Http.URI.Builder.setScheme!"};
static const lean_object* l_Std_Http_URI_Builder_setScheme_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_Builder_setScheme_x21___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setScheme_x21(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_URI_Builder_setUserInfo___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setUserInfo___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_URI_Builder_setUserInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Builder_setUserInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_Builder_setUserInfo___closed__0 = (const lean_object*)&l_Std_Http_URI_Builder_setUserInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setUserInfo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHost_x3f(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_URI_Builder_setHost_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Std.Http.URI.Builder.setHost!"};
static const lean_object* l_Std_Http_URI_Builder_setHost_x21___closed__0 = (const lean_object*)&l_Std_Http_URI_Builder_setHost_x21___closed__0_value;
static const lean_string_object l_Std_Http_URI_Builder_setHost_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid host: "};
static const lean_object* l_Std_Http_URI_Builder_setHost_x21___closed__1 = (const lean_object*)&l_Std_Http_URI_Builder_setHost_x21___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHost_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHostIPv4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHostIPv6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPort(lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPort___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_appendPathSegment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_addQueryParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_addQueryFlag(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setQuery(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setFragment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_build(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_withScheme_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_withAuthority(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_withPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_withQuery(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_withFragment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_normalize(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprOrigin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprOrigin_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprOrigin___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprOrigin___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprOrigin = (const lean_object*)&l_Std_Http_URI_instReprOrigin___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqOrigin_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqOrigin_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqOrigin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqOrigin_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqOrigin___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqOrigin___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqOrigin = (const lean_object*)&l_Std_Http_URI_instBEqOrigin___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Origin_hostHeader(lean_object*);
static const lean_string_object l_Std_Http_URI_Origin_instToString___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "://"};
static const lean_object* l_Std_Http_URI_Origin_instToString___lam__0___closed__0 = (const lean_object*)&l_Std_Http_URI_Origin_instToString___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_Origin_instToString___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_URI_Origin_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_Origin_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_Origin_instToString___closed__0 = (const lean_object*)&l_Std_Http_URI_Origin_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_Origin_instToString = (const lean_object*)&l_Std_Http_URI_Origin_instToString___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_instReprURI_repr___redArg___closed__6_value)}};
static const lean_object* l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__0_value),((lean_object*)&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__1 = (const lean_object*)&l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instReprRelativeRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instReprRelativeRef_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instReprRelativeRef___closed__0 = (const lean_object*)&l_Std_Http_URI_instReprRelativeRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instReprRelativeRef = (const lean_object*)&l_Std_Http_URI_instReprRelativeRef___closed__0_value;
static const lean_ctor_object l_Std_Http_URI_instInhabitedRelativeRef_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_URI_instInhabitedRelativeRef_default___closed__0 = (const lean_object*)&l_Std_Http_URI_instInhabitedRelativeRef_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedRelativeRef_default = (const lean_object*)&l_Std_Http_URI_instInhabitedRelativeRef_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instInhabitedRelativeRef = (const lean_object*)&l_Std_Http_URI_instInhabitedRelativeRef_default___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqRelativeRef_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqRelativeRef_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_URI_instBEqRelativeRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_URI_instBEqRelativeRef_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_URI_instBEqRelativeRef___closed__0 = (const lean_object*)&l_Std_Http_URI_instBEqRelativeRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_URI_instBEqRelativeRef = (const lean_object*)&l_Std_Http_URI_instBEqRelativeRef___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_instToStringRelativeRef___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_instToStringRelativeRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instToStringRelativeRef___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instToStringRelativeRef___closed__0 = (const lean_object*)&l_Std_Http_instToStringRelativeRef___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instToStringRelativeRef = (const lean_object*)&l_Std_Http_instToStringRelativeRef___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_absolute_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_absolute_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_relative_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_URIReference_relative_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_instReprURIReference_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Std.Http.URIReference.absolute"};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__0 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_instReprURIReference_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURIReference_repr___closed__0_value)}};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__1 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__1_value;
static const lean_ctor_object l_Std_Http_instReprURIReference_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprURIReference_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__2 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__2_value;
static const lean_string_object l_Std_Http_instReprURIReference_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Std.Http.URIReference.relative"};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__3 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__3_value;
static const lean_ctor_object l_Std_Http_instReprURIReference_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprURIReference_repr___closed__3_value)}};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__4 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__4_value;
static const lean_ctor_object l_Std_Http_instReprURIReference_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprURIReference_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instReprURIReference_repr___closed__5 = (const lean_object*)&l_Std_Http_instReprURIReference_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Std_Http_instReprURIReference_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instReprURIReference_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instReprURIReference___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instReprURIReference_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instReprURIReference___closed__0 = (const lean_object*)&l_Std_Http_instReprURIReference___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instReprURIReference = (const lean_object*)&l_Std_Http_instReprURIReference___closed__0_value;
static const lean_ctor_object l_Std_Http_instInhabitedURIReference_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_instInhabitedURI_default___closed__0_value)}};
static const lean_object* l_Std_Http_instInhabitedURIReference_default___closed__0 = (const lean_object*)&l_Std_Http_instInhabitedURIReference_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedURIReference_default = (const lean_object*)&l_Std_Http_instInhabitedURIReference_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedURIReference = (const lean_object*)&l_Std_Http_instInhabitedURIReference_default___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_instToStringURIReference___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_instToStringURIReference___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instToStringURIReference___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instToStringURIReference___closed__0 = (const lean_object*)&l_Std_Http_instToStringURIReference___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instToStringURIReference = (const lean_object*)&l_Std_Http_instToStringURIReference___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_absoluteForm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_absoluteForm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authorityForm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authorityForm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_asteriskForm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_asteriskForm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_instInhabitedRequestTarget_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_instInhabitedPath_default___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_instInhabitedRequestTarget_default___closed__0 = (const lean_object*)&l_Std_Http_instInhabitedRequestTarget_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedRequestTarget_default = (const lean_object*)&l_Std_Http_instInhabitedRequestTarget_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instInhabitedRequestTarget = (const lean_object*)&l_Std_Http_instInhabitedRequestTarget_default___closed__0_value;
static const lean_string_object l_Std_Http_instReprRequestTarget_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Std.Http.RequestTarget.asteriskForm"};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__0 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__0_value)}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__1 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__1_value;
static const lean_string_object l_Std_Http_instReprRequestTarget_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Std.Http.RequestTarget.originForm"};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__2 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__2_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__2_value)}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__3 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__3_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__4 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__4_value;
static const lean_string_object l_Std_Http_instReprRequestTarget_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Std.Http.RequestTarget.absoluteForm"};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__5 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__5_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__5_value)}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__6 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__6_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__7 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__7_value;
static const lean_string_object l_Std_Http_instReprRequestTarget_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Http.RequestTarget.authorityForm"};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__8 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__8_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__8_value)}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__9 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__9_value;
static const lean_ctor_object l_Std_Http_instReprRequestTarget_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_instReprRequestTarget_repr___closed__10 = (const lean_object*)&l_Std_Http_instReprRequestTarget_repr___closed__10_value;
LEAN_EXPORT lean_object* l_Std_Http_instReprRequestTarget_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_instReprRequestTarget_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_instReprRequestTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_instReprRequestTarget_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_instReprRequestTarget___closed__0 = (const lean_object*)&l_Std_Http_instReprRequestTarget___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_instReprRequestTarget = (const lean_object*)&l_Std_Http_instReprRequestTarget___closed__0_value;
static const lean_ctor_object l_Std_Http_RequestTarget_path___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_URI_Query_names___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_RequestTarget_path___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_path___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_path(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_path___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_query(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_query___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authority_x3f(lean_object*);
static const lean_string_object l_Std_Http_RequestTarget_instToString___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Std_Http_RequestTarget_instToString___lam__0___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_instToString___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_instToString___lam__0(lean_object*);
static const lean_closure_object l_Std_Http_RequestTarget_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_RequestTarget_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_RequestTarget_instToString___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_RequestTarget_instToString = (const lean_object*)&l_Std_Http_RequestTarget_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_instEncodeV11___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_RequestTarget_instEncodeV11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_RequestTarget_instEncodeV11___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_RequestTarget_instEncodeV11___closed__0 = (const lean_object*)&l_Std_Http_RequestTarget_instEncodeV11___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_RequestTarget_instEncodeV11 = (const lean_object*)&l_Std_Http_RequestTarget_instEncodeV11___closed__0_value;
LEAN_EXPORT lean_object* l_String_mapAux___at___00Std_Http_URI_Scheme_ofString_x3f_spec__0(lean_object* v_s_3_, lean_object* v_p_4_){
_start:
{
lean_object* v___y_6_; lean_object* v___y_7_; uint32_t v___y_11_; lean_object* v___x_23_; uint8_t v_decide_24_; 
v___x_23_ = lean_string_utf8_byte_size(v_s_3_);
v_decide_24_ = lean_nat_dec_eq(v_p_4_, v___x_23_);
if (v_decide_24_ == 0)
{
uint32_t v___x_25_; uint32_t v___x_26_; uint8_t v___x_27_; 
v___x_25_ = lean_string_utf8_get_fast(v_s_3_, v_p_4_);
v___x_26_ = 65;
v___x_27_ = lean_uint32_dec_le(v___x_26_, v___x_25_);
if (v___x_27_ == 0)
{
v___y_11_ = v___x_25_;
goto v___jp_10_;
}
else
{
uint32_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 90;
v___x_29_ = lean_uint32_dec_le(v___x_25_, v___x_28_);
if (v___x_29_ == 0)
{
v___y_11_ = v___x_25_;
goto v___jp_10_;
}
else
{
uint32_t v___x_30_; uint32_t v___x_31_; 
v___x_30_ = 32;
v___x_31_ = lean_uint32_add(v___x_25_, v___x_30_);
v___y_11_ = v___x_31_;
goto v___jp_10_;
}
}
}
else
{
lean_dec(v_p_4_);
return v_s_3_;
}
v___jp_5_:
{
lean_object* v___x_8_; 
v___x_8_ = lean_nat_add(v_p_4_, v___y_7_);
lean_dec(v_p_4_);
v_s_3_ = v___y_6_;
v_p_4_ = v___x_8_;
goto _start;
}
v___jp_10_:
{
lean_object* v___x_12_; uint32_t v___x_13_; uint8_t v___x_14_; 
lean_inc(v_p_4_);
v___x_12_ = lean_string_utf8_set(v_s_3_, v_p_4_, v___y_11_);
v___x_13_ = 127;
v___x_14_ = lean_uint32_dec_le(v___y_11_, v___x_13_);
if (v___x_14_ == 0)
{
uint32_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = 2047;
v___x_16_ = lean_uint32_dec_le(v___y_11_, v___x_15_);
if (v___x_16_ == 0)
{
uint32_t v___x_17_; uint8_t v___x_18_; 
v___x_17_ = 65535;
v___x_18_ = lean_uint32_dec_le(v___y_11_, v___x_17_);
if (v___x_18_ == 0)
{
lean_object* v___x_19_; 
v___x_19_ = lean_unsigned_to_nat(4u);
v___y_6_ = v___x_12_;
v___y_7_ = v___x_19_;
goto v___jp_5_;
}
else
{
lean_object* v___x_20_; 
v___x_20_ = lean_unsigned_to_nat(3u);
v___y_6_ = v___x_12_;
v___y_7_ = v___x_20_;
goto v___jp_5_;
}
}
else
{
lean_object* v___x_21_; 
v___x_21_ = lean_unsigned_to_nat(2u);
v___y_6_ = v___x_12_;
v___y_7_ = v___x_21_;
goto v___jp_5_;
}
}
else
{
lean_object* v___x_22_; 
v___x_22_ = lean_unsigned_to_nat(1u);
v___y_6_ = v___x_12_;
v___y_7_ = v___x_22_;
goto v___jp_5_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1(lean_object* v_x_32_){
_start:
{
if (!lean_is_scalar(v_x_32_))
{
lean_object* v_head_34_; lean_object* v_tail_35_; uint32_t v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v_head_34_ = lean_ctor_get(v_x_32_, 0);
v_tail_35_ = lean_ctor_get(v_x_32_, 1);
v___x_65_ = lean_unbox_uint32(v_head_34_);
v___x_66_ = lean_uint32_to_nat(v___x_65_);
v___x_67_ = lean_unsigned_to_nat(128u);
v___x_68_ = lean_nat_dec_lt(v___x_66_, v___x_67_);
lean_dec(v___x_66_);
if (v___x_68_ == 0)
{
goto v___jp_36_;
}
else
{
uint32_t v___x_69_; uint32_t v___x_70_; uint8_t v___x_71_; 
v___x_69_ = 48;
v___x_70_ = lean_unbox_uint32(v_head_34_);
v___x_71_ = lean_uint32_dec_le(v___x_69_, v___x_70_);
if (v___x_71_ == 0)
{
goto v___jp_57_;
}
else
{
uint32_t v___x_72_; uint32_t v___x_73_; uint8_t v___x_74_; 
v___x_72_ = 57;
v___x_73_ = lean_unbox_uint32(v_head_34_);
v___x_74_ = lean_uint32_dec_le(v___x_73_, v___x_72_);
if (v___x_74_ == 0)
{
goto v___jp_57_;
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
}
v___jp_36_:
{
uint32_t v___x_37_; uint32_t v___x_38_; uint8_t v___x_39_; 
v___x_37_ = 43;
v___x_38_ = lean_unbox_uint32(v_head_34_);
v___x_39_ = lean_uint32_dec_eq(v___x_38_, v___x_37_);
if (v___x_39_ == 0)
{
uint32_t v___x_40_; uint32_t v___x_41_; uint8_t v___x_42_; 
v___x_40_ = 45;
v___x_41_ = lean_unbox_uint32(v_head_34_);
v___x_42_ = lean_uint32_dec_eq(v___x_41_, v___x_40_);
if (v___x_42_ == 0)
{
uint32_t v___x_43_; uint32_t v___x_44_; uint8_t v___x_45_; 
v___x_43_ = 46;
v___x_44_ = lean_unbox_uint32(v_head_34_);
v___x_45_ = lean_uint32_dec_eq(v___x_44_, v___x_43_);
if (v___x_45_ == 0)
{
return v___x_45_;
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
v___jp_49_:
{
uint32_t v___x_50_; uint32_t v___x_51_; uint8_t v___x_52_; 
v___x_50_ = 97;
v___x_51_ = lean_unbox_uint32(v_head_34_);
v___x_52_ = lean_uint32_dec_le(v___x_50_, v___x_51_);
if (v___x_52_ == 0)
{
goto v___jp_36_;
}
else
{
uint32_t v___x_53_; uint32_t v___x_54_; uint8_t v___x_55_; 
v___x_53_ = 122;
v___x_54_ = lean_unbox_uint32(v_head_34_);
v___x_55_ = lean_uint32_dec_le(v___x_54_, v___x_53_);
if (v___x_55_ == 0)
{
goto v___jp_36_;
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
}
v___jp_57_:
{
uint32_t v___x_58_; uint32_t v___x_59_; uint8_t v___x_60_; 
v___x_58_ = 65;
v___x_59_ = lean_unbox_uint32(v_head_34_);
v___x_60_ = lean_uint32_dec_le(v___x_58_, v___x_59_);
if (v___x_60_ == 0)
{
goto v___jp_49_;
}
else
{
uint32_t v___x_61_; uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_61_ = 90;
v___x_62_ = lean_unbox_uint32(v_head_34_);
v___x_63_ = lean_uint32_dec_le(v___x_62_, v___x_61_);
if (v___x_63_ == 0)
{
goto v___jp_49_;
}
else
{
v_x_32_ = v_tail_35_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_33_; 
v___x_33_ = 1;
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1___boxed(lean_object* v_x_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1(v_x_76_);
lean_dec(v_x_76_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofString_x3f(lean_object* v_s_79_){
_start:
{
lean_object* v___x_80_; lean_object* v_lower_81_; uint8_t v___x_82_; 
v___x_80_ = lean_unsigned_to_nat(0u);
v_lower_81_ = l_String_mapAux___at___00Std_Http_URI_Scheme_ofString_x3f_spec__0(v_s_79_, v___x_80_);
lean_inc_ref(v_lower_81_);
v___x_82_ = l_Std_Http_Internal_instDecidableIsLowerCase(v_lower_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; 
lean_dec_ref(v_lower_81_);
v___x_83_ = lean_box(0);
return v___x_83_;
}
else
{
lean_object* v___x_84_; uint8_t v___x_85_; 
lean_inc_ref(v_lower_81_);
v___x_84_ = l_String_toListImpl(v_lower_81_);
v___x_85_ = l_List_all___at___00Std_Http_URI_Scheme_ofString_x3f_spec__1(v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; 
lean_dec(v___x_84_);
lean_dec_ref(v_lower_81_);
v___x_86_ = lean_box(0);
return v___x_86_;
}
else
{
lean_object* v___x_87_; 
v___x_87_ = l_List_head_x3f___redArg(v___x_84_);
lean_dec(v___x_84_);
if (!lean_is_scalar(v___x_87_))
{
lean_object* v_val_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_112_; 
v_val_89_ = lean_ctor_get(v___x_87_, 0);
v_isSharedCheck_112_ = !lean_is_exclusive(v___x_87_);
if (v_isSharedCheck_112_ == 0)
{
v___x_91_ = v___x_87_;
v_isShared_92_ = v_isSharedCheck_112_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_val_89_);
lean_dec(v___x_87_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_112_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
uint32_t v___x_105_; uint32_t v___x_106_; uint8_t v___x_107_; 
v___x_105_ = 65;
v___x_106_ = lean_unbox_uint32(v_val_89_);
v___x_107_ = lean_uint32_dec_le(v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
goto v___jp_93_;
}
else
{
uint32_t v___x_108_; uint32_t v___x_109_; uint8_t v___x_110_; 
v___x_108_ = 90;
v___x_109_ = lean_unbox_uint32(v_val_89_);
v___x_110_ = lean_uint32_dec_le(v___x_109_, v___x_108_);
if (v___x_110_ == 0)
{
goto v___jp_93_;
}
else
{
lean_object* v___x_111_; 
lean_del_object(v___x_91_);
lean_dec(v_val_89_);
v___x_111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_111_, 0, v_lower_81_);
return v___x_111_;
}
}
v___jp_93_:
{
uint32_t v___x_94_; uint32_t v___x_95_; uint8_t v___x_96_; 
v___x_94_ = 97;
v___x_95_ = lean_unbox_uint32(v_val_89_);
v___x_96_ = lean_uint32_dec_le(v___x_94_, v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
lean_del_object(v___x_91_);
lean_dec(v_val_89_);
lean_dec_ref(v_lower_81_);
v___x_97_ = lean_box(0);
return v___x_97_;
}
else
{
uint32_t v___x_98_; uint32_t v___x_99_; uint8_t v___x_100_; 
v___x_98_ = 122;
v___x_99_ = lean_unbox_uint32(v_val_89_);
lean_dec(v_val_89_);
v___x_100_ = lean_uint32_dec_le(v___x_99_, v___x_98_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; 
lean_del_object(v___x_91_);
lean_dec_ref(v_lower_81_);
v___x_101_ = lean_box(0);
return v___x_101_;
}
else
{
lean_object* v___x_103_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v_lower_81_);
v___x_103_ = v___x_91_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v_lower_81_);
v___x_103_ = v_reuseFailAlloc_104_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
return v___x_103_;
}
}
}
}
}
}
else
{
lean_object* v___x_88_; 
lean_dec_ref(v_lower_81_);
v___x_88_ = lean_box(0);
return v___x_88_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_Scheme_ofString_x21_spec__0(lean_object* v_msg_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = ((lean_object*)(l_Std_Http_URI_instInhabitedScheme___closed__0));
v___x_115_ = lean_panic_fn_borrowed(v___x_114_, v_msg_113_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofString_x21(lean_object* v_s_119_){
_start:
{
lean_object* v___x_120_; 
lean_inc_ref(v_s_119_);
v___x_120_ = l_Std_Http_URI_Scheme_ofString_x3f(v_s_119_);
if (!lean_is_scalar(v___x_120_))
{
lean_object* v_val_130_; 
lean_dec_ref(v_s_119_);
v_val_130_ = lean_ctor_get(v___x_120_, 0);
lean_inc(v_val_130_);
lean_dec_ref_known(v___x_120_, 1);
return v_val_130_;
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_121_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__0));
v___x_122_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__1));
v___x_123_ = lean_unsigned_to_nat(86u);
v___x_124_ = lean_unsigned_to_nat(12u);
v___x_125_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__2));
v___x_126_ = l_String_quote(v_s_119_);
v___x_127_ = lean_string_append(v___x_125_, v___x_126_);
lean_dec_ref(v___x_126_);
v___x_128_ = l_mkPanicMessageWithDecl(v___x_121_, v___x_122_, v___x_123_, v___x_124_, v___x_127_);
lean_dec_ref(v___x_127_);
v___x_129_ = l_panic___at___00Std_Http_URI_Scheme_ofString_x21_spec__0(v___x_128_);
return v___x_129_;
}
}
}
LEAN_EXPORT uint16_t l_Std_Http_URI_Scheme_defaultPort(lean_object* v_scheme_132_){
_start:
{
lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_133_ = ((lean_object*)(l_Std_Http_URI_Scheme_defaultPort___closed__0));
v___x_134_ = lean_string_dec_eq(v_scheme_132_, v___x_133_);
if (v___x_134_ == 0)
{
uint16_t v___x_135_; 
v___x_135_ = 80;
return v___x_135_;
}
else
{
uint16_t v___x_136_; 
v___x_136_ = 443;
return v___x_136_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_defaultPort___boxed(lean_object* v_scheme_137_){
_start:
{
uint16_t v_res_138_; lean_object* v_r_139_; 
v_res_138_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_137_);
lean_dec_ref(v_scheme_137_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofPort(uint16_t v_port_140_){
_start:
{
uint16_t v___x_141_; uint8_t v___x_142_; 
v___x_141_ = 443;
v___x_142_ = lean_uint16_dec_eq(v_port_140_, v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; 
v___x_143_ = ((lean_object*)(l_Std_Http_URI_instInhabitedScheme___closed__0));
return v___x_143_;
}
else
{
lean_object* v___x_144_; 
v___x_144_ = ((lean_object*)(l_Std_Http_URI_Scheme_defaultPort___closed__0));
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Scheme_ofPort___boxed(lean_object* v_port_145_){
_start:
{
uint16_t v_port_boxed_146_; lean_object* v_res_147_; 
v_port_boxed_146_ = lean_unbox(v_port_145_);
v_res_147_ = l_Std_Http_URI_Scheme_ofPort(v_port_boxed_146_);
return v_res_147_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedUserInfo_default___closed__0(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = lean_box(0);
v___x_149_ = l_ByteArray_empty;
v___x_150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v___x_148_);
return v___x_150_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedUserInfo_default(void){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = lean_obj_once(&l_Std_Http_URI_instInhabitedUserInfo_default___closed__0, &l_Std_Http_URI_instInhabitedUserInfo_default___closed__0_once, _init_l_Std_Http_URI_instInhabitedUserInfo_default___closed__0);
return v___x_151_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedUserInfo(void){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Std_Http_URI_instInhabitedUserInfo_default;
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0(lean_object* v_x_159_, lean_object* v_x_160_){
_start:
{
if (!lean_is_scalar(v_x_159_))
{
lean_object* v_val_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_174_; 
v_val_162_ = lean_ctor_get(v_x_159_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_174_ == 0)
{
v___x_164_ = v_x_159_;
v_isShared_165_ = v_isSharedCheck_174_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_val_162_);
lean_dec(v_x_159_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_174_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_166_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_167_ = lean_string_from_utf8_unchecked(v_val_162_);
v___x_168_ = l_String_quote(v___x_167_);
if (v_isShared_165_ == 0)
{
lean_ctor_set_tag(v___x_164_, 3);
lean_ctor_set(v___x_164_, 0, v___x_168_);
v___x_170_ = v___x_164_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_168_);
v___x_170_ = v_reuseFailAlloc_173_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_166_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = l_Repr_addAppParen(v___x_171_, v_x_160_);
return v___x_172_;
}
}
}
else
{
lean_object* v___x_161_; 
v___x_161_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___boxed(lean_object* v_x_175_, lean_object* v_x_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0(v_x_175_, v_x_176_);
lean_dec(v_x_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Http_URI_instReprUserInfo_repr_spec__1(lean_object* v_a_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = lean_nat_to_int(v_a_178_);
return v___x_179_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = lean_unsigned_to_nat(12u);
v___x_194_ = lean_nat_to_int(v___x_193_);
return v___x_194_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__0));
v___x_203_ = lean_string_length(v___x_202_);
return v___x_203_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__13);
v___x_205_ = lean_nat_to_int(v___x_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr___redArg(lean_object* v_x_210_){
_start:
{
lean_object* v_username_211_; lean_object* v_password_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_247_; 
v_username_211_ = lean_ctor_get(v_x_210_, 0);
v_password_212_ = lean_ctor_get(v_x_210_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_x_210_);
if (v_isSharedCheck_247_ == 0)
{
v___x_214_ = v_x_210_;
v_isShared_215_ = v_isSharedCheck_247_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_password_212_);
lean_inc(v_username_211_);
lean_dec(v_x_210_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_247_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_223_; 
v___x_216_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_217_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__6));
v___x_218_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7);
v___x_219_ = lean_string_from_utf8_unchecked(v_username_211_);
v___x_220_ = l_String_quote(v___x_219_);
v___x_221_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
if (v_isShared_215_ == 0)
{
lean_ctor_set_tag(v___x_214_, 4);
lean_ctor_set(v___x_214_, 1, v___x_221_);
lean_ctor_set(v___x_214_, 0, v___x_218_);
v___x_223_ = v___x_214_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_221_);
v___x_223_ = v_reuseFailAlloc_246_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
uint8_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_224_ = 0;
v___x_225_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set_uint8(v___x_225_, sizeof(void*)*1, v___x_224_);
v___x_226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_217_);
lean_ctor_set(v___x_226_, 1, v___x_225_);
v___x_227_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_228_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_226_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
v___x_229_ = lean_box(1);
v___x_230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_228_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
v___x_231_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__11));
v___x_232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_232_, 0, v___x_230_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v___x_233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v___x_216_);
v___x_234_ = lean_unsigned_to_nat(0u);
v___x_235_ = l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0(v_password_212_, v___x_234_);
v___x_236_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_218_);
lean_ctor_set(v___x_236_, 1, v___x_235_);
v___x_237_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*1, v___x_224_);
v___x_238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_233_);
lean_ctor_set(v___x_238_, 1, v___x_237_);
v___x_239_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_240_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
lean_ctor_set(v___x_241_, 1, v___x_238_);
v___x_242_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_243_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_241_);
lean_ctor_set(v___x_243_, 1, v___x_242_);
v___x_244_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_239_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
v___x_245_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set_uint8(v___x_245_, sizeof(void*)*1, v___x_224_);
return v___x_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr(lean_object* v_x_248_, lean_object* v_prec_249_){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = l_Std_Http_URI_instReprUserInfo_repr___redArg(v_x_248_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprUserInfo_repr___boxed(lean_object* v_x_251_, lean_object* v_prec_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Std_Http_URI_instReprUserInfo_repr(v_x_251_, v_prec_252_);
lean_dec(v_prec_252_);
return v_res_253_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0(lean_object* v_x_256_, lean_object* v_x_257_){
_start:
{
if (!lean_is_scalar(v_x_256_))
{
if (!lean_is_scalar(v_x_257_))
{
lean_object* v_val_261_; lean_object* v_val_262_; uint8_t v___x_263_; 
v_val_261_ = lean_ctor_get(v_x_256_, 0);
v_val_262_ = lean_ctor_get(v_x_257_, 0);
v___x_263_ = lean_sarray_dec_eq(v_val_261_, v_val_262_);
return v___x_263_;
}
else
{
uint8_t v___x_260_; 
v___x_260_ = 0;
return v___x_260_;
}
}
else
{
if (!lean_is_scalar(v_x_257_))
{
uint8_t v___x_259_; 
v___x_259_ = 0;
return v___x_259_;
}
else
{
uint8_t v___x_258_; 
v___x_258_ = 1;
return v___x_258_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0___boxed(lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
uint8_t v_res_266_; lean_object* v_r_267_; 
v_res_266_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0(v_x_264_, v_x_265_);
lean_dec(v_x_265_);
lean_dec(v_x_264_);
v_r_267_ = lean_box(v_res_266_);
return v_r_267_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqUserInfo_beq(lean_object* v_x_268_, lean_object* v_x_269_){
_start:
{
lean_object* v_username_270_; lean_object* v_password_271_; lean_object* v_username_272_; lean_object* v_password_273_; uint8_t v___x_274_; 
v_username_270_ = lean_ctor_get(v_x_268_, 0);
v_password_271_ = lean_ctor_get(v_x_268_, 1);
v_username_272_ = lean_ctor_get(v_x_269_, 0);
v_password_273_ = lean_ctor_get(v_x_269_, 1);
v___x_274_ = lean_sarray_dec_eq(v_username_270_, v_username_272_);
if (v___x_274_ == 0)
{
return v___x_274_;
}
else
{
uint8_t v___x_275_; 
v___x_275_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqUserInfo_beq_spec__0(v_password_271_, v_password_273_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqUserInfo_beq___boxed(lean_object* v_x_276_, lean_object* v_x_277_){
_start:
{
uint8_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = l_Std_Http_URI_instBEqUserInfo_beq(v_x_276_, v_x_277_);
lean_dec_ref(v_x_277_);
lean_dec_ref(v_x_276_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_UserInfo_ofStrings___lam__0(uint8_t v_x_282_){
_start:
{
uint8_t v___x_283_; uint8_t v___x_284_; 
v___x_283_ = 58;
v___x_284_ = lean_uint8_dec_eq(v_x_282_, v___x_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_ofStrings___lam__0___boxed(lean_object* v_x_285_){
_start:
{
uint8_t v_x_52__boxed_286_; uint8_t v_res_287_; lean_object* v_r_288_; 
v_x_52__boxed_286_ = lean_unbox(v_x_285_);
v_res_287_ = l_Std_Http_URI_UserInfo_ofStrings___lam__0(v_x_52__boxed_286_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_ofStrings(lean_object* v_username_291_, lean_object* v_password_292_){
_start:
{
lean_object* v___f_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___f_293_ = ((lean_object*)(l_Std_Http_URI_UserInfo_ofStrings___closed__0));
v___x_294_ = ((lean_object*)(l_Std_Http_URI_UserInfo_ofStrings___closed__1));
v___x_295_ = l_Std_Http_URI_EncodedString_encodeEscaping(v___x_294_, v_username_291_, v___f_293_);
if (!lean_is_scalar(v_password_292_))
{
lean_object* v_val_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_307_; 
v_val_298_ = lean_ctor_get(v_password_292_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v_password_292_);
if (v_isSharedCheck_307_ == 0)
{
v___x_300_ = v_password_292_;
v_isShared_301_ = v_isSharedCheck_307_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_val_298_);
lean_dec(v_password_292_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_307_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; lean_object* v___x_304_; 
v___x_302_ = l_Std_Http_URI_EncodedUserInfo_encode(v_val_298_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 0, v___x_302_);
v___x_304_ = v___x_300_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_302_);
v___x_304_ = v_reuseFailAlloc_306_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; 
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_295_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
return v___x_305_;
}
}
}
else
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_box(0);
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
return v___x_297_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_username_x3f(lean_object* v_ui_308_){
_start:
{
lean_object* v_username_309_; lean_object* v___x_310_; 
v_username_309_ = lean_ctor_get(v_ui_308_, 0);
v___x_310_ = l_Std_Http_URI_EncodedUserInfo_decode(v_username_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_username_x3f___boxed(lean_object* v_ui_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_Std_Http_URI_UserInfo_username_x3f(v_ui_311_);
lean_dec_ref(v_ui_311_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_password_x3f(lean_object* v_ui_313_){
_start:
{
lean_object* v_password_314_; 
v_password_314_ = lean_ctor_get(v_ui_313_, 1);
if (!lean_is_scalar(v_password_314_))
{
lean_object* v_val_316_; lean_object* v___x_317_; 
v_val_316_ = lean_ctor_get(v_password_314_, 0);
v___x_317_ = l_Std_Http_URI_EncodedUserInfo_decode(v_val_316_);
return v___x_317_;
}
else
{
lean_object* v___x_315_; 
v___x_315_ = lean_box(0);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_UserInfo_password_x3f___boxed(lean_object* v_ui_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Std_Http_URI_UserInfo_password_x3f(v_ui_318_);
lean_dec_ref(v_ui_318_);
return v_res_319_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0(lean_object* v_x_320_){
_start:
{
if (!lean_is_scalar(v_x_320_))
{
lean_object* v_head_322_; lean_object* v_tail_323_; uint32_t v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v_head_322_ = lean_ctor_get(v_x_320_, 0);
v_tail_323_ = lean_ctor_get(v_x_320_, 1);
v___x_349_ = lean_unbox_uint32(v_head_322_);
v___x_350_ = lean_uint32_to_nat(v___x_349_);
v___x_351_ = lean_unsigned_to_nat(128u);
v___x_352_ = lean_nat_dec_lt(v___x_350_, v___x_351_);
lean_dec(v___x_350_);
if (v___x_352_ == 0)
{
goto v___jp_324_;
}
else
{
uint32_t v___x_353_; uint32_t v___x_354_; uint8_t v___x_355_; 
v___x_353_ = 48;
v___x_354_ = lean_unbox_uint32(v_head_322_);
v___x_355_ = lean_uint32_dec_le(v___x_353_, v___x_354_);
if (v___x_355_ == 0)
{
goto v___jp_341_;
}
else
{
uint32_t v___x_356_; uint32_t v___x_357_; uint8_t v___x_358_; 
v___x_356_ = 57;
v___x_357_ = lean_unbox_uint32(v_head_322_);
v___x_358_ = lean_uint32_dec_le(v___x_357_, v___x_356_);
if (v___x_358_ == 0)
{
goto v___jp_341_;
}
else
{
v_x_320_ = v_tail_323_;
goto _start;
}
}
}
v___jp_324_:
{
uint32_t v___x_325_; uint32_t v___x_326_; uint8_t v___x_327_; 
v___x_325_ = 45;
v___x_326_ = lean_unbox_uint32(v_head_322_);
v___x_327_ = lean_uint32_dec_eq(v___x_326_, v___x_325_);
if (v___x_327_ == 0)
{
uint32_t v___x_328_; uint32_t v___x_329_; uint8_t v___x_330_; 
v___x_328_ = 95;
v___x_329_ = lean_unbox_uint32(v_head_322_);
v___x_330_ = lean_uint32_dec_eq(v___x_329_, v___x_328_);
if (v___x_330_ == 0)
{
return v___x_330_;
}
else
{
v_x_320_ = v_tail_323_;
goto _start;
}
}
else
{
v_x_320_ = v_tail_323_;
goto _start;
}
}
v___jp_333_:
{
uint32_t v___x_334_; uint32_t v___x_335_; uint8_t v___x_336_; 
v___x_334_ = 97;
v___x_335_ = lean_unbox_uint32(v_head_322_);
v___x_336_ = lean_uint32_dec_le(v___x_334_, v___x_335_);
if (v___x_336_ == 0)
{
goto v___jp_324_;
}
else
{
uint32_t v___x_337_; uint32_t v___x_338_; uint8_t v___x_339_; 
v___x_337_ = 122;
v___x_338_ = lean_unbox_uint32(v_head_322_);
v___x_339_ = lean_uint32_dec_le(v___x_338_, v___x_337_);
if (v___x_339_ == 0)
{
goto v___jp_324_;
}
else
{
v_x_320_ = v_tail_323_;
goto _start;
}
}
}
v___jp_341_:
{
uint32_t v___x_342_; uint32_t v___x_343_; uint8_t v___x_344_; 
v___x_342_ = 65;
v___x_343_ = lean_unbox_uint32(v_head_322_);
v___x_344_ = lean_uint32_dec_le(v___x_342_, v___x_343_);
if (v___x_344_ == 0)
{
goto v___jp_333_;
}
else
{
uint32_t v___x_345_; uint32_t v___x_346_; uint8_t v___x_347_; 
v___x_345_ = 90;
v___x_346_ = lean_unbox_uint32(v_head_322_);
v___x_347_ = lean_uint32_dec_le(v___x_346_, v___x_345_);
if (v___x_347_ == 0)
{
goto v___jp_333_;
}
else
{
v_x_320_ = v_tail_323_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_321_; 
v___x_321_ = 1;
return v___x_321_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0___boxed(lean_object* v_x_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0(v_x_360_);
lean_dec(v_x_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_isValidDomainLabel(lean_object* v_s_363_){
_start:
{
lean_object* v_chars_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_chars_364_ = l_String_toListImpl(v_s_363_);
v___x_365_ = l_List_lengthTR___redArg(v_chars_364_);
v___x_366_ = lean_unsigned_to_nat(63u);
v___x_367_ = lean_nat_dec_le(v___x_365_, v___x_366_);
lean_dec(v___x_365_);
if (v___x_367_ == 0)
{
lean_dec(v_chars_364_);
return v___x_367_;
}
else
{
uint8_t v___x_368_; 
v___x_368_ = l_List_all___at___00Std_Http_URI_isValidDomainLabel_spec__0(v_chars_364_);
if (v___x_368_ == 0)
{
lean_dec(v_chars_364_);
return v___x_368_;
}
else
{
lean_object* v___x_369_; 
v___x_369_ = l_List_head_x3f___redArg(v_chars_364_);
if (!lean_is_scalar(v___x_369_))
{
lean_object* v_val_371_; uint32_t v___x_372_; uint32_t v___x_373_; uint8_t v___x_374_; 
v_val_371_ = lean_ctor_get(v___x_369_, 0);
lean_inc(v_val_371_);
lean_dec_ref_known(v___x_369_, 1);
v___x_372_ = 45;
v___x_373_ = lean_unbox_uint32(v_val_371_);
lean_dec(v_val_371_);
v___x_374_ = lean_uint32_dec_eq(v___x_373_, v___x_372_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; 
v___x_375_ = l_List_getLast_x3f___redArg(v_chars_364_);
lean_dec(v_chars_364_);
if (!lean_is_scalar(v___x_375_))
{
lean_object* v_val_376_; uint32_t v___x_377_; uint8_t v___x_378_; 
v_val_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_val_376_);
lean_dec_ref_known(v___x_375_, 1);
v___x_377_ = lean_unbox_uint32(v_val_376_);
lean_dec(v_val_376_);
v___x_378_ = lean_uint32_dec_eq(v___x_377_, v___x_372_);
if (v___x_378_ == 0)
{
return v___x_368_;
}
else
{
return v___x_374_;
}
}
else
{
return v___x_374_;
}
}
else
{
uint8_t v___x_379_; 
lean_dec(v_chars_364_);
v___x_379_ = 0;
return v___x_379_;
}
}
else
{
uint8_t v___x_370_; 
lean_dec(v_chars_364_);
v___x_370_ = 0;
return v___x_370_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_isValidDomainLabel___boxed(lean_object* v_s_380_){
_start:
{
uint8_t v_res_381_; lean_object* v_r_382_; 
v_res_381_ = l_Std_Http_URI_isValidDomainLabel(v_s_380_);
v_r_382_ = lean_box(v_res_381_);
return v_r_382_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(lean_object* v_s_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_385_ = lean_string_utf8_byte_size(v_s_384_);
v___x_386_ = lean_unsigned_to_nat(1u);
v___x_387_ = lean_nat_dec_le(v___x_386_, v___x_385_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; 
lean_dec_ref(v_s_384_);
v___x_388_ = lean_box(0);
return v___x_388_;
}
else
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_389_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg___closed__0));
v___x_390_ = lean_unsigned_to_nat(0u);
v___x_391_ = lean_nat_sub(v___x_385_, v___x_386_);
v___x_392_ = lean_string_memcmp(v_s_384_, v___x_389_, v___x_391_, v___x_390_, v___x_386_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
lean_dec(v___x_391_);
lean_dec_ref(v_s_384_);
v___x_393_ = lean_box(0);
return v___x_393_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
lean_inc_ref(v_s_384_);
v___x_394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_394_, 0, v_s_384_);
lean_ctor_set(v___x_394_, 1, v___x_390_);
lean_ctor_set(v___x_394_, 2, v___x_385_);
v___x_395_ = l_String_Slice_pos_x21(v___x_394_, v___x_391_);
lean_dec(v___x_391_);
lean_dec_ref_known(v___x_394_, 3);
v___x_396_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_396_, 0, v_s_384_);
lean_ctor_set(v___x_396_, 1, v___x_390_);
lean_ctor_set(v___x_396_, 2, v___x_395_);
v___x_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3(lean_object* v_s_398_, lean_object* v_pat_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(v_s_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___boxed(lean_object* v_s_401_, lean_object* v_pat_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3(v_s_401_, v_pat_402_);
lean_dec_ref(v_pat_402_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1(lean_object* v_l_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
if (!lean_is_scalar(v_a_405_))
{
lean_object* v_head_407_; lean_object* v_tail_408_; uint32_t v___x_409_; uint32_t v___x_410_; uint8_t v___x_411_; 
v_head_407_ = lean_ctor_get(v_a_405_, 0);
lean_inc(v_head_407_);
v_tail_408_ = lean_ctor_get(v_a_405_, 1);
lean_inc(v_tail_408_);
lean_dec_ref_known(v_a_405_, 2);
v___x_409_ = 46;
v___x_410_ = lean_unbox_uint32(v_head_407_);
v___x_411_ = lean_uint32_dec_eq(v___x_410_, v___x_409_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; 
v___x_412_ = lean_array_push(v_a_406_, v_head_407_);
v_a_405_ = v_tail_408_;
v_a_406_ = v___x_412_;
goto _start;
}
else
{
lean_object* v___x_414_; 
lean_dec(v_tail_408_);
lean_dec(v_head_407_);
v___x_414_ = lean_array_to_list(v_a_406_);
return v___x_414_;
}
}
else
{
lean_dec_ref(v_a_406_);
lean_inc(v_l_404_);
return v_l_404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1___boxed(lean_object* v_l_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1(v_l_415_, v_a_416_, v_a_417_);
lean_dec(v_l_415_);
return v_res_418_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_endsInNumber_spec__2(lean_object* v_x_419_){
_start:
{
if (!lean_is_scalar(v_x_419_))
{
lean_object* v_head_421_; lean_object* v_tail_422_; uint32_t v___x_439_; uint32_t v___x_440_; uint8_t v___x_441_; 
v_head_421_ = lean_ctor_get(v_x_419_, 0);
v_tail_422_ = lean_ctor_get(v_x_419_, 1);
v___x_439_ = 48;
v___x_440_ = lean_unbox_uint32(v_head_421_);
v___x_441_ = lean_uint32_dec_le(v___x_439_, v___x_440_);
if (v___x_441_ == 0)
{
goto v___jp_431_;
}
else
{
uint32_t v___x_442_; uint32_t v___x_443_; uint8_t v___x_444_; 
v___x_442_ = 57;
v___x_443_ = lean_unbox_uint32(v_head_421_);
v___x_444_ = lean_uint32_dec_le(v___x_443_, v___x_442_);
if (v___x_444_ == 0)
{
goto v___jp_431_;
}
else
{
v_x_419_ = v_tail_422_;
goto _start;
}
}
v___jp_423_:
{
uint32_t v___x_424_; uint32_t v___x_425_; uint8_t v___x_426_; 
v___x_424_ = 65;
v___x_425_ = lean_unbox_uint32(v_head_421_);
v___x_426_ = lean_uint32_dec_le(v___x_424_, v___x_425_);
if (v___x_426_ == 0)
{
return v___x_426_;
}
else
{
uint32_t v___x_427_; uint32_t v___x_428_; uint8_t v___x_429_; 
v___x_427_ = 70;
v___x_428_ = lean_unbox_uint32(v_head_421_);
v___x_429_ = lean_uint32_dec_le(v___x_428_, v___x_427_);
if (v___x_429_ == 0)
{
return v___x_429_;
}
else
{
v_x_419_ = v_tail_422_;
goto _start;
}
}
}
v___jp_431_:
{
uint32_t v___x_432_; uint32_t v___x_433_; uint8_t v___x_434_; 
v___x_432_ = 97;
v___x_433_ = lean_unbox_uint32(v_head_421_);
v___x_434_ = lean_uint32_dec_le(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
goto v___jp_423_;
}
else
{
uint32_t v___x_435_; uint32_t v___x_436_; uint8_t v___x_437_; 
v___x_435_ = 102;
v___x_436_ = lean_unbox_uint32(v_head_421_);
v___x_437_ = lean_uint32_dec_le(v___x_436_, v___x_435_);
if (v___x_437_ == 0)
{
goto v___jp_423_;
}
else
{
v_x_419_ = v_tail_422_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_420_; 
v___x_420_ = 1;
return v___x_420_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_endsInNumber_spec__2___boxed(lean_object* v_x_446_){
_start:
{
uint8_t v_res_447_; lean_object* v_r_448_; 
v_res_447_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__2(v_x_446_);
lean_dec(v_x_446_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(lean_object* v_x_449_){
_start:
{
if (!lean_is_scalar(v_x_449_))
{
lean_object* v_head_451_; lean_object* v_tail_452_; uint32_t v___x_453_; uint32_t v___x_454_; uint8_t v___x_455_; 
v_head_451_ = lean_ctor_get(v_x_449_, 0);
v_tail_452_ = lean_ctor_get(v_x_449_, 1);
v___x_453_ = 48;
v___x_454_ = lean_unbox_uint32(v_head_451_);
v___x_455_ = lean_uint32_dec_le(v___x_453_, v___x_454_);
if (v___x_455_ == 0)
{
return v___x_455_;
}
else
{
uint32_t v___x_456_; uint32_t v___x_457_; uint8_t v___x_458_; 
v___x_456_ = 57;
v___x_457_ = lean_unbox_uint32(v_head_451_);
v___x_458_ = lean_uint32_dec_le(v___x_457_, v___x_456_);
if (v___x_458_ == 0)
{
return v___x_458_;
}
else
{
v_x_449_ = v_tail_452_;
goto _start;
}
}
}
else
{
uint8_t v___x_450_; 
v___x_450_ = 1;
return v___x_450_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_URI_endsInNumber_spec__0___boxed(lean_object* v_x_460_){
_start:
{
uint8_t v_res_461_; lean_object* v_r_462_; 
v_res_461_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(v_x_460_);
lean_dec(v_x_460_);
v_r_462_ = lean_box(v_res_461_);
return v_r_462_;
}
}
static lean_object* _init_l_Std_Http_URI_endsInNumber___boxed__const__1(void){
_start:
{
uint32_t v___x_465_; lean_object* v___x_466_; 
v___x_465_ = 48;
v___x_466_ = lean_box_uint32(v___x_465_);
return v___x_466_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_endsInNumber(lean_object* v_s_467_){
_start:
{
lean_object* v_digits_469_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_479_; lean_object* v___x_509_; 
lean_inc_ref(v_s_467_);
v___x_509_ = l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(v_s_467_);
if (!lean_is_scalar(v___x_509_))
{
lean_object* v_val_510_; lean_object* v_str_511_; lean_object* v_endExclusive_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
lean_dec_ref(v_s_467_);
v_val_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_val_510_);
lean_dec_ref_known(v___x_509_, 1);
v_str_511_ = lean_ctor_get(v_val_510_, 0);
lean_inc_ref(v_str_511_);
v_endExclusive_512_ = lean_ctor_get(v_val_510_, 2);
lean_inc(v_endExclusive_512_);
lean_dec(v_val_510_);
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = lean_string_utf8_extract_fast(v_str_511_, v___x_513_, v_endExclusive_512_);
lean_dec(v_endExclusive_512_);
lean_dec_ref(v_str_511_);
v___y_479_ = v___x_514_;
goto v___jp_478_;
}
else
{
v___y_479_ = v_s_467_;
goto v___jp_478_;
}
v___jp_468_:
{
uint8_t v___x_470_; 
v___x_470_ = l_List_isEmpty___redArg(v_digits_469_);
if (v___x_470_ == 0)
{
uint8_t v___x_471_; 
v___x_471_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(v_digits_469_);
lean_dec(v_digits_469_);
return v___x_471_;
}
else
{
uint8_t v___x_472_; 
lean_dec(v_digits_469_);
v___x_472_ = 0;
return v___x_472_;
}
}
v___jp_473_:
{
uint8_t v___x_476_; 
v___x_476_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__2(v___y_474_);
lean_dec(v___y_474_);
if (v___x_476_ == 0)
{
uint8_t v___x_477_; 
v___x_477_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(v___y_475_);
lean_dec(v___y_475_);
return v___x_477_;
}
else
{
lean_dec(v___y_475_);
return v___x_476_;
}
}
v___jp_478_:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v_last_484_; 
v___x_480_ = l_String_toListImpl(v___y_479_);
v___x_481_ = l_List_reverse___redArg(v___x_480_);
v___x_482_ = ((lean_object*)(l_Std_Http_URI_endsInNumber___closed__0));
lean_inc(v___x_481_);
v___x_483_ = l___private_Init_Data_List_Impl_0__List_takeWhileTR_go___at___00Std_Http_URI_endsInNumber_spec__1(v___x_481_, v___x_481_, v___x_482_);
lean_dec(v___x_481_);
v_last_484_ = l_List_reverse___redArg(v___x_483_);
if (lean_obj_tag(v_last_484_) == 1)
{
lean_object* v_head_485_; lean_object* v_tail_486_; uint32_t v___x_487_; uint32_t v___x_488_; uint8_t v___x_489_; 
v_head_485_ = lean_ctor_get(v_last_484_, 0);
v_tail_486_ = lean_ctor_get(v_last_484_, 1);
v___x_487_ = 48;
v___x_488_ = lean_unbox_uint32(v_head_485_);
v___x_489_ = lean_uint32_dec_eq(v___x_488_, v___x_487_);
if (v___x_489_ == 0)
{
v_digits_469_ = v_last_484_;
goto v___jp_468_;
}
else
{
lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_506_; 
lean_inc(v_tail_486_);
v_isSharedCheck_506_ = !lean_is_exclusive(v_last_484_);
if (v_isSharedCheck_506_ == 0)
{
lean_object* v_unused_507_; lean_object* v_unused_508_; 
v_unused_507_ = lean_ctor_get(v_last_484_, 1);
lean_dec(v_unused_507_);
v_unused_508_ = lean_ctor_get(v_last_484_, 0);
lean_dec(v_unused_508_);
v___x_491_ = v_last_484_;
v_isShared_492_ = v_isSharedCheck_506_;
goto v_resetjp_490_;
}
else
{
lean_dec(v_last_484_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_506_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
if (lean_obj_tag(v_tail_486_) == 1)
{
lean_object* v_head_493_; lean_object* v_tail_494_; uint32_t v___x_495_; uint32_t v___x_496_; uint8_t v___x_497_; 
lean_del_object(v___x_491_);
v_head_493_ = lean_ctor_get(v_tail_486_, 0);
v_tail_494_ = lean_ctor_get(v_tail_486_, 1);
v___x_495_ = 120;
v___x_496_ = lean_unbox_uint32(v_head_493_);
v___x_497_ = lean_uint32_dec_eq(v___x_496_, v___x_495_);
if (v___x_497_ == 0)
{
uint32_t v___x_498_; uint32_t v___x_499_; uint8_t v___x_500_; 
v___x_498_ = 88;
v___x_499_ = lean_unbox_uint32(v_head_493_);
v___x_500_ = lean_uint32_dec_eq(v___x_499_, v___x_498_);
if (v___x_500_ == 0)
{
uint8_t v___x_501_; 
v___x_501_ = l_List_all___at___00Std_Http_URI_endsInNumber_spec__0(v_tail_486_);
lean_dec_ref_known(v_tail_486_, 2);
return v___x_501_;
}
else
{
lean_inc(v_tail_494_);
v___y_474_ = v_tail_494_;
v___y_475_ = v_tail_486_;
goto v___jp_473_;
}
}
else
{
lean_inc(v_tail_494_);
v___y_474_ = v_tail_494_;
v___y_475_ = v_tail_486_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_502_; lean_object* v___x_504_; 
v___x_502_ = l_Std_Http_URI_endsInNumber___boxed__const__1;
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 0, v___x_502_);
v___x_504_ = v___x_491_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_502_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_tail_486_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
v_digits_469_ = v___x_504_;
goto v___jp_468_;
}
}
}
}
}
else
{
v_digits_469_ = v_last_484_;
goto v___jp_468_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_endsInNumber___boxed(lean_object* v_s_515_){
_start:
{
uint8_t v_res_516_; lean_object* v_r_517_; 
v_res_516_ = l_Std_Http_URI_endsInNumber(v_s_515_);
v_r_517_ = lean_box(v_res_516_);
return v_r_517_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg(){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___closed__0));
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg___boxed(lean_object* v___dummy_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg();
return v_res_523_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___redArg();
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0(lean_object* v_s_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___boxed(lean_object* v_s_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0(v_s_527_);
lean_dec_ref(v_s_527_);
return v_res_528_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg(uint8_t v___x_529_, lean_object* v___y_530_, lean_object* v___x_531_, lean_object* v___x_532_, lean_object* v_a_533_, uint8_t v_b_534_){
_start:
{
uint8_t v___y_536_; lean_object* v_it_537_; lean_object* v_startInclusive_538_; lean_object* v_endExclusive_539_; uint8_t v___y_544_; 
if (v___x_529_ == 0)
{
uint8_t v___x_570_; 
v___x_570_ = 1;
v___y_544_ = v___x_570_;
goto v___jp_543_;
}
else
{
uint8_t v___x_571_; 
v___x_571_ = 0;
v___y_544_ = v___x_571_;
goto v___jp_543_;
}
v___jp_535_:
{
lean_object* v___x_540_; uint8_t v___x_541_; 
v___x_540_ = lean_string_utf8_extract_fast(v___y_530_, v_startInclusive_538_, v_endExclusive_539_);
lean_dec(v_endExclusive_539_);
lean_dec(v_startInclusive_538_);
v___x_541_ = l_Std_Http_URI_isValidDomainLabel(v___x_540_);
if (v___x_541_ == 0)
{
lean_dec(v_it_537_);
lean_dec(v___x_532_);
return v___x_541_;
}
else
{
v_a_533_ = v_it_537_;
v_b_534_ = v___y_536_;
goto _start;
}
}
v___jp_543_:
{
if (!lean_is_scalar(v_a_533_))
{
lean_object* v_currPos_545_; lean_object* v_searcher_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_569_; 
v_currPos_545_ = lean_ctor_get(v_a_533_, 0);
v_searcher_546_ = lean_ctor_get(v_a_533_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v_a_533_);
if (v_isSharedCheck_569_ == 0)
{
v___x_548_ = v_a_533_;
v_isShared_549_ = v_isSharedCheck_569_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_searcher_546_);
lean_inc(v_currPos_545_);
lean_dec(v_a_533_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_569_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
uint8_t v_decide_550_; 
v_decide_550_ = lean_nat_dec_eq(v_searcher_546_, v___x_532_);
if (v_decide_550_ == 0)
{
uint32_t v___x_551_; uint32_t v___x_552_; uint8_t v___x_553_; 
v___x_551_ = 46;
v___x_552_ = lean_string_utf8_get_fast(v___y_530_, v_searcher_546_);
v___x_553_ = lean_uint32_dec_eq(v___x_552_, v___x_551_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = lean_string_utf8_next_fast(v___y_530_, v_searcher_546_);
lean_dec(v_searcher_546_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v___x_554_);
v___x_556_ = v___x_548_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_currPos_545_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v___x_554_);
v___x_556_ = v_reuseFailAlloc_558_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
v_a_533_ = v___x_556_;
goto _start;
}
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_slice_562_; lean_object* v_nextIt_564_; 
v___x_559_ = lean_string_utf8_next_fast(v___y_530_, v_searcher_546_);
v___x_560_ = lean_nat_sub(v___x_559_, v_searcher_546_);
v___x_561_ = lean_nat_add(v_searcher_546_, v___x_560_);
lean_dec(v___x_560_);
v_slice_562_ = l_String_Slice_subslice_x21(v___x_531_, v_currPos_545_, v_searcher_546_);
lean_inc(v___x_561_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v___x_561_);
lean_ctor_set(v___x_548_, 0, v___x_561_);
v_nextIt_564_ = v___x_548_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v___x_561_);
v_nextIt_564_ = v_reuseFailAlloc_567_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v_startInclusive_565_; lean_object* v_endExclusive_566_; 
v_startInclusive_565_ = lean_ctor_get(v_slice_562_, 0);
lean_inc(v_startInclusive_565_);
v_endExclusive_566_ = lean_ctor_get(v_slice_562_, 1);
lean_inc(v_endExclusive_566_);
lean_dec_ref(v_slice_562_);
v___y_536_ = v___y_544_;
v_it_537_ = v_nextIt_564_;
v_startInclusive_538_ = v_startInclusive_565_;
v_endExclusive_539_ = v_endExclusive_566_;
goto v___jp_535_;
}
}
}
else
{
lean_object* v___x_568_; 
lean_del_object(v___x_548_);
lean_dec(v_searcher_546_);
v___x_568_ = lean_box(1);
lean_inc(v___x_532_);
v___y_536_ = v___y_544_;
v_it_537_ = v___x_568_;
v_startInclusive_538_ = v_currPos_545_;
v_endExclusive_539_ = v___x_532_;
goto v___jp_535_;
}
}
}
else
{
lean_dec(v___x_532_);
return v_b_534_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg___boxed(lean_object* v___x_572_, lean_object* v___y_573_, lean_object* v___x_574_, lean_object* v___x_575_, lean_object* v_a_576_, lean_object* v_b_577_){
_start:
{
uint8_t v___x_3107__boxed_578_; uint8_t v_b_boxed_579_; uint8_t v_res_580_; lean_object* v_r_581_; 
v___x_3107__boxed_578_ = lean_unbox(v___x_572_);
v_b_boxed_579_ = lean_unbox(v_b_577_);
v_res_580_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg(v___x_3107__boxed_578_, v___y_573_, v___x_574_, v___x_575_, v_a_576_, v_b_boxed_579_);
lean_dec_ref(v___x_574_);
lean_dec_ref(v___y_573_);
v_r_581_ = lean_box(v_res_580_);
return v_r_581_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg(lean_object* v___x_582_, lean_object* v___y_583_, lean_object* v___x_584_, lean_object* v_a_585_, uint8_t v_b_586_){
_start:
{
if (!lean_is_scalar(v_a_585_))
{
lean_object* v_currPos_587_; lean_object* v_searcher_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_603_; 
v_currPos_587_ = lean_ctor_get(v_a_585_, 0);
v_searcher_588_ = lean_ctor_get(v_a_585_, 1);
v_isSharedCheck_603_ = !lean_is_exclusive(v_a_585_);
if (v_isSharedCheck_603_ == 0)
{
v___x_590_ = v_a_585_;
v_isShared_591_ = v_isSharedCheck_603_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_searcher_588_);
lean_inc(v_currPos_587_);
lean_dec(v_a_585_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_603_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_592_; uint8_t v___x_593_; uint8_t v_decide_594_; 
v___x_592_ = lean_unsigned_to_nat(0u);
v___x_593_ = lean_nat_dec_eq(v___x_582_, v___x_592_);
v_decide_594_ = lean_nat_dec_eq(v_searcher_588_, v___x_584_);
if (v_decide_594_ == 0)
{
uint32_t v___x_595_; uint32_t v___x_596_; uint8_t v___x_597_; 
v___x_595_ = 46;
v___x_596_ = lean_string_utf8_get_fast(v___y_583_, v_searcher_588_);
v___x_597_ = lean_uint32_dec_eq(v___x_596_, v___x_595_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; lean_object* v___x_600_; 
v___x_598_ = lean_string_utf8_next_fast(v___y_583_, v_searcher_588_);
lean_dec(v_searcher_588_);
if (v_isShared_591_ == 0)
{
lean_ctor_set(v___x_590_, 1, v___x_598_);
v___x_600_ = v___x_590_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_currPos_587_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v___x_598_);
v___x_600_ = v_reuseFailAlloc_602_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
v_a_585_ = v___x_600_;
goto _start;
}
}
else
{
lean_del_object(v___x_590_);
lean_dec(v_searcher_588_);
lean_dec(v_currPos_587_);
return v___x_593_;
}
}
else
{
lean_del_object(v___x_590_);
lean_dec(v_searcher_588_);
lean_dec(v_currPos_587_);
return v___x_593_;
}
}
}
else
{
return v_b_586_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg___boxed(lean_object* v___x_604_, lean_object* v___y_605_, lean_object* v___x_606_, lean_object* v_a_607_, lean_object* v_b_608_){
_start:
{
uint8_t v_b_boxed_609_; uint8_t v_res_610_; lean_object* v_r_611_; 
v_b_boxed_609_ = lean_unbox(v_b_608_);
v_res_610_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg(v___x_604_, v___y_605_, v___x_606_, v_a_607_, v_b_boxed_609_);
lean_dec(v___x_606_);
lean_dec_ref(v___y_605_);
lean_dec(v___x_604_);
v_r_611_ = lean_box(v_res_610_);
return v_r_611_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_DomainName_ofString_x3f(lean_object* v_s_612_){
_start:
{
lean_object* v___x_613_; lean_object* v_lower_614_; uint8_t v___y_616_; uint8_t v___y_617_; lean_object* v___y_618_; lean_object* v___x_631_; lean_object* v___y_633_; uint8_t v___x_644_; 
v___x_613_ = lean_unsigned_to_nat(0u);
v_lower_614_ = l_String_mapAux___at___00Std_Http_URI_Scheme_ofString_x3f_spec__0(v_s_612_, v___x_613_);
v___x_631_ = lean_string_utf8_byte_size(v_lower_614_);
v___x_644_ = lean_nat_dec_eq(v___x_631_, v___x_613_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; 
lean_inc_ref(v_lower_614_);
v___x_645_ = l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(v_lower_614_);
if (!lean_is_scalar(v___x_645_))
{
lean_object* v_val_646_; lean_object* v_str_647_; lean_object* v_endExclusive_648_; lean_object* v___x_649_; 
v_val_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_val_646_);
lean_dec_ref_known(v___x_645_, 1);
v_str_647_ = lean_ctor_get(v_val_646_, 0);
lean_inc_ref(v_str_647_);
v_endExclusive_648_ = lean_ctor_get(v_val_646_, 2);
lean_inc(v_endExclusive_648_);
lean_dec(v_val_646_);
v___x_649_ = lean_string_utf8_extract_fast(v_str_647_, v___x_613_, v_endExclusive_648_);
lean_dec(v_endExclusive_648_);
lean_dec_ref(v_str_647_);
v___y_633_ = v___x_649_;
goto v___jp_632_;
}
else
{
lean_inc_ref(v_lower_614_);
v___y_633_ = v_lower_614_;
goto v___jp_632_;
}
}
else
{
lean_object* v___x_650_; 
lean_dec_ref(v_lower_614_);
v___x_650_ = lean_box(0);
return v___x_650_;
}
v___jp_615_:
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_619_ = lean_string_utf8_byte_size(v___y_618_);
lean_inc_ref(v___y_618_);
v___x_620_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_620_, 0, v___y_618_);
lean_ctor_set(v___x_620_, 1, v___x_613_);
lean_ctor_set(v___x_620_, 2, v___x_619_);
v___x_621_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0);
v___x_622_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg(v___y_616_, v___y_618_, v___x_620_, v___x_619_, v___x_621_, v___y_617_);
lean_dec_ref_known(v___x_620_, 3);
lean_dec_ref(v___y_618_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; 
lean_dec_ref(v_lower_614_);
v___x_623_ = lean_box(0);
return v___x_623_;
}
else
{
uint8_t v___x_624_; 
lean_inc_ref(v_lower_614_);
v___x_624_ = l_Std_Http_URI_endsInNumber(v_lower_614_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_625_ = lean_string_length(v_lower_614_);
v___x_626_ = lean_unsigned_to_nat(255u);
v___x_627_ = lean_nat_dec_le(v___x_625_, v___x_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; 
lean_dec_ref(v_lower_614_);
v___x_628_ = lean_box(0);
return v___x_628_;
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_629_, 0, v_lower_614_);
return v___x_629_;
}
}
else
{
lean_object* v___x_630_; 
lean_dec_ref(v_lower_614_);
v___x_630_ = lean_box(0);
return v___x_630_;
}
}
}
v___jp_632_:
{
lean_object* v___x_634_; lean_object* v___x_635_; uint8_t v___x_636_; uint8_t v___x_637_; 
v___x_634_ = lean_string_utf8_byte_size(v___y_633_);
v___x_635_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Std_Http_URI_DomainName_ofString_x3f_spec__0___closed__0);
v___x_636_ = 1;
v___x_637_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg(v___x_631_, v___y_633_, v___x_634_, v___x_635_, v___x_636_);
lean_dec_ref(v___y_633_);
if (v___x_637_ == 0)
{
lean_object* v___x_638_; 
lean_inc_ref(v_lower_614_);
v___x_638_ = l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg(v_lower_614_);
if (!lean_is_scalar(v___x_638_))
{
lean_object* v_val_639_; lean_object* v_str_640_; lean_object* v_endExclusive_641_; lean_object* v___x_642_; 
v_val_639_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_val_639_);
lean_dec_ref_known(v___x_638_, 1);
v_str_640_ = lean_ctor_get(v_val_639_, 0);
lean_inc_ref(v_str_640_);
v_endExclusive_641_ = lean_ctor_get(v_val_639_, 2);
lean_inc(v_endExclusive_641_);
lean_dec(v_val_639_);
v___x_642_ = lean_string_utf8_extract_fast(v_str_640_, v___x_613_, v_endExclusive_641_);
lean_dec(v_endExclusive_641_);
lean_dec_ref(v_str_640_);
v___y_616_ = v___x_637_;
v___y_617_ = v___x_636_;
v___y_618_ = v___x_642_;
goto v___jp_615_;
}
else
{
lean_inc_ref(v_lower_614_);
v___y_616_ = v___x_637_;
v___y_617_ = v___x_636_;
v___y_618_ = v_lower_614_;
goto v___jp_615_;
}
}
else
{
lean_object* v___x_643_; 
lean_dec_ref(v_lower_614_);
v___x_643_ = lean_box(0);
return v___x_643_;
}
}
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1(lean_object* v___x_651_, lean_object* v___y_652_, lean_object* v___x_653_, lean_object* v___x_654_, lean_object* v_inst_655_, lean_object* v_R_656_, lean_object* v_a_657_, uint8_t v_b_658_, lean_object* v_c_659_){
_start:
{
uint8_t v___x_660_; 
v___x_660_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___redArg(v___x_651_, v___y_652_, v___x_654_, v_a_657_, v_b_658_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1___boxed(lean_object* v___x_661_, lean_object* v___y_662_, lean_object* v___x_663_, lean_object* v___x_664_, lean_object* v_inst_665_, lean_object* v_R_666_, lean_object* v_a_667_, lean_object* v_b_668_, lean_object* v_c_669_){
_start:
{
uint8_t v_b_boxed_670_; uint8_t v_res_671_; lean_object* v_r_672_; 
v_b_boxed_670_ = lean_unbox(v_b_668_);
v_res_671_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__1(v___x_661_, v___y_662_, v___x_663_, v___x_664_, v_inst_665_, v_R_666_, v_a_667_, v_b_boxed_670_, v_c_669_);
lean_dec(v___x_664_);
lean_dec_ref(v___x_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___x_661_);
v_r_672_ = lean_box(v_res_671_);
return v_r_672_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2(uint8_t v___x_673_, lean_object* v___y_674_, lean_object* v___x_675_, lean_object* v___x_676_, lean_object* v_inst_677_, lean_object* v_R_678_, lean_object* v_a_679_, uint8_t v_b_680_, lean_object* v_c_681_){
_start:
{
uint8_t v___x_682_; 
v___x_682_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___redArg(v___x_673_, v___y_674_, v___x_675_, v___x_676_, v_a_679_, v_b_680_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2___boxed(lean_object* v___x_683_, lean_object* v___y_684_, lean_object* v___x_685_, lean_object* v___x_686_, lean_object* v_inst_687_, lean_object* v_R_688_, lean_object* v_a_689_, lean_object* v_b_690_, lean_object* v_c_691_){
_start:
{
uint8_t v___x_3311__boxed_692_; uint8_t v_b_boxed_693_; uint8_t v_res_694_; lean_object* v_r_695_; 
v___x_3311__boxed_692_ = lean_unbox(v___x_683_);
v_b_boxed_693_ = lean_unbox(v_b_690_);
v_res_694_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_URI_DomainName_ofString_x3f_spec__2(v___x_3311__boxed_692_, v___y_684_, v___x_685_, v___x_686_, v_inst_687_, v_R_688_, v_a_689_, v_b_boxed_693_, v_c_691_);
lean_dec_ref(v___x_685_);
lean_dec_ref(v___y_684_);
v_r_695_ = lean_box(v_res_694_);
return v_r_695_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorIdx___impl(lean_object* v_x_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = lean_obj_tag_nat(v_x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorIdx___impl___boxed(lean_object* v_x_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Std_Http_URI_Host_ctorIdx___impl(v_x_698_);
lean_dec(v_x_698_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim___redArg(lean_object* v_t_700_, lean_object* v_k_701_){
_start:
{
if (lean_obj_tag(v_t_700_) == 3)
{
return v_k_701_;
}
else
{
lean_object* v_name_702_; lean_object* v___x_703_; 
v_name_702_ = lean_ctor_get(v_t_700_, 0);
lean_inc_ref(v_name_702_);
lean_dec(v_t_700_);
v___x_703_ = lean_apply_1(v_k_701_, v_name_702_);
return v___x_703_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim(lean_object* v_motive_704_, lean_object* v_ctorIdx_705_, lean_object* v_t_706_, lean_object* v_h_707_, lean_object* v_k_708_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_706_, v_k_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ctorElim___boxed(lean_object* v_motive_710_, lean_object* v_ctorIdx_711_, lean_object* v_t_712_, lean_object* v_h_713_, lean_object* v_k_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Std_Http_URI_Host_ctorElim(v_motive_710_, v_ctorIdx_711_, v_t_712_, v_h_713_, v_k_714_);
lean_dec(v_ctorIdx_711_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_name_elim___redArg(lean_object* v_t_716_, lean_object* v_name_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_716_, v_name_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_name_elim(lean_object* v_motive_719_, lean_object* v_t_720_, lean_object* v_h_721_, lean_object* v_name_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_720_, v_name_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv4_elim___redArg(lean_object* v_t_724_, lean_object* v_ipv4_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_724_, v_ipv4_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv4_elim(lean_object* v_motive_727_, lean_object* v_t_728_, lean_object* v_h_729_, lean_object* v_ipv4_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_728_, v_ipv4_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv6_elim___redArg(lean_object* v_t_732_, lean_object* v_ipv6_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_732_, v_ipv6_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_ipv6_elim(lean_object* v_motive_735_, lean_object* v_t_736_, lean_object* v_h_737_, lean_object* v_ipv6_738_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_736_, v_ipv6_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_empty_elim___redArg(lean_object* v_t_740_, lean_object* v_empty_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_740_, v_empty_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Host_empty_elim(lean_object* v_motive_743_, lean_object* v_t_744_, lean_object* v_h_745_, lean_object* v_empty_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Std_Http_URI_Host_ctorElim___redArg(v_t_744_, v_empty_746_);
return v___x_747_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedHost_default___closed__0(void){
_start:
{
lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_748_ = l_Std_Net_instInhabitedIPv4Addr_default;
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
return v___x_749_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedHost_default(void){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = lean_obj_once(&l_Std_Http_URI_instInhabitedHost_default___closed__0, &l_Std_Http_URI_instInhabitedHost_default___closed__0_once, _init_l_Std_Http_URI_instInhabitedHost_default___closed__0);
return v___x_750_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedHost(void){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Std_Http_URI_instInhabitedHost_default;
return v___x_751_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqHost_beq(lean_object* v_x_752_, lean_object* v_x_753_){
_start:
{
switch(lean_obj_tag(v_x_752_))
{
case 0:
{
if (lean_obj_tag(v_x_753_) == 0)
{
lean_object* v_name_754_; lean_object* v_name_755_; uint8_t v___x_756_; 
v_name_754_ = lean_ctor_get(v_x_752_, 0);
v_name_755_ = lean_ctor_get(v_x_753_, 0);
v___x_756_ = lean_string_dec_eq(v_name_754_, v_name_755_);
return v___x_756_;
}
else
{
uint8_t v___x_757_; 
v___x_757_ = 0;
return v___x_757_;
}
}
case 1:
{
if (lean_obj_tag(v_x_753_) == 1)
{
lean_object* v_ipv4_758_; lean_object* v_ipv4_759_; uint8_t v___x_760_; 
v_ipv4_758_ = lean_ctor_get(v_x_752_, 0);
v_ipv4_759_ = lean_ctor_get(v_x_753_, 0);
v___x_760_ = l_Std_Net_instDecidableEqIPv4Addr_decEq(v_ipv4_758_, v_ipv4_759_);
return v___x_760_;
}
else
{
uint8_t v___x_761_; 
v___x_761_ = 0;
return v___x_761_;
}
}
case 2:
{
if (lean_obj_tag(v_x_753_) == 2)
{
lean_object* v_ipv6_762_; lean_object* v_ipv6_763_; uint8_t v___x_764_; 
v_ipv6_762_ = lean_ctor_get(v_x_752_, 0);
v_ipv6_763_ = lean_ctor_get(v_x_753_, 0);
v___x_764_ = l_Std_Net_instDecidableEqIPv6Addr_decEq(v_ipv6_762_, v_ipv6_763_);
return v___x_764_;
}
else
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
}
case 3:
{
if (lean_obj_tag(v_x_753_) == 3)
{
uint8_t v___x_766_; 
v___x_766_ = 1;
return v___x_766_;
}
else
{
uint8_t v___x_767_; 
v___x_767_ = 0;
return v___x_767_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqHost_beq___boxed(lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
uint8_t v_res_770_; lean_object* v_r_771_; 
v_res_770_ = l_Std_Http_URI_instBEqHost_beq(v_x_768_, v_x_769_);
lean_dec(v_x_769_);
lean_dec(v_x_768_);
v_r_771_ = lean_box(v_res_770_);
return v_r_771_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprHost___lam__0___closed__6(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_781_ = lean_unsigned_to_nat(2u);
v___x_782_ = lean_nat_to_int(v___x_781_);
return v___x_782_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprHost___lam__0___closed__7(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_unsigned_to_nat(1u);
v___x_784_ = lean_nat_to_int(v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprHost___lam__0(lean_object* v_x_785_, lean_object* v_prec_786_){
_start:
{
lean_object* v___y_788_; lean_object* v_ctr_789_; lean_object* v_a_790_; lean_object* v___y_802_; lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = lean_unsigned_to_nat(1024u);
v___x_835_ = lean_nat_dec_le(v___x_834_, v_prec_786_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_802_ = v___x_836_;
goto v___jp_801_;
}
else
{
lean_object* v___x_837_; 
v___x_837_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_802_ = v___x_837_;
goto v___jp_801_;
}
v___jp_787_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_791_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__0));
v___x_792_ = lean_string_append(v___x_791_, v_ctr_789_);
v___x_793_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
v___x_794_ = lean_box(1);
v___x_795_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_793_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v___x_796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
lean_ctor_set(v___x_796_, 1, v_a_790_);
lean_inc(v___y_788_);
v___x_797_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_797_, 0, v___y_788_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
v___x_798_ = 0;
v___x_799_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_799_, 0, v___x_797_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*1, v___x_798_);
v___x_800_ = l_Repr_addAppParen(v___x_799_, v_prec_786_);
return v___x_800_;
}
v___jp_801_:
{
switch(lean_obj_tag(v_x_785_))
{
case 0:
{
lean_object* v_name_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_812_; 
v_name_803_ = lean_ctor_get(v_x_785_, 0);
v_isSharedCheck_812_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_812_ == 0)
{
v___x_805_ = v_x_785_;
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_name_803_);
lean_dec(v_x_785_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_810_; 
v___x_807_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__1));
v___x_808_ = l_String_quote(v_name_803_);
if (v_isShared_806_ == 0)
{
lean_ctor_set_tag(v___x_805_, 3);
lean_ctor_set(v___x_805_, 0, v___x_808_);
v___x_810_ = v___x_805_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_808_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
v___y_788_ = v___y_802_;
v_ctr_789_ = v___x_807_;
v_a_790_ = v___x_810_;
goto v___jp_787_;
}
}
}
case 1:
{
lean_object* v_ipv4_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_822_; 
v_ipv4_813_ = lean_ctor_get(v_x_785_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_822_ == 0)
{
v___x_815_ = v_x_785_;
v_isShared_816_ = v_isSharedCheck_822_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_ipv4_813_);
lean_dec(v_x_785_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_822_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_820_; 
v___x_817_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__2));
v___x_818_ = lean_uv_ntop_v4(v_ipv4_813_);
lean_dec_ref(v_ipv4_813_);
if (v_isShared_816_ == 0)
{
lean_ctor_set_tag(v___x_815_, 3);
lean_ctor_set(v___x_815_, 0, v___x_818_);
v___x_820_ = v___x_815_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_818_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
v___y_788_ = v___y_802_;
v_ctr_789_ = v___x_817_;
v_a_790_ = v___x_820_;
goto v___jp_787_;
}
}
}
case 2:
{
lean_object* v_ipv6_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_832_; 
v_ipv6_823_ = lean_ctor_get(v_x_785_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_832_ == 0)
{
v___x_825_ = v_x_785_;
v_isShared_826_ = v_isSharedCheck_832_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_ipv6_823_);
lean_dec(v_x_785_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_832_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_827_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__3));
v___x_828_ = lean_uv_ntop_v6(v_ipv6_823_);
lean_dec_ref(v_ipv6_823_);
if (v_isShared_826_ == 0)
{
lean_ctor_set_tag(v___x_825_, 3);
lean_ctor_set(v___x_825_, 0, v___x_828_);
v___x_830_ = v___x_825_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
v___y_788_ = v___y_802_;
v_ctr_789_ = v___x_827_;
v_a_790_ = v___x_830_;
goto v___jp_787_;
}
}
}
case 3:
{
lean_object* v___x_833_; 
v___x_833_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__5));
return v___x_833_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprHost___lam__0___boxed(lean_object* v_x_838_, lean_object* v_prec_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Std_Http_URI_instReprHost___lam__0(v_x_838_, v_prec_839_);
lean_dec(v_prec_839_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringHost___lam__0(lean_object* v_x_846_){
_start:
{
switch(lean_obj_tag(v_x_846_))
{
case 0:
{
lean_object* v_name_847_; 
v_name_847_ = lean_ctor_get(v_x_846_, 0);
lean_inc_ref(v_name_847_);
return v_name_847_;
}
case 1:
{
lean_object* v_ipv4_848_; lean_object* v___x_849_; 
v_ipv4_848_ = lean_ctor_get(v_x_846_, 0);
v___x_849_ = lean_uv_ntop_v4(v_ipv4_848_);
return v___x_849_;
}
case 2:
{
lean_object* v_ipv6_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v_ipv6_850_ = lean_ctor_get(v_x_846_, 0);
v___x_851_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_852_ = lean_uv_ntop_v6(v_ipv6_850_);
v___x_853_ = lean_string_append(v___x_851_, v___x_852_);
lean_dec_ref(v___x_852_);
v___x_854_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_855_ = lean_string_append(v___x_853_, v___x_854_);
return v___x_855_;
}
case 3:
{
lean_object* v___x_856_; 
v___x_856_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
return v___x_856_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringHost___lam__0___boxed(lean_object* v_x_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_Std_Http_URI_instToStringHost___lam__0(v_x_857_);
lean_dec(v_x_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorIdx___impl(lean_object* v_x_861_){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = lean_obj_tag_nat(v_x_861_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorIdx___impl___boxed(lean_object* v_x_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l_Std_Http_URI_Port_ctorIdx___impl(v_x_863_);
lean_dec(v_x_863_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___redArg(lean_object* v_t_865_, lean_object* v_k_866_){
_start:
{
if (lean_obj_tag(v_t_865_) == 2)
{
uint16_t v_port_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_port_867_ = lean_ctor_get_uint16(v_t_865_, 0);
v___x_868_ = lean_box(v_port_867_);
v___x_869_ = lean_apply_1(v_k_866_, v___x_868_);
return v___x_869_;
}
else
{
return v_k_866_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___redArg___boxed(lean_object* v_t_870_, lean_object* v_k_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_870_, v_k_871_);
lean_dec(v_t_870_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim(lean_object* v_motive_873_, lean_object* v_ctorIdx_874_, lean_object* v_t_875_, lean_object* v_h_876_, lean_object* v_k_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_875_, v_k_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_ctorElim___boxed(lean_object* v_motive_879_, lean_object* v_ctorIdx_880_, lean_object* v_t_881_, lean_object* v_h_882_, lean_object* v_k_883_){
_start:
{
lean_object* v_res_884_; 
v_res_884_ = l_Std_Http_URI_Port_ctorElim(v_motive_879_, v_ctorIdx_880_, v_t_881_, v_h_882_, v_k_883_);
lean_dec(v_t_881_);
lean_dec(v_ctorIdx_880_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___redArg(lean_object* v_t_885_, lean_object* v_omitted_886_){
_start:
{
lean_object* v___x_887_; 
v___x_887_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_885_, v_omitted_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___redArg___boxed(lean_object* v_t_888_, lean_object* v_omitted_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Std_Http_URI_Port_omitted_elim___redArg(v_t_888_, v_omitted_889_);
lean_dec(v_t_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim(lean_object* v_motive_891_, lean_object* v_t_892_, lean_object* v_h_893_, lean_object* v_omitted_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_892_, v_omitted_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_omitted_elim___boxed(lean_object* v_motive_896_, lean_object* v_t_897_, lean_object* v_h_898_, lean_object* v_omitted_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_Std_Http_URI_Port_omitted_elim(v_motive_896_, v_t_897_, v_h_898_, v_omitted_899_);
lean_dec(v_t_897_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___redArg(lean_object* v_t_901_, lean_object* v_empty_902_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_901_, v_empty_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___redArg___boxed(lean_object* v_t_904_, lean_object* v_empty_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_Std_Http_URI_Port_empty_elim___redArg(v_t_904_, v_empty_905_);
lean_dec(v_t_904_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim(lean_object* v_motive_907_, lean_object* v_t_908_, lean_object* v_h_909_, lean_object* v_empty_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_908_, v_empty_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_empty_elim___boxed(lean_object* v_motive_912_, lean_object* v_t_913_, lean_object* v_h_914_, lean_object* v_empty_915_){
_start:
{
lean_object* v_res_916_; 
v_res_916_ = l_Std_Http_URI_Port_empty_elim(v_motive_912_, v_t_913_, v_h_914_, v_empty_915_);
lean_dec(v_t_913_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___redArg(lean_object* v_t_917_, lean_object* v_value_918_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_917_, v_value_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___redArg___boxed(lean_object* v_t_920_, lean_object* v_value_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Std_Http_URI_Port_value_elim___redArg(v_t_920_, v_value_921_);
lean_dec(v_t_920_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim(lean_object* v_motive_923_, lean_object* v_t_924_, lean_object* v_h_925_, lean_object* v_value_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_Std_Http_URI_Port_ctorElim___redArg(v_t_924_, v_value_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Port_value_elim___boxed(lean_object* v_motive_928_, lean_object* v_t_929_, lean_object* v_h_930_, lean_object* v_value_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_Std_Http_URI_Port_value_elim(v_motive_928_, v_t_929_, v_h_930_, v_value_931_);
lean_dec(v_t_929_);
return v_res_932_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedPort_default(void){
_start:
{
lean_object* v___x_933_; 
v___x_933_ = lean_box(0);
return v___x_933_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedPort(void){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = lean_box(0);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPort_repr(lean_object* v_x_947_, lean_object* v_prec_948_){
_start:
{
lean_object* v___y_950_; lean_object* v___y_957_; 
if (!lean_is_scalar(v_x_947_))
{
uint16_t v_port_971_; lean_object* v___y_973_; lean_object* v___x_983_; uint8_t v___x_984_; 
v_port_971_ = lean_ctor_get_uint16(v_x_947_, 0);
v___x_983_ = lean_unsigned_to_nat(1024u);
v___x_984_ = lean_nat_dec_le(v___x_983_, v_prec_948_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; 
v___x_985_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_973_ = v___x_985_;
goto v___jp_972_;
}
else
{
lean_object* v___x_986_; 
v___x_986_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_973_ = v___x_986_;
goto v___jp_972_;
}
v___jp_972_:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; uint8_t v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_974_ = ((lean_object*)(l_Std_Http_URI_instReprPort_repr___closed__6));
v___x_975_ = lean_uint16_to_nat(v_port_971_);
v___x_976_ = l_Nat_reprFast(v___x_975_);
v___x_977_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
v___x_978_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_974_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
lean_inc(v___y_973_);
v___x_979_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_979_, 0, v___y_973_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
v___x_980_ = 0;
v___x_981_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_981_, 0, v___x_979_);
lean_ctor_set_uint8(v___x_981_, sizeof(void*)*1, v___x_980_);
v___x_982_ = l_Repr_addAppParen(v___x_981_, v_prec_948_);
return v___x_982_;
}
}
else
switch(lean_unbox(v_x_947_))
{
case 0:
{
lean_object* v___x_963_; uint8_t v___x_964_; 
v___x_963_ = lean_unsigned_to_nat(1024u);
v___x_964_ = lean_nat_dec_le(v___x_963_, v_prec_948_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; 
v___x_965_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_957_ = v___x_965_;
goto v___jp_956_;
}
else
{
lean_object* v___x_966_; 
v___x_966_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_957_ = v___x_966_;
goto v___jp_956_;
}
}
case 1:
{
lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_967_ = lean_unsigned_to_nat(1024u);
v___x_968_ = lean_nat_dec_le(v___x_967_, v_prec_948_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; 
v___x_969_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_950_ = v___x_969_;
goto v___jp_949_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_950_ = v___x_970_;
goto v___jp_949_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_949_:
{
lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_951_ = ((lean_object*)(l_Std_Http_URI_instReprPort_repr___closed__1));
lean_inc(v___y_950_);
v___x_952_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_952_, 0, v___y_950_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = 0;
v___x_954_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_954_, 0, v___x_952_);
lean_ctor_set_uint8(v___x_954_, sizeof(void*)*1, v___x_953_);
v___x_955_ = l_Repr_addAppParen(v___x_954_, v_prec_948_);
return v___x_955_;
}
v___jp_956_:
{
lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_958_ = ((lean_object*)(l_Std_Http_URI_instReprPort_repr___closed__3));
lean_inc(v___y_957_);
v___x_959_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_959_, 0, v___y_957_);
lean_ctor_set(v___x_959_, 1, v___x_958_);
v___x_960_ = 0;
v___x_961_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set_uint8(v___x_961_, sizeof(void*)*1, v___x_960_);
v___x_962_ = l_Repr_addAppParen(v___x_961_, v_prec_948_);
return v___x_962_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPort_repr___boxed(lean_object* v_x_987_, lean_object* v_prec_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Std_Http_URI_instReprPort_repr(v_x_987_, v_prec_988_);
lean_dec(v_prec_988_);
lean_dec(v_x_987_);
return v_res_989_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableEqPort_decEq(lean_object* v_x_992_, lean_object* v_x_993_){
_start:
{
if (!lean_is_scalar(v_x_992_))
{
if (lean_obj_tag(v_x_993_) == 2)
{
uint16_t v_port_998_; uint16_t v_port_999_; uint8_t v___x_1000_; 
v_port_998_ = lean_ctor_get_uint16(v_x_992_, 0);
v_port_999_ = lean_ctor_get_uint16(v_x_993_, 0);
v___x_1000_ = lean_uint16_dec_eq(v_port_998_, v_port_999_);
return v___x_1000_;
}
else
{
uint8_t v___x_1001_; 
v___x_1001_ = 0;
return v___x_1001_;
}
}
else
switch(lean_unbox(v_x_992_))
{
case 0:
{
if (lean_obj_tag(v_x_993_) == 0)
{
uint8_t v___x_994_; 
v___x_994_ = 1;
return v___x_994_;
}
else
{
uint8_t v___x_995_; 
v___x_995_ = 0;
return v___x_995_;
}
}
case 1:
{
if (lean_obj_tag(v_x_993_) == 1)
{
uint8_t v___x_996_; 
v___x_996_ = 1;
return v___x_996_;
}
else
{
uint8_t v___x_997_; 
v___x_997_ = 0;
return v___x_997_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableEqPort_decEq___boxed(lean_object* v_x_1002_, lean_object* v_x_1003_){
_start:
{
uint8_t v_res_1004_; lean_object* v_r_1005_; 
v_res_1004_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_x_1002_, v_x_1003_);
lean_dec(v_x_1003_);
lean_dec(v_x_1002_);
v_r_1005_ = lean_box(v_res_1004_);
return v_r_1005_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instDecidableEqPort(lean_object* v_x_1006_, lean_object* v_x_1007_){
_start:
{
uint8_t v___x_1008_; 
v___x_1008_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_x_1006_, v_x_1007_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instDecidableEqPort___boxed(lean_object* v_x_1009_, lean_object* v_x_1010_){
_start:
{
uint8_t v_res_1011_; lean_object* v_r_1012_; 
v_res_1011_ = l_Std_Http_URI_instDecidableEqPort(v_x_1009_, v_x_1010_);
lean_dec(v_x_1010_);
lean_dec(v_x_1009_);
v_r_1012_ = lean_box(v_res_1011_);
return v_r_1012_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedAuthority_default___closed__0(void){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1013_ = lean_box(0);
v___x_1014_ = l_Std_Http_URI_instInhabitedHost_default;
v___x_1015_ = lean_box(0);
v___x_1016_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v___x_1014_);
lean_ctor_set(v___x_1016_, 2, v___x_1013_);
return v___x_1016_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedAuthority_default(void){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_obj_once(&l_Std_Http_URI_instInhabitedAuthority_default___closed__0, &l_Std_Http_URI_instInhabitedAuthority_default___closed__0_once, _init_l_Std_Http_URI_instInhabitedAuthority_default___closed__0);
return v___x_1017_;
}
}
static lean_object* _init_l_Std_Http_URI_instInhabitedAuthority(void){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Std_Http_URI_instInhabitedAuthority_default;
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0(lean_object* v_x_1019_, lean_object* v_x_1020_){
_start:
{
if (!lean_is_scalar(v_x_1019_))
{
lean_object* v_val_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v_val_1022_ = lean_ctor_get(v_x_1019_, 0);
lean_inc(v_val_1022_);
lean_dec_ref_known(v_x_1019_, 1);
v___x_1023_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_1024_ = l_Std_Http_URI_instReprUserInfo_repr___redArg(v_val_1022_);
v___x_1025_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
v___x_1026_ = l_Repr_addAppParen(v___x_1025_, v_x_1020_);
return v___x_1026_;
}
else
{
lean_object* v___x_1021_; 
v___x_1021_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0___boxed(lean_object* v_x_1027_, lean_object* v_x_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0(v_x_1027_, v_x_1028_);
lean_dec(v_x_1028_);
return v_res_1029_;
}
}
static lean_object* _init_l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_unsigned_to_nat(8u);
v___x_1043_ = lean_nat_to_int(v___x_1042_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr___redArg(lean_object* v_x_1047_){
_start:
{
lean_object* v_userInfo_1048_; lean_object* v_host_1049_; lean_object* v_port_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___y_1069_; lean_object* v___x_1089_; lean_object* v_ctr_1091_; lean_object* v_a_1092_; 
v_userInfo_1048_ = lean_ctor_get(v_x_1047_, 0);
lean_inc(v_userInfo_1048_);
v_host_1049_ = lean_ctor_get(v_x_1047_, 1);
lean_inc(v_host_1049_);
v_port_1050_ = lean_ctor_get(v_x_1047_, 2);
lean_inc(v_port_1050_);
lean_dec_ref(v_x_1047_);
v___x_1051_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_1052_ = ((lean_object*)(l_Std_Http_URI_instReprAuthority_repr___redArg___closed__3));
v___x_1053_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7);
v___x_1054_ = lean_unsigned_to_nat(0u);
v___x_1055_ = l_Option_repr___at___00Std_Http_URI_instReprAuthority_repr_spec__0(v_userInfo_1048_, v___x_1054_);
v___x_1056_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1053_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = 0;
v___x_1058_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*1, v___x_1057_);
v___x_1059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1052_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
v___x_1060_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_1061_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1059_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
v___x_1062_ = lean_box(1);
v___x_1063_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1061_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v___x_1064_ = ((lean_object*)(l_Std_Http_URI_instReprAuthority_repr___redArg___closed__5));
v___x_1065_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1063_);
lean_ctor_set(v___x_1065_, 1, v___x_1064_);
v___x_1066_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
lean_ctor_set(v___x_1066_, 1, v___x_1051_);
v___x_1067_ = lean_obj_once(&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6, &l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6_once, _init_l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6);
v___x_1089_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
switch(lean_obj_tag(v_host_1049_))
{
case 0:
{
lean_object* v_name_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1110_; 
v_name_1101_ = lean_ctor_get(v_host_1049_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_host_1049_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1103_ = v_host_1049_;
v_isShared_1104_ = v_isSharedCheck_1110_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_name_1101_);
lean_dec(v_host_1049_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1110_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1108_; 
v___x_1105_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__1));
v___x_1106_ = l_String_quote(v_name_1101_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set_tag(v___x_1103_, 3);
lean_ctor_set(v___x_1103_, 0, v___x_1106_);
v___x_1108_ = v___x_1103_;
goto v_reusejp_1107_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v___x_1106_);
v___x_1108_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1107_;
}
v_reusejp_1107_:
{
v_ctr_1091_ = v___x_1105_;
v_a_1092_ = v___x_1108_;
goto v___jp_1090_;
}
}
}
case 1:
{
lean_object* v_ipv4_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1120_; 
v_ipv4_1111_ = lean_ctor_get(v_host_1049_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v_host_1049_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1113_ = v_host_1049_;
v_isShared_1114_ = v_isSharedCheck_1120_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_ipv4_1111_);
lean_dec(v_host_1049_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1120_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v___x_1115_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__2));
v___x_1116_ = lean_uv_ntop_v4(v_ipv4_1111_);
lean_dec_ref(v_ipv4_1111_);
if (v_isShared_1114_ == 0)
{
lean_ctor_set_tag(v___x_1113_, 3);
lean_ctor_set(v___x_1113_, 0, v___x_1116_);
v___x_1118_ = v___x_1113_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1116_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
v_ctr_1091_ = v___x_1115_;
v_a_1092_ = v___x_1118_;
goto v___jp_1090_;
}
}
}
case 2:
{
lean_object* v_ipv6_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1130_; 
v_ipv6_1121_ = lean_ctor_get(v_host_1049_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v_host_1049_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1123_ = v_host_1049_;
v_isShared_1124_ = v_isSharedCheck_1130_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_ipv6_1121_);
lean_dec(v_host_1049_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1130_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1128_; 
v___x_1125_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__3));
v___x_1126_ = lean_uv_ntop_v6(v_ipv6_1121_);
lean_dec_ref(v_ipv6_1121_);
if (v_isShared_1124_ == 0)
{
lean_ctor_set_tag(v___x_1123_, 3);
lean_ctor_set(v___x_1123_, 0, v___x_1126_);
v___x_1128_ = v___x_1123_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1126_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
v_ctr_1091_ = v___x_1125_;
v_a_1092_ = v___x_1128_;
goto v___jp_1090_;
}
}
}
case 3:
{
lean_object* v___x_1131_; 
v___x_1131_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__5));
v___y_1069_ = v___x_1131_;
goto v___jp_1068_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1070_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1067_);
lean_ctor_set(v___x_1070_, 1, v___y_1069_);
v___x_1071_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1071_, 0, v___x_1070_);
lean_ctor_set_uint8(v___x_1071_, sizeof(void*)*1, v___x_1057_);
v___x_1072_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1066_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1072_);
lean_ctor_set(v___x_1073_, 1, v___x_1060_);
v___x_1074_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
lean_ctor_set(v___x_1074_, 1, v___x_1062_);
v___x_1075_ = ((lean_object*)(l_Std_Http_URI_instReprAuthority_repr___redArg___closed__8));
v___x_1076_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1074_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
v___x_1077_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v___x_1051_);
v___x_1078_ = l_Std_Http_URI_instReprPort_repr(v_port_1050_, v___x_1054_);
lean_dec(v_port_1050_);
v___x_1079_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1067_);
lean_ctor_set(v___x_1079_, 1, v___x_1078_);
v___x_1080_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*1, v___x_1057_);
v___x_1081_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1077_);
lean_ctor_set(v___x_1081_, 1, v___x_1080_);
v___x_1082_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_1083_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_1084_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1083_);
lean_ctor_set(v___x_1084_, 1, v___x_1081_);
v___x_1085_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_1086_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1084_);
lean_ctor_set(v___x_1086_, 1, v___x_1085_);
v___x_1087_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1082_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
v___x_1088_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
lean_ctor_set_uint8(v___x_1088_, sizeof(void*)*1, v___x_1057_);
return v___x_1088_;
}
v___jp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1093_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__0));
v___x_1094_ = lean_string_append(v___x_1093_, v_ctr_1091_);
v___x_1095_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
v___x_1096_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1095_);
lean_ctor_set(v___x_1096_, 1, v___x_1062_);
v___x_1097_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1096_);
lean_ctor_set(v___x_1097_, 1, v_a_1092_);
v___x_1098_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1089_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*1, v___x_1057_);
v___x_1100_ = l_Repr_addAppParen(v___x_1099_, v___x_1054_);
v___y_1069_ = v___x_1100_;
goto v___jp_1068_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr(lean_object* v_x_1132_, lean_object* v_prec_1133_){
_start:
{
lean_object* v___x_1134_; 
v___x_1134_ = l_Std_Http_URI_instReprAuthority_repr___redArg(v_x_1132_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprAuthority_repr___boxed(lean_object* v_x_1135_, lean_object* v_prec_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l_Std_Http_URI_instReprAuthority_repr(v_x_1135_, v_prec_1136_);
lean_dec(v_prec_1136_);
return v_res_1137_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0(lean_object* v_x_1140_, lean_object* v_x_1141_){
_start:
{
if (!lean_is_scalar(v_x_1140_))
{
if (!lean_is_scalar(v_x_1141_))
{
lean_object* v_val_1145_; lean_object* v_val_1146_; uint8_t v___x_1147_; 
v_val_1145_ = lean_ctor_get(v_x_1140_, 0);
v_val_1146_ = lean_ctor_get(v_x_1141_, 0);
v___x_1147_ = l_Std_Http_URI_instBEqUserInfo_beq(v_val_1145_, v_val_1146_);
return v___x_1147_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = 0;
return v___x_1144_;
}
}
else
{
if (!lean_is_scalar(v_x_1141_))
{
uint8_t v___x_1143_; 
v___x_1143_ = 0;
return v___x_1143_;
}
else
{
uint8_t v___x_1142_; 
v___x_1142_ = 1;
return v___x_1142_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0___boxed(lean_object* v_x_1148_, lean_object* v_x_1149_){
_start:
{
uint8_t v_res_1150_; lean_object* v_r_1151_; 
v_res_1150_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0(v_x_1148_, v_x_1149_);
lean_dec(v_x_1149_);
lean_dec(v_x_1148_);
v_r_1151_ = lean_box(v_res_1150_);
return v_r_1151_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqAuthority_beq(lean_object* v_x_1152_, lean_object* v_x_1153_){
_start:
{
lean_object* v_userInfo_1154_; lean_object* v_host_1155_; lean_object* v_port_1156_; lean_object* v_userInfo_1157_; lean_object* v_host_1158_; lean_object* v_port_1159_; uint8_t v___x_1160_; 
v_userInfo_1154_ = lean_ctor_get(v_x_1152_, 0);
v_host_1155_ = lean_ctor_get(v_x_1152_, 1);
v_port_1156_ = lean_ctor_get(v_x_1152_, 2);
v_userInfo_1157_ = lean_ctor_get(v_x_1153_, 0);
v_host_1158_ = lean_ctor_get(v_x_1153_, 1);
v_port_1159_ = lean_ctor_get(v_x_1153_, 2);
v___x_1160_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqAuthority_beq_spec__0(v_userInfo_1154_, v_userInfo_1157_);
if (v___x_1160_ == 0)
{
return v___x_1160_;
}
else
{
uint8_t v___x_1161_; 
v___x_1161_ = l_Std_Http_URI_instBEqHost_beq(v_host_1155_, v_host_1158_);
if (v___x_1161_ == 0)
{
return v___x_1161_;
}
else
{
uint8_t v___x_1162_; 
v___x_1162_ = l_Std_Http_URI_instDecidableEqPort_decEq(v_port_1156_, v_port_1159_);
return v___x_1162_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqAuthority_beq___boxed(lean_object* v_x_1163_, lean_object* v_x_1164_){
_start:
{
uint8_t v_res_1165_; lean_object* v_r_1166_; 
v_res_1165_ = l_Std_Http_URI_instBEqAuthority_beq(v_x_1163_, v_x_1164_);
lean_dec_ref(v_x_1164_);
lean_dec_ref(v_x_1163_);
v_r_1166_ = lean_box(v_res_1165_);
return v_r_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringAuthority___lam__0(lean_object* v_auth_1171_){
_start:
{
lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v_userInfo_1178_; lean_object* v_host_1179_; lean_object* v_port_1180_; lean_object* v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1192_; 
v_userInfo_1178_ = lean_ctor_get(v_auth_1171_, 0);
lean_inc(v_userInfo_1178_);
v_host_1179_ = lean_ctor_get(v_auth_1171_, 1);
lean_inc(v_host_1179_);
v_port_1180_ = lean_ctor_get(v_auth_1171_, 2);
lean_inc(v_port_1180_);
lean_dec_ref(v_auth_1171_);
if (!lean_is_scalar(v_userInfo_1178_))
{
lean_object* v_val_1204_; lean_object* v_password_1205_; 
v_val_1204_ = lean_ctor_get(v_userInfo_1178_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_userInfo_1178_, 1);
v_password_1205_ = lean_ctor_get(v_val_1204_, 1);
if (!lean_is_scalar(v_password_1205_))
{
lean_object* v_username_1210_; lean_object* v_val_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_inc_ref(v_password_1205_);
v_username_1210_ = lean_ctor_get(v_val_1204_, 0);
lean_inc_ref(v_username_1210_);
lean_dec(v_val_1204_);
v_val_1211_ = lean_ctor_get(v_password_1205_, 0);
lean_inc(v_val_1211_);
lean_dec_ref_known(v_password_1205_, 1);
v___x_1212_ = lean_string_from_utf8_unchecked(v_username_1210_);
v___x_1213_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_1214_ = lean_string_append(v___x_1212_, v___x_1213_);
v___x_1215_ = lean_string_from_utf8_unchecked(v_val_1211_);
v___x_1216_ = lean_string_append(v___x_1214_, v___x_1215_);
lean_dec_ref(v___x_1215_);
v___x_1217_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_1218_ = lean_string_append(v___x_1216_, v___x_1217_);
v___y_1192_ = v___x_1218_;
goto v___jp_1191_;
}
else
{
lean_object* v_username_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v_username_1206_ = lean_ctor_get(v_val_1204_, 0);
lean_inc_ref(v_username_1206_);
lean_dec(v_val_1204_);
v___x_1207_ = lean_string_from_utf8_unchecked(v_username_1206_);
v___x_1208_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_1209_ = lean_string_append(v___x_1207_, v___x_1208_);
v___y_1192_ = v___x_1209_;
goto v___jp_1191_;
}
}
else
{
lean_object* v___x_1203_; 
v___x_1203_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_1192_ = v___x_1203_;
goto v___jp_1191_;
}
v___jp_1172_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1176_ = lean_string_append(v___y_1174_, v___y_1173_);
lean_dec_ref(v___y_1173_);
v___x_1177_ = lean_string_append(v___x_1176_, v___y_1175_);
lean_dec_ref(v___y_1175_);
return v___x_1177_;
}
v___jp_1181_:
{
if (!lean_is_scalar(v_port_1180_))
{
uint16_t v_port_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v_port_1186_ = lean_ctor_get_uint16(v_port_1180_, 0);
lean_dec_ref_known(v_port_1180_, 0);
v___x_1187_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_1188_ = lean_uint16_to_nat(v_port_1186_);
v___x_1189_ = l_Nat_reprFast(v___x_1188_);
v___x_1190_ = lean_string_append(v___x_1187_, v___x_1189_);
lean_dec_ref(v___x_1189_);
v___y_1173_ = v___y_1183_;
v___y_1174_ = v___y_1182_;
v___y_1175_ = v___x_1190_;
goto v___jp_1172_;
}
else
switch(lean_unbox(v_port_1180_))
{
case 0:
{
lean_object* v___x_1184_; 
v___x_1184_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_1173_ = v___y_1183_;
v___y_1174_ = v___y_1182_;
v___y_1175_ = v___x_1184_;
goto v___jp_1172_;
}
case 1:
{
lean_object* v___x_1185_; 
v___x_1185_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_1173_ = v___y_1183_;
v___y_1174_ = v___y_1182_;
v___y_1175_ = v___x_1185_;
goto v___jp_1172_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1191_:
{
switch(lean_obj_tag(v_host_1179_))
{
case 0:
{
lean_object* v_name_1193_; 
v_name_1193_ = lean_ctor_get(v_host_1179_, 0);
lean_inc_ref(v_name_1193_);
lean_dec_ref_known(v_host_1179_, 1);
v___y_1182_ = v___y_1192_;
v___y_1183_ = v_name_1193_;
goto v___jp_1181_;
}
case 1:
{
lean_object* v_ipv4_1194_; lean_object* v___x_1195_; 
v_ipv4_1194_ = lean_ctor_get(v_host_1179_, 0);
lean_inc_ref(v_ipv4_1194_);
lean_dec_ref_known(v_host_1179_, 1);
v___x_1195_ = lean_uv_ntop_v4(v_ipv4_1194_);
lean_dec_ref(v_ipv4_1194_);
v___y_1182_ = v___y_1192_;
v___y_1183_ = v___x_1195_;
goto v___jp_1181_;
}
case 2:
{
lean_object* v_ipv6_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v_ipv6_1196_ = lean_ctor_get(v_host_1179_, 0);
lean_inc_ref(v_ipv6_1196_);
lean_dec_ref_known(v_host_1179_, 1);
v___x_1197_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_1198_ = lean_uv_ntop_v6(v_ipv6_1196_);
lean_dec_ref(v_ipv6_1196_);
v___x_1199_ = lean_string_append(v___x_1197_, v___x_1198_);
lean_dec_ref(v___x_1198_);
v___x_1200_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_1201_ = lean_string_append(v___x_1199_, v___x_1200_);
v___y_1182_ = v___y_1192_;
v___y_1183_ = v___x_1201_;
goto v___jp_1181_;
}
case 3:
{
lean_object* v___x_1202_; 
v___x_1202_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_1182_ = v___y_1192_;
v___y_1183_ = v___x_1202_;
goto v___jp_1181_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_1228_, lean_object* v_x_1229_, lean_object* v_x_1230_){
_start:
{
if (!lean_is_scalar(v_x_1230_))
{
lean_object* v_head_1231_; lean_object* v_tail_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1244_; 
v_head_1231_ = lean_ctor_get(v_x_1230_, 0);
v_tail_1232_ = lean_ctor_get(v_x_1230_, 1);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_x_1230_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1234_ = v_x_1230_;
v_isShared_1235_ = v_isSharedCheck_1244_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_tail_1232_);
lean_inc(v_head_1231_);
lean_dec(v_x_1230_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1244_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v___x_1237_; 
lean_inc(v_x_1228_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set_tag(v___x_1234_, 5);
lean_ctor_set(v___x_1234_, 1, v_x_1228_);
lean_ctor_set(v___x_1234_, 0, v_x_1229_);
v___x_1237_ = v___x_1234_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_x_1229_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_x_1228_);
v___x_1237_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1238_ = lean_string_from_utf8_unchecked(v_head_1231_);
v___x_1239_ = l_String_quote(v___x_1238_);
v___x_1240_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1239_);
v___x_1241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1237_);
lean_ctor_set(v___x_1241_, 1, v___x_1240_);
v_x_1229_ = v___x_1241_;
v_x_1230_ = v_tail_1232_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1228_);
return v_x_1229_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1(lean_object* v_x_1245_, lean_object* v_x_1246_, lean_object* v_x_1247_){
_start:
{
if (!lean_is_scalar(v_x_1247_))
{
lean_object* v_head_1248_; lean_object* v_tail_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1261_; 
v_head_1248_ = lean_ctor_get(v_x_1247_, 0);
v_tail_1249_ = lean_ctor_get(v_x_1247_, 1);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_x_1247_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1251_ = v_x_1247_;
v_isShared_1252_ = v_isSharedCheck_1261_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_tail_1249_);
lean_inc(v_head_1248_);
lean_dec(v_x_1247_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1261_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v___x_1254_; 
lean_inc(v_x_1245_);
if (v_isShared_1252_ == 0)
{
lean_ctor_set_tag(v___x_1251_, 5);
lean_ctor_set(v___x_1251_, 1, v_x_1245_);
lean_ctor_set(v___x_1251_, 0, v_x_1246_);
v___x_1254_ = v___x_1251_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_x_1246_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_x_1245_);
v___x_1254_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1255_ = lean_string_from_utf8_unchecked(v_head_1248_);
v___x_1256_ = l_String_quote(v___x_1255_);
v___x_1257_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
v___x_1258_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1254_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v___x_1259_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1_spec__2(v_x_1245_, v___x_1258_, v_tail_1249_);
return v___x_1259_;
}
}
}
else
{
lean_dec(v_x_1245_);
return v_x_1246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0___lam__0(lean_object* v___y_1262_){
_start:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = lean_string_from_utf8_unchecked(v___y_1262_);
v___x_1264_ = l_String_quote(v___x_1263_);
v___x_1265_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0(lean_object* v_x_1266_, lean_object* v_x_1267_){
_start:
{
if (!lean_is_scalar(v_x_1266_))
{
lean_object* v_tail_1269_; 
v_tail_1269_ = lean_ctor_get(v_x_1266_, 1);
if (!lean_is_scalar(v_tail_1269_))
{
lean_object* v_head_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
lean_inc_ref(v_tail_1269_);
v_head_1272_ = lean_ctor_get(v_x_1266_, 0);
lean_inc(v_head_1272_);
lean_dec_ref_known(v_x_1266_, 2);
v___x_1273_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0___lam__0(v_head_1272_);
v___x_1274_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0_spec__1(v_x_1267_, v___x_1273_, v_tail_1269_);
return v___x_1274_;
}
else
{
lean_object* v_head_1270_; lean_object* v___x_1271_; 
lean_dec(v_x_1267_);
v_head_1270_ = lean_ctor_get(v_x_1266_, 0);
lean_inc(v_head_1270_);
lean_dec_ref_known(v_x_1266_, 2);
v___x_1271_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0___lam__0(v_head_1270_);
return v___x_1271_;
}
}
else
{
lean_object* v___x_1268_; 
lean_dec(v_x_1267_);
v___x_1268_ = lean_box(0);
return v___x_1268_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1279_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__0));
v___x_1280_ = lean_string_length(v___x_1279_);
return v___x_1280_;
}
}
static lean_object* _init_l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_obj_once(&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2, &l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2_once, _init_l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__2);
v___x_1282_ = lean_nat_to_int(v___x_1281_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0(lean_object* v_xs_1290_){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1291_ = lean_array_get_size(v_xs_1290_);
v___x_1292_ = lean_unsigned_to_nat(0u);
v___x_1293_ = lean_nat_dec_eq(v___x_1291_, v___x_1292_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1294_ = lean_array_to_list(v_xs_1290_);
v___x_1295_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1));
v___x_1296_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0_spec__0(v___x_1294_, v___x_1295_);
v___x_1297_ = lean_obj_once(&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3, &l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3_once, _init_l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3);
v___x_1298_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__4));
v___x_1299_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
lean_ctor_set(v___x_1299_, 1, v___x_1296_);
v___x_1300_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__5));
v___x_1301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1299_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
v___x_1302_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1297_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = l_Std_Format_fill(v___x_1302_);
return v___x_1303_;
}
else
{
lean_object* v___x_1304_; 
lean_dec_ref(v_xs_1290_);
v___x_1304_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__7));
return v___x_1304_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr___redArg(lean_object* v_x_1317_){
_start:
{
lean_object* v_segments_1318_; uint8_t v_absolute_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1351_; 
v_segments_1318_ = lean_ctor_get(v_x_1317_, 0);
v_absolute_1319_ = lean_ctor_get_uint8(v_x_1317_, sizeof(void*)*1);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_x_1317_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1321_ = v_x_1317_;
v_isShared_1322_ = v_isSharedCheck_1351_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_segments_1318_);
lean_dec(v_x_1317_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1351_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; uint8_t v___x_1328_; lean_object* v___x_1330_; 
v___x_1323_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_1324_ = ((lean_object*)(l_Std_Http_URI_instReprPath_repr___redArg___closed__3));
v___x_1325_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7);
v___x_1326_ = l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0(v_segments_1318_);
v___x_1327_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1325_);
lean_ctor_set(v___x_1327_, 1, v___x_1326_);
v___x_1328_ = 0;
if (v_isShared_1322_ == 0)
{
lean_ctor_set_tag(v___x_1321_, 6);
lean_ctor_set(v___x_1321_, 0, v___x_1327_);
v___x_1330_ = v___x_1321_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v___x_1327_);
v___x_1330_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
lean_ctor_set_uint8(v___x_1330_, sizeof(void*)*1, v___x_1328_);
v___x_1331_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1324_);
lean_ctor_set(v___x_1331_, 1, v___x_1330_);
v___x_1332_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_1333_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1331_);
lean_ctor_set(v___x_1333_, 1, v___x_1332_);
v___x_1334_ = lean_box(1);
v___x_1335_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1333_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
v___x_1336_ = ((lean_object*)(l_Std_Http_URI_instReprPath_repr___redArg___closed__5));
v___x_1337_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1335_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
v___x_1338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
lean_ctor_set(v___x_1338_, 1, v___x_1323_);
v___x_1339_ = l_Bool_repr___redArg(v_absolute_1319_);
v___x_1340_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1325_);
lean_ctor_set(v___x_1340_, 1, v___x_1339_);
v___x_1341_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1341_, 0, v___x_1340_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*1, v___x_1328_);
v___x_1342_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1338_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
v___x_1343_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_1344_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_1345_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v___x_1342_);
v___x_1346_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_1347_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1345_);
lean_ctor_set(v___x_1347_, 1, v___x_1346_);
v___x_1348_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1343_);
lean_ctor_set(v___x_1348_, 1, v___x_1347_);
v___x_1349_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
lean_ctor_set_uint8(v___x_1349_, sizeof(void*)*1, v___x_1328_);
return v___x_1349_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr(lean_object* v_x_1352_, lean_object* v_prec_1353_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = l_Std_Http_URI_instReprPath_repr___redArg(v_x_1352_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprPath_repr___boxed(lean_object* v_x_1355_, lean_object* v_prec_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_Std_Http_URI_instReprPath_repr(v_x_1355_, v_prec_1356_);
lean_dec(v_prec_1356_);
return v_res_1357_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg(lean_object* v_xs_1360_, lean_object* v_ys_1361_, lean_object* v_x_1362_){
_start:
{
lean_object* v_zero_1363_; uint8_t v_isZero_1364_; 
v_zero_1363_ = lean_unsigned_to_nat(0u);
v_isZero_1364_ = lean_nat_dec_eq(v_x_1362_, v_zero_1363_);
if (v_isZero_1364_ == 1)
{
lean_dec(v_x_1362_);
return v_isZero_1364_;
}
else
{
lean_object* v_one_1365_; lean_object* v_n_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; uint8_t v___x_1369_; 
v_one_1365_ = lean_unsigned_to_nat(1u);
v_n_1366_ = lean_nat_sub(v_x_1362_, v_one_1365_);
lean_dec(v_x_1362_);
v___x_1367_ = lean_array_fget_borrowed(v_xs_1360_, v_n_1366_);
v___x_1368_ = lean_array_fget_borrowed(v_ys_1361_, v_n_1366_);
v___x_1369_ = lean_sarray_dec_eq(v___x_1367_, v___x_1368_);
if (v___x_1369_ == 0)
{
lean_dec(v_n_1366_);
return v___x_1369_;
}
else
{
v_x_1362_ = v_n_1366_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg___boxed(lean_object* v_xs_1371_, lean_object* v_ys_1372_, lean_object* v_x_1373_){
_start:
{
uint8_t v_res_1374_; lean_object* v_r_1375_; 
v_res_1374_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg(v_xs_1371_, v_ys_1372_, v_x_1373_);
lean_dec_ref(v_ys_1372_);
lean_dec_ref(v_xs_1371_);
v_r_1375_ = lean_box(v_res_1374_);
return v_r_1375_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqPath_beq(lean_object* v_x_1376_, lean_object* v_x_1377_){
_start:
{
lean_object* v_segments_1378_; uint8_t v_absolute_1379_; lean_object* v_segments_1380_; uint8_t v_absolute_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; uint8_t v___x_1384_; 
v_segments_1378_ = lean_ctor_get(v_x_1376_, 0);
v_absolute_1379_ = lean_ctor_get_uint8(v_x_1376_, sizeof(void*)*1);
v_segments_1380_ = lean_ctor_get(v_x_1377_, 0);
v_absolute_1381_ = lean_ctor_get_uint8(v_x_1377_, sizeof(void*)*1);
v___x_1382_ = lean_array_get_size(v_segments_1378_);
v___x_1383_ = lean_array_get_size(v_segments_1380_);
v___x_1384_ = lean_nat_dec_eq(v___x_1382_, v___x_1383_);
if (v___x_1384_ == 0)
{
return v___x_1384_;
}
else
{
uint8_t v___x_1385_; 
v___x_1385_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg(v_segments_1378_, v_segments_1380_, v___x_1382_);
if (v___x_1385_ == 0)
{
return v___x_1385_;
}
else
{
if (v_absolute_1381_ == 0)
{
if (v_absolute_1379_ == 0)
{
return v___x_1385_;
}
else
{
return v_absolute_1381_;
}
}
else
{
return v_absolute_1379_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqPath_beq___boxed(lean_object* v_x_1386_, lean_object* v_x_1387_){
_start:
{
uint8_t v_res_1388_; lean_object* v_r_1389_; 
v_res_1388_ = l_Std_Http_URI_instBEqPath_beq(v_x_1386_, v_x_1387_);
lean_dec_ref(v_x_1387_);
lean_dec_ref(v_x_1386_);
v_r_1389_ = lean_box(v_res_1388_);
return v_r_1389_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0(lean_object* v_xs_1390_, lean_object* v_ys_1391_, lean_object* v_hsz_1392_, lean_object* v_x_1393_, lean_object* v_x_1394_){
_start:
{
uint8_t v___x_1395_; 
v___x_1395_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___redArg(v_xs_1390_, v_ys_1391_, v_x_1393_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0___boxed(lean_object* v_xs_1396_, lean_object* v_ys_1397_, lean_object* v_hsz_1398_, lean_object* v_x_1399_, lean_object* v_x_1400_){
_start:
{
uint8_t v_res_1401_; lean_object* v_r_1402_; 
v_res_1401_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqPath_beq_spec__0(v_xs_1396_, v_ys_1397_, v_hsz_1398_, v_x_1399_, v_x_1400_);
lean_dec_ref(v_ys_1397_);
lean_dec_ref(v_xs_1396_);
v_r_1402_ = lean_box(v_res_1401_);
return v_r_1402_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringPath___lam__0(lean_object* v_x_1405_){
_start:
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_string_from_utf8_unchecked(v_x_1405_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instToStringPath___lam__1(lean_object* v___f_1427_, lean_object* v_path_1428_){
_start:
{
lean_object* v_segments_1429_; uint8_t v_absolute_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; size_t v_sz_1433_; size_t v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v_result_1437_; 
v_segments_1429_ = lean_ctor_get(v_path_1428_, 0);
lean_inc_ref(v_segments_1429_);
v_absolute_1430_ = lean_ctor_get_uint8(v_path_1428_, sizeof(void*)*1);
lean_dec_ref(v_path_1428_);
v___x_1431_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__0));
v___x_1432_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__10));
v_sz_1433_ = lean_array_size(v_segments_1429_);
v___x_1434_ = ((size_t)0ULL);
v___x_1435_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1432_, v___f_1427_, v_sz_1433_, v___x_1434_, v_segments_1429_);
v___x_1436_ = lean_array_to_list(v___x_1435_);
v_result_1437_ = l_String_intercalate(v___x_1431_, v___x_1436_);
if (v_absolute_1430_ == 0)
{
return v_result_1437_;
}
else
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_string_append(v___x_1431_, v_result_1437_);
lean_dec_ref(v_result_1437_);
return v___x_1438_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_Path_isEmpty(lean_object* v_p_1443_){
_start:
{
lean_object* v_segments_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v_segments_1444_ = lean_ctor_get(v_p_1443_, 0);
v___x_1445_ = lean_array_get_size(v_segments_1444_);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1447_ = lean_nat_dec_eq(v___x_1445_, v___x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_isEmpty___boxed(lean_object* v_p_1448_){
_start:
{
uint8_t v_res_1449_; lean_object* v_r_1450_; 
v_res_1449_ = l_Std_Http_URI_Path_isEmpty(v_p_1448_);
lean_dec_ref(v_p_1448_);
v_r_1450_ = lean_box(v_res_1449_);
return v_r_1450_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0(lean_object* v_a_1451_, lean_object* v_i_1452_){
_start:
{
lean_object* v___x_1453_; uint8_t v___x_1454_; 
v___x_1453_ = lean_byte_array_size(v_a_1451_);
v___x_1454_ = lean_nat_dec_lt(v_i_1452_, v___x_1453_);
if (v___x_1454_ == 0)
{
lean_object* v___x_1455_; 
lean_dec(v_i_1452_);
v___x_1455_ = lean_box(0);
return v___x_1455_;
}
else
{
uint8_t v___x_1456_; uint8_t v___x_1457_; uint8_t v___x_1458_; 
v___x_1456_ = lean_byte_array_fget(v_a_1451_, v_i_1452_);
v___x_1457_ = 58;
v___x_1458_ = lean_uint8_dec_eq(v___x_1456_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1459_ = lean_unsigned_to_nat(1u);
v___x_1460_ = lean_nat_add(v_i_1452_, v___x_1459_);
lean_dec(v_i_1452_);
v_i_1452_ = v___x_1460_;
goto _start;
}
else
{
lean_object* v___x_1462_; 
v___x_1462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1462_, 0, v_i_1452_);
return v___x_1462_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0___boxed(lean_object* v_a_1463_, lean_object* v_i_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0(v_a_1463_, v_i_1464_);
lean_dec_ref(v_a_1463_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1(size_t v_sz_1466_, size_t v_i_1467_, lean_object* v_bs_1468_){
_start:
{
uint8_t v___x_1469_; 
v___x_1469_ = lean_usize_dec_lt(v_i_1467_, v_sz_1466_);
if (v___x_1469_ == 0)
{
return v_bs_1468_;
}
else
{
lean_object* v_v_1470_; lean_object* v___x_1471_; lean_object* v_bs_x27_1472_; lean_object* v___x_1473_; size_t v___x_1474_; size_t v___x_1475_; lean_object* v___x_1476_; 
v_v_1470_ = lean_array_uget(v_bs_1468_, v_i_1467_);
v___x_1471_ = lean_unsigned_to_nat(0u);
v_bs_x27_1472_ = lean_array_uset(v_bs_1468_, v_i_1467_, v___x_1471_);
v___x_1473_ = lean_string_from_utf8_unchecked(v_v_1470_);
v___x_1474_ = ((size_t)1ULL);
v___x_1475_ = lean_usize_add(v_i_1467_, v___x_1474_);
v___x_1476_ = lean_array_uset(v_bs_x27_1472_, v_i_1467_, v___x_1473_);
v_i_1467_ = v___x_1475_;
v_bs_1468_ = v___x_1476_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1___boxed(lean_object* v_sz_1478_, lean_object* v_i_1479_, lean_object* v_bs_1480_){
_start:
{
size_t v_sz_boxed_1481_; size_t v_i_boxed_1482_; lean_object* v_res_1483_; 
v_sz_boxed_1481_ = lean_unbox_usize(v_sz_1478_);
lean_dec(v_sz_1478_);
v_i_boxed_1482_ = lean_unbox_usize(v_i_1479_);
lean_dec(v_i_1479_);
v_res_1483_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1(v_sz_boxed_1481_, v_i_boxed_1482_, v_bs_1480_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_render(lean_object* v_p_1486_, uint8_t v_hasAuthority_1487_, uint8_t v_hasScheme_1488_){
_start:
{
lean_object* v___y_1490_; lean_object* v___y_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; lean_object* v___y_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v_segments_1520_; uint8_t v_absolute_1521_; lean_object* v___y_1523_; lean_object* v___x_1530_; size_t v_sz_1531_; size_t v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v_result_1535_; 
v_segments_1520_ = lean_ctor_get(v_p_1486_, 0);
lean_inc_ref_n(v_segments_1520_, 2);
v_absolute_1521_ = lean_ctor_get_uint8(v_p_1486_, sizeof(void*)*1);
lean_dec_ref(v_p_1486_);
v___x_1530_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__0));
v_sz_1531_ = lean_array_size(v_segments_1520_);
v___x_1532_ = ((size_t)0ULL);
v___x_1533_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_render_spec__1(v_sz_1531_, v___x_1532_, v_segments_1520_);
v___x_1534_ = lean_array_to_list(v___x_1533_);
v_result_1535_ = l_String_intercalate(v___x_1530_, v___x_1534_);
if (v_absolute_1521_ == 0)
{
v___y_1523_ = v_result_1535_;
goto v___jp_1522_;
}
else
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_string_append(v___x_1530_, v_result_1535_);
lean_dec_ref(v_result_1535_);
v___y_1523_ = v___x_1536_;
goto v___jp_1522_;
}
v___jp_1489_:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; 
v___x_1491_ = ((lean_object*)(l_Std_Http_URI_Path_render___closed__0));
v___x_1492_ = lean_string_append(v___x_1491_, v___y_1490_);
lean_dec_ref(v___y_1490_);
return v___x_1492_;
}
v___jp_1493_:
{
if (v_hasAuthority_1487_ == 0)
{
if (v___y_1496_ == 0)
{
if (v___y_1498_ == 0)
{
if (v_hasScheme_1488_ == 0)
{
if (!lean_is_scalar(v___y_1495_))
{
lean_object* v_val_1499_; lean_object* v___x_1500_; 
v_val_1499_ = lean_ctor_get(v___y_1495_, 0);
lean_inc(v_val_1499_);
lean_dec_ref_known(v___y_1495_, 1);
v___x_1500_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Path_render_spec__0(v_val_1499_, v___y_1494_);
lean_dec(v_val_1499_);
if (!lean_is_scalar(v___x_1500_))
{
lean_dec_ref_known(v___x_1500_, 1);
v___y_1490_ = v___y_1497_;
goto v___jp_1489_;
}
else
{
return v___y_1497_;
}
}
else
{
lean_dec(v___y_1494_);
return v___y_1497_;
}
}
else
{
lean_dec(v___y_1495_);
lean_dec(v___y_1494_);
return v___y_1497_;
}
}
else
{
lean_dec(v___y_1495_);
lean_dec(v___y_1494_);
v___y_1490_ = v___y_1497_;
goto v___jp_1489_;
}
}
else
{
lean_dec(v___y_1495_);
lean_dec(v___y_1494_);
if (v___y_1498_ == 0)
{
return v___y_1497_;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_Std_Http_URI_Path_render___closed__1));
v___x_1502_ = lean_string_append(v___x_1501_, v___y_1497_);
lean_dec_ref(v___y_1497_);
return v___x_1502_;
}
}
}
else
{
lean_dec(v___y_1495_);
if (v___y_1496_ == 0)
{
lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = lean_string_utf8_byte_size(v___y_1497_);
v___x_1504_ = lean_nat_dec_eq(v___x_1503_, v___y_1494_);
lean_dec(v___y_1494_);
if (v___x_1504_ == 0)
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1505_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__0));
v___x_1506_ = lean_string_append(v___x_1505_, v___y_1497_);
lean_dec_ref(v___y_1497_);
return v___x_1506_;
}
else
{
return v___y_1497_;
}
}
else
{
lean_dec(v___y_1494_);
return v___y_1497_;
}
}
}
v___jp_1507_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; uint8_t v___x_1515_; 
v___x_1513_ = lean_unsigned_to_nat(1u);
v___x_1514_ = lean_array_get_size(v___y_1509_);
lean_dec_ref(v___y_1509_);
v___x_1515_ = lean_nat_dec_lt(v___x_1513_, v___x_1514_);
if (v___x_1515_ == 0)
{
v___y_1494_ = v___y_1508_;
v___y_1495_ = v___y_1512_;
v___y_1496_ = v___y_1510_;
v___y_1497_ = v___y_1511_;
v___y_1498_ = v___x_1515_;
goto v___jp_1493_;
}
else
{
if (!lean_is_scalar(v___y_1512_))
{
lean_object* v_val_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; 
v_val_1517_ = lean_ctor_get(v___y_1512_, 0);
v___x_1518_ = lean_byte_array_size(v_val_1517_);
v___x_1519_ = lean_nat_dec_eq(v___x_1518_, v___y_1508_);
v___y_1494_ = v___y_1508_;
v___y_1495_ = v___y_1512_;
v___y_1496_ = v___y_1510_;
v___y_1497_ = v___y_1511_;
v___y_1498_ = v___x_1519_;
goto v___jp_1493_;
}
else
{
uint8_t v___x_1516_; 
v___x_1516_ = 0;
v___y_1494_ = v___y_1508_;
v___y_1495_ = v___y_1512_;
v___y_1496_ = v___y_1510_;
v___y_1497_ = v___y_1511_;
v___y_1498_ = v___x_1516_;
goto v___jp_1493_;
}
}
}
v___jp_1522_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; 
v___x_1524_ = lean_unsigned_to_nat(0u);
v___x_1525_ = lean_array_get_size(v_segments_1520_);
v___x_1526_ = lean_nat_dec_lt(v___x_1524_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_box(0);
v___y_1508_ = v___x_1524_;
v___y_1509_ = v_segments_1520_;
v___y_1510_ = v_absolute_1521_;
v___y_1511_ = v___y_1523_;
v___y_1512_ = v___x_1527_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_array_fget_borrowed(v_segments_1520_, v___x_1524_);
lean_inc(v___x_1528_);
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
v___y_1508_ = v___x_1524_;
v___y_1509_ = v_segments_1520_;
v___y_1510_ = v_absolute_1521_;
v___y_1511_ = v___y_1523_;
v___y_1512_ = v___x_1529_;
goto v___jp_1507_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_render___boxed(lean_object* v_p_1537_, lean_object* v_hasAuthority_1538_, lean_object* v_hasScheme_1539_){
_start:
{
uint8_t v_hasAuthority_boxed_1540_; uint8_t v_hasScheme_boxed_1541_; lean_object* v_res_1542_; 
v_hasAuthority_boxed_1540_ = lean_unbox(v_hasAuthority_1538_);
v_hasScheme_boxed_1541_ = lean_unbox(v_hasScheme_1539_);
v_res_1542_ = l_Std_Http_URI_Path_render(v_p_1537_, v_hasAuthority_boxed_1540_, v_hasScheme_boxed_1541_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_parent(lean_object* v_p_1543_){
_start:
{
lean_object* v_segments_1544_; uint8_t v_absolute_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v_segments_1544_ = lean_ctor_get(v_p_1543_, 0);
v_absolute_1545_ = lean_ctor_get_uint8(v_p_1543_, sizeof(void*)*1);
v___x_1546_ = lean_array_get_size(v_segments_1544_);
v___x_1547_ = lean_unsigned_to_nat(0u);
v___x_1548_ = lean_nat_dec_eq(v___x_1546_, v___x_1547_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1556_; 
lean_inc_ref(v_segments_1544_);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_p_1543_);
if (v_isSharedCheck_1556_ == 0)
{
lean_object* v_unused_1557_; 
v_unused_1557_ = lean_ctor_get(v_p_1543_, 0);
lean_dec(v_unused_1557_);
v___x_1550_ = v_p_1543_;
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
else
{
lean_dec(v_p_1543_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1552_; lean_object* v___x_1554_; 
v___x_1552_ = lean_array_pop(v_segments_1544_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v___x_1552_);
v___x_1554_ = v___x_1550_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
lean_ctor_set_uint8(v_reuseFailAlloc_1555_, sizeof(void*)*1, v_absolute_1545_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
else
{
return v_p_1543_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_join(lean_object* v_p1_1558_, lean_object* v_p2_1559_){
_start:
{
uint8_t v_absolute_1560_; 
v_absolute_1560_ = lean_ctor_get_uint8(v_p2_1559_, sizeof(void*)*1);
if (v_absolute_1560_ == 0)
{
lean_object* v_segments_1561_; lean_object* v_segments_1562_; uint8_t v_absolute_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1571_; 
v_segments_1561_ = lean_ctor_get(v_p2_1559_, 0);
v_segments_1562_ = lean_ctor_get(v_p1_1558_, 0);
v_absolute_1563_ = lean_ctor_get_uint8(v_p1_1558_, sizeof(void*)*1);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_p1_1558_);
if (v_isSharedCheck_1571_ == 0)
{
v___x_1565_ = v_p1_1558_;
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_segments_1562_);
lean_dec(v_p1_1558_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v___x_1567_; lean_object* v___x_1569_; 
v___x_1567_ = l_Array_append___redArg(v_segments_1562_, v_segments_1561_);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 0, v___x_1567_);
v___x_1569_ = v___x_1565_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1567_);
lean_ctor_set_uint8(v_reuseFailAlloc_1570_, sizeof(void*)*1, v_absolute_1563_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
else
{
lean_dec_ref(v_p1_1558_);
lean_inc_ref(v_p2_1559_);
return v_p2_1559_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_join___boxed(lean_object* v_p1_1572_, lean_object* v_p2_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l_Std_Http_URI_Path_join(v_p1_1572_, v_p2_1573_);
lean_dec_ref(v_p2_1573_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_append(lean_object* v_p_1575_, lean_object* v_segment_1576_){
_start:
{
lean_object* v_segments_1577_; uint8_t v_absolute_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1587_; 
v_segments_1577_ = lean_ctor_get(v_p_1575_, 0);
v_absolute_1578_ = lean_ctor_get_uint8(v_p_1575_, sizeof(void*)*1);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_p_1575_);
if (v_isSharedCheck_1587_ == 0)
{
v___x_1580_ = v_p_1575_;
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_segments_1577_);
lean_dec(v_p_1575_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1585_; 
v___x_1582_ = l_Std_Http_URI_EncodedSegment_encode(v_segment_1576_);
v___x_1583_ = lean_array_push(v_segments_1577_, v___x_1582_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 0, v___x_1583_);
v___x_1585_ = v___x_1580_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1583_);
lean_ctor_set_uint8(v_reuseFailAlloc_1586_, sizeof(void*)*1, v_absolute_1578_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
return v___x_1585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_appendEncoded(lean_object* v_p_1588_, lean_object* v_segment_1589_){
_start:
{
lean_object* v_segments_1590_; uint8_t v_absolute_1591_; lean_object* v___x_1593_; uint8_t v_isShared_1594_; uint8_t v_isSharedCheck_1599_; 
v_segments_1590_ = lean_ctor_get(v_p_1588_, 0);
v_absolute_1591_ = lean_ctor_get_uint8(v_p_1588_, sizeof(void*)*1);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_p_1588_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1593_ = v_p_1588_;
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
else
{
lean_inc(v_segments_1590_);
lean_dec(v_p_1588_);
v___x_1593_ = lean_box(0);
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
v_resetjp_1592_:
{
lean_object* v___x_1595_; lean_object* v___x_1597_; 
v___x_1595_ = lean_array_push(v_segments_1590_, v_segment_1589_);
if (v_isShared_1594_ == 0)
{
lean_ctor_set(v___x_1593_, 0, v___x_1595_);
v___x_1597_ = v___x_1593_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
lean_ctor_set_uint8(v_reuseFailAlloc_1598_, sizeof(void*)*1, v_absolute_1591_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
static lean_object* _init_l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___x_1601_ = l_Std_Http_URI_EncodedSegment_encode(v___x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(lean_object* v_tail_1602_, lean_object* v_output_1603_){
_start:
{
uint8_t v___x_1604_; 
v___x_1604_ = l_List_isEmpty___redArg(v_tail_1602_);
if (v___x_1604_ == 0)
{
return v_output_1603_;
}
else
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_obj_once(&l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0, &l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0_once, _init_l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___closed__0);
v___x_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
lean_ctor_set(v___x_1606_, 1, v_output_1603_);
return v___x_1606_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0___boxed(lean_object* v_tail_1607_, lean_object* v_output_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(v_tail_1607_, v_output_1608_);
lean_dec(v_tail_1607_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop(lean_object* v_input_1611_, lean_object* v_output_1612_){
_start:
{
if (!lean_is_scalar(v_input_1611_))
{
lean_object* v_head_1614_; lean_object* v_tail_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1635_; 
v_head_1614_ = lean_ctor_get(v_input_1611_, 0);
v_tail_1615_ = lean_ctor_get(v_input_1611_, 1);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_input_1611_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1617_ = v_input_1611_;
v_isShared_1618_ = v_isSharedCheck_1635_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_tail_1615_);
lean_inc(v_head_1614_);
lean_dec(v_input_1611_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1635_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; 
lean_inc(v_head_1614_);
v___x_1619_ = lean_string_from_utf8_unchecked(v_head_1614_);
v___x_1620_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Std_Http_URI_endsInNumber_spec__3___redArg___closed__0));
v___x_1621_ = lean_string_dec_eq(v___x_1619_, v___x_1620_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; uint8_t v___x_1623_; 
v___x_1622_ = ((lean_object*)(l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___closed__0));
v___x_1623_ = lean_string_dec_eq(v___x_1619_, v___x_1622_);
lean_dec_ref(v___x_1619_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1625_; 
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 1, v_output_1612_);
v___x_1625_ = v___x_1617_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_head_1614_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_output_1612_);
v___x_1625_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
v_input_1611_ = v_tail_1615_;
v_output_1612_ = v___x_1625_;
goto _start;
}
}
else
{
lean_del_object(v___x_1617_);
lean_dec(v_head_1614_);
if (!lean_is_scalar(v_output_1612_))
{
lean_object* v_tail_1630_; lean_object* v___x_1631_; 
v_tail_1630_ = lean_ctor_get(v_output_1612_, 1);
lean_inc(v_tail_1630_);
lean_dec_ref_known(v_output_1612_, 2);
v___x_1631_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(v_tail_1615_, v_tail_1630_);
v_input_1611_ = v_tail_1615_;
v_output_1612_ = v___x_1631_;
goto _start;
}
else
{
lean_object* v___x_1628_; 
v___x_1628_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(v_tail_1615_, v_output_1612_);
v_input_1611_ = v_tail_1615_;
v_output_1612_ = v___x_1628_;
goto _start;
}
}
}
else
{
lean_object* v___x_1633_; 
lean_dec_ref(v___x_1619_);
lean_del_object(v___x_1617_);
lean_dec(v_head_1614_);
v___x_1633_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop___lam__0(v_tail_1615_, v_output_1612_);
v_input_1611_ = v_tail_1615_;
v_output_1612_ = v___x_1633_;
goto _start;
}
}
}
else
{
lean_object* v___x_1613_; 
v___x_1613_ = l_List_reverse___redArg(v_output_1612_);
return v___x_1613_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_normalize(lean_object* v_p_1636_){
_start:
{
lean_object* v_segments_1637_; uint8_t v_absolute_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1649_; 
v_segments_1637_ = lean_ctor_get(v_p_1636_, 0);
v_absolute_1638_ = lean_ctor_get_uint8(v_p_1636_, sizeof(void*)*1);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_p_1636_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1640_ = v_p_1636_;
v_isShared_1641_ = v_isSharedCheck_1649_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_segments_1637_);
lean_dec(v_p_1636_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1649_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1647_; 
v___x_1642_ = lean_array_to_list(v_segments_1637_);
v___x_1643_ = lean_box(0);
v___x_1644_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Path_normalize_loop(v___x_1642_, v___x_1643_);
v___x_1645_ = lean_array_mk(v___x_1644_);
if (v_isShared_1641_ == 0)
{
lean_ctor_set(v___x_1640_, 0, v___x_1645_);
v___x_1647_ = v___x_1640_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1645_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*1, v_absolute_1638_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0(size_t v_sz_1650_, size_t v_i_1651_, lean_object* v_bs_1652_){
_start:
{
uint8_t v___x_1653_; 
v___x_1653_ = lean_usize_dec_lt(v_i_1651_, v_sz_1650_);
if (v___x_1653_ == 0)
{
return v_bs_1652_;
}
else
{
lean_object* v_v_1654_; lean_object* v___x_1655_; lean_object* v_bs_x27_1656_; lean_object* v___y_1658_; lean_object* v___x_1663_; 
v_v_1654_ = lean_array_uget(v_bs_1652_, v_i_1651_);
v___x_1655_ = lean_unsigned_to_nat(0u);
v_bs_x27_1656_ = lean_array_uset(v_bs_1652_, v_i_1651_, v___x_1655_);
v___x_1663_ = l_Std_Http_URI_EncodedSegment_decode(v_v_1654_);
if (!lean_is_scalar(v___x_1663_))
{
lean_object* v_val_1665_; 
lean_dec(v_v_1654_);
v_val_1665_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v___x_1663_, 1);
v___y_1658_ = v_val_1665_;
goto v___jp_1657_;
}
else
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_string_from_utf8_unchecked(v_v_1654_);
v___y_1658_ = v___x_1664_;
goto v___jp_1657_;
}
v___jp_1657_:
{
size_t v___x_1659_; size_t v___x_1660_; lean_object* v___x_1661_; 
v___x_1659_ = ((size_t)1ULL);
v___x_1660_ = lean_usize_add(v_i_1651_, v___x_1659_);
v___x_1661_ = lean_array_uset(v_bs_x27_1656_, v_i_1651_, v___y_1658_);
v_i_1651_ = v___x_1660_;
v_bs_1652_ = v___x_1661_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0___boxed(lean_object* v_sz_1666_, lean_object* v_i_1667_, lean_object* v_bs_1668_){
_start:
{
size_t v_sz_boxed_1669_; size_t v_i_boxed_1670_; lean_object* v_res_1671_; 
v_sz_boxed_1669_ = lean_unbox_usize(v_sz_1666_);
lean_dec(v_sz_1666_);
v_i_boxed_1670_ = lean_unbox_usize(v_i_1667_);
lean_dec(v_i_1667_);
v_res_1671_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0(v_sz_boxed_1669_, v_i_boxed_1670_, v_bs_1668_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Path_toDecodedSegments(lean_object* v_p_1672_){
_start:
{
lean_object* v_segments_1673_; size_t v_sz_1674_; size_t v___x_1675_; lean_object* v___x_1676_; 
v_segments_1673_ = lean_ctor_get(v_p_1672_, 0);
lean_inc_ref(v_segments_1673_);
lean_dec_ref(v_p_1672_);
v_sz_1674_ = lean_array_size(v_segments_1673_);
v___x_1675_ = ((size_t)0ULL);
v___x_1676_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Path_toDecodedSegments_spec__0(v_sz_1674_, v___x_1675_, v_segments_1673_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1___redArg(lean_object* v_xs_1685_){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = ((lean_object*)(l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__3));
v___x_1687_ = l_Array_repr___redArg(v___x_1686_, v_xs_1685_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1(lean_object* v_xs_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1690_ = ((lean_object*)(l_Std_Http_URI_instReprQuery___aux__1___redArg___closed__3));
v___x_1691_ = l_Array_repr___redArg(v___x_1690_, v_xs_1688_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___aux__1___boxed(lean_object* v_xs_1692_, lean_object* v_x_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Std_Http_URI_instReprQuery___aux__1(v_xs_1692_, v_x_1693_);
lean_dec(v_x_1693_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2_spec__3(lean_object* v_x_1695_, lean_object* v_x_1696_, lean_object* v_x_1697_){
_start:
{
if (!lean_is_scalar(v_x_1697_))
{
lean_object* v_head_1698_; lean_object* v_tail_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1708_; 
v_head_1698_ = lean_ctor_get(v_x_1697_, 0);
v_tail_1699_ = lean_ctor_get(v_x_1697_, 1);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_x_1697_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1701_ = v_x_1697_;
v_isShared_1702_ = v_isSharedCheck_1708_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_tail_1699_);
lean_inc(v_head_1698_);
lean_dec(v_x_1697_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1708_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1704_; 
lean_inc(v_x_1695_);
if (v_isShared_1702_ == 0)
{
lean_ctor_set_tag(v___x_1701_, 5);
lean_ctor_set(v___x_1701_, 1, v_x_1695_);
lean_ctor_set(v___x_1701_, 0, v_x_1696_);
v___x_1704_ = v___x_1701_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_x_1696_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v_x_1695_);
v___x_1704_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1704_);
lean_ctor_set(v___x_1705_, 1, v_head_1698_);
v_x_1696_ = v___x_1705_;
v_x_1697_ = v_tail_1699_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1695_);
return v_x_1696_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2(lean_object* v_x_1709_, lean_object* v_x_1710_){
_start:
{
if (!lean_is_scalar(v_x_1709_))
{
lean_object* v_tail_1712_; 
v_tail_1712_ = lean_ctor_get(v_x_1709_, 1);
if (!lean_is_scalar(v_tail_1712_))
{
lean_object* v_head_1714_; lean_object* v___x_1715_; 
lean_inc_ref(v_tail_1712_);
v_head_1714_ = lean_ctor_get(v_x_1709_, 0);
lean_inc(v_head_1714_);
lean_dec_ref_known(v_x_1709_, 2);
v___x_1715_ = l_List_foldl___at___00Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2_spec__3(v_x_1710_, v_head_1714_, v_tail_1712_);
return v___x_1715_;
}
else
{
lean_object* v_head_1713_; 
lean_dec(v_x_1710_);
v_head_1713_ = lean_ctor_get(v_x_1709_, 0);
lean_inc(v_head_1713_);
lean_dec_ref_known(v_x_1709_, 2);
return v_head_1713_;
}
}
else
{
lean_object* v___x_1711_; 
lean_dec(v_x_1710_);
v___x_1711_ = lean_box(0);
return v___x_1711_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1(lean_object* v_x_1716_, lean_object* v_x_1717_){
_start:
{
if (!lean_is_scalar(v_x_1716_))
{
lean_object* v_val_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1731_; 
v_val_1719_ = lean_ctor_get(v_x_1716_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v_x_1716_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1721_ = v_x_1716_;
v_isShared_1722_ = v_isSharedCheck_1731_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_val_1719_);
lean_dec(v_x_1716_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1731_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1723_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_1724_ = lean_string_from_utf8_unchecked(v_val_1719_);
v___x_1725_ = l_String_quote(v___x_1724_);
if (v_isShared_1722_ == 0)
{
lean_ctor_set_tag(v___x_1721_, 3);
lean_ctor_set(v___x_1721_, 0, v___x_1725_);
v___x_1727_ = v___x_1721_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1723_);
lean_ctor_set(v___x_1728_, 1, v___x_1727_);
v___x_1729_ = l_Repr_addAppParen(v___x_1728_, v_x_1717_);
return v___x_1729_;
}
}
}
else
{
lean_object* v___x_1718_; 
v___x_1718_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1(v_x_1732_, v_x_1733_);
lean_dec(v_x_1733_);
return v_res_1734_;
}
}
static lean_object* _init_l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1737_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__0));
v___x_1738_ = lean_string_length(v___x_1737_);
return v___x_1738_;
}
}
static lean_object* _init_l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = lean_obj_once(&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2, &l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2_once, _init_l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__2);
v___x_1740_ = lean_nat_to_int(v___x_1739_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(lean_object* v_x_1745_){
_start:
{
lean_object* v_fst_1746_; lean_object* v_snd_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1772_; 
v_fst_1746_ = lean_ctor_get(v_x_1745_, 0);
v_snd_1747_ = lean_ctor_get(v_x_1745_, 1);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_x_1745_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1749_ = v_x_1745_;
v_isShared_1750_ = v_isSharedCheck_1772_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_snd_1747_);
lean_inc(v_fst_1746_);
lean_dec(v_x_1745_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1772_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1756_; 
v___x_1751_ = lean_string_from_utf8_unchecked(v_fst_1746_);
v___x_1752_ = l_String_quote(v___x_1751_);
v___x_1753_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1752_);
v___x_1754_ = lean_box(0);
if (v_isShared_1750_ == 0)
{
lean_ctor_set_tag(v___x_1749_, 1);
lean_ctor_set(v___x_1749_, 1, v___x_1754_);
lean_ctor_set(v___x_1749_, 0, v___x_1753_);
v___x_1756_ = v___x_1749_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v___x_1754_);
v___x_1756_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; 
v___x_1757_ = lean_unsigned_to_nat(0u);
v___x_1758_ = l_Option_repr___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__1(v_snd_1747_, v___x_1757_);
v___x_1759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1758_);
lean_ctor_set(v___x_1759_, 1, v___x_1756_);
v___x_1760_ = l_List_reverse___redArg(v___x_1759_);
v___x_1761_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1));
v___x_1762_ = l_Std_Format_joinSep___at___00Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0_spec__2(v___x_1760_, v___x_1761_);
v___x_1763_ = lean_obj_once(&l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3, &l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3_once, _init_l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__3);
v___x_1764_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__4));
v___x_1765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
lean_ctor_set(v___x_1765_, 1, v___x_1762_);
v___x_1766_ = ((lean_object*)(l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg___closed__5));
v___x_1767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1765_);
lean_ctor_set(v___x_1767_, 1, v___x_1766_);
v___x_1768_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1763_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v___x_1769_ = 0;
v___x_1770_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1770_, 0, v___x_1768_);
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*1, v___x_1769_);
return v___x_1770_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4_spec__6(lean_object* v_x_1773_, lean_object* v_x_1774_, lean_object* v_x_1775_){
_start:
{
if (!lean_is_scalar(v_x_1775_))
{
lean_object* v_head_1776_; lean_object* v_tail_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1787_; 
v_head_1776_ = lean_ctor_get(v_x_1775_, 0);
v_tail_1777_ = lean_ctor_get(v_x_1775_, 1);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_x_1775_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1779_ = v_x_1775_;
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_tail_1777_);
lean_inc(v_head_1776_);
lean_dec(v_x_1775_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1782_; 
lean_inc(v_x_1773_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set_tag(v___x_1779_, 5);
lean_ctor_set(v___x_1779_, 1, v_x_1773_);
lean_ctor_set(v___x_1779_, 0, v_x_1774_);
v___x_1782_ = v___x_1779_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_x_1774_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_x_1773_);
v___x_1782_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1783_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(v_head_1776_);
v___x_1784_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1782_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
v_x_1774_ = v___x_1784_;
v_x_1775_ = v_tail_1777_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1773_);
return v_x_1774_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4(lean_object* v_x_1788_, lean_object* v_x_1789_, lean_object* v_x_1790_){
_start:
{
if (!lean_is_scalar(v_x_1790_))
{
lean_object* v_head_1791_; lean_object* v_tail_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1802_; 
v_head_1791_ = lean_ctor_get(v_x_1790_, 0);
v_tail_1792_ = lean_ctor_get(v_x_1790_, 1);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_x_1790_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1794_ = v_x_1790_;
v_isShared_1795_ = v_isSharedCheck_1802_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_tail_1792_);
lean_inc(v_head_1791_);
lean_dec(v_x_1790_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1802_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v___x_1797_; 
lean_inc(v_x_1788_);
if (v_isShared_1795_ == 0)
{
lean_ctor_set_tag(v___x_1794_, 5);
lean_ctor_set(v___x_1794_, 1, v_x_1788_);
lean_ctor_set(v___x_1794_, 0, v_x_1789_);
v___x_1797_ = v___x_1794_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_x_1789_);
lean_ctor_set(v_reuseFailAlloc_1801_, 1, v_x_1788_);
v___x_1797_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1798_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(v_head_1791_);
v___x_1799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1797_);
lean_ctor_set(v___x_1799_, 1, v___x_1798_);
v___x_1800_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4_spec__6(v_x_1788_, v___x_1799_, v_tail_1792_);
return v___x_1800_;
}
}
}
else
{
lean_dec(v_x_1788_);
return v_x_1789_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1(lean_object* v_x_1803_, lean_object* v_x_1804_){
_start:
{
if (!lean_is_scalar(v_x_1803_))
{
lean_object* v_tail_1806_; 
v_tail_1806_ = lean_ctor_get(v_x_1803_, 1);
if (!lean_is_scalar(v_tail_1806_))
{
lean_object* v_head_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
lean_inc_ref(v_tail_1806_);
v_head_1809_ = lean_ctor_get(v_x_1803_, 0);
lean_inc(v_head_1809_);
lean_dec_ref_known(v_x_1803_, 2);
v___x_1810_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(v_head_1809_);
v___x_1811_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1_spec__4(v_x_1804_, v___x_1810_, v_tail_1806_);
return v___x_1811_;
}
else
{
lean_object* v_head_1807_; lean_object* v___x_1808_; 
lean_dec(v_x_1804_);
v_head_1807_ = lean_ctor_get(v_x_1803_, 0);
lean_inc(v_head_1807_);
lean_dec_ref_known(v_x_1803_, 2);
v___x_1808_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(v_head_1807_);
return v___x_1808_;
}
}
else
{
lean_object* v___x_1805_; 
lean_dec(v_x_1804_);
v___x_1805_ = lean_box(0);
return v___x_1805_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Std_Http_URI_instReprQuery_spec__0(lean_object* v_xs_1812_){
_start:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1813_ = lean_array_get_size(v_xs_1812_);
v___x_1814_ = lean_unsigned_to_nat(0u);
v___x_1815_ = lean_nat_dec_eq(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1816_ = lean_array_to_list(v_xs_1812_);
v___x_1817_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__1));
v___x_1818_ = l_Std_Format_joinSep___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__1(v___x_1816_, v___x_1817_);
v___x_1819_ = lean_obj_once(&l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3, &l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3_once, _init_l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__3);
v___x_1820_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__4));
v___x_1821_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1820_);
lean_ctor_set(v___x_1821_, 1, v___x_1818_);
v___x_1822_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__5));
v___x_1823_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1821_);
lean_ctor_set(v___x_1823_, 1, v___x_1822_);
v___x_1824_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1819_);
lean_ctor_set(v___x_1824_, 1, v___x_1823_);
v___x_1825_ = l_Std_Format_fill(v___x_1824_);
return v___x_1825_;
}
else
{
lean_object* v___x_1826_; 
lean_dec_ref(v_xs_1812_);
v___x_1826_ = ((lean_object*)(l_Array_repr___at___00Std_Http_URI_instReprPath_repr_spec__0___closed__7));
return v___x_1826_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___lam__0(lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Array_repr___at___00Std_Http_URI_instReprQuery_spec__0(v___y_1827_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprQuery___lam__0___boxed(lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Std_Http_URI_instReprQuery___lam__0(v___y_1830_, v___y_1831_);
lean_dec(v___y_1831_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0(lean_object* v_x_1835_, lean_object* v_x_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___redArg(v_x_1835_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0___boxed(lean_object* v_x_1838_, lean_object* v_x_1839_){
_start:
{
lean_object* v_res_1840_; 
v_res_1840_ = l_Prod_repr___at___00Array_repr___at___00Std_Http_URI_instReprQuery_spec__0_spec__0(v_x_1838_, v_x_1839_);
lean_dec(v_x_1839_);
return v_res_1840_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___aux__1___lam__0(lean_object* v___f_1845_, lean_object* v_x_1846_, lean_object* v_x_1847_){
_start:
{
lean_object* v_fst_1848_; lean_object* v_snd_1849_; lean_object* v_fst_1850_; lean_object* v_snd_1851_; uint8_t v___x_1852_; 
v_fst_1848_ = lean_ctor_get(v_x_1846_, 0);
lean_inc(v_fst_1848_);
v_snd_1849_ = lean_ctor_get(v_x_1846_, 1);
lean_inc(v_snd_1849_);
lean_dec_ref(v_x_1846_);
v_fst_1850_ = lean_ctor_get(v_x_1847_, 0);
lean_inc(v_fst_1850_);
v_snd_1851_ = lean_ctor_get(v_x_1847_, 1);
lean_inc(v_snd_1851_);
lean_dec_ref(v_x_1847_);
v___x_1852_ = lean_sarray_dec_eq(v_fst_1848_, v_fst_1850_);
lean_dec(v_fst_1850_);
lean_dec(v_fst_1848_);
if (v___x_1852_ == 0)
{
lean_dec(v_snd_1851_);
lean_dec(v_snd_1849_);
lean_dec_ref(v___f_1845_);
return v___x_1852_;
}
else
{
uint8_t v___x_1853_; 
v___x_1853_ = l_instBEqOption_beq___redArg(v___f_1845_, v_snd_1849_, v_snd_1851_);
return v___x_1853_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___aux__1___lam__0___boxed(lean_object* v___f_1854_, lean_object* v_x_1855_, lean_object* v_x_1856_){
_start:
{
uint8_t v_res_1857_; lean_object* v_r_1858_; 
v_res_1857_ = l_Std_Http_URI_instBEqQuery___aux__1___lam__0(v___f_1854_, v_x_1855_, v_x_1856_);
v_r_1858_ = lean_box(v_res_1857_);
return v_r_1858_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___aux__1(lean_object* v_xs_1862_, lean_object* v_ys_1863_){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1864_ = lean_array_get_size(v_xs_1862_);
v___x_1865_ = lean_array_get_size(v_ys_1863_);
v___x_1866_ = lean_nat_dec_eq(v___x_1864_, v___x_1865_);
if (v___x_1866_ == 0)
{
return v___x_1866_;
}
else
{
lean_object* v___f_1867_; uint8_t v___x_1868_; 
v___f_1867_ = ((lean_object*)(l_Std_Http_URI_instBEqQuery___aux__1___closed__1));
v___x_1868_ = l_Array_isEqvAux___redArg(v_xs_1862_, v_ys_1863_, v___f_1867_, v___x_1864_);
return v___x_1868_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___aux__1___boxed(lean_object* v_xs_1869_, lean_object* v_ys_1870_){
_start:
{
uint8_t v_res_1871_; lean_object* v_r_1872_; 
v_res_1871_ = l_Std_Http_URI_instBEqQuery___aux__1(v_xs_1869_, v_ys_1870_);
lean_dec_ref(v_ys_1870_);
lean_dec_ref(v_xs_1869_);
v_r_1872_ = lean_box(v_res_1871_);
return v_r_1872_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0(lean_object* v_x_1873_, lean_object* v_x_1874_){
_start:
{
if (!lean_is_scalar(v_x_1873_))
{
if (!lean_is_scalar(v_x_1874_))
{
lean_object* v_val_1878_; lean_object* v_val_1879_; uint8_t v___x_1880_; 
v_val_1878_ = lean_ctor_get(v_x_1873_, 0);
v_val_1879_ = lean_ctor_get(v_x_1874_, 0);
v___x_1880_ = lean_sarray_dec_eq(v_val_1878_, v_val_1879_);
return v___x_1880_;
}
else
{
uint8_t v___x_1877_; 
v___x_1877_ = 0;
return v___x_1877_;
}
}
else
{
if (!lean_is_scalar(v_x_1874_))
{
uint8_t v___x_1876_; 
v___x_1876_ = 0;
return v___x_1876_;
}
else
{
uint8_t v___x_1875_; 
v___x_1875_ = 1;
return v___x_1875_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0___boxed(lean_object* v_x_1881_, lean_object* v_x_1882_){
_start:
{
uint8_t v_res_1883_; lean_object* v_r_1884_; 
v_res_1883_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0(v_x_1881_, v_x_1882_);
lean_dec(v_x_1882_);
lean_dec(v_x_1881_);
v_r_1884_ = lean_box(v_res_1883_);
return v_r_1884_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(lean_object* v_xs_1885_, lean_object* v_ys_1886_, lean_object* v_x_1887_){
_start:
{
lean_object* v_zero_1888_; uint8_t v_isZero_1889_; 
v_zero_1888_ = lean_unsigned_to_nat(0u);
v_isZero_1889_ = lean_nat_dec_eq(v_x_1887_, v_zero_1888_);
if (v_isZero_1889_ == 1)
{
lean_dec(v_x_1887_);
return v_isZero_1889_;
}
else
{
lean_object* v_one_1890_; lean_object* v_n_1891_; lean_object* v___x_1892_; lean_object* v_fst_1893_; lean_object* v_snd_1894_; lean_object* v___x_1895_; lean_object* v_fst_1896_; lean_object* v_snd_1897_; uint8_t v___x_1898_; 
v_one_1890_ = lean_unsigned_to_nat(1u);
v_n_1891_ = lean_nat_sub(v_x_1887_, v_one_1890_);
lean_dec(v_x_1887_);
v___x_1892_ = lean_array_fget_borrowed(v_xs_1885_, v_n_1891_);
v_fst_1893_ = lean_ctor_get(v___x_1892_, 0);
v_snd_1894_ = lean_ctor_get(v___x_1892_, 1);
v___x_1895_ = lean_array_fget_borrowed(v_ys_1886_, v_n_1891_);
v_fst_1896_ = lean_ctor_get(v___x_1895_, 0);
v_snd_1897_ = lean_ctor_get(v___x_1895_, 1);
v___x_1898_ = lean_sarray_dec_eq(v_fst_1893_, v_fst_1896_);
if (v___x_1898_ == 0)
{
lean_dec(v_n_1891_);
return v___x_1898_;
}
else
{
uint8_t v___x_1899_; 
v___x_1899_ = l_instBEqOption_beq___at___00Std_Http_URI_instBEqQuery_spec__0(v_snd_1894_, v_snd_1897_);
if (v___x_1899_ == 0)
{
lean_dec(v_n_1891_);
return v___x_1899_;
}
else
{
v_x_1887_ = v_n_1891_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg___boxed(lean_object* v_xs_1901_, lean_object* v_ys_1902_, lean_object* v_x_1903_){
_start:
{
uint8_t v_res_1904_; lean_object* v_r_1905_; 
v_res_1904_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(v_xs_1901_, v_ys_1902_, v_x_1903_);
lean_dec_ref(v_ys_1902_);
lean_dec_ref(v_xs_1901_);
v_r_1905_ = lean_box(v_res_1904_);
return v_r_1905_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqQuery___lam__0(lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1908_ = lean_array_get_size(v___y_1906_);
v___x_1909_ = lean_array_get_size(v___y_1907_);
v___x_1910_ = lean_nat_dec_eq(v___x_1908_, v___x_1909_);
if (v___x_1910_ == 0)
{
return v___x_1910_;
}
else
{
uint8_t v___x_1911_; 
v___x_1911_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(v___y_1906_, v___y_1907_, v___x_1908_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqQuery___lam__0___boxed(lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
uint8_t v_res_1914_; lean_object* v_r_1915_; 
v_res_1914_ = l_Std_Http_URI_instBEqQuery___lam__0(v___y_1912_, v___y_1913_);
lean_dec_ref(v___y_1913_);
lean_dec_ref(v___y_1912_);
v_r_1915_ = lean_box(v_res_1914_);
return v_r_1915_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1(lean_object* v_xs_1918_, lean_object* v_ys_1919_, lean_object* v_hsz_1920_, lean_object* v_x_1921_, lean_object* v_x_1922_){
_start:
{
uint8_t v___x_1923_; 
v___x_1923_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(v_xs_1918_, v_ys_1919_, v_x_1921_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___boxed(lean_object* v_xs_1924_, lean_object* v_ys_1925_, lean_object* v_hsz_1926_, lean_object* v_x_1927_, lean_object* v_x_1928_){
_start:
{
uint8_t v_res_1929_; lean_object* v_r_1930_; 
v_res_1929_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1(v_xs_1924_, v_ys_1925_, v_hsz_1926_, v_x_1927_, v_x_1928_);
lean_dec_ref(v_ys_1925_);
lean_dec_ref(v_xs_1924_);
v_r_1930_ = lean_box(v_res_1929_);
return v_r_1930_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(lean_object* v_a_1931_, lean_object* v_x_1932_){
_start:
{
if (!lean_is_scalar(v_x_1932_))
{
lean_object* v_key_1934_; lean_object* v_tail_1935_; uint8_t v___x_1936_; 
v_key_1934_ = lean_ctor_get(v_x_1932_, 0);
v_tail_1935_ = lean_ctor_get(v_x_1932_, 2);
v___x_1936_ = lean_sarray_dec_eq(v_key_1934_, v_a_1931_);
if (v___x_1936_ == 0)
{
v_x_1932_ = v_tail_1935_;
goto _start;
}
else
{
return v___x_1936_;
}
}
else
{
uint8_t v___x_1933_; 
v___x_1933_ = 0;
return v___x_1933_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg___boxed(lean_object* v_a_1938_, lean_object* v_x_1939_){
_start:
{
uint8_t v_res_1940_; lean_object* v_r_1941_; 
v_res_1940_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(v_a_1938_, v_x_1939_);
lean_dec(v_x_1939_);
lean_dec_ref(v_a_1938_);
v_r_1941_ = lean_box(v_res_1940_);
return v_r_1941_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg(lean_object* v_m_1942_, lean_object* v_a_1943_){
_start:
{
lean_object* v_buckets_1944_; lean_object* v___x_1945_; uint64_t v___x_1946_; uint64_t v___x_1947_; uint64_t v___x_1948_; uint64_t v_fold_1949_; uint64_t v___x_1950_; uint64_t v___x_1951_; uint64_t v___x_1952_; size_t v___x_1953_; size_t v___x_1954_; size_t v___x_1955_; size_t v___x_1956_; size_t v___x_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v_buckets_1944_ = lean_ctor_get(v_m_1942_, 1);
v___x_1945_ = lean_array_get_size(v_buckets_1944_);
v___x_1946_ = lean_byte_array_hash(v_a_1943_);
v___x_1947_ = 32ULL;
v___x_1948_ = lean_uint64_shift_right(v___x_1946_, v___x_1947_);
v_fold_1949_ = lean_uint64_xor(v___x_1946_, v___x_1948_);
v___x_1950_ = 16ULL;
v___x_1951_ = lean_uint64_shift_right(v_fold_1949_, v___x_1950_);
v___x_1952_ = lean_uint64_xor(v_fold_1949_, v___x_1951_);
v___x_1953_ = lean_uint64_to_usize(v___x_1952_);
v___x_1954_ = lean_usize_of_nat(v___x_1945_);
v___x_1955_ = ((size_t)1ULL);
v___x_1956_ = lean_usize_sub(v___x_1954_, v___x_1955_);
v___x_1957_ = lean_usize_land(v___x_1953_, v___x_1956_);
v___x_1958_ = lean_array_uget_borrowed(v_buckets_1944_, v___x_1957_);
v___x_1959_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(v_a_1943_, v___x_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg___boxed(lean_object* v_m_1960_, lean_object* v_a_1961_){
_start:
{
uint8_t v_res_1962_; lean_object* v_r_1963_; 
v_res_1962_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg(v_m_1960_, v_a_1961_);
lean_dec_ref(v_a_1961_);
lean_dec_ref(v_m_1960_);
v_r_1963_ = lean_box(v_res_1962_);
return v_r_1963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_1964_, lean_object* v_x_1965_){
_start:
{
if (!lean_is_scalar(v_x_1965_))
{
lean_object* v_key_1966_; lean_object* v_value_1967_; lean_object* v_tail_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1991_; 
v_key_1966_ = lean_ctor_get(v_x_1965_, 0);
v_value_1967_ = lean_ctor_get(v_x_1965_, 1);
v_tail_1968_ = lean_ctor_get(v_x_1965_, 2);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_x_1965_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1970_ = v_x_1965_;
v_isShared_1971_ = v_isSharedCheck_1991_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_tail_1968_);
lean_inc(v_value_1967_);
lean_inc(v_key_1966_);
lean_dec(v_x_1965_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1991_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1972_; uint64_t v___x_1973_; uint64_t v___x_1974_; uint64_t v___x_1975_; uint64_t v_fold_1976_; uint64_t v___x_1977_; uint64_t v___x_1978_; uint64_t v___x_1979_; size_t v___x_1980_; size_t v___x_1981_; size_t v___x_1982_; size_t v___x_1983_; size_t v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1987_; 
v___x_1972_ = lean_array_get_size(v_x_1964_);
v___x_1973_ = lean_byte_array_hash(v_key_1966_);
v___x_1974_ = 32ULL;
v___x_1975_ = lean_uint64_shift_right(v___x_1973_, v___x_1974_);
v_fold_1976_ = lean_uint64_xor(v___x_1973_, v___x_1975_);
v___x_1977_ = 16ULL;
v___x_1978_ = lean_uint64_shift_right(v_fold_1976_, v___x_1977_);
v___x_1979_ = lean_uint64_xor(v_fold_1976_, v___x_1978_);
v___x_1980_ = lean_uint64_to_usize(v___x_1979_);
v___x_1981_ = lean_usize_of_nat(v___x_1972_);
v___x_1982_ = ((size_t)1ULL);
v___x_1983_ = lean_usize_sub(v___x_1981_, v___x_1982_);
v___x_1984_ = lean_usize_land(v___x_1980_, v___x_1983_);
v___x_1985_ = lean_array_uget_borrowed(v_x_1964_, v___x_1984_);
lean_inc(v___x_1985_);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 2, v___x_1985_);
v___x_1987_ = v___x_1970_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v_key_1966_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v_value_1967_);
lean_ctor_set(v_reuseFailAlloc_1990_, 2, v___x_1985_);
v___x_1987_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
lean_object* v___x_1988_; 
v___x_1988_ = lean_array_uset(v_x_1964_, v___x_1984_, v___x_1987_);
v_x_1964_ = v___x_1988_;
v_x_1965_ = v_tail_1968_;
goto _start;
}
}
}
else
{
return v_x_1964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3___redArg(lean_object* v_i_1992_, lean_object* v_source_1993_, lean_object* v_target_1994_){
_start:
{
lean_object* v___x_1995_; uint8_t v___x_1996_; 
v___x_1995_ = lean_array_get_size(v_source_1993_);
v___x_1996_ = lean_nat_dec_lt(v_i_1992_, v___x_1995_);
if (v___x_1996_ == 0)
{
lean_dec_ref(v_source_1993_);
lean_dec(v_i_1992_);
return v_target_1994_;
}
else
{
lean_object* v_xs_1997_; lean_object* v_es_1998_; lean_object* v___x_1999_; lean_object* v_source_2000_; lean_object* v_target_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v_xs_1997_ = lean_ensure_exclusive_array(v_source_1993_);
v_es_1998_ = lean_array_fget_borrowed(v_xs_1997_, v_i_1992_);
v___x_1999_ = lean_box(0);
v_source_2000_ = lean_array_fset_exclusive_no_dec(v_xs_1997_, v_i_1992_, v___x_1999_);
v_target_2001_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5___redArg(v_target_1994_, v_es_1998_);
v___x_2002_ = lean_unsigned_to_nat(1u);
v___x_2003_ = lean_nat_add(v_i_1992_, v___x_2002_);
lean_dec(v_i_1992_);
v_i_1992_ = v___x_2003_;
v_source_1993_ = v_source_2000_;
v_target_1994_ = v_target_2001_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2___redArg(lean_object* v_data_2005_){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v_nbuckets_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2006_ = lean_array_get_size(v_data_2005_);
v___x_2007_ = lean_unsigned_to_nat(2u);
v_nbuckets_2008_ = lean_nat_mul(v___x_2006_, v___x_2007_);
v___x_2009_ = lean_unsigned_to_nat(0u);
v___x_2010_ = lean_box(0);
v___x_2011_ = lean_mk_array(v_nbuckets_2008_, v___x_2010_);
v___x_2012_ = lean_array_propagate_mark(v_data_2005_, v___x_2011_);
v___x_2013_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3___redArg(v___x_2009_, v_data_2005_, v___x_2012_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1___redArg(lean_object* v_m_2014_, lean_object* v_a_2015_, lean_object* v_b_2016_){
_start:
{
lean_object* v_size_2017_; lean_object* v_buckets_2018_; lean_object* v___x_2019_; uint64_t v___x_2020_; uint64_t v___x_2021_; uint64_t v___x_2022_; uint64_t v_fold_2023_; uint64_t v___x_2024_; uint64_t v___x_2025_; uint64_t v___x_2026_; size_t v___x_2027_; size_t v___x_2028_; size_t v___x_2029_; size_t v___x_2030_; size_t v___x_2031_; lean_object* v_bkt_2032_; uint8_t v___x_2033_; 
v_size_2017_ = lean_ctor_get(v_m_2014_, 0);
v_buckets_2018_ = lean_ctor_get(v_m_2014_, 1);
v___x_2019_ = lean_array_get_size(v_buckets_2018_);
v___x_2020_ = lean_byte_array_hash(v_a_2015_);
v___x_2021_ = 32ULL;
v___x_2022_ = lean_uint64_shift_right(v___x_2020_, v___x_2021_);
v_fold_2023_ = lean_uint64_xor(v___x_2020_, v___x_2022_);
v___x_2024_ = 16ULL;
v___x_2025_ = lean_uint64_shift_right(v_fold_2023_, v___x_2024_);
v___x_2026_ = lean_uint64_xor(v_fold_2023_, v___x_2025_);
v___x_2027_ = lean_uint64_to_usize(v___x_2026_);
v___x_2028_ = lean_usize_of_nat(v___x_2019_);
v___x_2029_ = ((size_t)1ULL);
v___x_2030_ = lean_usize_sub(v___x_2028_, v___x_2029_);
v___x_2031_ = lean_usize_land(v___x_2027_, v___x_2030_);
v_bkt_2032_ = lean_array_uget_borrowed(v_buckets_2018_, v___x_2031_);
v___x_2033_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(v_a_2015_, v_bkt_2032_);
if (v___x_2033_ == 0)
{
lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2054_; 
lean_inc_ref(v_buckets_2018_);
lean_inc(v_size_2017_);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_m_2014_);
if (v_isSharedCheck_2054_ == 0)
{
lean_object* v_unused_2055_; lean_object* v_unused_2056_; 
v_unused_2055_ = lean_ctor_get(v_m_2014_, 1);
lean_dec(v_unused_2055_);
v_unused_2056_ = lean_ctor_get(v_m_2014_, 0);
lean_dec(v_unused_2056_);
v___x_2035_ = v_m_2014_;
v_isShared_2036_ = v_isSharedCheck_2054_;
goto v_resetjp_2034_;
}
else
{
lean_dec(v_m_2014_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2054_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2037_; lean_object* v_size_x27_2038_; lean_object* v___x_2039_; lean_object* v_buckets_x27_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2037_ = lean_unsigned_to_nat(1u);
v_size_x27_2038_ = lean_nat_add(v_size_2017_, v___x_2037_);
lean_dec(v_size_2017_);
lean_inc(v_bkt_2032_);
v___x_2039_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2039_, 0, v_a_2015_);
lean_ctor_set(v___x_2039_, 1, v_b_2016_);
lean_ctor_set(v___x_2039_, 2, v_bkt_2032_);
v_buckets_x27_2040_ = lean_array_uset(v_buckets_2018_, v___x_2031_, v___x_2039_);
v___x_2041_ = lean_unsigned_to_nat(4u);
v___x_2042_ = lean_nat_mul(v_size_x27_2038_, v___x_2041_);
v___x_2043_ = lean_unsigned_to_nat(3u);
v___x_2044_ = lean_nat_div(v___x_2042_, v___x_2043_);
lean_dec(v___x_2042_);
v___x_2045_ = lean_array_get_size(v_buckets_x27_2040_);
v___x_2046_ = lean_nat_dec_le(v___x_2044_, v___x_2045_);
lean_dec(v___x_2044_);
if (v___x_2046_ == 0)
{
lean_object* v_val_2047_; lean_object* v___x_2049_; 
v_val_2047_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2___redArg(v_buckets_x27_2040_);
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 1, v_val_2047_);
lean_ctor_set(v___x_2035_, 0, v_size_x27_2038_);
v___x_2049_ = v___x_2035_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_size_x27_2038_);
lean_ctor_set(v_reuseFailAlloc_2050_, 1, v_val_2047_);
v___x_2049_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
return v___x_2049_;
}
}
else
{
lean_object* v___x_2052_; 
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 1, v_buckets_x27_2040_);
lean_ctor_set(v___x_2035_, 0, v_size_x27_2038_);
v___x_2052_ = v___x_2035_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v_size_x27_2038_);
lean_ctor_set(v_reuseFailAlloc_2053_, 1, v_buckets_x27_2040_);
v___x_2052_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2051_;
}
v_reusejp_2051_:
{
return v___x_2052_;
}
}
}
}
else
{
lean_dec(v_b_2016_);
lean_dec_ref(v_a_2015_);
return v_m_2014_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2(lean_object* v_as_2057_, size_t v_i_2058_, size_t v_stop_2059_, lean_object* v_b_2060_){
_start:
{
lean_object* v___y_2062_; uint8_t v___x_2066_; 
v___x_2066_ = lean_usize_dec_eq(v_i_2058_, v_stop_2059_);
if (v___x_2066_ == 0)
{
lean_object* v_fst_2067_; lean_object* v_snd_2068_; lean_object* v___x_2069_; lean_object* v_fst_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2081_; 
v_fst_2067_ = lean_ctor_get(v_b_2060_, 0);
v_snd_2068_ = lean_ctor_get(v_b_2060_, 1);
v___x_2069_ = lean_array_uget(v_as_2057_, v_i_2058_);
v_fst_2070_ = lean_ctor_get(v___x_2069_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v___x_2069_);
if (v_isSharedCheck_2081_ == 0)
{
lean_object* v_unused_2082_; 
v_unused_2082_ = lean_ctor_get(v___x_2069_, 1);
lean_dec(v_unused_2082_);
v___x_2072_ = v___x_2069_;
v_isShared_2073_ = v_isSharedCheck_2081_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_fst_2070_);
lean_dec(v___x_2069_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2081_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
uint8_t v___x_2074_; 
v___x_2074_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg(v_fst_2067_, v_fst_2070_);
if (v___x_2074_ == 0)
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2079_; 
lean_inc(v_snd_2068_);
lean_inc(v_fst_2067_);
lean_dec_ref(v_b_2060_);
v___x_2075_ = lean_box(0);
lean_inc(v_fst_2070_);
v___x_2076_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1___redArg(v_fst_2067_, v_fst_2070_, v___x_2075_);
v___x_2077_ = lean_array_push(v_snd_2068_, v_fst_2070_);
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 1, v___x_2077_);
lean_ctor_set(v___x_2072_, 0, v___x_2076_);
v___x_2079_ = v___x_2072_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2076_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
v___y_2062_ = v___x_2079_;
goto v___jp_2061_;
}
}
else
{
lean_del_object(v___x_2072_);
lean_dec(v_fst_2070_);
v___y_2062_ = v_b_2060_;
goto v___jp_2061_;
}
}
}
else
{
return v_b_2060_;
}
v___jp_2061_:
{
size_t v___x_2063_; size_t v___x_2064_; 
v___x_2063_ = ((size_t)1ULL);
v___x_2064_ = lean_usize_add(v_i_2058_, v___x_2063_);
v_i_2058_ = v___x_2064_;
v_b_2060_ = v___y_2062_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2___boxed(lean_object* v_as_2083_, lean_object* v_i_2084_, lean_object* v_stop_2085_, lean_object* v_b_2086_){
_start:
{
size_t v_i_boxed_2087_; size_t v_stop_boxed_2088_; lean_object* v_res_2089_; 
v_i_boxed_2087_ = lean_unbox_usize(v_i_2084_);
lean_dec(v_i_2084_);
v_stop_boxed_2088_ = lean_unbox_usize(v_stop_2085_);
lean_dec(v_stop_2085_);
v_res_2089_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2(v_as_2083_, v_i_boxed_2087_, v_stop_boxed_2088_, v_b_2086_);
lean_dec_ref(v_as_2083_);
return v_res_2089_;
}
}
static lean_object* _init_l_Std_Http_URI_Query_names___closed__1(void){
_start:
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2092_ = lean_box(0);
v___x_2093_ = lean_unsigned_to_nat(16u);
v___x_2094_ = lean_mk_array(v___x_2093_, v___x_2092_);
return v___x_2094_;
}
}
static lean_object* _init_l_Std_Http_URI_Query_names___closed__2(void){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v___x_2095_ = lean_obj_once(&l_Std_Http_URI_Query_names___closed__1, &l_Std_Http_URI_Query_names___closed__1_once, _init_l_Std_Http_URI_Query_names___closed__1);
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2096_);
lean_ctor_set(v___x_2097_, 1, v___x_2095_);
return v___x_2097_;
}
}
static lean_object* _init_l_Std_Http_URI_Query_names___closed__3(void){
_start:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v_init_2100_; 
v___x_2098_ = ((lean_object*)(l_Std_Http_URI_Query_names___closed__0));
v___x_2099_ = lean_obj_once(&l_Std_Http_URI_Query_names___closed__2, &l_Std_Http_URI_Query_names___closed__2_once, _init_l_Std_Http_URI_Query_names___closed__2);
v_init_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_init_2100_, 0, v___x_2099_);
lean_ctor_set(v_init_2100_, 1, v___x_2098_);
return v_init_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_names(lean_object* v_query_2101_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; uint8_t v___x_2105_; 
v___x_2102_ = lean_unsigned_to_nat(0u);
v___x_2103_ = ((lean_object*)(l_Std_Http_URI_Query_names___closed__0));
v___x_2104_ = lean_array_get_size(v_query_2101_);
v___x_2105_ = lean_nat_dec_lt(v___x_2102_, v___x_2104_);
if (v___x_2105_ == 0)
{
return v___x_2103_;
}
else
{
lean_object* v_init_2106_; size_t v___x_2107_; size_t v___x_2108_; lean_object* v___x_2109_; lean_object* v_snd_2110_; 
v_init_2106_ = lean_obj_once(&l_Std_Http_URI_Query_names___closed__3, &l_Std_Http_URI_Query_names___closed__3_once, _init_l_Std_Http_URI_Query_names___closed__3);
v___x_2107_ = ((size_t)0ULL);
v___x_2108_ = lean_usize_of_nat(v___x_2104_);
v___x_2109_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_names_spec__2(v_query_2101_, v___x_2107_, v___x_2108_, v_init_2106_);
v_snd_2110_ = lean_ctor_get(v___x_2109_, 1);
lean_inc(v_snd_2110_);
lean_dec_ref(v___x_2109_);
return v_snd_2110_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_names___boxed(lean_object* v_query_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Std_Http_URI_Query_names(v_query_2111_);
lean_dec_ref(v_query_2111_);
return v_res_2112_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0(lean_object* v_00_u03b2_2113_, lean_object* v_m_2114_, lean_object* v_a_2115_){
_start:
{
uint8_t v___x_2116_; 
v___x_2116_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___redArg(v_m_2114_, v_a_2115_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0___boxed(lean_object* v_00_u03b2_2117_, lean_object* v_m_2118_, lean_object* v_a_2119_){
_start:
{
uint8_t v_res_2120_; lean_object* v_r_2121_; 
v_res_2120_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0(v_00_u03b2_2117_, v_m_2118_, v_a_2119_);
lean_dec_ref(v_a_2119_);
lean_dec_ref(v_m_2118_);
v_r_2121_ = lean_box(v_res_2120_);
return v_r_2121_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1(lean_object* v_00_u03b2_2122_, lean_object* v_m_2123_, lean_object* v_a_2124_, lean_object* v_b_2125_){
_start:
{
lean_object* v___x_2126_; 
v___x_2126_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1___redArg(v_m_2123_, v_a_2124_, v_b_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0(lean_object* v_00_u03b2_2127_, lean_object* v_a_2128_, lean_object* v_x_2129_){
_start:
{
uint8_t v___x_2130_; 
v___x_2130_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___redArg(v_a_2128_, v_x_2129_);
return v___x_2130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2131_, lean_object* v_a_2132_, lean_object* v_x_2133_){
_start:
{
uint8_t v_res_2134_; lean_object* v_r_2135_; 
v_res_2134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Std_Http_URI_Query_names_spec__0_spec__0(v_00_u03b2_2131_, v_a_2132_, v_x_2133_);
lean_dec(v_x_2133_);
lean_dec_ref(v_a_2132_);
v_r_2135_ = lean_box(v_res_2134_);
return v_r_2135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2(lean_object* v_00_u03b2_2136_, lean_object* v_data_2137_){
_start:
{
lean_object* v___x_2138_; 
v___x_2138_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2___redArg(v_data_2137_);
return v___x_2138_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2139_, lean_object* v_i_2140_, lean_object* v_source_2141_, lean_object* v_target_2142_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3___redArg(v_i_2140_, v_source_2141_, v_target_2142_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_){
_start:
{
lean_object* v___x_2147_; 
v___x_2147_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_Http_URI_Query_names_spec__1_spec__2_spec__3_spec__5___redArg(v_x_2145_, v_x_2146_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0(size_t v_sz_2148_, size_t v_i_2149_, lean_object* v_bs_2150_){
_start:
{
uint8_t v___x_2151_; 
v___x_2151_ = lean_usize_dec_lt(v_i_2149_, v_sz_2148_);
if (v___x_2151_ == 0)
{
return v_bs_2150_;
}
else
{
lean_object* v_v_2152_; lean_object* v_snd_2153_; lean_object* v___x_2154_; lean_object* v_bs_x27_2155_; size_t v___x_2156_; size_t v___x_2157_; lean_object* v___x_2158_; 
v_v_2152_ = lean_array_uget_borrowed(v_bs_2150_, v_i_2149_);
v_snd_2153_ = lean_ctor_get(v_v_2152_, 1);
lean_inc(v_snd_2153_);
v___x_2154_ = lean_unsigned_to_nat(0u);
v_bs_x27_2155_ = lean_array_uset(v_bs_2150_, v_i_2149_, v___x_2154_);
v___x_2156_ = ((size_t)1ULL);
v___x_2157_ = lean_usize_add(v_i_2149_, v___x_2156_);
v___x_2158_ = lean_array_uset(v_bs_x27_2155_, v_i_2149_, v_snd_2153_);
v_i_2149_ = v___x_2157_;
v_bs_2150_ = v___x_2158_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0___boxed(lean_object* v_sz_2160_, lean_object* v_i_2161_, lean_object* v_bs_2162_){
_start:
{
size_t v_sz_boxed_2163_; size_t v_i_boxed_2164_; lean_object* v_res_2165_; 
v_sz_boxed_2163_ = lean_unbox_usize(v_sz_2160_);
lean_dec(v_sz_2160_);
v_i_boxed_2164_ = lean_unbox_usize(v_i_2161_);
lean_dec(v_i_2161_);
v_res_2165_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0(v_sz_boxed_2163_, v_i_boxed_2164_, v_bs_2162_);
return v_res_2165_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_values(lean_object* v_query_2166_){
_start:
{
size_t v_sz_2167_; size_t v___x_2168_; lean_object* v___x_2169_; 
v_sz_2167_ = lean_array_size(v_query_2166_);
v___x_2168_ = ((size_t)0ULL);
v___x_2169_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_values_spec__0(v_sz_2167_, v___x_2168_, v_query_2166_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toArray(lean_object* v_query_2170_){
_start:
{
lean_inc_ref(v_query_2170_);
return v_query_2170_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toArray___boxed(lean_object* v_query_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l_Std_Http_URI_Query_toArray(v_query_2171_);
lean_dec_ref(v_query_2171_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg(lean_object* v_s_2173_, lean_object* v_replacement_2174_, lean_object* v_a_2175_, lean_object* v_b_2176_){
_start:
{
lean_object* v_str_2177_; lean_object* v_startInclusive_2178_; lean_object* v_endExclusive_2179_; lean_object* v___x_2180_; uint8_t v_decide_2181_; 
v_str_2177_ = lean_ctor_get(v_s_2173_, 0);
v_startInclusive_2178_ = lean_ctor_get(v_s_2173_, 1);
v_endExclusive_2179_ = lean_ctor_get(v_s_2173_, 2);
v___x_2180_ = lean_nat_sub(v_endExclusive_2179_, v_startInclusive_2178_);
v_decide_2181_ = lean_nat_dec_eq(v_a_2175_, v___x_2180_);
lean_dec(v___x_2180_);
if (v_decide_2181_ == 0)
{
lean_object* v___x_2182_; uint32_t v___x_2183_; uint32_t v___x_2184_; uint8_t v___x_2185_; 
v___x_2182_ = lean_nat_add(v_startInclusive_2178_, v_a_2175_);
v___x_2183_ = lean_string_utf8_get_fast(v_str_2177_, v___x_2182_);
v___x_2184_ = 61;
v___x_2185_ = lean_uint32_dec_eq(v___x_2183_, v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v_str_2189_; lean_object* v_startInclusive_2190_; lean_object* v_endExclusive_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2186_ = lean_string_utf8_next_fast(v_str_2177_, v___x_2182_);
lean_dec(v___x_2182_);
v___x_2187_ = lean_nat_sub(v___x_2186_, v_startInclusive_2178_);
lean_inc_ref(v_s_2173_);
v___x_2188_ = l_String_Slice_slice_x21(v_s_2173_, v_a_2175_, v___x_2187_);
lean_dec(v_a_2175_);
v_str_2189_ = lean_ctor_get(v___x_2188_, 0);
lean_inc_ref(v_str_2189_);
v_startInclusive_2190_ = lean_ctor_get(v___x_2188_, 1);
lean_inc(v_startInclusive_2190_);
v_endExclusive_2191_ = lean_ctor_get(v___x_2188_, 2);
lean_inc(v_endExclusive_2191_);
lean_dec_ref(v___x_2188_);
v___x_2192_ = lean_string_utf8_extract_fast(v_str_2189_, v_startInclusive_2190_, v_endExclusive_2191_);
lean_dec(v_endExclusive_2191_);
lean_dec(v_startInclusive_2190_);
lean_dec_ref(v_str_2189_);
v___x_2193_ = lean_string_append(v_b_2176_, v___x_2192_);
lean_dec_ref(v___x_2192_);
v_a_2175_ = v___x_2187_;
v_b_2176_ = v___x_2193_;
goto _start;
}
else
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2195_ = lean_string_utf8_next_fast(v_str_2177_, v___x_2182_);
v___x_2196_ = lean_nat_sub(v___x_2195_, v___x_2182_);
lean_dec(v___x_2182_);
v___x_2197_ = lean_nat_add(v_a_2175_, v___x_2196_);
lean_dec(v___x_2196_);
lean_dec(v_a_2175_);
v___x_2198_ = lean_unsigned_to_nat(0u);
v___x_2199_ = lean_string_utf8_byte_size(v_replacement_2174_);
v___x_2200_ = lean_string_utf8_extract_fast(v_replacement_2174_, v___x_2198_, v___x_2199_);
v___x_2201_ = lean_string_append(v_b_2176_, v___x_2200_);
lean_dec_ref(v___x_2200_);
v_a_2175_ = v___x_2197_;
v_b_2176_ = v___x_2201_;
goto _start;
}
}
else
{
lean_dec(v_a_2175_);
lean_dec_ref(v_s_2173_);
return v_b_2176_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg___boxed(lean_object* v_s_2203_, lean_object* v_replacement_2204_, lean_object* v_a_2205_, lean_object* v_b_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg(v_s_2203_, v_replacement_2204_, v_a_2205_, v_b_2206_);
lean_dec_ref(v_replacement_2204_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg(lean_object* v_s_2208_, lean_object* v_replacement_2209_){
_start:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___x_2211_ = lean_unsigned_to_nat(0u);
v___x_2212_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg(v_s_2208_, v_replacement_2209_, v___x_2211_, v___x_2210_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg___boxed(lean_object* v_s_2213_, lean_object* v_replacement_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg(v_s_2213_, v_replacement_2214_);
lean_dec_ref(v_replacement_2214_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0(lean_object* v_a_2216_, lean_object* v_i_2217_){
_start:
{
lean_object* v___x_2218_; uint8_t v___x_2219_; 
v___x_2218_ = lean_byte_array_size(v_a_2216_);
v___x_2219_ = lean_nat_dec_lt(v_i_2217_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_object* v___x_2220_; 
lean_dec(v_i_2217_);
v___x_2220_ = lean_box(0);
return v___x_2220_;
}
else
{
uint8_t v___x_2221_; uint8_t v___x_2222_; uint8_t v___x_2223_; 
v___x_2221_ = lean_byte_array_fget(v_a_2216_, v_i_2217_);
v___x_2222_ = 61;
v___x_2223_ = lean_uint8_dec_eq(v___x_2221_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2224_ = lean_unsigned_to_nat(1u);
v___x_2225_ = lean_nat_add(v_i_2217_, v___x_2224_);
lean_dec(v_i_2217_);
v_i_2217_ = v___x_2225_;
goto _start;
}
else
{
lean_object* v___x_2227_; 
v___x_2227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2227_, 0, v_i_2217_);
return v___x_2227_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0___boxed(lean_object* v_a_2228_, lean_object* v_i_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0(v_a_2228_, v_i_2229_);
lean_dec_ref(v_a_2228_);
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_formatQueryParam(lean_object* v_key_2233_, lean_object* v_value_2234_){
_start:
{
lean_object* v___y_2236_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2242_ = lean_unsigned_to_nat(0u);
v___x_2243_ = l_ByteArray_findIdx_x3f_loop___at___00Std_Http_URI_Query_formatQueryParam_spec__0(v_key_2233_, v___x_2242_);
if (!lean_is_scalar(v___x_2243_))
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
lean_dec_ref_known(v___x_2243_, 1);
v___x_2245_ = lean_string_from_utf8_unchecked(v_key_2233_);
v___x_2246_ = ((lean_object*)(l_Std_Http_URI_Query_formatQueryParam___closed__1));
v___x_2247_ = lean_string_utf8_byte_size(v___x_2245_);
v___x_2248_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2245_);
lean_ctor_set(v___x_2248_, 1, v___x_2242_);
lean_ctor_set(v___x_2248_, 2, v___x_2247_);
v___x_2249_ = l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg(v___x_2248_, v___x_2246_);
v___y_2236_ = v___x_2249_;
goto v___jp_2235_;
}
else
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_string_from_utf8_unchecked(v_key_2233_);
v___y_2236_ = v___x_2244_;
goto v___jp_2235_;
}
v___jp_2235_:
{
if (!lean_is_scalar(v_value_2234_))
{
lean_object* v_val_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_val_2237_ = lean_ctor_get(v_value_2234_, 0);
lean_inc(v_val_2237_);
lean_dec_ref_known(v_value_2234_, 1);
v___x_2238_ = ((lean_object*)(l_Std_Http_URI_Query_formatQueryParam___closed__0));
v___x_2239_ = lean_string_append(v___y_2236_, v___x_2238_);
v___x_2240_ = lean_string_from_utf8_unchecked(v_val_2237_);
v___x_2241_ = lean_string_append(v___x_2239_, v___x_2240_);
lean_dec_ref(v___x_2240_);
return v___x_2241_;
}
else
{
return v___y_2236_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1(lean_object* v_s_2250_, uint32_t v_pattern_2251_, lean_object* v_replacement_2252_){
_start:
{
lean_object* v___x_2253_; 
v___x_2253_ = l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___redArg(v_s_2250_, v_replacement_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1___boxed(lean_object* v_s_2254_, lean_object* v_pattern_2255_, lean_object* v_replacement_2256_){
_start:
{
uint32_t v_pattern_boxed_2257_; lean_object* v_res_2258_; 
v_pattern_boxed_2257_ = lean_unbox_uint32(v_pattern_2255_);
lean_dec(v_pattern_2255_);
v_res_2258_ = l_String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1(v_s_2254_, v_pattern_boxed_2257_, v_replacement_2256_);
lean_dec_ref(v_replacement_2256_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1(lean_object* v_s_2259_, lean_object* v_replacement_2260_, lean_object* v_inst_2261_, lean_object* v_R_2262_, lean_object* v_a_2263_, lean_object* v_b_2264_, lean_object* v_c_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___redArg(v_s_2259_, v_replacement_2260_, v_a_2263_, v_b_2264_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1___boxed(lean_object* v_s_2267_, lean_object* v_replacement_2268_, lean_object* v_inst_2269_, lean_object* v_R_2270_, lean_object* v_a_2271_, lean_object* v_b_2272_, lean_object* v_c_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Std_Http_URI_Query_formatQueryParam_spec__1_spec__1(v_s_2267_, v_replacement_2268_, v_inst_2269_, v_R_2270_, v_a_2271_, v_b_2272_, v_c_2273_);
lean_dec_ref(v_replacement_2268_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0(lean_object* v_key_2278_, lean_object* v_as_2279_, size_t v_sz_2280_, size_t v_i_2281_, lean_object* v_b_2282_){
_start:
{
uint8_t v___x_2283_; 
v___x_2283_ = lean_usize_dec_lt(v_i_2281_, v_sz_2280_);
if (v___x_2283_ == 0)
{
lean_inc_ref(v_b_2282_);
return v_b_2282_;
}
else
{
lean_object* v_a_2284_; lean_object* v_fst_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v_a_2284_ = lean_array_uget_borrowed(v_as_2279_, v_i_2281_);
v_fst_2285_ = lean_ctor_get(v_a_2284_, 0);
v___x_2286_ = lean_box(0);
v___x_2287_ = lean_sarray_dec_eq(v_fst_2285_, v_key_2278_);
if (v___x_2287_ == 0)
{
lean_object* v___x_2288_; size_t v___x_2289_; size_t v___x_2290_; 
v___x_2288_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0));
v___x_2289_ = ((size_t)1ULL);
v___x_2290_ = lean_usize_add(v_i_2281_, v___x_2289_);
v_i_2281_ = v___x_2290_;
v_b_2282_ = v___x_2288_;
goto _start;
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
lean_inc(v_a_2284_);
v___x_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2292_, 0, v_a_2284_);
v___x_2293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2293_, 0, v___x_2292_);
v___x_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2293_);
lean_ctor_set(v___x_2294_, 1, v___x_2286_);
return v___x_2294_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___boxed(lean_object* v_key_2295_, lean_object* v_as_2296_, lean_object* v_sz_2297_, lean_object* v_i_2298_, lean_object* v_b_2299_){
_start:
{
size_t v_sz_boxed_2300_; size_t v_i_boxed_2301_; lean_object* v_res_2302_; 
v_sz_boxed_2300_ = lean_unbox_usize(v_sz_2297_);
lean_dec(v_sz_2297_);
v_i_boxed_2301_ = lean_unbox_usize(v_i_2298_);
lean_dec(v_i_2298_);
v_res_2302_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0(v_key_2295_, v_as_2296_, v_sz_boxed_2300_, v_i_boxed_2301_, v_b_2299_);
lean_dec_ref(v_b_2299_);
lean_dec_ref(v_as_2296_);
lean_dec_ref(v_key_2295_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findEncoded_x3f(lean_object* v_query_2303_, lean_object* v_key_2304_){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; size_t v_sz_2307_; size_t v___x_2308_; lean_object* v___x_2309_; lean_object* v_fst_2310_; 
v___x_2305_ = lean_box(0);
v___x_2306_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0));
v_sz_2307_ = lean_array_size(v_query_2303_);
v___x_2308_ = ((size_t)0ULL);
v___x_2309_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0(v_key_2304_, v_query_2303_, v_sz_2307_, v___x_2308_, v___x_2306_);
v_fst_2310_ = lean_ctor_get(v___x_2309_, 0);
lean_inc(v_fst_2310_);
lean_dec_ref(v___x_2309_);
if (!lean_is_scalar(v_fst_2310_))
{
lean_object* v_val_2311_; 
v_val_2311_ = lean_ctor_get(v_fst_2310_, 0);
lean_inc(v_val_2311_);
lean_dec_ref_known(v_fst_2310_, 1);
if (!lean_is_scalar(v_val_2311_))
{
lean_object* v_val_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2320_; 
v_val_2312_ = lean_ctor_get(v_val_2311_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_val_2311_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2314_ = v_val_2311_;
v_isShared_2315_ = v_isSharedCheck_2320_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_val_2312_);
lean_dec(v_val_2311_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2320_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v_snd_2316_; lean_object* v___x_2318_; 
v_snd_2316_ = lean_ctor_get(v_val_2312_, 1);
lean_inc(v_snd_2316_);
lean_dec(v_val_2312_);
if (v_isShared_2315_ == 0)
{
lean_ctor_set(v___x_2314_, 0, v_snd_2316_);
v___x_2318_ = v___x_2314_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v_snd_2316_);
v___x_2318_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
return v___x_2318_;
}
}
}
else
{
return v___x_2305_;
}
}
else
{
return v___x_2305_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findEncoded_x3f___boxed(lean_object* v_query_2321_, lean_object* v_key_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Std_Http_URI_Query_findEncoded_x3f(v_query_2321_, v_key_2322_);
lean_dec_ref(v_key_2322_);
lean_dec_ref(v_query_2321_);
return v_res_2323_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Query_nameIs(lean_object* v_key_2324_, lean_object* v_name_2325_){
_start:
{
uint8_t v___x_2326_; 
v___x_2326_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_name_2325_, v_key_2324_);
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Query_nameIs___boxed(lean_object* v_key_2327_, lean_object* v_name_2328_){
_start:
{
uint8_t v_res_2329_; lean_object* v_r_2330_; 
v_res_2329_ = l___private_Std_Http_Data_URI_Basic_0__Std_Http_URI_Query_nameIs(v_key_2327_, v_name_2328_);
lean_dec_ref(v_name_2328_);
lean_dec_ref(v_key_2327_);
v_r_2330_ = lean_box(v_res_2329_);
return v_r_2330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0(lean_object* v_key_2331_, lean_object* v_as_2332_, size_t v_sz_2333_, size_t v_i_2334_, lean_object* v_b_2335_){
_start:
{
uint8_t v___x_2336_; 
v___x_2336_ = lean_usize_dec_lt(v_i_2334_, v_sz_2333_);
if (v___x_2336_ == 0)
{
lean_inc_ref(v_b_2335_);
return v_b_2335_;
}
else
{
lean_object* v_a_2337_; lean_object* v_fst_2338_; lean_object* v___x_2339_; uint8_t v___x_2340_; 
v_a_2337_ = lean_array_uget_borrowed(v_as_2332_, v_i_2334_);
v_fst_2338_ = lean_ctor_get(v_a_2337_, 0);
v___x_2339_ = lean_box(0);
v___x_2340_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_fst_2338_, v_key_2331_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; size_t v___x_2342_; size_t v___x_2343_; 
v___x_2341_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0));
v___x_2342_ = ((size_t)1ULL);
v___x_2343_ = lean_usize_add(v_i_2334_, v___x_2342_);
v_i_2334_ = v___x_2343_;
v_b_2335_ = v___x_2341_;
goto _start;
}
else
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_inc(v_a_2337_);
v___x_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2345_, 0, v_a_2337_);
v___x_2346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
v___x_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
lean_ctor_set(v___x_2347_, 1, v___x_2339_);
return v___x_2347_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0___boxed(lean_object* v_key_2348_, lean_object* v_as_2349_, lean_object* v_sz_2350_, lean_object* v_i_2351_, lean_object* v_b_2352_){
_start:
{
size_t v_sz_boxed_2353_; size_t v_i_boxed_2354_; lean_object* v_res_2355_; 
v_sz_boxed_2353_ = lean_unbox_usize(v_sz_2350_);
lean_dec(v_sz_2350_);
v_i_boxed_2354_ = lean_unbox_usize(v_i_2351_);
lean_dec(v_i_2351_);
v_res_2355_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0(v_key_2348_, v_as_2349_, v_sz_boxed_2353_, v_i_boxed_2354_, v_b_2352_);
lean_dec_ref(v_b_2352_);
lean_dec_ref(v_as_2349_);
lean_dec_ref(v_key_2348_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_find_x3f(lean_object* v_query_2356_, lean_object* v_key_2357_){
_start:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; size_t v_sz_2360_; size_t v___x_2361_; lean_object* v___x_2362_; lean_object* v_fst_2363_; 
v___x_2358_ = lean_box(0);
v___x_2359_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_findEncoded_x3f_spec__0___closed__0));
v_sz_2360_ = lean_array_size(v_query_2356_);
v___x_2361_ = ((size_t)0ULL);
v___x_2362_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_Http_URI_Query_find_x3f_spec__0(v_key_2357_, v_query_2356_, v_sz_2360_, v___x_2361_, v___x_2359_);
v_fst_2363_ = lean_ctor_get(v___x_2362_, 0);
lean_inc(v_fst_2363_);
lean_dec_ref(v___x_2362_);
if (!lean_is_scalar(v_fst_2363_))
{
lean_object* v_val_2364_; 
v_val_2364_ = lean_ctor_get(v_fst_2363_, 0);
lean_inc(v_val_2364_);
lean_dec_ref_known(v_fst_2363_, 1);
if (!lean_is_scalar(v_val_2364_))
{
lean_object* v_val_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2373_; 
v_val_2365_ = lean_ctor_get(v_val_2364_, 0);
v_isSharedCheck_2373_ = !lean_is_exclusive(v_val_2364_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2367_ = v_val_2364_;
v_isShared_2368_ = v_isSharedCheck_2373_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_val_2365_);
lean_dec(v_val_2364_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2373_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v_snd_2369_; lean_object* v___x_2371_; 
v_snd_2369_ = lean_ctor_get(v_val_2365_, 1);
lean_inc(v_snd_2369_);
lean_dec(v_val_2365_);
if (v_isShared_2368_ == 0)
{
lean_ctor_set(v___x_2367_, 0, v_snd_2369_);
v___x_2371_ = v___x_2367_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_snd_2369_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
return v___x_2371_;
}
}
}
else
{
return v___x_2358_;
}
}
else
{
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_find_x3f___boxed(lean_object* v_query_2374_, lean_object* v_key_2375_){
_start:
{
lean_object* v_res_2376_; 
v_res_2376_ = l_Std_Http_URI_Query_find_x3f(v_query_2374_, v_key_2375_);
lean_dec_ref(v_key_2375_);
lean_dec_ref(v_query_2374_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0(lean_object* v_key_2377_, lean_object* v_as_2378_, size_t v_i_2379_, size_t v_stop_2380_, lean_object* v_b_2381_){
_start:
{
lean_object* v___y_2383_; uint8_t v___x_2387_; 
v___x_2387_ = lean_usize_dec_eq(v_i_2379_, v_stop_2380_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; lean_object* v_fst_2389_; lean_object* v_snd_2390_; uint8_t v___x_2391_; 
v___x_2388_ = lean_array_uget_borrowed(v_as_2378_, v_i_2379_);
v_fst_2389_ = lean_ctor_get(v___x_2388_, 0);
v_snd_2390_ = lean_ctor_get(v___x_2388_, 1);
v___x_2391_ = lean_sarray_dec_eq(v_fst_2389_, v_key_2377_);
if (v___x_2391_ == 0)
{
v___y_2383_ = v_b_2381_;
goto v___jp_2382_;
}
else
{
lean_object* v___x_2392_; 
lean_inc(v_snd_2390_);
v___x_2392_ = lean_array_push(v_b_2381_, v_snd_2390_);
v___y_2383_ = v___x_2392_;
goto v___jp_2382_;
}
}
else
{
return v_b_2381_;
}
v___jp_2382_:
{
size_t v___x_2384_; size_t v___x_2385_; 
v___x_2384_ = ((size_t)1ULL);
v___x_2385_ = lean_usize_add(v_i_2379_, v___x_2384_);
v_i_2379_ = v___x_2385_;
v_b_2381_ = v___y_2383_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0___boxed(lean_object* v_key_2393_, lean_object* v_as_2394_, lean_object* v_i_2395_, lean_object* v_stop_2396_, lean_object* v_b_2397_){
_start:
{
size_t v_i_boxed_2398_; size_t v_stop_boxed_2399_; lean_object* v_res_2400_; 
v_i_boxed_2398_ = lean_unbox_usize(v_i_2395_);
lean_dec(v_i_2395_);
v_stop_boxed_2399_ = lean_unbox_usize(v_stop_2396_);
lean_dec(v_stop_2396_);
v_res_2400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0(v_key_2393_, v_as_2394_, v_i_boxed_2398_, v_stop_boxed_2399_, v_b_2397_);
lean_dec_ref(v_as_2394_);
lean_dec_ref(v_key_2393_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0(lean_object* v_key_2403_, lean_object* v_as_2404_, lean_object* v_start_2405_, lean_object* v_stop_2406_){
_start:
{
lean_object* v___x_2407_; uint8_t v___x_2408_; 
v___x_2407_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___closed__0));
v___x_2408_ = lean_nat_dec_lt(v_start_2405_, v_stop_2406_);
if (v___x_2408_ == 0)
{
return v___x_2407_;
}
else
{
lean_object* v___x_2409_; uint8_t v___x_2410_; 
v___x_2409_ = lean_array_get_size(v_as_2404_);
v___x_2410_ = lean_nat_dec_le(v_stop_2406_, v___x_2409_);
if (v___x_2410_ == 0)
{
uint8_t v___x_2411_; 
v___x_2411_ = lean_nat_dec_lt(v_start_2405_, v___x_2409_);
if (v___x_2411_ == 0)
{
return v___x_2407_;
}
else
{
size_t v___x_2412_; size_t v___x_2413_; lean_object* v___x_2414_; 
v___x_2412_ = lean_usize_of_nat(v_start_2405_);
v___x_2413_ = lean_usize_of_nat(v___x_2409_);
v___x_2414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0(v_key_2403_, v_as_2404_, v___x_2412_, v___x_2413_, v___x_2407_);
return v___x_2414_;
}
}
else
{
size_t v___x_2415_; size_t v___x_2416_; lean_object* v___x_2417_; 
v___x_2415_ = lean_usize_of_nat(v_start_2405_);
v___x_2416_ = lean_usize_of_nat(v_stop_2406_);
v___x_2417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0_spec__0(v_key_2403_, v_as_2404_, v___x_2415_, v___x_2416_, v___x_2407_);
return v___x_2417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___boxed(lean_object* v_key_2418_, lean_object* v_as_2419_, lean_object* v_start_2420_, lean_object* v_stop_2421_){
_start:
{
lean_object* v_res_2422_; 
v_res_2422_ = l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0(v_key_2418_, v_as_2419_, v_start_2420_, v_stop_2421_);
lean_dec(v_stop_2421_);
lean_dec(v_start_2420_);
lean_dec_ref(v_as_2419_);
lean_dec_ref(v_key_2418_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAllEncoded(lean_object* v_query_2423_, lean_object* v_key_2424_){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2425_ = lean_unsigned_to_nat(0u);
v___x_2426_ = lean_array_get_size(v_query_2423_);
v___x_2427_ = l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0(v_key_2424_, v_query_2423_, v___x_2425_, v___x_2426_);
return v___x_2427_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAllEncoded___boxed(lean_object* v_query_2428_, lean_object* v_key_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_Std_Http_URI_Query_findAllEncoded(v_query_2428_, v_key_2429_);
lean_dec_ref(v_key_2429_);
lean_dec_ref(v_query_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0(lean_object* v_key_2431_, lean_object* v_as_2432_, size_t v_i_2433_, size_t v_stop_2434_, lean_object* v_b_2435_){
_start:
{
lean_object* v___y_2437_; uint8_t v___x_2441_; 
v___x_2441_ = lean_usize_dec_eq(v_i_2433_, v_stop_2434_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; lean_object* v_fst_2443_; lean_object* v_snd_2444_; uint8_t v___x_2445_; 
v___x_2442_ = lean_array_uget_borrowed(v_as_2432_, v_i_2433_);
v_fst_2443_ = lean_ctor_get(v___x_2442_, 0);
v_snd_2444_ = lean_ctor_get(v___x_2442_, 1);
v___x_2445_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_fst_2443_, v_key_2431_);
if (v___x_2445_ == 0)
{
v___y_2437_ = v_b_2435_;
goto v___jp_2436_;
}
else
{
lean_object* v___x_2446_; 
lean_inc(v_snd_2444_);
v___x_2446_ = lean_array_push(v_b_2435_, v_snd_2444_);
v___y_2437_ = v___x_2446_;
goto v___jp_2436_;
}
}
else
{
return v_b_2435_;
}
v___jp_2436_:
{
size_t v___x_2438_; size_t v___x_2439_; 
v___x_2438_ = ((size_t)1ULL);
v___x_2439_ = lean_usize_add(v_i_2433_, v___x_2438_);
v_i_2433_ = v___x_2439_;
v_b_2435_ = v___y_2437_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0___boxed(lean_object* v_key_2447_, lean_object* v_as_2448_, lean_object* v_i_2449_, lean_object* v_stop_2450_, lean_object* v_b_2451_){
_start:
{
size_t v_i_boxed_2452_; size_t v_stop_boxed_2453_; lean_object* v_res_2454_; 
v_i_boxed_2452_ = lean_unbox_usize(v_i_2449_);
lean_dec(v_i_2449_);
v_stop_boxed_2453_ = lean_unbox_usize(v_stop_2450_);
lean_dec(v_stop_2450_);
v_res_2454_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0(v_key_2447_, v_as_2448_, v_i_boxed_2452_, v_stop_boxed_2453_, v_b_2451_);
lean_dec_ref(v_as_2448_);
lean_dec_ref(v_key_2447_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0(lean_object* v_key_2455_, lean_object* v_as_2456_, lean_object* v_start_2457_, lean_object* v_stop_2458_){
_start:
{
lean_object* v___x_2459_; uint8_t v___x_2460_; 
v___x_2459_ = ((lean_object*)(l_Array_filterMapM___at___00Std_Http_URI_Query_findAllEncoded_spec__0___closed__0));
v___x_2460_ = lean_nat_dec_lt(v_start_2457_, v_stop_2458_);
if (v___x_2460_ == 0)
{
return v___x_2459_;
}
else
{
lean_object* v___x_2461_; uint8_t v___x_2462_; 
v___x_2461_ = lean_array_get_size(v_as_2456_);
v___x_2462_ = lean_nat_dec_le(v_stop_2458_, v___x_2461_);
if (v___x_2462_ == 0)
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_nat_dec_lt(v_start_2457_, v___x_2461_);
if (v___x_2463_ == 0)
{
return v___x_2459_;
}
else
{
size_t v___x_2464_; size_t v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = lean_usize_of_nat(v_start_2457_);
v___x_2465_ = lean_usize_of_nat(v___x_2461_);
v___x_2466_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0(v_key_2455_, v_as_2456_, v___x_2464_, v___x_2465_, v___x_2459_);
return v___x_2466_;
}
}
else
{
size_t v___x_2467_; size_t v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = lean_usize_of_nat(v_start_2457_);
v___x_2468_ = lean_usize_of_nat(v_stop_2458_);
v___x_2469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0_spec__0(v_key_2455_, v_as_2456_, v___x_2467_, v___x_2468_, v___x_2459_);
return v___x_2469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0___boxed(lean_object* v_key_2470_, lean_object* v_as_2471_, lean_object* v_start_2472_, lean_object* v_stop_2473_){
_start:
{
lean_object* v_res_2474_; 
v_res_2474_ = l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0(v_key_2470_, v_as_2471_, v_start_2472_, v_stop_2473_);
lean_dec(v_stop_2473_);
lean_dec(v_start_2472_);
lean_dec_ref(v_as_2471_);
lean_dec_ref(v_key_2470_);
return v_res_2474_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAll(lean_object* v_query_2475_, lean_object* v_key_2476_){
_start:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2477_ = lean_unsigned_to_nat(0u);
v___x_2478_ = lean_array_get_size(v_query_2475_);
v___x_2479_ = l_Array_filterMapM___at___00Std_Http_URI_Query_findAll_spec__0(v_key_2476_, v_query_2475_, v___x_2477_, v___x_2478_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_findAll___boxed(lean_object* v_query_2480_, lean_object* v_key_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Std_Http_URI_Query_findAll(v_query_2480_, v_key_2481_);
lean_dec_ref(v_key_2481_);
lean_dec_ref(v_query_2480_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_insert(lean_object* v_query_2483_, lean_object* v_key_2484_, lean_object* v_value_2485_){
_start:
{
lean_object* v_encodedKey_2486_; lean_object* v_encodedValue_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v_encodedKey_2486_ = l_Std_Http_URI_EncodedQueryParam_encode(v_key_2484_);
v_encodedValue_2487_ = l_Std_Http_URI_EncodedQueryParam_encode(v_value_2485_);
v___x_2488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2488_, 0, v_encodedValue_2487_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v_encodedKey_2486_);
lean_ctor_set(v___x_2489_, 1, v___x_2488_);
v___x_2490_ = lean_array_push(v_query_2483_, v___x_2489_);
return v___x_2490_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_insertEncoded(lean_object* v_query_2491_, lean_object* v_key_2492_, lean_object* v_value_2493_){
_start:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2494_, 0, v_key_2492_);
lean_ctor_set(v___x_2494_, 1, v_value_2493_);
v___x_2495_ = lean_array_push(v_query_2491_, v___x_2494_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_ofList(lean_object* v_pairs_2499_){
_start:
{
lean_object* v___x_2500_; 
v___x_2500_ = lean_array_mk(v_pairs_2499_);
return v___x_2500_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0(lean_object* v_key_2501_, lean_object* v_as_2502_, size_t v_i_2503_, size_t v_stop_2504_){
_start:
{
uint8_t v___x_2505_; 
v___x_2505_ = lean_usize_dec_eq(v_i_2503_, v_stop_2504_);
if (v___x_2505_ == 0)
{
lean_object* v___x_2506_; lean_object* v_fst_2507_; uint8_t v___x_2508_; 
v___x_2506_ = lean_array_uget_borrowed(v_as_2502_, v_i_2503_);
v_fst_2507_ = lean_ctor_get(v___x_2506_, 0);
v___x_2508_ = lean_sarray_dec_eq(v_fst_2507_, v_key_2501_);
if (v___x_2508_ == 0)
{
size_t v___x_2509_; size_t v___x_2510_; 
v___x_2509_ = ((size_t)1ULL);
v___x_2510_ = lean_usize_add(v_i_2503_, v___x_2509_);
v_i_2503_ = v___x_2510_;
goto _start;
}
else
{
return v___x_2508_;
}
}
else
{
uint8_t v___x_2512_; 
v___x_2512_ = 0;
return v___x_2512_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0___boxed(lean_object* v_key_2513_, lean_object* v_as_2514_, lean_object* v_i_2515_, lean_object* v_stop_2516_){
_start:
{
size_t v_i_boxed_2517_; size_t v_stop_boxed_2518_; uint8_t v_res_2519_; lean_object* v_r_2520_; 
v_i_boxed_2517_ = lean_unbox_usize(v_i_2515_);
lean_dec(v_i_2515_);
v_stop_boxed_2518_ = lean_unbox_usize(v_stop_2516_);
lean_dec(v_stop_2516_);
v_res_2519_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0(v_key_2513_, v_as_2514_, v_i_boxed_2517_, v_stop_boxed_2518_);
lean_dec_ref(v_as_2514_);
lean_dec_ref(v_key_2513_);
v_r_2520_ = lean_box(v_res_2519_);
return v_r_2520_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_Query_containsEncoded(lean_object* v_query_2521_, lean_object* v_key_2522_){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; 
v___x_2523_ = lean_unsigned_to_nat(0u);
v___x_2524_ = lean_array_get_size(v_query_2521_);
v___x_2525_ = lean_nat_dec_lt(v___x_2523_, v___x_2524_);
if (v___x_2525_ == 0)
{
return v___x_2525_;
}
else
{
if (v___x_2525_ == 0)
{
return v___x_2525_;
}
else
{
size_t v___x_2526_; size_t v___x_2527_; uint8_t v___x_2528_; 
v___x_2526_ = ((size_t)0ULL);
v___x_2527_ = lean_usize_of_nat(v___x_2524_);
v___x_2528_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_containsEncoded_spec__0(v_key_2522_, v_query_2521_, v___x_2526_, v___x_2527_);
return v___x_2528_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_containsEncoded___boxed(lean_object* v_query_2529_, lean_object* v_key_2530_){
_start:
{
uint8_t v_res_2531_; lean_object* v_r_2532_; 
v_res_2531_ = l_Std_Http_URI_Query_containsEncoded(v_query_2529_, v_key_2530_);
lean_dec_ref(v_key_2530_);
lean_dec_ref(v_query_2529_);
v_r_2532_ = lean_box(v_res_2531_);
return v_r_2532_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0(lean_object* v_key_2533_, lean_object* v_as_2534_, size_t v_i_2535_, size_t v_stop_2536_){
_start:
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_usize_dec_eq(v_i_2535_, v_stop_2536_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v_fst_2539_; uint8_t v___x_2540_; 
v___x_2538_ = lean_array_uget_borrowed(v_as_2534_, v_i_2535_);
v_fst_2539_ = lean_ctor_get(v___x_2538_, 0);
v___x_2540_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_fst_2539_, v_key_2533_);
if (v___x_2540_ == 0)
{
size_t v___x_2541_; size_t v___x_2542_; 
v___x_2541_ = ((size_t)1ULL);
v___x_2542_ = lean_usize_add(v_i_2535_, v___x_2541_);
v_i_2535_ = v___x_2542_;
goto _start;
}
else
{
return v___x_2540_;
}
}
else
{
uint8_t v___x_2544_; 
v___x_2544_ = 0;
return v___x_2544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0___boxed(lean_object* v_key_2545_, lean_object* v_as_2546_, lean_object* v_i_2547_, lean_object* v_stop_2548_){
_start:
{
size_t v_i_boxed_2549_; size_t v_stop_boxed_2550_; uint8_t v_res_2551_; lean_object* v_r_2552_; 
v_i_boxed_2549_ = lean_unbox_usize(v_i_2547_);
lean_dec(v_i_2547_);
v_stop_boxed_2550_ = lean_unbox_usize(v_stop_2548_);
lean_dec(v_stop_2548_);
v_res_2551_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0(v_key_2545_, v_as_2546_, v_i_boxed_2549_, v_stop_boxed_2550_);
lean_dec_ref(v_as_2546_);
lean_dec_ref(v_key_2545_);
v_r_2552_ = lean_box(v_res_2551_);
return v_r_2552_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_Query_contains(lean_object* v_query_2553_, lean_object* v_key_2554_){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; 
v___x_2555_ = lean_unsigned_to_nat(0u);
v___x_2556_ = lean_array_get_size(v_query_2553_);
v___x_2557_ = lean_nat_dec_lt(v___x_2555_, v___x_2556_);
if (v___x_2557_ == 0)
{
return v___x_2557_;
}
else
{
if (v___x_2557_ == 0)
{
return v___x_2557_;
}
else
{
size_t v___x_2558_; size_t v___x_2559_; uint8_t v___x_2560_; 
v___x_2558_ = ((size_t)0ULL);
v___x_2559_ = lean_usize_of_nat(v___x_2556_);
v___x_2560_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Std_Http_URI_Query_contains_spec__0(v_key_2554_, v_query_2553_, v___x_2558_, v___x_2559_);
return v___x_2560_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_contains___boxed(lean_object* v_query_2561_, lean_object* v_key_2562_){
_start:
{
uint8_t v_res_2563_; lean_object* v_r_2564_; 
v_res_2563_ = l_Std_Http_URI_Query_contains(v_query_2561_, v_key_2562_);
lean_dec_ref(v_key_2562_);
lean_dec_ref(v_query_2561_);
v_r_2564_ = lean_box(v_res_2563_);
return v_r_2564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0(lean_object* v_key_2565_, lean_object* v_as_2566_, size_t v_i_2567_, size_t v_stop_2568_, lean_object* v_b_2569_){
_start:
{
lean_object* v___y_2571_; uint8_t v___x_2575_; 
v___x_2575_ = lean_usize_dec_eq(v_i_2567_, v_stop_2568_);
if (v___x_2575_ == 0)
{
lean_object* v___x_2576_; lean_object* v_fst_2577_; uint8_t v___x_2578_; 
v___x_2576_ = lean_array_uget_borrowed(v_as_2566_, v_i_2567_);
v_fst_2577_ = lean_ctor_get(v___x_2576_, 0);
v___x_2578_ = lean_sarray_dec_eq(v_fst_2577_, v_key_2565_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; 
lean_inc(v___x_2576_);
v___x_2579_ = lean_array_push(v_b_2569_, v___x_2576_);
v___y_2571_ = v___x_2579_;
goto v___jp_2570_;
}
else
{
v___y_2571_ = v_b_2569_;
goto v___jp_2570_;
}
}
else
{
return v_b_2569_;
}
v___jp_2570_:
{
size_t v___x_2572_; size_t v___x_2573_; 
v___x_2572_ = ((size_t)1ULL);
v___x_2573_ = lean_usize_add(v_i_2567_, v___x_2572_);
v_i_2567_ = v___x_2573_;
v_b_2569_ = v___y_2571_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0___boxed(lean_object* v_key_2580_, lean_object* v_as_2581_, lean_object* v_i_2582_, lean_object* v_stop_2583_, lean_object* v_b_2584_){
_start:
{
size_t v_i_boxed_2585_; size_t v_stop_boxed_2586_; lean_object* v_res_2587_; 
v_i_boxed_2585_ = lean_unbox_usize(v_i_2582_);
lean_dec(v_i_2582_);
v_stop_boxed_2586_ = lean_unbox_usize(v_stop_2583_);
lean_dec(v_stop_2583_);
v_res_2587_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0(v_key_2580_, v_as_2581_, v_i_boxed_2585_, v_stop_boxed_2586_, v_b_2584_);
lean_dec_ref(v_as_2581_);
lean_dec_ref(v_key_2580_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_eraseEncoded(lean_object* v_query_2588_, lean_object* v_key_2589_){
_start:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; 
v___x_2590_ = lean_unsigned_to_nat(0u);
v___x_2591_ = lean_array_get_size(v_query_2588_);
v___x_2592_ = ((lean_object*)(l_Std_Http_URI_Query_empty___closed__0));
v___x_2593_ = lean_nat_dec_lt(v___x_2590_, v___x_2591_);
if (v___x_2593_ == 0)
{
return v___x_2592_;
}
else
{
size_t v___x_2594_; size_t v___x_2595_; lean_object* v___x_2596_; 
v___x_2594_ = ((size_t)0ULL);
v___x_2595_ = lean_usize_of_nat(v___x_2591_);
v___x_2596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_eraseEncoded_spec__0(v_key_2589_, v_query_2588_, v___x_2594_, v___x_2595_, v___x_2592_);
return v___x_2596_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_eraseEncoded___boxed(lean_object* v_query_2597_, lean_object* v_key_2598_){
_start:
{
lean_object* v_res_2599_; 
v_res_2599_ = l_Std_Http_URI_Query_eraseEncoded(v_query_2597_, v_key_2598_);
lean_dec_ref(v_key_2598_);
lean_dec_ref(v_query_2597_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0(lean_object* v_key_2600_, lean_object* v_as_2601_, size_t v_i_2602_, size_t v_stop_2603_, lean_object* v_b_2604_){
_start:
{
lean_object* v___y_2606_; uint8_t v___x_2610_; 
v___x_2610_ = lean_usize_dec_eq(v_i_2602_, v_stop_2603_);
if (v___x_2610_ == 0)
{
lean_object* v___x_2611_; lean_object* v_fst_2612_; uint8_t v___x_2613_; 
v___x_2611_ = lean_array_uget_borrowed(v_as_2601_, v_i_2602_);
v_fst_2612_ = lean_ctor_get(v___x_2611_, 0);
v___x_2613_ = l_Std_Http_URI_EncodedQueryString_decodesTo___redArg(v_fst_2612_, v_key_2600_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; 
lean_inc(v___x_2611_);
v___x_2614_ = lean_array_push(v_b_2604_, v___x_2611_);
v___y_2606_ = v___x_2614_;
goto v___jp_2605_;
}
else
{
v___y_2606_ = v_b_2604_;
goto v___jp_2605_;
}
}
else
{
return v_b_2604_;
}
v___jp_2605_:
{
size_t v___x_2607_; size_t v___x_2608_; 
v___x_2607_ = ((size_t)1ULL);
v___x_2608_ = lean_usize_add(v_i_2602_, v___x_2607_);
v_i_2602_ = v___x_2608_;
v_b_2604_ = v___y_2606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0___boxed(lean_object* v_key_2615_, lean_object* v_as_2616_, lean_object* v_i_2617_, lean_object* v_stop_2618_, lean_object* v_b_2619_){
_start:
{
size_t v_i_boxed_2620_; size_t v_stop_boxed_2621_; lean_object* v_res_2622_; 
v_i_boxed_2620_ = lean_unbox_usize(v_i_2617_);
lean_dec(v_i_2617_);
v_stop_boxed_2621_ = lean_unbox_usize(v_stop_2618_);
lean_dec(v_stop_2618_);
v_res_2622_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0(v_key_2615_, v_as_2616_, v_i_boxed_2620_, v_stop_boxed_2621_, v_b_2619_);
lean_dec_ref(v_as_2616_);
lean_dec_ref(v_key_2615_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_erase(lean_object* v_query_2623_, lean_object* v_key_2624_){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2625_ = lean_unsigned_to_nat(0u);
v___x_2626_ = lean_array_get_size(v_query_2623_);
v___x_2627_ = ((lean_object*)(l_Std_Http_URI_Query_empty___closed__0));
v___x_2628_ = lean_nat_dec_lt(v___x_2625_, v___x_2626_);
if (v___x_2628_ == 0)
{
return v___x_2627_;
}
else
{
size_t v___x_2629_; size_t v___x_2630_; lean_object* v___x_2631_; 
v___x_2629_ = ((size_t)0ULL);
v___x_2630_ = lean_usize_of_nat(v___x_2626_);
v___x_2631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_URI_Query_erase_spec__0(v_key_2624_, v_query_2623_, v___x_2629_, v___x_2630_, v___x_2627_);
return v___x_2631_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_erase___boxed(lean_object* v_query_2632_, lean_object* v_key_2633_){
_start:
{
lean_object* v_res_2634_; 
v_res_2634_ = l_Std_Http_URI_Query_erase(v_query_2632_, v_key_2633_);
lean_dec_ref(v_key_2633_);
lean_dec_ref(v_query_2632_);
return v_res_2634_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_get(lean_object* v_query_2637_, lean_object* v_key_2638_){
_start:
{
lean_object* v___x_2639_; 
v___x_2639_ = l_Std_Http_URI_Query_find_x3f(v_query_2637_, v_key_2638_);
if (!lean_is_scalar(v___x_2639_))
{
lean_object* v_val_2641_; 
v_val_2641_ = lean_ctor_get(v___x_2639_, 0);
lean_inc(v_val_2641_);
lean_dec_ref_known(v___x_2639_, 1);
if (!lean_is_scalar(v_val_2641_))
{
lean_object* v_val_2643_; lean_object* v___x_2644_; 
v_val_2643_ = lean_ctor_get(v_val_2641_, 0);
lean_inc(v_val_2643_);
lean_dec_ref_known(v_val_2641_, 1);
v___x_2644_ = l_Std_Http_URI_EncodedQueryParam_decode(v_val_2643_);
lean_dec(v_val_2643_);
return v___x_2644_;
}
else
{
lean_object* v___x_2642_; 
v___x_2642_ = ((lean_object*)(l_Std_Http_URI_Query_get___closed__0));
return v___x_2642_;
}
}
else
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_box(0);
return v___x_2640_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_get___boxed(lean_object* v_query_2645_, lean_object* v_key_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_Std_Http_URI_Query_get(v_query_2645_, v_key_2646_);
lean_dec_ref(v_key_2646_);
lean_dec_ref(v_query_2645_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_getD(lean_object* v_query_2648_, lean_object* v_key_2649_, lean_object* v_default_2650_){
_start:
{
lean_object* v___x_2651_; 
v___x_2651_ = l_Std_Http_URI_Query_get(v_query_2648_, v_key_2649_);
if (!lean_is_scalar(v___x_2651_))
{
lean_object* v_val_2652_; 
v_val_2652_ = lean_ctor_get(v___x_2651_, 0);
lean_inc(v_val_2652_);
lean_dec_ref_known(v___x_2651_, 1);
return v_val_2652_;
}
else
{
lean_inc_ref(v_default_2650_);
return v_default_2650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_getD___boxed(lean_object* v_query_2653_, lean_object* v_key_2654_, lean_object* v_default_2655_){
_start:
{
lean_object* v_res_2656_; 
v_res_2656_ = l_Std_Http_URI_Query_getD(v_query_2653_, v_key_2654_, v_default_2655_);
lean_dec_ref(v_default_2655_);
lean_dec_ref(v_key_2654_);
lean_dec_ref(v_query_2653_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_set(lean_object* v_query_2657_, lean_object* v_key_2658_, lean_object* v_value_2659_){
_start:
{
lean_object* v___x_2660_; lean_object* v___x_2661_; 
v___x_2660_ = l_Std_Http_URI_Query_erase(v_query_2657_, v_key_2658_);
v___x_2661_ = l_Std_Http_URI_Query_insert(v___x_2660_, v_key_2658_, v_value_2659_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_set___boxed(lean_object* v_query_2662_, lean_object* v_key_2663_, lean_object* v_value_2664_){
_start:
{
lean_object* v_res_2665_; 
v_res_2665_ = l_Std_Http_URI_Query_set(v_query_2662_, v_key_2663_, v_value_2664_);
lean_dec_ref(v_query_2662_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0(size_t v_sz_2666_, size_t v_i_2667_, lean_object* v_bs_2668_){
_start:
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_usize_dec_lt(v_i_2667_, v_sz_2666_);
if (v___x_2669_ == 0)
{
return v_bs_2668_;
}
else
{
lean_object* v_v_2670_; lean_object* v_fst_2671_; lean_object* v_snd_2672_; lean_object* v___x_2673_; lean_object* v_bs_x27_2674_; lean_object* v___x_2675_; size_t v___x_2676_; size_t v___x_2677_; lean_object* v___x_2678_; 
v_v_2670_ = lean_array_uget_borrowed(v_bs_2668_, v_i_2667_);
v_fst_2671_ = lean_ctor_get(v_v_2670_, 0);
lean_inc(v_fst_2671_);
v_snd_2672_ = lean_ctor_get(v_v_2670_, 1);
lean_inc(v_snd_2672_);
v___x_2673_ = lean_unsigned_to_nat(0u);
v_bs_x27_2674_ = lean_array_uset(v_bs_2668_, v_i_2667_, v___x_2673_);
v___x_2675_ = l_Std_Http_URI_Query_formatQueryParam(v_fst_2671_, v_snd_2672_);
v___x_2676_ = ((size_t)1ULL);
v___x_2677_ = lean_usize_add(v_i_2667_, v___x_2676_);
v___x_2678_ = lean_array_uset(v_bs_x27_2674_, v_i_2667_, v___x_2675_);
v_i_2667_ = v___x_2677_;
v_bs_2668_ = v___x_2678_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0___boxed(lean_object* v_sz_2680_, lean_object* v_i_2681_, lean_object* v_bs_2682_){
_start:
{
size_t v_sz_boxed_2683_; size_t v_i_boxed_2684_; lean_object* v_res_2685_; 
v_sz_boxed_2683_ = lean_unbox_usize(v_sz_2680_);
lean_dec(v_sz_2680_);
v_i_boxed_2684_ = lean_unbox_usize(v_i_2681_);
lean_dec(v_i_2681_);
v_res_2685_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0(v_sz_boxed_2683_, v_i_boxed_2684_, v_bs_2682_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_toRawString(lean_object* v_query_2687_){
_start:
{
size_t v_sz_2688_; size_t v___x_2689_; lean_object* v_params_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
v_sz_2688_ = lean_array_size(v_query_2687_);
v___x_2689_ = ((size_t)0ULL);
v_params_2690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Query_toRawString_spec__0(v_sz_2688_, v___x_2689_, v_query_2687_);
v___x_2691_ = ((lean_object*)(l_Std_Http_URI_Query_toRawString___closed__0));
v___x_2692_ = lean_array_to_list(v_params_2690_);
v___x_2693_ = l_String_intercalate(v___x_2691_, v___x_2692_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instSingletonProdString___lam__0(lean_object* v_x_2695_){
_start:
{
lean_object* v_fst_2696_; lean_object* v_snd_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; 
v_fst_2696_ = lean_ctor_get(v_x_2695_, 0);
lean_inc(v_fst_2696_);
v_snd_2697_ = lean_ctor_get(v_x_2695_, 1);
lean_inc(v_snd_2697_);
lean_dec_ref(v_x_2695_);
v___x_2698_ = ((lean_object*)(l_Std_Http_URI_Query_empty));
v___x_2699_ = l_Std_Http_URI_Query_insert(v___x_2698_, v_fst_2696_, v_snd_2697_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instInsertProdString___lam__0(lean_object* v_x_2702_, lean_object* v_q_2703_){
_start:
{
lean_object* v_fst_2704_; lean_object* v_snd_2705_; lean_object* v___x_2706_; 
v_fst_2704_ = lean_ctor_get(v_x_2702_, 0);
lean_inc(v_fst_2704_);
v_snd_2705_ = lean_ctor_get(v_x_2702_, 1);
lean_inc(v_snd_2705_);
lean_dec_ref(v_x_2702_);
v___x_2706_ = l_Std_Http_URI_Query_insert(v_q_2703_, v_fst_2704_, v_snd_2705_);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instToString___lam__0(lean_object* v_x_2709_){
_start:
{
lean_object* v_fst_2710_; lean_object* v_snd_2711_; lean_object* v___x_2712_; 
v_fst_2710_ = lean_ctor_get(v_x_2709_, 0);
lean_inc(v_fst_2710_);
v_snd_2711_ = lean_ctor_get(v_x_2709_, 1);
lean_inc(v_snd_2711_);
lean_dec_ref(v_x_2709_);
v___x_2712_ = l_Std_Http_URI_Query_formatQueryParam(v_fst_2710_, v_snd_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_instToString___lam__1(lean_object* v___f_2714_, lean_object* v_q_2715_){
_start:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v___x_2716_ = lean_array_get_size(v_q_2715_);
v___x_2717_ = lean_unsigned_to_nat(0u);
v___x_2718_ = lean_nat_dec_eq(v___x_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v_encodedParams_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2719_ = lean_array_to_list(v_q_2715_);
v___x_2720_ = lean_box(0);
v_encodedParams_2721_ = l_List_mapTR_loop___redArg(v___f_2714_, v___x_2719_, v___x_2720_);
v___x_2722_ = ((lean_object*)(l_Std_Http_URI_Query_instToString___lam__1___closed__0));
v___x_2723_ = ((lean_object*)(l_Std_Http_URI_Query_toRawString___closed__0));
v___x_2724_ = l_String_intercalate(v___x_2723_, v_encodedParams_2721_);
v___x_2725_ = lean_string_append(v___x_2722_, v___x_2724_);
lean_dec_ref(v___x_2724_);
return v___x_2725_;
}
else
{
lean_object* v___x_2726_; 
lean_dec_ref(v_q_2715_);
lean_dec_ref(v___f_2714_);
v___x_2726_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
return v___x_2726_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Std_Http_URI_Query_formatOption_spec__0(lean_object* v_a_2731_, lean_object* v_a_2732_){
_start:
{
if (!lean_is_scalar(v_a_2731_))
{
lean_object* v_head_2734_; lean_object* v_tail_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2746_; 
v_head_2734_ = lean_ctor_get(v_a_2731_, 0);
v_tail_2735_ = lean_ctor_get(v_a_2731_, 1);
v_isSharedCheck_2746_ = !lean_is_exclusive(v_a_2731_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2737_ = v_a_2731_;
v_isShared_2738_ = v_isSharedCheck_2746_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_tail_2735_);
lean_inc(v_head_2734_);
lean_dec(v_a_2731_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2746_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v_fst_2739_; lean_object* v_snd_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; 
v_fst_2739_ = lean_ctor_get(v_head_2734_, 0);
lean_inc(v_fst_2739_);
v_snd_2740_ = lean_ctor_get(v_head_2734_, 1);
lean_inc(v_snd_2740_);
lean_dec(v_head_2734_);
v___x_2741_ = l_Std_Http_URI_Query_formatQueryParam(v_fst_2739_, v_snd_2740_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 1, v_a_2732_);
lean_ctor_set(v___x_2737_, 0, v___x_2741_);
v___x_2743_ = v___x_2737_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_a_2732_);
v___x_2743_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
v_a_2731_ = v_tail_2735_;
v_a_2732_ = v___x_2743_;
goto _start;
}
}
}
else
{
lean_object* v___x_2733_; 
v___x_2733_ = l_List_reverse___redArg(v_a_2732_);
return v___x_2733_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Query_formatOption(lean_object* v_x_2747_){
_start:
{
if (!lean_is_scalar(v_x_2747_))
{
lean_object* v_val_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; uint8_t v___x_2752_; 
v_val_2749_ = lean_ctor_get(v_x_2747_, 0);
lean_inc(v_val_2749_);
lean_dec_ref_known(v_x_2747_, 1);
v___x_2750_ = lean_array_get_size(v_val_2749_);
v___x_2751_ = lean_unsigned_to_nat(0u);
v___x_2752_ = lean_nat_dec_eq(v___x_2750_, v___x_2751_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v_encodedParams_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2753_ = lean_array_to_list(v_val_2749_);
v___x_2754_ = lean_box(0);
v_encodedParams_2755_ = l_List_mapTR_loop___at___00Std_Http_URI_Query_formatOption_spec__0(v___x_2753_, v___x_2754_);
v___x_2756_ = ((lean_object*)(l_Std_Http_URI_Query_instToString___lam__1___closed__0));
v___x_2757_ = ((lean_object*)(l_Std_Http_URI_Query_toRawString___closed__0));
v___x_2758_ = l_String_intercalate(v___x_2757_, v_encodedParams_2755_);
v___x_2759_ = lean_string_append(v___x_2756_, v___x_2758_);
lean_dec_ref(v___x_2758_);
return v___x_2759_;
}
else
{
lean_object* v___x_2760_; 
lean_dec(v_val_2749_);
v___x_2760_ = ((lean_object*)(l_Std_Http_URI_Query_instToString___lam__1___closed__0));
return v___x_2760_;
}
}
else
{
lean_object* v___x_2748_; 
v___x_2748_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
return v___x_2748_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0(lean_object* v_x_2761_, lean_object* v_x_2762_){
_start:
{
if (!lean_is_scalar(v_x_2761_))
{
lean_object* v_val_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
v_val_2764_ = lean_ctor_get(v_x_2761_, 0);
lean_inc(v_val_2764_);
lean_dec_ref_known(v_x_2761_, 1);
v___x_2765_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_2766_ = l_Std_Http_URI_instReprAuthority_repr___redArg(v_val_2764_);
v___x_2767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2765_);
lean_ctor_set(v___x_2767_, 1, v___x_2766_);
v___x_2768_ = l_Repr_addAppParen(v___x_2767_, v_x_2762_);
return v___x_2768_;
}
else
{
lean_object* v___x_2763_; 
v___x_2763_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_2763_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0___boxed(lean_object* v_x_2769_, lean_object* v_x_2770_){
_start:
{
lean_object* v_res_2771_; 
v_res_2771_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0(v_x_2769_, v_x_2770_);
lean_dec(v_x_2770_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(lean_object* v_x_2772_, lean_object* v_x_2773_){
_start:
{
if (!lean_is_scalar(v_x_2772_))
{
lean_object* v_val_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; 
v_val_2775_ = lean_ctor_get(v_x_2772_, 0);
lean_inc(v_val_2775_);
lean_dec_ref_known(v_x_2772_, 1);
v___x_2776_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_2777_ = l_Array_repr___at___00Std_Http_URI_instReprQuery_spec__0(v_val_2775_);
v___x_2778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2776_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
v___x_2779_ = l_Repr_addAppParen(v___x_2778_, v_x_2773_);
return v___x_2779_;
}
else
{
lean_object* v___x_2774_; 
v___x_2774_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_2774_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1___boxed(lean_object* v_x_2780_, lean_object* v_x_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(v_x_2780_, v_x_2781_);
lean_dec(v_x_2781_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2(lean_object* v_x_2783_, lean_object* v_x_2784_){
_start:
{
if (!lean_is_scalar(v_x_2783_))
{
lean_object* v_val_2786_; lean_object* v___x_2788_; uint8_t v_isShared_2789_; uint8_t v_isSharedCheck_2797_; 
v_val_2786_ = lean_ctor_get(v_x_2783_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v_x_2783_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2788_ = v_x_2783_;
v_isShared_2789_ = v_isSharedCheck_2797_;
goto v_resetjp_2787_;
}
else
{
lean_inc(v_val_2786_);
lean_dec(v_x_2783_);
v___x_2788_ = lean_box(0);
v_isShared_2789_ = v_isSharedCheck_2797_;
goto v_resetjp_2787_;
}
v_resetjp_2787_:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2793_; 
v___x_2790_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__3));
v___x_2791_ = l_String_quote(v_val_2786_);
if (v_isShared_2789_ == 0)
{
lean_ctor_set_tag(v___x_2788_, 3);
lean_ctor_set(v___x_2788_, 0, v___x_2791_);
v___x_2793_ = v___x_2788_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2791_);
v___x_2793_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2790_);
lean_ctor_set(v___x_2794_, 1, v___x_2793_);
v___x_2795_ = l_Repr_addAppParen(v___x_2794_, v_x_2784_);
return v___x_2795_;
}
}
}
else
{
lean_object* v___x_2785_; 
v___x_2785_ = ((lean_object*)(l_Option_repr___at___00Std_Http_URI_instReprUserInfo_repr_spec__0___closed__1));
return v___x_2785_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2___boxed(lean_object* v_x_2798_, lean_object* v_x_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2(v_x_2798_, v_x_2799_);
lean_dec(v_x_2799_);
return v_res_2800_;
}
}
static lean_object* _init_l_Std_Http_instReprURI_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___x_2810_ = lean_unsigned_to_nat(10u);
v___x_2811_ = lean_nat_to_int(v___x_2810_);
return v___x_2811_;
}
}
static lean_object* _init_l_Std_Http_instReprURI_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2815_ = lean_unsigned_to_nat(13u);
v___x_2816_ = lean_nat_to_int(v___x_2815_);
return v___x_2816_;
}
}
static lean_object* _init_l_Std_Http_instReprURI_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_2823_; lean_object* v___x_2824_; 
v___x_2823_ = lean_unsigned_to_nat(9u);
v___x_2824_ = lean_nat_to_int(v___x_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr___redArg(lean_object* v_x_2828_){
_start:
{
lean_object* v_scheme_2829_; lean_object* v_authority_2830_; lean_object* v_path_2831_; lean_object* v_query_2832_; lean_object* v_fragment_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
v_scheme_2829_ = lean_ctor_get(v_x_2828_, 0);
lean_inc_ref(v_scheme_2829_);
v_authority_2830_ = lean_ctor_get(v_x_2828_, 1);
lean_inc(v_authority_2830_);
v_path_2831_ = lean_ctor_get(v_x_2828_, 2);
lean_inc_ref(v_path_2831_);
v_query_2832_ = lean_ctor_get(v_x_2828_, 3);
lean_inc(v_query_2832_);
v_fragment_2833_ = lean_ctor_get(v_x_2828_, 4);
lean_inc(v_fragment_2833_);
lean_dec_ref(v_x_2828_);
v___x_2834_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_2835_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__3));
v___x_2836_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__4, &l_Std_Http_instReprURI_repr___redArg___closed__4_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__4);
v___x_2837_ = l_String_quote(v_scheme_2829_);
v___x_2838_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2838_, 0, v___x_2837_);
v___x_2839_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2836_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
v___x_2840_ = 0;
v___x_2841_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2841_, 0, v___x_2839_);
lean_ctor_set_uint8(v___x_2841_, sizeof(void*)*1, v___x_2840_);
v___x_2842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2835_);
lean_ctor_set(v___x_2842_, 1, v___x_2841_);
v___x_2843_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_2844_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2842_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
v___x_2845_ = lean_box(1);
v___x_2846_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2844_);
lean_ctor_set(v___x_2846_, 1, v___x_2845_);
v___x_2847_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__6));
v___x_2848_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2848_, 0, v___x_2846_);
lean_ctor_set(v___x_2848_, 1, v___x_2847_);
v___x_2849_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2848_);
lean_ctor_set(v___x_2849_, 1, v___x_2834_);
v___x_2850_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__7, &l_Std_Http_instReprURI_repr___redArg___closed__7_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__7);
v___x_2851_ = lean_unsigned_to_nat(0u);
v___x_2852_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0(v_authority_2830_, v___x_2851_);
v___x_2853_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2850_);
lean_ctor_set(v___x_2853_, 1, v___x_2852_);
v___x_2854_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2854_, 0, v___x_2853_);
lean_ctor_set_uint8(v___x_2854_, sizeof(void*)*1, v___x_2840_);
v___x_2855_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2855_, 0, v___x_2849_);
lean_ctor_set(v___x_2855_, 1, v___x_2854_);
v___x_2856_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
lean_ctor_set(v___x_2856_, 1, v___x_2843_);
v___x_2857_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2856_);
lean_ctor_set(v___x_2857_, 1, v___x_2845_);
v___x_2858_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__9));
v___x_2859_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2859_, 0, v___x_2857_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
v___x_2860_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set(v___x_2860_, 1, v___x_2834_);
v___x_2861_ = lean_obj_once(&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6, &l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6_once, _init_l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6);
v___x_2862_ = l_Std_Http_URI_instReprPath_repr___redArg(v_path_2831_);
v___x_2863_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___x_2861_);
lean_ctor_set(v___x_2863_, 1, v___x_2862_);
v___x_2864_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2864_, 0, v___x_2863_);
lean_ctor_set_uint8(v___x_2864_, sizeof(void*)*1, v___x_2840_);
v___x_2865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2860_);
lean_ctor_set(v___x_2865_, 1, v___x_2864_);
v___x_2866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2865_);
lean_ctor_set(v___x_2866_, 1, v___x_2843_);
v___x_2867_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2867_, 0, v___x_2866_);
lean_ctor_set(v___x_2867_, 1, v___x_2845_);
v___x_2868_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__11));
v___x_2869_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2869_, 0, v___x_2867_);
lean_ctor_set(v___x_2869_, 1, v___x_2868_);
v___x_2870_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2869_);
lean_ctor_set(v___x_2870_, 1, v___x_2834_);
v___x_2871_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__12, &l_Std_Http_instReprURI_repr___redArg___closed__12_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__12);
v___x_2872_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(v_query_2832_, v___x_2851_);
v___x_2873_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2871_);
lean_ctor_set(v___x_2873_, 1, v___x_2872_);
v___x_2874_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2874_, 0, v___x_2873_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*1, v___x_2840_);
v___x_2875_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2870_);
lean_ctor_set(v___x_2875_, 1, v___x_2874_);
v___x_2876_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2875_);
lean_ctor_set(v___x_2876_, 1, v___x_2843_);
v___x_2877_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2876_);
lean_ctor_set(v___x_2877_, 1, v___x_2845_);
v___x_2878_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__14));
v___x_2879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2877_);
lean_ctor_set(v___x_2879_, 1, v___x_2878_);
v___x_2880_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2880_, 0, v___x_2879_);
lean_ctor_set(v___x_2880_, 1, v___x_2834_);
v___x_2881_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7);
v___x_2882_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2(v_fragment_2833_, v___x_2851_);
v___x_2883_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2883_, 0, v___x_2881_);
lean_ctor_set(v___x_2883_, 1, v___x_2882_);
v___x_2884_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2884_, 0, v___x_2883_);
lean_ctor_set_uint8(v___x_2884_, sizeof(void*)*1, v___x_2840_);
v___x_2885_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2880_);
lean_ctor_set(v___x_2885_, 1, v___x_2884_);
v___x_2886_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_2887_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_2888_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2888_, 0, v___x_2887_);
lean_ctor_set(v___x_2888_, 1, v___x_2885_);
v___x_2889_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_2890_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2888_);
lean_ctor_set(v___x_2890_, 1, v___x_2889_);
v___x_2891_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2886_);
lean_ctor_set(v___x_2891_, 1, v___x_2890_);
v___x_2892_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2892_, 0, v___x_2891_);
lean_ctor_set_uint8(v___x_2892_, sizeof(void*)*1, v___x_2840_);
return v___x_2892_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr(lean_object* v_x_2893_, lean_object* v_prec_2894_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l_Std_Http_instReprURI_repr___redArg(v_x_2893_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprURI_repr___boxed(lean_object* v_x_2896_, lean_object* v_prec_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Std_Http_instReprURI_repr(v_x_2896_, v_prec_2897_);
lean_dec(v_prec_2897_);
return v_res_2898_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0(lean_object* v_x_2907_, lean_object* v_x_2908_){
_start:
{
if (!lean_is_scalar(v_x_2907_))
{
if (!lean_is_scalar(v_x_2908_))
{
lean_object* v_val_2912_; lean_object* v_val_2913_; uint8_t v___x_2914_; 
v_val_2912_ = lean_ctor_get(v_x_2907_, 0);
v_val_2913_ = lean_ctor_get(v_x_2908_, 0);
v___x_2914_ = l_Std_Http_URI_instBEqAuthority_beq(v_val_2912_, v_val_2913_);
return v___x_2914_;
}
else
{
uint8_t v___x_2911_; 
v___x_2911_ = 0;
return v___x_2911_;
}
}
else
{
if (!lean_is_scalar(v_x_2908_))
{
uint8_t v___x_2910_; 
v___x_2910_ = 0;
return v___x_2910_;
}
else
{
uint8_t v___x_2909_; 
v___x_2909_ = 1;
return v___x_2909_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0___boxed(lean_object* v_x_2915_, lean_object* v_x_2916_){
_start:
{
uint8_t v_res_2917_; lean_object* v_r_2918_; 
v_res_2917_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0(v_x_2915_, v_x_2916_);
lean_dec(v_x_2916_);
lean_dec(v_x_2915_);
v_r_2918_ = lean_box(v_res_2917_);
return v_r_2918_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1(lean_object* v_x_2919_, lean_object* v_x_2920_){
_start:
{
if (!lean_is_scalar(v_x_2919_))
{
if (!lean_is_scalar(v_x_2920_))
{
lean_object* v_val_2924_; lean_object* v_val_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; uint8_t v___x_2928_; 
v_val_2924_ = lean_ctor_get(v_x_2919_, 0);
v_val_2925_ = lean_ctor_get(v_x_2920_, 0);
v___x_2926_ = lean_array_get_size(v_val_2924_);
v___x_2927_ = lean_array_get_size(v_val_2925_);
v___x_2928_ = lean_nat_dec_eq(v___x_2926_, v___x_2927_);
if (v___x_2928_ == 0)
{
return v___x_2928_;
}
else
{
uint8_t v___x_2929_; 
v___x_2929_ = l_Array_isEqvAux___at___00Std_Http_URI_instBEqQuery_spec__1___redArg(v_val_2924_, v_val_2925_, v___x_2926_);
return v___x_2929_;
}
}
else
{
uint8_t v___x_2923_; 
v___x_2923_ = 0;
return v___x_2923_;
}
}
else
{
if (!lean_is_scalar(v_x_2920_))
{
uint8_t v___x_2922_; 
v___x_2922_ = 0;
return v___x_2922_;
}
else
{
uint8_t v___x_2921_; 
v___x_2921_ = 1;
return v___x_2921_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1___boxed(lean_object* v_x_2930_, lean_object* v_x_2931_){
_start:
{
uint8_t v_res_2932_; lean_object* v_r_2933_; 
v_res_2932_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1(v_x_2930_, v_x_2931_);
lean_dec(v_x_2931_);
lean_dec(v_x_2930_);
v_r_2933_ = lean_box(v_res_2932_);
return v_r_2933_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2(lean_object* v_x_2934_, lean_object* v_x_2935_){
_start:
{
if (!lean_is_scalar(v_x_2934_))
{
if (!lean_is_scalar(v_x_2935_))
{
lean_object* v_val_2939_; lean_object* v_val_2940_; uint8_t v___x_2941_; 
v_val_2939_ = lean_ctor_get(v_x_2934_, 0);
v_val_2940_ = lean_ctor_get(v_x_2935_, 0);
v___x_2941_ = lean_string_dec_eq(v_val_2939_, v_val_2940_);
return v___x_2941_;
}
else
{
uint8_t v___x_2938_; 
v___x_2938_ = 0;
return v___x_2938_;
}
}
else
{
if (!lean_is_scalar(v_x_2935_))
{
uint8_t v___x_2937_; 
v___x_2937_ = 0;
return v___x_2937_;
}
else
{
uint8_t v___x_2936_; 
v___x_2936_ = 1;
return v___x_2936_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2___boxed(lean_object* v_x_2942_, lean_object* v_x_2943_){
_start:
{
uint8_t v_res_2944_; lean_object* v_r_2945_; 
v_res_2944_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2(v_x_2942_, v_x_2943_);
lean_dec(v_x_2943_);
lean_dec(v_x_2942_);
v_r_2945_ = lean_box(v_res_2944_);
return v_r_2945_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_instBEqURI_beq(lean_object* v_x_2946_, lean_object* v_x_2947_){
_start:
{
lean_object* v_scheme_2948_; lean_object* v_authority_2949_; lean_object* v_path_2950_; lean_object* v_query_2951_; lean_object* v_fragment_2952_; lean_object* v_scheme_2953_; lean_object* v_authority_2954_; lean_object* v_path_2955_; lean_object* v_query_2956_; lean_object* v_fragment_2957_; uint8_t v___x_2958_; 
v_scheme_2948_ = lean_ctor_get(v_x_2946_, 0);
v_authority_2949_ = lean_ctor_get(v_x_2946_, 1);
v_path_2950_ = lean_ctor_get(v_x_2946_, 2);
v_query_2951_ = lean_ctor_get(v_x_2946_, 3);
v_fragment_2952_ = lean_ctor_get(v_x_2946_, 4);
v_scheme_2953_ = lean_ctor_get(v_x_2947_, 0);
v_authority_2954_ = lean_ctor_get(v_x_2947_, 1);
v_path_2955_ = lean_ctor_get(v_x_2947_, 2);
v_query_2956_ = lean_ctor_get(v_x_2947_, 3);
v_fragment_2957_ = lean_ctor_get(v_x_2947_, 4);
v___x_2958_ = lean_string_dec_eq(v_scheme_2948_, v_scheme_2953_);
if (v___x_2958_ == 0)
{
return v___x_2958_;
}
else
{
uint8_t v___x_2959_; 
v___x_2959_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0(v_authority_2949_, v_authority_2954_);
if (v___x_2959_ == 0)
{
return v___x_2959_;
}
else
{
uint8_t v___x_2960_; 
v___x_2960_ = l_Std_Http_URI_instBEqPath_beq(v_path_2950_, v_path_2955_);
if (v___x_2960_ == 0)
{
return v___x_2960_;
}
else
{
uint8_t v___x_2961_; 
v___x_2961_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1(v_query_2951_, v_query_2956_);
if (v___x_2961_ == 0)
{
return v___x_2961_;
}
else
{
uint8_t v___x_2962_; 
v___x_2962_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2(v_fragment_2952_, v_fragment_2957_);
return v___x_2962_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instBEqURI_beq___boxed(lean_object* v_x_2963_, lean_object* v_x_2964_){
_start:
{
uint8_t v_res_2965_; lean_object* v_r_2966_; 
v_res_2965_ = l_Std_Http_instBEqURI_beq(v_x_2963_, v_x_2964_);
lean_dec_ref(v_x_2964_);
lean_dec_ref(v_x_2963_);
v_r_2966_ = lean_box(v_res_2965_);
return v_r_2966_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instToStringURI___lam__0(lean_object* v_uri_2971_){
_start:
{
lean_object* v_scheme_2972_; lean_object* v_authority_2973_; lean_object* v_path_2974_; lean_object* v_query_2975_; lean_object* v_fragment_2976_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2989_; uint8_t v___y_2990_; lean_object* v___y_3001_; 
v_scheme_2972_ = lean_ctor_get(v_uri_2971_, 0);
lean_inc_ref(v_scheme_2972_);
v_authority_2973_ = lean_ctor_get(v_uri_2971_, 1);
lean_inc(v_authority_2973_);
v_path_2974_ = lean_ctor_get(v_uri_2971_, 2);
lean_inc_ref(v_path_2974_);
v_query_2975_ = lean_ctor_get(v_uri_2971_, 3);
lean_inc(v_query_2975_);
v_fragment_2976_ = lean_ctor_get(v_uri_2971_, 4);
lean_inc(v_fragment_2976_);
lean_dec_ref(v_uri_2971_);
if (!lean_is_scalar(v_authority_2973_))
{
lean_object* v_val_3005_; lean_object* v_userInfo_3006_; lean_object* v_host_3007_; lean_object* v_port_3008_; lean_object* v___x_3009_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3028_; 
v_val_3005_ = lean_ctor_get(v_authority_2973_, 0);
v_userInfo_3006_ = lean_ctor_get(v_val_3005_, 0);
v_host_3007_ = lean_ctor_get(v_val_3005_, 1);
v_port_3008_ = lean_ctor_get(v_val_3005_, 2);
v___x_3009_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
if (!lean_is_scalar(v_userInfo_3006_))
{
lean_object* v_val_3040_; lean_object* v_password_3041_; 
v_val_3040_ = lean_ctor_get(v_userInfo_3006_, 0);
v_password_3041_ = lean_ctor_get(v_val_3040_, 1);
if (!lean_is_scalar(v_password_3041_))
{
lean_object* v_username_3046_; lean_object* v_val_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v_username_3046_ = lean_ctor_get(v_val_3040_, 0);
v_val_3047_ = lean_ctor_get(v_password_3041_, 0);
lean_inc_ref(v_username_3046_);
v___x_3048_ = lean_string_from_utf8_unchecked(v_username_3046_);
v___x_3049_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_3050_ = lean_string_append(v___x_3048_, v___x_3049_);
lean_inc(v_val_3047_);
v___x_3051_ = lean_string_from_utf8_unchecked(v_val_3047_);
v___x_3052_ = lean_string_append(v___x_3050_, v___x_3051_);
lean_dec_ref(v___x_3051_);
v___x_3053_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_3054_ = lean_string_append(v___x_3052_, v___x_3053_);
v___y_3028_ = v___x_3054_;
goto v___jp_3027_;
}
else
{
lean_object* v_username_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v_username_3042_ = lean_ctor_get(v_val_3040_, 0);
lean_inc_ref(v_username_3042_);
v___x_3043_ = lean_string_from_utf8_unchecked(v_username_3042_);
v___x_3044_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_3045_ = lean_string_append(v___x_3043_, v___x_3044_);
v___y_3028_ = v___x_3045_;
goto v___jp_3027_;
}
}
else
{
lean_object* v___x_3039_; 
v___x_3039_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3028_ = v___x_3039_;
goto v___jp_3027_;
}
v___jp_3010_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = lean_string_append(v___y_3011_, v___y_3012_);
lean_dec_ref(v___y_3012_);
v___x_3015_ = lean_string_append(v___x_3014_, v___y_3013_);
lean_dec_ref(v___y_3013_);
v___x_3016_ = lean_string_append(v___x_3009_, v___x_3015_);
lean_dec_ref(v___x_3015_);
v___y_3001_ = v___x_3016_;
goto v___jp_3000_;
}
v___jp_3017_:
{
if (!lean_is_scalar(v_port_3008_))
{
uint16_t v_port_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
v_port_3022_ = lean_ctor_get_uint16(v_port_3008_, 0);
v___x_3023_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_3024_ = lean_uint16_to_nat(v_port_3022_);
v___x_3025_ = l_Nat_reprFast(v___x_3024_);
v___x_3026_ = lean_string_append(v___x_3023_, v___x_3025_);
lean_dec_ref(v___x_3025_);
v___y_3011_ = v___y_3018_;
v___y_3012_ = v___y_3019_;
v___y_3013_ = v___x_3026_;
goto v___jp_3010_;
}
else
switch(lean_unbox(v_port_3008_))
{
case 0:
{
lean_object* v___x_3020_; 
v___x_3020_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3011_ = v___y_3018_;
v___y_3012_ = v___y_3019_;
v___y_3013_ = v___x_3020_;
goto v___jp_3010_;
}
case 1:
{
lean_object* v___x_3021_; 
v___x_3021_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_3011_ = v___y_3018_;
v___y_3012_ = v___y_3019_;
v___y_3013_ = v___x_3021_;
goto v___jp_3010_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3027_:
{
switch(lean_obj_tag(v_host_3007_))
{
case 0:
{
lean_object* v_name_3029_; 
v_name_3029_ = lean_ctor_get(v_host_3007_, 0);
lean_inc_ref(v_name_3029_);
v___y_3018_ = v___y_3028_;
v___y_3019_ = v_name_3029_;
goto v___jp_3017_;
}
case 1:
{
lean_object* v_ipv4_3030_; lean_object* v___x_3031_; 
v_ipv4_3030_ = lean_ctor_get(v_host_3007_, 0);
v___x_3031_ = lean_uv_ntop_v4(v_ipv4_3030_);
v___y_3018_ = v___y_3028_;
v___y_3019_ = v___x_3031_;
goto v___jp_3017_;
}
case 2:
{
lean_object* v_ipv6_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
v_ipv6_3032_ = lean_ctor_get(v_host_3007_, 0);
v___x_3033_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_3034_ = lean_uv_ntop_v6(v_ipv6_3032_);
v___x_3035_ = lean_string_append(v___x_3033_, v___x_3034_);
lean_dec_ref(v___x_3034_);
v___x_3036_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_3037_ = lean_string_append(v___x_3035_, v___x_3036_);
v___y_3018_ = v___y_3028_;
v___y_3019_ = v___x_3037_;
goto v___jp_3017_;
}
case 3:
{
lean_object* v___x_3038_; 
v___x_3038_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3018_ = v___y_3028_;
v___y_3019_ = v___x_3038_;
goto v___jp_3017_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3004_; 
v___x_3004_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3001_ = v___x_3004_;
goto v___jp_3000_;
}
v___jp_2977_:
{
lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2982_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_2983_ = lean_string_append(v_scheme_2972_, v___x_2982_);
v___x_2984_ = lean_string_append(v___x_2983_, v___y_2979_);
lean_dec_ref(v___y_2979_);
v___x_2985_ = lean_string_append(v___x_2984_, v___y_2980_);
lean_dec_ref(v___y_2980_);
v___x_2986_ = lean_string_append(v___x_2985_, v___y_2978_);
lean_dec_ref(v___y_2978_);
v___x_2987_ = lean_string_append(v___x_2986_, v___y_2981_);
lean_dec_ref(v___y_2981_);
return v___x_2987_;
}
v___jp_2988_:
{
uint8_t v___x_2991_; lean_object* v_pathPart_2992_; lean_object* v_queryPart_2993_; 
v___x_2991_ = 1;
v_pathPart_2992_ = l_Std_Http_URI_Path_render(v_path_2974_, v___y_2990_, v___x_2991_);
v_queryPart_2993_ = l_Std_Http_URI_Query_formatOption(v_query_2975_);
if (!lean_is_scalar(v_fragment_2976_))
{
lean_object* v_val_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v_val_2995_ = lean_ctor_get(v_fragment_2976_, 0);
lean_inc(v_val_2995_);
lean_dec_ref_known(v_fragment_2976_, 1);
v___x_2996_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__0));
v___x_2997_ = l_Std_Http_URI_EncodedFragment_encode(v_val_2995_);
v___x_2998_ = lean_string_from_utf8_unchecked(v___x_2997_);
v___x_2999_ = lean_string_append(v___x_2996_, v___x_2998_);
lean_dec_ref(v___x_2998_);
v___y_2978_ = v_queryPart_2993_;
v___y_2979_ = v___y_2989_;
v___y_2980_ = v_pathPart_2992_;
v___y_2981_ = v___x_2999_;
goto v___jp_2977_;
}
else
{
lean_object* v___x_2994_; 
v___x_2994_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_2978_ = v_queryPart_2993_;
v___y_2979_ = v___y_2989_;
v___y_2980_ = v_pathPart_2992_;
v___y_2981_ = v___x_2994_;
goto v___jp_2977_;
}
}
v___jp_3000_:
{
if (!lean_is_scalar(v_authority_2973_))
{
uint8_t v___x_3003_; 
lean_dec_ref_known(v_authority_2973_, 1);
v___x_3003_ = 1;
v___y_2989_ = v___y_3001_;
v___y_2990_ = v___x_3003_;
goto v___jp_2988_;
}
else
{
uint8_t v___x_3002_; 
v___x_3002_ = 0;
v___y_2989_ = v___y_3001_;
v___y_2990_ = v___x_3002_;
goto v___jp_2988_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setScheme_x3f(lean_object* v_b_3066_, lean_object* v_scheme_3067_){
_start:
{
lean_object* v___x_3068_; 
v___x_3068_ = l_Std_Http_URI_Scheme_ofString_x3f(v_scheme_3067_);
if (!lean_is_scalar(v___x_3068_))
{
lean_object* v_userInfo_3070_; lean_object* v_host_3071_; lean_object* v_port_3072_; lean_object* v_pathSegments_3073_; lean_object* v_query_3074_; lean_object* v_fragment_3075_; lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3083_; 
v_userInfo_3070_ = lean_ctor_get(v_b_3066_, 1);
v_host_3071_ = lean_ctor_get(v_b_3066_, 2);
v_port_3072_ = lean_ctor_get(v_b_3066_, 3);
v_pathSegments_3073_ = lean_ctor_get(v_b_3066_, 4);
v_query_3074_ = lean_ctor_get(v_b_3066_, 5);
v_fragment_3075_ = lean_ctor_get(v_b_3066_, 6);
v_isSharedCheck_3083_ = !lean_is_exclusive(v_b_3066_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; 
v_unused_3084_ = lean_ctor_get(v_b_3066_, 0);
lean_dec(v_unused_3084_);
v___x_3077_ = v_b_3066_;
v_isShared_3078_ = v_isSharedCheck_3083_;
goto v_resetjp_3076_;
}
else
{
lean_inc(v_fragment_3075_);
lean_inc(v_query_3074_);
lean_inc(v_pathSegments_3073_);
lean_inc(v_port_3072_);
lean_inc(v_host_3071_);
lean_inc(v_userInfo_3070_);
lean_dec(v_b_3066_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3083_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
lean_object* v___x_3080_; 
if (v_isShared_3078_ == 0)
{
lean_ctor_set(v___x_3077_, 0, v___x_3068_);
v___x_3080_ = v___x_3077_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v___x_3068_);
lean_ctor_set(v_reuseFailAlloc_3082_, 1, v_userInfo_3070_);
lean_ctor_set(v_reuseFailAlloc_3082_, 2, v_host_3071_);
lean_ctor_set(v_reuseFailAlloc_3082_, 3, v_port_3072_);
lean_ctor_set(v_reuseFailAlloc_3082_, 4, v_pathSegments_3073_);
lean_ctor_set(v_reuseFailAlloc_3082_, 5, v_query_3074_);
lean_ctor_set(v_reuseFailAlloc_3082_, 6, v_fragment_3075_);
v___x_3080_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3080_);
return v___x_3081_;
}
}
}
else
{
lean_object* v___x_3069_; 
lean_dec_ref(v_b_3066_);
v___x_3069_ = lean_box(0);
return v___x_3069_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_URI_Builder_setScheme_x21_spec__0(lean_object* v_msg_3085_){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
v___x_3086_ = ((lean_object*)(l_Std_Http_URI_instInhabitedBuilder_default));
v___x_3087_ = lean_panic_fn_borrowed(v___x_3086_, v_msg_3085_);
return v___x_3087_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setScheme_x21(lean_object* v_b_3089_, lean_object* v_scheme_3090_){
_start:
{
lean_object* v___x_3091_; 
lean_inc_ref(v_scheme_3090_);
v___x_3091_ = l_Std_Http_URI_Builder_setScheme_x3f(v_b_3089_, v_scheme_3090_);
if (!lean_is_scalar(v___x_3091_))
{
lean_object* v_val_3101_; 
lean_dec_ref(v_scheme_3090_);
v_val_3101_ = lean_ctor_get(v___x_3091_, 0);
lean_inc(v_val_3101_);
lean_dec_ref_known(v___x_3091_, 1);
return v_val_3101_;
}
else
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3092_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__0));
v___x_3093_ = ((lean_object*)(l_Std_Http_URI_Builder_setScheme_x21___closed__0));
v___x_3094_ = lean_unsigned_to_nat(757u);
v___x_3095_ = lean_unsigned_to_nat(14u);
v___x_3096_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__2));
v___x_3097_ = l_String_quote(v_scheme_3090_);
v___x_3098_ = lean_string_append(v___x_3096_, v___x_3097_);
lean_dec_ref(v___x_3097_);
v___x_3099_ = l_mkPanicMessageWithDecl(v___x_3092_, v___x_3093_, v___x_3094_, v___x_3095_, v___x_3098_);
lean_dec_ref(v___x_3098_);
v___x_3100_ = l_panic___at___00Std_Http_URI_Builder_setScheme_x21_spec__0(v___x_3099_);
return v___x_3100_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_Builder_setUserInfo___lam__0(uint8_t v___y_3102_){
_start:
{
uint8_t v___x_3146_; uint8_t v___x_3147_; 
v___x_3146_ = 48;
v___x_3147_ = lean_uint8_dec_le(v___x_3146_, v___y_3102_);
if (v___x_3147_ == 0)
{
goto v___jp_3141_;
}
else
{
uint8_t v___x_3148_; uint8_t v___x_3149_; 
v___x_3148_ = 57;
v___x_3149_ = lean_uint8_dec_le(v___y_3102_, v___x_3148_);
if (v___x_3149_ == 0)
{
goto v___jp_3141_;
}
else
{
return v___x_3149_;
}
}
v___jp_3103_:
{
uint8_t v___x_3104_; uint8_t v___x_3105_; 
v___x_3104_ = 45;
v___x_3105_ = lean_uint8_dec_eq(v___y_3102_, v___x_3104_);
if (v___x_3105_ == 0)
{
uint8_t v___x_3106_; uint8_t v___x_3107_; 
v___x_3106_ = 46;
v___x_3107_ = lean_uint8_dec_eq(v___y_3102_, v___x_3106_);
if (v___x_3107_ == 0)
{
uint8_t v___x_3108_; uint8_t v___x_3109_; 
v___x_3108_ = 95;
v___x_3109_ = lean_uint8_dec_eq(v___y_3102_, v___x_3108_);
if (v___x_3109_ == 0)
{
uint8_t v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = 126;
v___x_3111_ = lean_uint8_dec_eq(v___y_3102_, v___x_3110_);
if (v___x_3111_ == 0)
{
uint8_t v___x_3112_; uint8_t v___x_3113_; 
v___x_3112_ = 33;
v___x_3113_ = lean_uint8_dec_eq(v___y_3102_, v___x_3112_);
if (v___x_3113_ == 0)
{
uint8_t v___x_3114_; uint8_t v___x_3115_; 
v___x_3114_ = 36;
v___x_3115_ = lean_uint8_dec_eq(v___y_3102_, v___x_3114_);
if (v___x_3115_ == 0)
{
uint8_t v___x_3116_; uint8_t v___x_3117_; 
v___x_3116_ = 38;
v___x_3117_ = lean_uint8_dec_eq(v___y_3102_, v___x_3116_);
if (v___x_3117_ == 0)
{
uint8_t v___x_3118_; uint8_t v___x_3119_; 
v___x_3118_ = 39;
v___x_3119_ = lean_uint8_dec_eq(v___y_3102_, v___x_3118_);
if (v___x_3119_ == 0)
{
uint8_t v___x_3120_; uint8_t v___x_3121_; 
v___x_3120_ = 40;
v___x_3121_ = lean_uint8_dec_eq(v___y_3102_, v___x_3120_);
if (v___x_3121_ == 0)
{
uint8_t v___x_3122_; uint8_t v___x_3123_; 
v___x_3122_ = 41;
v___x_3123_ = lean_uint8_dec_eq(v___y_3102_, v___x_3122_);
if (v___x_3123_ == 0)
{
uint8_t v___x_3124_; uint8_t v___x_3125_; 
v___x_3124_ = 42;
v___x_3125_ = lean_uint8_dec_eq(v___y_3102_, v___x_3124_);
if (v___x_3125_ == 0)
{
uint8_t v___x_3126_; uint8_t v___x_3127_; 
v___x_3126_ = 43;
v___x_3127_ = lean_uint8_dec_eq(v___y_3102_, v___x_3126_);
if (v___x_3127_ == 0)
{
uint8_t v___x_3128_; uint8_t v___x_3129_; 
v___x_3128_ = 44;
v___x_3129_ = lean_uint8_dec_eq(v___y_3102_, v___x_3128_);
if (v___x_3129_ == 0)
{
uint8_t v___x_3130_; uint8_t v___x_3131_; 
v___x_3130_ = 59;
v___x_3131_ = lean_uint8_dec_eq(v___y_3102_, v___x_3130_);
if (v___x_3131_ == 0)
{
uint8_t v___x_3132_; uint8_t v___x_3133_; 
v___x_3132_ = 61;
v___x_3133_ = lean_uint8_dec_eq(v___y_3102_, v___x_3132_);
if (v___x_3133_ == 0)
{
uint8_t v___x_3134_; uint8_t v___x_3135_; 
v___x_3134_ = 58;
v___x_3135_ = lean_uint8_dec_eq(v___y_3102_, v___x_3134_);
return v___x_3135_;
}
else
{
return v___x_3133_;
}
}
else
{
return v___x_3131_;
}
}
else
{
return v___x_3129_;
}
}
else
{
return v___x_3127_;
}
}
else
{
return v___x_3125_;
}
}
else
{
return v___x_3123_;
}
}
else
{
return v___x_3121_;
}
}
else
{
return v___x_3119_;
}
}
else
{
return v___x_3117_;
}
}
else
{
return v___x_3115_;
}
}
else
{
return v___x_3113_;
}
}
else
{
return v___x_3111_;
}
}
else
{
return v___x_3109_;
}
}
else
{
return v___x_3107_;
}
}
else
{
return v___x_3105_;
}
}
v___jp_3136_:
{
uint8_t v___x_3137_; uint8_t v___x_3138_; 
v___x_3137_ = 65;
v___x_3138_ = lean_uint8_dec_le(v___x_3137_, v___y_3102_);
if (v___x_3138_ == 0)
{
goto v___jp_3103_;
}
else
{
uint8_t v___x_3139_; uint8_t v___x_3140_; 
v___x_3139_ = 90;
v___x_3140_ = lean_uint8_dec_le(v___y_3102_, v___x_3139_);
if (v___x_3140_ == 0)
{
goto v___jp_3103_;
}
else
{
return v___x_3140_;
}
}
}
v___jp_3141_:
{
uint8_t v___x_3142_; uint8_t v___x_3143_; 
v___x_3142_ = 97;
v___x_3143_ = lean_uint8_dec_le(v___x_3142_, v___y_3102_);
if (v___x_3143_ == 0)
{
goto v___jp_3136_;
}
else
{
uint8_t v___x_3144_; uint8_t v___x_3145_; 
v___x_3144_ = 122;
v___x_3145_ = lean_uint8_dec_le(v___y_3102_, v___x_3144_);
if (v___x_3145_ == 0)
{
goto v___jp_3136_;
}
else
{
return v___x_3145_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setUserInfo___lam__0___boxed(lean_object* v___y_3150_){
_start:
{
uint8_t v___y_287__boxed_3151_; uint8_t v_res_3152_; lean_object* v_r_3153_; 
v___y_287__boxed_3151_ = lean_unbox(v___y_3150_);
v_res_3152_ = l_Std_Http_URI_Builder_setUserInfo___lam__0(v___y_287__boxed_3151_);
v_r_3153_ = lean_box(v_res_3152_);
return v_r_3153_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setUserInfo(lean_object* v_b_3155_, lean_object* v_username_3156_, lean_object* v_password_3157_){
_start:
{
lean_object* v_scheme_3158_; lean_object* v_host_3159_; lean_object* v_port_3160_; lean_object* v_pathSegments_3161_; lean_object* v_query_3162_; lean_object* v_fragment_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3188_; 
v_scheme_3158_ = lean_ctor_get(v_b_3155_, 0);
v_host_3159_ = lean_ctor_get(v_b_3155_, 2);
v_port_3160_ = lean_ctor_get(v_b_3155_, 3);
v_pathSegments_3161_ = lean_ctor_get(v_b_3155_, 4);
v_query_3162_ = lean_ctor_get(v_b_3155_, 5);
v_fragment_3163_ = lean_ctor_get(v_b_3155_, 6);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_b_3155_);
if (v_isSharedCheck_3188_ == 0)
{
lean_object* v_unused_3189_; 
v_unused_3189_ = lean_ctor_get(v_b_3155_, 1);
lean_dec(v_unused_3189_);
v___x_3165_ = v_b_3155_;
v_isShared_3166_ = v_isSharedCheck_3188_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_fragment_3163_);
lean_inc(v_query_3162_);
lean_inc(v_pathSegments_3161_);
lean_inc(v_port_3160_);
lean_inc(v_host_3159_);
lean_inc(v_scheme_3158_);
lean_dec(v_b_3155_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3188_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v___y_3168_; lean_object* v___f_3173_; lean_object* v___f_3174_; lean_object* v___x_3175_; 
v___f_3173_ = ((lean_object*)(l_Std_Http_URI_Builder_setUserInfo___closed__0));
v___f_3174_ = ((lean_object*)(l_Std_Http_URI_UserInfo_ofStrings___closed__0));
v___x_3175_ = l_Std_Http_URI_EncodedString_encodeEscaping(v___f_3173_, v_username_3156_, v___f_3174_);
if (!lean_is_scalar(v_password_3157_))
{
lean_object* v_val_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3187_; 
v_val_3178_ = lean_ctor_get(v_password_3157_, 0);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_password_3157_);
if (v_isSharedCheck_3187_ == 0)
{
v___x_3180_ = v_password_3157_;
v_isShared_3181_ = v_isSharedCheck_3187_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_val_3178_);
lean_dec(v_password_3157_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3187_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3182_; lean_object* v___x_3184_; 
v___x_3182_ = l_Std_Http_URI_EncodedUserInfo_encode(v_val_3178_);
if (v_isShared_3181_ == 0)
{
lean_ctor_set(v___x_3180_, 0, v___x_3182_);
v___x_3184_ = v___x_3180_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3182_);
v___x_3184_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
lean_object* v___x_3185_; 
v___x_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3185_, 0, v___x_3175_);
lean_ctor_set(v___x_3185_, 1, v___x_3184_);
v___y_3168_ = v___x_3185_;
goto v___jp_3167_;
}
}
}
else
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3176_ = lean_box(0);
v___x_3177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3175_);
lean_ctor_set(v___x_3177_, 1, v___x_3176_);
v___y_3168_ = v___x_3177_;
goto v___jp_3167_;
}
v___jp_3167_:
{
lean_object* v___x_3169_; lean_object* v___x_3171_; 
v___x_3169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3169_, 0, v___y_3168_);
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 1, v___x_3169_);
v___x_3171_ = v___x_3165_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v_scheme_3158_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v___x_3169_);
lean_ctor_set(v_reuseFailAlloc_3172_, 2, v_host_3159_);
lean_ctor_set(v_reuseFailAlloc_3172_, 3, v_port_3160_);
lean_ctor_set(v_reuseFailAlloc_3172_, 4, v_pathSegments_3161_);
lean_ctor_set(v_reuseFailAlloc_3172_, 5, v_query_3162_);
lean_ctor_set(v_reuseFailAlloc_3172_, 6, v_fragment_3163_);
v___x_3171_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
return v___x_3171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHost_x3f(lean_object* v_b_3190_, lean_object* v_name_3191_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = lean_uv_pton_v4(v_name_3191_);
if (lean_obj_tag(v___x_3192_) == 1)
{
lean_object* v_val_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3216_; 
lean_dec_ref(v_name_3191_);
v_val_3193_ = lean_ctor_get(v___x_3192_, 0);
v_isSharedCheck_3216_ = !lean_is_exclusive(v___x_3192_);
if (v_isSharedCheck_3216_ == 0)
{
v___x_3195_ = v___x_3192_;
v_isShared_3196_ = v_isSharedCheck_3216_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_val_3193_);
lean_dec(v___x_3192_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3216_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v_scheme_3197_; lean_object* v_userInfo_3198_; lean_object* v_port_3199_; lean_object* v_pathSegments_3200_; lean_object* v_query_3201_; lean_object* v_fragment_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3214_; 
v_scheme_3197_ = lean_ctor_get(v_b_3190_, 0);
v_userInfo_3198_ = lean_ctor_get(v_b_3190_, 1);
v_port_3199_ = lean_ctor_get(v_b_3190_, 3);
v_pathSegments_3200_ = lean_ctor_get(v_b_3190_, 4);
v_query_3201_ = lean_ctor_get(v_b_3190_, 5);
v_fragment_3202_ = lean_ctor_get(v_b_3190_, 6);
v_isSharedCheck_3214_ = !lean_is_exclusive(v_b_3190_);
if (v_isSharedCheck_3214_ == 0)
{
lean_object* v_unused_3215_; 
v_unused_3215_ = lean_ctor_get(v_b_3190_, 2);
lean_dec(v_unused_3215_);
v___x_3204_ = v_b_3190_;
v_isShared_3205_ = v_isSharedCheck_3214_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_fragment_3202_);
lean_inc(v_query_3201_);
lean_inc(v_pathSegments_3200_);
lean_inc(v_port_3199_);
lean_inc(v_userInfo_3198_);
lean_inc(v_scheme_3197_);
lean_dec(v_b_3190_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3214_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3206_, 0, v_val_3193_);
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 0, v___x_3206_);
v___x_3208_ = v___x_3195_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3206_);
v___x_3208_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
lean_object* v___x_3210_; 
if (v_isShared_3205_ == 0)
{
lean_ctor_set(v___x_3204_, 2, v___x_3208_);
v___x_3210_ = v___x_3204_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3212_; 
v_reuseFailAlloc_3212_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3212_, 0, v_scheme_3197_);
lean_ctor_set(v_reuseFailAlloc_3212_, 1, v_userInfo_3198_);
lean_ctor_set(v_reuseFailAlloc_3212_, 2, v___x_3208_);
lean_ctor_set(v_reuseFailAlloc_3212_, 3, v_port_3199_);
lean_ctor_set(v_reuseFailAlloc_3212_, 4, v_pathSegments_3200_);
lean_ctor_set(v_reuseFailAlloc_3212_, 5, v_query_3201_);
lean_ctor_set(v_reuseFailAlloc_3212_, 6, v_fragment_3202_);
v___x_3210_ = v_reuseFailAlloc_3212_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
lean_object* v___x_3211_; 
v___x_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
return v___x_3211_;
}
}
}
}
}
else
{
lean_object* v___x_3217_; 
lean_dec(v___x_3192_);
v___x_3217_ = l_Std_Http_URI_DomainName_ofString_x3f(v_name_3191_);
if (!lean_is_scalar(v___x_3217_))
{
lean_object* v_val_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3242_; 
v_val_3219_ = lean_ctor_get(v___x_3217_, 0);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___x_3217_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3221_ = v___x_3217_;
v_isShared_3222_ = v_isSharedCheck_3242_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_val_3219_);
lean_dec(v___x_3217_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3242_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v_scheme_3223_; lean_object* v_userInfo_3224_; lean_object* v_port_3225_; lean_object* v_pathSegments_3226_; lean_object* v_query_3227_; lean_object* v_fragment_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3240_; 
v_scheme_3223_ = lean_ctor_get(v_b_3190_, 0);
v_userInfo_3224_ = lean_ctor_get(v_b_3190_, 1);
v_port_3225_ = lean_ctor_get(v_b_3190_, 3);
v_pathSegments_3226_ = lean_ctor_get(v_b_3190_, 4);
v_query_3227_ = lean_ctor_get(v_b_3190_, 5);
v_fragment_3228_ = lean_ctor_get(v_b_3190_, 6);
v_isSharedCheck_3240_ = !lean_is_exclusive(v_b_3190_);
if (v_isSharedCheck_3240_ == 0)
{
lean_object* v_unused_3241_; 
v_unused_3241_ = lean_ctor_get(v_b_3190_, 2);
lean_dec(v_unused_3241_);
v___x_3230_ = v_b_3190_;
v_isShared_3231_ = v_isSharedCheck_3240_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_fragment_3228_);
lean_inc(v_query_3227_);
lean_inc(v_pathSegments_3226_);
lean_inc(v_port_3225_);
lean_inc(v_userInfo_3224_);
lean_inc(v_scheme_3223_);
lean_dec(v_b_3190_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3240_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___x_3232_; lean_object* v___x_3234_; 
v___x_3232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3232_, 0, v_val_3219_);
if (v_isShared_3222_ == 0)
{
lean_ctor_set(v___x_3221_, 0, v___x_3232_);
v___x_3234_ = v___x_3221_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v___x_3232_);
v___x_3234_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
lean_object* v___x_3236_; 
if (v_isShared_3231_ == 0)
{
lean_ctor_set(v___x_3230_, 2, v___x_3234_);
v___x_3236_ = v___x_3230_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3238_; 
v_reuseFailAlloc_3238_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3238_, 0, v_scheme_3223_);
lean_ctor_set(v_reuseFailAlloc_3238_, 1, v_userInfo_3224_);
lean_ctor_set(v_reuseFailAlloc_3238_, 2, v___x_3234_);
lean_ctor_set(v_reuseFailAlloc_3238_, 3, v_port_3225_);
lean_ctor_set(v_reuseFailAlloc_3238_, 4, v_pathSegments_3226_);
lean_ctor_set(v_reuseFailAlloc_3238_, 5, v_query_3227_);
lean_ctor_set(v_reuseFailAlloc_3238_, 6, v_fragment_3228_);
v___x_3236_ = v_reuseFailAlloc_3238_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
lean_object* v___x_3237_; 
v___x_3237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
return v___x_3237_;
}
}
}
}
}
else
{
lean_object* v___x_3218_; 
lean_dec_ref(v_b_3190_);
v___x_3218_ = lean_box(0);
return v___x_3218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHost_x21(lean_object* v_b_3245_, lean_object* v_name_3246_){
_start:
{
lean_object* v___x_3247_; 
lean_inc_ref(v_name_3246_);
v___x_3247_ = l_Std_Http_URI_Builder_setHost_x3f(v_b_3245_, v_name_3246_);
if (!lean_is_scalar(v___x_3247_))
{
lean_object* v_val_3257_; 
lean_dec_ref(v_name_3246_);
v_val_3257_ = lean_ctor_get(v___x_3247_, 0);
lean_inc(v_val_3257_);
lean_dec_ref_known(v___x_3247_, 1);
return v_val_3257_;
}
else
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; 
v___x_3248_ = ((lean_object*)(l_Std_Http_URI_Scheme_ofString_x21___closed__0));
v___x_3249_ = ((lean_object*)(l_Std_Http_URI_Builder_setHost_x21___closed__0));
v___x_3250_ = lean_unsigned_to_nat(788u);
v___x_3251_ = lean_unsigned_to_nat(14u);
v___x_3252_ = ((lean_object*)(l_Std_Http_URI_Builder_setHost_x21___closed__1));
v___x_3253_ = l_String_quote(v_name_3246_);
v___x_3254_ = lean_string_append(v___x_3252_, v___x_3253_);
lean_dec_ref(v___x_3253_);
v___x_3255_ = l_mkPanicMessageWithDecl(v___x_3248_, v___x_3249_, v___x_3250_, v___x_3251_, v___x_3254_);
lean_dec_ref(v___x_3254_);
v___x_3256_ = l_panic___at___00Std_Http_URI_Builder_setScheme_x21_spec__0(v___x_3255_);
return v___x_3256_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHostIPv4(lean_object* v_b_3258_, lean_object* v_addr_3259_){
_start:
{
lean_object* v_scheme_3260_; lean_object* v_userInfo_3261_; lean_object* v_port_3262_; lean_object* v_pathSegments_3263_; lean_object* v_query_3264_; lean_object* v_fragment_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3274_; 
v_scheme_3260_ = lean_ctor_get(v_b_3258_, 0);
v_userInfo_3261_ = lean_ctor_get(v_b_3258_, 1);
v_port_3262_ = lean_ctor_get(v_b_3258_, 3);
v_pathSegments_3263_ = lean_ctor_get(v_b_3258_, 4);
v_query_3264_ = lean_ctor_get(v_b_3258_, 5);
v_fragment_3265_ = lean_ctor_get(v_b_3258_, 6);
v_isSharedCheck_3274_ = !lean_is_exclusive(v_b_3258_);
if (v_isSharedCheck_3274_ == 0)
{
lean_object* v_unused_3275_; 
v_unused_3275_ = lean_ctor_get(v_b_3258_, 2);
lean_dec(v_unused_3275_);
v___x_3267_ = v_b_3258_;
v_isShared_3268_ = v_isSharedCheck_3274_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_fragment_3265_);
lean_inc(v_query_3264_);
lean_inc(v_pathSegments_3263_);
lean_inc(v_port_3262_);
lean_inc(v_userInfo_3261_);
lean_inc(v_scheme_3260_);
lean_dec(v_b_3258_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3274_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3272_; 
v___x_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3269_, 0, v_addr_3259_);
v___x_3270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3270_, 0, v___x_3269_);
if (v_isShared_3268_ == 0)
{
lean_ctor_set(v___x_3267_, 2, v___x_3270_);
v___x_3272_ = v___x_3267_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v_scheme_3260_);
lean_ctor_set(v_reuseFailAlloc_3273_, 1, v_userInfo_3261_);
lean_ctor_set(v_reuseFailAlloc_3273_, 2, v___x_3270_);
lean_ctor_set(v_reuseFailAlloc_3273_, 3, v_port_3262_);
lean_ctor_set(v_reuseFailAlloc_3273_, 4, v_pathSegments_3263_);
lean_ctor_set(v_reuseFailAlloc_3273_, 5, v_query_3264_);
lean_ctor_set(v_reuseFailAlloc_3273_, 6, v_fragment_3265_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setHostIPv6(lean_object* v_b_3276_, lean_object* v_addr_3277_){
_start:
{
lean_object* v_scheme_3278_; lean_object* v_userInfo_3279_; lean_object* v_port_3280_; lean_object* v_pathSegments_3281_; lean_object* v_query_3282_; lean_object* v_fragment_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3292_; 
v_scheme_3278_ = lean_ctor_get(v_b_3276_, 0);
v_userInfo_3279_ = lean_ctor_get(v_b_3276_, 1);
v_port_3280_ = lean_ctor_get(v_b_3276_, 3);
v_pathSegments_3281_ = lean_ctor_get(v_b_3276_, 4);
v_query_3282_ = lean_ctor_get(v_b_3276_, 5);
v_fragment_3283_ = lean_ctor_get(v_b_3276_, 6);
v_isSharedCheck_3292_ = !lean_is_exclusive(v_b_3276_);
if (v_isSharedCheck_3292_ == 0)
{
lean_object* v_unused_3293_; 
v_unused_3293_ = lean_ctor_get(v_b_3276_, 2);
lean_dec(v_unused_3293_);
v___x_3285_ = v_b_3276_;
v_isShared_3286_ = v_isSharedCheck_3292_;
goto v_resetjp_3284_;
}
else
{
lean_inc(v_fragment_3283_);
lean_inc(v_query_3282_);
lean_inc(v_pathSegments_3281_);
lean_inc(v_port_3280_);
lean_inc(v_userInfo_3279_);
lean_inc(v_scheme_3278_);
lean_dec(v_b_3276_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3292_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3290_; 
v___x_3287_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3287_, 0, v_addr_3277_);
v___x_3288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3288_, 0, v___x_3287_);
if (v_isShared_3286_ == 0)
{
lean_ctor_set(v___x_3285_, 2, v___x_3288_);
v___x_3290_ = v___x_3285_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_scheme_3278_);
lean_ctor_set(v_reuseFailAlloc_3291_, 1, v_userInfo_3279_);
lean_ctor_set(v_reuseFailAlloc_3291_, 2, v___x_3288_);
lean_ctor_set(v_reuseFailAlloc_3291_, 3, v_port_3280_);
lean_ctor_set(v_reuseFailAlloc_3291_, 4, v_pathSegments_3281_);
lean_ctor_set(v_reuseFailAlloc_3291_, 5, v_query_3282_);
lean_ctor_set(v_reuseFailAlloc_3291_, 6, v_fragment_3283_);
v___x_3290_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
return v___x_3290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPort(lean_object* v_b_3294_, uint16_t v_port_3295_){
_start:
{
lean_object* v_scheme_3296_; lean_object* v_userInfo_3297_; lean_object* v_host_3298_; lean_object* v_pathSegments_3299_; lean_object* v_query_3300_; lean_object* v_fragment_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3309_; 
v_scheme_3296_ = lean_ctor_get(v_b_3294_, 0);
v_userInfo_3297_ = lean_ctor_get(v_b_3294_, 1);
v_host_3298_ = lean_ctor_get(v_b_3294_, 2);
v_pathSegments_3299_ = lean_ctor_get(v_b_3294_, 4);
v_query_3300_ = lean_ctor_get(v_b_3294_, 5);
v_fragment_3301_ = lean_ctor_get(v_b_3294_, 6);
v_isSharedCheck_3309_ = !lean_is_exclusive(v_b_3294_);
if (v_isSharedCheck_3309_ == 0)
{
lean_object* v_unused_3310_; 
v_unused_3310_ = lean_ctor_get(v_b_3294_, 3);
lean_dec(v_unused_3310_);
v___x_3303_ = v_b_3294_;
v_isShared_3304_ = v_isSharedCheck_3309_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_fragment_3301_);
lean_inc(v_query_3300_);
lean_inc(v_pathSegments_3299_);
lean_inc(v_host_3298_);
lean_inc(v_userInfo_3297_);
lean_inc(v_scheme_3296_);
lean_dec(v_b_3294_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3309_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3305_; lean_object* v___x_3307_; 
v___x_3305_ = lean_alloc_ctor(2, 0, 2);
lean_ctor_set_uint16(v___x_3305_, 0, v_port_3295_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 3, v___x_3305_);
v___x_3307_ = v___x_3303_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v_scheme_3296_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_userInfo_3297_);
lean_ctor_set(v_reuseFailAlloc_3308_, 2, v_host_3298_);
lean_ctor_set(v_reuseFailAlloc_3308_, 3, v___x_3305_);
lean_ctor_set(v_reuseFailAlloc_3308_, 4, v_pathSegments_3299_);
lean_ctor_set(v_reuseFailAlloc_3308_, 5, v_query_3300_);
lean_ctor_set(v_reuseFailAlloc_3308_, 6, v_fragment_3301_);
v___x_3307_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
return v___x_3307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPort___boxed(lean_object* v_b_3311_, lean_object* v_port_3312_){
_start:
{
uint16_t v_port_boxed_3313_; lean_object* v_res_3314_; 
v_port_boxed_3313_ = lean_unbox(v_port_3312_);
v_res_3314_ = l_Std_Http_URI_Builder_setPort(v_b_3311_, v_port_boxed_3313_);
return v_res_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setPath(lean_object* v_b_3315_, lean_object* v_segments_3316_){
_start:
{
lean_object* v_scheme_3317_; lean_object* v_userInfo_3318_; lean_object* v_host_3319_; lean_object* v_port_3320_; lean_object* v_query_3321_; lean_object* v_fragment_3322_; lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3329_; 
v_scheme_3317_ = lean_ctor_get(v_b_3315_, 0);
v_userInfo_3318_ = lean_ctor_get(v_b_3315_, 1);
v_host_3319_ = lean_ctor_get(v_b_3315_, 2);
v_port_3320_ = lean_ctor_get(v_b_3315_, 3);
v_query_3321_ = lean_ctor_get(v_b_3315_, 5);
v_fragment_3322_ = lean_ctor_get(v_b_3315_, 6);
v_isSharedCheck_3329_ = !lean_is_exclusive(v_b_3315_);
if (v_isSharedCheck_3329_ == 0)
{
lean_object* v_unused_3330_; 
v_unused_3330_ = lean_ctor_get(v_b_3315_, 4);
lean_dec(v_unused_3330_);
v___x_3324_ = v_b_3315_;
v_isShared_3325_ = v_isSharedCheck_3329_;
goto v_resetjp_3323_;
}
else
{
lean_inc(v_fragment_3322_);
lean_inc(v_query_3321_);
lean_inc(v_port_3320_);
lean_inc(v_host_3319_);
lean_inc(v_userInfo_3318_);
lean_inc(v_scheme_3317_);
lean_dec(v_b_3315_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3329_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
lean_object* v___x_3327_; 
if (v_isShared_3325_ == 0)
{
lean_ctor_set(v___x_3324_, 4, v_segments_3316_);
v___x_3327_ = v___x_3324_;
goto v_reusejp_3326_;
}
else
{
lean_object* v_reuseFailAlloc_3328_; 
v_reuseFailAlloc_3328_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3328_, 0, v_scheme_3317_);
lean_ctor_set(v_reuseFailAlloc_3328_, 1, v_userInfo_3318_);
lean_ctor_set(v_reuseFailAlloc_3328_, 2, v_host_3319_);
lean_ctor_set(v_reuseFailAlloc_3328_, 3, v_port_3320_);
lean_ctor_set(v_reuseFailAlloc_3328_, 4, v_segments_3316_);
lean_ctor_set(v_reuseFailAlloc_3328_, 5, v_query_3321_);
lean_ctor_set(v_reuseFailAlloc_3328_, 6, v_fragment_3322_);
v___x_3327_ = v_reuseFailAlloc_3328_;
goto v_reusejp_3326_;
}
v_reusejp_3326_:
{
return v___x_3327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_appendPathSegment(lean_object* v_b_3331_, lean_object* v_segment_3332_){
_start:
{
lean_object* v_scheme_3333_; lean_object* v_userInfo_3334_; lean_object* v_host_3335_; lean_object* v_port_3336_; lean_object* v_pathSegments_3337_; lean_object* v_query_3338_; lean_object* v_fragment_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3347_; 
v_scheme_3333_ = lean_ctor_get(v_b_3331_, 0);
v_userInfo_3334_ = lean_ctor_get(v_b_3331_, 1);
v_host_3335_ = lean_ctor_get(v_b_3331_, 2);
v_port_3336_ = lean_ctor_get(v_b_3331_, 3);
v_pathSegments_3337_ = lean_ctor_get(v_b_3331_, 4);
v_query_3338_ = lean_ctor_get(v_b_3331_, 5);
v_fragment_3339_ = lean_ctor_get(v_b_3331_, 6);
v_isSharedCheck_3347_ = !lean_is_exclusive(v_b_3331_);
if (v_isSharedCheck_3347_ == 0)
{
v___x_3341_ = v_b_3331_;
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_fragment_3339_);
lean_inc(v_query_3338_);
lean_inc(v_pathSegments_3337_);
lean_inc(v_port_3336_);
lean_inc(v_host_3335_);
lean_inc(v_userInfo_3334_);
lean_inc(v_scheme_3333_);
lean_dec(v_b_3331_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
lean_object* v___x_3343_; lean_object* v___x_3345_; 
v___x_3343_ = lean_array_push(v_pathSegments_3337_, v_segment_3332_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 4, v___x_3343_);
v___x_3345_ = v___x_3341_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3346_; 
v_reuseFailAlloc_3346_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3346_, 0, v_scheme_3333_);
lean_ctor_set(v_reuseFailAlloc_3346_, 1, v_userInfo_3334_);
lean_ctor_set(v_reuseFailAlloc_3346_, 2, v_host_3335_);
lean_ctor_set(v_reuseFailAlloc_3346_, 3, v_port_3336_);
lean_ctor_set(v_reuseFailAlloc_3346_, 4, v___x_3343_);
lean_ctor_set(v_reuseFailAlloc_3346_, 5, v_query_3338_);
lean_ctor_set(v_reuseFailAlloc_3346_, 6, v_fragment_3339_);
v___x_3345_ = v_reuseFailAlloc_3346_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
return v___x_3345_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_addQueryParam(lean_object* v_b_3348_, lean_object* v_key_3349_, lean_object* v_value_3350_){
_start:
{
lean_object* v_scheme_3351_; lean_object* v_userInfo_3352_; lean_object* v_host_3353_; lean_object* v_port_3354_; lean_object* v_pathSegments_3355_; lean_object* v_query_3356_; lean_object* v_fragment_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3367_; 
v_scheme_3351_ = lean_ctor_get(v_b_3348_, 0);
v_userInfo_3352_ = lean_ctor_get(v_b_3348_, 1);
v_host_3353_ = lean_ctor_get(v_b_3348_, 2);
v_port_3354_ = lean_ctor_get(v_b_3348_, 3);
v_pathSegments_3355_ = lean_ctor_get(v_b_3348_, 4);
v_query_3356_ = lean_ctor_get(v_b_3348_, 5);
v_fragment_3357_ = lean_ctor_get(v_b_3348_, 6);
v_isSharedCheck_3367_ = !lean_is_exclusive(v_b_3348_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3359_ = v_b_3348_;
v_isShared_3360_ = v_isSharedCheck_3367_;
goto v_resetjp_3358_;
}
else
{
lean_inc(v_fragment_3357_);
lean_inc(v_query_3356_);
lean_inc(v_pathSegments_3355_);
lean_inc(v_port_3354_);
lean_inc(v_host_3353_);
lean_inc(v_userInfo_3352_);
lean_inc(v_scheme_3351_);
lean_dec(v_b_3348_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3367_;
goto v_resetjp_3358_;
}
v_resetjp_3358_:
{
lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3365_; 
v___x_3361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3361_, 0, v_value_3350_);
v___x_3362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3362_, 0, v_key_3349_);
lean_ctor_set(v___x_3362_, 1, v___x_3361_);
v___x_3363_ = lean_array_push(v_query_3356_, v___x_3362_);
if (v_isShared_3360_ == 0)
{
lean_ctor_set(v___x_3359_, 5, v___x_3363_);
v___x_3365_ = v___x_3359_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_scheme_3351_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v_userInfo_3352_);
lean_ctor_set(v_reuseFailAlloc_3366_, 2, v_host_3353_);
lean_ctor_set(v_reuseFailAlloc_3366_, 3, v_port_3354_);
lean_ctor_set(v_reuseFailAlloc_3366_, 4, v_pathSegments_3355_);
lean_ctor_set(v_reuseFailAlloc_3366_, 5, v___x_3363_);
lean_ctor_set(v_reuseFailAlloc_3366_, 6, v_fragment_3357_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_addQueryFlag(lean_object* v_b_3368_, lean_object* v_key_3369_){
_start:
{
lean_object* v_scheme_3370_; lean_object* v_userInfo_3371_; lean_object* v_host_3372_; lean_object* v_port_3373_; lean_object* v_pathSegments_3374_; lean_object* v_query_3375_; lean_object* v_fragment_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3386_; 
v_scheme_3370_ = lean_ctor_get(v_b_3368_, 0);
v_userInfo_3371_ = lean_ctor_get(v_b_3368_, 1);
v_host_3372_ = lean_ctor_get(v_b_3368_, 2);
v_port_3373_ = lean_ctor_get(v_b_3368_, 3);
v_pathSegments_3374_ = lean_ctor_get(v_b_3368_, 4);
v_query_3375_ = lean_ctor_get(v_b_3368_, 5);
v_fragment_3376_ = lean_ctor_get(v_b_3368_, 6);
v_isSharedCheck_3386_ = !lean_is_exclusive(v_b_3368_);
if (v_isSharedCheck_3386_ == 0)
{
v___x_3378_ = v_b_3368_;
v_isShared_3379_ = v_isSharedCheck_3386_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_fragment_3376_);
lean_inc(v_query_3375_);
lean_inc(v_pathSegments_3374_);
lean_inc(v_port_3373_);
lean_inc(v_host_3372_);
lean_inc(v_userInfo_3371_);
lean_inc(v_scheme_3370_);
lean_dec(v_b_3368_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3386_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3384_; 
v___x_3380_ = lean_box(0);
v___x_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3381_, 0, v_key_3369_);
lean_ctor_set(v___x_3381_, 1, v___x_3380_);
v___x_3382_ = lean_array_push(v_query_3375_, v___x_3381_);
if (v_isShared_3379_ == 0)
{
lean_ctor_set(v___x_3378_, 5, v___x_3382_);
v___x_3384_ = v___x_3378_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_scheme_3370_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v_userInfo_3371_);
lean_ctor_set(v_reuseFailAlloc_3385_, 2, v_host_3372_);
lean_ctor_set(v_reuseFailAlloc_3385_, 3, v_port_3373_);
lean_ctor_set(v_reuseFailAlloc_3385_, 4, v_pathSegments_3374_);
lean_ctor_set(v_reuseFailAlloc_3385_, 5, v___x_3382_);
lean_ctor_set(v_reuseFailAlloc_3385_, 6, v_fragment_3376_);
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
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setQuery(lean_object* v_b_3387_, lean_object* v_query_3388_){
_start:
{
lean_object* v_scheme_3389_; lean_object* v_userInfo_3390_; lean_object* v_host_3391_; lean_object* v_port_3392_; lean_object* v_pathSegments_3393_; lean_object* v_fragment_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3401_; 
v_scheme_3389_ = lean_ctor_get(v_b_3387_, 0);
v_userInfo_3390_ = lean_ctor_get(v_b_3387_, 1);
v_host_3391_ = lean_ctor_get(v_b_3387_, 2);
v_port_3392_ = lean_ctor_get(v_b_3387_, 3);
v_pathSegments_3393_ = lean_ctor_get(v_b_3387_, 4);
v_fragment_3394_ = lean_ctor_get(v_b_3387_, 6);
v_isSharedCheck_3401_ = !lean_is_exclusive(v_b_3387_);
if (v_isSharedCheck_3401_ == 0)
{
lean_object* v_unused_3402_; 
v_unused_3402_ = lean_ctor_get(v_b_3387_, 5);
lean_dec(v_unused_3402_);
v___x_3396_ = v_b_3387_;
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_fragment_3394_);
lean_inc(v_pathSegments_3393_);
lean_inc(v_port_3392_);
lean_inc(v_host_3391_);
lean_inc(v_userInfo_3390_);
lean_inc(v_scheme_3389_);
lean_dec(v_b_3387_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3399_; 
if (v_isShared_3397_ == 0)
{
lean_ctor_set(v___x_3396_, 5, v_query_3388_);
v___x_3399_ = v___x_3396_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_scheme_3389_);
lean_ctor_set(v_reuseFailAlloc_3400_, 1, v_userInfo_3390_);
lean_ctor_set(v_reuseFailAlloc_3400_, 2, v_host_3391_);
lean_ctor_set(v_reuseFailAlloc_3400_, 3, v_port_3392_);
lean_ctor_set(v_reuseFailAlloc_3400_, 4, v_pathSegments_3393_);
lean_ctor_set(v_reuseFailAlloc_3400_, 5, v_query_3388_);
lean_ctor_set(v_reuseFailAlloc_3400_, 6, v_fragment_3394_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
return v___x_3399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_setFragment(lean_object* v_b_3403_, lean_object* v_fragment_3404_){
_start:
{
lean_object* v_scheme_3405_; lean_object* v_userInfo_3406_; lean_object* v_host_3407_; lean_object* v_port_3408_; lean_object* v_pathSegments_3409_; lean_object* v_query_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3418_; 
v_scheme_3405_ = lean_ctor_get(v_b_3403_, 0);
v_userInfo_3406_ = lean_ctor_get(v_b_3403_, 1);
v_host_3407_ = lean_ctor_get(v_b_3403_, 2);
v_port_3408_ = lean_ctor_get(v_b_3403_, 3);
v_pathSegments_3409_ = lean_ctor_get(v_b_3403_, 4);
v_query_3410_ = lean_ctor_get(v_b_3403_, 5);
v_isSharedCheck_3418_ = !lean_is_exclusive(v_b_3403_);
if (v_isSharedCheck_3418_ == 0)
{
lean_object* v_unused_3419_; 
v_unused_3419_ = lean_ctor_get(v_b_3403_, 6);
lean_dec(v_unused_3419_);
v___x_3412_ = v_b_3403_;
v_isShared_3413_ = v_isSharedCheck_3418_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_query_3410_);
lean_inc(v_pathSegments_3409_);
lean_inc(v_port_3408_);
lean_inc(v_host_3407_);
lean_inc(v_userInfo_3406_);
lean_inc(v_scheme_3405_);
lean_dec(v_b_3403_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3418_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3414_; lean_object* v___x_3416_; 
v___x_3414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3414_, 0, v_fragment_3404_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 6, v___x_3414_);
v___x_3416_ = v___x_3412_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3417_; 
v_reuseFailAlloc_3417_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3417_, 0, v_scheme_3405_);
lean_ctor_set(v_reuseFailAlloc_3417_, 1, v_userInfo_3406_);
lean_ctor_set(v_reuseFailAlloc_3417_, 2, v_host_3407_);
lean_ctor_set(v_reuseFailAlloc_3417_, 3, v_port_3408_);
lean_ctor_set(v_reuseFailAlloc_3417_, 4, v_pathSegments_3409_);
lean_ctor_set(v_reuseFailAlloc_3417_, 5, v_query_3410_);
lean_ctor_set(v_reuseFailAlloc_3417_, 6, v___x_3414_);
v___x_3416_ = v_reuseFailAlloc_3417_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
return v___x_3416_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0(size_t v_sz_3420_, size_t v_i_3421_, lean_object* v_bs_3422_){
_start:
{
uint8_t v___x_3423_; 
v___x_3423_ = lean_usize_dec_lt(v_i_3421_, v_sz_3420_);
if (v___x_3423_ == 0)
{
return v_bs_3422_;
}
else
{
lean_object* v_v_3424_; lean_object* v___x_3425_; lean_object* v_bs_x27_3426_; lean_object* v___x_3427_; size_t v___x_3428_; size_t v___x_3429_; lean_object* v___x_3430_; 
v_v_3424_ = lean_array_uget(v_bs_3422_, v_i_3421_);
v___x_3425_ = lean_unsigned_to_nat(0u);
v_bs_x27_3426_ = lean_array_uset(v_bs_3422_, v_i_3421_, v___x_3425_);
v___x_3427_ = l_Std_Http_URI_EncodedSegment_encode(v_v_3424_);
v___x_3428_ = ((size_t)1ULL);
v___x_3429_ = lean_usize_add(v_i_3421_, v___x_3428_);
v___x_3430_ = lean_array_uset(v_bs_x27_3426_, v_i_3421_, v___x_3427_);
v_i_3421_ = v___x_3429_;
v_bs_3422_ = v___x_3430_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0___boxed(lean_object* v_sz_3432_, lean_object* v_i_3433_, lean_object* v_bs_3434_){
_start:
{
size_t v_sz_boxed_3435_; size_t v_i_boxed_3436_; lean_object* v_res_3437_; 
v_sz_boxed_3435_ = lean_unbox_usize(v_sz_3432_);
lean_dec(v_sz_3432_);
v_i_boxed_3436_ = lean_unbox_usize(v_i_3433_);
lean_dec(v_i_3433_);
v_res_3437_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0(v_sz_boxed_3435_, v_i_boxed_3436_, v_bs_3434_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1(size_t v_sz_3438_, size_t v_i_3439_, lean_object* v_bs_3440_){
_start:
{
uint8_t v___x_3441_; 
v___x_3441_ = lean_usize_dec_lt(v_i_3439_, v_sz_3438_);
if (v___x_3441_ == 0)
{
return v_bs_3440_;
}
else
{
lean_object* v_v_3442_; lean_object* v_fst_3443_; lean_object* v_snd_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3473_; 
v_v_3442_ = lean_array_uget(v_bs_3440_, v_i_3439_);
v_fst_3443_ = lean_ctor_get(v_v_3442_, 0);
v_snd_3444_ = lean_ctor_get(v_v_3442_, 1);
v_isSharedCheck_3473_ = !lean_is_exclusive(v_v_3442_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3446_ = v_v_3442_;
v_isShared_3447_ = v_isSharedCheck_3473_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_snd_3444_);
lean_inc(v_fst_3443_);
lean_dec(v_v_3442_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3473_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v___x_3448_; lean_object* v_bs_x27_3449_; lean_object* v___y_3451_; lean_object* v___x_3456_; 
v___x_3448_ = lean_unsigned_to_nat(0u);
v_bs_x27_3449_ = lean_array_uset(v_bs_3440_, v_i_3439_, v___x_3448_);
v___x_3456_ = l_Std_Http_URI_EncodedQueryParam_encode(v_fst_3443_);
if (!lean_is_scalar(v_snd_3444_))
{
lean_object* v_val_3461_; lean_object* v___x_3463_; uint8_t v_isShared_3464_; uint8_t v_isSharedCheck_3472_; 
v_val_3461_ = lean_ctor_get(v_snd_3444_, 0);
v_isSharedCheck_3472_ = !lean_is_exclusive(v_snd_3444_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3463_ = v_snd_3444_;
v_isShared_3464_ = v_isSharedCheck_3472_;
goto v_resetjp_3462_;
}
else
{
lean_inc(v_val_3461_);
lean_dec(v_snd_3444_);
v___x_3463_ = lean_box(0);
v_isShared_3464_ = v_isSharedCheck_3472_;
goto v_resetjp_3462_;
}
v_resetjp_3462_:
{
lean_object* v___x_3465_; lean_object* v___x_3467_; 
v___x_3465_ = l_Std_Http_URI_EncodedQueryParam_encode(v_val_3461_);
if (v_isShared_3464_ == 0)
{
lean_ctor_set(v___x_3463_, 0, v___x_3465_);
v___x_3467_ = v___x_3463_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3471_; 
v_reuseFailAlloc_3471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3471_, 0, v___x_3465_);
v___x_3467_ = v_reuseFailAlloc_3471_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
lean_object* v___x_3469_; 
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 1, v___x_3467_);
lean_ctor_set(v___x_3446_, 0, v___x_3456_);
v___x_3469_ = v___x_3446_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v___x_3456_);
lean_ctor_set(v_reuseFailAlloc_3470_, 1, v___x_3467_);
v___x_3469_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
v___y_3451_ = v___x_3469_;
goto v___jp_3450_;
}
}
}
}
else
{
lean_object* v___x_3457_; lean_object* v___x_3459_; 
v___x_3457_ = lean_box(0);
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 1, v___x_3457_);
lean_ctor_set(v___x_3446_, 0, v___x_3456_);
v___x_3459_ = v___x_3446_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3456_);
lean_ctor_set(v_reuseFailAlloc_3460_, 1, v___x_3457_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
v___y_3451_ = v___x_3459_;
goto v___jp_3450_;
}
}
v___jp_3450_:
{
size_t v___x_3452_; size_t v___x_3453_; lean_object* v___x_3454_; 
v___x_3452_ = ((size_t)1ULL);
v___x_3453_ = lean_usize_add(v_i_3439_, v___x_3452_);
v___x_3454_ = lean_array_uset(v_bs_x27_3449_, v_i_3439_, v___y_3451_);
v_i_3439_ = v___x_3453_;
v_bs_3440_ = v___x_3454_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1___boxed(lean_object* v_sz_3474_, lean_object* v_i_3475_, lean_object* v_bs_3476_){
_start:
{
size_t v_sz_boxed_3477_; size_t v_i_boxed_3478_; lean_object* v_res_3479_; 
v_sz_boxed_3477_ = lean_unbox_usize(v_sz_3474_);
lean_dec(v_sz_3474_);
v_i_boxed_3478_ = lean_unbox_usize(v_i_3475_);
lean_dec(v_i_3475_);
v_res_3479_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1(v_sz_boxed_3477_, v_i_boxed_3478_, v_bs_3476_);
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Builder_build(lean_object* v_b_3480_){
_start:
{
uint8_t v___y_3482_; lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v___y_3486_; lean_object* v___y_3487_; lean_object* v_scheme_3503_; lean_object* v_userInfo_3504_; lean_object* v_host_3505_; lean_object* v_port_3506_; lean_object* v_pathSegments_3507_; lean_object* v_query_3508_; lean_object* v_fragment_3509_; lean_object* v___y_3511_; 
v_scheme_3503_ = lean_ctor_get(v_b_3480_, 0);
lean_inc(v_scheme_3503_);
v_userInfo_3504_ = lean_ctor_get(v_b_3480_, 1);
lean_inc(v_userInfo_3504_);
v_host_3505_ = lean_ctor_get(v_b_3480_, 2);
lean_inc(v_host_3505_);
v_port_3506_ = lean_ctor_get(v_b_3480_, 3);
lean_inc(v_port_3506_);
v_pathSegments_3507_ = lean_ctor_get(v_b_3480_, 4);
lean_inc_ref(v_pathSegments_3507_);
v_query_3508_ = lean_ctor_get(v_b_3480_, 5);
lean_inc_ref(v_query_3508_);
v_fragment_3509_ = lean_ctor_get(v_b_3480_, 6);
lean_inc(v_fragment_3509_);
lean_dec_ref(v_b_3480_);
if (!lean_is_scalar(v_scheme_3503_))
{
lean_object* v_val_3525_; 
v_val_3525_ = lean_ctor_get(v_scheme_3503_, 0);
lean_inc(v_val_3525_);
lean_dec_ref_known(v_scheme_3503_, 1);
v___y_3511_ = v_val_3525_;
goto v___jp_3510_;
}
else
{
lean_object* v___x_3524_; 
v___x_3524_ = ((lean_object*)(l_Std_Http_URI_Scheme_defaultPort___closed__0));
v___y_3511_ = v___x_3524_;
goto v___jp_3510_;
}
v___jp_3481_:
{
size_t v_sz_3488_; size_t v___x_3489_; lean_object* v___x_3490_; lean_object* v_path_3491_; size_t v_sz_3492_; lean_object* v_query_3493_; lean_object* v___x_3494_; lean_object* v_query_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; uint8_t v___x_3498_; 
v_sz_3488_ = lean_array_size(v___y_3484_);
v___x_3489_ = ((size_t)0ULL);
v___x_3490_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__0(v_sz_3488_, v___x_3489_, v___y_3484_);
v_path_3491_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_path_3491_, 0, v___x_3490_);
lean_ctor_set_uint8(v_path_3491_, sizeof(void*)*1, v___y_3482_);
v_sz_3492_ = lean_array_size(v___y_3485_);
v_query_3493_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_Http_URI_Builder_build_spec__1(v_sz_3492_, v___x_3489_, v___y_3485_);
v___x_3494_ = lean_array_to_list(v_query_3493_);
v_query_3495_ = lean_array_mk(v___x_3494_);
v___x_3496_ = lean_array_get_size(v_query_3495_);
v___x_3497_ = lean_unsigned_to_nat(0u);
v___x_3498_ = lean_nat_dec_eq(v___x_3496_, v___x_3497_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3499_, 0, v_query_3495_);
v___x_3500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3500_, 0, v___y_3486_);
lean_ctor_set(v___x_3500_, 1, v___y_3487_);
lean_ctor_set(v___x_3500_, 2, v_path_3491_);
lean_ctor_set(v___x_3500_, 3, v___x_3499_);
lean_ctor_set(v___x_3500_, 4, v___y_3483_);
return v___x_3500_;
}
else
{
lean_object* v___x_3501_; lean_object* v___x_3502_; 
lean_dec_ref(v_query_3495_);
v___x_3501_ = lean_box(0);
v___x_3502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3502_, 0, v___y_3486_);
lean_ctor_set(v___x_3502_, 1, v___y_3487_);
lean_ctor_set(v___x_3502_, 2, v_path_3491_);
lean_ctor_set(v___x_3502_, 3, v___x_3501_);
lean_ctor_set(v___x_3502_, 4, v___y_3483_);
return v___x_3502_;
}
}
v___jp_3510_:
{
if (!lean_is_scalar(v_host_3505_))
{
lean_object* v_val_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3523_; 
v_val_3514_ = lean_ctor_get(v_host_3505_, 0);
v_isSharedCheck_3523_ = !lean_is_exclusive(v_host_3505_);
if (v_isSharedCheck_3523_ == 0)
{
v___x_3516_ = v_host_3505_;
v_isShared_3517_ = v_isSharedCheck_3523_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_val_3514_);
lean_dec(v_host_3505_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3523_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
uint8_t v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3521_; 
v___x_3518_ = 1;
v___x_3519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3519_, 0, v_userInfo_3504_);
lean_ctor_set(v___x_3519_, 1, v_val_3514_);
lean_ctor_set(v___x_3519_, 2, v_port_3506_);
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 0, v___x_3519_);
v___x_3521_ = v___x_3516_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3519_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
v___y_3482_ = v___x_3518_;
v___y_3483_ = v_fragment_3509_;
v___y_3484_ = v_pathSegments_3507_;
v___y_3485_ = v_query_3508_;
v___y_3486_ = v___y_3511_;
v___y_3487_ = v___x_3521_;
goto v___jp_3481_;
}
}
}
else
{
uint8_t v___x_3512_; lean_object* v___x_3513_; 
lean_dec(v_port_3506_);
lean_dec(v_userInfo_3504_);
v___x_3512_ = 1;
v___x_3513_ = lean_box(0);
v___y_3482_ = v___x_3512_;
v___y_3483_ = v_fragment_3509_;
v___y_3484_ = v_pathSegments_3507_;
v___y_3485_ = v_query_3508_;
v___y_3486_ = v___y_3511_;
v___y_3487_ = v___x_3513_;
goto v___jp_3481_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_withScheme_x21(lean_object* v_uri_3526_, lean_object* v_scheme_3527_){
_start:
{
lean_object* v_authority_3528_; lean_object* v_path_3529_; lean_object* v_query_3530_; lean_object* v_fragment_3531_; lean_object* v___x_3533_; uint8_t v_isShared_3534_; uint8_t v_isSharedCheck_3539_; 
v_authority_3528_ = lean_ctor_get(v_uri_3526_, 1);
v_path_3529_ = lean_ctor_get(v_uri_3526_, 2);
v_query_3530_ = lean_ctor_get(v_uri_3526_, 3);
v_fragment_3531_ = lean_ctor_get(v_uri_3526_, 4);
v_isSharedCheck_3539_ = !lean_is_exclusive(v_uri_3526_);
if (v_isSharedCheck_3539_ == 0)
{
lean_object* v_unused_3540_; 
v_unused_3540_ = lean_ctor_get(v_uri_3526_, 0);
lean_dec(v_unused_3540_);
v___x_3533_ = v_uri_3526_;
v_isShared_3534_ = v_isSharedCheck_3539_;
goto v_resetjp_3532_;
}
else
{
lean_inc(v_fragment_3531_);
lean_inc(v_query_3530_);
lean_inc(v_path_3529_);
lean_inc(v_authority_3528_);
lean_dec(v_uri_3526_);
v___x_3533_ = lean_box(0);
v_isShared_3534_ = v_isSharedCheck_3539_;
goto v_resetjp_3532_;
}
v_resetjp_3532_:
{
lean_object* v___x_3535_; lean_object* v___x_3537_; 
v___x_3535_ = l_Std_Http_URI_Scheme_ofString_x21(v_scheme_3527_);
if (v_isShared_3534_ == 0)
{
lean_ctor_set(v___x_3533_, 0, v___x_3535_);
v___x_3537_ = v___x_3533_;
goto v_reusejp_3536_;
}
else
{
lean_object* v_reuseFailAlloc_3538_; 
v_reuseFailAlloc_3538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3538_, 0, v___x_3535_);
lean_ctor_set(v_reuseFailAlloc_3538_, 1, v_authority_3528_);
lean_ctor_set(v_reuseFailAlloc_3538_, 2, v_path_3529_);
lean_ctor_set(v_reuseFailAlloc_3538_, 3, v_query_3530_);
lean_ctor_set(v_reuseFailAlloc_3538_, 4, v_fragment_3531_);
v___x_3537_ = v_reuseFailAlloc_3538_;
goto v_reusejp_3536_;
}
v_reusejp_3536_:
{
return v___x_3537_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_withAuthority(lean_object* v_uri_3541_, lean_object* v_authority_3542_){
_start:
{
lean_object* v_scheme_3543_; lean_object* v_path_3544_; lean_object* v_query_3545_; lean_object* v_fragment_3546_; lean_object* v___x_3548_; uint8_t v_isShared_3549_; uint8_t v_isSharedCheck_3553_; 
v_scheme_3543_ = lean_ctor_get(v_uri_3541_, 0);
v_path_3544_ = lean_ctor_get(v_uri_3541_, 2);
v_query_3545_ = lean_ctor_get(v_uri_3541_, 3);
v_fragment_3546_ = lean_ctor_get(v_uri_3541_, 4);
v_isSharedCheck_3553_ = !lean_is_exclusive(v_uri_3541_);
if (v_isSharedCheck_3553_ == 0)
{
lean_object* v_unused_3554_; 
v_unused_3554_ = lean_ctor_get(v_uri_3541_, 1);
lean_dec(v_unused_3554_);
v___x_3548_ = v_uri_3541_;
v_isShared_3549_ = v_isSharedCheck_3553_;
goto v_resetjp_3547_;
}
else
{
lean_inc(v_fragment_3546_);
lean_inc(v_query_3545_);
lean_inc(v_path_3544_);
lean_inc(v_scheme_3543_);
lean_dec(v_uri_3541_);
v___x_3548_ = lean_box(0);
v_isShared_3549_ = v_isSharedCheck_3553_;
goto v_resetjp_3547_;
}
v_resetjp_3547_:
{
lean_object* v___x_3551_; 
if (v_isShared_3549_ == 0)
{
lean_ctor_set(v___x_3548_, 1, v_authority_3542_);
v___x_3551_ = v___x_3548_;
goto v_reusejp_3550_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v_scheme_3543_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v_authority_3542_);
lean_ctor_set(v_reuseFailAlloc_3552_, 2, v_path_3544_);
lean_ctor_set(v_reuseFailAlloc_3552_, 3, v_query_3545_);
lean_ctor_set(v_reuseFailAlloc_3552_, 4, v_fragment_3546_);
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
LEAN_EXPORT lean_object* l_Std_Http_URI_withPath(lean_object* v_uri_3555_, lean_object* v_path_3556_){
_start:
{
lean_object* v_scheme_3557_; lean_object* v_authority_3558_; lean_object* v_query_3559_; lean_object* v_fragment_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3567_; 
v_scheme_3557_ = lean_ctor_get(v_uri_3555_, 0);
v_authority_3558_ = lean_ctor_get(v_uri_3555_, 1);
v_query_3559_ = lean_ctor_get(v_uri_3555_, 3);
v_fragment_3560_ = lean_ctor_get(v_uri_3555_, 4);
v_isSharedCheck_3567_ = !lean_is_exclusive(v_uri_3555_);
if (v_isSharedCheck_3567_ == 0)
{
lean_object* v_unused_3568_; 
v_unused_3568_ = lean_ctor_get(v_uri_3555_, 2);
lean_dec(v_unused_3568_);
v___x_3562_ = v_uri_3555_;
v_isShared_3563_ = v_isSharedCheck_3567_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_fragment_3560_);
lean_inc(v_query_3559_);
lean_inc(v_authority_3558_);
lean_inc(v_scheme_3557_);
lean_dec(v_uri_3555_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3567_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v___x_3565_; 
if (v_isShared_3563_ == 0)
{
lean_ctor_set(v___x_3562_, 2, v_path_3556_);
v___x_3565_ = v___x_3562_;
goto v_reusejp_3564_;
}
else
{
lean_object* v_reuseFailAlloc_3566_; 
v_reuseFailAlloc_3566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3566_, 0, v_scheme_3557_);
lean_ctor_set(v_reuseFailAlloc_3566_, 1, v_authority_3558_);
lean_ctor_set(v_reuseFailAlloc_3566_, 2, v_path_3556_);
lean_ctor_set(v_reuseFailAlloc_3566_, 3, v_query_3559_);
lean_ctor_set(v_reuseFailAlloc_3566_, 4, v_fragment_3560_);
v___x_3565_ = v_reuseFailAlloc_3566_;
goto v_reusejp_3564_;
}
v_reusejp_3564_:
{
return v___x_3565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_withQuery(lean_object* v_uri_3569_, lean_object* v_query_3570_){
_start:
{
lean_object* v_scheme_3571_; lean_object* v_authority_3572_; lean_object* v_path_3573_; lean_object* v_fragment_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3582_; 
v_scheme_3571_ = lean_ctor_get(v_uri_3569_, 0);
v_authority_3572_ = lean_ctor_get(v_uri_3569_, 1);
v_path_3573_ = lean_ctor_get(v_uri_3569_, 2);
v_fragment_3574_ = lean_ctor_get(v_uri_3569_, 4);
v_isSharedCheck_3582_ = !lean_is_exclusive(v_uri_3569_);
if (v_isSharedCheck_3582_ == 0)
{
lean_object* v_unused_3583_; 
v_unused_3583_ = lean_ctor_get(v_uri_3569_, 3);
lean_dec(v_unused_3583_);
v___x_3576_ = v_uri_3569_;
v_isShared_3577_ = v_isSharedCheck_3582_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_fragment_3574_);
lean_inc(v_path_3573_);
lean_inc(v_authority_3572_);
lean_inc(v_scheme_3571_);
lean_dec(v_uri_3569_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3582_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3578_; lean_object* v___x_3580_; 
v___x_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3578_, 0, v_query_3570_);
if (v_isShared_3577_ == 0)
{
lean_ctor_set(v___x_3576_, 3, v___x_3578_);
v___x_3580_ = v___x_3576_;
goto v_reusejp_3579_;
}
else
{
lean_object* v_reuseFailAlloc_3581_; 
v_reuseFailAlloc_3581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3581_, 0, v_scheme_3571_);
lean_ctor_set(v_reuseFailAlloc_3581_, 1, v_authority_3572_);
lean_ctor_set(v_reuseFailAlloc_3581_, 2, v_path_3573_);
lean_ctor_set(v_reuseFailAlloc_3581_, 3, v___x_3578_);
lean_ctor_set(v_reuseFailAlloc_3581_, 4, v_fragment_3574_);
v___x_3580_ = v_reuseFailAlloc_3581_;
goto v_reusejp_3579_;
}
v_reusejp_3579_:
{
return v___x_3580_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_withFragment(lean_object* v_uri_3584_, lean_object* v_fragment_3585_){
_start:
{
lean_object* v_scheme_3586_; lean_object* v_authority_3587_; lean_object* v_path_3588_; lean_object* v_query_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3596_; 
v_scheme_3586_ = lean_ctor_get(v_uri_3584_, 0);
v_authority_3587_ = lean_ctor_get(v_uri_3584_, 1);
v_path_3588_ = lean_ctor_get(v_uri_3584_, 2);
v_query_3589_ = lean_ctor_get(v_uri_3584_, 3);
v_isSharedCheck_3596_ = !lean_is_exclusive(v_uri_3584_);
if (v_isSharedCheck_3596_ == 0)
{
lean_object* v_unused_3597_; 
v_unused_3597_ = lean_ctor_get(v_uri_3584_, 4);
lean_dec(v_unused_3597_);
v___x_3591_ = v_uri_3584_;
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_query_3589_);
lean_inc(v_path_3588_);
lean_inc(v_authority_3587_);
lean_inc(v_scheme_3586_);
lean_dec(v_uri_3584_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3594_; 
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 4, v_fragment_3585_);
v___x_3594_ = v___x_3591_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_scheme_3586_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_authority_3587_);
lean_ctor_set(v_reuseFailAlloc_3595_, 2, v_path_3588_);
lean_ctor_set(v_reuseFailAlloc_3595_, 3, v_query_3589_);
lean_ctor_set(v_reuseFailAlloc_3595_, 4, v_fragment_3585_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return v___x_3594_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_normalize(lean_object* v_uri_3598_){
_start:
{
lean_object* v_scheme_3599_; lean_object* v_authority_3600_; lean_object* v_path_3601_; lean_object* v_query_3602_; lean_object* v_fragment_3603_; lean_object* v___x_3605_; uint8_t v_isShared_3606_; uint8_t v_isSharedCheck_3611_; 
v_scheme_3599_ = lean_ctor_get(v_uri_3598_, 0);
v_authority_3600_ = lean_ctor_get(v_uri_3598_, 1);
v_path_3601_ = lean_ctor_get(v_uri_3598_, 2);
v_query_3602_ = lean_ctor_get(v_uri_3598_, 3);
v_fragment_3603_ = lean_ctor_get(v_uri_3598_, 4);
v_isSharedCheck_3611_ = !lean_is_exclusive(v_uri_3598_);
if (v_isSharedCheck_3611_ == 0)
{
v___x_3605_ = v_uri_3598_;
v_isShared_3606_ = v_isSharedCheck_3611_;
goto v_resetjp_3604_;
}
else
{
lean_inc(v_fragment_3603_);
lean_inc(v_query_3602_);
lean_inc(v_path_3601_);
lean_inc(v_authority_3600_);
lean_inc(v_scheme_3599_);
lean_dec(v_uri_3598_);
v___x_3605_ = lean_box(0);
v_isShared_3606_ = v_isSharedCheck_3611_;
goto v_resetjp_3604_;
}
v_resetjp_3604_:
{
lean_object* v___x_3607_; lean_object* v___x_3609_; 
v___x_3607_ = l_Std_Http_URI_Path_normalize(v_path_3601_);
if (v_isShared_3606_ == 0)
{
lean_ctor_set(v___x_3605_, 2, v___x_3607_);
v___x_3609_ = v___x_3605_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v_scheme_3599_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v_authority_3600_);
lean_ctor_set(v_reuseFailAlloc_3610_, 2, v___x_3607_);
lean_ctor_set(v_reuseFailAlloc_3610_, 3, v_query_3602_);
lean_ctor_set(v_reuseFailAlloc_3610_, 4, v_fragment_3603_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr___redArg(lean_object* v_x_3612_){
_start:
{
lean_object* v_scheme_3613_; lean_object* v_host_3614_; uint16_t v_port_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; uint8_t v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___y_3634_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v_ctr_3659_; lean_object* v_a_3660_; 
v_scheme_3613_ = lean_ctor_get(v_x_3612_, 0);
lean_inc_ref(v_scheme_3613_);
v_host_3614_ = lean_ctor_get(v_x_3612_, 1);
lean_inc(v_host_3614_);
v_port_3615_ = lean_ctor_get_uint16(v_x_3612_, sizeof(void*)*2);
lean_dec_ref(v_x_3612_);
v___x_3616_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_3617_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__3));
v___x_3618_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__4, &l_Std_Http_instReprURI_repr___redArg___closed__4_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__4);
v___x_3619_ = l_String_quote(v_scheme_3613_);
v___x_3620_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3619_);
v___x_3621_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3621_, 0, v___x_3618_);
lean_ctor_set(v___x_3621_, 1, v___x_3620_);
v___x_3622_ = 0;
v___x_3623_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3623_, 0, v___x_3621_);
lean_ctor_set_uint8(v___x_3623_, sizeof(void*)*1, v___x_3622_);
v___x_3624_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3624_, 0, v___x_3617_);
lean_ctor_set(v___x_3624_, 1, v___x_3623_);
v___x_3625_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_3626_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3626_, 0, v___x_3624_);
lean_ctor_set(v___x_3626_, 1, v___x_3625_);
v___x_3627_ = lean_box(1);
v___x_3628_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3628_, 0, v___x_3626_);
lean_ctor_set(v___x_3628_, 1, v___x_3627_);
v___x_3629_ = ((lean_object*)(l_Std_Http_URI_instReprAuthority_repr___redArg___closed__5));
v___x_3630_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3630_, 0, v___x_3628_);
lean_ctor_set(v___x_3630_, 1, v___x_3629_);
v___x_3631_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3630_);
lean_ctor_set(v___x_3631_, 1, v___x_3616_);
v___x_3632_ = lean_obj_once(&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6, &l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6_once, _init_l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6);
v___x_3656_ = lean_unsigned_to_nat(0u);
v___x_3657_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
switch(lean_obj_tag(v_host_3614_))
{
case 0:
{
lean_object* v_name_3669_; lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3678_; 
v_name_3669_ = lean_ctor_get(v_host_3614_, 0);
v_isSharedCheck_3678_ = !lean_is_exclusive(v_host_3614_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3671_ = v_host_3614_;
v_isShared_3672_ = v_isSharedCheck_3678_;
goto v_resetjp_3670_;
}
else
{
lean_inc(v_name_3669_);
lean_dec(v_host_3614_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3678_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3676_; 
v___x_3673_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__1));
v___x_3674_ = l_String_quote(v_name_3669_);
if (v_isShared_3672_ == 0)
{
lean_ctor_set_tag(v___x_3671_, 3);
lean_ctor_set(v___x_3671_, 0, v___x_3674_);
v___x_3676_ = v___x_3671_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v___x_3674_);
v___x_3676_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
v_ctr_3659_ = v___x_3673_;
v_a_3660_ = v___x_3676_;
goto v___jp_3658_;
}
}
}
case 1:
{
lean_object* v_ipv4_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3688_; 
v_ipv4_3679_ = lean_ctor_get(v_host_3614_, 0);
v_isSharedCheck_3688_ = !lean_is_exclusive(v_host_3614_);
if (v_isSharedCheck_3688_ == 0)
{
v___x_3681_ = v_host_3614_;
v_isShared_3682_ = v_isSharedCheck_3688_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_ipv4_3679_);
lean_dec(v_host_3614_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3688_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3686_; 
v___x_3683_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__2));
v___x_3684_ = lean_uv_ntop_v4(v_ipv4_3679_);
lean_dec_ref(v_ipv4_3679_);
if (v_isShared_3682_ == 0)
{
lean_ctor_set_tag(v___x_3681_, 3);
lean_ctor_set(v___x_3681_, 0, v___x_3684_);
v___x_3686_ = v___x_3681_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3687_; 
v_reuseFailAlloc_3687_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3687_, 0, v___x_3684_);
v___x_3686_ = v_reuseFailAlloc_3687_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
v_ctr_3659_ = v___x_3683_;
v_a_3660_ = v___x_3686_;
goto v___jp_3658_;
}
}
}
case 2:
{
lean_object* v_ipv6_3689_; lean_object* v___x_3691_; uint8_t v_isShared_3692_; uint8_t v_isSharedCheck_3698_; 
v_ipv6_3689_ = lean_ctor_get(v_host_3614_, 0);
v_isSharedCheck_3698_ = !lean_is_exclusive(v_host_3614_);
if (v_isSharedCheck_3698_ == 0)
{
v___x_3691_ = v_host_3614_;
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
else
{
lean_inc(v_ipv6_3689_);
lean_dec(v_host_3614_);
v___x_3691_ = lean_box(0);
v_isShared_3692_ = v_isSharedCheck_3698_;
goto v_resetjp_3690_;
}
v_resetjp_3690_:
{
lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3696_; 
v___x_3693_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__3));
v___x_3694_ = lean_uv_ntop_v6(v_ipv6_3689_);
lean_dec_ref(v_ipv6_3689_);
if (v_isShared_3692_ == 0)
{
lean_ctor_set_tag(v___x_3691_, 3);
lean_ctor_set(v___x_3691_, 0, v___x_3694_);
v___x_3696_ = v___x_3691_;
goto v_reusejp_3695_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3694_);
v___x_3696_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3695_;
}
v_reusejp_3695_:
{
v_ctr_3659_ = v___x_3693_;
v_a_3660_ = v___x_3696_;
goto v___jp_3658_;
}
}
}
case 3:
{
lean_object* v___x_3699_; 
v___x_3699_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__5));
v___y_3634_ = v___x_3699_;
goto v___jp_3633_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3633_:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; 
v___x_3635_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3632_);
lean_ctor_set(v___x_3635_, 1, v___y_3634_);
v___x_3636_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3636_, 0, v___x_3635_);
lean_ctor_set_uint8(v___x_3636_, sizeof(void*)*1, v___x_3622_);
v___x_3637_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3637_, 0, v___x_3631_);
lean_ctor_set(v___x_3637_, 1, v___x_3636_);
v___x_3638_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
lean_ctor_set(v___x_3638_, 1, v___x_3625_);
v___x_3639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3639_, 0, v___x_3638_);
lean_ctor_set(v___x_3639_, 1, v___x_3627_);
v___x_3640_ = ((lean_object*)(l_Std_Http_URI_instReprAuthority_repr___redArg___closed__8));
v___x_3641_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3641_, 0, v___x_3639_);
lean_ctor_set(v___x_3641_, 1, v___x_3640_);
v___x_3642_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3642_, 0, v___x_3641_);
lean_ctor_set(v___x_3642_, 1, v___x_3616_);
v___x_3643_ = lean_uint16_to_nat(v_port_3615_);
v___x_3644_ = l_Nat_reprFast(v___x_3643_);
v___x_3645_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3645_, 0, v___x_3644_);
v___x_3646_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3632_);
lean_ctor_set(v___x_3646_, 1, v___x_3645_);
v___x_3647_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3647_, 0, v___x_3646_);
lean_ctor_set_uint8(v___x_3647_, sizeof(void*)*1, v___x_3622_);
v___x_3648_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3642_);
lean_ctor_set(v___x_3648_, 1, v___x_3647_);
v___x_3649_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_3650_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_3651_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3651_, 0, v___x_3650_);
lean_ctor_set(v___x_3651_, 1, v___x_3648_);
v___x_3652_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_3653_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3653_, 0, v___x_3651_);
lean_ctor_set(v___x_3653_, 1, v___x_3652_);
v___x_3654_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3654_, 0, v___x_3649_);
lean_ctor_set(v___x_3654_, 1, v___x_3653_);
v___x_3655_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
lean_ctor_set_uint8(v___x_3655_, sizeof(void*)*1, v___x_3622_);
return v___x_3655_;
}
v___jp_3658_:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; 
v___x_3661_ = ((lean_object*)(l_Std_Http_URI_instReprHost___lam__0___closed__0));
v___x_3662_ = lean_string_append(v___x_3661_, v_ctr_3659_);
v___x_3663_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3662_);
v___x_3664_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3663_);
lean_ctor_set(v___x_3664_, 1, v___x_3627_);
v___x_3665_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
lean_ctor_set(v___x_3665_, 1, v_a_3660_);
v___x_3666_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3666_, 0, v___x_3657_);
lean_ctor_set(v___x_3666_, 1, v___x_3665_);
v___x_3667_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3667_, 0, v___x_3666_);
lean_ctor_set_uint8(v___x_3667_, sizeof(void*)*1, v___x_3622_);
v___x_3668_ = l_Repr_addAppParen(v___x_3667_, v___x_3656_);
v___y_3634_ = v___x_3668_;
goto v___jp_3633_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr(lean_object* v_x_3700_, lean_object* v_prec_3701_){
_start:
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Std_Http_URI_instReprOrigin_repr___redArg(v_x_3700_);
return v___x_3702_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprOrigin_repr___boxed(lean_object* v_x_3703_, lean_object* v_prec_3704_){
_start:
{
lean_object* v_res_3705_; 
v_res_3705_ = l_Std_Http_URI_instReprOrigin_repr(v_x_3703_, v_prec_3704_);
lean_dec(v_prec_3704_);
return v_res_3705_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqOrigin_beq(lean_object* v_x_3708_, lean_object* v_x_3709_){
_start:
{
lean_object* v_scheme_3710_; lean_object* v_host_3711_; uint16_t v_port_3712_; lean_object* v_scheme_3713_; lean_object* v_host_3714_; uint16_t v_port_3715_; uint8_t v___x_3716_; 
v_scheme_3710_ = lean_ctor_get(v_x_3708_, 0);
v_host_3711_ = lean_ctor_get(v_x_3708_, 1);
v_port_3712_ = lean_ctor_get_uint16(v_x_3708_, sizeof(void*)*2);
v_scheme_3713_ = lean_ctor_get(v_x_3709_, 0);
v_host_3714_ = lean_ctor_get(v_x_3709_, 1);
v_port_3715_ = lean_ctor_get_uint16(v_x_3709_, sizeof(void*)*2);
v___x_3716_ = lean_string_dec_eq(v_scheme_3710_, v_scheme_3713_);
if (v___x_3716_ == 0)
{
return v___x_3716_;
}
else
{
uint8_t v___x_3717_; 
v___x_3717_ = l_Std_Http_URI_instBEqHost_beq(v_host_3711_, v_host_3714_);
if (v___x_3717_ == 0)
{
return v___x_3717_;
}
else
{
uint8_t v___x_3718_; 
v___x_3718_ = lean_uint16_dec_eq(v_port_3712_, v_port_3715_);
return v___x_3718_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqOrigin_beq___boxed(lean_object* v_x_3719_, lean_object* v_x_3720_){
_start:
{
uint8_t v_res_3721_; lean_object* v_r_3722_; 
v_res_3721_ = l_Std_Http_URI_instBEqOrigin_beq(v_x_3719_, v_x_3720_);
lean_dec_ref(v_x_3720_);
lean_dec_ref(v_x_3719_);
v_r_3722_ = lean_box(v_res_3721_);
return v_r_3722_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Origin_hostHeader(lean_object* v_o_3725_){
_start:
{
lean_object* v_scheme_3726_; lean_object* v_host_3727_; uint16_t v_port_3728_; lean_object* v___y_3730_; uint16_t v_defaultPort_3736_; uint8_t v___x_3737_; 
v_scheme_3726_ = lean_ctor_get(v_o_3725_, 0);
lean_inc_ref(v_scheme_3726_);
v_host_3727_ = lean_ctor_get(v_o_3725_, 1);
lean_inc(v_host_3727_);
v_port_3728_ = lean_ctor_get_uint16(v_o_3725_, sizeof(void*)*2);
lean_dec_ref(v_o_3725_);
v_defaultPort_3736_ = l_Std_Http_URI_Scheme_defaultPort(v_scheme_3726_);
lean_dec_ref(v_scheme_3726_);
v___x_3737_ = lean_uint16_dec_eq(v_port_3728_, v_defaultPort_3736_);
if (v___x_3737_ == 0)
{
switch(lean_obj_tag(v_host_3727_))
{
case 0:
{
lean_object* v_name_3738_; 
v_name_3738_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_name_3738_);
lean_dec_ref_known(v_host_3727_, 1);
v___y_3730_ = v_name_3738_;
goto v___jp_3729_;
}
case 1:
{
lean_object* v_ipv4_3739_; lean_object* v___x_3740_; 
v_ipv4_3739_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_ipv4_3739_);
lean_dec_ref_known(v_host_3727_, 1);
v___x_3740_ = lean_uv_ntop_v4(v_ipv4_3739_);
lean_dec_ref(v_ipv4_3739_);
v___y_3730_ = v___x_3740_;
goto v___jp_3729_;
}
case 2:
{
lean_object* v_ipv6_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; 
v_ipv6_3741_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_ipv6_3741_);
lean_dec_ref_known(v_host_3727_, 1);
v___x_3742_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_3743_ = lean_uv_ntop_v6(v_ipv6_3741_);
lean_dec_ref(v_ipv6_3741_);
v___x_3744_ = lean_string_append(v___x_3742_, v___x_3743_);
lean_dec_ref(v___x_3743_);
v___x_3745_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_3746_ = lean_string_append(v___x_3744_, v___x_3745_);
v___y_3730_ = v___x_3746_;
goto v___jp_3729_;
}
case 3:
{
lean_object* v___x_3747_; 
v___x_3747_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3730_ = v___x_3747_;
goto v___jp_3729_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
switch(lean_obj_tag(v_host_3727_))
{
case 0:
{
lean_object* v_name_3748_; 
v_name_3748_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_name_3748_);
lean_dec_ref_known(v_host_3727_, 1);
return v_name_3748_;
}
case 1:
{
lean_object* v_ipv4_3749_; lean_object* v___x_3750_; 
v_ipv4_3749_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_ipv4_3749_);
lean_dec_ref_known(v_host_3727_, 1);
v___x_3750_ = lean_uv_ntop_v4(v_ipv4_3749_);
lean_dec_ref(v_ipv4_3749_);
return v___x_3750_;
}
case 2:
{
lean_object* v_ipv6_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; 
v_ipv6_3751_ = lean_ctor_get(v_host_3727_, 0);
lean_inc_ref(v_ipv6_3751_);
lean_dec_ref_known(v_host_3727_, 1);
v___x_3752_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_3753_ = lean_uv_ntop_v6(v_ipv6_3751_);
lean_dec_ref(v_ipv6_3751_);
v___x_3754_ = lean_string_append(v___x_3752_, v___x_3753_);
lean_dec_ref(v___x_3753_);
v___x_3755_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_3756_ = lean_string_append(v___x_3754_, v___x_3755_);
return v___x_3756_;
}
case 3:
{
lean_object* v___x_3757_; 
v___x_3757_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
return v___x_3757_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3729_:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3731_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_3732_ = lean_string_append(v___y_3730_, v___x_3731_);
v___x_3733_ = lean_uint16_to_nat(v_port_3728_);
v___x_3734_ = l_Nat_reprFast(v___x_3733_);
v___x_3735_ = lean_string_append(v___x_3732_, v___x_3734_);
lean_dec_ref(v___x_3734_);
return v___x_3735_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_Origin_instToString___lam__0(lean_object* v_o_3759_){
_start:
{
lean_object* v_scheme_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; 
v_scheme_3760_ = lean_ctor_get(v_o_3759_, 0);
v___x_3761_ = ((lean_object*)(l_Std_Http_URI_Origin_instToString___lam__0___closed__0));
lean_inc_ref(v_scheme_3760_);
v___x_3762_ = lean_string_append(v_scheme_3760_, v___x_3761_);
v___x_3763_ = l_Std_Http_URI_Origin_hostHeader(v_o_3759_);
v___x_3764_ = lean_string_append(v___x_3762_, v___x_3763_);
lean_dec_ref(v___x_3763_);
return v___x_3764_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr___redArg(lean_object* v_x_3773_){
_start:
{
lean_object* v_authority_3774_; lean_object* v_path_3775_; lean_object* v_query_3776_; lean_object* v_fragment_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v_authority_3774_ = lean_ctor_get(v_x_3773_, 0);
lean_inc(v_authority_3774_);
v_path_3775_ = lean_ctor_get(v_x_3773_, 1);
lean_inc_ref(v_path_3775_);
v_query_3776_ = lean_ctor_get(v_x_3773_, 2);
lean_inc(v_query_3776_);
v_fragment_3777_ = lean_ctor_get(v_x_3773_, 3);
lean_inc(v_fragment_3777_);
lean_dec_ref(v_x_3773_);
v___x_3778_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__5));
v___x_3779_ = ((lean_object*)(l_Std_Http_URI_instReprRelativeRef_repr___redArg___closed__1));
v___x_3780_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__7, &l_Std_Http_instReprURI_repr___redArg___closed__7_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__7);
v___x_3781_ = lean_unsigned_to_nat(0u);
v___x_3782_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__0(v_authority_3774_, v___x_3781_);
v___x_3783_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3780_);
lean_ctor_set(v___x_3783_, 1, v___x_3782_);
v___x_3784_ = 0;
v___x_3785_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3785_, 0, v___x_3783_);
lean_ctor_set_uint8(v___x_3785_, sizeof(void*)*1, v___x_3784_);
v___x_3786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3779_);
lean_ctor_set(v___x_3786_, 1, v___x_3785_);
v___x_3787_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__9));
v___x_3788_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3786_);
lean_ctor_set(v___x_3788_, 1, v___x_3787_);
v___x_3789_ = lean_box(1);
v___x_3790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3790_, 0, v___x_3788_);
lean_ctor_set(v___x_3790_, 1, v___x_3789_);
v___x_3791_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__9));
v___x_3792_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3790_);
lean_ctor_set(v___x_3792_, 1, v___x_3791_);
v___x_3793_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
lean_ctor_set(v___x_3793_, 1, v___x_3778_);
v___x_3794_ = lean_obj_once(&l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6, &l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6_once, _init_l_Std_Http_URI_instReprAuthority_repr___redArg___closed__6);
v___x_3795_ = l_Std_Http_URI_instReprPath_repr___redArg(v_path_3775_);
v___x_3796_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3796_, 0, v___x_3794_);
lean_ctor_set(v___x_3796_, 1, v___x_3795_);
v___x_3797_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3797_, 0, v___x_3796_);
lean_ctor_set_uint8(v___x_3797_, sizeof(void*)*1, v___x_3784_);
v___x_3798_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3793_);
lean_ctor_set(v___x_3798_, 1, v___x_3797_);
v___x_3799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3799_, 0, v___x_3798_);
lean_ctor_set(v___x_3799_, 1, v___x_3787_);
v___x_3800_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3800_, 0, v___x_3799_);
lean_ctor_set(v___x_3800_, 1, v___x_3789_);
v___x_3801_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__11));
v___x_3802_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3802_, 0, v___x_3800_);
lean_ctor_set(v___x_3802_, 1, v___x_3801_);
v___x_3803_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3803_, 0, v___x_3802_);
lean_ctor_set(v___x_3803_, 1, v___x_3778_);
v___x_3804_ = lean_obj_once(&l_Std_Http_instReprURI_repr___redArg___closed__12, &l_Std_Http_instReprURI_repr___redArg___closed__12_once, _init_l_Std_Http_instReprURI_repr___redArg___closed__12);
v___x_3805_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(v_query_3776_, v___x_3781_);
v___x_3806_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3806_, 0, v___x_3804_);
lean_ctor_set(v___x_3806_, 1, v___x_3805_);
v___x_3807_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3807_, 0, v___x_3806_);
lean_ctor_set_uint8(v___x_3807_, sizeof(void*)*1, v___x_3784_);
v___x_3808_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3803_);
lean_ctor_set(v___x_3808_, 1, v___x_3807_);
v___x_3809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3809_, 0, v___x_3808_);
lean_ctor_set(v___x_3809_, 1, v___x_3787_);
v___x_3810_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3809_);
lean_ctor_set(v___x_3810_, 1, v___x_3789_);
v___x_3811_ = ((lean_object*)(l_Std_Http_instReprURI_repr___redArg___closed__14));
v___x_3812_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3812_, 0, v___x_3810_);
lean_ctor_set(v___x_3812_, 1, v___x_3811_);
v___x_3813_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
lean_ctor_set(v___x_3813_, 1, v___x_3778_);
v___x_3814_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__7);
v___x_3815_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__2(v_fragment_3777_, v___x_3781_);
v___x_3816_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3814_);
lean_ctor_set(v___x_3816_, 1, v___x_3815_);
v___x_3817_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3817_, 0, v___x_3816_);
lean_ctor_set_uint8(v___x_3817_, sizeof(void*)*1, v___x_3784_);
v___x_3818_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3813_);
lean_ctor_set(v___x_3818_, 1, v___x_3817_);
v___x_3819_ = lean_obj_once(&l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14, &l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14_once, _init_l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__14);
v___x_3820_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__15));
v___x_3821_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3821_, 0, v___x_3820_);
lean_ctor_set(v___x_3821_, 1, v___x_3818_);
v___x_3822_ = ((lean_object*)(l_Std_Http_URI_instReprUserInfo_repr___redArg___closed__16));
v___x_3823_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3821_);
lean_ctor_set(v___x_3823_, 1, v___x_3822_);
v___x_3824_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3824_, 0, v___x_3819_);
lean_ctor_set(v___x_3824_, 1, v___x_3823_);
v___x_3825_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3825_, 0, v___x_3824_);
lean_ctor_set_uint8(v___x_3825_, sizeof(void*)*1, v___x_3784_);
return v___x_3825_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr(lean_object* v_x_3826_, lean_object* v_prec_3827_){
_start:
{
lean_object* v___x_3828_; 
v___x_3828_ = l_Std_Http_URI_instReprRelativeRef_repr___redArg(v_x_3826_);
return v___x_3828_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instReprRelativeRef_repr___boxed(lean_object* v_x_3829_, lean_object* v_prec_3830_){
_start:
{
lean_object* v_res_3831_; 
v_res_3831_ = l_Std_Http_URI_instReprRelativeRef_repr(v_x_3829_, v_prec_3830_);
lean_dec(v_prec_3830_);
return v_res_3831_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_URI_instBEqRelativeRef_beq(lean_object* v_x_3839_, lean_object* v_x_3840_){
_start:
{
lean_object* v_authority_3841_; lean_object* v_path_3842_; lean_object* v_query_3843_; lean_object* v_fragment_3844_; lean_object* v_authority_3845_; lean_object* v_path_3846_; lean_object* v_query_3847_; lean_object* v_fragment_3848_; uint8_t v___x_3849_; 
v_authority_3841_ = lean_ctor_get(v_x_3839_, 0);
v_path_3842_ = lean_ctor_get(v_x_3839_, 1);
v_query_3843_ = lean_ctor_get(v_x_3839_, 2);
v_fragment_3844_ = lean_ctor_get(v_x_3839_, 3);
v_authority_3845_ = lean_ctor_get(v_x_3840_, 0);
v_path_3846_ = lean_ctor_get(v_x_3840_, 1);
v_query_3847_ = lean_ctor_get(v_x_3840_, 2);
v_fragment_3848_ = lean_ctor_get(v_x_3840_, 3);
v___x_3849_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__0(v_authority_3841_, v_authority_3845_);
if (v___x_3849_ == 0)
{
return v___x_3849_;
}
else
{
uint8_t v___x_3850_; 
v___x_3850_ = l_Std_Http_URI_instBEqPath_beq(v_path_3842_, v_path_3846_);
if (v___x_3850_ == 0)
{
return v___x_3850_;
}
else
{
uint8_t v___x_3851_; 
v___x_3851_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__1(v_query_3843_, v_query_3847_);
if (v___x_3851_ == 0)
{
return v___x_3851_;
}
else
{
uint8_t v___x_3852_; 
v___x_3852_ = l_instBEqOption_beq___at___00Std_Http_instBEqURI_beq_spec__2(v_fragment_3844_, v_fragment_3848_);
return v___x_3852_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URI_instBEqRelativeRef_beq___boxed(lean_object* v_x_3853_, lean_object* v_x_3854_){
_start:
{
uint8_t v_res_3855_; lean_object* v_r_3856_; 
v_res_3855_ = l_Std_Http_URI_instBEqRelativeRef_beq(v_x_3853_, v_x_3854_);
lean_dec_ref(v_x_3854_);
lean_dec_ref(v_x_3853_);
v_r_3856_ = lean_box(v_res_3855_);
return v_r_3856_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instToStringRelativeRef___lam__0(lean_object* v_ref_3859_){
_start:
{
lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v_authority_3868_; lean_object* v_path_3869_; lean_object* v_query_3870_; lean_object* v_fragment_3871_; lean_object* v___y_3873_; uint8_t v___y_3874_; lean_object* v___y_3885_; 
v_authority_3868_ = lean_ctor_get(v_ref_3859_, 0);
lean_inc(v_authority_3868_);
v_path_3869_ = lean_ctor_get(v_ref_3859_, 1);
lean_inc_ref(v_path_3869_);
v_query_3870_ = lean_ctor_get(v_ref_3859_, 2);
lean_inc(v_query_3870_);
v_fragment_3871_ = lean_ctor_get(v_ref_3859_, 3);
lean_inc(v_fragment_3871_);
lean_dec_ref(v_ref_3859_);
if (!lean_is_scalar(v_authority_3868_))
{
lean_object* v_val_3889_; lean_object* v_userInfo_3890_; lean_object* v_host_3891_; lean_object* v_port_3892_; lean_object* v___x_3893_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3912_; 
v_val_3889_ = lean_ctor_get(v_authority_3868_, 0);
v_userInfo_3890_ = lean_ctor_get(v_val_3889_, 0);
v_host_3891_ = lean_ctor_get(v_val_3889_, 1);
v_port_3892_ = lean_ctor_get(v_val_3889_, 2);
v___x_3893_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
if (!lean_is_scalar(v_userInfo_3890_))
{
lean_object* v_val_3924_; lean_object* v_password_3925_; 
v_val_3924_ = lean_ctor_get(v_userInfo_3890_, 0);
v_password_3925_ = lean_ctor_get(v_val_3924_, 1);
if (!lean_is_scalar(v_password_3925_))
{
lean_object* v_username_3930_; lean_object* v_val_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; 
v_username_3930_ = lean_ctor_get(v_val_3924_, 0);
v_val_3931_ = lean_ctor_get(v_password_3925_, 0);
lean_inc_ref(v_username_3930_);
v___x_3932_ = lean_string_from_utf8_unchecked(v_username_3930_);
v___x_3933_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_3934_ = lean_string_append(v___x_3932_, v___x_3933_);
lean_inc(v_val_3931_);
v___x_3935_ = lean_string_from_utf8_unchecked(v_val_3931_);
v___x_3936_ = lean_string_append(v___x_3934_, v___x_3935_);
lean_dec_ref(v___x_3935_);
v___x_3937_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_3938_ = lean_string_append(v___x_3936_, v___x_3937_);
v___y_3912_ = v___x_3938_;
goto v___jp_3911_;
}
else
{
lean_object* v_username_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; 
v_username_3926_ = lean_ctor_get(v_val_3924_, 0);
lean_inc_ref(v_username_3926_);
v___x_3927_ = lean_string_from_utf8_unchecked(v_username_3926_);
v___x_3928_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_3929_ = lean_string_append(v___x_3927_, v___x_3928_);
v___y_3912_ = v___x_3929_;
goto v___jp_3911_;
}
}
else
{
lean_object* v___x_3923_; 
v___x_3923_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3912_ = v___x_3923_;
goto v___jp_3911_;
}
v___jp_3894_:
{
lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3898_ = lean_string_append(v___y_3895_, v___y_3896_);
lean_dec_ref(v___y_3896_);
v___x_3899_ = lean_string_append(v___x_3898_, v___y_3897_);
lean_dec_ref(v___y_3897_);
v___x_3900_ = lean_string_append(v___x_3893_, v___x_3899_);
lean_dec_ref(v___x_3899_);
v___y_3885_ = v___x_3900_;
goto v___jp_3884_;
}
v___jp_3901_:
{
if (!lean_is_scalar(v_port_3892_))
{
uint16_t v_port_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v_port_3906_ = lean_ctor_get_uint16(v_port_3892_, 0);
v___x_3907_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_3908_ = lean_uint16_to_nat(v_port_3906_);
v___x_3909_ = l_Nat_reprFast(v___x_3908_);
v___x_3910_ = lean_string_append(v___x_3907_, v___x_3909_);
lean_dec_ref(v___x_3909_);
v___y_3895_ = v___y_3902_;
v___y_3896_ = v___y_3903_;
v___y_3897_ = v___x_3910_;
goto v___jp_3894_;
}
else
switch(lean_unbox(v_port_3892_))
{
case 0:
{
lean_object* v___x_3904_; 
v___x_3904_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3895_ = v___y_3902_;
v___y_3896_ = v___y_3903_;
v___y_3897_ = v___x_3904_;
goto v___jp_3894_;
}
case 1:
{
lean_object* v___x_3905_; 
v___x_3905_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_3895_ = v___y_3902_;
v___y_3896_ = v___y_3903_;
v___y_3897_ = v___x_3905_;
goto v___jp_3894_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3911_:
{
switch(lean_obj_tag(v_host_3891_))
{
case 0:
{
lean_object* v_name_3913_; 
v_name_3913_ = lean_ctor_get(v_host_3891_, 0);
lean_inc_ref(v_name_3913_);
v___y_3902_ = v___y_3912_;
v___y_3903_ = v_name_3913_;
goto v___jp_3901_;
}
case 1:
{
lean_object* v_ipv4_3914_; lean_object* v___x_3915_; 
v_ipv4_3914_ = lean_ctor_get(v_host_3891_, 0);
v___x_3915_ = lean_uv_ntop_v4(v_ipv4_3914_);
v___y_3902_ = v___y_3912_;
v___y_3903_ = v___x_3915_;
goto v___jp_3901_;
}
case 2:
{
lean_object* v_ipv6_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; 
v_ipv6_3916_ = lean_ctor_get(v_host_3891_, 0);
v___x_3917_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_3918_ = lean_uv_ntop_v6(v_ipv6_3916_);
v___x_3919_ = lean_string_append(v___x_3917_, v___x_3918_);
lean_dec_ref(v___x_3918_);
v___x_3920_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_3921_ = lean_string_append(v___x_3919_, v___x_3920_);
v___y_3902_ = v___y_3912_;
v___y_3903_ = v___x_3921_;
goto v___jp_3901_;
}
case 3:
{
lean_object* v___x_3922_; 
v___x_3922_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3902_ = v___y_3912_;
v___y_3903_ = v___x_3922_;
goto v___jp_3901_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3888_; 
v___x_3888_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3885_ = v___x_3888_;
goto v___jp_3884_;
}
v___jp_3860_:
{
lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; 
v___x_3865_ = lean_string_append(v___y_3863_, v___y_3861_);
lean_dec_ref(v___y_3861_);
v___x_3866_ = lean_string_append(v___x_3865_, v___y_3862_);
lean_dec_ref(v___y_3862_);
v___x_3867_ = lean_string_append(v___x_3866_, v___y_3864_);
lean_dec_ref(v___y_3864_);
return v___x_3867_;
}
v___jp_3872_:
{
uint8_t v___x_3875_; lean_object* v_pathPart_3876_; lean_object* v_queryPart_3877_; 
v___x_3875_ = 0;
v_pathPart_3876_ = l_Std_Http_URI_Path_render(v_path_3869_, v___y_3874_, v___x_3875_);
v_queryPart_3877_ = l_Std_Http_URI_Query_formatOption(v_query_3870_);
if (!lean_is_scalar(v_fragment_3871_))
{
lean_object* v_val_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; 
v_val_3879_ = lean_ctor_get(v_fragment_3871_, 0);
lean_inc(v_val_3879_);
lean_dec_ref_known(v_fragment_3871_, 1);
v___x_3880_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__0));
v___x_3881_ = l_Std_Http_URI_EncodedFragment_encode(v_val_3879_);
v___x_3882_ = lean_string_from_utf8_unchecked(v___x_3881_);
v___x_3883_ = lean_string_append(v___x_3880_, v___x_3882_);
lean_dec_ref(v___x_3882_);
v___y_3861_ = v_pathPart_3876_;
v___y_3862_ = v_queryPart_3877_;
v___y_3863_ = v___y_3873_;
v___y_3864_ = v___x_3883_;
goto v___jp_3860_;
}
else
{
lean_object* v___x_3878_; 
v___x_3878_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_3861_ = v_pathPart_3876_;
v___y_3862_ = v_queryPart_3877_;
v___y_3863_ = v___y_3873_;
v___y_3864_ = v___x_3878_;
goto v___jp_3860_;
}
}
v___jp_3884_:
{
if (!lean_is_scalar(v_authority_3868_))
{
uint8_t v___x_3887_; 
lean_dec_ref_known(v_authority_3868_, 1);
v___x_3887_ = 1;
v___y_3873_ = v___y_3885_;
v___y_3874_ = v___x_3887_;
goto v___jp_3872_;
}
else
{
uint8_t v___x_3886_; 
v___x_3886_ = 0;
v___y_3873_ = v___y_3885_;
v___y_3874_ = v___x_3886_;
goto v___jp_3872_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorIdx___impl(lean_object* v_x_3941_){
_start:
{
lean_object* v___x_3942_; 
v___x_3942_ = lean_obj_tag_nat(v_x_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorIdx___impl___boxed(lean_object* v_x_3943_){
_start:
{
lean_object* v_res_3944_; 
v_res_3944_ = l_Std_Http_URIReference_ctorIdx___impl(v_x_3943_);
lean_dec_ref(v_x_3943_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim___redArg(lean_object* v_t_3945_, lean_object* v_k_3946_){
_start:
{
lean_object* v_uri_3947_; lean_object* v___x_3948_; 
v_uri_3947_ = lean_ctor_get(v_t_3945_, 0);
lean_inc_ref(v_uri_3947_);
lean_dec_ref(v_t_3945_);
v___x_3948_ = lean_apply_1(v_k_3946_, v_uri_3947_);
return v___x_3948_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim(lean_object* v_motive_3949_, lean_object* v_ctorIdx_3950_, lean_object* v_t_3951_, lean_object* v_h_3952_, lean_object* v_k_3953_){
_start:
{
lean_object* v___x_3954_; 
v___x_3954_ = l_Std_Http_URIReference_ctorElim___redArg(v_t_3951_, v_k_3953_);
return v___x_3954_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_ctorElim___boxed(lean_object* v_motive_3955_, lean_object* v_ctorIdx_3956_, lean_object* v_t_3957_, lean_object* v_h_3958_, lean_object* v_k_3959_){
_start:
{
lean_object* v_res_3960_; 
v_res_3960_ = l_Std_Http_URIReference_ctorElim(v_motive_3955_, v_ctorIdx_3956_, v_t_3957_, v_h_3958_, v_k_3959_);
lean_dec(v_ctorIdx_3956_);
return v_res_3960_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_absolute_elim___redArg(lean_object* v_t_3961_, lean_object* v_absolute_3962_){
_start:
{
lean_object* v___x_3963_; 
v___x_3963_ = l_Std_Http_URIReference_ctorElim___redArg(v_t_3961_, v_absolute_3962_);
return v___x_3963_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_absolute_elim(lean_object* v_motive_3964_, lean_object* v_t_3965_, lean_object* v_h_3966_, lean_object* v_absolute_3967_){
_start:
{
lean_object* v___x_3968_; 
v___x_3968_ = l_Std_Http_URIReference_ctorElim___redArg(v_t_3965_, v_absolute_3967_);
return v___x_3968_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_relative_elim___redArg(lean_object* v_t_3969_, lean_object* v_relative_3970_){
_start:
{
lean_object* v___x_3971_; 
v___x_3971_ = l_Std_Http_URIReference_ctorElim___redArg(v_t_3969_, v_relative_3970_);
return v___x_3971_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_URIReference_relative_elim(lean_object* v_motive_3972_, lean_object* v_t_3973_, lean_object* v_h_3974_, lean_object* v_relative_3975_){
_start:
{
lean_object* v___x_3976_; 
v___x_3976_ = l_Std_Http_URIReference_ctorElim___redArg(v_t_3973_, v_relative_3975_);
return v___x_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprURIReference_repr(lean_object* v_x_3989_, lean_object* v_prec_3990_){
_start:
{
if (lean_ptr_tag(v_x_3989_) == 0)
{
lean_object* v_uri_3991_; lean_object* v___y_3993_; lean_object* v___x_4001_; uint8_t v___x_4002_; 
v_uri_3991_ = lean_ctor_get(v_x_3989_, 0);
lean_inc_ref(v_uri_3991_);
lean_dec_ref_known(v_x_3989_, 1);
v___x_4001_ = lean_unsigned_to_nat(1024u);
v___x_4002_ = lean_nat_dec_le(v___x_4001_, v_prec_3990_);
if (v___x_4002_ == 0)
{
lean_object* v___x_4003_; 
v___x_4003_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_3993_ = v___x_4003_;
goto v___jp_3992_;
}
else
{
lean_object* v___x_4004_; 
v___x_4004_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_3993_ = v___x_4004_;
goto v___jp_3992_;
}
v___jp_3992_:
{
lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; uint8_t v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; 
v___x_3994_ = ((lean_object*)(l_Std_Http_instReprURIReference_repr___closed__2));
v___x_3995_ = l_Std_Http_instReprURI_repr___redArg(v_uri_3991_);
v___x_3996_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3994_);
lean_ctor_set(v___x_3996_, 1, v___x_3995_);
lean_inc(v___y_3993_);
v___x_3997_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3997_, 0, v___y_3993_);
lean_ctor_set(v___x_3997_, 1, v___x_3996_);
v___x_3998_ = 0;
v___x_3999_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3999_, 0, v___x_3997_);
lean_ctor_set_uint8(v___x_3999_, sizeof(void*)*1, v___x_3998_);
v___x_4000_ = l_Repr_addAppParen(v___x_3999_, v_prec_3990_);
return v___x_4000_;
}
}
else
{
lean_object* v_ref_4005_; lean_object* v___y_4007_; lean_object* v___x_4015_; uint8_t v___x_4016_; 
v_ref_4005_ = lean_ctor_get(v_x_3989_, 0);
lean_inc_ref(v_ref_4005_);
lean_dec_ref_known(v_x_3989_, 1);
v___x_4015_ = lean_unsigned_to_nat(1024u);
v___x_4016_ = lean_nat_dec_le(v___x_4015_, v_prec_3990_);
if (v___x_4016_ == 0)
{
lean_object* v___x_4017_; 
v___x_4017_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_4007_ = v___x_4017_;
goto v___jp_4006_;
}
else
{
lean_object* v___x_4018_; 
v___x_4018_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_4007_ = v___x_4018_;
goto v___jp_4006_;
}
v___jp_4006_:
{
lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; 
v___x_4008_ = ((lean_object*)(l_Std_Http_instReprURIReference_repr___closed__5));
v___x_4009_ = l_Std_Http_URI_instReprRelativeRef_repr___redArg(v_ref_4005_);
v___x_4010_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4008_);
lean_ctor_set(v___x_4010_, 1, v___x_4009_);
lean_inc(v___y_4007_);
v___x_4011_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4011_, 0, v___y_4007_);
lean_ctor_set(v___x_4011_, 1, v___x_4010_);
v___x_4012_ = 0;
v___x_4013_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_4013_, 0, v___x_4011_);
lean_ctor_set_uint8(v___x_4013_, sizeof(void*)*1, v___x_4012_);
v___x_4014_ = l_Repr_addAppParen(v___x_4013_, v_prec_3990_);
return v___x_4014_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprURIReference_repr___boxed(lean_object* v_x_4019_, lean_object* v_prec_4020_){
_start:
{
lean_object* v_res_4021_; 
v_res_4021_ = l_Std_Http_instReprURIReference_repr(v_x_4019_, v_prec_4020_);
lean_dec(v_prec_4020_);
return v_res_4021_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instToStringURIReference___lam__0(lean_object* v_x_4028_){
_start:
{
lean_object* v___y_4030_; lean_object* v___y_4031_; lean_object* v___y_4032_; lean_object* v___y_4033_; 
if (lean_ptr_tag(v_x_4028_) == 0)
{
lean_object* v_uri_4037_; lean_object* v_scheme_4038_; lean_object* v_authority_4039_; lean_object* v_path_4040_; lean_object* v_query_4041_; lean_object* v_fragment_4042_; lean_object* v___y_4044_; lean_object* v___y_4045_; lean_object* v___y_4046_; lean_object* v___y_4047_; lean_object* v___y_4055_; uint8_t v___y_4056_; lean_object* v___y_4067_; 
v_uri_4037_ = lean_ctor_get(v_x_4028_, 0);
lean_inc_ref(v_uri_4037_);
lean_dec_ref_known(v_x_4028_, 1);
v_scheme_4038_ = lean_ctor_get(v_uri_4037_, 0);
lean_inc_ref(v_scheme_4038_);
v_authority_4039_ = lean_ctor_get(v_uri_4037_, 1);
lean_inc(v_authority_4039_);
v_path_4040_ = lean_ctor_get(v_uri_4037_, 2);
lean_inc_ref(v_path_4040_);
v_query_4041_ = lean_ctor_get(v_uri_4037_, 3);
lean_inc(v_query_4041_);
v_fragment_4042_ = lean_ctor_get(v_uri_4037_, 4);
lean_inc(v_fragment_4042_);
lean_dec_ref(v_uri_4037_);
if (!lean_is_scalar(v_authority_4039_))
{
lean_object* v_val_4071_; lean_object* v_userInfo_4072_; lean_object* v_host_4073_; lean_object* v_port_4074_; lean_object* v___x_4075_; lean_object* v___y_4077_; lean_object* v___y_4078_; lean_object* v___y_4079_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4094_; 
v_val_4071_ = lean_ctor_get(v_authority_4039_, 0);
v_userInfo_4072_ = lean_ctor_get(v_val_4071_, 0);
v_host_4073_ = lean_ctor_get(v_val_4071_, 1);
v_port_4074_ = lean_ctor_get(v_val_4071_, 2);
v___x_4075_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
if (!lean_is_scalar(v_userInfo_4072_))
{
lean_object* v_val_4106_; lean_object* v_password_4107_; 
v_val_4106_ = lean_ctor_get(v_userInfo_4072_, 0);
v_password_4107_ = lean_ctor_get(v_val_4106_, 1);
if (!lean_is_scalar(v_password_4107_))
{
lean_object* v_username_4112_; lean_object* v_val_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; 
v_username_4112_ = lean_ctor_get(v_val_4106_, 0);
v_val_4113_ = lean_ctor_get(v_password_4107_, 0);
lean_inc_ref(v_username_4112_);
v___x_4114_ = lean_string_from_utf8_unchecked(v_username_4112_);
v___x_4115_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4116_ = lean_string_append(v___x_4114_, v___x_4115_);
lean_inc(v_val_4113_);
v___x_4117_ = lean_string_from_utf8_unchecked(v_val_4113_);
v___x_4118_ = lean_string_append(v___x_4116_, v___x_4117_);
lean_dec_ref(v___x_4117_);
v___x_4119_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_4120_ = lean_string_append(v___x_4118_, v___x_4119_);
v___y_4094_ = v___x_4120_;
goto v___jp_4093_;
}
else
{
lean_object* v_username_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v_username_4108_ = lean_ctor_get(v_val_4106_, 0);
lean_inc_ref(v_username_4108_);
v___x_4109_ = lean_string_from_utf8_unchecked(v_username_4108_);
v___x_4110_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_4111_ = lean_string_append(v___x_4109_, v___x_4110_);
v___y_4094_ = v___x_4111_;
goto v___jp_4093_;
}
}
else
{
lean_object* v___x_4105_; 
v___x_4105_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4094_ = v___x_4105_;
goto v___jp_4093_;
}
v___jp_4076_:
{
lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4080_ = lean_string_append(v___y_4078_, v___y_4077_);
lean_dec_ref(v___y_4077_);
v___x_4081_ = lean_string_append(v___x_4080_, v___y_4079_);
lean_dec_ref(v___y_4079_);
v___x_4082_ = lean_string_append(v___x_4075_, v___x_4081_);
lean_dec_ref(v___x_4081_);
v___y_4067_ = v___x_4082_;
goto v___jp_4066_;
}
v___jp_4083_:
{
if (!lean_is_scalar(v_port_4074_))
{
uint16_t v_port_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; 
v_port_4088_ = lean_ctor_get_uint16(v_port_4074_, 0);
v___x_4089_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4090_ = lean_uint16_to_nat(v_port_4088_);
v___x_4091_ = l_Nat_reprFast(v___x_4090_);
v___x_4092_ = lean_string_append(v___x_4089_, v___x_4091_);
lean_dec_ref(v___x_4091_);
v___y_4077_ = v___y_4085_;
v___y_4078_ = v___y_4084_;
v___y_4079_ = v___x_4092_;
goto v___jp_4076_;
}
else
switch(lean_unbox(v_port_4074_))
{
case 0:
{
lean_object* v___x_4086_; 
v___x_4086_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4077_ = v___y_4085_;
v___y_4078_ = v___y_4084_;
v___y_4079_ = v___x_4086_;
goto v___jp_4076_;
}
case 1:
{
lean_object* v___x_4087_; 
v___x_4087_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_4077_ = v___y_4085_;
v___y_4078_ = v___y_4084_;
v___y_4079_ = v___x_4087_;
goto v___jp_4076_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_4093_:
{
switch(lean_obj_tag(v_host_4073_))
{
case 0:
{
lean_object* v_name_4095_; 
v_name_4095_ = lean_ctor_get(v_host_4073_, 0);
lean_inc_ref(v_name_4095_);
v___y_4084_ = v___y_4094_;
v___y_4085_ = v_name_4095_;
goto v___jp_4083_;
}
case 1:
{
lean_object* v_ipv4_4096_; lean_object* v___x_4097_; 
v_ipv4_4096_ = lean_ctor_get(v_host_4073_, 0);
v___x_4097_ = lean_uv_ntop_v4(v_ipv4_4096_);
v___y_4084_ = v___y_4094_;
v___y_4085_ = v___x_4097_;
goto v___jp_4083_;
}
case 2:
{
lean_object* v_ipv6_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; 
v_ipv6_4098_ = lean_ctor_get(v_host_4073_, 0);
v___x_4099_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4100_ = lean_uv_ntop_v6(v_ipv6_4098_);
v___x_4101_ = lean_string_append(v___x_4099_, v___x_4100_);
lean_dec_ref(v___x_4100_);
v___x_4102_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4103_ = lean_string_append(v___x_4101_, v___x_4102_);
v___y_4084_ = v___y_4094_;
v___y_4085_ = v___x_4103_;
goto v___jp_4083_;
}
case 3:
{
lean_object* v___x_4104_; 
v___x_4104_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4084_ = v___y_4094_;
v___y_4085_ = v___x_4104_;
goto v___jp_4083_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_4070_; 
v___x_4070_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4067_ = v___x_4070_;
goto v___jp_4066_;
}
v___jp_4043_:
{
lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; 
v___x_4048_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4049_ = lean_string_append(v_scheme_4038_, v___x_4048_);
v___x_4050_ = lean_string_append(v___x_4049_, v___y_4045_);
lean_dec_ref(v___y_4045_);
v___x_4051_ = lean_string_append(v___x_4050_, v___y_4044_);
lean_dec_ref(v___y_4044_);
v___x_4052_ = lean_string_append(v___x_4051_, v___y_4046_);
lean_dec_ref(v___y_4046_);
v___x_4053_ = lean_string_append(v___x_4052_, v___y_4047_);
lean_dec_ref(v___y_4047_);
return v___x_4053_;
}
v___jp_4054_:
{
uint8_t v___x_4057_; lean_object* v_pathPart_4058_; lean_object* v_queryPart_4059_; 
v___x_4057_ = 1;
v_pathPart_4058_ = l_Std_Http_URI_Path_render(v_path_4040_, v___y_4056_, v___x_4057_);
v_queryPart_4059_ = l_Std_Http_URI_Query_formatOption(v_query_4041_);
if (!lean_is_scalar(v_fragment_4042_))
{
lean_object* v_val_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; 
v_val_4061_ = lean_ctor_get(v_fragment_4042_, 0);
lean_inc(v_val_4061_);
lean_dec_ref_known(v_fragment_4042_, 1);
v___x_4062_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__0));
v___x_4063_ = l_Std_Http_URI_EncodedFragment_encode(v_val_4061_);
v___x_4064_ = lean_string_from_utf8_unchecked(v___x_4063_);
v___x_4065_ = lean_string_append(v___x_4062_, v___x_4064_);
lean_dec_ref(v___x_4064_);
v___y_4044_ = v_pathPart_4058_;
v___y_4045_ = v___y_4055_;
v___y_4046_ = v_queryPart_4059_;
v___y_4047_ = v___x_4065_;
goto v___jp_4043_;
}
else
{
lean_object* v___x_4060_; 
v___x_4060_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4044_ = v_pathPart_4058_;
v___y_4045_ = v___y_4055_;
v___y_4046_ = v_queryPart_4059_;
v___y_4047_ = v___x_4060_;
goto v___jp_4043_;
}
}
v___jp_4066_:
{
if (!lean_is_scalar(v_authority_4039_))
{
uint8_t v___x_4069_; 
lean_dec_ref_known(v_authority_4039_, 1);
v___x_4069_ = 1;
v___y_4055_ = v___y_4067_;
v___y_4056_ = v___x_4069_;
goto v___jp_4054_;
}
else
{
uint8_t v___x_4068_; 
v___x_4068_ = 0;
v___y_4055_ = v___y_4067_;
v___y_4056_ = v___x_4068_;
goto v___jp_4054_;
}
}
}
else
{
lean_object* v_ref_4121_; lean_object* v_authority_4122_; lean_object* v_path_4123_; lean_object* v_query_4124_; lean_object* v_fragment_4125_; lean_object* v___y_4127_; uint8_t v___y_4128_; lean_object* v___y_4139_; 
v_ref_4121_ = lean_ctor_get(v_x_4028_, 0);
lean_inc_ref(v_ref_4121_);
lean_dec_ref_known(v_x_4028_, 1);
v_authority_4122_ = lean_ctor_get(v_ref_4121_, 0);
lean_inc(v_authority_4122_);
v_path_4123_ = lean_ctor_get(v_ref_4121_, 1);
lean_inc_ref(v_path_4123_);
v_query_4124_ = lean_ctor_get(v_ref_4121_, 2);
lean_inc(v_query_4124_);
v_fragment_4125_ = lean_ctor_get(v_ref_4121_, 3);
lean_inc(v_fragment_4125_);
lean_dec_ref(v_ref_4121_);
if (!lean_is_scalar(v_authority_4122_))
{
lean_object* v_val_4143_; lean_object* v_userInfo_4144_; lean_object* v_host_4145_; lean_object* v_port_4146_; lean_object* v___x_4147_; lean_object* v___y_4149_; lean_object* v___y_4150_; lean_object* v___y_4151_; lean_object* v___y_4156_; lean_object* v___y_4157_; lean_object* v___y_4166_; 
v_val_4143_ = lean_ctor_get(v_authority_4122_, 0);
v_userInfo_4144_ = lean_ctor_get(v_val_4143_, 0);
v_host_4145_ = lean_ctor_get(v_val_4143_, 1);
v_port_4146_ = lean_ctor_get(v_val_4143_, 2);
v___x_4147_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
if (!lean_is_scalar(v_userInfo_4144_))
{
lean_object* v_val_4178_; lean_object* v_password_4179_; 
v_val_4178_ = lean_ctor_get(v_userInfo_4144_, 0);
v_password_4179_ = lean_ctor_get(v_val_4178_, 1);
if (!lean_is_scalar(v_password_4179_))
{
lean_object* v_username_4184_; lean_object* v_val_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; 
v_username_4184_ = lean_ctor_get(v_val_4178_, 0);
v_val_4185_ = lean_ctor_get(v_password_4179_, 0);
lean_inc_ref(v_username_4184_);
v___x_4186_ = lean_string_from_utf8_unchecked(v_username_4184_);
v___x_4187_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4188_ = lean_string_append(v___x_4186_, v___x_4187_);
lean_inc(v_val_4185_);
v___x_4189_ = lean_string_from_utf8_unchecked(v_val_4185_);
v___x_4190_ = lean_string_append(v___x_4188_, v___x_4189_);
lean_dec_ref(v___x_4189_);
v___x_4191_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_4192_ = lean_string_append(v___x_4190_, v___x_4191_);
v___y_4166_ = v___x_4192_;
goto v___jp_4165_;
}
else
{
lean_object* v_username_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v_username_4180_ = lean_ctor_get(v_val_4178_, 0);
lean_inc_ref(v_username_4180_);
v___x_4181_ = lean_string_from_utf8_unchecked(v_username_4180_);
v___x_4182_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__1));
v___x_4183_ = lean_string_append(v___x_4181_, v___x_4182_);
v___y_4166_ = v___x_4183_;
goto v___jp_4165_;
}
}
else
{
lean_object* v___x_4177_; 
v___x_4177_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4166_ = v___x_4177_;
goto v___jp_4165_;
}
v___jp_4148_:
{
lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4152_ = lean_string_append(v___y_4149_, v___y_4150_);
lean_dec_ref(v___y_4150_);
v___x_4153_ = lean_string_append(v___x_4152_, v___y_4151_);
lean_dec_ref(v___y_4151_);
v___x_4154_ = lean_string_append(v___x_4147_, v___x_4153_);
lean_dec_ref(v___x_4153_);
v___y_4139_ = v___x_4154_;
goto v___jp_4138_;
}
v___jp_4155_:
{
if (!lean_is_scalar(v_port_4146_))
{
uint16_t v_port_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; 
v_port_4160_ = lean_ctor_get_uint16(v_port_4146_, 0);
v___x_4161_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4162_ = lean_uint16_to_nat(v_port_4160_);
v___x_4163_ = l_Nat_reprFast(v___x_4162_);
v___x_4164_ = lean_string_append(v___x_4161_, v___x_4163_);
lean_dec_ref(v___x_4163_);
v___y_4149_ = v___y_4156_;
v___y_4150_ = v___y_4157_;
v___y_4151_ = v___x_4164_;
goto v___jp_4148_;
}
else
switch(lean_unbox(v_port_4146_))
{
case 0:
{
lean_object* v___x_4158_; 
v___x_4158_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4149_ = v___y_4156_;
v___y_4150_ = v___y_4157_;
v___y_4151_ = v___x_4158_;
goto v___jp_4148_;
}
case 1:
{
lean_object* v___x_4159_; 
v___x_4159_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_4149_ = v___y_4156_;
v___y_4150_ = v___y_4157_;
v___y_4151_ = v___x_4159_;
goto v___jp_4148_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_4165_:
{
switch(lean_obj_tag(v_host_4145_))
{
case 0:
{
lean_object* v_name_4167_; 
v_name_4167_ = lean_ctor_get(v_host_4145_, 0);
lean_inc_ref(v_name_4167_);
v___y_4156_ = v___y_4166_;
v___y_4157_ = v_name_4167_;
goto v___jp_4155_;
}
case 1:
{
lean_object* v_ipv4_4168_; lean_object* v___x_4169_; 
v_ipv4_4168_ = lean_ctor_get(v_host_4145_, 0);
v___x_4169_ = lean_uv_ntop_v4(v_ipv4_4168_);
v___y_4156_ = v___y_4166_;
v___y_4157_ = v___x_4169_;
goto v___jp_4155_;
}
case 2:
{
lean_object* v_ipv6_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; 
v_ipv6_4170_ = lean_ctor_get(v_host_4145_, 0);
v___x_4171_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4172_ = lean_uv_ntop_v6(v_ipv6_4170_);
v___x_4173_ = lean_string_append(v___x_4171_, v___x_4172_);
lean_dec_ref(v___x_4172_);
v___x_4174_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4175_ = lean_string_append(v___x_4173_, v___x_4174_);
v___y_4156_ = v___y_4166_;
v___y_4157_ = v___x_4175_;
goto v___jp_4155_;
}
case 3:
{
lean_object* v___x_4176_; 
v___x_4176_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4156_ = v___y_4166_;
v___y_4157_ = v___x_4176_;
goto v___jp_4155_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_4142_; 
v___x_4142_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4139_ = v___x_4142_;
goto v___jp_4138_;
}
v___jp_4126_:
{
uint8_t v___x_4129_; lean_object* v_pathPart_4130_; lean_object* v_queryPart_4131_; 
v___x_4129_ = 0;
v_pathPart_4130_ = l_Std_Http_URI_Path_render(v_path_4123_, v___y_4128_, v___x_4129_);
v_queryPart_4131_ = l_Std_Http_URI_Query_formatOption(v_query_4124_);
if (!lean_is_scalar(v_fragment_4125_))
{
lean_object* v_val_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; 
v_val_4133_ = lean_ctor_get(v_fragment_4125_, 0);
lean_inc(v_val_4133_);
lean_dec_ref_known(v_fragment_4125_, 1);
v___x_4134_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__0));
v___x_4135_ = l_Std_Http_URI_EncodedFragment_encode(v_val_4133_);
v___x_4136_ = lean_string_from_utf8_unchecked(v___x_4135_);
v___x_4137_ = lean_string_append(v___x_4134_, v___x_4136_);
lean_dec_ref(v___x_4136_);
v___y_4030_ = v_pathPart_4130_;
v___y_4031_ = v___y_4127_;
v___y_4032_ = v_queryPart_4131_;
v___y_4033_ = v___x_4137_;
goto v___jp_4029_;
}
else
{
lean_object* v___x_4132_; 
v___x_4132_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4030_ = v_pathPart_4130_;
v___y_4031_ = v___y_4127_;
v___y_4032_ = v_queryPart_4131_;
v___y_4033_ = v___x_4132_;
goto v___jp_4029_;
}
}
v___jp_4138_:
{
if (!lean_is_scalar(v_authority_4122_))
{
uint8_t v___x_4141_; 
lean_dec_ref_known(v_authority_4122_, 1);
v___x_4141_ = 1;
v___y_4127_ = v___y_4139_;
v___y_4128_ = v___x_4141_;
goto v___jp_4126_;
}
else
{
uint8_t v___x_4140_; 
v___x_4140_ = 0;
v___y_4127_ = v___y_4139_;
v___y_4128_ = v___x_4140_;
goto v___jp_4126_;
}
}
}
v___jp_4029_:
{
lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
v___x_4034_ = lean_string_append(v___y_4031_, v___y_4030_);
lean_dec_ref(v___y_4030_);
v___x_4035_ = lean_string_append(v___x_4034_, v___y_4032_);
lean_dec_ref(v___y_4032_);
v___x_4036_ = lean_string_append(v___x_4035_, v___y_4033_);
lean_dec_ref(v___y_4033_);
return v___x_4036_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorIdx___impl(lean_object* v_x_4195_){
_start:
{
lean_object* v___x_4196_; 
v___x_4196_ = lean_obj_tag_nat(v_x_4195_);
return v___x_4196_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorIdx___impl___boxed(lean_object* v_x_4197_){
_start:
{
lean_object* v_res_4198_; 
v_res_4198_ = l_Std_Http_RequestTarget_ctorIdx___impl(v_x_4197_);
lean_dec(v_x_4197_);
return v_res_4198_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim___redArg(lean_object* v_t_4199_, lean_object* v_k_4200_){
_start:
{
switch(lean_obj_tag(v_t_4199_))
{
case 0:
{
lean_object* v_path_4201_; lean_object* v_query_4202_; lean_object* v___x_4203_; 
v_path_4201_ = lean_ctor_get(v_t_4199_, 0);
lean_inc_ref(v_path_4201_);
v_query_4202_ = lean_ctor_get(v_t_4199_, 1);
lean_inc(v_query_4202_);
lean_dec_ref_known(v_t_4199_, 2);
v___x_4203_ = lean_apply_2(v_k_4200_, v_path_4201_, v_query_4202_);
return v___x_4203_;
}
case 3:
{
return v_k_4200_;
}
default: 
{
lean_object* v_uri_4204_; lean_object* v___x_4205_; 
v_uri_4204_ = lean_ctor_get(v_t_4199_, 0);
lean_inc_ref(v_uri_4204_);
lean_dec(v_t_4199_);
v___x_4205_ = lean_apply_1(v_k_4200_, v_uri_4204_);
return v___x_4205_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim(lean_object* v_motive_4206_, lean_object* v_ctorIdx_4207_, lean_object* v_t_4208_, lean_object* v_h_4209_, lean_object* v_k_4210_){
_start:
{
lean_object* v___x_4211_; 
v___x_4211_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4208_, v_k_4210_);
return v___x_4211_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_ctorElim___boxed(lean_object* v_motive_4212_, lean_object* v_ctorIdx_4213_, lean_object* v_t_4214_, lean_object* v_h_4215_, lean_object* v_k_4216_){
_start:
{
lean_object* v_res_4217_; 
v_res_4217_ = l_Std_Http_RequestTarget_ctorElim(v_motive_4212_, v_ctorIdx_4213_, v_t_4214_, v_h_4215_, v_k_4216_);
lean_dec(v_ctorIdx_4213_);
return v_res_4217_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_elim___redArg(lean_object* v_t_4218_, lean_object* v_originForm_4219_){
_start:
{
lean_object* v___x_4220_; 
v___x_4220_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4218_, v_originForm_4219_);
return v___x_4220_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_originForm_elim(lean_object* v_motive_4221_, lean_object* v_t_4222_, lean_object* v_h_4223_, lean_object* v_originForm_4224_){
_start:
{
lean_object* v___x_4225_; 
v___x_4225_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4222_, v_originForm_4224_);
return v___x_4225_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_absoluteForm_elim___redArg(lean_object* v_t_4226_, lean_object* v_absoluteForm_4227_){
_start:
{
lean_object* v___x_4228_; 
v___x_4228_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4226_, v_absoluteForm_4227_);
return v___x_4228_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_absoluteForm_elim(lean_object* v_motive_4229_, lean_object* v_t_4230_, lean_object* v_h_4231_, lean_object* v_absoluteForm_4232_){
_start:
{
lean_object* v___x_4233_; 
v___x_4233_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4230_, v_absoluteForm_4232_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authorityForm_elim___redArg(lean_object* v_t_4234_, lean_object* v_authorityForm_4235_){
_start:
{
lean_object* v___x_4236_; 
v___x_4236_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4234_, v_authorityForm_4235_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authorityForm_elim(lean_object* v_motive_4237_, lean_object* v_t_4238_, lean_object* v_h_4239_, lean_object* v_authorityForm_4240_){
_start:
{
lean_object* v___x_4241_; 
v___x_4241_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4238_, v_authorityForm_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_asteriskForm_elim___redArg(lean_object* v_t_4242_, lean_object* v_asteriskForm_4243_){
_start:
{
lean_object* v___x_4244_; 
v___x_4244_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4242_, v_asteriskForm_4243_);
return v___x_4244_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_asteriskForm_elim(lean_object* v_motive_4245_, lean_object* v_t_4246_, lean_object* v_h_4247_, lean_object* v_asteriskForm_4248_){
_start:
{
lean_object* v___x_4249_; 
v___x_4249_ = l_Std_Http_RequestTarget_ctorElim___redArg(v_t_4246_, v_asteriskForm_4248_);
return v___x_4249_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprRequestTarget_repr(lean_object* v_x_4276_, lean_object* v_prec_4277_){
_start:
{
lean_object* v___y_4279_; 
switch(lean_obj_tag(v_x_4276_))
{
case 0:
{
lean_object* v_path_4285_; lean_object* v_query_4286_; lean_object* v___x_4288_; uint8_t v_isShared_4289_; uint8_t v_isSharedCheck_4310_; 
v_path_4285_ = lean_ctor_get(v_x_4276_, 0);
v_query_4286_ = lean_ctor_get(v_x_4276_, 1);
v_isSharedCheck_4310_ = !lean_is_exclusive(v_x_4276_);
if (v_isSharedCheck_4310_ == 0)
{
v___x_4288_ = v_x_4276_;
v_isShared_4289_ = v_isSharedCheck_4310_;
goto v_resetjp_4287_;
}
else
{
lean_inc(v_query_4286_);
lean_inc(v_path_4285_);
lean_dec(v_x_4276_);
v___x_4288_ = lean_box(0);
v_isShared_4289_ = v_isSharedCheck_4310_;
goto v_resetjp_4287_;
}
v_resetjp_4287_:
{
lean_object* v___y_4291_; lean_object* v___x_4306_; uint8_t v___x_4307_; 
v___x_4306_ = lean_unsigned_to_nat(1024u);
v___x_4307_ = lean_nat_dec_le(v___x_4306_, v_prec_4277_);
if (v___x_4307_ == 0)
{
lean_object* v___x_4308_; 
v___x_4308_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_4291_ = v___x_4308_;
goto v___jp_4290_;
}
else
{
lean_object* v___x_4309_; 
v___x_4309_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_4291_ = v___x_4309_;
goto v___jp_4290_;
}
v___jp_4290_:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4297_; 
v___x_4292_ = lean_box(1);
v___x_4293_ = ((lean_object*)(l_Std_Http_instReprRequestTarget_repr___closed__4));
v___x_4294_ = lean_unsigned_to_nat(1024u);
v___x_4295_ = l_Std_Http_URI_instReprPath_repr___redArg(v_path_4285_);
if (v_isShared_4289_ == 0)
{
lean_ctor_set_tag(v___x_4288_, 5);
lean_ctor_set(v___x_4288_, 1, v___x_4295_);
lean_ctor_set(v___x_4288_, 0, v___x_4293_);
v___x_4297_ = v___x_4288_;
goto v_reusejp_4296_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4293_);
lean_ctor_set(v_reuseFailAlloc_4305_, 1, v___x_4295_);
v___x_4297_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4296_;
}
v_reusejp_4296_:
{
lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; uint8_t v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; 
v___x_4298_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
lean_ctor_set(v___x_4298_, 1, v___x_4292_);
v___x_4299_ = l_Option_repr___at___00Std_Http_instReprURI_repr_spec__1(v_query_4286_, v___x_4294_);
v___x_4300_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4298_);
lean_ctor_set(v___x_4300_, 1, v___x_4299_);
lean_inc(v___y_4291_);
v___x_4301_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4301_, 0, v___y_4291_);
lean_ctor_set(v___x_4301_, 1, v___x_4300_);
v___x_4302_ = 0;
v___x_4303_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_4303_, 0, v___x_4301_);
lean_ctor_set_uint8(v___x_4303_, sizeof(void*)*1, v___x_4302_);
v___x_4304_ = l_Repr_addAppParen(v___x_4303_, v_prec_4277_);
return v___x_4304_;
}
}
}
}
case 1:
{
lean_object* v_uri_4311_; lean_object* v___y_4313_; lean_object* v___x_4321_; uint8_t v___x_4322_; 
v_uri_4311_ = lean_ctor_get(v_x_4276_, 0);
lean_inc_ref(v_uri_4311_);
lean_dec_ref_known(v_x_4276_, 1);
v___x_4321_ = lean_unsigned_to_nat(1024u);
v___x_4322_ = lean_nat_dec_le(v___x_4321_, v_prec_4277_);
if (v___x_4322_ == 0)
{
lean_object* v___x_4323_; 
v___x_4323_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_4313_ = v___x_4323_;
goto v___jp_4312_;
}
else
{
lean_object* v___x_4324_; 
v___x_4324_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_4313_ = v___x_4324_;
goto v___jp_4312_;
}
v___jp_4312_:
{
lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; uint8_t v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; 
v___x_4314_ = ((lean_object*)(l_Std_Http_instReprRequestTarget_repr___closed__7));
v___x_4315_ = l_Std_Http_instReprURI_repr___redArg(v_uri_4311_);
v___x_4316_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4314_);
lean_ctor_set(v___x_4316_, 1, v___x_4315_);
lean_inc(v___y_4313_);
v___x_4317_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4317_, 0, v___y_4313_);
lean_ctor_set(v___x_4317_, 1, v___x_4316_);
v___x_4318_ = 0;
v___x_4319_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_4319_, 0, v___x_4317_);
lean_ctor_set_uint8(v___x_4319_, sizeof(void*)*1, v___x_4318_);
v___x_4320_ = l_Repr_addAppParen(v___x_4319_, v_prec_4277_);
return v___x_4320_;
}
}
case 2:
{
lean_object* v_authority_4325_; lean_object* v___y_4327_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v_authority_4325_ = lean_ctor_get(v_x_4276_, 0);
lean_inc_ref(v_authority_4325_);
lean_dec_ref_known(v_x_4276_, 1);
v___x_4335_ = lean_unsigned_to_nat(1024u);
v___x_4336_ = lean_nat_dec_le(v___x_4335_, v_prec_4277_);
if (v___x_4336_ == 0)
{
lean_object* v___x_4337_; 
v___x_4337_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_4327_ = v___x_4337_;
goto v___jp_4326_;
}
else
{
lean_object* v___x_4338_; 
v___x_4338_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_4327_ = v___x_4338_;
goto v___jp_4326_;
}
v___jp_4326_:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; uint8_t v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; 
v___x_4328_ = ((lean_object*)(l_Std_Http_instReprRequestTarget_repr___closed__10));
v___x_4329_ = l_Std_Http_URI_instReprAuthority_repr___redArg(v_authority_4325_);
v___x_4330_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4328_);
lean_ctor_set(v___x_4330_, 1, v___x_4329_);
lean_inc(v___y_4327_);
v___x_4331_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4331_, 0, v___y_4327_);
lean_ctor_set(v___x_4331_, 1, v___x_4330_);
v___x_4332_ = 0;
v___x_4333_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_4333_, 0, v___x_4331_);
lean_ctor_set_uint8(v___x_4333_, sizeof(void*)*1, v___x_4332_);
v___x_4334_ = l_Repr_addAppParen(v___x_4333_, v_prec_4277_);
return v___x_4334_;
}
}
case 3:
{
lean_object* v___x_4339_; uint8_t v___x_4340_; 
v___x_4339_ = lean_unsigned_to_nat(1024u);
v___x_4340_ = lean_nat_dec_le(v___x_4339_, v_prec_4277_);
if (v___x_4340_ == 0)
{
lean_object* v___x_4341_; 
v___x_4341_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__6, &l_Std_Http_URI_instReprHost___lam__0___closed__6_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__6);
v___y_4279_ = v___x_4341_;
goto v___jp_4278_;
}
else
{
lean_object* v___x_4342_; 
v___x_4342_ = lean_obj_once(&l_Std_Http_URI_instReprHost___lam__0___closed__7, &l_Std_Http_URI_instReprHost___lam__0___closed__7_once, _init_l_Std_Http_URI_instReprHost___lam__0___closed__7);
v___y_4279_ = v___x_4342_;
goto v___jp_4278_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_4278_:
{
lean_object* v___x_4280_; lean_object* v___x_4281_; uint8_t v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; 
v___x_4280_ = ((lean_object*)(l_Std_Http_instReprRequestTarget_repr___closed__1));
lean_inc(v___y_4279_);
v___x_4281_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4281_, 0, v___y_4279_);
lean_ctor_set(v___x_4281_, 1, v___x_4280_);
v___x_4282_ = 0;
v___x_4283_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_4283_, 0, v___x_4281_);
lean_ctor_set_uint8(v___x_4283_, sizeof(void*)*1, v___x_4282_);
v___x_4284_ = l_Repr_addAppParen(v___x_4283_, v_prec_4277_);
return v___x_4284_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_instReprRequestTarget_repr___boxed(lean_object* v_x_4343_, lean_object* v_prec_4344_){
_start:
{
lean_object* v_res_4345_; 
v_res_4345_ = l_Std_Http_instReprRequestTarget_repr(v_x_4343_, v_prec_4344_);
lean_dec(v_prec_4344_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_path(lean_object* v_x_4351_){
_start:
{
switch(lean_obj_tag(v_x_4351_))
{
case 0:
{
lean_object* v_path_4352_; 
v_path_4352_ = lean_ctor_get(v_x_4351_, 0);
lean_inc_ref(v_path_4352_);
return v_path_4352_;
}
case 1:
{
lean_object* v_uri_4353_; lean_object* v_path_4354_; 
v_uri_4353_ = lean_ctor_get(v_x_4351_, 0);
v_path_4354_ = lean_ctor_get(v_uri_4353_, 2);
lean_inc_ref(v_path_4354_);
return v_path_4354_;
}
default: 
{
lean_object* v___x_4355_; 
v___x_4355_ = ((lean_object*)(l_Std_Http_RequestTarget_path___closed__0));
return v___x_4355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_path___boxed(lean_object* v_x_4356_){
_start:
{
lean_object* v_res_4357_; 
v_res_4357_ = l_Std_Http_RequestTarget_path(v_x_4356_);
lean_dec(v_x_4356_);
return v_res_4357_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_query(lean_object* v_x_4358_){
_start:
{
switch(lean_obj_tag(v_x_4358_))
{
case 0:
{
lean_object* v_query_4359_; 
v_query_4359_ = lean_ctor_get(v_x_4358_, 1);
if (!lean_is_scalar(v_query_4359_))
{
lean_object* v_val_4361_; 
v_val_4361_ = lean_ctor_get(v_query_4359_, 0);
lean_inc(v_val_4361_);
return v_val_4361_;
}
else
{
lean_object* v___x_4360_; 
v___x_4360_ = ((lean_object*)(l_Std_Http_URI_Query_empty));
return v___x_4360_;
}
}
case 1:
{
lean_object* v_uri_4362_; lean_object* v_query_4363_; 
v_uri_4362_ = lean_ctor_get(v_x_4358_, 0);
v_query_4363_ = lean_ctor_get(v_uri_4362_, 3);
if (!lean_is_scalar(v_query_4363_))
{
lean_object* v_val_4365_; 
v_val_4365_ = lean_ctor_get(v_query_4363_, 0);
lean_inc(v_val_4365_);
return v_val_4365_;
}
else
{
lean_object* v___x_4364_; 
v___x_4364_ = ((lean_object*)(l_Std_Http_URI_Query_empty));
return v___x_4364_;
}
}
default: 
{
lean_object* v___x_4366_; 
v___x_4366_ = ((lean_object*)(l_Std_Http_URI_Query_empty));
return v___x_4366_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_query___boxed(lean_object* v_x_4367_){
_start:
{
lean_object* v_res_4368_; 
v_res_4368_ = l_Std_Http_RequestTarget_query(v_x_4367_);
lean_dec(v_x_4367_);
return v_res_4368_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_authority_x3f(lean_object* v_x_4369_){
_start:
{
switch(lean_obj_tag(v_x_4369_))
{
case 2:
{
lean_object* v_authority_4370_; lean_object* v___x_4372_; uint8_t v_isShared_4373_; uint8_t v_isSharedCheck_4377_; 
v_authority_4370_ = lean_ctor_get(v_x_4369_, 0);
v_isSharedCheck_4377_ = !lean_is_exclusive(v_x_4369_);
if (v_isSharedCheck_4377_ == 0)
{
v___x_4372_ = v_x_4369_;
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
else
{
lean_inc(v_authority_4370_);
lean_dec(v_x_4369_);
v___x_4372_ = lean_box(0);
v_isShared_4373_ = v_isSharedCheck_4377_;
goto v_resetjp_4371_;
}
v_resetjp_4371_:
{
lean_object* v___x_4375_; 
if (v_isShared_4373_ == 0)
{
lean_ctor_set_tag(v___x_4372_, 1);
v___x_4375_ = v___x_4372_;
goto v_reusejp_4374_;
}
else
{
lean_object* v_reuseFailAlloc_4376_; 
v_reuseFailAlloc_4376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4376_, 0, v_authority_4370_);
v___x_4375_ = v_reuseFailAlloc_4376_;
goto v_reusejp_4374_;
}
v_reusejp_4374_:
{
return v___x_4375_;
}
}
}
case 1:
{
lean_object* v_uri_4378_; lean_object* v_authority_4379_; 
v_uri_4378_ = lean_ctor_get(v_x_4369_, 0);
lean_inc_ref(v_uri_4378_);
lean_dec_ref_known(v_x_4369_, 1);
v_authority_4379_ = lean_ctor_get(v_uri_4378_, 1);
lean_inc(v_authority_4379_);
lean_dec_ref(v_uri_4378_);
return v_authority_4379_;
}
default: 
{
lean_object* v___x_4380_; 
lean_dec(v_x_4369_);
v___x_4380_ = lean_box(0);
return v___x_4380_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_instToString___lam__0(lean_object* v_x_4382_){
_start:
{
switch(lean_obj_tag(v_x_4382_))
{
case 0:
{
lean_object* v_path_4383_; lean_object* v_query_4384_; lean_object* v___y_4386_; uint8_t v___x_4389_; lean_object* v_pathStr_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; uint8_t v___x_4393_; 
v_path_4383_ = lean_ctor_get(v_x_4382_, 0);
lean_inc_ref(v_path_4383_);
v_query_4384_ = lean_ctor_get(v_x_4382_, 1);
lean_inc(v_query_4384_);
lean_dec_ref_known(v_x_4382_, 2);
v___x_4389_ = 1;
v_pathStr_4390_ = l_Std_Http_URI_Path_render(v_path_4383_, v___x_4389_, v___x_4389_);
v___x_4391_ = lean_string_utf8_byte_size(v_pathStr_4390_);
v___x_4392_ = lean_unsigned_to_nat(0u);
v___x_4393_ = lean_nat_dec_eq(v___x_4391_, v___x_4392_);
if (v___x_4393_ == 0)
{
v___y_4386_ = v_pathStr_4390_;
goto v___jp_4385_;
}
else
{
lean_object* v___x_4394_; 
lean_dec_ref(v_pathStr_4390_);
v___x_4394_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__0));
v___y_4386_ = v___x_4394_;
goto v___jp_4385_;
}
v___jp_4385_:
{
lean_object* v_queryStr_4387_; lean_object* v___x_4388_; 
v_queryStr_4387_ = l_Std_Http_URI_Query_formatOption(v_query_4384_);
v___x_4388_ = lean_string_append(v___y_4386_, v_queryStr_4387_);
lean_dec_ref(v_queryStr_4387_);
return v___x_4388_;
}
}
case 1:
{
lean_object* v_uri_4395_; lean_object* v_scheme_4396_; lean_object* v_authority_4397_; lean_object* v_path_4398_; lean_object* v_query_4399_; lean_object* v___y_4401_; uint8_t v___y_4402_; lean_object* v___y_4412_; lean_object* v___y_4415_; lean_object* v___y_4416_; lean_object* v___y_4417_; lean_object* v___y_4418_; lean_object* v___y_4419_; lean_object* v_port_4425_; lean_object* v___y_4426_; lean_object* v___y_4427_; lean_object* v___y_4428_; lean_object* v___y_4429_; 
v_uri_4395_ = lean_ctor_get(v_x_4382_, 0);
lean_inc_ref(v_uri_4395_);
lean_dec_ref_known(v_x_4382_, 1);
v_scheme_4396_ = lean_ctor_get(v_uri_4395_, 0);
lean_inc_ref(v_scheme_4396_);
v_authority_4397_ = lean_ctor_get(v_uri_4395_, 1);
lean_inc(v_authority_4397_);
v_path_4398_ = lean_ctor_get(v_uri_4395_, 2);
lean_inc_ref(v_path_4398_);
v_query_4399_ = lean_ctor_get(v_uri_4395_, 3);
lean_inc(v_query_4399_);
lean_dec_ref(v_uri_4395_);
if (!lean_is_scalar(v_authority_4397_))
{
lean_object* v_val_4438_; lean_object* v___x_4440_; uint8_t v_isShared_4441_; uint8_t v_isSharedCheck_4467_; 
v_val_4438_ = lean_ctor_get(v_authority_4397_, 0);
v_isSharedCheck_4467_ = !lean_is_exclusive(v_authority_4397_);
if (v_isSharedCheck_4467_ == 0)
{
v___x_4440_ = v_authority_4397_;
v_isShared_4441_ = v_isSharedCheck_4467_;
goto v_resetjp_4439_;
}
else
{
lean_inc(v_val_4438_);
lean_dec(v_authority_4397_);
v___x_4440_ = lean_box(0);
v_isShared_4441_ = v_isSharedCheck_4467_;
goto v_resetjp_4439_;
}
v_resetjp_4439_:
{
lean_object* v_host_4442_; lean_object* v_port_4443_; lean_object* v___x_4445_; uint8_t v_isShared_4446_; uint8_t v_isSharedCheck_4465_; 
v_host_4442_ = lean_ctor_get(v_val_4438_, 1);
v_port_4443_ = lean_ctor_get(v_val_4438_, 2);
v_isSharedCheck_4465_ = !lean_is_exclusive(v_val_4438_);
if (v_isSharedCheck_4465_ == 0)
{
lean_object* v_unused_4466_; 
v_unused_4466_ = lean_ctor_get(v_val_4438_, 0);
lean_dec(v_unused_4466_);
v___x_4445_ = v_val_4438_;
v_isShared_4446_ = v_isSharedCheck_4465_;
goto v_resetjp_4444_;
}
else
{
lean_inc(v_port_4443_);
lean_inc(v_host_4442_);
lean_dec(v_val_4438_);
v___x_4445_ = lean_box(0);
v_isShared_4446_ = v_isSharedCheck_4465_;
goto v_resetjp_4444_;
}
v_resetjp_4444_:
{
lean_object* v___x_4447_; lean_object* v___x_4449_; 
v___x_4447_ = lean_box(0);
lean_inc(v_port_4443_);
lean_inc(v_host_4442_);
if (v_isShared_4446_ == 0)
{
lean_ctor_set(v___x_4445_, 0, v___x_4447_);
v___x_4449_ = v___x_4445_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v___x_4447_);
lean_ctor_set(v_reuseFailAlloc_4464_, 1, v_host_4442_);
lean_ctor_set(v_reuseFailAlloc_4464_, 2, v_port_4443_);
v___x_4449_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
lean_object* v___x_4451_; 
if (v_isShared_4441_ == 0)
{
lean_ctor_set(v___x_4440_, 0, v___x_4449_);
v___x_4451_ = v___x_4440_;
goto v_reusejp_4450_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v___x_4449_);
v___x_4451_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4450_;
}
v_reusejp_4450_:
{
lean_object* v___x_4452_; lean_object* v___x_4453_; 
v___x_4452_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
v___x_4453_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
switch(lean_obj_tag(v_host_4442_))
{
case 0:
{
lean_object* v_name_4454_; 
v_name_4454_ = lean_ctor_get(v_host_4442_, 0);
lean_inc_ref(v_name_4454_);
lean_dec_ref_known(v_host_4442_, 1);
v_port_4425_ = v_port_4443_;
v___y_4426_ = v___x_4452_;
v___y_4427_ = v___x_4451_;
v___y_4428_ = v___x_4453_;
v___y_4429_ = v_name_4454_;
goto v___jp_4424_;
}
case 1:
{
lean_object* v_ipv4_4455_; lean_object* v___x_4456_; 
v_ipv4_4455_ = lean_ctor_get(v_host_4442_, 0);
lean_inc_ref(v_ipv4_4455_);
lean_dec_ref_known(v_host_4442_, 1);
v___x_4456_ = lean_uv_ntop_v4(v_ipv4_4455_);
lean_dec_ref(v_ipv4_4455_);
v_port_4425_ = v_port_4443_;
v___y_4426_ = v___x_4452_;
v___y_4427_ = v___x_4451_;
v___y_4428_ = v___x_4453_;
v___y_4429_ = v___x_4456_;
goto v___jp_4424_;
}
case 2:
{
lean_object* v_ipv6_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; 
v_ipv6_4457_ = lean_ctor_get(v_host_4442_, 0);
lean_inc_ref(v_ipv6_4457_);
lean_dec_ref_known(v_host_4442_, 1);
v___x_4458_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4459_ = lean_uv_ntop_v6(v_ipv6_4457_);
lean_dec_ref(v_ipv6_4457_);
v___x_4460_ = lean_string_append(v___x_4458_, v___x_4459_);
lean_dec_ref(v___x_4459_);
v___x_4461_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4462_ = lean_string_append(v___x_4460_, v___x_4461_);
v_port_4425_ = v_port_4443_;
v___y_4426_ = v___x_4452_;
v___y_4427_ = v___x_4451_;
v___y_4428_ = v___x_4453_;
v___y_4429_ = v___x_4462_;
goto v___jp_4424_;
}
case 3:
{
v_port_4425_ = v_port_4443_;
v___y_4426_ = v___x_4452_;
v___y_4427_ = v___x_4451_;
v___y_4428_ = v___x_4453_;
v___y_4429_ = v___x_4453_;
goto v___jp_4424_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
else
{
lean_object* v___x_4437_; 
v___x_4437_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4412_ = v___x_4437_;
goto v___jp_4411_;
}
v___jp_4400_:
{
uint8_t v___x_4403_; lean_object* v_pathPart_4404_; lean_object* v_queryPart_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; 
v___x_4403_ = 1;
v_pathPart_4404_ = l_Std_Http_URI_Path_render(v_path_4398_, v___y_4402_, v___x_4403_);
v_queryPart_4405_ = l_Std_Http_URI_Query_formatOption(v_query_4399_);
v___x_4406_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4407_ = lean_string_append(v_scheme_4396_, v___x_4406_);
v___x_4408_ = lean_string_append(v___x_4407_, v___y_4401_);
lean_dec_ref(v___y_4401_);
v___x_4409_ = lean_string_append(v___x_4408_, v_pathPart_4404_);
lean_dec_ref(v_pathPart_4404_);
v___x_4410_ = lean_string_append(v___x_4409_, v_queryPart_4405_);
lean_dec_ref(v_queryPart_4405_);
return v___x_4410_;
}
v___jp_4411_:
{
uint8_t v___x_4413_; 
v___x_4413_ = 0;
lean_inc_ref(v___y_4412_);
v___y_4401_ = v___y_4412_;
v___y_4402_ = v___x_4413_;
goto v___jp_4400_;
}
v___jp_4414_:
{
lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; uint8_t v___x_4423_; 
lean_dec(v___y_4416_);
v___x_4420_ = lean_string_append(v___y_4418_, v___y_4415_);
lean_dec_ref(v___y_4415_);
v___x_4421_ = lean_string_append(v___x_4420_, v___y_4419_);
lean_dec_ref(v___y_4419_);
lean_inc_ref(v___y_4417_);
v___x_4422_ = lean_string_append(v___y_4417_, v___x_4421_);
lean_dec_ref(v___x_4421_);
v___x_4423_ = 1;
v___y_4401_ = v___x_4422_;
v___y_4402_ = v___x_4423_;
goto v___jp_4400_;
}
v___jp_4424_:
{
if (!lean_is_scalar(v_port_4425_))
{
uint16_t v_port_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; 
v_port_4432_ = lean_ctor_get_uint16(v_port_4425_, 0);
lean_dec_ref_known(v_port_4425_, 0);
v___x_4433_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4434_ = lean_uint16_to_nat(v_port_4432_);
v___x_4435_ = l_Nat_reprFast(v___x_4434_);
v___x_4436_ = lean_string_append(v___x_4433_, v___x_4435_);
lean_dec_ref(v___x_4435_);
v___y_4415_ = v___y_4429_;
v___y_4416_ = v___y_4427_;
v___y_4417_ = v___y_4426_;
v___y_4418_ = v___y_4428_;
v___y_4419_ = v___x_4436_;
goto v___jp_4414_;
}
else
switch(lean_unbox(v_port_4425_))
{
case 0:
{
lean_object* v___x_4430_; 
v___x_4430_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4415_ = v___y_4429_;
v___y_4416_ = v___y_4427_;
v___y_4417_ = v___y_4426_;
v___y_4418_ = v___y_4428_;
v___y_4419_ = v___x_4430_;
goto v___jp_4414_;
}
case 1:
{
lean_object* v___x_4431_; 
v___x_4431_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_4415_ = v___y_4429_;
v___y_4416_ = v___y_4427_;
v___y_4417_ = v___y_4426_;
v___y_4418_ = v___y_4428_;
v___y_4419_ = v___x_4431_;
goto v___jp_4414_;
}
default: LEAN_UNREACHABLE();
}
}
}
case 2:
{
lean_object* v_authority_4468_; lean_object* v_host_4469_; lean_object* v_port_4470_; lean_object* v___y_4472_; 
v_authority_4468_ = lean_ctor_get(v_x_4382_, 0);
lean_inc_ref(v_authority_4468_);
lean_dec_ref_known(v_x_4382_, 1);
v_host_4469_ = lean_ctor_get(v_authority_4468_, 1);
lean_inc(v_host_4469_);
v_port_4470_ = lean_ctor_get(v_authority_4468_, 2);
lean_inc(v_port_4470_);
lean_dec_ref(v_authority_4468_);
switch(lean_obj_tag(v_host_4469_))
{
case 0:
{
lean_object* v_name_4481_; 
v_name_4481_ = lean_ctor_get(v_host_4469_, 0);
lean_inc_ref(v_name_4481_);
lean_dec_ref_known(v_host_4469_, 1);
v___y_4472_ = v_name_4481_;
goto v___jp_4471_;
}
case 1:
{
lean_object* v_ipv4_4482_; lean_object* v___x_4483_; 
v_ipv4_4482_ = lean_ctor_get(v_host_4469_, 0);
lean_inc_ref(v_ipv4_4482_);
lean_dec_ref_known(v_host_4469_, 1);
v___x_4483_ = lean_uv_ntop_v4(v_ipv4_4482_);
lean_dec_ref(v_ipv4_4482_);
v___y_4472_ = v___x_4483_;
goto v___jp_4471_;
}
case 2:
{
lean_object* v_ipv6_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; 
v_ipv6_4484_ = lean_ctor_get(v_host_4469_, 0);
lean_inc_ref(v_ipv6_4484_);
lean_dec_ref_known(v_host_4469_, 1);
v___x_4485_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4486_ = lean_uv_ntop_v6(v_ipv6_4484_);
lean_dec_ref(v_ipv6_4484_);
v___x_4487_ = lean_string_append(v___x_4485_, v___x_4486_);
lean_dec_ref(v___x_4486_);
v___x_4488_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4489_ = lean_string_append(v___x_4487_, v___x_4488_);
v___y_4472_ = v___x_4489_;
goto v___jp_4471_;
}
case 3:
{
lean_object* v___x_4490_; 
v___x_4490_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4472_ = v___x_4490_;
goto v___jp_4471_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4471_:
{
if (!lean_is_scalar(v_port_4470_))
{
uint16_t v_port_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; lean_object* v___x_4480_; 
v_port_4475_ = lean_ctor_get_uint16(v_port_4470_, 0);
lean_dec_ref_known(v_port_4470_, 0);
v___x_4476_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4477_ = lean_uint16_to_nat(v_port_4475_);
v___x_4478_ = l_Nat_reprFast(v___x_4477_);
v___x_4479_ = lean_string_append(v___x_4476_, v___x_4478_);
lean_dec_ref(v___x_4478_);
v___x_4480_ = lean_string_append(v___y_4472_, v___x_4479_);
lean_dec_ref(v___x_4479_);
return v___x_4480_;
}
else
switch(lean_unbox(v_port_4470_))
{
case 0:
{
return v___y_4472_;
}
case 1:
{
lean_object* v___x_4473_; lean_object* v___x_4474_; 
v___x_4473_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4474_ = lean_string_append(v___y_4472_, v___x_4473_);
return v___x_4474_;
}
default: LEAN_UNREACHABLE();
}
}
}
case 3:
{
lean_object* v___x_4491_; 
v___x_4491_ = ((lean_object*)(l_Std_Http_RequestTarget_instToString___lam__0___closed__0));
return v___x_4491_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_RequestTarget_instEncodeV11___lam__0(lean_object* v_out_4494_, lean_object* v_target_4495_){
_start:
{
lean_object* v___y_4497_; 
switch(lean_obj_tag(v_target_4495_))
{
case 0:
{
lean_object* v_path_4504_; lean_object* v_query_4505_; lean_object* v___y_4507_; uint8_t v___x_4510_; lean_object* v_pathStr_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; uint8_t v___x_4514_; 
v_path_4504_ = lean_ctor_get(v_target_4495_, 0);
lean_inc_ref(v_path_4504_);
v_query_4505_ = lean_ctor_get(v_target_4495_, 1);
lean_inc(v_query_4505_);
lean_dec_ref_known(v_target_4495_, 2);
v___x_4510_ = 1;
v_pathStr_4511_ = l_Std_Http_URI_Path_render(v_path_4504_, v___x_4510_, v___x_4510_);
v___x_4512_ = lean_string_utf8_byte_size(v_pathStr_4511_);
v___x_4513_ = lean_unsigned_to_nat(0u);
v___x_4514_ = lean_nat_dec_eq(v___x_4512_, v___x_4513_);
if (v___x_4514_ == 0)
{
v___y_4507_ = v_pathStr_4511_;
goto v___jp_4506_;
}
else
{
lean_object* v___x_4515_; 
lean_dec_ref(v_pathStr_4511_);
v___x_4515_ = ((lean_object*)(l_Std_Http_URI_instToStringPath___lam__1___closed__0));
v___y_4507_ = v___x_4515_;
goto v___jp_4506_;
}
v___jp_4506_:
{
lean_object* v_queryStr_4508_; lean_object* v___x_4509_; 
v_queryStr_4508_ = l_Std_Http_URI_Query_formatOption(v_query_4505_);
v___x_4509_ = lean_string_append(v___y_4507_, v_queryStr_4508_);
lean_dec_ref(v_queryStr_4508_);
v___y_4497_ = v___x_4509_;
goto v___jp_4496_;
}
}
case 1:
{
lean_object* v_uri_4516_; lean_object* v_scheme_4517_; lean_object* v_authority_4518_; lean_object* v_path_4519_; lean_object* v_query_4520_; lean_object* v___y_4522_; uint8_t v___y_4523_; lean_object* v___y_4533_; lean_object* v___y_4536_; lean_object* v___y_4537_; lean_object* v___y_4538_; lean_object* v___y_4539_; lean_object* v___y_4540_; lean_object* v___y_4546_; lean_object* v_port_4547_; lean_object* v___y_4548_; lean_object* v___y_4549_; lean_object* v___y_4550_; 
v_uri_4516_ = lean_ctor_get(v_target_4495_, 0);
lean_inc_ref(v_uri_4516_);
lean_dec_ref_known(v_target_4495_, 1);
v_scheme_4517_ = lean_ctor_get(v_uri_4516_, 0);
lean_inc_ref(v_scheme_4517_);
v_authority_4518_ = lean_ctor_get(v_uri_4516_, 1);
lean_inc(v_authority_4518_);
v_path_4519_ = lean_ctor_get(v_uri_4516_, 2);
lean_inc_ref(v_path_4519_);
v_query_4520_ = lean_ctor_get(v_uri_4516_, 3);
lean_inc(v_query_4520_);
lean_dec_ref(v_uri_4516_);
if (!lean_is_scalar(v_authority_4518_))
{
lean_object* v_val_4559_; lean_object* v___x_4561_; uint8_t v_isShared_4562_; uint8_t v_isSharedCheck_4588_; 
v_val_4559_ = lean_ctor_get(v_authority_4518_, 0);
v_isSharedCheck_4588_ = !lean_is_exclusive(v_authority_4518_);
if (v_isSharedCheck_4588_ == 0)
{
v___x_4561_ = v_authority_4518_;
v_isShared_4562_ = v_isSharedCheck_4588_;
goto v_resetjp_4560_;
}
else
{
lean_inc(v_val_4559_);
lean_dec(v_authority_4518_);
v___x_4561_ = lean_box(0);
v_isShared_4562_ = v_isSharedCheck_4588_;
goto v_resetjp_4560_;
}
v_resetjp_4560_:
{
lean_object* v_host_4563_; lean_object* v_port_4564_; lean_object* v___x_4566_; uint8_t v_isShared_4567_; uint8_t v_isSharedCheck_4586_; 
v_host_4563_ = lean_ctor_get(v_val_4559_, 1);
v_port_4564_ = lean_ctor_get(v_val_4559_, 2);
v_isSharedCheck_4586_ = !lean_is_exclusive(v_val_4559_);
if (v_isSharedCheck_4586_ == 0)
{
lean_object* v_unused_4587_; 
v_unused_4587_ = lean_ctor_get(v_val_4559_, 0);
lean_dec(v_unused_4587_);
v___x_4566_ = v_val_4559_;
v_isShared_4567_ = v_isSharedCheck_4586_;
goto v_resetjp_4565_;
}
else
{
lean_inc(v_port_4564_);
lean_inc(v_host_4563_);
lean_dec(v_val_4559_);
v___x_4566_ = lean_box(0);
v_isShared_4567_ = v_isSharedCheck_4586_;
goto v_resetjp_4565_;
}
v_resetjp_4565_:
{
lean_object* v___x_4568_; lean_object* v___x_4570_; 
v___x_4568_ = lean_box(0);
lean_inc(v_port_4564_);
lean_inc(v_host_4563_);
if (v_isShared_4567_ == 0)
{
lean_ctor_set(v___x_4566_, 0, v___x_4568_);
v___x_4570_ = v___x_4566_;
goto v_reusejp_4569_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v___x_4568_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v_host_4563_);
lean_ctor_set(v_reuseFailAlloc_4585_, 2, v_port_4564_);
v___x_4570_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4569_;
}
v_reusejp_4569_:
{
lean_object* v___x_4572_; 
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 0, v___x_4570_);
v___x_4572_ = v___x_4561_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4570_);
v___x_4572_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
lean_object* v___x_4573_; lean_object* v___x_4574_; 
v___x_4573_ = ((lean_object*)(l_Std_Http_instToStringURI___lam__0___closed__1));
v___x_4574_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
switch(lean_obj_tag(v_host_4563_))
{
case 0:
{
lean_object* v_name_4575_; 
v_name_4575_ = lean_ctor_get(v_host_4563_, 0);
lean_inc_ref(v_name_4575_);
lean_dec_ref_known(v_host_4563_, 1);
v___y_4546_ = v___x_4573_;
v_port_4547_ = v_port_4564_;
v___y_4548_ = v___x_4574_;
v___y_4549_ = v___x_4572_;
v___y_4550_ = v_name_4575_;
goto v___jp_4545_;
}
case 1:
{
lean_object* v_ipv4_4576_; lean_object* v___x_4577_; 
v_ipv4_4576_ = lean_ctor_get(v_host_4563_, 0);
lean_inc_ref(v_ipv4_4576_);
lean_dec_ref_known(v_host_4563_, 1);
v___x_4577_ = lean_uv_ntop_v4(v_ipv4_4576_);
lean_dec_ref(v_ipv4_4576_);
v___y_4546_ = v___x_4573_;
v_port_4547_ = v_port_4564_;
v___y_4548_ = v___x_4574_;
v___y_4549_ = v___x_4572_;
v___y_4550_ = v___x_4577_;
goto v___jp_4545_;
}
case 2:
{
lean_object* v_ipv6_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; 
v_ipv6_4578_ = lean_ctor_get(v_host_4563_, 0);
lean_inc_ref(v_ipv6_4578_);
lean_dec_ref_known(v_host_4563_, 1);
v___x_4579_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4580_ = lean_uv_ntop_v6(v_ipv6_4578_);
lean_dec_ref(v_ipv6_4578_);
v___x_4581_ = lean_string_append(v___x_4579_, v___x_4580_);
lean_dec_ref(v___x_4580_);
v___x_4582_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4583_ = lean_string_append(v___x_4581_, v___x_4582_);
v___y_4546_ = v___x_4573_;
v_port_4547_ = v_port_4564_;
v___y_4548_ = v___x_4574_;
v___y_4549_ = v___x_4572_;
v___y_4550_ = v___x_4583_;
goto v___jp_4545_;
}
case 3:
{
v___y_4546_ = v___x_4573_;
v_port_4547_ = v_port_4564_;
v___y_4548_ = v___x_4574_;
v___y_4549_ = v___x_4572_;
v___y_4550_ = v___x_4574_;
goto v___jp_4545_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
else
{
lean_object* v___x_4558_; 
v___x_4558_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4533_ = v___x_4558_;
goto v___jp_4532_;
}
v___jp_4521_:
{
uint8_t v___x_4524_; lean_object* v_pathPart_4525_; lean_object* v_queryPart_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4524_ = 1;
v_pathPart_4525_ = l_Std_Http_URI_Path_render(v_path_4519_, v___y_4523_, v___x_4524_);
v_queryPart_4526_ = l_Std_Http_URI_Query_formatOption(v_query_4520_);
v___x_4527_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4528_ = lean_string_append(v_scheme_4517_, v___x_4527_);
v___x_4529_ = lean_string_append(v___x_4528_, v___y_4522_);
lean_dec_ref(v___y_4522_);
v___x_4530_ = lean_string_append(v___x_4529_, v_pathPart_4525_);
lean_dec_ref(v_pathPart_4525_);
v___x_4531_ = lean_string_append(v___x_4530_, v_queryPart_4526_);
lean_dec_ref(v_queryPart_4526_);
v___y_4497_ = v___x_4531_;
goto v___jp_4496_;
}
v___jp_4532_:
{
uint8_t v___x_4534_; 
v___x_4534_ = 0;
lean_inc_ref(v___y_4533_);
v___y_4522_ = v___y_4533_;
v___y_4523_ = v___x_4534_;
goto v___jp_4521_;
}
v___jp_4535_:
{
lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; uint8_t v___x_4544_; 
lean_dec(v___y_4538_);
v___x_4541_ = lean_string_append(v___y_4539_, v___y_4537_);
lean_dec_ref(v___y_4537_);
v___x_4542_ = lean_string_append(v___x_4541_, v___y_4540_);
lean_dec_ref(v___y_4540_);
lean_inc_ref(v___y_4536_);
v___x_4543_ = lean_string_append(v___y_4536_, v___x_4542_);
lean_dec_ref(v___x_4542_);
v___x_4544_ = 1;
v___y_4522_ = v___x_4543_;
v___y_4523_ = v___x_4544_;
goto v___jp_4521_;
}
v___jp_4545_:
{
if (!lean_is_scalar(v_port_4547_))
{
uint16_t v_port_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; 
v_port_4553_ = lean_ctor_get_uint16(v_port_4547_, 0);
lean_dec_ref_known(v_port_4547_, 0);
v___x_4554_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4555_ = lean_uint16_to_nat(v_port_4553_);
v___x_4556_ = l_Nat_reprFast(v___x_4555_);
v___x_4557_ = lean_string_append(v___x_4554_, v___x_4556_);
lean_dec_ref(v___x_4556_);
v___y_4536_ = v___y_4546_;
v___y_4537_ = v___y_4550_;
v___y_4538_ = v___y_4549_;
v___y_4539_ = v___y_4548_;
v___y_4540_ = v___x_4557_;
goto v___jp_4535_;
}
else
switch(lean_unbox(v_port_4547_))
{
case 0:
{
lean_object* v___x_4551_; 
v___x_4551_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4536_ = v___y_4546_;
v___y_4537_ = v___y_4550_;
v___y_4538_ = v___y_4549_;
v___y_4539_ = v___y_4548_;
v___y_4540_ = v___x_4551_;
goto v___jp_4535_;
}
case 1:
{
lean_object* v___x_4552_; 
v___x_4552_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___y_4536_ = v___y_4546_;
v___y_4537_ = v___y_4550_;
v___y_4538_ = v___y_4549_;
v___y_4539_ = v___y_4548_;
v___y_4540_ = v___x_4552_;
goto v___jp_4535_;
}
default: LEAN_UNREACHABLE();
}
}
}
case 2:
{
lean_object* v_authority_4589_; lean_object* v_host_4590_; lean_object* v_port_4591_; lean_object* v___y_4593_; 
v_authority_4589_ = lean_ctor_get(v_target_4495_, 0);
lean_inc_ref(v_authority_4589_);
lean_dec_ref_known(v_target_4495_, 1);
v_host_4590_ = lean_ctor_get(v_authority_4589_, 1);
lean_inc(v_host_4590_);
v_port_4591_ = lean_ctor_get(v_authority_4589_, 2);
lean_inc(v_port_4591_);
lean_dec_ref(v_authority_4589_);
switch(lean_obj_tag(v_host_4590_))
{
case 0:
{
lean_object* v_name_4602_; 
v_name_4602_ = lean_ctor_get(v_host_4590_, 0);
lean_inc_ref(v_name_4602_);
lean_dec_ref_known(v_host_4590_, 1);
v___y_4593_ = v_name_4602_;
goto v___jp_4592_;
}
case 1:
{
lean_object* v_ipv4_4603_; lean_object* v___x_4604_; 
v_ipv4_4603_ = lean_ctor_get(v_host_4590_, 0);
lean_inc_ref(v_ipv4_4603_);
lean_dec_ref_known(v_host_4590_, 1);
v___x_4604_ = lean_uv_ntop_v4(v_ipv4_4603_);
lean_dec_ref(v_ipv4_4603_);
v___y_4593_ = v___x_4604_;
goto v___jp_4592_;
}
case 2:
{
lean_object* v_ipv6_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; 
v_ipv6_4605_ = lean_ctor_get(v_host_4590_, 0);
lean_inc_ref(v_ipv6_4605_);
lean_dec_ref_known(v_host_4590_, 1);
v___x_4606_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__0));
v___x_4607_ = lean_uv_ntop_v6(v_ipv6_4605_);
lean_dec_ref(v_ipv6_4605_);
v___x_4608_ = lean_string_append(v___x_4606_, v___x_4607_);
lean_dec_ref(v___x_4607_);
v___x_4609_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__1));
v___x_4610_ = lean_string_append(v___x_4608_, v___x_4609_);
v___y_4593_ = v___x_4610_;
goto v___jp_4592_;
}
case 3:
{
lean_object* v___x_4611_; 
v___x_4611_ = ((lean_object*)(l_Std_Http_URI_instToStringHost___lam__0___closed__2));
v___y_4593_ = v___x_4611_;
goto v___jp_4592_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4592_:
{
if (!lean_is_scalar(v_port_4591_))
{
uint16_t v_port_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; 
v_port_4596_ = lean_ctor_get_uint16(v_port_4591_, 0);
lean_dec_ref_known(v_port_4591_, 0);
v___x_4597_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4598_ = lean_uint16_to_nat(v_port_4596_);
v___x_4599_ = l_Nat_reprFast(v___x_4598_);
v___x_4600_ = lean_string_append(v___x_4597_, v___x_4599_);
lean_dec_ref(v___x_4599_);
v___x_4601_ = lean_string_append(v___y_4593_, v___x_4600_);
lean_dec_ref(v___x_4600_);
v___y_4497_ = v___x_4601_;
goto v___jp_4496_;
}
else
switch(lean_unbox(v_port_4591_))
{
case 0:
{
v___y_4497_ = v___y_4593_;
goto v___jp_4496_;
}
case 1:
{
lean_object* v___x_4594_; lean_object* v___x_4595_; 
v___x_4594_ = ((lean_object*)(l_Std_Http_URI_instToStringAuthority___lam__0___closed__0));
v___x_4595_ = lean_string_append(v___y_4593_, v___x_4594_);
v___y_4497_ = v___x_4595_;
goto v___jp_4496_;
}
default: LEAN_UNREACHABLE();
}
}
}
case 3:
{
lean_object* v___x_4612_; 
v___x_4612_ = ((lean_object*)(l_Std_Http_RequestTarget_instToString___lam__0___closed__0));
v___y_4497_ = v___x_4612_;
goto v___jp_4496_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4496_:
{
lean_object* v___x_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; uint8_t v___x_4502_; lean_object* v___x_4503_; 
v___x_4498_ = lean_string_to_utf8(v___y_4497_);
v___x_4499_ = lean_unsigned_to_nat(0u);
v___x_4500_ = lean_byte_array_size(v_out_4494_);
v___x_4501_ = lean_byte_array_size(v___x_4498_);
v___x_4502_ = 0;
v___x_4503_ = lean_byte_array_copy_slice(v___x_4498_, v___x_4499_, v_out_4494_, v___x_4500_, v___x_4501_, v___x_4502_);
lean_dec_ref(v___x_4498_);
return v___x_4503_;
}
}
}
lean_object* runtime_initialize_Init_Data_ToString(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Net(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_URI_Encoding(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_URI_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Net(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Encoding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Http_URI_instInhabitedUserInfo_default = _init_l_Std_Http_URI_instInhabitedUserInfo_default();
lean_mark_persistent(l_Std_Http_URI_instInhabitedUserInfo_default);
l_Std_Http_URI_instInhabitedUserInfo = _init_l_Std_Http_URI_instInhabitedUserInfo();
lean_mark_persistent(l_Std_Http_URI_instInhabitedUserInfo);
l_Std_Http_URI_endsInNumber___boxed__const__1 = _init_l_Std_Http_URI_endsInNumber___boxed__const__1();
lean_mark_persistent(l_Std_Http_URI_endsInNumber___boxed__const__1);
l_Std_Http_URI_instInhabitedHost_default = _init_l_Std_Http_URI_instInhabitedHost_default();
lean_mark_persistent(l_Std_Http_URI_instInhabitedHost_default);
l_Std_Http_URI_instInhabitedHost = _init_l_Std_Http_URI_instInhabitedHost();
lean_mark_persistent(l_Std_Http_URI_instInhabitedHost);
l_Std_Http_URI_instInhabitedPort_default = _init_l_Std_Http_URI_instInhabitedPort_default();
lean_mark_persistent(l_Std_Http_URI_instInhabitedPort_default);
l_Std_Http_URI_instInhabitedPort = _init_l_Std_Http_URI_instInhabitedPort();
lean_mark_persistent(l_Std_Http_URI_instInhabitedPort);
l_Std_Http_URI_instInhabitedAuthority_default = _init_l_Std_Http_URI_instInhabitedAuthority_default();
lean_mark_persistent(l_Std_Http_URI_instInhabitedAuthority_default);
l_Std_Http_URI_instInhabitedAuthority = _init_l_Std_Http_URI_instInhabitedAuthority();
lean_mark_persistent(l_Std_Http_URI_instInhabitedAuthority);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_URI_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ToString(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* initialize_Std_Net(uint8_t builtin);
lean_object* initialize_Std_Http_Internal(uint8_t builtin);
lean_object* initialize_Std_Http_Data_URI_Encoding(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_URI_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Net(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_URI_Encoding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_URI_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_URI_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
