// Lean compiler output
// Module: Init.Data.String.Basic
// Imports: public import Init.Data.String.Decode public import Init.Data.String.Defs import Init.Data.ByteArray.Lemmas import Init.Data.Char.Lemmas public import Init.Data.Char.Basic import Init.ByCases import Init.Data.Array.Bootstrap import Init.Data.Array.Lemmas import Init.Data.List.Nat.TakeDrop import Init.Data.List.Sublist import Init.Data.List.TakeDrop import Init.Data.Option.Lemmas import Init.Omega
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_land(uint8_t, uint8_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_ByteArray_utf8Decode_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteArray_utf8Decode_x3f___closed__0 = (const lean_object*)&l_ByteArray_utf8Decode_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___boxed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableIsValidUTF8(lean_object*);
LEAN_EXPORT lean_object* l_instDecidableIsValidUTF8___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_fromUTF8_x3f(lean_object*);
static const lean_string_object l_String_fromUTF8_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_fromUTF8_x21___closed__0 = (const lean_object*)&l_String_fromUTF8_x21___closed__0_value;
static const lean_string_object l_String_fromUTF8_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_String_fromUTF8_x21___closed__1 = (const lean_object*)&l_String_fromUTF8_x21___closed__1_value;
static const lean_string_object l_String_fromUTF8_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_String_fromUTF8_x21___closed__2 = (const lean_object*)&l_String_fromUTF8_x21___closed__2_value;
static const lean_string_object l_String_fromUTF8_x21___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_String_fromUTF8_x21___closed__3 = (const lean_object*)&l_String_fromUTF8_x21___closed__3_value;
static lean_once_cell_t l_String_fromUTF8_x21___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_fromUTF8_x21___closed__4;
LEAN_EXPORT lean_object* l_String_fromUTF8_x21(lean_object*);
LEAN_EXPORT lean_object* l_String_Internal_toArray(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__7_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__7_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__9_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__9_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValid___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableIsValid(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableIsValid___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_copy(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_copy___boxed(lean_object*);
LEAN_EXPORT uint8_t l_String_Pos_Raw_isValidForSlice(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValidForSlice___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableIsValidForSlice(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableIsValidForSlice___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_str(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_str___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStart(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStart___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_sliceTo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_sliceTo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_slice_x21_spec__0(lean_object*);
static const lean_string_object l_String_Slice_slice_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "String.Slice.slice!"};
static const lean_object* l_String_Slice_slice_x21___closed__0 = (const lean_object*)&l_String_Slice_slice_x21___closed__0_value;
static const lean_string_object l_String_Slice_slice_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Starting position must be less than or equal to end position."};
static const lean_object* l_String_Slice_slice_x21___closed__1 = (const lean_object*)&l_String_Slice_slice_x21___closed__1_value;
static lean_once_cell_t l_String_Slice_slice_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_slice_x21___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_slice_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21___boxed(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_decodeChar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Slice_Pos_get___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Slice_Pos_get(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1;
LEAN_EXPORT uint32_t l_panic___at___00String_Slice_Pos_get_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_String_Slice_Pos_get_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "String.Slice.Pos.get!"};
static const lean_object* l_String_Slice_Pos_get_x21___closed__0 = (const lean_object*)&l_String_Slice_Pos_get_x21___closed__0_value;
static const lean_string_object l_String_Slice_Pos_get_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Cannot retrieve character at end position"};
static const lean_object* l_String_Slice_Pos_get_x21___closed__1 = (const lean_object*)&l_String_Slice_Pos_get_x21___closed__1_value;
static lean_once_cell_t l_String_Slice_Pos_get_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pos_get_x21___closed__2;
LEAN_EXPORT uint32_t l_String_Slice_Pos_get_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toSlice(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toSlice___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Pos_get___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_get___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Pos_get(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_get___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_get_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_get_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Pos_get_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_get_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Pos_byte___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_byte___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Pos_byte(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_byte___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofCopy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_Slice_pos_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "String.Slice.pos!"};
static const lean_object* l_String_Slice_pos_x21___closed__0 = (const lean_object*)&l_String_Slice_pos_x21___closed__0_value;
static const lean_string_object l_String_Slice_pos_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Offset is not at a valid UTF-8 character boundary"};
static const lean_object* l_String_Slice_pos_x21___closed__1 = (const lean_object*)&l_String_Slice_pos_x21___closed__1_value;
static lean_once_cell_t l_String_Slice_pos_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_pos_x21___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_pos_x21___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_next___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_pos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_pos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pos_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pos_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pos_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_cast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_Pos_Raw_utf8GetAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_String_utf8GetAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8GetAux___boxed(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_get___boxed(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_get_opt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x3f___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_get_opt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_get_x3f___boxed(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_bang(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x21___boxed(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_bang(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_get_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8SetAux(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8SetAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_Slice_Pos_next_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "String.Slice.Pos.next!"};
static const lean_object* l_String_Slice_Pos_next_x21___closed__0 = (const lean_object*)&l_String_Slice_Pos_next_x21___closed__0_value;
static const lean_string_object l_String_Slice_Pos_next_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Cannot advance the end position"};
static const lean_object* l_String_Slice_Pos_next_x21___closed__1 = (const lean_object*)&l_String_Slice_Pos_next_x21___closed__1_value;
static lean_once_cell_t l_String_Slice_Pos_next_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pos_next_x21___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_next_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_next_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_next_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_next_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_sliceTo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_replaceEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_sliceFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_replaceStart(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_slice___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_slice(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_slice_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_slice_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_slice_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceTo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_Pos_sliceOrPanic___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "String.Slice.Pos.sliceOrPanic"};
static const lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___closed__0 = (const lean_object*)&l_String_Slice_Pos_sliceOrPanic___redArg___closed__0_value;
static const lean_string_object l_String_Slice_Pos_sliceOrPanic___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Position is outside of the bounds of the slice."};
static const lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___closed__1 = (const lean_object*)&l_String_Slice_Pos_sliceOrPanic___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_Pos_ofSlice_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "String.Slice.Pos.ofSlice!"};
static const lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___closed__0 = (const lean_object*)&l_String_Slice_Pos_ofSlice_x21___redArg___closed__0_value;
static lean_once_cell_t l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_Pos_slice_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "String.Slice.Pos.slice!"};
static const lean_object* l_String_Slice_Pos_slice_x21___redArg___closed__0 = (const lean_object*)&l_String_Slice_Pos_slice_x21___redArg___closed__0_value;
static const lean_string_object l_String_Slice_Pos_slice_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 126, .m_capacity = 126, .m_length = 125, .m_data = "Starting position must be less than or equal to end position and position must be between starting position and end position."};
static const lean_object* l_String_Slice_Pos_slice_x21___redArg___closed__1 = (const lean_object*)&l_String_Slice_Pos_slice_x21___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_Pos_slice_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pos_slice_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_nextn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_next___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8PrevAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_utf8PrevAux___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_prev___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_prev___boxed(lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_atEnd___boxed(lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_atEnd___boxed(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x27___boxed(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_get_x27___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_next_x27___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_next_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_utf8GetAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_utf8GetAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_firstDiffPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_firstDiffPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_offsetOfPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_offsetOfPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_string_offsetofpos(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Pos_Raw_substrEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Pos_Raw_substrEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_substrEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_substrEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___redArg(lean_object* v_b_1_, lean_object* v_i_2_, lean_object* v_acc_3_){
_start:
{
uint32_t v___y_5_; lean_object* v___y_6_; uint32_t v_val_12_; lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_23_ = lean_byte_array_size(v_b_1_);
v___x_24_ = lean_nat_dec_lt(v_i_2_, v___x_23_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; 
lean_dec(v_i_2_);
v___x_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_25_, 0, v_acc_3_);
return v___x_25_;
}
else
{
uint8_t v___x_26_; uint8_t v___x_27_; uint8_t v___x_28_; uint8_t v___x_29_; uint8_t v___x_30_; 
v___x_26_ = lean_byte_array_fget(v_b_1_, v_i_2_);
v___x_27_ = 128;
v___x_28_ = lean_uint8_land(v___x_26_, v___x_27_);
v___x_29_ = 0;
v___x_30_ = lean_uint8_dec_eq(v___x_28_, v___x_29_);
if (v___x_30_ == 0)
{
uint8_t v___x_31_; uint8_t v___x_32_; uint8_t v___x_33_; uint8_t v___x_34_; 
v___x_31_ = 224;
v___x_32_ = lean_uint8_land(v___x_26_, v___x_31_);
v___x_33_ = 192;
v___x_34_ = lean_uint8_dec_eq(v___x_32_, v___x_33_);
if (v___x_34_ == 0)
{
uint8_t v___x_35_; uint8_t v___x_36_; uint8_t v___x_37_; 
v___x_35_ = 240;
v___x_36_ = lean_uint8_land(v___x_26_, v___x_35_);
v___x_37_ = lean_uint8_dec_eq(v___x_36_, v___x_31_);
if (v___x_37_ == 0)
{
uint8_t v___x_38_; uint8_t v___x_39_; uint8_t v___x_40_; 
v___x_38_ = 248;
v___x_39_ = lean_uint8_land(v___x_26_, v___x_38_);
v___x_40_ = lean_uint8_dec_eq(v___x_39_, v___x_35_);
if (v___x_40_ == 0)
{
lean_object* v___x_41_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_41_ = lean_box(0);
return v___x_41_;
}
else
{
lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_42_ = lean_unsigned_to_nat(3u);
v___x_43_ = lean_nat_add(v_i_2_, v___x_42_);
v___x_44_ = lean_nat_dec_lt(v___x_43_, v___x_23_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; 
lean_dec(v___x_43_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_45_ = lean_box(0);
return v___x_45_;
}
else
{
lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; uint8_t v___x_49_; uint8_t v___x_50_; 
v___x_46_ = lean_unsigned_to_nat(1u);
v___x_47_ = lean_nat_add(v_i_2_, v___x_46_);
v___x_48_ = lean_byte_array_fget(v_b_1_, v___x_47_);
lean_dec(v___x_47_);
v___x_49_ = lean_uint8_land(v___x_48_, v___x_33_);
v___x_50_ = lean_uint8_dec_eq(v___x_49_, v___x_27_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; 
lean_dec(v___x_43_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_51_ = lean_box(0);
return v___x_51_;
}
else
{
lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; uint8_t v___x_55_; uint8_t v___x_56_; 
v___x_52_ = lean_unsigned_to_nat(2u);
v___x_53_ = lean_nat_add(v_i_2_, v___x_52_);
v___x_54_ = lean_byte_array_fget(v_b_1_, v___x_53_);
lean_dec(v___x_53_);
v___x_55_ = lean_uint8_land(v___x_54_, v___x_33_);
v___x_56_ = lean_uint8_dec_eq(v___x_55_, v___x_27_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; 
lean_dec(v___x_43_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_57_ = lean_box(0);
return v___x_57_;
}
else
{
uint8_t v___x_58_; uint8_t v___x_59_; uint8_t v___x_60_; 
v___x_58_ = lean_byte_array_fget(v_b_1_, v___x_43_);
lean_dec(v___x_43_);
v___x_59_ = lean_uint8_land(v___x_58_, v___x_33_);
v___x_60_ = lean_uint8_dec_eq(v___x_59_, v___x_27_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_61_ = lean_box(0);
return v___x_61_;
}
else
{
uint8_t v___x_62_; uint8_t v_b_u2080_63_; uint8_t v___x_64_; uint8_t v_b_u2081_65_; uint8_t v_b_u2082_66_; uint8_t v_b_u2083_67_; uint32_t v___x_68_; uint32_t v___x_69_; uint32_t v___x_70_; uint32_t v___x_71_; uint32_t v___x_72_; uint32_t v___x_73_; uint32_t v___x_74_; uint32_t v___x_75_; uint32_t v___x_76_; uint32_t v___x_77_; uint32_t v___x_78_; uint32_t v___x_79_; uint32_t v_r_80_; uint32_t v___x_81_; uint8_t v___x_82_; 
v___x_62_ = 7;
v_b_u2080_63_ = lean_uint8_land(v___x_26_, v___x_62_);
v___x_64_ = 63;
v_b_u2081_65_ = lean_uint8_land(v___x_48_, v___x_64_);
v_b_u2082_66_ = lean_uint8_land(v___x_54_, v___x_64_);
v_b_u2083_67_ = lean_uint8_land(v___x_58_, v___x_64_);
v___x_68_ = lean_uint8_to_uint32(v_b_u2080_63_);
v___x_69_ = 18;
v___x_70_ = lean_uint32_shift_left(v___x_68_, v___x_69_);
v___x_71_ = lean_uint8_to_uint32(v_b_u2081_65_);
v___x_72_ = 12;
v___x_73_ = lean_uint32_shift_left(v___x_71_, v___x_72_);
v___x_74_ = lean_uint32_lor(v___x_70_, v___x_73_);
v___x_75_ = lean_uint8_to_uint32(v_b_u2082_66_);
v___x_76_ = 6;
v___x_77_ = lean_uint32_shift_left(v___x_75_, v___x_76_);
v___x_78_ = lean_uint32_lor(v___x_74_, v___x_77_);
v___x_79_ = lean_uint8_to_uint32(v_b_u2083_67_);
v_r_80_ = lean_uint32_lor(v___x_78_, v___x_79_);
v___x_81_ = 65536;
v___x_82_ = lean_uint32_dec_lt(v_r_80_, v___x_81_);
if (v___x_82_ == 0)
{
uint32_t v___x_83_; uint8_t v___x_84_; 
v___x_83_ = 1114111;
v___x_84_ = lean_uint32_dec_lt(v___x_83_, v_r_80_);
if (v___x_84_ == 0)
{
v_val_12_ = v_r_80_;
goto v___jp_11_;
}
else
{
lean_object* v___x_85_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_85_ = lean_box(0);
return v___x_85_;
}
}
else
{
lean_object* v___x_86_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_86_ = lean_box(0);
return v___x_86_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_87_ = lean_unsigned_to_nat(2u);
v___x_88_ = lean_nat_add(v_i_2_, v___x_87_);
v___x_89_ = lean_nat_dec_lt(v___x_88_, v___x_23_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; 
lean_dec(v___x_88_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_90_ = lean_box(0);
return v___x_90_;
}
else
{
lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; uint8_t v___x_94_; uint8_t v___x_95_; 
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = lean_nat_add(v_i_2_, v___x_91_);
v___x_93_ = lean_byte_array_fget(v_b_1_, v___x_92_);
lean_dec(v___x_92_);
v___x_94_ = lean_uint8_land(v___x_93_, v___x_33_);
v___x_95_ = lean_uint8_dec_eq(v___x_94_, v___x_27_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; 
lean_dec(v___x_88_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_96_ = lean_box(0);
return v___x_96_;
}
else
{
uint8_t v___x_97_; uint8_t v___x_98_; uint8_t v___x_99_; 
v___x_97_ = lean_byte_array_fget(v_b_1_, v___x_88_);
lean_dec(v___x_88_);
v___x_98_ = lean_uint8_land(v___x_97_, v___x_33_);
v___x_99_ = lean_uint8_dec_eq(v___x_98_, v___x_27_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_100_ = lean_box(0);
return v___x_100_;
}
else
{
uint8_t v___x_101_; uint8_t v_b_u2080_102_; uint8_t v___x_103_; uint8_t v_b_u2081_104_; uint8_t v_b_u2082_105_; uint32_t v___x_106_; uint32_t v___x_107_; uint32_t v___x_108_; uint32_t v___x_109_; uint32_t v___x_110_; uint32_t v___x_111_; uint32_t v___x_112_; uint32_t v___x_113_; uint32_t v_r_114_; uint32_t v___x_115_; uint8_t v___x_116_; 
v___x_101_ = 15;
v_b_u2080_102_ = lean_uint8_land(v___x_26_, v___x_101_);
v___x_103_ = 63;
v_b_u2081_104_ = lean_uint8_land(v___x_93_, v___x_103_);
v_b_u2082_105_ = lean_uint8_land(v___x_97_, v___x_103_);
v___x_106_ = lean_uint8_to_uint32(v_b_u2080_102_);
v___x_107_ = 12;
v___x_108_ = lean_uint32_shift_left(v___x_106_, v___x_107_);
v___x_109_ = lean_uint8_to_uint32(v_b_u2081_104_);
v___x_110_ = 6;
v___x_111_ = lean_uint32_shift_left(v___x_109_, v___x_110_);
v___x_112_ = lean_uint32_lor(v___x_108_, v___x_111_);
v___x_113_ = lean_uint8_to_uint32(v_b_u2082_105_);
v_r_114_ = lean_uint32_lor(v___x_112_, v___x_113_);
v___x_115_ = 2048;
v___x_116_ = lean_uint32_dec_lt(v_r_114_, v___x_115_);
if (v___x_116_ == 0)
{
uint32_t v___x_117_; uint8_t v___x_118_; 
v___x_117_ = 55296;
v___x_118_ = lean_uint32_dec_le(v___x_117_, v_r_114_);
if (v___x_118_ == 0)
{
v_val_12_ = v_r_114_;
goto v___jp_11_;
}
else
{
uint32_t v___x_119_; uint8_t v___x_120_; 
v___x_119_ = 57343;
v___x_120_ = lean_uint32_dec_le(v_r_114_, v___x_119_);
if (v___x_120_ == 0)
{
v_val_12_ = v_r_114_;
goto v___jp_11_;
}
else
{
lean_object* v___x_121_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_121_ = lean_box(0);
return v___x_121_;
}
}
}
else
{
lean_object* v___x_122_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_122_ = lean_box(0);
return v___x_122_;
}
}
}
}
}
}
else
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_add(v_i_2_, v___x_123_);
v___x_125_ = lean_nat_dec_lt(v___x_124_, v___x_23_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; 
lean_dec(v___x_124_);
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_126_ = lean_box(0);
return v___x_126_;
}
else
{
uint8_t v___x_127_; uint8_t v___x_128_; uint8_t v___x_129_; 
v___x_127_ = lean_byte_array_fget(v_b_1_, v___x_124_);
lean_dec(v___x_124_);
v___x_128_ = lean_uint8_land(v___x_127_, v___x_33_);
v___x_129_ = lean_uint8_dec_eq(v___x_128_, v___x_27_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_130_ = lean_box(0);
return v___x_130_;
}
else
{
uint8_t v___x_131_; uint8_t v_b_u2080_132_; uint8_t v___x_133_; uint8_t v_b_u2081_134_; uint32_t v___x_135_; uint32_t v___x_136_; uint32_t v___x_137_; uint32_t v___x_138_; uint32_t v_r_139_; uint32_t v___x_140_; uint8_t v___x_141_; 
v___x_131_ = 31;
v_b_u2080_132_ = lean_uint8_land(v___x_26_, v___x_131_);
v___x_133_ = 63;
v_b_u2081_134_ = lean_uint8_land(v___x_127_, v___x_133_);
v___x_135_ = lean_uint8_to_uint32(v_b_u2080_132_);
v___x_136_ = 6;
v___x_137_ = lean_uint32_shift_left(v___x_135_, v___x_136_);
v___x_138_ = lean_uint8_to_uint32(v_b_u2081_134_);
v_r_139_ = lean_uint32_lor(v___x_137_, v___x_138_);
v___x_140_ = 128;
v___x_141_ = lean_uint32_dec_lt(v_r_139_, v___x_140_);
if (v___x_141_ == 0)
{
v_val_12_ = v_r_139_;
goto v___jp_11_;
}
else
{
lean_object* v___x_142_; 
lean_dec_ref(v_acc_3_);
lean_dec(v_i_2_);
v___x_142_ = lean_box(0);
return v___x_142_;
}
}
}
}
}
else
{
uint32_t v___x_143_; 
v___x_143_ = lean_uint8_to_uint32(v___x_26_);
v_val_12_ = v___x_143_;
goto v___jp_11_;
}
}
v___jp_4_:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_nat_add(v_i_2_, v___y_6_);
lean_dec(v_i_2_);
v___x_8_ = lean_box_uint32(v___y_5_);
v___x_9_ = lean_array_push(v_acc_3_, v___x_8_);
v_i_2_ = v___x_7_;
v_acc_3_ = v___x_9_;
goto _start;
}
v___jp_11_:
{
uint32_t v___x_13_; uint8_t v___x_14_; 
v___x_13_ = 127;
v___x_14_ = lean_uint32_dec_le(v_val_12_, v___x_13_);
if (v___x_14_ == 0)
{
uint32_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = 2047;
v___x_16_ = lean_uint32_dec_le(v_val_12_, v___x_15_);
if (v___x_16_ == 0)
{
uint32_t v___x_17_; uint8_t v___x_18_; 
v___x_17_ = 65535;
v___x_18_ = lean_uint32_dec_le(v_val_12_, v___x_17_);
if (v___x_18_ == 0)
{
lean_object* v___x_19_; 
v___x_19_ = lean_unsigned_to_nat(4u);
v___y_5_ = v_val_12_;
v___y_6_ = v___x_19_;
goto v___jp_4_;
}
else
{
lean_object* v___x_20_; 
v___x_20_ = lean_unsigned_to_nat(3u);
v___y_5_ = v_val_12_;
v___y_6_ = v___x_20_;
goto v___jp_4_;
}
}
else
{
lean_object* v___x_21_; 
v___x_21_ = lean_unsigned_to_nat(2u);
v___y_5_ = v_val_12_;
v___y_6_ = v___x_21_;
goto v___jp_4_;
}
}
else
{
lean_object* v___x_22_; 
v___x_22_ = lean_unsigned_to_nat(1u);
v___y_5_ = v_val_12_;
v___y_6_ = v___x_22_;
goto v___jp_4_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___redArg___boxed(lean_object* v_b_144_, lean_object* v_i_145_, lean_object* v_acc_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_ByteArray_utf8Decode_x3f_go___redArg(v_b_144_, v_i_145_, v_acc_146_);
lean_dec_ref(v_b_144_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go(lean_object* v_b_148_, lean_object* v_i_149_, lean_object* v_acc_150_, lean_object* v_hi_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_ByteArray_utf8Decode_x3f_go___redArg(v_b_148_, v_i_149_, v_acc_150_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f_go___boxed(lean_object* v_b_153_, lean_object* v_i_154_, lean_object* v_acc_155_, lean_object* v_hi_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_ByteArray_utf8Decode_x3f_go(v_b_153_, v_i_154_, v_acc_155_, v_hi_156_);
lean_dec_ref(v_b_153_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f(lean_object* v_b_160_){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = ((lean_object*)(l_ByteArray_utf8Decode_x3f___closed__0));
v___x_163_ = l_ByteArray_utf8Decode_x3f_go___redArg(v_b_160_, v___x_161_, v___x_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f___boxed(lean_object* v_b_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_ByteArray_utf8Decode_x3f(v_b_164_);
lean_dec_ref(v_b_164_);
return v_res_165_;
}
}
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go___redArg(lean_object* v_b_166_, lean_object* v_i_167_){
_start:
{
lean_object* v___y_169_; uint8_t v___y_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_191_ = lean_byte_array_size(v_b_166_);
v___x_192_ = lean_nat_dec_lt(v_i_167_, v___x_191_);
if (v___x_192_ == 0)
{
uint8_t v___x_193_; 
lean_dec(v_i_167_);
v___x_193_ = 1;
return v___x_193_;
}
else
{
uint8_t v___x_194_; uint8_t v___x_195_; uint8_t v___x_196_; uint8_t v___x_197_; uint8_t v___x_198_; 
v___x_194_ = lean_byte_array_fget(v_b_166_, v_i_167_);
v___x_195_ = 128;
v___x_196_ = lean_uint8_land(v___x_194_, v___x_195_);
v___x_197_ = 0;
v___x_198_ = lean_uint8_dec_eq(v___x_196_, v___x_197_);
if (v___x_198_ == 0)
{
uint8_t v___x_199_; uint8_t v___x_200_; uint8_t v___x_201_; uint8_t v___x_202_; 
v___x_199_ = 224;
v___x_200_ = lean_uint8_land(v___x_194_, v___x_199_);
v___x_201_ = 192;
v___x_202_ = lean_uint8_dec_eq(v___x_200_, v___x_201_);
if (v___x_202_ == 0)
{
uint8_t v___x_203_; uint8_t v___x_204_; uint8_t v___x_205_; 
v___x_203_ = 240;
v___x_204_ = lean_uint8_land(v___x_194_, v___x_203_);
v___x_205_ = lean_uint8_dec_eq(v___x_204_, v___x_199_);
if (v___x_205_ == 0)
{
uint8_t v___x_206_; uint8_t v___x_207_; uint8_t v___x_208_; 
v___x_206_ = 248;
v___x_207_ = lean_uint8_land(v___x_194_, v___x_206_);
v___x_208_ = lean_uint8_dec_eq(v___x_207_, v___x_203_);
if (v___x_208_ == 0)
{
lean_dec(v_i_167_);
return v___x_208_;
}
else
{
lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_209_ = lean_unsigned_to_nat(3u);
v___x_210_ = lean_nat_add(v_i_167_, v___x_209_);
v___x_211_ = lean_nat_dec_lt(v___x_210_, v___x_191_);
if (v___x_211_ == 0)
{
lean_dec(v___x_210_);
lean_dec(v_i_167_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; uint8_t v___x_214_; uint8_t v___x_215_; uint8_t v___x_216_; 
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = lean_nat_add(v_i_167_, v___x_212_);
v___x_214_ = lean_byte_array_fget(v_b_166_, v___x_213_);
lean_dec(v___x_213_);
v___x_215_ = lean_uint8_land(v___x_214_, v___x_201_);
v___x_216_ = lean_uint8_dec_eq(v___x_215_, v___x_195_);
if (v___x_216_ == 0)
{
lean_dec(v___x_210_);
lean_dec(v_i_167_);
return v___x_216_;
}
else
{
lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; uint8_t v___x_220_; uint8_t v___x_221_; 
v___x_217_ = lean_unsigned_to_nat(2u);
v___x_218_ = lean_nat_add(v_i_167_, v___x_217_);
v___x_219_ = lean_byte_array_fget(v_b_166_, v___x_218_);
lean_dec(v___x_218_);
v___x_220_ = lean_uint8_land(v___x_219_, v___x_201_);
v___x_221_ = lean_uint8_dec_eq(v___x_220_, v___x_195_);
if (v___x_221_ == 0)
{
lean_dec(v___x_210_);
lean_dec(v_i_167_);
return v___x_205_;
}
else
{
uint8_t v___x_222_; uint8_t v___x_223_; uint8_t v___x_224_; 
v___x_222_ = lean_byte_array_fget(v_b_166_, v___x_210_);
lean_dec(v___x_210_);
v___x_223_ = lean_uint8_land(v___x_222_, v___x_201_);
v___x_224_ = lean_uint8_dec_eq(v___x_223_, v___x_195_);
if (v___x_224_ == 0)
{
lean_dec(v_i_167_);
return v___x_205_;
}
else
{
uint8_t v___x_225_; uint8_t v_b_u2080_226_; uint8_t v___x_227_; uint8_t v_b_u2081_228_; uint8_t v_b_u2082_229_; uint8_t v_b_u2083_230_; uint32_t v___x_231_; uint32_t v___x_232_; uint32_t v___x_233_; uint32_t v___x_234_; uint32_t v___x_235_; uint32_t v___x_236_; uint32_t v___x_237_; uint32_t v___x_238_; uint32_t v___x_239_; uint32_t v___x_240_; uint32_t v___x_241_; uint32_t v___x_242_; uint32_t v_r_243_; uint32_t v___x_244_; uint8_t v___x_245_; 
v___x_225_ = 7;
v_b_u2080_226_ = lean_uint8_land(v___x_194_, v___x_225_);
v___x_227_ = 63;
v_b_u2081_228_ = lean_uint8_land(v___x_214_, v___x_227_);
v_b_u2082_229_ = lean_uint8_land(v___x_219_, v___x_227_);
v_b_u2083_230_ = lean_uint8_land(v___x_222_, v___x_227_);
v___x_231_ = lean_uint8_to_uint32(v_b_u2080_226_);
v___x_232_ = 18;
v___x_233_ = lean_uint32_shift_left(v___x_231_, v___x_232_);
v___x_234_ = lean_uint8_to_uint32(v_b_u2081_228_);
v___x_235_ = 12;
v___x_236_ = lean_uint32_shift_left(v___x_234_, v___x_235_);
v___x_237_ = lean_uint32_lor(v___x_233_, v___x_236_);
v___x_238_ = lean_uint8_to_uint32(v_b_u2082_229_);
v___x_239_ = 6;
v___x_240_ = lean_uint32_shift_left(v___x_238_, v___x_239_);
v___x_241_ = lean_uint32_lor(v___x_237_, v___x_240_);
v___x_242_ = lean_uint8_to_uint32(v_b_u2083_230_);
v_r_243_ = lean_uint32_lor(v___x_241_, v___x_242_);
v___x_244_ = 65536;
v___x_245_ = lean_uint32_dec_le(v___x_244_, v_r_243_);
if (v___x_245_ == 0)
{
lean_dec(v_i_167_);
return v___x_205_;
}
else
{
uint32_t v___x_246_; uint8_t v___x_247_; 
v___x_246_ = 1114111;
v___x_247_ = lean_uint32_dec_le(v_r_243_, v___x_246_);
v___y_190_ = v___x_247_;
goto v___jp_189_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_248_ = lean_unsigned_to_nat(2u);
v___x_249_ = lean_nat_add(v_i_167_, v___x_248_);
v___x_250_ = lean_nat_dec_lt(v___x_249_, v___x_191_);
if (v___x_250_ == 0)
{
lean_dec(v___x_249_);
lean_dec(v_i_167_);
return v___x_250_;
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; uint8_t v___x_254_; uint8_t v___x_255_; 
v___x_251_ = lean_unsigned_to_nat(1u);
v___x_252_ = lean_nat_add(v_i_167_, v___x_251_);
v___x_253_ = lean_byte_array_fget(v_b_166_, v___x_252_);
lean_dec(v___x_252_);
v___x_254_ = lean_uint8_land(v___x_253_, v___x_201_);
v___x_255_ = lean_uint8_dec_eq(v___x_254_, v___x_195_);
if (v___x_255_ == 0)
{
lean_dec(v___x_249_);
lean_dec(v_i_167_);
return v___x_255_;
}
else
{
uint8_t v___x_256_; uint8_t v___x_257_; uint8_t v___x_258_; 
v___x_256_ = lean_byte_array_fget(v_b_166_, v___x_249_);
lean_dec(v___x_249_);
v___x_257_ = lean_uint8_land(v___x_256_, v___x_201_);
v___x_258_ = lean_uint8_dec_eq(v___x_257_, v___x_195_);
if (v___x_258_ == 0)
{
lean_dec(v_i_167_);
return v___x_202_;
}
else
{
uint8_t v___x_259_; uint8_t v_b_u2080_260_; uint8_t v___x_261_; uint8_t v_b_u2081_262_; uint8_t v_b_u2082_263_; uint32_t v___x_264_; uint32_t v___x_265_; uint32_t v___x_266_; uint32_t v___x_267_; uint32_t v___x_268_; uint32_t v___x_269_; uint32_t v___x_270_; uint32_t v___x_271_; uint32_t v_r_272_; uint32_t v___x_273_; uint8_t v___x_274_; 
v___x_259_ = 15;
v_b_u2080_260_ = lean_uint8_land(v___x_194_, v___x_259_);
v___x_261_ = 63;
v_b_u2081_262_ = lean_uint8_land(v___x_253_, v___x_261_);
v_b_u2082_263_ = lean_uint8_land(v___x_256_, v___x_261_);
v___x_264_ = lean_uint8_to_uint32(v_b_u2080_260_);
v___x_265_ = 12;
v___x_266_ = lean_uint32_shift_left(v___x_264_, v___x_265_);
v___x_267_ = lean_uint8_to_uint32(v_b_u2081_262_);
v___x_268_ = 6;
v___x_269_ = lean_uint32_shift_left(v___x_267_, v___x_268_);
v___x_270_ = lean_uint32_lor(v___x_266_, v___x_269_);
v___x_271_ = lean_uint8_to_uint32(v_b_u2082_263_);
v_r_272_ = lean_uint32_lor(v___x_270_, v___x_271_);
v___x_273_ = 2048;
v___x_274_ = lean_uint32_dec_le(v___x_273_, v_r_272_);
if (v___x_274_ == 0)
{
lean_dec(v_i_167_);
return v___x_202_;
}
else
{
uint32_t v___x_275_; uint8_t v___x_276_; 
v___x_275_ = 55296;
v___x_276_ = lean_uint32_dec_lt(v_r_272_, v___x_275_);
if (v___x_276_ == 0)
{
uint32_t v___x_277_; uint8_t v___x_278_; 
v___x_277_ = 57343;
v___x_278_ = lean_uint32_dec_lt(v___x_277_, v_r_272_);
v___y_190_ = v___x_278_;
goto v___jp_189_;
}
else
{
goto v___jp_172_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_279_ = lean_unsigned_to_nat(1u);
v___x_280_ = lean_nat_add(v_i_167_, v___x_279_);
v___x_281_ = lean_nat_dec_lt(v___x_280_, v___x_191_);
if (v___x_281_ == 0)
{
lean_dec(v___x_280_);
lean_dec(v_i_167_);
return v___x_281_;
}
else
{
uint8_t v___x_282_; uint8_t v___x_283_; uint8_t v___x_284_; 
v___x_282_ = lean_byte_array_fget(v_b_166_, v___x_280_);
lean_dec(v___x_280_);
v___x_283_ = lean_uint8_land(v___x_282_, v___x_201_);
v___x_284_ = lean_uint8_dec_eq(v___x_283_, v___x_195_);
if (v___x_284_ == 0)
{
lean_dec(v_i_167_);
return v___x_284_;
}
else
{
uint8_t v___x_285_; uint8_t v_b_u2080_286_; uint8_t v___x_287_; uint8_t v_b_u2081_288_; uint32_t v___x_289_; uint32_t v___x_290_; uint32_t v___x_291_; uint32_t v___x_292_; uint32_t v_r_293_; uint32_t v___x_294_; uint8_t v___x_295_; 
v___x_285_ = 31;
v_b_u2080_286_ = lean_uint8_land(v___x_194_, v___x_285_);
v___x_287_ = 63;
v_b_u2081_288_ = lean_uint8_land(v___x_282_, v___x_287_);
v___x_289_ = lean_uint8_to_uint32(v_b_u2080_286_);
v___x_290_ = 6;
v___x_291_ = lean_uint32_shift_left(v___x_289_, v___x_290_);
v___x_292_ = lean_uint8_to_uint32(v_b_u2081_288_);
v_r_293_ = lean_uint32_lor(v___x_291_, v___x_292_);
v___x_294_ = 128;
v___x_295_ = lean_uint32_dec_le(v___x_294_, v_r_293_);
v___y_190_ = v___x_295_;
goto v___jp_189_;
}
}
}
}
else
{
goto v___jp_172_;
}
}
v___jp_168_:
{
lean_object* v___x_170_; 
v___x_170_ = lean_nat_add(v_i_167_, v___y_169_);
lean_dec(v_i_167_);
v_i_167_ = v___x_170_;
goto _start;
}
v___jp_172_:
{
uint8_t v___x_173_; uint8_t v___x_174_; uint8_t v___x_175_; uint8_t v___x_176_; uint8_t v___x_177_; 
v___x_173_ = lean_byte_array_fget(v_b_166_, v_i_167_);
v___x_174_ = 128;
v___x_175_ = lean_uint8_land(v___x_173_, v___x_174_);
v___x_176_ = 0;
v___x_177_ = lean_uint8_dec_eq(v___x_175_, v___x_176_);
if (v___x_177_ == 0)
{
uint8_t v___x_178_; uint8_t v___x_179_; uint8_t v___x_180_; uint8_t v___x_181_; 
v___x_178_ = 224;
v___x_179_ = lean_uint8_land(v___x_173_, v___x_178_);
v___x_180_ = 192;
v___x_181_ = lean_uint8_dec_eq(v___x_179_, v___x_180_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; uint8_t v___x_183_; uint8_t v___x_184_; 
v___x_182_ = 240;
v___x_183_ = lean_uint8_land(v___x_173_, v___x_182_);
v___x_184_ = lean_uint8_dec_eq(v___x_183_, v___x_178_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; 
v___x_185_ = lean_unsigned_to_nat(4u);
v___y_169_ = v___x_185_;
goto v___jp_168_;
}
else
{
lean_object* v___x_186_; 
v___x_186_ = lean_unsigned_to_nat(3u);
v___y_169_ = v___x_186_;
goto v___jp_168_;
}
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_unsigned_to_nat(2u);
v___y_169_ = v___x_187_;
goto v___jp_168_;
}
}
else
{
lean_object* v___x_188_; 
v___x_188_ = lean_unsigned_to_nat(1u);
v___y_169_ = v___x_188_;
goto v___jp_168_;
}
}
v___jp_189_:
{
if (v___y_190_ == 0)
{
lean_dec(v_i_167_);
return v___y_190_;
}
else
{
goto v___jp_172_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___redArg___boxed(lean_object* v_b_296_, lean_object* v_i_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = l_ByteArray_validateUTF8_go___redArg(v_b_296_, v_i_297_);
lean_dec_ref(v_b_296_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go(lean_object* v_b_300_, lean_object* v_i_301_, lean_object* v_hi_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = l_ByteArray_validateUTF8_go___redArg(v_b_300_, v_i_301_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___boxed(lean_object* v_b_304_, lean_object* v_i_305_, lean_object* v_hi_306_){
_start:
{
uint8_t v_res_307_; lean_object* v_r_308_; 
v_res_307_ = l_ByteArray_validateUTF8_go(v_b_304_, v_i_305_, v_hi_306_);
lean_dec_ref(v_b_304_);
v_r_308_ = lean_box(v_res_307_);
return v_r_308_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8___boxed(lean_object* v_b_310_){
_start:
{
uint8_t v_res_311_; lean_object* v_r_312_; 
v_res_311_ = lean_string_validate_utf8(v_b_310_);
lean_dec_ref(v_b_310_);
v_r_312_ = lean_box(v_res_311_);
return v_r_312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter___redArg(lean_object* v_x_313_, lean_object* v_h__1_314_, lean_object* v_h__2_315_){
_start:
{
if (lean_obj_tag(v_x_313_) == 0)
{
lean_object* v___x_316_; 
lean_dec(v_h__2_315_);
v___x_316_ = lean_apply_1(v_h__1_314_, lean_box(0));
return v___x_316_;
}
else
{
lean_object* v_val_317_; lean_object* v___x_318_; 
lean_dec(v_h__1_314_);
v_val_317_ = lean_ctor_get(v_x_313_, 0);
lean_inc(v_val_317_);
lean_dec_ref_known(v_x_313_, 1);
v___x_318_ = lean_apply_2(v_h__2_315_, v_val_317_, lean_box(0));
return v___x_318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter(lean_object* v_motive_319_, lean_object* v_x_320_, lean_object* v_h__1_321_, lean_object* v_h__2_322_){
_start:
{
if (lean_obj_tag(v_x_320_) == 0)
{
lean_object* v___x_323_; 
lean_dec(v_h__2_322_);
v___x_323_ = lean_apply_1(v_h__1_321_, lean_box(0));
return v___x_323_;
}
else
{
lean_object* v_val_324_; lean_object* v___x_325_; 
lean_dec(v_h__1_321_);
v_val_324_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_val_324_);
lean_dec_ref_known(v_x_320_, 1);
v___x_325_ = lean_apply_2(v_h__2_322_, v_val_324_, lean_box(0));
return v___x_325_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(uint8_t v_x_326_, lean_object* v_h__1_327_, lean_object* v_h__2_328_){
_start:
{
if (v_x_326_ == 0)
{
lean_object* v___x_329_; 
lean_dec(v_h__2_328_);
v___x_329_ = lean_apply_1(v_h__1_327_, lean_box(0));
return v___x_329_;
}
else
{
lean_object* v___x_330_; 
lean_dec(v_h__1_327_);
v___x_330_ = lean_apply_1(v_h__2_328_, lean_box(0));
return v___x_330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg___boxed(lean_object* v_x_331_, lean_object* v_h__1_332_, lean_object* v_h__2_333_){
_start:
{
uint8_t v_x_26__boxed_334_; lean_object* v_res_335_; 
v_x_26__boxed_334_ = lean_unbox(v_x_331_);
v_res_335_ = l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(v_x_26__boxed_334_, v_h__1_332_, v_h__2_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(lean_object* v_motive_336_, uint8_t v_x_337_, lean_object* v_h__1_338_, lean_object* v_h__2_339_){
_start:
{
if (v_x_337_ == 0)
{
lean_object* v___x_340_; 
lean_dec(v_h__2_339_);
v___x_340_ = lean_apply_1(v_h__1_338_, lean_box(0));
return v___x_340_;
}
else
{
lean_object* v___x_341_; 
lean_dec(v_h__1_338_);
v___x_341_ = lean_apply_1(v_h__2_339_, lean_box(0));
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___boxed(lean_object* v_motive_342_, lean_object* v_x_343_, lean_object* v_h__1_344_, lean_object* v_h__2_345_){
_start:
{
uint8_t v_x_33__boxed_346_; lean_object* v_res_347_; 
v_x_33__boxed_346_ = lean_unbox(v_x_343_);
v_res_347_ = l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(v_motive_342_, v_x_33__boxed_346_, v_h__1_344_, v_h__2_345_);
return v_res_347_;
}
}
LEAN_EXPORT uint8_t l_instDecidableIsValidUTF8(lean_object* v_b_348_){
_start:
{
uint8_t v___x_349_; 
v___x_349_ = lean_string_validate_utf8(v_b_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_instDecidableIsValidUTF8___boxed(lean_object* v_b_350_){
_start:
{
uint8_t v_res_351_; lean_object* v_r_352_; 
v_res_351_ = l_instDecidableIsValidUTF8(v_b_350_);
lean_dec_ref(v_b_350_);
v_r_352_ = lean_box(v_res_351_);
return v_r_352_;
}
}
LEAN_EXPORT lean_object* l_String_fromUTF8_x3f(lean_object* v_a_353_){
_start:
{
uint8_t v___x_354_; 
v___x_354_ = lean_string_validate_utf8(v_a_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; 
lean_dec_ref(v_a_353_);
v___x_355_ = lean_box(0);
return v___x_355_;
}
else
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_string_from_utf8_unchecked(v_a_353_);
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
return v___x_357_;
}
}
}
static lean_object* _init_l_String_fromUTF8_x21___closed__4(void){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_362_ = ((lean_object*)(l_String_fromUTF8_x21___closed__3));
v___x_363_ = lean_unsigned_to_nat(46u);
v___x_364_ = lean_unsigned_to_nat(193u);
v___x_365_ = ((lean_object*)(l_String_fromUTF8_x21___closed__2));
v___x_366_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_367_ = l_mkPanicMessageWithDecl(v___x_366_, v___x_365_, v___x_364_, v___x_363_, v___x_362_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_String_fromUTF8_x21(lean_object* v_a_368_){
_start:
{
uint8_t v___x_369_; 
v___x_369_ = lean_string_validate_utf8(v_a_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; 
lean_dec_ref(v_a_368_);
v___x_370_ = ((lean_object*)(l_String_fromUTF8_x21___closed__0));
v___x_371_ = lean_obj_once(&l_String_fromUTF8_x21___closed__4, &l_String_fromUTF8_x21___closed__4_once, _init_l_String_fromUTF8_x21___closed__4);
v___x_372_ = l_panic___redArg(v___x_370_, v___x_371_);
return v___x_372_;
}
else
{
lean_object* v___x_373_; 
v___x_373_ = lean_string_from_utf8_unchecked(v_a_368_);
return v___x_373_;
}
}
}
LEAN_EXPORT lean_object* l_String_Internal_toArray(lean_object* v_b_374_){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v_val_379_; 
v___x_375_ = lean_string_to_utf8(v_b_374_);
v___x_376_ = lean_unsigned_to_nat(0u);
v___x_377_ = ((lean_object*)(l_ByteArray_utf8Decode_x3f___closed__0));
v___x_378_ = l_ByteArray_utf8Decode_x3f_go___redArg(v___x_375_, v___x_376_, v___x_377_);
lean_dec_ref(v___x_375_);
v_val_379_ = lean_ctor_get(v___x_378_, 0);
lean_inc(v_val_379_);
lean_dec(v___x_378_);
return v_val_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__3_splitter___redArg(lean_object* v_ws_380_, lean_object* v_h__1_381_, lean_object* v_h__2_382_){
_start:
{
if (lean_obj_tag(v_ws_380_) == 0)
{
lean_object* v___x_383_; 
lean_dec(v_h__1_381_);
v___x_383_ = lean_apply_2(v_h__2_382_, v_ws_380_, lean_box(0));
return v___x_383_;
}
else
{
lean_object* v_head_384_; lean_object* v_tail_385_; lean_object* v___x_386_; 
lean_dec(v_h__2_382_);
v_head_384_ = lean_ctor_get(v_ws_380_, 0);
lean_inc(v_head_384_);
v_tail_385_ = lean_ctor_get(v_ws_380_, 1);
lean_inc(v_tail_385_);
lean_dec_ref_known(v_ws_380_, 2);
v___x_386_ = lean_apply_2(v_h__1_381_, v_head_384_, v_tail_385_);
return v___x_386_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__3_splitter(lean_object* v_motive_387_, lean_object* v_ws_388_, lean_object* v_h__1_389_, lean_object* v_h__2_390_){
_start:
{
if (lean_obj_tag(v_ws_388_) == 0)
{
lean_object* v___x_391_; 
lean_dec(v_h__1_389_);
v___x_391_ = lean_apply_2(v_h__2_390_, v_ws_388_, lean_box(0));
return v___x_391_;
}
else
{
lean_object* v_head_392_; lean_object* v_tail_393_; lean_object* v___x_394_; 
lean_dec(v_h__2_390_);
v_head_392_ = lean_ctor_get(v_ws_388_, 0);
lean_inc(v_head_392_);
v_tail_393_ = lean_ctor_get(v_ws_388_, 1);
lean_inc(v_tail_393_);
lean_dec_ref_known(v_ws_388_, 2);
v___x_394_ = lean_apply_2(v_h__1_389_, v_head_392_, v_tail_393_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__5_splitter___redArg(lean_object* v_ws_395_, lean_object* v_h__1_396_, lean_object* v_h__2_397_){
_start:
{
if (lean_obj_tag(v_ws_395_) == 0)
{
lean_object* v___x_398_; 
lean_dec(v_h__1_396_);
v___x_398_ = lean_apply_2(v_h__2_397_, v_ws_395_, lean_box(0));
return v___x_398_;
}
else
{
lean_object* v_tail_399_; 
v_tail_399_ = lean_ctor_get(v_ws_395_, 1);
if (lean_obj_tag(v_tail_399_) == 0)
{
lean_object* v___x_400_; 
lean_dec(v_h__1_396_);
v___x_400_ = lean_apply_2(v_h__2_397_, v_ws_395_, lean_box(0));
return v___x_400_;
}
else
{
lean_object* v_head_401_; lean_object* v_head_402_; lean_object* v_tail_403_; lean_object* v___x_404_; 
lean_inc_ref(v_tail_399_);
lean_dec(v_h__2_397_);
v_head_401_ = lean_ctor_get(v_ws_395_, 0);
lean_inc(v_head_401_);
lean_dec_ref_known(v_ws_395_, 2);
v_head_402_ = lean_ctor_get(v_tail_399_, 0);
lean_inc(v_head_402_);
v_tail_403_ = lean_ctor_get(v_tail_399_, 1);
lean_inc(v_tail_403_);
lean_dec_ref_known(v_tail_399_, 2);
v___x_404_ = lean_apply_3(v_h__1_396_, v_head_401_, v_head_402_, v_tail_403_);
return v___x_404_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__5_splitter(lean_object* v_motive_405_, lean_object* v_ws_406_, lean_object* v_h__1_407_, lean_object* v_h__2_408_){
_start:
{
if (lean_obj_tag(v_ws_406_) == 0)
{
lean_object* v___x_409_; 
lean_dec(v_h__1_407_);
v___x_409_ = lean_apply_2(v_h__2_408_, v_ws_406_, lean_box(0));
return v___x_409_;
}
else
{
lean_object* v_tail_410_; 
v_tail_410_ = lean_ctor_get(v_ws_406_, 1);
if (lean_obj_tag(v_tail_410_) == 0)
{
lean_object* v___x_411_; 
lean_dec(v_h__1_407_);
v___x_411_ = lean_apply_2(v_h__2_408_, v_ws_406_, lean_box(0));
return v___x_411_;
}
else
{
lean_object* v_head_412_; lean_object* v_head_413_; lean_object* v_tail_414_; lean_object* v___x_415_; 
lean_inc_ref(v_tail_410_);
lean_dec(v_h__2_408_);
v_head_412_ = lean_ctor_get(v_ws_406_, 0);
lean_inc(v_head_412_);
lean_dec_ref_known(v_ws_406_, 2);
v_head_413_ = lean_ctor_get(v_tail_410_, 0);
lean_inc(v_head_413_);
v_tail_414_ = lean_ctor_get(v_tail_410_, 1);
lean_inc(v_tail_414_);
lean_dec_ref_known(v_tail_410_, 2);
v___x_415_ = lean_apply_3(v_h__1_407_, v_head_412_, v_head_413_, v_tail_414_);
return v___x_415_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__7_splitter___redArg(lean_object* v_ws_416_, lean_object* v_h__1_417_, lean_object* v_h__2_418_){
_start:
{
if (lean_obj_tag(v_ws_416_) == 0)
{
lean_object* v___x_419_; 
lean_dec(v_h__1_417_);
v___x_419_ = lean_apply_2(v_h__2_418_, v_ws_416_, lean_box(0));
return v___x_419_;
}
else
{
lean_object* v_tail_420_; 
v_tail_420_ = lean_ctor_get(v_ws_416_, 1);
if (lean_obj_tag(v_tail_420_) == 0)
{
lean_object* v___x_421_; 
lean_dec(v_h__1_417_);
v___x_421_ = lean_apply_2(v_h__2_418_, v_ws_416_, lean_box(0));
return v___x_421_;
}
else
{
lean_object* v_tail_422_; 
v_tail_422_ = lean_ctor_get(v_tail_420_, 1);
if (lean_obj_tag(v_tail_422_) == 0)
{
lean_object* v___x_423_; 
lean_dec(v_h__1_417_);
v___x_423_ = lean_apply_2(v_h__2_418_, v_ws_416_, lean_box(0));
return v___x_423_;
}
else
{
lean_object* v_head_424_; lean_object* v_head_425_; lean_object* v_head_426_; lean_object* v_tail_427_; lean_object* v___x_428_; 
lean_inc_ref(v_tail_422_);
lean_inc_ref(v_tail_420_);
lean_dec(v_h__2_418_);
v_head_424_ = lean_ctor_get(v_ws_416_, 0);
lean_inc(v_head_424_);
lean_dec_ref_known(v_ws_416_, 2);
v_head_425_ = lean_ctor_get(v_tail_420_, 0);
lean_inc(v_head_425_);
lean_dec_ref_known(v_tail_420_, 2);
v_head_426_ = lean_ctor_get(v_tail_422_, 0);
lean_inc(v_head_426_);
v_tail_427_ = lean_ctor_get(v_tail_422_, 1);
lean_inc(v_tail_427_);
lean_dec_ref_known(v_tail_422_, 2);
v___x_428_ = lean_apply_4(v_h__1_417_, v_head_424_, v_head_425_, v_head_426_, v_tail_427_);
return v___x_428_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__7_splitter(lean_object* v_motive_429_, lean_object* v_ws_430_, lean_object* v_h__1_431_, lean_object* v_h__2_432_){
_start:
{
if (lean_obj_tag(v_ws_430_) == 0)
{
lean_object* v___x_433_; 
lean_dec(v_h__1_431_);
v___x_433_ = lean_apply_2(v_h__2_432_, v_ws_430_, lean_box(0));
return v___x_433_;
}
else
{
lean_object* v_tail_434_; 
v_tail_434_ = lean_ctor_get(v_ws_430_, 1);
if (lean_obj_tag(v_tail_434_) == 0)
{
lean_object* v___x_435_; 
lean_dec(v_h__1_431_);
v___x_435_ = lean_apply_2(v_h__2_432_, v_ws_430_, lean_box(0));
return v___x_435_;
}
else
{
lean_object* v_tail_436_; 
v_tail_436_ = lean_ctor_get(v_tail_434_, 1);
if (lean_obj_tag(v_tail_436_) == 0)
{
lean_object* v___x_437_; 
lean_dec(v_h__1_431_);
v___x_437_ = lean_apply_2(v_h__2_432_, v_ws_430_, lean_box(0));
return v___x_437_;
}
else
{
lean_object* v_head_438_; lean_object* v_head_439_; lean_object* v_head_440_; lean_object* v_tail_441_; lean_object* v___x_442_; 
lean_inc_ref(v_tail_436_);
lean_inc_ref(v_tail_434_);
lean_dec(v_h__2_432_);
v_head_438_ = lean_ctor_get(v_ws_430_, 0);
lean_inc(v_head_438_);
lean_dec_ref_known(v_ws_430_, 2);
v_head_439_ = lean_ctor_get(v_tail_434_, 0);
lean_inc(v_head_439_);
lean_dec_ref_known(v_tail_434_, 2);
v_head_440_ = lean_ctor_get(v_tail_436_, 0);
lean_inc(v_head_440_);
v_tail_441_ = lean_ctor_get(v_tail_436_, 1);
lean_inc(v_tail_441_);
lean_dec_ref_known(v_tail_436_, 2);
v___x_442_ = lean_apply_4(v_h__1_431_, v_head_438_, v_head_439_, v_head_440_, v_tail_441_);
return v___x_442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__9_splitter___redArg(lean_object* v_x_443_, lean_object* v_h__1_444_, lean_object* v_h__2_445_){
_start:
{
if (lean_obj_tag(v_x_443_) == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
lean_dec(v_h__2_445_);
v___x_446_ = lean_box(0);
v___x_447_ = lean_apply_1(v_h__1_444_, v___x_446_);
return v___x_447_;
}
else
{
lean_object* v_head_448_; lean_object* v_tail_449_; lean_object* v___x_450_; 
lean_dec(v_h__1_444_);
v_head_448_ = lean_ctor_get(v_x_443_, 0);
lean_inc(v_head_448_);
v_tail_449_ = lean_ctor_get(v_x_443_, 1);
lean_inc(v_tail_449_);
lean_dec_ref_known(v_x_443_, 2);
v___x_450_ = lean_apply_2(v_h__2_445_, v_head_448_, v_tail_449_);
return v___x_450_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Internal_utf8DecodeList_match__9_splitter(lean_object* v_motive_451_, lean_object* v_x_452_, lean_object* v_h__1_453_, lean_object* v_h__2_454_){
_start:
{
if (lean_obj_tag(v_x_452_) == 0)
{
lean_object* v___x_455_; lean_object* v___x_456_; 
lean_dec(v_h__2_454_);
v___x_455_ = lean_box(0);
v___x_456_ = lean_apply_1(v_h__1_453_, v___x_455_);
return v___x_456_;
}
else
{
lean_object* v_head_457_; lean_object* v_tail_458_; lean_object* v___x_459_; 
lean_dec(v_h__1_453_);
v_head_457_ = lean_ctor_get(v_x_452_, 0);
lean_inc(v_head_457_);
v_tail_458_ = lean_ctor_get(v_x_452_, 1);
lean_inc(v_tail_458_);
lean_dec_ref_known(v_x_452_, 2);
v___x_459_ = lean_apply_2(v_h__2_454_, v_head_457_, v_tail_458_);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___redArg(uint8_t v_x_460_, lean_object* v_h__1_461_, lean_object* v_h__2_462_, lean_object* v_h__3_463_, lean_object* v_h__4_464_, lean_object* v_h__5_465_){
_start:
{
switch(v_x_460_)
{
case 0:
{
lean_object* v___x_466_; 
lean_dec(v_h__5_465_);
lean_dec(v_h__4_464_);
lean_dec(v_h__3_463_);
lean_dec(v_h__2_462_);
v___x_466_ = lean_apply_1(v_h__1_461_, lean_box(0));
return v___x_466_;
}
case 1:
{
lean_object* v___x_467_; 
lean_dec(v_h__5_465_);
lean_dec(v_h__4_464_);
lean_dec(v_h__3_463_);
lean_dec(v_h__1_461_);
v___x_467_ = lean_apply_1(v_h__2_462_, lean_box(0));
return v___x_467_;
}
case 2:
{
lean_object* v___x_468_; 
lean_dec(v_h__5_465_);
lean_dec(v_h__4_464_);
lean_dec(v_h__2_462_);
lean_dec(v_h__1_461_);
v___x_468_ = lean_apply_1(v_h__3_463_, lean_box(0));
return v___x_468_;
}
case 3:
{
lean_object* v___x_469_; 
lean_dec(v_h__5_465_);
lean_dec(v_h__3_463_);
lean_dec(v_h__2_462_);
lean_dec(v_h__1_461_);
v___x_469_ = lean_apply_1(v_h__4_464_, lean_box(0));
return v___x_469_;
}
default: 
{
lean_object* v___x_470_; 
lean_dec(v_h__4_464_);
lean_dec(v_h__3_463_);
lean_dec(v_h__2_462_);
lean_dec(v_h__1_461_);
v___x_470_ = lean_apply_1(v_h__5_465_, lean_box(0));
return v___x_470_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___redArg___boxed(lean_object* v_x_471_, lean_object* v_h__1_472_, lean_object* v_h__2_473_, lean_object* v_h__3_474_, lean_object* v_h__4_475_, lean_object* v_h__5_476_){
_start:
{
uint8_t v_x_47__boxed_477_; lean_object* v_res_478_; 
v_x_47__boxed_477_ = lean_unbox(v_x_471_);
v_res_478_ = l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___redArg(v_x_47__boxed_477_, v_h__1_472_, v_h__2_473_, v_h__3_474_, v_h__4_475_, v_h__5_476_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter(lean_object* v_motive_479_, uint8_t v_x_480_, lean_object* v_h__1_481_, lean_object* v_h__2_482_, lean_object* v_h__3_483_, lean_object* v_h__4_484_, lean_object* v_h__5_485_){
_start:
{
switch(v_x_480_)
{
case 0:
{
lean_object* v___x_486_; 
lean_dec(v_h__5_485_);
lean_dec(v_h__4_484_);
lean_dec(v_h__3_483_);
lean_dec(v_h__2_482_);
v___x_486_ = lean_apply_1(v_h__1_481_, lean_box(0));
return v___x_486_;
}
case 1:
{
lean_object* v___x_487_; 
lean_dec(v_h__5_485_);
lean_dec(v_h__4_484_);
lean_dec(v_h__3_483_);
lean_dec(v_h__1_481_);
v___x_487_ = lean_apply_1(v_h__2_482_, lean_box(0));
return v___x_487_;
}
case 2:
{
lean_object* v___x_488_; 
lean_dec(v_h__5_485_);
lean_dec(v_h__4_484_);
lean_dec(v_h__2_482_);
lean_dec(v_h__1_481_);
v___x_488_ = lean_apply_1(v_h__3_483_, lean_box(0));
return v___x_488_;
}
case 3:
{
lean_object* v___x_489_; 
lean_dec(v_h__5_485_);
lean_dec(v_h__3_483_);
lean_dec(v_h__2_482_);
lean_dec(v_h__1_481_);
v___x_489_ = lean_apply_1(v_h__4_484_, lean_box(0));
return v___x_489_;
}
default: 
{
lean_object* v___x_490_; 
lean_dec(v_h__4_484_);
lean_dec(v_h__3_483_);
lean_dec(v_h__2_482_);
lean_dec(v_h__1_481_);
v___x_490_ = lean_apply_1(v_h__5_485_, lean_box(0));
return v___x_490_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter___boxed(lean_object* v_motive_491_, lean_object* v_x_492_, lean_object* v_h__1_493_, lean_object* v_h__2_494_, lean_object* v_h__3_495_, lean_object* v_h__4_496_, lean_object* v_h__5_497_){
_start:
{
uint8_t v_x_60__boxed_498_; lean_object* v_res_499_; 
v_x_60__boxed_498_ = lean_unbox(v_x_492_);
v_res_499_ = l___private_Init_Data_String_Basic_0__ByteArray_utf8DecodeChar_x3f_match__1_splitter(v_motive_491_, v_x_60__boxed_498_, v_h__1_493_, v_h__2_494_, v_h__3_495_, v_h__4_496_, v_h__5_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValid___boxed(lean_object* v_s_502_, lean_object* v_p_503_){
_start:
{
uint8_t v_res_504_; lean_object* v_r_505_; 
v_res_504_ = lean_string_is_valid_pos(v_s_502_, v_p_503_);
lean_dec(v_p_503_);
lean_dec_ref(v_s_502_);
v_r_505_ = lean_box(v_res_504_);
return v_r_505_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValid(lean_object* v_s_506_, lean_object* v_p_507_){
_start:
{
uint8_t v___x_508_; 
v___x_508_ = lean_string_is_valid_pos(v_s_506_, v_p_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValid___boxed(lean_object* v_s_509_, lean_object* v_p_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_String_instDecidableIsValid(v_s_509_, v_p_510_);
lean_dec(v_p_510_);
lean_dec_ref(v_s_509_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT lean_object* l_String_extract___boxed(lean_object* v_s_516_, lean_object* v_b_517_, lean_object* v_e_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = lean_string_utf8_extract_fast(v_s_516_, v_b_517_, v_e_518_);
lean_dec(v_e_518_);
lean_dec(v_b_517_);
lean_dec_ref(v_s_516_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract(lean_object* v_s_520_, lean_object* v_b_521_, lean_object* v_e_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = lean_string_utf8_extract_fast(v_s_520_, v_b_521_, v_e_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract___boxed(lean_object* v_s_524_, lean_object* v_b_525_, lean_object* v_e_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_String_Pos_extract(v_s_524_, v_b_525_, v_e_526_);
lean_dec(v_e_526_);
lean_dec(v_b_525_);
lean_dec_ref(v_s_524_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy(lean_object* v_s_528_){
_start:
{
lean_object* v_str_529_; lean_object* v_startInclusive_530_; lean_object* v_endExclusive_531_; lean_object* v___x_532_; 
v_str_529_ = lean_ctor_get(v_s_528_, 0);
v_startInclusive_530_ = lean_ctor_get(v_s_528_, 1);
v_endExclusive_531_ = lean_ctor_get(v_s_528_, 2);
v___x_532_ = lean_string_utf8_extract_fast(v_str_529_, v_startInclusive_530_, v_endExclusive_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy___boxed(lean_object* v_s_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_String_Slice_copy(v_s_533_);
lean_dec_ref(v_s_533_);
return v_res_534_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_isValidForSlice(lean_object* v_s_535_, lean_object* v_p_536_){
_start:
{
lean_object* v_str_537_; lean_object* v_startInclusive_538_; lean_object* v_endExclusive_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v_str_537_ = lean_ctor_get(v_s_535_, 0);
v_startInclusive_538_ = lean_ctor_get(v_s_535_, 1);
v_endExclusive_539_ = lean_ctor_get(v_s_535_, 2);
v___x_540_ = lean_nat_sub(v_endExclusive_539_, v_startInclusive_538_);
v___x_541_ = lean_unsigned_to_nat(1u);
v___x_542_ = lean_nat_add(v_p_536_, v___x_541_);
v___x_543_ = lean_nat_dec_le(v___x_542_, v___x_540_);
lean_dec(v___x_542_);
if (v___x_543_ == 0)
{
uint8_t v_decide_544_; 
v_decide_544_ = lean_nat_dec_eq(v_p_536_, v___x_540_);
lean_dec(v___x_540_);
return v_decide_544_;
}
else
{
lean_object* v___x_545_; uint8_t v___x_546_; uint8_t v___x_547_; uint8_t v___x_548_; uint8_t v___x_549_; uint8_t v___x_550_; 
lean_dec(v___x_540_);
v___x_545_ = lean_nat_add(v_startInclusive_538_, v_p_536_);
v___x_546_ = lean_string_get_byte_fast(v_str_537_, v___x_545_);
v___x_547_ = 128;
v___x_548_ = lean_uint8_land(v___x_546_, v___x_547_);
v___x_549_ = 0;
v___x_550_ = lean_uint8_dec_eq(v___x_548_, v___x_549_);
if (v___x_550_ == 0)
{
uint8_t v___x_551_; uint8_t v___x_552_; uint8_t v___x_553_; uint8_t v___x_554_; 
v___x_551_ = 224;
v___x_552_ = lean_uint8_land(v___x_546_, v___x_551_);
v___x_553_ = 192;
v___x_554_ = lean_uint8_dec_eq(v___x_552_, v___x_553_);
if (v___x_554_ == 0)
{
uint8_t v___x_555_; uint8_t v___x_556_; uint8_t v___x_557_; 
v___x_555_ = 240;
v___x_556_ = lean_uint8_land(v___x_546_, v___x_555_);
v___x_557_ = lean_uint8_dec_eq(v___x_556_, v___x_551_);
if (v___x_557_ == 0)
{
uint8_t v___x_558_; uint8_t v___x_559_; uint8_t v___x_560_; 
v___x_558_ = 248;
v___x_559_ = lean_uint8_land(v___x_546_, v___x_558_);
v___x_560_ = lean_uint8_dec_eq(v___x_559_, v___x_555_);
return v___x_560_;
}
else
{
return v___x_557_;
}
}
else
{
return v___x_554_;
}
}
else
{
return v___x_550_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValidForSlice___boxed(lean_object* v_s_561_, lean_object* v_p_562_){
_start:
{
uint8_t v_res_563_; lean_object* v_r_564_; 
v_res_563_ = l_String_Pos_Raw_isValidForSlice(v_s_561_, v_p_562_);
lean_dec(v_p_562_);
lean_dec_ref(v_s_561_);
v_r_564_ = lean_box(v_res_563_);
return v_r_564_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValidForSlice(lean_object* v_s_565_, lean_object* v_p_566_){
_start:
{
uint8_t v___x_567_; 
v___x_567_ = l_String_Pos_Raw_isValidForSlice(v_s_565_, v_p_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValidForSlice___boxed(lean_object* v_s_568_, lean_object* v_p_569_){
_start:
{
uint8_t v_res_570_; lean_object* v_r_571_; 
v_res_570_ = l_String_instDecidableIsValidForSlice(v_s_568_, v_p_569_);
lean_dec(v_p_569_);
lean_dec_ref(v_s_568_);
v_r_571_ = lean_box(v_res_570_);
return v_r_571_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str(lean_object* v_s_572_, lean_object* v_pos_573_){
_start:
{
lean_object* v_startInclusive_574_; lean_object* v___x_575_; 
v_startInclusive_574_ = lean_ctor_get(v_s_572_, 1);
v___x_575_ = lean_nat_add(v_startInclusive_574_, v_pos_573_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str___boxed(lean_object* v_s_576_, lean_object* v_pos_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_String_Slice_Pos_str(v_s_576_, v_pos_577_);
lean_dec(v_pos_577_);
lean_dec_ref(v_s_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg(lean_object* v_s_579_, lean_object* v_pos_580_){
_start:
{
lean_object* v_startInclusive_581_; lean_object* v___x_582_; 
v_startInclusive_581_ = lean_ctor_get(v_s_579_, 1);
v___x_582_ = lean_nat_sub(v_pos_580_, v_startInclusive_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg___boxed(lean_object* v_s_583_, lean_object* v_pos_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_String_Slice_Pos_ofStr___redArg(v_s_583_, v_pos_584_);
lean_dec(v_pos_584_);
lean_dec_ref(v_s_583_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr(lean_object* v_s_586_, lean_object* v_pos_587_, lean_object* v_h_u2081_588_, lean_object* v_h_u2082_589_){
_start:
{
lean_object* v_startInclusive_590_; lean_object* v___x_591_; 
v_startInclusive_590_ = lean_ctor_get(v_s_586_, 1);
v___x_591_ = lean_nat_sub(v_pos_587_, v_startInclusive_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___boxed(lean_object* v_s_592_, lean_object* v_pos_593_, lean_object* v_h_u2081_594_, lean_object* v_h_u2082_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_String_Slice_Pos_ofStr(v_s_592_, v_pos_593_, v_h_u2081_594_, v_h_u2082_595_);
lean_dec(v_pos_593_);
lean_dec_ref(v_s_592_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom(lean_object* v_s_597_, lean_object* v_pos_598_){
_start:
{
lean_object* v_str_599_; lean_object* v_startInclusive_600_; lean_object* v_endExclusive_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_609_; 
v_str_599_ = lean_ctor_get(v_s_597_, 0);
v_startInclusive_600_ = lean_ctor_get(v_s_597_, 1);
v_endExclusive_601_ = lean_ctor_get(v_s_597_, 2);
v_isSharedCheck_609_ = !lean_is_exclusive(v_s_597_);
if (v_isSharedCheck_609_ == 0)
{
v___x_603_ = v_s_597_;
v_isShared_604_ = v_isSharedCheck_609_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_endExclusive_601_);
lean_inc(v_startInclusive_600_);
lean_inc(v_str_599_);
lean_dec(v_s_597_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_609_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_605_ = lean_nat_add(v_startInclusive_600_, v_pos_598_);
lean_dec(v_startInclusive_600_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 1, v___x_605_);
v___x_607_ = v___x_603_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_str_599_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_endExclusive_601_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom___boxed(lean_object* v_s_610_, lean_object* v_pos_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_String_Slice_sliceFrom(v_s_610_, v_pos_611_);
lean_dec(v_pos_611_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart(lean_object* v_s_613_, lean_object* v_pos_614_){
_start:
{
lean_object* v_str_615_; lean_object* v_startInclusive_616_; lean_object* v_endExclusive_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_625_; 
v_str_615_ = lean_ctor_get(v_s_613_, 0);
v_startInclusive_616_ = lean_ctor_get(v_s_613_, 1);
v_endExclusive_617_ = lean_ctor_get(v_s_613_, 2);
v_isSharedCheck_625_ = !lean_is_exclusive(v_s_613_);
if (v_isSharedCheck_625_ == 0)
{
v___x_619_ = v_s_613_;
v_isShared_620_ = v_isSharedCheck_625_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_endExclusive_617_);
lean_inc(v_startInclusive_616_);
lean_inc(v_str_615_);
lean_dec(v_s_613_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_625_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
lean_object* v___x_621_; lean_object* v___x_623_; 
v___x_621_ = lean_nat_add(v_startInclusive_616_, v_pos_614_);
lean_dec(v_startInclusive_616_);
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 1, v___x_621_);
v___x_623_ = v___x_619_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_str_615_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v___x_621_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_endExclusive_617_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart___boxed(lean_object* v_s_626_, lean_object* v_pos_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_String_Slice_replaceStart(v_s_626_, v_pos_627_);
lean_dec(v_pos_627_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo(lean_object* v_s_629_, lean_object* v_pos_630_){
_start:
{
lean_object* v_str_631_; lean_object* v_startInclusive_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_640_; 
v_str_631_ = lean_ctor_get(v_s_629_, 0);
v_startInclusive_632_ = lean_ctor_get(v_s_629_, 1);
v_isSharedCheck_640_ = !lean_is_exclusive(v_s_629_);
if (v_isSharedCheck_640_ == 0)
{
lean_object* v_unused_641_; 
v_unused_641_ = lean_ctor_get(v_s_629_, 2);
lean_dec(v_unused_641_);
v___x_634_ = v_s_629_;
v_isShared_635_ = v_isSharedCheck_640_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_startInclusive_632_);
lean_inc(v_str_631_);
lean_dec(v_s_629_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_640_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_636_; lean_object* v___x_638_; 
v___x_636_ = lean_nat_add(v_startInclusive_632_, v_pos_630_);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 2, v___x_636_);
v___x_638_ = v___x_634_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_str_631_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_startInclusive_632_);
lean_ctor_set(v_reuseFailAlloc_639_, 2, v___x_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo___boxed(lean_object* v_s_642_, lean_object* v_pos_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_String_Slice_sliceTo(v_s_642_, v_pos_643_);
lean_dec(v_pos_643_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd(lean_object* v_s_645_, lean_object* v_pos_646_){
_start:
{
lean_object* v_str_647_; lean_object* v_startInclusive_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
v_str_647_ = lean_ctor_get(v_s_645_, 0);
v_startInclusive_648_ = lean_ctor_get(v_s_645_, 1);
v_isSharedCheck_656_ = !lean_is_exclusive(v_s_645_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; 
v_unused_657_ = lean_ctor_get(v_s_645_, 2);
lean_dec(v_unused_657_);
v___x_650_ = v_s_645_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_startInclusive_648_);
lean_inc(v_str_647_);
lean_dec(v_s_645_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_652_ = lean_nat_add(v_startInclusive_648_, v_pos_646_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 2, v___x_652_);
v___x_654_ = v___x_650_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_str_647_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_startInclusive_648_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v___x_652_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd___boxed(lean_object* v_s_658_, lean_object* v_pos_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l_String_Slice_replaceEnd(v_s_658_, v_pos_659_);
lean_dec(v_pos_659_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg(lean_object* v_s_661_, lean_object* v_newStart_662_, lean_object* v_newEnd_663_){
_start:
{
lean_object* v_str_664_; lean_object* v_startInclusive_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_674_; 
v_str_664_ = lean_ctor_get(v_s_661_, 0);
v_startInclusive_665_ = lean_ctor_get(v_s_661_, 1);
v_isSharedCheck_674_ = !lean_is_exclusive(v_s_661_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; 
v_unused_675_ = lean_ctor_get(v_s_661_, 2);
lean_dec(v_unused_675_);
v___x_667_ = v_s_661_;
v_isShared_668_ = v_isSharedCheck_674_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_startInclusive_665_);
lean_inc(v_str_664_);
lean_dec(v_s_661_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_674_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_669_ = lean_nat_add(v_startInclusive_665_, v_newStart_662_);
v___x_670_ = lean_nat_add(v_startInclusive_665_, v_newEnd_663_);
lean_dec(v_startInclusive_665_);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 2, v___x_670_);
lean_ctor_set(v___x_667_, 1, v___x_669_);
v___x_672_ = v___x_667_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_str_664_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v___x_670_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg___boxed(lean_object* v_s_676_, lean_object* v_newStart_677_, lean_object* v_newEnd_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_String_Slice_slice___redArg(v_s_676_, v_newStart_677_, v_newEnd_678_);
lean_dec(v_newEnd_678_);
lean_dec(v_newStart_677_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice(lean_object* v_s_680_, lean_object* v_newStart_681_, lean_object* v_newEnd_682_, lean_object* v_h_683_){
_start:
{
lean_object* v_str_684_; lean_object* v_startInclusive_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_694_; 
v_str_684_ = lean_ctor_get(v_s_680_, 0);
v_startInclusive_685_ = lean_ctor_get(v_s_680_, 1);
v_isSharedCheck_694_ = !lean_is_exclusive(v_s_680_);
if (v_isSharedCheck_694_ == 0)
{
lean_object* v_unused_695_; 
v_unused_695_ = lean_ctor_get(v_s_680_, 2);
lean_dec(v_unused_695_);
v___x_687_ = v_s_680_;
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_startInclusive_685_);
lean_inc(v_str_684_);
lean_dec(v_s_680_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_694_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_689_ = lean_nat_add(v_startInclusive_685_, v_newStart_681_);
v___x_690_ = lean_nat_add(v_startInclusive_685_, v_newEnd_682_);
lean_dec(v_startInclusive_685_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 2, v___x_690_);
lean_ctor_set(v___x_687_, 1, v___x_689_);
v___x_692_ = v___x_687_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_str_684_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_693_, 2, v___x_690_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___boxed(lean_object* v_s_696_, lean_object* v_newStart_697_, lean_object* v_newEnd_698_, lean_object* v_h_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_String_Slice_slice(v_s_696_, v_newStart_697_, v_newEnd_698_, v_h_699_);
lean_dec(v_newEnd_698_);
lean_dec(v_newStart_697_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg(lean_object* v_s_701_, lean_object* v_newStart_702_, lean_object* v_newEnd_703_){
_start:
{
lean_object* v_str_704_; lean_object* v_startInclusive_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_714_; 
v_str_704_ = lean_ctor_get(v_s_701_, 0);
v_startInclusive_705_ = lean_ctor_get(v_s_701_, 1);
v_isSharedCheck_714_ = !lean_is_exclusive(v_s_701_);
if (v_isSharedCheck_714_ == 0)
{
lean_object* v_unused_715_; 
v_unused_715_ = lean_ctor_get(v_s_701_, 2);
lean_dec(v_unused_715_);
v___x_707_ = v_s_701_;
v_isShared_708_ = v_isSharedCheck_714_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_startInclusive_705_);
lean_inc(v_str_704_);
lean_dec(v_s_701_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_714_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_712_; 
v___x_709_ = lean_nat_add(v_startInclusive_705_, v_newStart_702_);
v___x_710_ = lean_nat_add(v_startInclusive_705_, v_newEnd_703_);
lean_dec(v_startInclusive_705_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 2, v___x_710_);
lean_ctor_set(v___x_707_, 1, v___x_709_);
v___x_712_ = v___x_707_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_str_704_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v___x_710_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg___boxed(lean_object* v_s_716_, lean_object* v_newStart_717_, lean_object* v_newEnd_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_String_Slice_replaceStartEnd___redArg(v_s_716_, v_newStart_717_, v_newEnd_718_);
lean_dec(v_newEnd_718_);
lean_dec(v_newStart_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd(lean_object* v_s_720_, lean_object* v_newStart_721_, lean_object* v_newEnd_722_, lean_object* v_h_723_){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = l_String_Slice_replaceStartEnd___redArg(v_s_720_, v_newStart_721_, v_newEnd_722_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___boxed(lean_object* v_s_725_, lean_object* v_newStart_726_, lean_object* v_newEnd_727_, lean_object* v_h_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_String_Slice_replaceStartEnd(v_s_725_, v_newStart_726_, v_newEnd_727_, v_h_728_);
lean_dec(v_newEnd_727_);
lean_dec(v_newStart_726_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f(lean_object* v_s_730_, lean_object* v_newStart_731_, lean_object* v_newEnd_732_){
_start:
{
uint8_t v___x_733_; 
v___x_733_ = lean_nat_dec_le(v_newStart_731_, v_newEnd_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; 
lean_dec_ref(v_s_730_);
v___x_734_ = lean_box(0);
return v___x_734_;
}
else
{
lean_object* v_str_735_; lean_object* v_startInclusive_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_746_; 
v_str_735_ = lean_ctor_get(v_s_730_, 0);
v_startInclusive_736_ = lean_ctor_get(v_s_730_, 1);
v_isSharedCheck_746_ = !lean_is_exclusive(v_s_730_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; 
v_unused_747_ = lean_ctor_get(v_s_730_, 2);
lean_dec(v_unused_747_);
v___x_738_ = v_s_730_;
v_isShared_739_ = v_isSharedCheck_746_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_startInclusive_736_);
lean_inc(v_str_735_);
lean_dec(v_s_730_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_746_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_743_; 
v___x_740_ = lean_nat_add(v_startInclusive_736_, v_newStart_731_);
v___x_741_ = lean_nat_add(v_startInclusive_736_, v_newEnd_732_);
lean_dec(v_startInclusive_736_);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 2, v___x_741_);
lean_ctor_set(v___x_738_, 1, v___x_740_);
v___x_743_ = v___x_738_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_str_735_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v___x_741_);
v___x_743_ = v_reuseFailAlloc_745_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
return v___x_744_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f___boxed(lean_object* v_s_748_, lean_object* v_newStart_749_, lean_object* v_newEnd_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_String_Slice_slice_x3f(v_s_748_, v_newStart_749_, v_newEnd_750_);
lean_dec(v_newEnd_750_);
lean_dec(v_newStart_749_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_slice_x21_spec__0(lean_object* v_msg_752_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = l_String_instInhabitedSlice;
v___x_754_ = lean_panic_fn_borrowed(v___x_753_, v_msg_752_);
return v___x_754_;
}
}
static lean_object* _init_l_String_Slice_slice_x21___closed__2(void){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_757_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_758_ = lean_unsigned_to_nat(4u);
v___x_759_ = lean_unsigned_to_nat(1054u);
v___x_760_ = ((lean_object*)(l_String_Slice_slice_x21___closed__0));
v___x_761_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_762_ = l_mkPanicMessageWithDecl(v___x_761_, v___x_760_, v___x_759_, v___x_758_, v___x_757_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21(lean_object* v_s_763_, lean_object* v_newStart_764_, lean_object* v_newEnd_765_){
_start:
{
uint8_t v___x_766_; 
v___x_766_ = lean_nat_dec_le(v_newStart_764_, v_newEnd_765_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; lean_object* v___x_768_; 
lean_dec_ref(v_s_763_);
v___x_767_ = lean_obj_once(&l_String_Slice_slice_x21___closed__2, &l_String_Slice_slice_x21___closed__2_once, _init_l_String_Slice_slice_x21___closed__2);
v___x_768_ = l_panic___at___00String_Slice_slice_x21_spec__0(v___x_767_);
return v___x_768_;
}
else
{
lean_object* v_str_769_; lean_object* v_startInclusive_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_779_; 
v_str_769_ = lean_ctor_get(v_s_763_, 0);
v_startInclusive_770_ = lean_ctor_get(v_s_763_, 1);
v_isSharedCheck_779_ = !lean_is_exclusive(v_s_763_);
if (v_isSharedCheck_779_ == 0)
{
lean_object* v_unused_780_; 
v_unused_780_ = lean_ctor_get(v_s_763_, 2);
lean_dec(v_unused_780_);
v___x_772_ = v_s_763_;
v_isShared_773_ = v_isSharedCheck_779_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_startInclusive_770_);
lean_inc(v_str_769_);
lean_dec(v_s_763_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_779_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_777_; 
v___x_774_ = lean_nat_add(v_startInclusive_770_, v_newStart_764_);
v___x_775_ = lean_nat_add(v_startInclusive_770_, v_newEnd_765_);
lean_dec(v_startInclusive_770_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 2, v___x_775_);
lean_ctor_set(v___x_772_, 1, v___x_774_);
v___x_777_ = v___x_772_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_str_769_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v___x_774_);
lean_ctor_set(v_reuseFailAlloc_778_, 2, v___x_775_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21___boxed(lean_object* v_s_781_, lean_object* v_newStart_782_, lean_object* v_newEnd_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_String_Slice_slice_x21(v_s_781_, v_newStart_782_, v_newEnd_783_);
lean_dec(v_newEnd_783_);
lean_dec(v_newStart_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21(lean_object* v_s_785_, lean_object* v_newStart_786_, lean_object* v_newEnd_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_String_Slice_slice_x21(v_s_785_, v_newStart_786_, v_newEnd_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21___boxed(lean_object* v_s_789_, lean_object* v_newStart_790_, lean_object* v_newEnd_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_String_Slice_replaceStartEnd_x21(v_s_789_, v_newStart_790_, v_newEnd_791_);
lean_dec(v_newEnd_791_);
lean_dec(v_newStart_790_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_String_decodeChar___boxed(lean_object* v_s_796_, lean_object* v_byteIdx_797_, lean_object* v_h_798_){
_start:
{
uint32_t v_res_799_; lean_object* v_r_800_; 
v_res_799_ = lean_string_utf8_get_fast(v_s_796_, v_byteIdx_797_);
lean_dec(v_byteIdx_797_);
lean_dec_ref(v_s_796_);
v_r_800_ = lean_box_uint32(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get___redArg(lean_object* v_s_801_, lean_object* v_pos_802_){
_start:
{
lean_object* v_str_803_; lean_object* v_startInclusive_804_; lean_object* v___x_805_; uint32_t v___x_806_; 
v_str_803_ = lean_ctor_get(v_s_801_, 0);
v_startInclusive_804_ = lean_ctor_get(v_s_801_, 1);
v___x_805_ = lean_nat_add(v_startInclusive_804_, v_pos_802_);
v___x_806_ = lean_string_utf8_get_fast(v_str_803_, v___x_805_);
lean_dec(v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___redArg___boxed(lean_object* v_s_807_, lean_object* v_pos_808_){
_start:
{
uint32_t v_res_809_; lean_object* v_r_810_; 
v_res_809_ = l_String_Slice_Pos_get___redArg(v_s_807_, v_pos_808_);
lean_dec(v_pos_808_);
lean_dec_ref(v_s_807_);
v_r_810_ = lean_box_uint32(v_res_809_);
return v_r_810_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get(lean_object* v_s_811_, lean_object* v_pos_812_, lean_object* v_h_813_){
_start:
{
lean_object* v_str_814_; lean_object* v_startInclusive_815_; lean_object* v___x_816_; uint32_t v___x_817_; 
v_str_814_ = lean_ctor_get(v_s_811_, 0);
v_startInclusive_815_ = lean_ctor_get(v_s_811_, 1);
v___x_816_ = lean_nat_add(v_startInclusive_815_, v_pos_812_);
v___x_817_ = lean_string_utf8_get_fast(v_str_814_, v___x_816_);
lean_dec(v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___boxed(lean_object* v_s_818_, lean_object* v_pos_819_, lean_object* v_h_820_){
_start:
{
uint32_t v_res_821_; lean_object* v_r_822_; 
v_res_821_ = l_String_Slice_Pos_get(v_s_818_, v_pos_819_, v_h_820_);
lean_dec(v_pos_819_);
lean_dec_ref(v_s_818_);
v_r_822_ = lean_box_uint32(v_res_821_);
return v_r_822_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f(lean_object* v_s_823_, lean_object* v_pos_824_){
_start:
{
lean_object* v_str_825_; lean_object* v_startInclusive_826_; lean_object* v_endExclusive_827_; lean_object* v___x_828_; uint8_t v_decide_829_; 
v_str_825_ = lean_ctor_get(v_s_823_, 0);
v_startInclusive_826_ = lean_ctor_get(v_s_823_, 1);
v_endExclusive_827_ = lean_ctor_get(v_s_823_, 2);
v___x_828_ = lean_nat_sub(v_endExclusive_827_, v_startInclusive_826_);
v_decide_829_ = lean_nat_dec_eq(v_pos_824_, v___x_828_);
lean_dec(v___x_828_);
if (v_decide_829_ == 0)
{
lean_object* v___x_830_; uint32_t v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_830_ = lean_nat_add(v_startInclusive_826_, v_pos_824_);
v___x_831_ = lean_string_utf8_get_fast(v_str_825_, v___x_830_);
lean_dec(v___x_830_);
v___x_832_ = lean_box_uint32(v___x_831_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
return v___x_833_;
}
else
{
lean_object* v___x_834_; 
v___x_834_ = lean_box(0);
return v___x_834_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f___boxed(lean_object* v_s_835_, lean_object* v_pos_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_String_Slice_Pos_get_x3f(v_s_835_, v_pos_836_);
lean_dec(v_pos_836_);
lean_dec_ref(v_s_835_);
return v_res_837_;
}
}
static lean_object* _init_l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1(void){
_start:
{
uint32_t v___x_838_; lean_object* v___x_839_; 
v___x_838_ = 65;
v___x_839_ = lean_box_uint32(v___x_838_);
return v___x_839_;
}
}
LEAN_EXPORT uint32_t l_panic___at___00String_Slice_Pos_get_x21_spec__0(lean_object* v_msg_840_){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; uint32_t v___x_843_; 
v___x_841_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1;
v___x_842_ = lean_panic_fn_borrowed(v___x_841_, v_msg_840_);
v___x_843_ = lean_unbox_uint32(v___x_842_);
lean_dec(v___x_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed(lean_object* v_msg_844_){
_start:
{
uint32_t v_res_845_; lean_object* v_r_846_; 
v_res_845_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v_msg_844_);
v_r_846_ = lean_box_uint32(v_res_845_);
return v_r_846_;
}
}
static lean_object* _init_l_String_Slice_Pos_get_x21___closed__2(void){
_start:
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_849_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__1));
v___x_850_ = lean_unsigned_to_nat(29u);
v___x_851_ = lean_unsigned_to_nat(1139u);
v___x_852_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__0));
v___x_853_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_854_ = l_mkPanicMessageWithDecl(v___x_853_, v___x_852_, v___x_851_, v___x_850_, v___x_849_);
return v___x_854_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get_x21(lean_object* v_s_855_, lean_object* v_pos_856_){
_start:
{
lean_object* v_str_857_; lean_object* v_startInclusive_858_; lean_object* v_endExclusive_859_; lean_object* v___x_860_; uint8_t v_decide_861_; 
v_str_857_ = lean_ctor_get(v_s_855_, 0);
v_startInclusive_858_ = lean_ctor_get(v_s_855_, 1);
v_endExclusive_859_ = lean_ctor_get(v_s_855_, 2);
v___x_860_ = lean_nat_sub(v_endExclusive_859_, v_startInclusive_858_);
v_decide_861_ = lean_nat_dec_eq(v_pos_856_, v___x_860_);
lean_dec(v___x_860_);
if (v_decide_861_ == 0)
{
lean_object* v___x_862_; uint32_t v___x_863_; 
v___x_862_ = lean_nat_add(v_startInclusive_858_, v_pos_856_);
v___x_863_ = lean_string_utf8_get_fast(v_str_857_, v___x_862_);
lean_dec(v___x_862_);
return v___x_863_;
}
else
{
lean_object* v___x_864_; uint32_t v___x_865_; 
v___x_864_ = lean_obj_once(&l_String_Slice_Pos_get_x21___closed__2, &l_String_Slice_Pos_get_x21___closed__2_once, _init_l_String_Slice_Pos_get_x21___closed__2);
v___x_865_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v___x_864_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x21___boxed(lean_object* v_s_866_, lean_object* v_pos_867_){
_start:
{
uint32_t v_res_868_; lean_object* v_r_869_; 
v_res_868_ = l_String_Slice_Pos_get_x21(v_s_866_, v_pos_867_);
lean_dec(v_pos_867_);
lean_dec_ref(v_s_866_);
v_r_869_ = lean_box_uint32(v_res_868_);
return v_r_869_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg(lean_object* v_pos_870_){
_start:
{
lean_inc(v_pos_870_);
return v_pos_870_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg___boxed(lean_object* v_pos_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_String_Pos_toSlice___redArg(v_pos_871_);
lean_dec(v_pos_871_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice(lean_object* v_s_873_, lean_object* v_pos_874_){
_start:
{
lean_inc(v_pos_874_);
return v_pos_874_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___boxed(lean_object* v_s_875_, lean_object* v_pos_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_String_Pos_toSlice(v_s_875_, v_pos_876_);
lean_dec(v_pos_876_);
lean_dec_ref(v_s_875_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg(lean_object* v_pos_878_){
_start:
{
lean_inc(v_pos_878_);
return v_pos_878_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg___boxed(lean_object* v_pos_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_String_Pos_ofToSlice___redArg(v_pos_879_);
lean_dec(v_pos_879_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice(lean_object* v_s_881_, lean_object* v_pos_882_){
_start:
{
lean_inc(v_pos_882_);
return v_pos_882_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___boxed(lean_object* v_s_883_, lean_object* v_pos_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_String_Pos_ofToSlice(v_s_883_, v_pos_884_);
lean_dec(v_pos_884_);
lean_dec_ref(v_s_883_);
return v_res_885_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get___redArg(lean_object* v_s_886_, lean_object* v_pos_887_){
_start:
{
uint32_t v___x_888_; 
v___x_888_ = lean_string_utf8_get_fast(v_s_886_, v_pos_887_);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___redArg___boxed(lean_object* v_s_889_, lean_object* v_pos_890_){
_start:
{
uint32_t v_res_891_; lean_object* v_r_892_; 
v_res_891_ = l_String_Pos_get___redArg(v_s_889_, v_pos_890_);
lean_dec(v_pos_890_);
lean_dec_ref(v_s_889_);
v_r_892_ = lean_box_uint32(v_res_891_);
return v_r_892_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get(lean_object* v_s_893_, lean_object* v_pos_894_, lean_object* v_h_895_){
_start:
{
uint32_t v___x_896_; 
v___x_896_ = lean_string_utf8_get_fast(v_s_893_, v_pos_894_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___boxed(lean_object* v_s_897_, lean_object* v_pos_898_, lean_object* v_h_899_){
_start:
{
uint32_t v_res_900_; lean_object* v_r_901_; 
v_res_900_ = l_String_Pos_get(v_s_897_, v_pos_898_, v_h_899_);
lean_dec(v_pos_898_);
lean_dec_ref(v_s_897_);
v_r_901_ = lean_box_uint32(v_res_900_);
return v_r_901_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f(lean_object* v_s_902_, lean_object* v_pos_903_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_string_utf8_byte_size(v_s_902_);
v___x_906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_906_, 0, v_s_902_);
lean_ctor_set(v___x_906_, 1, v___x_904_);
lean_ctor_set(v___x_906_, 2, v___x_905_);
v___x_907_ = l_String_Slice_Pos_get_x3f(v___x_906_, v_pos_903_);
lean_dec_ref_known(v___x_906_, 3);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f___boxed(lean_object* v_s_908_, lean_object* v_pos_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_String_Pos_get_x3f(v_s_908_, v_pos_909_);
lean_dec(v_pos_909_);
return v_res_910_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get_x21(lean_object* v_s_911_, lean_object* v_pos_912_){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint32_t v___x_916_; 
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = lean_string_utf8_byte_size(v_s_911_);
v___x_915_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_915_, 0, v_s_911_);
lean_ctor_set(v___x_915_, 1, v___x_913_);
lean_ctor_set(v___x_915_, 2, v___x_914_);
v___x_916_ = l_String_Slice_Pos_get_x21(v___x_915_, v_pos_912_);
lean_dec_ref_known(v___x_915_, 3);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x21___boxed(lean_object* v_s_917_, lean_object* v_pos_918_){
_start:
{
uint32_t v_res_919_; lean_object* v_r_920_; 
v_res_919_ = l_String_Pos_get_x21(v_s_917_, v_pos_918_);
lean_dec(v_pos_918_);
v_r_920_ = lean_box_uint32(v_res_919_);
return v_r_920_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte___redArg(lean_object* v_s_921_, lean_object* v_pos_922_){
_start:
{
uint8_t v___x_923_; 
v___x_923_ = lean_string_get_byte_fast(v_s_921_, v_pos_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___redArg___boxed(lean_object* v_s_924_, lean_object* v_pos_925_){
_start:
{
uint8_t v_res_926_; lean_object* v_r_927_; 
v_res_926_ = l_String_Pos_byte___redArg(v_s_924_, v_pos_925_);
lean_dec_ref(v_s_924_);
v_r_927_ = lean_box(v_res_926_);
return v_r_927_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte(lean_object* v_s_928_, lean_object* v_pos_929_, lean_object* v_h_930_){
_start:
{
uint8_t v___x_931_; 
v___x_931_ = lean_string_get_byte_fast(v_s_928_, v_pos_929_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___boxed(lean_object* v_s_932_, lean_object* v_pos_933_, lean_object* v_h_934_){
_start:
{
uint8_t v_res_935_; lean_object* v_r_936_; 
v_res_935_ = l_String_Pos_byte(v_s_932_, v_pos_933_, v_h_934_);
lean_dec_ref(v_s_932_);
v_r_936_ = lean_box(v_res_935_);
return v_r_936_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg(lean_object* v_pos_937_){
_start:
{
lean_inc(v_pos_937_);
return v_pos_937_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg___boxed(lean_object* v_pos_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_String_Pos_ofCopy___redArg(v_pos_938_);
lean_dec(v_pos_938_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy(lean_object* v_s_940_, lean_object* v_pos_941_){
_start:
{
lean_inc(v_pos_941_);
return v_pos_941_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___boxed(lean_object* v_s_942_, lean_object* v_pos_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_String_Pos_ofCopy(v_s_942_, v_pos_943_);
lean_dec(v_pos_943_);
lean_dec_ref(v_s_942_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg(lean_object* v_pos_945_){
_start:
{
lean_inc(v_pos_945_);
return v_pos_945_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg___boxed(lean_object* v_pos_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_String_Slice_Pos_copy___redArg(v_pos_946_);
lean_dec(v_pos_946_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy(lean_object* v_s_948_, lean_object* v_pos_949_){
_start:
{
lean_inc(v_pos_949_);
return v_pos_949_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___boxed(lean_object* v_s_950_, lean_object* v_pos_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l_String_Slice_Pos_copy(v_s_950_, v_pos_951_);
lean_dec(v_pos_951_);
lean_dec_ref(v_s_950_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg(lean_object* v_pos_953_){
_start:
{
lean_inc(v_pos_953_);
return v_pos_953_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg___boxed(lean_object* v_pos_954_){
_start:
{
lean_object* v_res_955_; 
v_res_955_ = l_String_Slice_Pos_toCopy___redArg(v_pos_954_);
lean_dec(v_pos_954_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy(lean_object* v_s_956_, lean_object* v_pos_957_){
_start:
{
lean_inc(v_pos_957_);
return v_pos_957_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___boxed(lean_object* v_s_958_, lean_object* v_pos_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_String_Slice_Pos_toCopy(v_s_958_, v_pos_959_);
lean_dec(v_pos_959_);
lean_dec_ref(v_s_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_961_, lean_object* v_pos_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = lean_nat_add(v_p_u2080_961_, v_pos_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_964_, lean_object* v_pos_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_String_Slice_Pos_ofSliceFrom___redArg(v_p_u2080_964_, v_pos_965_);
lean_dec(v_pos_965_);
lean_dec(v_p_u2080_964_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom(lean_object* v_s_967_, lean_object* v_p_u2080_968_, lean_object* v_pos_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = lean_nat_add(v_p_u2080_968_, v_pos_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___boxed(lean_object* v_s_971_, lean_object* v_p_u2080_972_, lean_object* v_pos_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_String_Slice_Pos_ofSliceFrom(v_s_971_, v_p_u2080_972_, v_pos_973_);
lean_dec(v_pos_973_);
lean_dec(v_p_u2080_972_);
lean_dec_ref(v_s_971_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_975_, lean_object* v_pos_976_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = lean_nat_add(v_p_u2080_975_, v_pos_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_978_, lean_object* v_pos_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_String_Slice_Pos_ofReplaceStart___redArg(v_p_u2080_978_, v_pos_979_);
lean_dec(v_pos_979_);
lean_dec(v_p_u2080_978_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart(lean_object* v_s_981_, lean_object* v_p_u2080_982_, lean_object* v_pos_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = lean_nat_add(v_p_u2080_982_, v_pos_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___boxed(lean_object* v_s_985_, lean_object* v_p_u2080_986_, lean_object* v_pos_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_String_Slice_Pos_ofReplaceStart(v_s_985_, v_p_u2080_986_, v_pos_987_);
lean_dec(v_pos_987_);
lean_dec(v_p_u2080_986_);
lean_dec_ref(v_s_985_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg(lean_object* v_p_u2080_989_, lean_object* v_pos_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = lean_nat_sub(v_pos_990_, v_p_u2080_989_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_992_, lean_object* v_pos_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l_String_Slice_Pos_sliceFrom___redArg(v_p_u2080_992_, v_pos_993_);
lean_dec(v_pos_993_);
lean_dec(v_p_u2080_992_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom(lean_object* v_s_995_, lean_object* v_p_u2080_996_, lean_object* v_pos_997_, lean_object* v_h_998_){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = lean_nat_sub(v_pos_997_, v_p_u2080_996_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___boxed(lean_object* v_s_1000_, lean_object* v_p_u2080_1001_, lean_object* v_pos_1002_, lean_object* v_h_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_String_Slice_Pos_sliceFrom(v_s_1000_, v_p_u2080_1001_, v_pos_1002_, v_h_1003_);
lean_dec(v_pos_1002_);
lean_dec(v_p_u2080_1001_);
lean_dec_ref(v_s_1000_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_1005_, lean_object* v_pos_1006_){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = lean_nat_sub(v_pos_1006_, v_p_u2080_1005_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_1008_, lean_object* v_pos_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_String_Slice_Pos_toReplaceStart___redArg(v_p_u2080_1008_, v_pos_1009_);
lean_dec(v_pos_1009_);
lean_dec(v_p_u2080_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart(lean_object* v_s_1011_, lean_object* v_p_u2080_1012_, lean_object* v_pos_1013_, lean_object* v_h_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_nat_sub(v_pos_1013_, v_p_u2080_1012_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___boxed(lean_object* v_s_1016_, lean_object* v_p_u2080_1017_, lean_object* v_pos_1018_, lean_object* v_h_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_String_Slice_Pos_toReplaceStart(v_s_1016_, v_p_u2080_1017_, v_pos_1018_, v_h_1019_);
lean_dec(v_pos_1018_);
lean_dec(v_p_u2080_1017_);
lean_dec_ref(v_s_1016_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg(lean_object* v_pos_1021_){
_start:
{
lean_inc(v_pos_1021_);
return v_pos_1021_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l_String_Slice_Pos_ofSliceTo___redArg(v_pos_1022_);
lean_dec(v_pos_1022_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo(lean_object* v_s_1024_, lean_object* v_p_u2080_1025_, lean_object* v_pos_1026_){
_start:
{
lean_inc(v_pos_1026_);
return v_pos_1026_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___boxed(lean_object* v_s_1027_, lean_object* v_p_u2080_1028_, lean_object* v_pos_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l_String_Slice_Pos_ofSliceTo(v_s_1027_, v_p_u2080_1028_, v_pos_1029_);
lean_dec(v_pos_1029_);
lean_dec(v_p_u2080_1028_);
lean_dec_ref(v_s_1027_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg(lean_object* v_pos_1031_){
_start:
{
lean_inc(v_pos_1031_);
return v_pos_1031_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_String_Slice_Pos_ofReplaceEnd___redArg(v_pos_1032_);
lean_dec(v_pos_1032_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd(lean_object* v_s_1034_, lean_object* v_p_u2080_1035_, lean_object* v_pos_1036_){
_start:
{
lean_inc(v_pos_1036_);
return v_pos_1036_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___boxed(lean_object* v_s_1037_, lean_object* v_p_u2080_1038_, lean_object* v_pos_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_String_Slice_Pos_ofReplaceEnd(v_s_1037_, v_p_u2080_1038_, v_pos_1039_);
lean_dec(v_pos_1039_);
lean_dec(v_p_u2080_1038_);
lean_dec_ref(v_s_1037_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg(lean_object* v_pos_1041_){
_start:
{
lean_inc(v_pos_1041_);
return v_pos_1041_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg___boxed(lean_object* v_pos_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l_String_Slice_Pos_sliceTo___redArg(v_pos_1042_);
lean_dec(v_pos_1042_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo(lean_object* v_s_1044_, lean_object* v_p_u2080_1045_, lean_object* v_pos_1046_, lean_object* v_h_1047_){
_start:
{
lean_inc(v_pos_1046_);
return v_pos_1046_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___boxed(lean_object* v_s_1048_, lean_object* v_p_u2080_1049_, lean_object* v_pos_1050_, lean_object* v_h_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_String_Slice_Pos_sliceTo(v_s_1048_, v_p_u2080_1049_, v_pos_1050_, v_h_1051_);
lean_dec(v_pos_1050_);
lean_dec(v_p_u2080_1049_);
lean_dec_ref(v_s_1048_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg(lean_object* v_pos_1053_){
_start:
{
lean_inc(v_pos_1053_);
return v_pos_1053_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l_String_Slice_Pos_toReplaceEnd___redArg(v_pos_1054_);
lean_dec(v_pos_1054_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd(lean_object* v_s_1056_, lean_object* v_p_u2080_1057_, lean_object* v_pos_1058_, lean_object* v_h_1059_){
_start:
{
lean_inc(v_pos_1058_);
return v_pos_1058_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___boxed(lean_object* v_s_1060_, lean_object* v_p_u2080_1061_, lean_object* v_pos_1062_, lean_object* v_h_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_String_Slice_Pos_toReplaceEnd(v_s_1060_, v_p_u2080_1061_, v_pos_1062_, v_h_1063_);
lean_dec(v_pos_1062_);
lean_dec(v_p_u2080_1061_);
lean_dec_ref(v_s_1060_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg(lean_object* v_s_1065_, lean_object* v_off_1066_){
_start:
{
lean_object* v_str_1067_; lean_object* v_startInclusive_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; uint8_t v___x_1071_; uint8_t v___x_1072_; uint8_t v___x_1073_; uint8_t v___x_1074_; 
v_str_1067_ = lean_ctor_get(v_s_1065_, 0);
v_startInclusive_1068_ = lean_ctor_get(v_s_1065_, 1);
v___x_1069_ = lean_nat_add(v_startInclusive_1068_, v_off_1066_);
v___x_1070_ = lean_string_get_byte_fast(v_str_1067_, v___x_1069_);
v___x_1071_ = 128;
v___x_1072_ = lean_uint8_land(v___x_1070_, v___x_1071_);
v___x_1073_ = 0;
v___x_1074_ = lean_uint8_dec_eq(v___x_1072_, v___x_1073_);
if (v___x_1074_ == 0)
{
uint8_t v___x_1075_; uint8_t v___x_1076_; uint8_t v___x_1077_; uint8_t v___x_1078_; 
v___x_1075_ = 224;
v___x_1076_ = lean_uint8_land(v___x_1070_, v___x_1075_);
v___x_1077_ = 192;
v___x_1078_ = lean_uint8_dec_eq(v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
uint8_t v___x_1079_; uint8_t v___x_1080_; uint8_t v___x_1081_; 
v___x_1079_ = 240;
v___x_1080_ = lean_uint8_land(v___x_1070_, v___x_1079_);
v___x_1081_ = lean_uint8_dec_eq(v___x_1080_, v___x_1075_);
if (v___x_1081_ == 0)
{
uint8_t v___x_1082_; uint8_t v___x_1083_; uint8_t v___x_1084_; 
v___x_1082_ = 248;
v___x_1083_ = lean_uint8_land(v___x_1070_, v___x_1082_);
v___x_1084_ = lean_uint8_dec_eq(v___x_1083_, v___x_1079_);
if (v___x_1084_ == 0)
{
lean_object* v_zero_1085_; uint8_t v_isZero_1086_; lean_object* v_one_1087_; lean_object* v_n_1088_; 
v_zero_1085_ = lean_unsigned_to_nat(0u);
v_isZero_1086_ = lean_nat_dec_eq(v_off_1066_, v_zero_1085_);
v_one_1087_ = lean_unsigned_to_nat(1u);
v_n_1088_ = lean_nat_sub(v_off_1066_, v_one_1087_);
lean_dec(v_off_1066_);
v_off_1066_ = v_n_1088_;
goto _start;
}
else
{
return v_off_1066_;
}
}
else
{
return v_off_1066_;
}
}
else
{
return v_off_1066_;
}
}
else
{
return v_off_1066_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg___boxed(lean_object* v_s_1090_, lean_object* v_off_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_1090_, v_off_1091_);
lean_dec_ref(v_s_1090_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go(lean_object* v_s_1093_, lean_object* v_off_1094_, lean_object* v_h_u2081_1095_){
_start:
{
lean_object* v___x_1096_; 
v___x_1096_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_1093_, v_off_1094_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___boxed(lean_object* v_s_1097_, lean_object* v_off_1098_, lean_object* v_h_u2081_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l_String_Slice_Pos_prevAux_go(v_s_1097_, v_off_1098_, v_h_u2081_1099_);
lean_dec_ref(v_s_1097_);
return v_res_1100_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg(lean_object* v_s_1101_, lean_object* v_pos_1102_){
_start:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1103_ = lean_unsigned_to_nat(1u);
v___x_1104_ = lean_nat_sub(v_pos_1102_, v___x_1103_);
v___x_1105_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_1101_, v___x_1104_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg___boxed(lean_object* v_s_1106_, lean_object* v_pos_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_String_Slice_Pos_prevAux___redArg(v_s_1106_, v_pos_1107_);
lean_dec(v_pos_1107_);
lean_dec_ref(v_s_1106_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux(lean_object* v_s_1109_, lean_object* v_pos_1110_, lean_object* v_h_1111_){
_start:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1112_ = lean_unsigned_to_nat(1u);
v___x_1113_ = lean_nat_sub(v_pos_1110_, v___x_1112_);
v___x_1114_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_1109_, v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___boxed(lean_object* v_s_1115_, lean_object* v_pos_1116_, lean_object* v_h_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_String_Slice_Pos_prevAux(v_s_1115_, v_pos_1116_, v_h_1117_);
lean_dec(v_pos_1116_);
lean_dec_ref(v_s_1115_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___redArg(lean_object* v_off_1119_, lean_object* v_h__1_1120_, lean_object* v_h__2_1121_){
_start:
{
lean_object* v_zero_1122_; uint8_t v_isZero_1123_; 
v_zero_1122_ = lean_unsigned_to_nat(0u);
v_isZero_1123_ = lean_nat_dec_eq(v_off_1119_, v_zero_1122_);
if (v_isZero_1123_ == 1)
{
lean_object* v___x_1124_; 
lean_dec(v_h__2_1121_);
v___x_1124_ = lean_apply_3(v_h__1_1120_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1124_;
}
else
{
lean_object* v_one_1125_; lean_object* v_n_1126_; lean_object* v___x_1127_; 
lean_dec(v_h__1_1120_);
v_one_1125_ = lean_unsigned_to_nat(1u);
v_n_1126_ = lean_nat_sub(v_off_1119_, v_one_1125_);
v___x_1127_ = lean_apply_4(v_h__2_1121_, v_n_1126_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___redArg___boxed(lean_object* v_off_1128_, lean_object* v_h__1_1129_, lean_object* v_h__2_1130_){
_start:
{
lean_object* v_res_1131_; 
v_res_1131_ = l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___redArg(v_off_1128_, v_h__1_1129_, v_h__2_1130_);
lean_dec(v_off_1128_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter(lean_object* v_s_1132_, lean_object* v_motive_1133_, lean_object* v_off_1134_, lean_object* v_h_u2081_1135_, lean_object* v_hbyte_1136_, lean_object* v_this_1137_, lean_object* v_h__1_1138_, lean_object* v_h__2_1139_){
_start:
{
lean_object* v_zero_1140_; uint8_t v_isZero_1141_; 
v_zero_1140_ = lean_unsigned_to_nat(0u);
v_isZero_1141_ = lean_nat_dec_eq(v_off_1134_, v_zero_1140_);
if (v_isZero_1141_ == 1)
{
lean_object* v___x_1142_; 
lean_dec(v_h__2_1139_);
v___x_1142_ = lean_apply_3(v_h__1_1138_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1142_;
}
else
{
lean_object* v_one_1143_; lean_object* v_n_1144_; lean_object* v___x_1145_; 
lean_dec(v_h__1_1138_);
v_one_1143_ = lean_unsigned_to_nat(1u);
v_n_1144_ = lean_nat_sub(v_off_1134_, v_one_1143_);
v___x_1145_ = lean_apply_4(v_h__2_1139_, v_n_1144_, lean_box(0), lean_box(0), lean_box(0));
return v___x_1145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter___boxed(lean_object* v_s_1146_, lean_object* v_motive_1147_, lean_object* v_off_1148_, lean_object* v_h_u2081_1149_, lean_object* v_hbyte_1150_, lean_object* v_this_1151_, lean_object* v_h__1_1152_, lean_object* v_h__2_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l___private_Init_Data_String_Basic_0__String_Slice_Pos_prevAux_go_match__1_splitter(v_s_1146_, v_motive_1147_, v_off_1148_, v_h_u2081_1149_, v_hbyte_1150_, v_this_1151_, v_h__1_1152_, v_h__2_1153_);
lean_dec(v_off_1148_);
lean_dec_ref(v_s_1146_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg(lean_object* v_off_1155_){
_start:
{
lean_inc(v_off_1155_);
return v_off_1155_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg___boxed(lean_object* v_off_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_String_Slice_pos___redArg(v_off_1156_);
lean_dec(v_off_1156_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos(lean_object* v_s_1158_, lean_object* v_off_1159_, lean_object* v_h_1160_){
_start:
{
lean_inc(v_off_1159_);
return v_off_1159_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___boxed(lean_object* v_s_1161_, lean_object* v_off_1162_, lean_object* v_h_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_String_Slice_pos(v_s_1161_, v_off_1162_, v_h_1163_);
lean_dec(v_off_1162_);
lean_dec_ref(v_s_1161_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f(lean_object* v_s_1165_, lean_object* v_off_1166_){
_start:
{
uint8_t v___x_1167_; 
v___x_1167_ = l_String_Pos_Raw_isValidForSlice(v_s_1165_, v_off_1166_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; 
lean_dec(v_off_1166_);
v___x_1168_ = lean_box(0);
return v___x_1168_;
}
else
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1169_, 0, v_off_1166_);
return v___x_1169_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f___boxed(lean_object* v_s_1170_, lean_object* v_off_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_String_Slice_pos_x3f(v_s_1170_, v_off_1171_);
lean_dec_ref(v_s_1170_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___redArg(lean_object* v_msg_1173_){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_unsigned_to_nat(0u);
v___x_1175_ = lean_panic_fn_borrowed(v___x_1174_, v_msg_1173_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0(lean_object* v_s_1176_, lean_object* v_msg_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v_msg_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___boxed(lean_object* v_s_1179_, lean_object* v_msg_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l_panic___at___00String_Slice_pos_x21_spec__0(v_s_1179_, v_msg_1180_);
lean_dec_ref(v_s_1179_);
return v_res_1181_;
}
}
static lean_object* _init_l_String_Slice_pos_x21___closed__2(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1184_ = ((lean_object*)(l_String_Slice_pos_x21___closed__1));
v___x_1185_ = lean_unsigned_to_nat(4u);
v___x_1186_ = lean_unsigned_to_nat(1602u);
v___x_1187_ = ((lean_object*)(l_String_Slice_pos_x21___closed__0));
v___x_1188_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1189_ = l_mkPanicMessageWithDecl(v___x_1188_, v___x_1187_, v___x_1186_, v___x_1185_, v___x_1184_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21(lean_object* v_s_1190_, lean_object* v_off_1191_){
_start:
{
uint8_t v___x_1192_; 
v___x_1192_ = l_String_Pos_Raw_isValidForSlice(v_s_1190_, v_off_1191_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_obj_once(&l_String_Slice_pos_x21___closed__2, &l_String_Slice_pos_x21___closed__2_once, _init_l_String_Slice_pos_x21___closed__2);
v___x_1194_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1193_);
return v___x_1194_;
}
else
{
lean_inc(v_off_1191_);
return v_off_1191_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21___boxed(lean_object* v_s_1195_, lean_object* v_off_1196_){
_start:
{
lean_object* v_res_1197_; 
v_res_1197_ = l_String_Slice_pos_x21(v_s_1195_, v_off_1196_);
lean_dec(v_off_1196_);
lean_dec_ref(v_s_1195_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next___boxed(lean_object* v_s_1201_, lean_object* v_pos_1202_, lean_object* v_h_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = lean_string_utf8_next_fast(v_s_1201_, v_pos_1202_);
lean_dec(v_pos_1202_);
lean_dec_ref(v_s_1201_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg(lean_object* v_off_1205_){
_start:
{
lean_inc(v_off_1205_);
return v_off_1205_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg___boxed(lean_object* v_off_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l_String_pos___redArg(v_off_1206_);
lean_dec(v_off_1206_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_String_pos(lean_object* v_s_1208_, lean_object* v_off_1209_, lean_object* v_h_1210_){
_start:
{
lean_inc(v_off_1209_);
return v_off_1209_;
}
}
LEAN_EXPORT lean_object* l_String_pos___boxed(lean_object* v_s_1211_, lean_object* v_off_1212_, lean_object* v_h_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_String_pos(v_s_1211_, v_off_1212_, v_h_1213_);
lean_dec(v_off_1212_);
lean_dec_ref(v_s_1211_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x3f(lean_object* v_s_1215_, lean_object* v_off_1216_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1217_ = lean_unsigned_to_nat(0u);
v___x_1218_ = lean_string_utf8_byte_size(v_s_1215_);
v___x_1219_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1219_, 0, v_s_1215_);
lean_ctor_set(v___x_1219_, 1, v___x_1217_);
lean_ctor_set(v___x_1219_, 2, v___x_1218_);
v___x_1220_ = l_String_Slice_pos_x3f(v___x_1219_, v_off_1216_);
lean_dec_ref_known(v___x_1219_, 3);
if (lean_obj_tag(v___x_1220_) == 0)
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_box(0);
return v___x_1221_;
}
else
{
lean_object* v_val_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1229_; 
v_val_1222_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1224_ = v___x_1220_;
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_val_1222_);
lean_dec(v___x_1220_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1227_; 
if (v_isShared_1225_ == 0)
{
v___x_1227_ = v___x_1224_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_val_1222_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_pos_x21(lean_object* v_s_1230_, lean_object* v_off_1231_){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1232_ = lean_unsigned_to_nat(0u);
v___x_1233_ = lean_string_utf8_byte_size(v_s_1230_);
v___x_1234_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1234_, 0, v_s_1230_);
lean_ctor_set(v___x_1234_, 1, v___x_1232_);
lean_ctor_set(v___x_1234_, 2, v___x_1233_);
v___x_1235_ = l_String_Slice_pos_x21(v___x_1234_, v_off_1231_);
lean_dec_ref_known(v___x_1234_, 3);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x21___boxed(lean_object* v_s_1236_, lean_object* v_off_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l_String_pos_x21(v_s_1236_, v_off_1237_);
lean_dec(v_off_1237_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg(lean_object* v_pos_1239_){
_start:
{
lean_inc(v_pos_1239_);
return v_pos_1239_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg___boxed(lean_object* v_pos_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_String_Slice_Pos_cast___redArg(v_pos_1240_);
lean_dec(v_pos_1240_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast(lean_object* v_s_1242_, lean_object* v_t_1243_, lean_object* v_pos_1244_, lean_object* v_h_1245_){
_start:
{
lean_inc(v_pos_1244_);
return v_pos_1244_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___boxed(lean_object* v_s_1246_, lean_object* v_t_1247_, lean_object* v_pos_1248_, lean_object* v_h_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_String_Slice_Pos_cast(v_s_1246_, v_t_1247_, v_pos_1248_, v_h_1249_);
lean_dec(v_pos_1248_);
lean_dec_ref(v_t_1247_);
lean_dec_ref(v_s_1246_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg(lean_object* v_pos_1251_){
_start:
{
lean_inc(v_pos_1251_);
return v_pos_1251_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg___boxed(lean_object* v_pos_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_String_Pos_cast___redArg(v_pos_1252_);
lean_dec(v_pos_1252_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast(lean_object* v_s_1254_, lean_object* v_t_1255_, lean_object* v_pos_1256_, lean_object* v_h_1257_){
_start:
{
lean_inc(v_pos_1256_);
return v_pos_1256_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___boxed(lean_object* v_s_1258_, lean_object* v_t_1259_, lean_object* v_pos_1260_, lean_object* v_h_1261_){
_start:
{
lean_object* v_res_1262_; 
v_res_1262_ = l_String_Pos_cast(v_s_1258_, v_t_1259_, v_pos_1260_, v_h_1261_);
lean_dec(v_pos_1260_);
lean_dec_ref(v_t_1259_);
lean_dec_ref(v_s_1258_);
return v_res_1262_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_Raw_utf8GetAux(lean_object* v_x_1263_, lean_object* v_x_1264_, lean_object* v_x_1265_){
_start:
{
if (lean_obj_tag(v_x_1263_) == 0)
{
uint32_t v___x_1266_; 
lean_dec(v_x_1264_);
v___x_1266_ = 65;
return v___x_1266_;
}
else
{
lean_object* v_head_1267_; lean_object* v_tail_1268_; lean_object* v___y_1270_; uint8_t v_decide_1273_; 
v_head_1267_ = lean_ctor_get(v_x_1263_, 0);
v_tail_1268_ = lean_ctor_get(v_x_1263_, 1);
v_decide_1273_ = lean_nat_dec_eq(v_x_1264_, v_x_1265_);
if (v_decide_1273_ == 0)
{
uint32_t v___x_1274_; uint32_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1274_ = 127;
v___x_1275_ = lean_unbox_uint32(v_head_1267_);
v___x_1276_ = lean_uint32_dec_le(v___x_1275_, v___x_1274_);
if (v___x_1276_ == 0)
{
uint32_t v___x_1277_; uint32_t v___x_1278_; uint8_t v___x_1279_; 
v___x_1277_ = 2047;
v___x_1278_ = lean_unbox_uint32(v_head_1267_);
v___x_1279_ = lean_uint32_dec_le(v___x_1278_, v___x_1277_);
if (v___x_1279_ == 0)
{
uint32_t v___x_1280_; uint32_t v___x_1281_; uint8_t v___x_1282_; 
v___x_1280_ = 65535;
v___x_1281_ = lean_unbox_uint32(v_head_1267_);
v___x_1282_ = lean_uint32_dec_le(v___x_1281_, v___x_1280_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
v___x_1283_ = lean_unsigned_to_nat(4u);
v___y_1270_ = v___x_1283_;
goto v___jp_1269_;
}
else
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_unsigned_to_nat(3u);
v___y_1270_ = v___x_1284_;
goto v___jp_1269_;
}
}
else
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_unsigned_to_nat(2u);
v___y_1270_ = v___x_1285_;
goto v___jp_1269_;
}
}
else
{
lean_object* v___x_1286_; 
v___x_1286_ = lean_unsigned_to_nat(1u);
v___y_1270_ = v___x_1286_;
goto v___jp_1269_;
}
}
else
{
uint32_t v___x_1287_; 
lean_dec(v_x_1264_);
v___x_1287_ = lean_unbox_uint32(v_head_1267_);
return v___x_1287_;
}
v___jp_1269_:
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_nat_add(v_x_1264_, v___y_1270_);
lean_dec(v_x_1264_);
v_x_1263_ = v_tail_1268_;
v_x_1264_ = v___x_1271_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux___boxed(lean_object* v_x_1288_, lean_object* v_x_1289_, lean_object* v_x_1290_){
_start:
{
uint32_t v_res_1291_; lean_object* v_r_1292_; 
v_res_1291_ = l_String_Pos_Raw_utf8GetAux(v_x_1288_, v_x_1289_, v_x_1290_);
lean_dec(v_x_1290_);
lean_dec(v_x_1288_);
v_r_1292_ = lean_box_uint32(v_res_1291_);
return v_r_1292_;
}
}
LEAN_EXPORT uint32_t l_String_utf8GetAux(lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
uint32_t v___x_1296_; 
v___x_1296_ = l_String_Pos_Raw_utf8GetAux(v_a_1293_, v_a_1294_, v_a_1295_);
return v___x_1296_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux___boxed(lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
uint32_t v_res_1300_; lean_object* v_r_1301_; 
v_res_1300_ = l_String_utf8GetAux(v_a_1297_, v_a_1298_, v_a_1299_);
lean_dec(v_a_1299_);
lean_dec(v_a_1297_);
v_r_1301_ = lean_box_uint32(v_res_1300_);
return v_r_1301_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get___boxed(lean_object* v_s_1304_, lean_object* v_p_1305_){
_start:
{
uint32_t v_res_1306_; lean_object* v_r_1307_; 
v_res_1306_ = lean_string_utf8_get(v_s_1304_, v_p_1305_);
lean_dec(v_p_1305_);
lean_dec_ref(v_s_1304_);
v_r_1307_ = lean_box_uint32(v_res_1306_);
return v_r_1307_;
}
}
LEAN_EXPORT lean_object* l_String_get___boxed(lean_object* v_s_1310_, lean_object* v_p_1311_){
_start:
{
uint32_t v_res_1312_; lean_object* v_r_1313_; 
v_res_1312_ = lean_string_utf8_get(v_s_1310_, v_p_1311_);
lean_dec(v_p_1311_);
lean_dec_ref(v_s_1310_);
v_r_1313_ = lean_box_uint32(v_res_1312_);
return v_r_1313_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f(lean_object* v_x_1314_, lean_object* v_x_1315_, lean_object* v_x_1316_){
_start:
{
if (lean_obj_tag(v_x_1314_) == 0)
{
lean_object* v___x_1317_; 
lean_dec(v_x_1315_);
v___x_1317_ = lean_box(0);
return v___x_1317_;
}
else
{
lean_object* v_head_1318_; lean_object* v_tail_1319_; lean_object* v___y_1321_; uint8_t v_decide_1324_; 
v_head_1318_ = lean_ctor_get(v_x_1314_, 0);
v_tail_1319_ = lean_ctor_get(v_x_1314_, 1);
v_decide_1324_ = lean_nat_dec_eq(v_x_1315_, v_x_1316_);
if (v_decide_1324_ == 0)
{
uint32_t v___x_1325_; uint32_t v___x_1326_; uint8_t v___x_1327_; 
v___x_1325_ = 127;
v___x_1326_ = lean_unbox_uint32(v_head_1318_);
v___x_1327_ = lean_uint32_dec_le(v___x_1326_, v___x_1325_);
if (v___x_1327_ == 0)
{
uint32_t v___x_1328_; uint32_t v___x_1329_; uint8_t v___x_1330_; 
v___x_1328_ = 2047;
v___x_1329_ = lean_unbox_uint32(v_head_1318_);
v___x_1330_ = lean_uint32_dec_le(v___x_1329_, v___x_1328_);
if (v___x_1330_ == 0)
{
uint32_t v___x_1331_; uint32_t v___x_1332_; uint8_t v___x_1333_; 
v___x_1331_ = 65535;
v___x_1332_ = lean_unbox_uint32(v_head_1318_);
v___x_1333_ = lean_uint32_dec_le(v___x_1332_, v___x_1331_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_unsigned_to_nat(4u);
v___y_1321_ = v___x_1334_;
goto v___jp_1320_;
}
else
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_unsigned_to_nat(3u);
v___y_1321_ = v___x_1335_;
goto v___jp_1320_;
}
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_unsigned_to_nat(2u);
v___y_1321_ = v___x_1336_;
goto v___jp_1320_;
}
}
else
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_unsigned_to_nat(1u);
v___y_1321_ = v___x_1337_;
goto v___jp_1320_;
}
}
else
{
lean_object* v___x_1338_; 
lean_dec(v_x_1315_);
lean_inc(v_head_1318_);
v___x_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1338_, 0, v_head_1318_);
return v___x_1338_;
}
v___jp_1320_:
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_nat_add(v_x_1315_, v___y_1321_);
lean_dec(v_x_1315_);
v_x_1314_ = v_tail_1319_;
v_x_1315_ = v___x_1322_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f___boxed(lean_object* v_x_1339_, lean_object* v_x_1340_, lean_object* v_x_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_String_Pos_Raw_utf8GetAux_x3f(v_x_1339_, v_x_1340_, v_x_1341_);
lean_dec(v_x_1341_);
lean_dec(v_x_1339_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f(lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_String_Pos_Raw_utf8GetAux_x3f(v_a_1343_, v_a_1344_, v_a_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f___boxed(lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l_String_utf8GetAux_x3f(v_a_1347_, v_a_1348_, v_a_1349_);
lean_dec(v_a_1349_);
lean_dec(v_a_1347_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1353_, lean_object* v_a_00___x40___internal___hyg_1354_){
_start:
{
lean_object* v_res_1355_; 
v_res_1355_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1353_, v_a_00___x40___internal___hyg_1354_);
lean_dec(v_a_00___x40___internal___hyg_1354_);
lean_dec_ref(v_a_00___x40___internal___hyg_1353_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l_String_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1358_, lean_object* v_a_00___x40___internal___hyg_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1358_, v_a_00___x40___internal___hyg_1359_);
lean_dec(v_a_00___x40___internal___hyg_1359_);
lean_dec_ref(v_a_00___x40___internal___hyg_1358_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x21___boxed(lean_object* v_s_1363_, lean_object* v_p_1364_){
_start:
{
uint32_t v_res_1365_; lean_object* v_r_1366_; 
v_res_1365_ = lean_string_utf8_get_bang(v_s_1363_, v_p_1364_);
lean_dec(v_p_1364_);
lean_dec_ref(v_s_1363_);
v_r_1366_ = lean_box_uint32(v_res_1365_);
return v_r_1366_;
}
}
LEAN_EXPORT lean_object* l_String_get_x21___boxed(lean_object* v_s_1369_, lean_object* v_p_1370_){
_start:
{
uint32_t v_res_1371_; lean_object* v_r_1372_; 
v_res_1371_ = lean_string_utf8_get_bang(v_s_1369_, v_p_1370_);
lean_dec(v_p_1370_);
lean_dec_ref(v_s_1369_);
v_r_1372_ = lean_box_uint32(v_res_1371_);
return v_r_1372_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux(uint32_t v_c_x27_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_, lean_object* v_x_1376_){
_start:
{
if (lean_obj_tag(v_x_1374_) == 0)
{
return v_x_1374_;
}
else
{
lean_object* v_head_1377_; lean_object* v_tail_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1405_; 
v_head_1377_ = lean_ctor_get(v_x_1374_, 0);
v_tail_1378_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1380_ = v_x_1374_;
v_isShared_1381_ = v_isSharedCheck_1405_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_tail_1378_);
lean_inc(v_head_1377_);
lean_dec(v_x_1374_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1405_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___y_1383_; uint8_t v_decide_1389_; 
v_decide_1389_ = lean_nat_dec_eq(v_x_1375_, v_x_1376_);
if (v_decide_1389_ == 0)
{
uint32_t v___x_1390_; uint32_t v___x_1391_; uint8_t v___x_1392_; 
v___x_1390_ = 127;
v___x_1391_ = lean_unbox_uint32(v_head_1377_);
v___x_1392_ = lean_uint32_dec_le(v___x_1391_, v___x_1390_);
if (v___x_1392_ == 0)
{
uint32_t v___x_1393_; uint32_t v___x_1394_; uint8_t v___x_1395_; 
v___x_1393_ = 2047;
v___x_1394_ = lean_unbox_uint32(v_head_1377_);
v___x_1395_ = lean_uint32_dec_le(v___x_1394_, v___x_1393_);
if (v___x_1395_ == 0)
{
uint32_t v___x_1396_; uint32_t v___x_1397_; uint8_t v___x_1398_; 
v___x_1396_ = 65535;
v___x_1397_ = lean_unbox_uint32(v_head_1377_);
v___x_1398_ = lean_uint32_dec_le(v___x_1397_, v___x_1396_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_unsigned_to_nat(4u);
v___y_1383_ = v___x_1399_;
goto v___jp_1382_;
}
else
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_unsigned_to_nat(3u);
v___y_1383_ = v___x_1400_;
goto v___jp_1382_;
}
}
else
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_unsigned_to_nat(2u);
v___y_1383_ = v___x_1401_;
goto v___jp_1382_;
}
}
else
{
lean_object* v___x_1402_; 
v___x_1402_ = lean_unsigned_to_nat(1u);
v___y_1383_ = v___x_1402_;
goto v___jp_1382_;
}
}
else
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
lean_del_object(v___x_1380_);
lean_dec(v_head_1377_);
v___x_1403_ = lean_box_uint32(v_c_x27_1373_);
v___x_1404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
lean_ctor_set(v___x_1404_, 1, v_tail_1378_);
return v___x_1404_;
}
v___jp_1382_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1387_; 
v___x_1384_ = lean_nat_add(v_x_1375_, v___y_1383_);
v___x_1385_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1373_, v_tail_1378_, v___x_1384_, v_x_1376_);
lean_dec(v___x_1384_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1385_);
v___x_1387_ = v___x_1380_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v_head_1377_);
lean_ctor_set(v_reuseFailAlloc_1388_, 1, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux___boxed(lean_object* v_c_x27_1406_, lean_object* v_x_1407_, lean_object* v_x_1408_, lean_object* v_x_1409_){
_start:
{
uint32_t v_c_x27_boxed_1410_; lean_object* v_res_1411_; 
v_c_x27_boxed_1410_ = lean_unbox_uint32(v_c_x27_1406_);
lean_dec(v_c_x27_1406_);
v_res_1411_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_boxed_1410_, v_x_1407_, v_x_1408_, v_x_1409_);
lean_dec(v_x_1409_);
lean_dec(v_x_1408_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux(uint32_t v_c_x27_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1412_, v_a_1413_, v_a_1414_, v_a_1415_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux___boxed(lean_object* v_c_x27_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
uint32_t v_c_x27_boxed_1421_; lean_object* v_res_1422_; 
v_c_x27_boxed_1421_ = lean_unbox_uint32(v_c_x27_1417_);
lean_dec(v_c_x27_1417_);
v_res_1422_ = l_String_utf8SetAux(v_c_x27_boxed_1421_, v_a_1418_, v_a_1419_, v_a_1420_);
lean_dec(v_a_1420_);
lean_dec(v_a_1419_);
return v_res_1422_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg(lean_object* v_s_1423_, lean_object* v_pos_1424_){
_start:
{
lean_object* v_str_1425_; lean_object* v_startInclusive_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v_str_1425_ = lean_ctor_get(v_s_1423_, 0);
v_startInclusive_1426_ = lean_ctor_get(v_s_1423_, 1);
v___x_1427_ = lean_nat_add(v_startInclusive_1426_, v_pos_1424_);
v___x_1428_ = lean_string_utf8_next_fast(v_str_1425_, v___x_1427_);
lean_dec(v___x_1427_);
v___x_1429_ = lean_nat_sub(v___x_1428_, v_startInclusive_1426_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg___boxed(lean_object* v_s_1430_, lean_object* v_pos_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_String_Slice_Pos_nextFast___redArg(v_s_1430_, v_pos_1431_);
lean_dec(v_pos_1431_);
lean_dec_ref(v_s_1430_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast(lean_object* v_s_1433_, lean_object* v_pos_1434_, lean_object* v_h_1435_){
_start:
{
lean_object* v_str_1436_; lean_object* v_startInclusive_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v_str_1436_ = lean_ctor_get(v_s_1433_, 0);
v_startInclusive_1437_ = lean_ctor_get(v_s_1433_, 1);
v___x_1438_ = lean_nat_add(v_startInclusive_1437_, v_pos_1434_);
v___x_1439_ = lean_string_utf8_next_fast(v_str_1436_, v___x_1438_);
lean_dec(v___x_1438_);
v___x_1440_ = lean_nat_sub(v___x_1439_, v_startInclusive_1437_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___boxed(lean_object* v_s_1441_, lean_object* v_pos_1442_, lean_object* v_h_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_String_Slice_Pos_nextFast(v_s_1441_, v_pos_1442_, v_h_1443_);
lean_dec(v_pos_1442_);
lean_dec_ref(v_s_1441_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f(lean_object* v_s_1445_, lean_object* v_pos_1446_){
_start:
{
lean_object* v_str_1447_; lean_object* v_startInclusive_1448_; lean_object* v_endExclusive_1449_; lean_object* v___x_1450_; uint8_t v_decide_1451_; 
v_str_1447_ = lean_ctor_get(v_s_1445_, 0);
v_startInclusive_1448_ = lean_ctor_get(v_s_1445_, 1);
v_endExclusive_1449_ = lean_ctor_get(v_s_1445_, 2);
v___x_1450_ = lean_nat_sub(v_endExclusive_1449_, v_startInclusive_1448_);
v_decide_1451_ = lean_nat_dec_eq(v_pos_1446_, v___x_1450_);
lean_dec(v___x_1450_);
if (v_decide_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1452_ = lean_nat_add(v_startInclusive_1448_, v_pos_1446_);
v___x_1453_ = lean_string_utf8_next_fast(v_str_1447_, v___x_1452_);
lean_dec(v___x_1452_);
v___x_1454_ = lean_nat_sub(v___x_1453_, v_startInclusive_1448_);
v___x_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
return v___x_1455_;
}
else
{
lean_object* v___x_1456_; 
v___x_1456_ = lean_box(0);
return v___x_1456_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f___boxed(lean_object* v_s_1457_, lean_object* v_pos_1458_){
_start:
{
lean_object* v_res_1459_; 
v_res_1459_ = l_String_Slice_Pos_next_x3f(v_s_1457_, v_pos_1458_);
lean_dec(v_pos_1458_);
lean_dec_ref(v_s_1457_);
return v_res_1459_;
}
}
static lean_object* _init_l_String_Slice_Pos_next_x21___closed__2(void){
_start:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1462_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__1));
v___x_1463_ = lean_unsigned_to_nat(29u);
v___x_1464_ = lean_unsigned_to_nat(2077u);
v___x_1465_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__0));
v___x_1466_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1467_ = l_mkPanicMessageWithDecl(v___x_1466_, v___x_1465_, v___x_1464_, v___x_1463_, v___x_1462_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21(lean_object* v_s_1468_, lean_object* v_pos_1469_){
_start:
{
lean_object* v_str_1470_; lean_object* v_startInclusive_1471_; lean_object* v_endExclusive_1472_; lean_object* v___x_1473_; uint8_t v_decide_1474_; 
v_str_1470_ = lean_ctor_get(v_s_1468_, 0);
v_startInclusive_1471_ = lean_ctor_get(v_s_1468_, 1);
v_endExclusive_1472_ = lean_ctor_get(v_s_1468_, 2);
v___x_1473_ = lean_nat_sub(v_endExclusive_1472_, v_startInclusive_1471_);
v_decide_1474_ = lean_nat_dec_eq(v_pos_1469_, v___x_1473_);
lean_dec(v___x_1473_);
if (v_decide_1474_ == 0)
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1475_ = lean_nat_add(v_startInclusive_1471_, v_pos_1469_);
v___x_1476_ = lean_string_utf8_next_fast(v_str_1470_, v___x_1475_);
lean_dec(v___x_1475_);
v___x_1477_ = lean_nat_sub(v___x_1476_, v_startInclusive_1471_);
return v___x_1477_;
}
else
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_obj_once(&l_String_Slice_Pos_next_x21___closed__2, &l_String_Slice_Pos_next_x21___closed__2_once, _init_l_String_Slice_Pos_next_x21___closed__2);
v___x_1479_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1478_);
return v___x_1479_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21___boxed(lean_object* v_s_1480_, lean_object* v_pos_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_String_Slice_Pos_next_x21(v_s_1480_, v_pos_1481_);
lean_dec(v_pos_1481_);
lean_dec_ref(v_s_1480_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f(lean_object* v_s_1483_, lean_object* v_pos_1484_){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___x_1485_ = lean_unsigned_to_nat(0u);
v___x_1486_ = lean_string_utf8_byte_size(v_s_1483_);
v___x_1487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1487_, 0, v_s_1483_);
lean_ctor_set(v___x_1487_, 1, v___x_1485_);
lean_ctor_set(v___x_1487_, 2, v___x_1486_);
v___x_1488_ = l_String_Slice_Pos_next_x3f(v___x_1487_, v_pos_1484_);
lean_dec_ref_known(v___x_1487_, 3);
if (lean_obj_tag(v___x_1488_) == 0)
{
lean_object* v___x_1489_; 
v___x_1489_ = lean_box(0);
return v___x_1489_;
}
else
{
lean_object* v_val_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
v_val_1490_ = lean_ctor_get(v___x_1488_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1488_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1488_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_val_1490_);
lean_dec(v___x_1488_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_val_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f___boxed(lean_object* v_s_1498_, lean_object* v_pos_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_String_Pos_next_x3f(v_s_1498_, v_pos_1499_);
lean_dec(v_pos_1499_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21(lean_object* v_s_1501_, lean_object* v_pos_1502_){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1503_ = lean_unsigned_to_nat(0u);
v___x_1504_ = lean_string_utf8_byte_size(v_s_1501_);
v___x_1505_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1505_, 0, v_s_1501_);
lean_ctor_set(v___x_1505_, 1, v___x_1503_);
lean_ctor_set(v___x_1505_, 2, v___x_1504_);
v___x_1506_ = l_String_Slice_Pos_next_x21(v___x_1505_, v_pos_1502_);
lean_dec_ref_known(v___x_1505_, 3);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21___boxed(lean_object* v_s_1507_, lean_object* v_pos_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_String_Pos_next_x21(v_s_1507_, v_pos_1508_);
lean_dec(v_pos_1508_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_String_sliceTo(lean_object* v_s_1510_, lean_object* v_p_1511_){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1512_ = lean_unsigned_to_nat(0u);
v___x_1513_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1513_, 0, v_s_1510_);
lean_ctor_set(v___x_1513_, 1, v___x_1512_);
lean_ctor_set(v___x_1513_, 2, v_p_1511_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_String_replaceEnd(lean_object* v_s_1514_, lean_object* v_p_1515_){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1516_ = lean_unsigned_to_nat(0u);
v___x_1517_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1517_, 0, v_s_1514_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
lean_ctor_set(v___x_1517_, 2, v_p_1515_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_String_sliceFrom(lean_object* v_s_1518_, lean_object* v_p_1519_){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = lean_string_utf8_byte_size(v_s_1518_);
v___x_1521_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1521_, 0, v_s_1518_);
lean_ctor_set(v___x_1521_, 1, v_p_1519_);
lean_ctor_set(v___x_1521_, 2, v___x_1520_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStart(lean_object* v_s_1522_, lean_object* v_p_1523_){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_string_utf8_byte_size(v_s_1522_);
v___x_1525_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1525_, 0, v_s_1522_);
lean_ctor_set(v___x_1525_, 1, v_p_1523_);
lean_ctor_set(v___x_1525_, 2, v___x_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_String_slice___redArg(lean_object* v_s_1526_, lean_object* v_startInclusive_1527_, lean_object* v_endExclusive_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1529_, 0, v_s_1526_);
lean_ctor_set(v___x_1529_, 1, v_startInclusive_1527_);
lean_ctor_set(v___x_1529_, 2, v_endExclusive_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_String_slice(lean_object* v_s_1530_, lean_object* v_startInclusive_1531_, lean_object* v_endExclusive_1532_, lean_object* v_h_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1534_, 0, v_s_1530_);
lean_ctor_set(v___x_1534_, 1, v_startInclusive_1531_);
lean_ctor_set(v___x_1534_, 2, v_endExclusive_1532_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x3f(lean_object* v_s_1535_, lean_object* v_startInclusive_1536_, lean_object* v_endExclusive_1537_){
_start:
{
uint8_t v___x_1538_; 
v___x_1538_ = lean_nat_dec_le(v_startInclusive_1536_, v_endExclusive_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; 
lean_dec(v_endExclusive_1537_);
lean_dec(v_startInclusive_1536_);
lean_dec_ref(v_s_1535_);
v___x_1539_ = lean_box(0);
return v___x_1539_;
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; 
v___x_1540_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1540_, 0, v_s_1535_);
lean_ctor_set(v___x_1540_, 1, v_startInclusive_1536_);
lean_ctor_set(v___x_1540_, 2, v_endExclusive_1537_);
v___x_1541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1540_);
return v___x_1541_;
}
}
}
LEAN_EXPORT lean_object* l_String_slice_x21(lean_object* v_s_1542_, lean_object* v_p_u2081_1543_, lean_object* v_p_u2082_1544_){
_start:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
v___x_1545_ = lean_unsigned_to_nat(0u);
v___x_1546_ = lean_string_utf8_byte_size(v_s_1542_);
v___x_1547_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1547_, 0, v_s_1542_);
lean_ctor_set(v___x_1547_, 1, v___x_1545_);
lean_ctor_set(v___x_1547_, 2, v___x_1546_);
v___x_1548_ = l_String_Slice_slice_x21(v___x_1547_, v_p_u2081_1543_, v_p_u2082_1544_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x21___boxed(lean_object* v_s_1549_, lean_object* v_p_u2081_1550_, lean_object* v_p_u2082_1551_){
_start:
{
lean_object* v_res_1552_; 
v_res_1552_ = l_String_slice_x21(v_s_1549_, v_p_u2081_1550_, v_p_u2082_1551_);
lean_dec(v_p_u2082_1551_);
lean_dec(v_p_u2081_1550_);
return v_res_1552_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21(lean_object* v_s_1553_, lean_object* v_p_u2081_1554_, lean_object* v_p_u2082_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_String_slice_x21(v_s_1553_, v_p_u2081_1554_, v_p_u2082_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21___boxed(lean_object* v_s_1557_, lean_object* v_p_u2081_1558_, lean_object* v_p_u2082_1559_){
_start:
{
lean_object* v_res_1560_; 
v_res_1560_ = l_String_replaceStartEnd_x21(v_s_1557_, v_p_u2081_1558_, v_p_u2082_1559_);
lean_dec(v_p_u2082_1559_);
lean_dec(v_p_u2081_1558_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_1561_, lean_object* v_pos_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = lean_nat_add(v_p_u2080_1561_, v_pos_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_1564_, lean_object* v_pos_1565_){
_start:
{
lean_object* v_res_1566_; 
v_res_1566_ = l_String_Pos_ofSliceFrom___redArg(v_p_u2080_1564_, v_pos_1565_);
lean_dec(v_pos_1565_);
lean_dec(v_p_u2080_1564_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom(lean_object* v_s_1567_, lean_object* v_p_u2080_1568_, lean_object* v_pos_1569_){
_start:
{
lean_object* v___x_1570_; 
v___x_1570_ = lean_nat_add(v_p_u2080_1568_, v_pos_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___boxed(lean_object* v_s_1571_, lean_object* v_p_u2080_1572_, lean_object* v_pos_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l_String_Pos_ofSliceFrom(v_s_1571_, v_p_u2080_1572_, v_pos_1573_);
lean_dec(v_pos_1573_);
lean_dec(v_p_u2080_1572_);
lean_dec_ref(v_s_1571_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_1575_, lean_object* v_pos_1576_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_nat_add(v_p_u2080_1575_, v_pos_1576_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_1578_, lean_object* v_pos_1579_){
_start:
{
lean_object* v_res_1580_; 
v_res_1580_ = l_String_Pos_ofReplaceStart___redArg(v_p_u2080_1578_, v_pos_1579_);
lean_dec(v_pos_1579_);
lean_dec(v_p_u2080_1578_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart(lean_object* v_s_1581_, lean_object* v_p_u2080_1582_, lean_object* v_pos_1583_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_nat_add(v_p_u2080_1582_, v_pos_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___boxed(lean_object* v_s_1585_, lean_object* v_p_u2080_1586_, lean_object* v_pos_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l_String_Pos_ofReplaceStart(v_s_1585_, v_p_u2080_1586_, v_pos_1587_);
lean_dec(v_pos_1587_);
lean_dec(v_p_u2080_1586_);
lean_dec_ref(v_s_1585_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg(lean_object* v_p_u2080_1589_, lean_object* v_pos_1590_){
_start:
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_nat_sub(v_pos_1590_, v_p_u2080_1589_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_1592_, lean_object* v_pos_1593_){
_start:
{
lean_object* v_res_1594_; 
v_res_1594_ = l_String_Pos_sliceFrom___redArg(v_p_u2080_1592_, v_pos_1593_);
lean_dec(v_pos_1593_);
lean_dec(v_p_u2080_1592_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom(lean_object* v_s_1595_, lean_object* v_p_u2080_1596_, lean_object* v_pos_1597_, lean_object* v_h_1598_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_nat_sub(v_pos_1597_, v_p_u2080_1596_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___boxed(lean_object* v_s_1600_, lean_object* v_p_u2080_1601_, lean_object* v_pos_1602_, lean_object* v_h_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l_String_Pos_sliceFrom(v_s_1600_, v_p_u2080_1601_, v_pos_1602_, v_h_1603_);
lean_dec(v_pos_1602_);
lean_dec(v_p_u2080_1601_);
lean_dec_ref(v_s_1600_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_1605_, lean_object* v_pos_1606_){
_start:
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_nat_sub(v_pos_1606_, v_p_u2080_1605_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_1608_, lean_object* v_pos_1609_){
_start:
{
lean_object* v_res_1610_; 
v_res_1610_ = l_String_Pos_toReplaceStart___redArg(v_p_u2080_1608_, v_pos_1609_);
lean_dec(v_pos_1609_);
lean_dec(v_p_u2080_1608_);
return v_res_1610_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart(lean_object* v_s_1611_, lean_object* v_p_u2080_1612_, lean_object* v_pos_1613_, lean_object* v_h_1614_){
_start:
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_nat_sub(v_pos_1613_, v_p_u2080_1612_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___boxed(lean_object* v_s_1616_, lean_object* v_p_u2080_1617_, lean_object* v_pos_1618_, lean_object* v_h_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l_String_Pos_toReplaceStart(v_s_1616_, v_p_u2080_1617_, v_pos_1618_, v_h_1619_);
lean_dec(v_pos_1618_);
lean_dec(v_p_u2080_1617_);
lean_dec_ref(v_s_1616_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg(lean_object* v_pos_1621_){
_start:
{
lean_inc(v_pos_1621_);
return v_pos_1621_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_String_Pos_ofSliceTo___redArg(v_pos_1622_);
lean_dec(v_pos_1622_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo(lean_object* v_s_1624_, lean_object* v_p_u2080_1625_, lean_object* v_pos_1626_){
_start:
{
lean_inc(v_pos_1626_);
return v_pos_1626_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___boxed(lean_object* v_s_1627_, lean_object* v_p_u2080_1628_, lean_object* v_pos_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l_String_Pos_ofSliceTo(v_s_1627_, v_p_u2080_1628_, v_pos_1629_);
lean_dec(v_pos_1629_);
lean_dec(v_p_u2080_1628_);
lean_dec_ref(v_s_1627_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg(lean_object* v_pos_1631_){
_start:
{
lean_inc(v_pos_1631_);
return v_pos_1631_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_String_Pos_ofReplaceEnd___redArg(v_pos_1632_);
lean_dec(v_pos_1632_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd(lean_object* v_s_1634_, lean_object* v_p_u2080_1635_, lean_object* v_pos_1636_){
_start:
{
lean_inc(v_pos_1636_);
return v_pos_1636_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___boxed(lean_object* v_s_1637_, lean_object* v_p_u2080_1638_, lean_object* v_pos_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_String_Pos_ofReplaceEnd(v_s_1637_, v_p_u2080_1638_, v_pos_1639_);
lean_dec(v_pos_1639_);
lean_dec(v_p_u2080_1638_);
lean_dec_ref(v_s_1637_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg(lean_object* v_pos_1641_){
_start:
{
lean_inc(v_pos_1641_);
return v_pos_1641_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg___boxed(lean_object* v_pos_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_String_Pos_sliceTo___redArg(v_pos_1642_);
lean_dec(v_pos_1642_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo(lean_object* v_s_1644_, lean_object* v_p_u2080_1645_, lean_object* v_pos_1646_, lean_object* v_h_1647_){
_start:
{
lean_inc(v_pos_1646_);
return v_pos_1646_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___boxed(lean_object* v_s_1648_, lean_object* v_p_u2080_1649_, lean_object* v_pos_1650_, lean_object* v_h_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l_String_Pos_sliceTo(v_s_1648_, v_p_u2080_1649_, v_pos_1650_, v_h_1651_);
lean_dec(v_pos_1650_);
lean_dec(v_p_u2080_1649_);
lean_dec_ref(v_s_1648_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg(lean_object* v_pos_1653_){
_start:
{
lean_inc(v_pos_1653_);
return v_pos_1653_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_1654_){
_start:
{
lean_object* v_res_1655_; 
v_res_1655_ = l_String_Pos_toReplaceEnd___redArg(v_pos_1654_);
lean_dec(v_pos_1654_);
return v_res_1655_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd(lean_object* v_s_1656_, lean_object* v_p_u2080_1657_, lean_object* v_pos_1658_, lean_object* v_h_1659_){
_start:
{
lean_inc(v_pos_1658_);
return v_pos_1658_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___boxed(lean_object* v_s_1660_, lean_object* v_p_u2080_1661_, lean_object* v_pos_1662_, lean_object* v_h_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_String_Pos_toReplaceEnd(v_s_1660_, v_p_u2080_1661_, v_pos_1662_, v_h_1663_);
lean_dec(v_pos_1662_);
lean_dec(v_p_u2080_1661_);
lean_dec_ref(v_s_1660_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg(lean_object* v_p_u2080_1665_, lean_object* v_pos_1666_){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_nat_add(v_p_u2080_1665_, v_pos_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1668_, lean_object* v_pos_1669_){
_start:
{
lean_object* v_res_1670_; 
v_res_1670_ = l_String_Slice_Pos_ofSlice___redArg(v_p_u2080_1668_, v_pos_1669_);
lean_dec(v_pos_1669_);
lean_dec(v_p_u2080_1668_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice(lean_object* v_s_1671_, lean_object* v_p_u2080_1672_, lean_object* v_p_u2081_1673_, lean_object* v_h_1674_, lean_object* v_pos_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = lean_nat_add(v_p_u2080_1672_, v_pos_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___boxed(lean_object* v_s_1677_, lean_object* v_p_u2080_1678_, lean_object* v_p_u2081_1679_, lean_object* v_h_1680_, lean_object* v_pos_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l_String_Slice_Pos_ofSlice(v_s_1677_, v_p_u2080_1678_, v_p_u2081_1679_, v_h_1680_, v_pos_1681_);
lean_dec(v_pos_1681_);
lean_dec(v_p_u2081_1679_);
lean_dec(v_p_u2080_1678_);
lean_dec_ref(v_s_1677_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg(lean_object* v_p_u2080_1683_, lean_object* v_pos_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = lean_nat_add(v_p_u2080_1683_, v_pos_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1686_, lean_object* v_pos_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_String_Pos_ofSlice___redArg(v_p_u2080_1686_, v_pos_1687_);
lean_dec(v_pos_1687_);
lean_dec(v_p_u2080_1686_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice(lean_object* v_s_1689_, lean_object* v_p_u2080_1690_, lean_object* v_p_u2081_1691_, lean_object* v_h_1692_, lean_object* v_pos_1693_){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_nat_add(v_p_u2080_1690_, v_pos_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___boxed(lean_object* v_s_1695_, lean_object* v_p_u2080_1696_, lean_object* v_p_u2081_1697_, lean_object* v_h_1698_, lean_object* v_pos_1699_){
_start:
{
lean_object* v_res_1700_; 
v_res_1700_ = l_String_Pos_ofSlice(v_s_1695_, v_p_u2080_1696_, v_p_u2081_1697_, v_h_1698_, v_pos_1699_);
lean_dec(v_pos_1699_);
lean_dec(v_p_u2081_1697_);
lean_dec(v_p_u2080_1696_);
lean_dec_ref(v_s_1695_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg(lean_object* v_pos_1701_, lean_object* v_p_u2080_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = lean_nat_sub(v_pos_1701_, v_p_u2080_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg___boxed(lean_object* v_pos_1704_, lean_object* v_p_u2080_1705_){
_start:
{
lean_object* v_res_1706_; 
v_res_1706_ = l_String_Slice_Pos_slice___redArg(v_pos_1704_, v_p_u2080_1705_);
lean_dec(v_p_u2080_1705_);
lean_dec(v_pos_1704_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice(lean_object* v_s_1707_, lean_object* v_pos_1708_, lean_object* v_p_u2080_1709_, lean_object* v_p_u2081_1710_, lean_object* v_h_u2081_1711_, lean_object* v_h_u2082_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_nat_sub(v_pos_1708_, v_p_u2080_1709_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___boxed(lean_object* v_s_1714_, lean_object* v_pos_1715_, lean_object* v_p_u2080_1716_, lean_object* v_p_u2081_1717_, lean_object* v_h_u2081_1718_, lean_object* v_h_u2082_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_String_Slice_Pos_slice(v_s_1714_, v_pos_1715_, v_p_u2080_1716_, v_p_u2081_1717_, v_h_u2081_1718_, v_h_u2082_1719_);
lean_dec(v_p_u2081_1717_);
lean_dec(v_p_u2080_1716_);
lean_dec(v_pos_1715_);
lean_dec_ref(v_s_1714_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg(lean_object* v_pos_1721_, lean_object* v_p_u2080_1722_){
_start:
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_nat_sub(v_pos_1721_, v_p_u2080_1722_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg___boxed(lean_object* v_pos_1724_, lean_object* v_p_u2080_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_String_Pos_slice___redArg(v_pos_1724_, v_p_u2080_1725_);
lean_dec(v_p_u2080_1725_);
lean_dec(v_pos_1724_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice(lean_object* v_s_1727_, lean_object* v_pos_1728_, lean_object* v_p_u2080_1729_, lean_object* v_p_u2081_1730_, lean_object* v_h_u2081_1731_, lean_object* v_h_u2082_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_nat_sub(v_pos_1728_, v_p_u2080_1729_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___boxed(lean_object* v_s_1734_, lean_object* v_pos_1735_, lean_object* v_p_u2080_1736_, lean_object* v_p_u2081_1737_, lean_object* v_h_u2081_1738_, lean_object* v_h_u2082_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_String_Pos_slice(v_s_1734_, v_pos_1735_, v_p_u2080_1736_, v_p_u2081_1737_, v_h_u2081_1738_, v_h_u2082_1739_);
lean_dec(v_p_u2081_1737_);
lean_dec(v_p_u2080_1736_);
lean_dec(v_pos_1735_);
lean_dec_ref(v_s_1734_);
return v_res_1740_;
}
}
static lean_object* _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2(void){
_start:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1743_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__1));
v___x_1744_ = lean_unsigned_to_nat(4u);
v___x_1745_ = lean_unsigned_to_nat(2629u);
v___x_1746_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__0));
v___x_1747_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1748_ = l_mkPanicMessageWithDecl(v___x_1747_, v___x_1746_, v___x_1745_, v___x_1744_, v___x_1743_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg(lean_object* v_pos_1749_, lean_object* v_p_u2080_1750_, lean_object* v_p_u2081_1751_){
_start:
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_nat_dec_le(v_p_u2080_1750_, v_pos_1749_);
if (v___x_1756_ == 0)
{
goto v___jp_1752_;
}
else
{
uint8_t v___x_1757_; 
v___x_1757_ = lean_nat_dec_le(v_pos_1749_, v_p_u2081_1751_);
if (v___x_1757_ == 0)
{
goto v___jp_1752_;
}
else
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_nat_sub(v_pos_1749_, v_p_u2080_1750_);
return v___x_1758_;
}
}
v___jp_1752_:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1753_ = lean_unsigned_to_nat(0u);
v___x_1754_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1755_ = l_panic___redArg(v___x_1753_, v___x_1754_);
return v___x_1755_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1759_, lean_object* v_p_u2080_1760_, lean_object* v_p_u2081_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l_String_Slice_Pos_sliceOrPanic___redArg(v_pos_1759_, v_p_u2080_1760_, v_p_u2081_1761_);
lean_dec(v_p_u2081_1761_);
lean_dec(v_p_u2080_1760_);
lean_dec(v_pos_1759_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic(lean_object* v_s_1763_, lean_object* v_pos_1764_, lean_object* v_p_u2080_1765_, lean_object* v_p_u2081_1766_, lean_object* v_h_1767_){
_start:
{
uint8_t v___x_1772_; 
v___x_1772_ = lean_nat_dec_le(v_p_u2080_1765_, v_pos_1764_);
if (v___x_1772_ == 0)
{
goto v___jp_1768_;
}
else
{
uint8_t v___x_1773_; 
v___x_1773_ = lean_nat_dec_le(v_pos_1764_, v_p_u2081_1766_);
if (v___x_1773_ == 0)
{
goto v___jp_1768_;
}
else
{
lean_object* v___x_1774_; 
v___x_1774_ = lean_nat_sub(v_pos_1764_, v_p_u2080_1765_);
return v___x_1774_;
}
}
v___jp_1768_:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1769_ = lean_unsigned_to_nat(0u);
v___x_1770_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1771_ = l_panic___redArg(v___x_1769_, v___x_1770_);
return v___x_1771_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___boxed(lean_object* v_s_1775_, lean_object* v_pos_1776_, lean_object* v_p_u2080_1777_, lean_object* v_p_u2081_1778_, lean_object* v_h_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_String_Slice_Pos_sliceOrPanic(v_s_1775_, v_pos_1776_, v_p_u2080_1777_, v_p_u2081_1778_, v_h_1779_);
lean_dec(v_p_u2081_1778_);
lean_dec(v_p_u2080_1777_);
lean_dec(v_pos_1776_);
lean_dec_ref(v_s_1775_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg(lean_object* v_pos_1781_, lean_object* v_p_u2080_1782_, lean_object* v_p_u2081_1783_){
_start:
{
uint8_t v___x_1788_; 
v___x_1788_ = lean_nat_dec_le(v_p_u2080_1782_, v_pos_1781_);
if (v___x_1788_ == 0)
{
goto v___jp_1784_;
}
else
{
uint8_t v___x_1789_; 
v___x_1789_ = lean_nat_dec_le(v_pos_1781_, v_p_u2081_1783_);
if (v___x_1789_ == 0)
{
goto v___jp_1784_;
}
else
{
lean_object* v___x_1790_; 
v___x_1790_ = lean_nat_sub(v_pos_1781_, v_p_u2080_1782_);
return v___x_1790_;
}
}
v___jp_1784_:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___x_1786_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1787_ = l_panic___redArg(v___x_1785_, v___x_1786_);
return v___x_1787_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1791_, lean_object* v_p_u2080_1792_, lean_object* v_p_u2081_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_String_Pos_sliceOrPanic___redArg(v_pos_1791_, v_p_u2080_1792_, v_p_u2081_1793_);
lean_dec(v_p_u2081_1793_);
lean_dec(v_p_u2080_1792_);
lean_dec(v_pos_1791_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic(lean_object* v_s_1795_, lean_object* v_pos_1796_, lean_object* v_p_u2080_1797_, lean_object* v_p_u2081_1798_, lean_object* v_h_1799_){
_start:
{
uint8_t v___x_1804_; 
v___x_1804_ = lean_nat_dec_le(v_p_u2080_1797_, v_pos_1796_);
if (v___x_1804_ == 0)
{
goto v___jp_1800_;
}
else
{
uint8_t v___x_1805_; 
v___x_1805_ = lean_nat_dec_le(v_pos_1796_, v_p_u2081_1798_);
if (v___x_1805_ == 0)
{
goto v___jp_1800_;
}
else
{
lean_object* v___x_1806_; 
v___x_1806_ = lean_nat_sub(v_pos_1796_, v_p_u2080_1797_);
return v___x_1806_;
}
}
v___jp_1800_:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1803_ = l_panic___redArg(v___x_1801_, v___x_1802_);
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___boxed(lean_object* v_s_1807_, lean_object* v_pos_1808_, lean_object* v_p_u2080_1809_, lean_object* v_p_u2081_1810_, lean_object* v_h_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l_String_Pos_sliceOrPanic(v_s_1807_, v_pos_1808_, v_p_u2080_1809_, v_p_u2081_1810_, v_h_1811_);
lean_dec(v_p_u2081_1810_);
lean_dec(v_p_u2080_1809_);
lean_dec(v_pos_1808_);
lean_dec_ref(v_s_1807_);
return v_res_1812_;
}
}
static lean_object* _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1814_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_1815_ = lean_unsigned_to_nat(4u);
v___x_1816_ = lean_unsigned_to_nat(2653u);
v___x_1817_ = ((lean_object*)(l_String_Slice_Pos_ofSlice_x21___redArg___closed__0));
v___x_1818_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1819_ = l_mkPanicMessageWithDecl(v___x_1818_, v___x_1817_, v___x_1816_, v___x_1815_, v___x_1814_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1820_, lean_object* v_p_u2081_1821_, lean_object* v_pos_1822_){
_start:
{
uint8_t v___x_1823_; 
v___x_1823_ = lean_nat_dec_le(v_p_u2080_1820_, v_p_u2081_1821_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1824_ = lean_unsigned_to_nat(0u);
v___x_1825_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1826_ = l_panic___redArg(v___x_1824_, v___x_1825_);
return v___x_1826_;
}
else
{
lean_object* v___x_1827_; 
v___x_1827_ = lean_nat_add(v_p_u2080_1820_, v_pos_1822_);
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1828_, lean_object* v_p_u2081_1829_, lean_object* v_pos_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_String_Slice_Pos_ofSlice_x21___redArg(v_p_u2080_1828_, v_p_u2081_1829_, v_pos_1830_);
lean_dec(v_pos_1830_);
lean_dec(v_p_u2081_1829_);
lean_dec(v_p_u2080_1828_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21(lean_object* v_s_1832_, lean_object* v_p_u2080_1833_, lean_object* v_p_u2081_1834_, lean_object* v_pos_1835_){
_start:
{
uint8_t v___x_1836_; 
v___x_1836_ = lean_nat_dec_le(v_p_u2080_1833_, v_p_u2081_1834_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1837_ = lean_unsigned_to_nat(0u);
v___x_1838_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1839_ = l_panic___redArg(v___x_1837_, v___x_1838_);
return v___x_1839_;
}
else
{
lean_object* v___x_1840_; 
v___x_1840_ = lean_nat_add(v_p_u2080_1833_, v_pos_1835_);
return v___x_1840_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___boxed(lean_object* v_s_1841_, lean_object* v_p_u2080_1842_, lean_object* v_p_u2081_1843_, lean_object* v_pos_1844_){
_start:
{
lean_object* v_res_1845_; 
v_res_1845_ = l_String_Slice_Pos_ofSlice_x21(v_s_1841_, v_p_u2080_1842_, v_p_u2081_1843_, v_pos_1844_);
lean_dec(v_pos_1844_);
lean_dec(v_p_u2081_1843_);
lean_dec(v_p_u2080_1842_);
lean_dec_ref(v_s_1841_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1846_, lean_object* v_p_u2081_1847_, lean_object* v_pos_1848_){
_start:
{
uint8_t v___x_1849_; 
v___x_1849_ = lean_nat_dec_le(v_p_u2080_1846_, v_p_u2081_1847_);
if (v___x_1849_ == 0)
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1850_ = lean_unsigned_to_nat(0u);
v___x_1851_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1852_ = l_panic___redArg(v___x_1850_, v___x_1851_);
return v___x_1852_;
}
else
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_nat_add(v_p_u2080_1846_, v_pos_1848_);
return v___x_1853_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1854_, lean_object* v_p_u2081_1855_, lean_object* v_pos_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_String_Pos_ofSlice_x21___redArg(v_p_u2080_1854_, v_p_u2081_1855_, v_pos_1856_);
lean_dec(v_pos_1856_);
lean_dec(v_p_u2081_1855_);
lean_dec(v_p_u2080_1854_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21(lean_object* v_s_1858_, lean_object* v_p_u2080_1859_, lean_object* v_p_u2081_1860_, lean_object* v_pos_1861_){
_start:
{
uint8_t v___x_1862_; 
v___x_1862_ = lean_nat_dec_le(v_p_u2080_1859_, v_p_u2081_1860_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1863_ = lean_unsigned_to_nat(0u);
v___x_1864_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1865_ = l_panic___redArg(v___x_1863_, v___x_1864_);
return v___x_1865_;
}
else
{
lean_object* v___x_1866_; 
v___x_1866_ = lean_nat_add(v_p_u2080_1859_, v_pos_1861_);
return v___x_1866_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___boxed(lean_object* v_s_1867_, lean_object* v_p_u2080_1868_, lean_object* v_p_u2081_1869_, lean_object* v_pos_1870_){
_start:
{
lean_object* v_res_1871_; 
v_res_1871_ = l_String_Pos_ofSlice_x21(v_s_1867_, v_p_u2080_1868_, v_p_u2081_1869_, v_pos_1870_);
lean_dec(v_pos_1870_);
lean_dec(v_p_u2081_1869_);
lean_dec(v_p_u2080_1868_);
lean_dec_ref(v_s_1867_);
return v_res_1871_;
}
}
static lean_object* _init_l_String_Slice_Pos_slice_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1874_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__1));
v___x_1875_ = lean_unsigned_to_nat(4u);
v___x_1876_ = lean_unsigned_to_nat(2671u);
v___x_1877_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__0));
v___x_1878_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1879_ = l_mkPanicMessageWithDecl(v___x_1878_, v___x_1877_, v___x_1876_, v___x_1875_, v___x_1874_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg(lean_object* v_pos_1880_, lean_object* v_p_u2080_1881_, lean_object* v_p_u2081_1882_){
_start:
{
uint8_t v___x_1887_; 
v___x_1887_ = lean_nat_dec_le(v_p_u2080_1881_, v_pos_1880_);
if (v___x_1887_ == 0)
{
goto v___jp_1883_;
}
else
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_nat_dec_le(v_pos_1880_, v_p_u2081_1882_);
if (v___x_1888_ == 0)
{
goto v___jp_1883_;
}
else
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_nat_sub(v_pos_1880_, v_p_u2080_1881_);
return v___x_1889_;
}
}
v___jp_1883_:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = lean_unsigned_to_nat(0u);
v___x_1885_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1886_ = l_panic___redArg(v___x_1884_, v___x_1885_);
return v___x_1886_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1890_, lean_object* v_p_u2080_1891_, lean_object* v_p_u2081_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l_String_Slice_Pos_slice_x21___redArg(v_pos_1890_, v_p_u2080_1891_, v_p_u2081_1892_);
lean_dec(v_p_u2081_1892_);
lean_dec(v_p_u2080_1891_);
lean_dec(v_pos_1890_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21(lean_object* v_s_1894_, lean_object* v_pos_1895_, lean_object* v_p_u2080_1896_, lean_object* v_p_u2081_1897_){
_start:
{
uint8_t v___x_1902_; 
v___x_1902_ = lean_nat_dec_le(v_p_u2080_1896_, v_pos_1895_);
if (v___x_1902_ == 0)
{
goto v___jp_1898_;
}
else
{
uint8_t v___x_1903_; 
v___x_1903_ = lean_nat_dec_le(v_pos_1895_, v_p_u2081_1897_);
if (v___x_1903_ == 0)
{
goto v___jp_1898_;
}
else
{
lean_object* v___x_1904_; 
v___x_1904_ = lean_nat_sub(v_pos_1895_, v_p_u2080_1896_);
return v___x_1904_;
}
}
v___jp_1898_:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1899_ = lean_unsigned_to_nat(0u);
v___x_1900_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1901_ = l_panic___redArg(v___x_1899_, v___x_1900_);
return v___x_1901_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___boxed(lean_object* v_s_1905_, lean_object* v_pos_1906_, lean_object* v_p_u2080_1907_, lean_object* v_p_u2081_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_String_Slice_Pos_slice_x21(v_s_1905_, v_pos_1906_, v_p_u2080_1907_, v_p_u2081_1908_);
lean_dec(v_p_u2081_1908_);
lean_dec(v_p_u2080_1907_);
lean_dec(v_pos_1906_);
lean_dec_ref(v_s_1905_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg(lean_object* v_pos_1910_, lean_object* v_p_u2080_1911_, lean_object* v_p_u2081_1912_){
_start:
{
uint8_t v___x_1917_; 
v___x_1917_ = lean_nat_dec_le(v_p_u2080_1911_, v_pos_1910_);
if (v___x_1917_ == 0)
{
goto v___jp_1913_;
}
else
{
uint8_t v___x_1918_; 
v___x_1918_ = lean_nat_dec_le(v_pos_1910_, v_p_u2081_1912_);
if (v___x_1918_ == 0)
{
goto v___jp_1913_;
}
else
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_nat_sub(v_pos_1910_, v_p_u2080_1911_);
return v___x_1919_;
}
}
v___jp_1913_:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1914_ = lean_unsigned_to_nat(0u);
v___x_1915_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1916_ = l_panic___redArg(v___x_1914_, v___x_1915_);
return v___x_1916_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1920_, lean_object* v_p_u2080_1921_, lean_object* v_p_u2081_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l_String_Pos_slice_x21___redArg(v_pos_1920_, v_p_u2080_1921_, v_p_u2081_1922_);
lean_dec(v_p_u2081_1922_);
lean_dec(v_p_u2080_1921_);
lean_dec(v_pos_1920_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21(lean_object* v_s_1924_, lean_object* v_pos_1925_, lean_object* v_p_u2080_1926_, lean_object* v_p_u2081_1927_){
_start:
{
uint8_t v___x_1932_; 
v___x_1932_ = lean_nat_dec_le(v_p_u2080_1926_, v_pos_1925_);
if (v___x_1932_ == 0)
{
goto v___jp_1928_;
}
else
{
uint8_t v___x_1933_; 
v___x_1933_ = lean_nat_dec_le(v_pos_1925_, v_p_u2081_1927_);
if (v___x_1933_ == 0)
{
goto v___jp_1928_;
}
else
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_nat_sub(v_pos_1925_, v_p_u2080_1926_);
return v___x_1934_;
}
}
v___jp_1928_:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___x_1929_ = lean_unsigned_to_nat(0u);
v___x_1930_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1931_ = l_panic___redArg(v___x_1929_, v___x_1930_);
return v___x_1931_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___boxed(lean_object* v_s_1935_, lean_object* v_pos_1936_, lean_object* v_p_u2080_1937_, lean_object* v_p_u2081_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l_String_Pos_slice_x21(v_s_1935_, v_pos_1936_, v_p_u2080_1937_, v_p_u2081_1938_);
lean_dec(v_p_u2081_1938_);
lean_dec(v_p_u2080_1937_);
lean_dec(v_pos_1936_);
lean_dec_ref(v_s_1935_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract(lean_object* v_s_1940_, lean_object* v_p_u2080_1941_, lean_object* v_p_u2081_1942_){
_start:
{
lean_object* v_str_1943_; lean_object* v_startInclusive_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; 
v_str_1943_ = lean_ctor_get(v_s_1940_, 0);
v_startInclusive_1944_ = lean_ctor_get(v_s_1940_, 1);
v___x_1945_ = lean_nat_add(v_startInclusive_1944_, v_p_u2080_1941_);
v___x_1946_ = lean_nat_add(v_startInclusive_1944_, v_p_u2081_1942_);
v___x_1947_ = lean_string_utf8_extract_fast(v_str_1943_, v___x_1945_, v___x_1946_);
lean_dec(v___x_1946_);
lean_dec(v___x_1945_);
return v___x_1947_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract___boxed(lean_object* v_s_1948_, lean_object* v_p_u2080_1949_, lean_object* v_p_u2081_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l_String_Slice_extract(v_s_1948_, v_p_u2080_1949_, v_p_u2081_1950_);
lean_dec(v_p_u2081_1950_);
lean_dec(v_p_u2080_1949_);
lean_dec_ref(v_s_1948_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn(lean_object* v_s_1952_, lean_object* v_p_1953_, lean_object* v_n_1954_){
_start:
{
lean_object* v_zero_1955_; uint8_t v_isZero_1956_; 
v_zero_1955_ = lean_unsigned_to_nat(0u);
v_isZero_1956_ = lean_nat_dec_eq(v_n_1954_, v_zero_1955_);
if (v_isZero_1956_ == 1)
{
lean_dec(v_n_1954_);
return v_p_1953_;
}
else
{
lean_object* v_str_1957_; lean_object* v_startInclusive_1958_; lean_object* v_endExclusive_1959_; lean_object* v___x_1960_; uint8_t v_decide_1961_; 
v_str_1957_ = lean_ctor_get(v_s_1952_, 0);
v_startInclusive_1958_ = lean_ctor_get(v_s_1952_, 1);
v_endExclusive_1959_ = lean_ctor_get(v_s_1952_, 2);
v___x_1960_ = lean_nat_sub(v_endExclusive_1959_, v_startInclusive_1958_);
v_decide_1961_ = lean_nat_dec_eq(v_p_1953_, v___x_1960_);
lean_dec(v___x_1960_);
if (v_decide_1961_ == 0)
{
lean_object* v_one_1962_; lean_object* v_n_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; 
v_one_1962_ = lean_unsigned_to_nat(1u);
v_n_1963_ = lean_nat_sub(v_n_1954_, v_one_1962_);
lean_dec(v_n_1954_);
v___x_1964_ = lean_nat_add(v_startInclusive_1958_, v_p_1953_);
lean_dec(v_p_1953_);
v___x_1965_ = lean_string_utf8_next_fast(v_str_1957_, v___x_1964_);
lean_dec(v___x_1964_);
v___x_1966_ = lean_nat_sub(v___x_1965_, v_startInclusive_1958_);
v_p_1953_ = v___x_1966_;
v_n_1954_ = v_n_1963_;
goto _start;
}
else
{
lean_dec(v_n_1954_);
return v_p_1953_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn___boxed(lean_object* v_s_1968_, lean_object* v_p_1969_, lean_object* v_n_1970_){
_start:
{
lean_object* v_res_1971_; 
v_res_1971_ = l_String_Slice_Pos_nextn(v_s_1968_, v_p_1969_, v_n_1970_);
lean_dec_ref(v_s_1968_);
return v_res_1971_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_nextn(lean_object* v_s_1972_, lean_object* v_p_1973_, lean_object* v_n_1974_){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1975_ = lean_unsigned_to_nat(0u);
v___x_1976_ = lean_string_utf8_byte_size(v_s_1972_);
v___x_1977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1977_, 0, v_s_1972_);
lean_ctor_set(v___x_1977_, 1, v___x_1975_);
lean_ctor_set(v___x_1977_, 2, v___x_1976_);
v___x_1978_ = l_String_Slice_Pos_nextn(v___x_1977_, v_p_1973_, v_n_1974_);
lean_dec_ref_known(v___x_1977_, 3);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___redArg(lean_object* v_n_1979_, lean_object* v_h__1_1980_, lean_object* v_h__2_1981_){
_start:
{
lean_object* v_zero_1982_; uint8_t v_isZero_1983_; 
v_zero_1982_ = lean_unsigned_to_nat(0u);
v_isZero_1983_ = lean_nat_dec_eq(v_n_1979_, v_zero_1982_);
if (v_isZero_1983_ == 1)
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
lean_dec(v_h__2_1981_);
v___x_1984_ = lean_box(0);
v___x_1985_ = lean_apply_1(v_h__1_1980_, v___x_1984_);
return v___x_1985_;
}
else
{
lean_object* v_one_1986_; lean_object* v_n_1987_; lean_object* v___x_1988_; 
lean_dec(v_h__1_1980_);
v_one_1986_ = lean_unsigned_to_nat(1u);
v_n_1987_ = lean_nat_sub(v_n_1979_, v_one_1986_);
v___x_1988_ = lean_apply_1(v_h__2_1981_, v_n_1987_);
return v___x_1988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___redArg___boxed(lean_object* v_n_1989_, lean_object* v_h__1_1990_, lean_object* v_h__2_1991_){
_start:
{
lean_object* v_res_1992_; 
v_res_1992_ = l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___redArg(v_n_1989_, v_h__1_1990_, v_h__2_1991_);
lean_dec(v_n_1989_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter(lean_object* v_motive_1993_, lean_object* v_n_1994_, lean_object* v_h__1_1995_, lean_object* v_h__2_1996_){
_start:
{
lean_object* v_zero_1997_; uint8_t v_isZero_1998_; 
v_zero_1997_ = lean_unsigned_to_nat(0u);
v_isZero_1998_ = lean_nat_dec_eq(v_n_1994_, v_zero_1997_);
if (v_isZero_1998_ == 1)
{
lean_object* v___x_1999_; lean_object* v___x_2000_; 
lean_dec(v_h__2_1996_);
v___x_1999_ = lean_box(0);
v___x_2000_ = lean_apply_1(v_h__1_1995_, v___x_1999_);
return v___x_2000_;
}
else
{
lean_object* v_one_2001_; lean_object* v_n_2002_; lean_object* v___x_2003_; 
lean_dec(v_h__1_1995_);
v_one_2001_ = lean_unsigned_to_nat(1u);
v_n_2002_ = lean_nat_sub(v_n_1994_, v_one_2001_);
v___x_2003_ = lean_apply_1(v_h__2_1996_, v_n_2002_);
return v___x_2003_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter___boxed(lean_object* v_motive_2004_, lean_object* v_n_2005_, lean_object* v_h__1_2006_, lean_object* v_h__2_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l___private_Init_Data_String_Basic_0__String_Slice_Pos_nextn_match__1_splitter(v_motive_2004_, v_n_2005_, v_h__1_2006_, v_h__2_2007_);
lean_dec(v_n_2005_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next___boxed(lean_object* v_s_2011_, lean_object* v_p_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = lean_string_utf8_next(v_s_2011_, v_p_2012_);
lean_dec(v_p_2012_);
lean_dec_ref(v_s_2011_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_String_next___boxed(lean_object* v_s_2016_, lean_object* v_p_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = lean_string_utf8_next(v_s_2016_, v_p_2017_);
lean_dec(v_p_2017_);
lean_dec_ref(v_s_2016_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux(lean_object* v_x_2019_, lean_object* v_x_2020_, lean_object* v_x_2021_){
_start:
{
if (lean_obj_tag(v_x_2019_) == 0)
{
lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_dec(v_x_2020_);
v___x_2022_ = lean_unsigned_to_nat(1u);
v___x_2023_ = lean_nat_sub(v_x_2021_, v___x_2022_);
return v___x_2023_;
}
else
{
lean_object* v_head_2024_; lean_object* v_tail_2025_; lean_object* v___y_2027_; uint32_t v___x_2031_; uint32_t v___x_2032_; uint8_t v___x_2033_; 
v_head_2024_ = lean_ctor_get(v_x_2019_, 0);
v_tail_2025_ = lean_ctor_get(v_x_2019_, 1);
v___x_2031_ = 127;
v___x_2032_ = lean_unbox_uint32(v_head_2024_);
v___x_2033_ = lean_uint32_dec_le(v___x_2032_, v___x_2031_);
if (v___x_2033_ == 0)
{
uint32_t v___x_2034_; uint32_t v___x_2035_; uint8_t v___x_2036_; 
v___x_2034_ = 2047;
v___x_2035_ = lean_unbox_uint32(v_head_2024_);
v___x_2036_ = lean_uint32_dec_le(v___x_2035_, v___x_2034_);
if (v___x_2036_ == 0)
{
uint32_t v___x_2037_; uint32_t v___x_2038_; uint8_t v___x_2039_; 
v___x_2037_ = 65535;
v___x_2038_ = lean_unbox_uint32(v_head_2024_);
v___x_2039_ = lean_uint32_dec_le(v___x_2038_, v___x_2037_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; 
v___x_2040_ = lean_unsigned_to_nat(4u);
v___y_2027_ = v___x_2040_;
goto v___jp_2026_;
}
else
{
lean_object* v___x_2041_; 
v___x_2041_ = lean_unsigned_to_nat(3u);
v___y_2027_ = v___x_2041_;
goto v___jp_2026_;
}
}
else
{
lean_object* v___x_2042_; 
v___x_2042_ = lean_unsigned_to_nat(2u);
v___y_2027_ = v___x_2042_;
goto v___jp_2026_;
}
}
else
{
lean_object* v___x_2043_; 
v___x_2043_ = lean_unsigned_to_nat(1u);
v___y_2027_ = v___x_2043_;
goto v___jp_2026_;
}
v___jp_2026_:
{
lean_object* v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = lean_nat_add(v_x_2020_, v___y_2027_);
v___x_2029_ = lean_nat_dec_le(v_x_2021_, v___x_2028_);
if (v___x_2029_ == 0)
{
lean_dec(v_x_2020_);
v_x_2019_ = v_tail_2025_;
v_x_2020_ = v___x_2028_;
goto _start;
}
else
{
lean_dec(v___x_2028_);
return v_x_2020_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux___boxed(lean_object* v_x_2044_, lean_object* v_x_2045_, lean_object* v_x_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_String_Pos_Raw_utf8PrevAux(v_x_2044_, v_x_2045_, v_x_2046_);
lean_dec(v_x_2046_);
lean_dec(v_x_2044_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux(lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
lean_object* v___x_2051_; 
v___x_2051_ = l_String_Pos_Raw_utf8PrevAux(v_a_2048_, v_a_2049_, v_a_2050_);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux___boxed(lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_String_utf8PrevAux(v_a_2052_, v_a_2053_, v_a_2054_);
lean_dec(v_a_2054_);
lean_dec(v_a_2052_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_prev___boxed(lean_object* v_a_00___x40___internal___hyg_2058_, lean_object* v_a_00___x40___internal___hyg_2059_){
_start:
{
lean_object* v_res_2060_; 
v_res_2060_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_2058_, v_a_00___x40___internal___hyg_2059_);
lean_dec(v_a_00___x40___internal___hyg_2059_);
lean_dec_ref(v_a_00___x40___internal___hyg_2058_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_String_prev___boxed(lean_object* v_a_00___x40___internal___hyg_2063_, lean_object* v_a_00___x40___internal___hyg_2064_){
_start:
{
lean_object* v_res_2065_; 
v_res_2065_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_2063_, v_a_00___x40___internal___hyg_2064_);
lean_dec(v_a_00___x40___internal___hyg_2064_);
lean_dec_ref(v_a_00___x40___internal___hyg_2063_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_2068_, lean_object* v_a_00___x40___internal___hyg_2069_){
_start:
{
uint8_t v_res_2070_; lean_object* v_r_2071_; 
v_res_2070_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_2068_, v_a_00___x40___internal___hyg_2069_);
lean_dec(v_a_00___x40___internal___hyg_2069_);
lean_dec_ref(v_a_00___x40___internal___hyg_2068_);
v_r_2071_ = lean_box(v_res_2070_);
return v_r_2071_;
}
}
LEAN_EXPORT lean_object* l_String_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_2074_, lean_object* v_a_00___x40___internal___hyg_2075_){
_start:
{
uint8_t v_res_2076_; lean_object* v_r_2077_; 
v_res_2076_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_2074_, v_a_00___x40___internal___hyg_2075_);
lean_dec(v_a_00___x40___internal___hyg_2075_);
lean_dec_ref(v_a_00___x40___internal___hyg_2074_);
v_r_2077_ = lean_box(v_res_2076_);
return v_r_2077_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x27___boxed(lean_object* v_s_2081_, lean_object* v_p_2082_, lean_object* v_h_2083_){
_start:
{
uint32_t v_res_2084_; lean_object* v_r_2085_; 
v_res_2084_ = lean_string_utf8_get_fast(v_s_2081_, v_p_2082_);
lean_dec(v_p_2082_);
lean_dec_ref(v_s_2081_);
v_r_2085_ = lean_box_uint32(v_res_2084_);
return v_r_2085_;
}
}
LEAN_EXPORT lean_object* l_String_get_x27___boxed(lean_object* v_s_2089_, lean_object* v_p_2090_, lean_object* v_h_2091_){
_start:
{
uint32_t v_res_2092_; lean_object* v_r_2093_; 
v_res_2092_ = lean_string_utf8_get_fast(v_s_2089_, v_p_2090_);
lean_dec(v_p_2090_);
lean_dec_ref(v_s_2089_);
v_r_2093_ = lean_box_uint32(v_res_2092_);
return v_r_2093_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next_x27___boxed(lean_object* v_s_2097_, lean_object* v_p_2098_, lean_object* v_h_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = lean_string_utf8_next_fast(v_s_2097_, v_p_2098_);
lean_dec(v_p_2098_);
lean_dec_ref(v_s_2097_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_String_next_x27___boxed(lean_object* v_s_2104_, lean_object* v_p_2105_, lean_object* v_h_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = lean_string_utf8_next_fast(v_s_2104_, v_p_2105_);
lean_dec(v_p_2105_);
lean_dec_ref(v_s_2104_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_utf8GetAux_match__1_splitter___redArg(lean_object* v_x_2108_, lean_object* v_x_2109_, lean_object* v_x_2110_, lean_object* v_h__1_2111_, lean_object* v_h__2_2112_){
_start:
{
if (lean_obj_tag(v_x_2108_) == 0)
{
lean_object* v___x_2113_; 
lean_dec(v_h__2_2112_);
v___x_2113_ = lean_apply_2(v_h__1_2111_, v_x_2109_, v_x_2110_);
return v___x_2113_;
}
else
{
lean_object* v_head_2114_; lean_object* v_tail_2115_; lean_object* v___x_2116_; 
lean_dec(v_h__1_2111_);
v_head_2114_ = lean_ctor_get(v_x_2108_, 0);
lean_inc(v_head_2114_);
v_tail_2115_ = lean_ctor_get(v_x_2108_, 1);
lean_inc(v_tail_2115_);
lean_dec_ref_known(v_x_2108_, 2);
v___x_2116_ = lean_apply_4(v_h__2_2112_, v_head_2114_, v_tail_2115_, v_x_2109_, v_x_2110_);
return v___x_2116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_utf8GetAux_match__1_splitter(lean_object* v_motive_2117_, lean_object* v_x_2118_, lean_object* v_x_2119_, lean_object* v_x_2120_, lean_object* v_h__1_2121_, lean_object* v_h__2_2122_){
_start:
{
if (lean_obj_tag(v_x_2118_) == 0)
{
lean_object* v___x_2123_; 
lean_dec(v_h__2_2122_);
v___x_2123_ = lean_apply_2(v_h__1_2121_, v_x_2119_, v_x_2120_);
return v___x_2123_;
}
else
{
lean_object* v_head_2124_; lean_object* v_tail_2125_; lean_object* v___x_2126_; 
lean_dec(v_h__1_2121_);
v_head_2124_ = lean_ctor_get(v_x_2118_, 0);
lean_inc(v_head_2124_);
v_tail_2125_ = lean_ctor_get(v_x_2118_, 1);
lean_inc(v_tail_2125_);
lean_dec_ref_known(v_x_2118_, 2);
v___x_2126_ = lean_apply_4(v_h__2_2122_, v_head_2124_, v_tail_2125_, v_x_2119_, v_x_2120_);
return v___x_2126_;
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop(lean_object* v_a_2127_, lean_object* v_b_2128_, lean_object* v_stopPos_2129_, lean_object* v_i_2130_){
_start:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2131_ = lean_unsigned_to_nat(1u);
v___x_2132_ = lean_nat_add(v_i_2130_, v___x_2131_);
v___x_2133_ = lean_nat_dec_le(v___x_2132_, v_stopPos_2129_);
lean_dec(v___x_2132_);
if (v___x_2133_ == 0)
{
return v_i_2130_;
}
else
{
uint32_t v___x_2134_; uint32_t v___x_2135_; uint8_t v___x_2136_; 
v___x_2134_ = lean_string_utf8_get(v_a_2127_, v_i_2130_);
v___x_2135_ = lean_string_utf8_get(v_b_2128_, v_i_2130_);
v___x_2136_ = lean_uint32_dec_eq(v___x_2134_, v___x_2135_);
if (v___x_2136_ == 0)
{
return v_i_2130_;
}
else
{
lean_object* v___x_2137_; 
v___x_2137_ = lean_string_utf8_next(v_a_2127_, v_i_2130_);
lean_dec(v_i_2130_);
v_i_2130_ = v___x_2137_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop___boxed(lean_object* v_a_2139_, lean_object* v_b_2140_, lean_object* v_stopPos_2141_, lean_object* v_i_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_String_firstDiffPos_loop(v_a_2139_, v_b_2140_, v_stopPos_2141_, v_i_2142_);
lean_dec(v_stopPos_2141_);
lean_dec_ref(v_b_2140_);
lean_dec_ref(v_a_2139_);
return v_res_2143_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos(lean_object* v_a_2144_, lean_object* v_b_2145_){
_start:
{
lean_object* v___y_2147_; lean_object* v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v___x_2150_ = lean_string_utf8_byte_size(v_a_2144_);
v___x_2151_ = lean_string_utf8_byte_size(v_b_2145_);
v___x_2152_ = lean_nat_dec_le(v___x_2150_, v___x_2151_);
if (v___x_2152_ == 0)
{
v___y_2147_ = v___x_2151_;
goto v___jp_2146_;
}
else
{
v___y_2147_ = v___x_2150_;
goto v___jp_2146_;
}
v___jp_2146_:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2148_ = lean_unsigned_to_nat(0u);
v___x_2149_ = l_String_firstDiffPos_loop(v_a_2144_, v_b_2145_, v___y_2147_, v___x_2148_);
lean_dec(v___y_2147_);
return v___x_2149_;
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos___boxed(lean_object* v_a_2153_, lean_object* v_b_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l_String_firstDiffPos(v_a_2153_, v_b_2154_);
lean_dec_ref(v_b_2154_);
lean_dec_ref(v_a_2153_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082(lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_){
_start:
{
if (lean_obj_tag(v_a_2156_) == 0)
{
return v_a_2156_;
}
else
{
lean_object* v_head_2159_; lean_object* v_tail_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2186_; 
v_head_2159_ = lean_ctor_get(v_a_2156_, 0);
v_tail_2160_ = lean_ctor_get(v_a_2156_, 1);
v_isSharedCheck_2186_ = !lean_is_exclusive(v_a_2156_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2162_ = v_a_2156_;
v_isShared_2163_ = v_isSharedCheck_2186_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_tail_2160_);
lean_inc(v_head_2159_);
lean_dec(v_a_2156_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2186_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v___y_2165_; uint8_t v_decide_2171_; 
v_decide_2171_ = lean_nat_dec_eq(v_a_2157_, v_a_2158_);
if (v_decide_2171_ == 0)
{
uint32_t v___x_2172_; uint32_t v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = 127;
v___x_2173_ = lean_unbox_uint32(v_head_2159_);
v___x_2174_ = lean_uint32_dec_le(v___x_2173_, v___x_2172_);
if (v___x_2174_ == 0)
{
uint32_t v___x_2175_; uint32_t v___x_2176_; uint8_t v___x_2177_; 
v___x_2175_ = 2047;
v___x_2176_ = lean_unbox_uint32(v_head_2159_);
v___x_2177_ = lean_uint32_dec_le(v___x_2176_, v___x_2175_);
if (v___x_2177_ == 0)
{
uint32_t v___x_2178_; uint32_t v___x_2179_; uint8_t v___x_2180_; 
v___x_2178_ = 65535;
v___x_2179_ = lean_unbox_uint32(v_head_2159_);
v___x_2180_ = lean_uint32_dec_le(v___x_2179_, v___x_2178_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2181_; 
v___x_2181_ = lean_unsigned_to_nat(4u);
v___y_2165_ = v___x_2181_;
goto v___jp_2164_;
}
else
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_unsigned_to_nat(3u);
v___y_2165_ = v___x_2182_;
goto v___jp_2164_;
}
}
else
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_unsigned_to_nat(2u);
v___y_2165_ = v___x_2183_;
goto v___jp_2164_;
}
}
else
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_unsigned_to_nat(1u);
v___y_2165_ = v___x_2184_;
goto v___jp_2164_;
}
}
else
{
lean_object* v___x_2185_; 
lean_del_object(v___x_2162_);
lean_dec(v_tail_2160_);
lean_dec(v_head_2159_);
v___x_2185_ = lean_box(0);
return v___x_2185_;
}
v___jp_2164_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2169_; 
v___x_2166_ = lean_nat_add(v_a_2157_, v___y_2165_);
v___x_2167_ = l_String_Pos_Raw_extract_go_u2082(v_tail_2160_, v___x_2166_, v_a_2158_);
lean_dec(v___x_2166_);
if (v_isShared_2163_ == 0)
{
lean_ctor_set(v___x_2162_, 1, v___x_2167_);
v___x_2169_ = v___x_2162_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_head_2159_);
lean_ctor_set(v_reuseFailAlloc_2170_, 1, v___x_2167_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
return v___x_2169_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082___boxed(lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l_String_Pos_Raw_extract_go_u2082(v_a_2187_, v_a_2188_, v_a_2189_);
lean_dec(v_a_2189_);
lean_dec(v_a_2188_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081(lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_){
_start:
{
if (lean_obj_tag(v_a_2191_) == 0)
{
lean_dec(v_a_2192_);
return v_a_2191_;
}
else
{
lean_object* v_head_2195_; lean_object* v_tail_2196_; lean_object* v___y_2198_; uint8_t v_decide_2201_; 
v_head_2195_ = lean_ctor_get(v_a_2191_, 0);
v_tail_2196_ = lean_ctor_get(v_a_2191_, 1);
v_decide_2201_ = lean_nat_dec_eq(v_a_2192_, v_a_2193_);
if (v_decide_2201_ == 0)
{
uint32_t v___x_2202_; uint32_t v___x_2203_; uint8_t v___x_2204_; 
lean_inc(v_tail_2196_);
lean_inc(v_head_2195_);
lean_dec_ref_known(v_a_2191_, 2);
v___x_2202_ = 127;
v___x_2203_ = lean_unbox_uint32(v_head_2195_);
v___x_2204_ = lean_uint32_dec_le(v___x_2203_, v___x_2202_);
if (v___x_2204_ == 0)
{
uint32_t v___x_2205_; uint32_t v___x_2206_; uint8_t v___x_2207_; 
v___x_2205_ = 2047;
v___x_2206_ = lean_unbox_uint32(v_head_2195_);
v___x_2207_ = lean_uint32_dec_le(v___x_2206_, v___x_2205_);
if (v___x_2207_ == 0)
{
uint32_t v___x_2208_; uint32_t v___x_2209_; uint8_t v___x_2210_; 
v___x_2208_ = 65535;
v___x_2209_ = lean_unbox_uint32(v_head_2195_);
lean_dec(v_head_2195_);
v___x_2210_ = lean_uint32_dec_le(v___x_2209_, v___x_2208_);
if (v___x_2210_ == 0)
{
lean_object* v___x_2211_; 
v___x_2211_ = lean_unsigned_to_nat(4u);
v___y_2198_ = v___x_2211_;
goto v___jp_2197_;
}
else
{
lean_object* v___x_2212_; 
v___x_2212_ = lean_unsigned_to_nat(3u);
v___y_2198_ = v___x_2212_;
goto v___jp_2197_;
}
}
else
{
lean_object* v___x_2213_; 
lean_dec(v_head_2195_);
v___x_2213_ = lean_unsigned_to_nat(2u);
v___y_2198_ = v___x_2213_;
goto v___jp_2197_;
}
}
else
{
lean_object* v___x_2214_; 
lean_dec(v_head_2195_);
v___x_2214_ = lean_unsigned_to_nat(1u);
v___y_2198_ = v___x_2214_;
goto v___jp_2197_;
}
}
else
{
lean_object* v___x_2215_; 
v___x_2215_ = l_String_Pos_Raw_extract_go_u2082(v_a_2191_, v_a_2192_, v_a_2194_);
lean_dec(v_a_2192_);
return v___x_2215_;
}
v___jp_2197_:
{
lean_object* v___x_2199_; 
v___x_2199_ = lean_nat_add(v_a_2192_, v___y_2198_);
lean_dec(v_a_2192_);
v_a_2191_ = v_tail_2196_;
v_a_2192_ = v___x_2199_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081___boxed(lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_String_Pos_Raw_extract_go_u2081(v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_);
lean_dec(v_a_2219_);
lean_dec(v_a_2218_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract___boxed(lean_object* v_a_00___x40___internal___hyg_2224_, lean_object* v_a_00___x40___internal___hyg_2225_, lean_object* v_a_00___x40___internal___hyg_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = lean_string_utf8_extract(v_a_00___x40___internal___hyg_2224_, v_a_00___x40___internal___hyg_2225_, v_a_00___x40___internal___hyg_2226_);
lean_dec(v_a_00___x40___internal___hyg_2226_);
lean_dec(v_a_00___x40___internal___hyg_2225_);
lean_dec_ref(v_a_00___x40___internal___hyg_2224_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object* v_s_2228_, lean_object* v_pos_2229_, lean_object* v_i_2230_, lean_object* v_offset_2231_){
_start:
{
uint8_t v___x_2232_; 
v___x_2232_ = lean_nat_dec_le(v_pos_2229_, v_i_2230_);
if (v___x_2232_ == 0)
{
uint8_t v___x_2233_; 
v___x_2233_ = lean_string_utf8_at_end(v_s_2228_, v_i_2230_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_string_utf8_next(v_s_2228_, v_i_2230_);
lean_dec(v_i_2230_);
v___x_2235_ = lean_unsigned_to_nat(1u);
v___x_2236_ = lean_nat_add(v_offset_2231_, v___x_2235_);
lean_dec(v_offset_2231_);
v_i_2230_ = v___x_2234_;
v_offset_2231_ = v___x_2236_;
goto _start;
}
else
{
lean_dec(v_i_2230_);
return v_offset_2231_;
}
}
else
{
lean_dec(v_i_2230_);
return v_offset_2231_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux___boxed(lean_object* v_s_2238_, lean_object* v_pos_2239_, lean_object* v_i_2240_, lean_object* v_offset_2241_){
_start:
{
lean_object* v_res_2242_; 
v_res_2242_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2238_, v_pos_2239_, v_i_2240_, v_offset_2241_);
lean_dec(v_pos_2239_);
lean_dec_ref(v_s_2238_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos(lean_object* v_s_2243_, lean_object* v_pos_2244_){
_start:
{
lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2245_ = lean_unsigned_to_nat(0u);
v___x_2246_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2243_, v_pos_2244_, v___x_2245_, v___x_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos___boxed(lean_object* v_s_2247_, lean_object* v_pos_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_String_Pos_Raw_offsetOfPos(v_s_2247_, v_pos_2248_);
lean_dec(v_pos_2248_);
lean_dec_ref(v_s_2247_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos(lean_object* v_s_2250_, lean_object* v_pos_2251_){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2252_ = lean_unsigned_to_nat(0u);
v___x_2253_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2250_, v_pos_2251_, v___x_2252_, v___x_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos___boxed(lean_object* v_s_2254_, lean_object* v_pos_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_String_offsetOfPos(v_s_2254_, v_pos_2255_);
lean_dec(v_pos_2255_);
lean_dec_ref(v_s_2254_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* lean_string_offsetofpos(lean_object* v_s_2257_, lean_object* v_pos_2258_){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2259_ = lean_unsigned_to_nat(0u);
v___x_2260_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2257_, v_pos_2258_, v___x_2259_, v___x_2259_);
lean_dec(v_pos_2258_);
lean_dec_ref(v_s_2257_);
return v___x_2260_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(lean_object* v_s1_2261_, lean_object* v_s2_2262_, lean_object* v_off1_2263_, lean_object* v_off2_2264_, lean_object* v_stop1_2265_){
_start:
{
lean_object* v___y_2267_; lean_object* v___y_2268_; uint8_t v___x_2271_; 
v___x_2271_ = lean_nat_dec_lt(v_off1_2263_, v_stop1_2265_);
if (v___x_2271_ == 0)
{
uint8_t v___x_2272_; 
lean_dec(v_off2_2264_);
lean_dec(v_off1_2263_);
v___x_2272_ = 1;
return v___x_2272_;
}
else
{
uint32_t v_c_u2081_2273_; uint32_t v_c_u2082_2274_; lean_object* v___y_2276_; uint8_t v___x_2288_; 
v_c_u2081_2273_ = lean_string_utf8_get(v_s1_2261_, v_off1_2263_);
v_c_u2082_2274_ = lean_string_utf8_get(v_s2_2262_, v_off2_2264_);
v___x_2288_ = lean_uint32_dec_eq(v_c_u2081_2273_, v_c_u2082_2274_);
if (v___x_2288_ == 0)
{
lean_dec(v_off2_2264_);
lean_dec(v_off1_2263_);
return v___x_2288_;
}
else
{
uint32_t v___x_2289_; uint8_t v___x_2290_; 
v___x_2289_ = 127;
v___x_2290_ = lean_uint32_dec_le(v_c_u2081_2273_, v___x_2289_);
if (v___x_2290_ == 0)
{
uint32_t v___x_2291_; uint8_t v___x_2292_; 
v___x_2291_ = 2047;
v___x_2292_ = lean_uint32_dec_le(v_c_u2081_2273_, v___x_2291_);
if (v___x_2292_ == 0)
{
uint32_t v___x_2293_; uint8_t v___x_2294_; 
v___x_2293_ = 65535;
v___x_2294_ = lean_uint32_dec_le(v_c_u2081_2273_, v___x_2293_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; 
v___x_2295_ = lean_unsigned_to_nat(4u);
v___y_2276_ = v___x_2295_;
goto v___jp_2275_;
}
else
{
lean_object* v___x_2296_; 
v___x_2296_ = lean_unsigned_to_nat(3u);
v___y_2276_ = v___x_2296_;
goto v___jp_2275_;
}
}
else
{
lean_object* v___x_2297_; 
v___x_2297_ = lean_unsigned_to_nat(2u);
v___y_2276_ = v___x_2297_;
goto v___jp_2275_;
}
}
else
{
lean_object* v___x_2298_; 
v___x_2298_ = lean_unsigned_to_nat(1u);
v___y_2276_ = v___x_2298_;
goto v___jp_2275_;
}
}
v___jp_2275_:
{
lean_object* v___x_2277_; uint32_t v___x_2278_; uint8_t v___x_2279_; 
v___x_2277_ = lean_nat_add(v_off1_2263_, v___y_2276_);
lean_dec(v_off1_2263_);
v___x_2278_ = 127;
v___x_2279_ = lean_uint32_dec_le(v_c_u2082_2274_, v___x_2278_);
if (v___x_2279_ == 0)
{
uint32_t v___x_2280_; uint8_t v___x_2281_; 
v___x_2280_ = 2047;
v___x_2281_ = lean_uint32_dec_le(v_c_u2082_2274_, v___x_2280_);
if (v___x_2281_ == 0)
{
uint32_t v___x_2282_; uint8_t v___x_2283_; 
v___x_2282_ = 65535;
v___x_2283_ = lean_uint32_dec_le(v_c_u2082_2274_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; 
v___x_2284_ = lean_unsigned_to_nat(4u);
v___y_2267_ = v___x_2277_;
v___y_2268_ = v___x_2284_;
goto v___jp_2266_;
}
else
{
lean_object* v___x_2285_; 
v___x_2285_ = lean_unsigned_to_nat(3u);
v___y_2267_ = v___x_2277_;
v___y_2268_ = v___x_2285_;
goto v___jp_2266_;
}
}
else
{
lean_object* v___x_2286_; 
v___x_2286_ = lean_unsigned_to_nat(2u);
v___y_2267_ = v___x_2277_;
v___y_2268_ = v___x_2286_;
goto v___jp_2266_;
}
}
else
{
lean_object* v___x_2287_; 
v___x_2287_ = lean_unsigned_to_nat(1u);
v___y_2267_ = v___x_2277_;
v___y_2268_ = v___x_2287_;
goto v___jp_2266_;
}
}
}
v___jp_2266_:
{
lean_object* v___x_2269_; 
v___x_2269_ = lean_nat_add(v_off2_2264_, v___y_2268_);
lean_dec(v_off2_2264_);
v_off1_2263_ = v___y_2267_;
v_off2_2264_ = v___x_2269_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop___boxed(lean_object* v_s1_2299_, lean_object* v_s2_2300_, lean_object* v_off1_2301_, lean_object* v_off2_2302_, lean_object* v_stop1_2303_){
_start:
{
uint8_t v_res_2304_; lean_object* v_r_2305_; 
v_res_2304_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2299_, v_s2_2300_, v_off1_2301_, v_off2_2302_, v_stop1_2303_);
lean_dec(v_stop1_2303_);
lean_dec_ref(v_s2_2300_);
lean_dec_ref(v_s1_2299_);
v_r_2305_ = lean_box(v_res_2304_);
return v_r_2305_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_substrEq(lean_object* v_s1_2306_, lean_object* v_pos1_2307_, lean_object* v_s2_2308_, lean_object* v_pos2_2309_, lean_object* v_sz_2310_){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; uint8_t v___x_2313_; 
v___x_2311_ = lean_nat_add(v_pos1_2307_, v_sz_2310_);
v___x_2312_ = lean_string_utf8_byte_size(v_s1_2306_);
v___x_2313_ = lean_nat_dec_le(v___x_2311_, v___x_2312_);
if (v___x_2313_ == 0)
{
lean_dec(v___x_2311_);
lean_dec(v_pos2_2309_);
lean_dec(v_pos1_2307_);
return v___x_2313_;
}
else
{
lean_object* v___x_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2314_ = lean_nat_add(v_pos2_2309_, v_sz_2310_);
v___x_2315_ = lean_string_utf8_byte_size(v_s2_2308_);
v___x_2316_ = lean_nat_dec_le(v___x_2314_, v___x_2315_);
lean_dec(v___x_2314_);
if (v___x_2316_ == 0)
{
lean_dec(v___x_2311_);
lean_dec(v_pos2_2309_);
lean_dec(v_pos1_2307_);
return v___x_2316_;
}
else
{
uint8_t v___x_2317_; 
v___x_2317_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2306_, v_s2_2308_, v_pos1_2307_, v_pos2_2309_, v___x_2311_);
lean_dec(v___x_2311_);
return v___x_2317_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_substrEq___boxed(lean_object* v_s1_2318_, lean_object* v_pos1_2319_, lean_object* v_s2_2320_, lean_object* v_pos2_2321_, lean_object* v_sz_2322_){
_start:
{
uint8_t v_res_2323_; lean_object* v_r_2324_; 
v_res_2323_ = l_String_Pos_Raw_substrEq(v_s1_2318_, v_pos1_2319_, v_s2_2320_, v_pos2_2321_, v_sz_2322_);
lean_dec(v_sz_2322_);
lean_dec_ref(v_s2_2320_);
lean_dec_ref(v_s1_2318_);
v_r_2324_ = lean_box(v_res_2323_);
return v_r_2324_;
}
}
LEAN_EXPORT uint8_t l_String_substrEq(lean_object* v_s1_2325_, lean_object* v_pos1_2326_, lean_object* v_s2_2327_, lean_object* v_pos2_2328_, lean_object* v_sz_2329_){
_start:
{
uint8_t v___x_2330_; 
v___x_2330_ = l_String_Pos_Raw_substrEq(v_s1_2325_, v_pos1_2326_, v_s2_2327_, v_pos2_2328_, v_sz_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_String_substrEq___boxed(lean_object* v_s1_2331_, lean_object* v_pos1_2332_, lean_object* v_s2_2333_, lean_object* v_pos2_2334_, lean_object* v_sz_2335_){
_start:
{
uint8_t v_res_2336_; lean_object* v_r_2337_; 
v_res_2336_ = l_String_substrEq(v_s1_2331_, v_pos1_2332_, v_s2_2333_, v_pos2_2334_, v_sz_2335_);
lean_dec(v_sz_2335_);
lean_dec_ref(v_s2_2333_);
lean_dec_ref(v_s1_2331_);
v_r_2337_ = lean_box(v_res_2336_);
return v_r_2337_;
}
}
lean_object* runtime_initialize_Init_Data_String_Decode(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Decode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1 = _init_l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1();
lean_mark_persistent(l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Decode(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Decode(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
