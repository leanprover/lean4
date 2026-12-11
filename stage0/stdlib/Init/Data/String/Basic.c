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
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_ByteArray_utf8Decode_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteArray_utf8Decode_x3f___closed__0 = (const lean_object*)&l_ByteArray_utf8Decode_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8___boxed(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter___redArg(lean_object* v_x_158_, lean_object* v_h__1_159_, lean_object* v_h__2_160_){
_start:
{
if (lean_obj_tag(v_x_158_) == 0)
{
lean_object* v___x_161_; 
lean_dec(v_h__2_160_);
v___x_161_ = lean_apply_1(v_h__1_159_, lean_box(0));
return v___x_161_;
}
else
{
lean_object* v_val_162_; lean_object* v___x_163_; 
lean_dec(v_h__1_159_);
v_val_162_ = lean_ctor_get(v_x_158_, 0);
lean_inc(v_val_162_);
lean_dec_ref_known(v_x_158_, 1);
v___x_163_ = lean_apply_2(v_h__2_160_, v_val_162_, lean_box(0));
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_utf8Decode_x3f_go_match__1_splitter(lean_object* v_motive_164_, lean_object* v_x_165_, lean_object* v_h__1_166_, lean_object* v_h__2_167_){
_start:
{
if (lean_obj_tag(v_x_165_) == 0)
{
lean_object* v___x_168_; 
lean_dec(v_h__2_167_);
v___x_168_ = lean_apply_1(v_h__1_166_, lean_box(0));
return v___x_168_;
}
else
{
lean_object* v_val_169_; lean_object* v___x_170_; 
lean_dec(v_h__1_166_);
v_val_169_ = lean_ctor_get(v_x_165_, 0);
lean_inc(v_val_169_);
lean_dec_ref_known(v_x_165_, 1);
v___x_170_ = lean_apply_2(v_h__2_167_, v_val_169_, lean_box(0));
return v___x_170_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f(lean_object* v_b_173_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_174_ = lean_unsigned_to_nat(0u);
v___x_175_ = ((lean_object*)(l_ByteArray_utf8Decode_x3f___closed__0));
v___x_176_ = l_ByteArray_utf8Decode_x3f_go___redArg(v_b_173_, v___x_174_, v___x_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_utf8Decode_x3f___boxed(lean_object* v_b_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_ByteArray_utf8Decode_x3f(v_b_177_);
lean_dec_ref(v_b_177_);
return v_res_178_;
}
}
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go___redArg(lean_object* v_b_179_, lean_object* v_i_180_){
_start:
{
lean_object* v___y_182_; uint8_t v___y_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = lean_byte_array_size(v_b_179_);
v___x_205_ = lean_nat_dec_lt(v_i_180_, v___x_204_);
if (v___x_205_ == 0)
{
uint8_t v___x_206_; 
lean_dec(v_i_180_);
v___x_206_ = 1;
return v___x_206_;
}
else
{
uint8_t v___x_207_; uint8_t v___x_208_; uint8_t v___x_209_; uint8_t v___x_210_; uint8_t v___x_211_; 
v___x_207_ = lean_byte_array_fget(v_b_179_, v_i_180_);
v___x_208_ = 128;
v___x_209_ = lean_uint8_land(v___x_207_, v___x_208_);
v___x_210_ = 0;
v___x_211_ = lean_uint8_dec_eq(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
uint8_t v___x_212_; uint8_t v___x_213_; uint8_t v___x_214_; uint8_t v___x_215_; 
v___x_212_ = 224;
v___x_213_ = lean_uint8_land(v___x_207_, v___x_212_);
v___x_214_ = 192;
v___x_215_ = lean_uint8_dec_eq(v___x_213_, v___x_214_);
if (v___x_215_ == 0)
{
uint8_t v___x_216_; uint8_t v___x_217_; uint8_t v___x_218_; 
v___x_216_ = 240;
v___x_217_ = lean_uint8_land(v___x_207_, v___x_216_);
v___x_218_ = lean_uint8_dec_eq(v___x_217_, v___x_212_);
if (v___x_218_ == 0)
{
uint8_t v___x_219_; uint8_t v___x_220_; uint8_t v___x_221_; 
v___x_219_ = 248;
v___x_220_ = lean_uint8_land(v___x_207_, v___x_219_);
v___x_221_ = lean_uint8_dec_eq(v___x_220_, v___x_216_);
if (v___x_221_ == 0)
{
lean_dec(v_i_180_);
return v___x_221_;
}
else
{
lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_222_ = lean_unsigned_to_nat(3u);
v___x_223_ = lean_nat_add(v_i_180_, v___x_222_);
v___x_224_ = lean_nat_dec_lt(v___x_223_, v___x_204_);
if (v___x_224_ == 0)
{
lean_dec(v___x_223_);
lean_dec(v_i_180_);
return v___x_224_;
}
else
{
lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; uint8_t v___x_228_; uint8_t v___x_229_; 
v___x_225_ = lean_unsigned_to_nat(1u);
v___x_226_ = lean_nat_add(v_i_180_, v___x_225_);
v___x_227_ = lean_byte_array_fget(v_b_179_, v___x_226_);
lean_dec(v___x_226_);
v___x_228_ = lean_uint8_land(v___x_227_, v___x_214_);
v___x_229_ = lean_uint8_dec_eq(v___x_228_, v___x_208_);
if (v___x_229_ == 0)
{
lean_dec(v___x_223_);
lean_dec(v_i_180_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; uint8_t v___x_233_; uint8_t v___x_234_; 
v___x_230_ = lean_unsigned_to_nat(2u);
v___x_231_ = lean_nat_add(v_i_180_, v___x_230_);
v___x_232_ = lean_byte_array_fget(v_b_179_, v___x_231_);
lean_dec(v___x_231_);
v___x_233_ = lean_uint8_land(v___x_232_, v___x_214_);
v___x_234_ = lean_uint8_dec_eq(v___x_233_, v___x_208_);
if (v___x_234_ == 0)
{
lean_dec(v___x_223_);
lean_dec(v_i_180_);
return v___x_218_;
}
else
{
uint8_t v___x_235_; uint8_t v___x_236_; uint8_t v___x_237_; 
v___x_235_ = lean_byte_array_fget(v_b_179_, v___x_223_);
lean_dec(v___x_223_);
v___x_236_ = lean_uint8_land(v___x_235_, v___x_214_);
v___x_237_ = lean_uint8_dec_eq(v___x_236_, v___x_208_);
if (v___x_237_ == 0)
{
lean_dec(v_i_180_);
return v___x_218_;
}
else
{
uint8_t v___x_238_; uint8_t v_b_u2080_239_; uint8_t v___x_240_; uint8_t v_b_u2081_241_; uint8_t v_b_u2082_242_; uint8_t v_b_u2083_243_; uint32_t v___x_244_; uint32_t v___x_245_; uint32_t v___x_246_; uint32_t v___x_247_; uint32_t v___x_248_; uint32_t v___x_249_; uint32_t v___x_250_; uint32_t v___x_251_; uint32_t v___x_252_; uint32_t v___x_253_; uint32_t v___x_254_; uint32_t v___x_255_; uint32_t v_r_256_; uint32_t v___x_257_; uint8_t v___x_258_; 
v___x_238_ = 7;
v_b_u2080_239_ = lean_uint8_land(v___x_207_, v___x_238_);
v___x_240_ = 63;
v_b_u2081_241_ = lean_uint8_land(v___x_227_, v___x_240_);
v_b_u2082_242_ = lean_uint8_land(v___x_232_, v___x_240_);
v_b_u2083_243_ = lean_uint8_land(v___x_235_, v___x_240_);
v___x_244_ = lean_uint8_to_uint32(v_b_u2080_239_);
v___x_245_ = 18;
v___x_246_ = lean_uint32_shift_left(v___x_244_, v___x_245_);
v___x_247_ = lean_uint8_to_uint32(v_b_u2081_241_);
v___x_248_ = 12;
v___x_249_ = lean_uint32_shift_left(v___x_247_, v___x_248_);
v___x_250_ = lean_uint32_lor(v___x_246_, v___x_249_);
v___x_251_ = lean_uint8_to_uint32(v_b_u2082_242_);
v___x_252_ = 6;
v___x_253_ = lean_uint32_shift_left(v___x_251_, v___x_252_);
v___x_254_ = lean_uint32_lor(v___x_250_, v___x_253_);
v___x_255_ = lean_uint8_to_uint32(v_b_u2083_243_);
v_r_256_ = lean_uint32_lor(v___x_254_, v___x_255_);
v___x_257_ = 65536;
v___x_258_ = lean_uint32_dec_le(v___x_257_, v_r_256_);
if (v___x_258_ == 0)
{
lean_dec(v_i_180_);
return v___x_218_;
}
else
{
uint32_t v___x_259_; uint8_t v___x_260_; 
v___x_259_ = 1114111;
v___x_260_ = lean_uint32_dec_le(v_r_256_, v___x_259_);
v___y_203_ = v___x_260_;
goto v___jp_202_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_unsigned_to_nat(2u);
v___x_262_ = lean_nat_add(v_i_180_, v___x_261_);
v___x_263_ = lean_nat_dec_lt(v___x_262_, v___x_204_);
if (v___x_263_ == 0)
{
lean_dec(v___x_262_);
lean_dec(v_i_180_);
return v___x_263_;
}
else
{
lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; uint8_t v___x_267_; uint8_t v___x_268_; 
v___x_264_ = lean_unsigned_to_nat(1u);
v___x_265_ = lean_nat_add(v_i_180_, v___x_264_);
v___x_266_ = lean_byte_array_fget(v_b_179_, v___x_265_);
lean_dec(v___x_265_);
v___x_267_ = lean_uint8_land(v___x_266_, v___x_214_);
v___x_268_ = lean_uint8_dec_eq(v___x_267_, v___x_208_);
if (v___x_268_ == 0)
{
lean_dec(v___x_262_);
lean_dec(v_i_180_);
return v___x_268_;
}
else
{
uint8_t v___x_269_; uint8_t v___x_270_; uint8_t v___x_271_; 
v___x_269_ = lean_byte_array_fget(v_b_179_, v___x_262_);
lean_dec(v___x_262_);
v___x_270_ = lean_uint8_land(v___x_269_, v___x_214_);
v___x_271_ = lean_uint8_dec_eq(v___x_270_, v___x_208_);
if (v___x_271_ == 0)
{
lean_dec(v_i_180_);
return v___x_215_;
}
else
{
uint8_t v___x_272_; uint8_t v_b_u2080_273_; uint8_t v___x_274_; uint8_t v_b_u2081_275_; uint8_t v_b_u2082_276_; uint32_t v___x_277_; uint32_t v___x_278_; uint32_t v___x_279_; uint32_t v___x_280_; uint32_t v___x_281_; uint32_t v___x_282_; uint32_t v___x_283_; uint32_t v___x_284_; uint32_t v_r_285_; uint32_t v___x_286_; uint8_t v___x_287_; 
v___x_272_ = 15;
v_b_u2080_273_ = lean_uint8_land(v___x_207_, v___x_272_);
v___x_274_ = 63;
v_b_u2081_275_ = lean_uint8_land(v___x_266_, v___x_274_);
v_b_u2082_276_ = lean_uint8_land(v___x_269_, v___x_274_);
v___x_277_ = lean_uint8_to_uint32(v_b_u2080_273_);
v___x_278_ = 12;
v___x_279_ = lean_uint32_shift_left(v___x_277_, v___x_278_);
v___x_280_ = lean_uint8_to_uint32(v_b_u2081_275_);
v___x_281_ = 6;
v___x_282_ = lean_uint32_shift_left(v___x_280_, v___x_281_);
v___x_283_ = lean_uint32_lor(v___x_279_, v___x_282_);
v___x_284_ = lean_uint8_to_uint32(v_b_u2082_276_);
v_r_285_ = lean_uint32_lor(v___x_283_, v___x_284_);
v___x_286_ = 2048;
v___x_287_ = lean_uint32_dec_le(v___x_286_, v_r_285_);
if (v___x_287_ == 0)
{
lean_dec(v_i_180_);
return v___x_215_;
}
else
{
uint32_t v___x_288_; uint8_t v___x_289_; 
v___x_288_ = 55296;
v___x_289_ = lean_uint32_dec_lt(v_r_285_, v___x_288_);
if (v___x_289_ == 0)
{
uint32_t v___x_290_; uint8_t v___x_291_; 
v___x_290_ = 57343;
v___x_291_ = lean_uint32_dec_lt(v___x_290_, v_r_285_);
v___y_203_ = v___x_291_;
goto v___jp_202_;
}
else
{
goto v___jp_185_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_292_ = lean_unsigned_to_nat(1u);
v___x_293_ = lean_nat_add(v_i_180_, v___x_292_);
v___x_294_ = lean_nat_dec_lt(v___x_293_, v___x_204_);
if (v___x_294_ == 0)
{
lean_dec(v___x_293_);
lean_dec(v_i_180_);
return v___x_294_;
}
else
{
uint8_t v___x_295_; uint8_t v___x_296_; uint8_t v___x_297_; 
v___x_295_ = lean_byte_array_fget(v_b_179_, v___x_293_);
lean_dec(v___x_293_);
v___x_296_ = lean_uint8_land(v___x_295_, v___x_214_);
v___x_297_ = lean_uint8_dec_eq(v___x_296_, v___x_208_);
if (v___x_297_ == 0)
{
lean_dec(v_i_180_);
return v___x_297_;
}
else
{
uint8_t v___x_298_; uint8_t v_b_u2080_299_; uint8_t v___x_300_; uint8_t v_b_u2081_301_; uint32_t v___x_302_; uint32_t v___x_303_; uint32_t v___x_304_; uint32_t v___x_305_; uint32_t v_r_306_; uint32_t v___x_307_; uint8_t v___x_308_; 
v___x_298_ = 31;
v_b_u2080_299_ = lean_uint8_land(v___x_207_, v___x_298_);
v___x_300_ = 63;
v_b_u2081_301_ = lean_uint8_land(v___x_295_, v___x_300_);
v___x_302_ = lean_uint8_to_uint32(v_b_u2080_299_);
v___x_303_ = 6;
v___x_304_ = lean_uint32_shift_left(v___x_302_, v___x_303_);
v___x_305_ = lean_uint8_to_uint32(v_b_u2081_301_);
v_r_306_ = lean_uint32_lor(v___x_304_, v___x_305_);
v___x_307_ = 128;
v___x_308_ = lean_uint32_dec_le(v___x_307_, v_r_306_);
v___y_203_ = v___x_308_;
goto v___jp_202_;
}
}
}
}
else
{
goto v___jp_185_;
}
}
v___jp_181_:
{
lean_object* v___x_183_; 
v___x_183_ = lean_nat_add(v_i_180_, v___y_182_);
lean_dec(v_i_180_);
v_i_180_ = v___x_183_;
goto _start;
}
v___jp_185_:
{
uint8_t v___x_186_; uint8_t v___x_187_; uint8_t v___x_188_; uint8_t v___x_189_; uint8_t v___x_190_; 
v___x_186_ = lean_byte_array_fget(v_b_179_, v_i_180_);
v___x_187_ = 128;
v___x_188_ = lean_uint8_land(v___x_186_, v___x_187_);
v___x_189_ = 0;
v___x_190_ = lean_uint8_dec_eq(v___x_188_, v___x_189_);
if (v___x_190_ == 0)
{
uint8_t v___x_191_; uint8_t v___x_192_; uint8_t v___x_193_; uint8_t v___x_194_; 
v___x_191_ = 224;
v___x_192_ = lean_uint8_land(v___x_186_, v___x_191_);
v___x_193_ = 192;
v___x_194_ = lean_uint8_dec_eq(v___x_192_, v___x_193_);
if (v___x_194_ == 0)
{
uint8_t v___x_195_; uint8_t v___x_196_; uint8_t v___x_197_; 
v___x_195_ = 240;
v___x_196_ = lean_uint8_land(v___x_186_, v___x_195_);
v___x_197_ = lean_uint8_dec_eq(v___x_196_, v___x_191_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
v___x_198_ = lean_unsigned_to_nat(4u);
v___y_182_ = v___x_198_;
goto v___jp_181_;
}
else
{
lean_object* v___x_199_; 
v___x_199_ = lean_unsigned_to_nat(3u);
v___y_182_ = v___x_199_;
goto v___jp_181_;
}
}
else
{
lean_object* v___x_200_; 
v___x_200_ = lean_unsigned_to_nat(2u);
v___y_182_ = v___x_200_;
goto v___jp_181_;
}
}
else
{
lean_object* v___x_201_; 
v___x_201_ = lean_unsigned_to_nat(1u);
v___y_182_ = v___x_201_;
goto v___jp_181_;
}
}
v___jp_202_:
{
if (v___y_203_ == 0)
{
lean_dec(v_i_180_);
return v___y_203_;
}
else
{
goto v___jp_185_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___redArg___boxed(lean_object* v_b_309_, lean_object* v_i_310_){
_start:
{
uint8_t v_res_311_; lean_object* v_r_312_; 
v_res_311_ = l_ByteArray_validateUTF8_go___redArg(v_b_309_, v_i_310_);
lean_dec_ref(v_b_309_);
v_r_312_ = lean_box(v_res_311_);
return v_r_312_;
}
}
LEAN_EXPORT uint8_t l_ByteArray_validateUTF8_go(lean_object* v_b_313_, lean_object* v_i_314_, lean_object* v_hi_315_){
_start:
{
uint8_t v___x_316_; 
v___x_316_ = l_ByteArray_validateUTF8_go___redArg(v_b_313_, v_i_314_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8_go___boxed(lean_object* v_b_317_, lean_object* v_i_318_, lean_object* v_hi_319_){
_start:
{
uint8_t v_res_320_; lean_object* v_r_321_; 
v_res_320_ = l_ByteArray_validateUTF8_go(v_b_317_, v_i_318_, v_hi_319_);
lean_dec_ref(v_b_317_);
v_r_321_ = lean_box(v_res_320_);
return v_r_321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(uint8_t v_x_322_, lean_object* v_h__1_323_, lean_object* v_h__2_324_){
_start:
{
if (v_x_322_ == 0)
{
lean_object* v___x_325_; 
lean_dec(v_h__2_324_);
v___x_325_ = lean_apply_1(v_h__1_323_, lean_box(0));
return v___x_325_;
}
else
{
lean_object* v___x_326_; 
lean_dec(v_h__1_323_);
v___x_326_ = lean_apply_1(v_h__2_324_, lean_box(0));
return v___x_326_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg___boxed(lean_object* v_x_327_, lean_object* v_h__1_328_, lean_object* v_h__2_329_){
_start:
{
uint8_t v_x_26__boxed_330_; lean_object* v_res_331_; 
v_x_26__boxed_330_ = lean_unbox(v_x_327_);
v_res_331_ = l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___redArg(v_x_26__boxed_330_, v_h__1_328_, v_h__2_329_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(lean_object* v_motive_332_, uint8_t v_x_333_, lean_object* v_h__1_334_, lean_object* v_h__2_335_){
_start:
{
if (v_x_333_ == 0)
{
lean_object* v___x_336_; 
lean_dec(v_h__2_335_);
v___x_336_ = lean_apply_1(v_h__1_334_, lean_box(0));
return v___x_336_;
}
else
{
lean_object* v___x_337_; 
lean_dec(v_h__1_334_);
v___x_337_ = lean_apply_1(v_h__2_335_, lean_box(0));
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter___boxed(lean_object* v_motive_338_, lean_object* v_x_339_, lean_object* v_h__1_340_, lean_object* v_h__2_341_){
_start:
{
uint8_t v_x_33__boxed_342_; lean_object* v_res_343_; 
v_x_33__boxed_342_ = lean_unbox(v_x_339_);
v_res_343_ = l___private_Init_Data_String_Basic_0__ByteArray_validateUTF8_go_match__1_splitter(v_motive_338_, v_x_33__boxed_342_, v_h__1_340_, v_h__2_341_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_validateUTF8___boxed(lean_object* v_b_345_){
_start:
{
uint8_t v_res_346_; lean_object* v_r_347_; 
v_res_346_ = lean_string_validate_utf8(v_b_345_);
lean_dec_ref(v_b_345_);
v_r_347_ = lean_box(v_res_346_);
return v_r_347_;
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
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValid___boxed(lean_object* v_s_382_, lean_object* v_p_383_){
_start:
{
uint8_t v_res_384_; lean_object* v_r_385_; 
v_res_384_ = lean_string_is_valid_pos(v_s_382_, v_p_383_);
lean_dec(v_p_383_);
lean_dec_ref(v_s_382_);
v_r_385_ = lean_box(v_res_384_);
return v_r_385_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValid(lean_object* v_s_386_, lean_object* v_p_387_){
_start:
{
uint8_t v___x_388_; 
v___x_388_ = lean_string_is_valid_pos(v_s_386_, v_p_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValid___boxed(lean_object* v_s_389_, lean_object* v_p_390_){
_start:
{
uint8_t v_res_391_; lean_object* v_r_392_; 
v_res_391_ = l_String_instDecidableIsValid(v_s_389_, v_p_390_);
lean_dec(v_p_390_);
lean_dec_ref(v_s_389_);
v_r_392_ = lean_box(v_res_391_);
return v_r_392_;
}
}
LEAN_EXPORT lean_object* l_String_extract___boxed(lean_object* v_s_396_, lean_object* v_b_397_, lean_object* v_e_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = lean_string_utf8_extract_fast(v_s_396_, v_b_397_, v_e_398_);
lean_dec(v_e_398_);
lean_dec(v_b_397_);
lean_dec_ref(v_s_396_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract(lean_object* v_s_400_, lean_object* v_b_401_, lean_object* v_e_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = lean_string_utf8_extract_fast(v_s_400_, v_b_401_, v_e_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract___boxed(lean_object* v_s_404_, lean_object* v_b_405_, lean_object* v_e_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_String_Pos_extract(v_s_404_, v_b_405_, v_e_406_);
lean_dec(v_e_406_);
lean_dec(v_b_405_);
lean_dec_ref(v_s_404_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy(lean_object* v_s_408_){
_start:
{
lean_object* v_str_409_; lean_object* v_startInclusive_410_; lean_object* v_endExclusive_411_; lean_object* v___x_412_; 
v_str_409_ = lean_ctor_get(v_s_408_, 0);
v_startInclusive_410_ = lean_ctor_get(v_s_408_, 1);
v_endExclusive_411_ = lean_ctor_get(v_s_408_, 2);
v___x_412_ = lean_string_utf8_extract_fast(v_str_409_, v_startInclusive_410_, v_endExclusive_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy___boxed(lean_object* v_s_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_String_Slice_copy(v_s_413_);
lean_dec_ref(v_s_413_);
return v_res_414_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_isValidForSlice(lean_object* v_s_415_, lean_object* v_p_416_){
_start:
{
lean_object* v_str_417_; lean_object* v_startInclusive_418_; lean_object* v_endExclusive_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v_str_417_ = lean_ctor_get(v_s_415_, 0);
v_startInclusive_418_ = lean_ctor_get(v_s_415_, 1);
v_endExclusive_419_ = lean_ctor_get(v_s_415_, 2);
v___x_420_ = lean_nat_sub(v_endExclusive_419_, v_startInclusive_418_);
v___x_421_ = lean_unsigned_to_nat(1u);
v___x_422_ = lean_nat_add(v_p_416_, v___x_421_);
v___x_423_ = lean_nat_dec_le(v___x_422_, v___x_420_);
lean_dec(v___x_422_);
if (v___x_423_ == 0)
{
uint8_t v_decide_424_; 
v_decide_424_ = lean_nat_dec_eq(v_p_416_, v___x_420_);
lean_dec(v___x_420_);
return v_decide_424_;
}
else
{
lean_object* v___x_425_; uint8_t v___x_426_; uint8_t v___x_427_; uint8_t v___x_428_; uint8_t v___x_429_; uint8_t v___x_430_; 
lean_dec(v___x_420_);
v___x_425_ = lean_nat_add(v_startInclusive_418_, v_p_416_);
v___x_426_ = lean_string_get_byte_fast(v_str_417_, v___x_425_);
v___x_427_ = 128;
v___x_428_ = lean_uint8_land(v___x_426_, v___x_427_);
v___x_429_ = 0;
v___x_430_ = lean_uint8_dec_eq(v___x_428_, v___x_429_);
if (v___x_430_ == 0)
{
uint8_t v___x_431_; uint8_t v___x_432_; uint8_t v___x_433_; uint8_t v___x_434_; 
v___x_431_ = 224;
v___x_432_ = lean_uint8_land(v___x_426_, v___x_431_);
v___x_433_ = 192;
v___x_434_ = lean_uint8_dec_eq(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
uint8_t v___x_435_; uint8_t v___x_436_; uint8_t v___x_437_; 
v___x_435_ = 240;
v___x_436_ = lean_uint8_land(v___x_426_, v___x_435_);
v___x_437_ = lean_uint8_dec_eq(v___x_436_, v___x_431_);
if (v___x_437_ == 0)
{
uint8_t v___x_438_; uint8_t v___x_439_; uint8_t v___x_440_; 
v___x_438_ = 248;
v___x_439_ = lean_uint8_land(v___x_426_, v___x_438_);
v___x_440_ = lean_uint8_dec_eq(v___x_439_, v___x_435_);
return v___x_440_;
}
else
{
return v___x_437_;
}
}
else
{
return v___x_434_;
}
}
else
{
return v___x_430_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValidForSlice___boxed(lean_object* v_s_441_, lean_object* v_p_442_){
_start:
{
uint8_t v_res_443_; lean_object* v_r_444_; 
v_res_443_ = l_String_Pos_Raw_isValidForSlice(v_s_441_, v_p_442_);
lean_dec(v_p_442_);
lean_dec_ref(v_s_441_);
v_r_444_ = lean_box(v_res_443_);
return v_r_444_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValidForSlice(lean_object* v_s_445_, lean_object* v_p_446_){
_start:
{
uint8_t v___x_447_; 
v___x_447_ = l_String_Pos_Raw_isValidForSlice(v_s_445_, v_p_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValidForSlice___boxed(lean_object* v_s_448_, lean_object* v_p_449_){
_start:
{
uint8_t v_res_450_; lean_object* v_r_451_; 
v_res_450_ = l_String_instDecidableIsValidForSlice(v_s_448_, v_p_449_);
lean_dec(v_p_449_);
lean_dec_ref(v_s_448_);
v_r_451_ = lean_box(v_res_450_);
return v_r_451_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str(lean_object* v_s_452_, lean_object* v_pos_453_){
_start:
{
lean_object* v_startInclusive_454_; lean_object* v___x_455_; 
v_startInclusive_454_ = lean_ctor_get(v_s_452_, 1);
v___x_455_ = lean_nat_add(v_startInclusive_454_, v_pos_453_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str___boxed(lean_object* v_s_456_, lean_object* v_pos_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_String_Slice_Pos_str(v_s_456_, v_pos_457_);
lean_dec(v_pos_457_);
lean_dec_ref(v_s_456_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg(lean_object* v_s_459_, lean_object* v_pos_460_){
_start:
{
lean_object* v_startInclusive_461_; lean_object* v___x_462_; 
v_startInclusive_461_ = lean_ctor_get(v_s_459_, 1);
v___x_462_ = lean_nat_sub(v_pos_460_, v_startInclusive_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg___boxed(lean_object* v_s_463_, lean_object* v_pos_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_String_Slice_Pos_ofStr___redArg(v_s_463_, v_pos_464_);
lean_dec(v_pos_464_);
lean_dec_ref(v_s_463_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr(lean_object* v_s_466_, lean_object* v_pos_467_, lean_object* v_h_u2081_468_, lean_object* v_h_u2082_469_){
_start:
{
lean_object* v_startInclusive_470_; lean_object* v___x_471_; 
v_startInclusive_470_ = lean_ctor_get(v_s_466_, 1);
v___x_471_ = lean_nat_sub(v_pos_467_, v_startInclusive_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___boxed(lean_object* v_s_472_, lean_object* v_pos_473_, lean_object* v_h_u2081_474_, lean_object* v_h_u2082_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_String_Slice_Pos_ofStr(v_s_472_, v_pos_473_, v_h_u2081_474_, v_h_u2082_475_);
lean_dec(v_pos_473_);
lean_dec_ref(v_s_472_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom(lean_object* v_s_477_, lean_object* v_pos_478_){
_start:
{
lean_object* v_str_479_; lean_object* v_startInclusive_480_; lean_object* v_endExclusive_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_489_; 
v_str_479_ = lean_ctor_get(v_s_477_, 0);
v_startInclusive_480_ = lean_ctor_get(v_s_477_, 1);
v_endExclusive_481_ = lean_ctor_get(v_s_477_, 2);
v_isSharedCheck_489_ = !lean_is_exclusive(v_s_477_);
if (v_isSharedCheck_489_ == 0)
{
v___x_483_ = v_s_477_;
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_endExclusive_481_);
lean_inc(v_startInclusive_480_);
lean_inc(v_str_479_);
lean_dec(v_s_477_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_485_ = lean_nat_add(v_startInclusive_480_, v_pos_478_);
lean_dec(v_startInclusive_480_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v___x_485_);
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_str_479_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_488_, 2, v_endExclusive_481_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom___boxed(lean_object* v_s_490_, lean_object* v_pos_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_String_Slice_sliceFrom(v_s_490_, v_pos_491_);
lean_dec(v_pos_491_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart(lean_object* v_s_493_, lean_object* v_pos_494_){
_start:
{
lean_object* v_str_495_; lean_object* v_startInclusive_496_; lean_object* v_endExclusive_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_505_; 
v_str_495_ = lean_ctor_get(v_s_493_, 0);
v_startInclusive_496_ = lean_ctor_get(v_s_493_, 1);
v_endExclusive_497_ = lean_ctor_get(v_s_493_, 2);
v_isSharedCheck_505_ = !lean_is_exclusive(v_s_493_);
if (v_isSharedCheck_505_ == 0)
{
v___x_499_ = v_s_493_;
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_endExclusive_497_);
lean_inc(v_startInclusive_496_);
lean_inc(v_str_495_);
lean_dec(v_s_493_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_501_; lean_object* v___x_503_; 
v___x_501_ = lean_nat_add(v_startInclusive_496_, v_pos_494_);
lean_dec(v_startInclusive_496_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 1, v___x_501_);
v___x_503_ = v___x_499_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_str_495_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v_endExclusive_497_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart___boxed(lean_object* v_s_506_, lean_object* v_pos_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_String_Slice_replaceStart(v_s_506_, v_pos_507_);
lean_dec(v_pos_507_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo(lean_object* v_s_509_, lean_object* v_pos_510_){
_start:
{
lean_object* v_str_511_; lean_object* v_startInclusive_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_520_; 
v_str_511_ = lean_ctor_get(v_s_509_, 0);
v_startInclusive_512_ = lean_ctor_get(v_s_509_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v_s_509_);
if (v_isSharedCheck_520_ == 0)
{
lean_object* v_unused_521_; 
v_unused_521_ = lean_ctor_get(v_s_509_, 2);
lean_dec(v_unused_521_);
v___x_514_ = v_s_509_;
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_startInclusive_512_);
lean_inc(v_str_511_);
lean_dec(v_s_509_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_516_ = lean_nat_add(v_startInclusive_512_, v_pos_510_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 2, v___x_516_);
v___x_518_ = v___x_514_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_str_511_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_startInclusive_512_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo___boxed(lean_object* v_s_522_, lean_object* v_pos_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_String_Slice_sliceTo(v_s_522_, v_pos_523_);
lean_dec(v_pos_523_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd(lean_object* v_s_525_, lean_object* v_pos_526_){
_start:
{
lean_object* v_str_527_; lean_object* v_startInclusive_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_536_; 
v_str_527_ = lean_ctor_get(v_s_525_, 0);
v_startInclusive_528_ = lean_ctor_get(v_s_525_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v_s_525_);
if (v_isSharedCheck_536_ == 0)
{
lean_object* v_unused_537_; 
v_unused_537_ = lean_ctor_get(v_s_525_, 2);
lean_dec(v_unused_537_);
v___x_530_ = v_s_525_;
v_isShared_531_ = v_isSharedCheck_536_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_startInclusive_528_);
lean_inc(v_str_527_);
lean_dec(v_s_525_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_536_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; lean_object* v___x_534_; 
v___x_532_ = lean_nat_add(v_startInclusive_528_, v_pos_526_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 2, v___x_532_);
v___x_534_ = v___x_530_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_str_527_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_startInclusive_528_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v___x_532_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd___boxed(lean_object* v_s_538_, lean_object* v_pos_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_String_Slice_replaceEnd(v_s_538_, v_pos_539_);
lean_dec(v_pos_539_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg(lean_object* v_s_541_, lean_object* v_newStart_542_, lean_object* v_newEnd_543_){
_start:
{
lean_object* v_str_544_; lean_object* v_startInclusive_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_554_; 
v_str_544_ = lean_ctor_get(v_s_541_, 0);
v_startInclusive_545_ = lean_ctor_get(v_s_541_, 1);
v_isSharedCheck_554_ = !lean_is_exclusive(v_s_541_);
if (v_isSharedCheck_554_ == 0)
{
lean_object* v_unused_555_; 
v_unused_555_ = lean_ctor_get(v_s_541_, 2);
lean_dec(v_unused_555_);
v___x_547_ = v_s_541_;
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_startInclusive_545_);
lean_inc(v_str_544_);
lean_dec(v_s_541_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_552_; 
v___x_549_ = lean_nat_add(v_startInclusive_545_, v_newStart_542_);
v___x_550_ = lean_nat_add(v_startInclusive_545_, v_newEnd_543_);
lean_dec(v_startInclusive_545_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 2, v___x_550_);
lean_ctor_set(v___x_547_, 1, v___x_549_);
v___x_552_ = v___x_547_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_str_544_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v___x_549_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v___x_550_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg___boxed(lean_object* v_s_556_, lean_object* v_newStart_557_, lean_object* v_newEnd_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_String_Slice_slice___redArg(v_s_556_, v_newStart_557_, v_newEnd_558_);
lean_dec(v_newEnd_558_);
lean_dec(v_newStart_557_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice(lean_object* v_s_560_, lean_object* v_newStart_561_, lean_object* v_newEnd_562_, lean_object* v_h_563_){
_start:
{
lean_object* v_str_564_; lean_object* v_startInclusive_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_574_; 
v_str_564_ = lean_ctor_get(v_s_560_, 0);
v_startInclusive_565_ = lean_ctor_get(v_s_560_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v_s_560_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; 
v_unused_575_ = lean_ctor_get(v_s_560_, 2);
lean_dec(v_unused_575_);
v___x_567_ = v_s_560_;
v_isShared_568_ = v_isSharedCheck_574_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_startInclusive_565_);
lean_inc(v_str_564_);
lean_dec(v_s_560_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_574_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_569_ = lean_nat_add(v_startInclusive_565_, v_newStart_561_);
v___x_570_ = lean_nat_add(v_startInclusive_565_, v_newEnd_562_);
lean_dec(v_startInclusive_565_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 2, v___x_570_);
lean_ctor_set(v___x_567_, 1, v___x_569_);
v___x_572_ = v___x_567_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_str_564_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v___x_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___boxed(lean_object* v_s_576_, lean_object* v_newStart_577_, lean_object* v_newEnd_578_, lean_object* v_h_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_String_Slice_slice(v_s_576_, v_newStart_577_, v_newEnd_578_, v_h_579_);
lean_dec(v_newEnd_578_);
lean_dec(v_newStart_577_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg(lean_object* v_s_581_, lean_object* v_newStart_582_, lean_object* v_newEnd_583_){
_start:
{
lean_object* v_str_584_; lean_object* v_startInclusive_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_594_; 
v_str_584_ = lean_ctor_get(v_s_581_, 0);
v_startInclusive_585_ = lean_ctor_get(v_s_581_, 1);
v_isSharedCheck_594_ = !lean_is_exclusive(v_s_581_);
if (v_isSharedCheck_594_ == 0)
{
lean_object* v_unused_595_; 
v_unused_595_ = lean_ctor_get(v_s_581_, 2);
lean_dec(v_unused_595_);
v___x_587_ = v_s_581_;
v_isShared_588_ = v_isSharedCheck_594_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_startInclusive_585_);
lean_inc(v_str_584_);
lean_dec(v_s_581_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_594_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_592_; 
v___x_589_ = lean_nat_add(v_startInclusive_585_, v_newStart_582_);
v___x_590_ = lean_nat_add(v_startInclusive_585_, v_newEnd_583_);
lean_dec(v_startInclusive_585_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 2, v___x_590_);
lean_ctor_set(v___x_587_, 1, v___x_589_);
v___x_592_ = v___x_587_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_str_584_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v___x_589_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v___x_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg___boxed(lean_object* v_s_596_, lean_object* v_newStart_597_, lean_object* v_newEnd_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_String_Slice_replaceStartEnd___redArg(v_s_596_, v_newStart_597_, v_newEnd_598_);
lean_dec(v_newEnd_598_);
lean_dec(v_newStart_597_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd(lean_object* v_s_600_, lean_object* v_newStart_601_, lean_object* v_newEnd_602_, lean_object* v_h_603_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_String_Slice_replaceStartEnd___redArg(v_s_600_, v_newStart_601_, v_newEnd_602_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___boxed(lean_object* v_s_605_, lean_object* v_newStart_606_, lean_object* v_newEnd_607_, lean_object* v_h_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_String_Slice_replaceStartEnd(v_s_605_, v_newStart_606_, v_newEnd_607_, v_h_608_);
lean_dec(v_newEnd_607_);
lean_dec(v_newStart_606_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f(lean_object* v_s_610_, lean_object* v_newStart_611_, lean_object* v_newEnd_612_){
_start:
{
uint8_t v___x_613_; 
v___x_613_ = lean_nat_dec_le(v_newStart_611_, v_newEnd_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; 
lean_dec_ref(v_s_610_);
v___x_614_ = lean_box(0);
return v___x_614_;
}
else
{
lean_object* v_str_615_; lean_object* v_startInclusive_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_626_; 
v_str_615_ = lean_ctor_get(v_s_610_, 0);
v_startInclusive_616_ = lean_ctor_get(v_s_610_, 1);
v_isSharedCheck_626_ = !lean_is_exclusive(v_s_610_);
if (v_isSharedCheck_626_ == 0)
{
lean_object* v_unused_627_; 
v_unused_627_ = lean_ctor_get(v_s_610_, 2);
lean_dec(v_unused_627_);
v___x_618_ = v_s_610_;
v_isShared_619_ = v_isSharedCheck_626_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_startInclusive_616_);
lean_inc(v_str_615_);
lean_dec(v_s_610_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_626_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_623_; 
v___x_620_ = lean_nat_add(v_startInclusive_616_, v_newStart_611_);
v___x_621_ = lean_nat_add(v_startInclusive_616_, v_newEnd_612_);
lean_dec(v_startInclusive_616_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 2, v___x_621_);
lean_ctor_set(v___x_618_, 1, v___x_620_);
v___x_623_ = v___x_618_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_str_615_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v___x_621_);
v___x_623_ = v_reuseFailAlloc_625_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_624_; 
v___x_624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
return v___x_624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f___boxed(lean_object* v_s_628_, lean_object* v_newStart_629_, lean_object* v_newEnd_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l_String_Slice_slice_x3f(v_s_628_, v_newStart_629_, v_newEnd_630_);
lean_dec(v_newEnd_630_);
lean_dec(v_newStart_629_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_slice_x21_spec__0(lean_object* v_msg_632_){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = l_String_instInhabitedSlice;
v___x_634_ = lean_panic_fn_borrowed(v___x_633_, v_msg_632_);
return v___x_634_;
}
}
static lean_object* _init_l_String_Slice_slice_x21___closed__2(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_637_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_638_ = lean_unsigned_to_nat(4u);
v___x_639_ = lean_unsigned_to_nat(1054u);
v___x_640_ = ((lean_object*)(l_String_Slice_slice_x21___closed__0));
v___x_641_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_642_ = l_mkPanicMessageWithDecl(v___x_641_, v___x_640_, v___x_639_, v___x_638_, v___x_637_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21(lean_object* v_s_643_, lean_object* v_newStart_644_, lean_object* v_newEnd_645_){
_start:
{
uint8_t v___x_646_; 
v___x_646_ = lean_nat_dec_le(v_newStart_644_, v_newEnd_645_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; lean_object* v___x_648_; 
lean_dec_ref(v_s_643_);
v___x_647_ = lean_obj_once(&l_String_Slice_slice_x21___closed__2, &l_String_Slice_slice_x21___closed__2_once, _init_l_String_Slice_slice_x21___closed__2);
v___x_648_ = l_panic___at___00String_Slice_slice_x21_spec__0(v___x_647_);
return v___x_648_;
}
else
{
lean_object* v_str_649_; lean_object* v_startInclusive_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_659_; 
v_str_649_ = lean_ctor_get(v_s_643_, 0);
v_startInclusive_650_ = lean_ctor_get(v_s_643_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v_s_643_);
if (v_isSharedCheck_659_ == 0)
{
lean_object* v_unused_660_; 
v_unused_660_ = lean_ctor_get(v_s_643_, 2);
lean_dec(v_unused_660_);
v___x_652_ = v_s_643_;
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_startInclusive_650_);
lean_inc(v_str_649_);
lean_dec(v_s_643_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_654_ = lean_nat_add(v_startInclusive_650_, v_newStart_644_);
v___x_655_ = lean_nat_add(v_startInclusive_650_, v_newEnd_645_);
lean_dec(v_startInclusive_650_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 2, v___x_655_);
lean_ctor_set(v___x_652_, 1, v___x_654_);
v___x_657_ = v___x_652_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_str_649_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___x_654_);
lean_ctor_set(v_reuseFailAlloc_658_, 2, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21___boxed(lean_object* v_s_661_, lean_object* v_newStart_662_, lean_object* v_newEnd_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l_String_Slice_slice_x21(v_s_661_, v_newStart_662_, v_newEnd_663_);
lean_dec(v_newEnd_663_);
lean_dec(v_newStart_662_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21(lean_object* v_s_665_, lean_object* v_newStart_666_, lean_object* v_newEnd_667_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = l_String_Slice_slice_x21(v_s_665_, v_newStart_666_, v_newEnd_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21___boxed(lean_object* v_s_669_, lean_object* v_newStart_670_, lean_object* v_newEnd_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_String_Slice_replaceStartEnd_x21(v_s_669_, v_newStart_670_, v_newEnd_671_);
lean_dec(v_newEnd_671_);
lean_dec(v_newStart_670_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_String_decodeChar___boxed(lean_object* v_s_676_, lean_object* v_byteIdx_677_, lean_object* v_h_678_){
_start:
{
uint32_t v_res_679_; lean_object* v_r_680_; 
v_res_679_ = lean_string_utf8_get_fast(v_s_676_, v_byteIdx_677_);
lean_dec(v_byteIdx_677_);
lean_dec_ref(v_s_676_);
v_r_680_ = lean_box_uint32(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get___redArg(lean_object* v_s_681_, lean_object* v_pos_682_){
_start:
{
lean_object* v_str_683_; lean_object* v_startInclusive_684_; lean_object* v___x_685_; uint32_t v___x_686_; 
v_str_683_ = lean_ctor_get(v_s_681_, 0);
v_startInclusive_684_ = lean_ctor_get(v_s_681_, 1);
v___x_685_ = lean_nat_add(v_startInclusive_684_, v_pos_682_);
v___x_686_ = lean_string_utf8_get_fast(v_str_683_, v___x_685_);
lean_dec(v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___redArg___boxed(lean_object* v_s_687_, lean_object* v_pos_688_){
_start:
{
uint32_t v_res_689_; lean_object* v_r_690_; 
v_res_689_ = l_String_Slice_Pos_get___redArg(v_s_687_, v_pos_688_);
lean_dec(v_pos_688_);
lean_dec_ref(v_s_687_);
v_r_690_ = lean_box_uint32(v_res_689_);
return v_r_690_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get(lean_object* v_s_691_, lean_object* v_pos_692_, lean_object* v_h_693_){
_start:
{
lean_object* v_str_694_; lean_object* v_startInclusive_695_; lean_object* v___x_696_; uint32_t v___x_697_; 
v_str_694_ = lean_ctor_get(v_s_691_, 0);
v_startInclusive_695_ = lean_ctor_get(v_s_691_, 1);
v___x_696_ = lean_nat_add(v_startInclusive_695_, v_pos_692_);
v___x_697_ = lean_string_utf8_get_fast(v_str_694_, v___x_696_);
lean_dec(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___boxed(lean_object* v_s_698_, lean_object* v_pos_699_, lean_object* v_h_700_){
_start:
{
uint32_t v_res_701_; lean_object* v_r_702_; 
v_res_701_ = l_String_Slice_Pos_get(v_s_698_, v_pos_699_, v_h_700_);
lean_dec(v_pos_699_);
lean_dec_ref(v_s_698_);
v_r_702_ = lean_box_uint32(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f(lean_object* v_s_703_, lean_object* v_pos_704_){
_start:
{
lean_object* v_str_705_; lean_object* v_startInclusive_706_; lean_object* v_endExclusive_707_; lean_object* v___x_708_; uint8_t v_decide_709_; 
v_str_705_ = lean_ctor_get(v_s_703_, 0);
v_startInclusive_706_ = lean_ctor_get(v_s_703_, 1);
v_endExclusive_707_ = lean_ctor_get(v_s_703_, 2);
v___x_708_ = lean_nat_sub(v_endExclusive_707_, v_startInclusive_706_);
v_decide_709_ = lean_nat_dec_eq(v_pos_704_, v___x_708_);
lean_dec(v___x_708_);
if (v_decide_709_ == 0)
{
lean_object* v___x_710_; uint32_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_710_ = lean_nat_add(v_startInclusive_706_, v_pos_704_);
v___x_711_ = lean_string_utf8_get_fast(v_str_705_, v___x_710_);
lean_dec(v___x_710_);
v___x_712_ = lean_box_uint32(v___x_711_);
v___x_713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
return v___x_713_;
}
else
{
lean_object* v___x_714_; 
v___x_714_ = lean_box(0);
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f___boxed(lean_object* v_s_715_, lean_object* v_pos_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_String_Slice_Pos_get_x3f(v_s_715_, v_pos_716_);
lean_dec(v_pos_716_);
lean_dec_ref(v_s_715_);
return v_res_717_;
}
}
static lean_object* _init_l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1(void){
_start:
{
uint32_t v___x_718_; lean_object* v___x_719_; 
v___x_718_ = 65;
v___x_719_ = lean_box_uint32(v___x_718_);
return v___x_719_;
}
}
LEAN_EXPORT uint32_t l_panic___at___00String_Slice_Pos_get_x21_spec__0(lean_object* v_msg_720_){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; uint32_t v___x_723_; 
v___x_721_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1;
v___x_722_ = lean_panic_fn_borrowed(v___x_721_, v_msg_720_);
v___x_723_ = lean_unbox_uint32(v___x_722_);
lean_dec(v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed(lean_object* v_msg_724_){
_start:
{
uint32_t v_res_725_; lean_object* v_r_726_; 
v_res_725_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v_msg_724_);
v_r_726_ = lean_box_uint32(v_res_725_);
return v_r_726_;
}
}
static lean_object* _init_l_String_Slice_Pos_get_x21___closed__2(void){
_start:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_729_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__1));
v___x_730_ = lean_unsigned_to_nat(29u);
v___x_731_ = lean_unsigned_to_nat(1139u);
v___x_732_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__0));
v___x_733_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_734_ = l_mkPanicMessageWithDecl(v___x_733_, v___x_732_, v___x_731_, v___x_730_, v___x_729_);
return v___x_734_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get_x21(lean_object* v_s_735_, lean_object* v_pos_736_){
_start:
{
lean_object* v_str_737_; lean_object* v_startInclusive_738_; lean_object* v_endExclusive_739_; lean_object* v___x_740_; uint8_t v_decide_741_; 
v_str_737_ = lean_ctor_get(v_s_735_, 0);
v_startInclusive_738_ = lean_ctor_get(v_s_735_, 1);
v_endExclusive_739_ = lean_ctor_get(v_s_735_, 2);
v___x_740_ = lean_nat_sub(v_endExclusive_739_, v_startInclusive_738_);
v_decide_741_ = lean_nat_dec_eq(v_pos_736_, v___x_740_);
lean_dec(v___x_740_);
if (v_decide_741_ == 0)
{
lean_object* v___x_742_; uint32_t v___x_743_; 
v___x_742_ = lean_nat_add(v_startInclusive_738_, v_pos_736_);
v___x_743_ = lean_string_utf8_get_fast(v_str_737_, v___x_742_);
lean_dec(v___x_742_);
return v___x_743_;
}
else
{
lean_object* v___x_744_; uint32_t v___x_745_; 
v___x_744_ = lean_obj_once(&l_String_Slice_Pos_get_x21___closed__2, &l_String_Slice_Pos_get_x21___closed__2_once, _init_l_String_Slice_Pos_get_x21___closed__2);
v___x_745_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v___x_744_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x21___boxed(lean_object* v_s_746_, lean_object* v_pos_747_){
_start:
{
uint32_t v_res_748_; lean_object* v_r_749_; 
v_res_748_ = l_String_Slice_Pos_get_x21(v_s_746_, v_pos_747_);
lean_dec(v_pos_747_);
lean_dec_ref(v_s_746_);
v_r_749_ = lean_box_uint32(v_res_748_);
return v_r_749_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg(lean_object* v_pos_750_){
_start:
{
lean_inc(v_pos_750_);
return v_pos_750_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg___boxed(lean_object* v_pos_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_String_Pos_toSlice___redArg(v_pos_751_);
lean_dec(v_pos_751_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice(lean_object* v_s_753_, lean_object* v_pos_754_){
_start:
{
lean_inc(v_pos_754_);
return v_pos_754_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___boxed(lean_object* v_s_755_, lean_object* v_pos_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_String_Pos_toSlice(v_s_755_, v_pos_756_);
lean_dec(v_pos_756_);
lean_dec_ref(v_s_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg(lean_object* v_pos_758_){
_start:
{
lean_inc(v_pos_758_);
return v_pos_758_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg___boxed(lean_object* v_pos_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_String_Pos_ofToSlice___redArg(v_pos_759_);
lean_dec(v_pos_759_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice(lean_object* v_s_761_, lean_object* v_pos_762_){
_start:
{
lean_inc(v_pos_762_);
return v_pos_762_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___boxed(lean_object* v_s_763_, lean_object* v_pos_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_String_Pos_ofToSlice(v_s_763_, v_pos_764_);
lean_dec(v_pos_764_);
lean_dec_ref(v_s_763_);
return v_res_765_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get___redArg(lean_object* v_s_766_, lean_object* v_pos_767_){
_start:
{
uint32_t v___x_768_; 
v___x_768_ = lean_string_utf8_get_fast(v_s_766_, v_pos_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___redArg___boxed(lean_object* v_s_769_, lean_object* v_pos_770_){
_start:
{
uint32_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = l_String_Pos_get___redArg(v_s_769_, v_pos_770_);
lean_dec(v_pos_770_);
lean_dec_ref(v_s_769_);
v_r_772_ = lean_box_uint32(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get(lean_object* v_s_773_, lean_object* v_pos_774_, lean_object* v_h_775_){
_start:
{
uint32_t v___x_776_; 
v___x_776_ = lean_string_utf8_get_fast(v_s_773_, v_pos_774_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___boxed(lean_object* v_s_777_, lean_object* v_pos_778_, lean_object* v_h_779_){
_start:
{
uint32_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l_String_Pos_get(v_s_777_, v_pos_778_, v_h_779_);
lean_dec(v_pos_778_);
lean_dec_ref(v_s_777_);
v_r_781_ = lean_box_uint32(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f(lean_object* v_s_782_, lean_object* v_pos_783_){
_start:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_string_utf8_byte_size(v_s_782_);
v___x_786_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_786_, 0, v_s_782_);
lean_ctor_set(v___x_786_, 1, v___x_784_);
lean_ctor_set(v___x_786_, 2, v___x_785_);
v___x_787_ = l_String_Slice_Pos_get_x3f(v___x_786_, v_pos_783_);
lean_dec_ref_known(v___x_786_, 3);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f___boxed(lean_object* v_s_788_, lean_object* v_pos_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_String_Pos_get_x3f(v_s_788_, v_pos_789_);
lean_dec(v_pos_789_);
return v_res_790_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get_x21(lean_object* v_s_791_, lean_object* v_pos_792_){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; uint32_t v___x_796_; 
v___x_793_ = lean_unsigned_to_nat(0u);
v___x_794_ = lean_string_utf8_byte_size(v_s_791_);
v___x_795_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_795_, 0, v_s_791_);
lean_ctor_set(v___x_795_, 1, v___x_793_);
lean_ctor_set(v___x_795_, 2, v___x_794_);
v___x_796_ = l_String_Slice_Pos_get_x21(v___x_795_, v_pos_792_);
lean_dec_ref_known(v___x_795_, 3);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x21___boxed(lean_object* v_s_797_, lean_object* v_pos_798_){
_start:
{
uint32_t v_res_799_; lean_object* v_r_800_; 
v_res_799_ = l_String_Pos_get_x21(v_s_797_, v_pos_798_);
lean_dec(v_pos_798_);
v_r_800_ = lean_box_uint32(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte___redArg(lean_object* v_s_801_, lean_object* v_pos_802_){
_start:
{
uint8_t v___x_803_; 
v___x_803_ = lean_string_get_byte_fast(v_s_801_, v_pos_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___redArg___boxed(lean_object* v_s_804_, lean_object* v_pos_805_){
_start:
{
uint8_t v_res_806_; lean_object* v_r_807_; 
v_res_806_ = l_String_Pos_byte___redArg(v_s_804_, v_pos_805_);
lean_dec_ref(v_s_804_);
v_r_807_ = lean_box(v_res_806_);
return v_r_807_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte(lean_object* v_s_808_, lean_object* v_pos_809_, lean_object* v_h_810_){
_start:
{
uint8_t v___x_811_; 
v___x_811_ = lean_string_get_byte_fast(v_s_808_, v_pos_809_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___boxed(lean_object* v_s_812_, lean_object* v_pos_813_, lean_object* v_h_814_){
_start:
{
uint8_t v_res_815_; lean_object* v_r_816_; 
v_res_815_ = l_String_Pos_byte(v_s_812_, v_pos_813_, v_h_814_);
lean_dec_ref(v_s_812_);
v_r_816_ = lean_box(v_res_815_);
return v_r_816_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg(lean_object* v_pos_817_){
_start:
{
lean_inc(v_pos_817_);
return v_pos_817_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg___boxed(lean_object* v_pos_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_String_Pos_ofCopy___redArg(v_pos_818_);
lean_dec(v_pos_818_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy(lean_object* v_s_820_, lean_object* v_pos_821_){
_start:
{
lean_inc(v_pos_821_);
return v_pos_821_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___boxed(lean_object* v_s_822_, lean_object* v_pos_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l_String_Pos_ofCopy(v_s_822_, v_pos_823_);
lean_dec(v_pos_823_);
lean_dec_ref(v_s_822_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg(lean_object* v_pos_825_){
_start:
{
lean_inc(v_pos_825_);
return v_pos_825_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg___boxed(lean_object* v_pos_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l_String_Slice_Pos_copy___redArg(v_pos_826_);
lean_dec(v_pos_826_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy(lean_object* v_s_828_, lean_object* v_pos_829_){
_start:
{
lean_inc(v_pos_829_);
return v_pos_829_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___boxed(lean_object* v_s_830_, lean_object* v_pos_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_String_Slice_Pos_copy(v_s_830_, v_pos_831_);
lean_dec(v_pos_831_);
lean_dec_ref(v_s_830_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg(lean_object* v_pos_833_){
_start:
{
lean_inc(v_pos_833_);
return v_pos_833_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg___boxed(lean_object* v_pos_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l_String_Slice_Pos_toCopy___redArg(v_pos_834_);
lean_dec(v_pos_834_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy(lean_object* v_s_836_, lean_object* v_pos_837_){
_start:
{
lean_inc(v_pos_837_);
return v_pos_837_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___boxed(lean_object* v_s_838_, lean_object* v_pos_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_String_Slice_Pos_toCopy(v_s_838_, v_pos_839_);
lean_dec(v_pos_839_);
lean_dec_ref(v_s_838_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_841_, lean_object* v_pos_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = lean_nat_add(v_p_u2080_841_, v_pos_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_844_, lean_object* v_pos_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_String_Slice_Pos_ofSliceFrom___redArg(v_p_u2080_844_, v_pos_845_);
lean_dec(v_pos_845_);
lean_dec(v_p_u2080_844_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom(lean_object* v_s_847_, lean_object* v_p_u2080_848_, lean_object* v_pos_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = lean_nat_add(v_p_u2080_848_, v_pos_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___boxed(lean_object* v_s_851_, lean_object* v_p_u2080_852_, lean_object* v_pos_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_String_Slice_Pos_ofSliceFrom(v_s_851_, v_p_u2080_852_, v_pos_853_);
lean_dec(v_pos_853_);
lean_dec(v_p_u2080_852_);
lean_dec_ref(v_s_851_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_855_, lean_object* v_pos_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = lean_nat_add(v_p_u2080_855_, v_pos_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_858_, lean_object* v_pos_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_String_Slice_Pos_ofReplaceStart___redArg(v_p_u2080_858_, v_pos_859_);
lean_dec(v_pos_859_);
lean_dec(v_p_u2080_858_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart(lean_object* v_s_861_, lean_object* v_p_u2080_862_, lean_object* v_pos_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = lean_nat_add(v_p_u2080_862_, v_pos_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___boxed(lean_object* v_s_865_, lean_object* v_p_u2080_866_, lean_object* v_pos_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_String_Slice_Pos_ofReplaceStart(v_s_865_, v_p_u2080_866_, v_pos_867_);
lean_dec(v_pos_867_);
lean_dec(v_p_u2080_866_);
lean_dec_ref(v_s_865_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg(lean_object* v_p_u2080_869_, lean_object* v_pos_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = lean_nat_sub(v_pos_870_, v_p_u2080_869_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_872_, lean_object* v_pos_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_String_Slice_Pos_sliceFrom___redArg(v_p_u2080_872_, v_pos_873_);
lean_dec(v_pos_873_);
lean_dec(v_p_u2080_872_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom(lean_object* v_s_875_, lean_object* v_p_u2080_876_, lean_object* v_pos_877_, lean_object* v_h_878_){
_start:
{
lean_object* v___x_879_; 
v___x_879_ = lean_nat_sub(v_pos_877_, v_p_u2080_876_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___boxed(lean_object* v_s_880_, lean_object* v_p_u2080_881_, lean_object* v_pos_882_, lean_object* v_h_883_){
_start:
{
lean_object* v_res_884_; 
v_res_884_ = l_String_Slice_Pos_sliceFrom(v_s_880_, v_p_u2080_881_, v_pos_882_, v_h_883_);
lean_dec(v_pos_882_);
lean_dec(v_p_u2080_881_);
lean_dec_ref(v_s_880_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_885_, lean_object* v_pos_886_){
_start:
{
lean_object* v___x_887_; 
v___x_887_ = lean_nat_sub(v_pos_886_, v_p_u2080_885_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_888_, lean_object* v_pos_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_String_Slice_Pos_toReplaceStart___redArg(v_p_u2080_888_, v_pos_889_);
lean_dec(v_pos_889_);
lean_dec(v_p_u2080_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart(lean_object* v_s_891_, lean_object* v_p_u2080_892_, lean_object* v_pos_893_, lean_object* v_h_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = lean_nat_sub(v_pos_893_, v_p_u2080_892_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___boxed(lean_object* v_s_896_, lean_object* v_p_u2080_897_, lean_object* v_pos_898_, lean_object* v_h_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_String_Slice_Pos_toReplaceStart(v_s_896_, v_p_u2080_897_, v_pos_898_, v_h_899_);
lean_dec(v_pos_898_);
lean_dec(v_p_u2080_897_);
lean_dec_ref(v_s_896_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg(lean_object* v_pos_901_){
_start:
{
lean_inc(v_pos_901_);
return v_pos_901_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_String_Slice_Pos_ofSliceTo___redArg(v_pos_902_);
lean_dec(v_pos_902_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo(lean_object* v_s_904_, lean_object* v_p_u2080_905_, lean_object* v_pos_906_){
_start:
{
lean_inc(v_pos_906_);
return v_pos_906_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___boxed(lean_object* v_s_907_, lean_object* v_p_u2080_908_, lean_object* v_pos_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_String_Slice_Pos_ofSliceTo(v_s_907_, v_p_u2080_908_, v_pos_909_);
lean_dec(v_pos_909_);
lean_dec(v_p_u2080_908_);
lean_dec_ref(v_s_907_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg(lean_object* v_pos_911_){
_start:
{
lean_inc(v_pos_911_);
return v_pos_911_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l_String_Slice_Pos_ofReplaceEnd___redArg(v_pos_912_);
lean_dec(v_pos_912_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd(lean_object* v_s_914_, lean_object* v_p_u2080_915_, lean_object* v_pos_916_){
_start:
{
lean_inc(v_pos_916_);
return v_pos_916_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___boxed(lean_object* v_s_917_, lean_object* v_p_u2080_918_, lean_object* v_pos_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_String_Slice_Pos_ofReplaceEnd(v_s_917_, v_p_u2080_918_, v_pos_919_);
lean_dec(v_pos_919_);
lean_dec(v_p_u2080_918_);
lean_dec_ref(v_s_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg(lean_object* v_pos_921_){
_start:
{
lean_inc(v_pos_921_);
return v_pos_921_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg___boxed(lean_object* v_pos_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_String_Slice_Pos_sliceTo___redArg(v_pos_922_);
lean_dec(v_pos_922_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo(lean_object* v_s_924_, lean_object* v_p_u2080_925_, lean_object* v_pos_926_, lean_object* v_h_927_){
_start:
{
lean_inc(v_pos_926_);
return v_pos_926_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___boxed(lean_object* v_s_928_, lean_object* v_p_u2080_929_, lean_object* v_pos_930_, lean_object* v_h_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_String_Slice_Pos_sliceTo(v_s_928_, v_p_u2080_929_, v_pos_930_, v_h_931_);
lean_dec(v_pos_930_);
lean_dec(v_p_u2080_929_);
lean_dec_ref(v_s_928_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg(lean_object* v_pos_933_){
_start:
{
lean_inc(v_pos_933_);
return v_pos_933_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_934_){
_start:
{
lean_object* v_res_935_; 
v_res_935_ = l_String_Slice_Pos_toReplaceEnd___redArg(v_pos_934_);
lean_dec(v_pos_934_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd(lean_object* v_s_936_, lean_object* v_p_u2080_937_, lean_object* v_pos_938_, lean_object* v_h_939_){
_start:
{
lean_inc(v_pos_938_);
return v_pos_938_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___boxed(lean_object* v_s_940_, lean_object* v_p_u2080_941_, lean_object* v_pos_942_, lean_object* v_h_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_String_Slice_Pos_toReplaceEnd(v_s_940_, v_p_u2080_941_, v_pos_942_, v_h_943_);
lean_dec(v_pos_942_);
lean_dec(v_p_u2080_941_);
lean_dec_ref(v_s_940_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg(lean_object* v_s_945_, lean_object* v_off_946_){
_start:
{
lean_object* v_str_947_; lean_object* v_startInclusive_948_; lean_object* v___x_949_; uint8_t v___x_950_; uint8_t v___x_951_; uint8_t v___x_952_; uint8_t v___x_953_; uint8_t v___x_954_; 
v_str_947_ = lean_ctor_get(v_s_945_, 0);
v_startInclusive_948_ = lean_ctor_get(v_s_945_, 1);
v___x_949_ = lean_nat_add(v_startInclusive_948_, v_off_946_);
v___x_950_ = lean_string_get_byte_fast(v_str_947_, v___x_949_);
v___x_951_ = 128;
v___x_952_ = lean_uint8_land(v___x_950_, v___x_951_);
v___x_953_ = 0;
v___x_954_ = lean_uint8_dec_eq(v___x_952_, v___x_953_);
if (v___x_954_ == 0)
{
uint8_t v___x_955_; uint8_t v___x_956_; uint8_t v___x_957_; uint8_t v___x_958_; 
v___x_955_ = 224;
v___x_956_ = lean_uint8_land(v___x_950_, v___x_955_);
v___x_957_ = 192;
v___x_958_ = lean_uint8_dec_eq(v___x_956_, v___x_957_);
if (v___x_958_ == 0)
{
uint8_t v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; 
v___x_959_ = 240;
v___x_960_ = lean_uint8_land(v___x_950_, v___x_959_);
v___x_961_ = lean_uint8_dec_eq(v___x_960_, v___x_955_);
if (v___x_961_ == 0)
{
uint8_t v___x_962_; uint8_t v___x_963_; uint8_t v___x_964_; 
v___x_962_ = 248;
v___x_963_ = lean_uint8_land(v___x_950_, v___x_962_);
v___x_964_ = lean_uint8_dec_eq(v___x_963_, v___x_959_);
if (v___x_964_ == 0)
{
lean_object* v_zero_965_; uint8_t v_isZero_966_; lean_object* v_one_967_; lean_object* v_n_968_; 
v_zero_965_ = lean_unsigned_to_nat(0u);
v_isZero_966_ = lean_nat_dec_eq(v_off_946_, v_zero_965_);
v_one_967_ = lean_unsigned_to_nat(1u);
v_n_968_ = lean_nat_sub(v_off_946_, v_one_967_);
lean_dec(v_off_946_);
v_off_946_ = v_n_968_;
goto _start;
}
else
{
return v_off_946_;
}
}
else
{
return v_off_946_;
}
}
else
{
return v_off_946_;
}
}
else
{
return v_off_946_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg___boxed(lean_object* v_s_970_, lean_object* v_off_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_970_, v_off_971_);
lean_dec_ref(v_s_970_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go(lean_object* v_s_973_, lean_object* v_off_974_, lean_object* v_h_u2081_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_973_, v_off_974_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___boxed(lean_object* v_s_977_, lean_object* v_off_978_, lean_object* v_h_u2081_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_String_Slice_Pos_prevAux_go(v_s_977_, v_off_978_, v_h_u2081_979_);
lean_dec_ref(v_s_977_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg(lean_object* v_s_981_, lean_object* v_pos_982_){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_983_ = lean_unsigned_to_nat(1u);
v___x_984_ = lean_nat_sub(v_pos_982_, v___x_983_);
v___x_985_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_981_, v___x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg___boxed(lean_object* v_s_986_, lean_object* v_pos_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_String_Slice_Pos_prevAux___redArg(v_s_986_, v_pos_987_);
lean_dec(v_pos_987_);
lean_dec_ref(v_s_986_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux(lean_object* v_s_989_, lean_object* v_pos_990_, lean_object* v_h_991_){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_992_ = lean_unsigned_to_nat(1u);
v___x_993_ = lean_nat_sub(v_pos_990_, v___x_992_);
v___x_994_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_989_, v___x_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___boxed(lean_object* v_s_995_, lean_object* v_pos_996_, lean_object* v_h_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_String_Slice_Pos_prevAux(v_s_995_, v_pos_996_, v_h_997_);
lean_dec(v_pos_996_);
lean_dec_ref(v_s_995_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg(lean_object* v_off_999_){
_start:
{
lean_inc(v_off_999_);
return v_off_999_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg___boxed(lean_object* v_off_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_String_Slice_pos___redArg(v_off_1000_);
lean_dec(v_off_1000_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos(lean_object* v_s_1002_, lean_object* v_off_1003_, lean_object* v_h_1004_){
_start:
{
lean_inc(v_off_1003_);
return v_off_1003_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___boxed(lean_object* v_s_1005_, lean_object* v_off_1006_, lean_object* v_h_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_String_Slice_pos(v_s_1005_, v_off_1006_, v_h_1007_);
lean_dec(v_off_1006_);
lean_dec_ref(v_s_1005_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f(lean_object* v_s_1009_, lean_object* v_off_1010_){
_start:
{
uint8_t v___x_1011_; 
v___x_1011_ = l_String_Pos_Raw_isValidForSlice(v_s_1009_, v_off_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; 
lean_dec(v_off_1010_);
v___x_1012_ = lean_box(0);
return v___x_1012_;
}
else
{
lean_object* v___x_1013_; 
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v_off_1010_);
return v___x_1013_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f___boxed(lean_object* v_s_1014_, lean_object* v_off_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l_String_Slice_pos_x3f(v_s_1014_, v_off_1015_);
lean_dec_ref(v_s_1014_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___redArg(lean_object* v_msg_1017_){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = lean_unsigned_to_nat(0u);
v___x_1019_ = lean_panic_fn_borrowed(v___x_1018_, v_msg_1017_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0(lean_object* v_s_1020_, lean_object* v_msg_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v_msg_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___boxed(lean_object* v_s_1023_, lean_object* v_msg_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_panic___at___00String_Slice_pos_x21_spec__0(v_s_1023_, v_msg_1024_);
lean_dec_ref(v_s_1023_);
return v_res_1025_;
}
}
static lean_object* _init_l_String_Slice_pos_x21___closed__2(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1028_ = ((lean_object*)(l_String_Slice_pos_x21___closed__1));
v___x_1029_ = lean_unsigned_to_nat(4u);
v___x_1030_ = lean_unsigned_to_nat(1602u);
v___x_1031_ = ((lean_object*)(l_String_Slice_pos_x21___closed__0));
v___x_1032_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1033_ = l_mkPanicMessageWithDecl(v___x_1032_, v___x_1031_, v___x_1030_, v___x_1029_, v___x_1028_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21(lean_object* v_s_1034_, lean_object* v_off_1035_){
_start:
{
uint8_t v___x_1036_; 
v___x_1036_ = l_String_Pos_Raw_isValidForSlice(v_s_1034_, v_off_1035_);
if (v___x_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = lean_obj_once(&l_String_Slice_pos_x21___closed__2, &l_String_Slice_pos_x21___closed__2_once, _init_l_String_Slice_pos_x21___closed__2);
v___x_1038_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1037_);
return v___x_1038_;
}
else
{
lean_inc(v_off_1035_);
return v_off_1035_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21___boxed(lean_object* v_s_1039_, lean_object* v_off_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_String_Slice_pos_x21(v_s_1039_, v_off_1040_);
lean_dec(v_off_1040_);
lean_dec_ref(v_s_1039_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next___boxed(lean_object* v_s_1045_, lean_object* v_pos_1046_, lean_object* v_h_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = lean_string_utf8_next_fast(v_s_1045_, v_pos_1046_);
lean_dec(v_pos_1046_);
lean_dec_ref(v_s_1045_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg(lean_object* v_off_1049_){
_start:
{
lean_inc(v_off_1049_);
return v_off_1049_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg___boxed(lean_object* v_off_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l_String_pos___redArg(v_off_1050_);
lean_dec(v_off_1050_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l_String_pos(lean_object* v_s_1052_, lean_object* v_off_1053_, lean_object* v_h_1054_){
_start:
{
lean_inc(v_off_1053_);
return v_off_1053_;
}
}
LEAN_EXPORT lean_object* l_String_pos___boxed(lean_object* v_s_1055_, lean_object* v_off_1056_, lean_object* v_h_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_String_pos(v_s_1055_, v_off_1056_, v_h_1057_);
lean_dec(v_off_1056_);
lean_dec_ref(v_s_1055_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x3f(lean_object* v_s_1059_, lean_object* v_off_1060_){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1061_ = lean_unsigned_to_nat(0u);
v___x_1062_ = lean_string_utf8_byte_size(v_s_1059_);
v___x_1063_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1063_, 0, v_s_1059_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
lean_ctor_set(v___x_1063_, 2, v___x_1062_);
v___x_1064_ = l_String_Slice_pos_x3f(v___x_1063_, v_off_1060_);
lean_dec_ref_known(v___x_1063_, 3);
if (lean_obj_tag(v___x_1064_) == 0)
{
lean_object* v___x_1065_; 
v___x_1065_ = lean_box(0);
return v___x_1065_;
}
else
{
lean_object* v_val_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1073_; 
v_val_1066_ = lean_ctor_get(v___x_1064_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1064_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1068_ = v___x_1064_;
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_val_1066_);
lean_dec(v___x_1064_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_val_1066_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_pos_x21(lean_object* v_s_1074_, lean_object* v_off_1075_){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1076_ = lean_unsigned_to_nat(0u);
v___x_1077_ = lean_string_utf8_byte_size(v_s_1074_);
v___x_1078_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1078_, 0, v_s_1074_);
lean_ctor_set(v___x_1078_, 1, v___x_1076_);
lean_ctor_set(v___x_1078_, 2, v___x_1077_);
v___x_1079_ = l_String_Slice_pos_x21(v___x_1078_, v_off_1075_);
lean_dec_ref_known(v___x_1078_, 3);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x21___boxed(lean_object* v_s_1080_, lean_object* v_off_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_String_pos_x21(v_s_1080_, v_off_1081_);
lean_dec(v_off_1081_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg(lean_object* v_pos_1083_){
_start:
{
lean_inc(v_pos_1083_);
return v_pos_1083_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg___boxed(lean_object* v_pos_1084_){
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l_String_Slice_Pos_cast___redArg(v_pos_1084_);
lean_dec(v_pos_1084_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast(lean_object* v_s_1086_, lean_object* v_t_1087_, lean_object* v_pos_1088_, lean_object* v_h_1089_){
_start:
{
lean_inc(v_pos_1088_);
return v_pos_1088_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___boxed(lean_object* v_s_1090_, lean_object* v_t_1091_, lean_object* v_pos_1092_, lean_object* v_h_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_String_Slice_Pos_cast(v_s_1090_, v_t_1091_, v_pos_1092_, v_h_1093_);
lean_dec(v_pos_1092_);
lean_dec_ref(v_t_1091_);
lean_dec_ref(v_s_1090_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg(lean_object* v_pos_1095_){
_start:
{
lean_inc(v_pos_1095_);
return v_pos_1095_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg___boxed(lean_object* v_pos_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l_String_Pos_cast___redArg(v_pos_1096_);
lean_dec(v_pos_1096_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast(lean_object* v_s_1098_, lean_object* v_t_1099_, lean_object* v_pos_1100_, lean_object* v_h_1101_){
_start:
{
lean_inc(v_pos_1100_);
return v_pos_1100_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___boxed(lean_object* v_s_1102_, lean_object* v_t_1103_, lean_object* v_pos_1104_, lean_object* v_h_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_String_Pos_cast(v_s_1102_, v_t_1103_, v_pos_1104_, v_h_1105_);
lean_dec(v_pos_1104_);
lean_dec_ref(v_t_1103_);
lean_dec_ref(v_s_1102_);
return v_res_1106_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_Raw_utf8GetAux(lean_object* v_x_1107_, lean_object* v_x_1108_, lean_object* v_x_1109_){
_start:
{
if (lean_obj_tag(v_x_1107_) == 0)
{
uint32_t v___x_1110_; 
lean_dec(v_x_1108_);
v___x_1110_ = 65;
return v___x_1110_;
}
else
{
lean_object* v_head_1111_; lean_object* v_tail_1112_; lean_object* v___y_1114_; uint8_t v_decide_1117_; 
v_head_1111_ = lean_ctor_get(v_x_1107_, 0);
v_tail_1112_ = lean_ctor_get(v_x_1107_, 1);
v_decide_1117_ = lean_nat_dec_eq(v_x_1108_, v_x_1109_);
if (v_decide_1117_ == 0)
{
uint32_t v___x_1118_; uint32_t v___x_1119_; uint8_t v___x_1120_; 
v___x_1118_ = 127;
v___x_1119_ = lean_unbox_uint32(v_head_1111_);
v___x_1120_ = lean_uint32_dec_le(v___x_1119_, v___x_1118_);
if (v___x_1120_ == 0)
{
uint32_t v___x_1121_; uint32_t v___x_1122_; uint8_t v___x_1123_; 
v___x_1121_ = 2047;
v___x_1122_ = lean_unbox_uint32(v_head_1111_);
v___x_1123_ = lean_uint32_dec_le(v___x_1122_, v___x_1121_);
if (v___x_1123_ == 0)
{
uint32_t v___x_1124_; uint32_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = 65535;
v___x_1125_ = lean_unbox_uint32(v_head_1111_);
v___x_1126_ = lean_uint32_dec_le(v___x_1125_, v___x_1124_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; 
v___x_1127_ = lean_unsigned_to_nat(4u);
v___y_1114_ = v___x_1127_;
goto v___jp_1113_;
}
else
{
lean_object* v___x_1128_; 
v___x_1128_ = lean_unsigned_to_nat(3u);
v___y_1114_ = v___x_1128_;
goto v___jp_1113_;
}
}
else
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_unsigned_to_nat(2u);
v___y_1114_ = v___x_1129_;
goto v___jp_1113_;
}
}
else
{
lean_object* v___x_1130_; 
v___x_1130_ = lean_unsigned_to_nat(1u);
v___y_1114_ = v___x_1130_;
goto v___jp_1113_;
}
}
else
{
uint32_t v___x_1131_; 
lean_dec(v_x_1108_);
v___x_1131_ = lean_unbox_uint32(v_head_1111_);
return v___x_1131_;
}
v___jp_1113_:
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_nat_add(v_x_1108_, v___y_1114_);
lean_dec(v_x_1108_);
v_x_1107_ = v_tail_1112_;
v_x_1108_ = v___x_1115_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux___boxed(lean_object* v_x_1132_, lean_object* v_x_1133_, lean_object* v_x_1134_){
_start:
{
uint32_t v_res_1135_; lean_object* v_r_1136_; 
v_res_1135_ = l_String_Pos_Raw_utf8GetAux(v_x_1132_, v_x_1133_, v_x_1134_);
lean_dec(v_x_1134_);
lean_dec(v_x_1132_);
v_r_1136_ = lean_box_uint32(v_res_1135_);
return v_r_1136_;
}
}
LEAN_EXPORT uint32_t l_String_utf8GetAux(lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
uint32_t v___x_1140_; 
v___x_1140_ = l_String_Pos_Raw_utf8GetAux(v_a_1137_, v_a_1138_, v_a_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux___boxed(lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
uint32_t v_res_1144_; lean_object* v_r_1145_; 
v_res_1144_ = l_String_utf8GetAux(v_a_1141_, v_a_1142_, v_a_1143_);
lean_dec(v_a_1143_);
lean_dec(v_a_1141_);
v_r_1145_ = lean_box_uint32(v_res_1144_);
return v_r_1145_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get___boxed(lean_object* v_s_1148_, lean_object* v_p_1149_){
_start:
{
uint32_t v_res_1150_; lean_object* v_r_1151_; 
v_res_1150_ = lean_string_utf8_get(v_s_1148_, v_p_1149_);
lean_dec(v_p_1149_);
lean_dec_ref(v_s_1148_);
v_r_1151_ = lean_box_uint32(v_res_1150_);
return v_r_1151_;
}
}
LEAN_EXPORT lean_object* l_String_get___boxed(lean_object* v_s_1154_, lean_object* v_p_1155_){
_start:
{
uint32_t v_res_1156_; lean_object* v_r_1157_; 
v_res_1156_ = lean_string_utf8_get(v_s_1154_, v_p_1155_);
lean_dec(v_p_1155_);
lean_dec_ref(v_s_1154_);
v_r_1157_ = lean_box_uint32(v_res_1156_);
return v_r_1157_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f(lean_object* v_x_1158_, lean_object* v_x_1159_, lean_object* v_x_1160_){
_start:
{
if (lean_obj_tag(v_x_1158_) == 0)
{
lean_object* v___x_1161_; 
lean_dec(v_x_1159_);
v___x_1161_ = lean_box(0);
return v___x_1161_;
}
else
{
lean_object* v_head_1162_; lean_object* v_tail_1163_; lean_object* v___y_1165_; uint8_t v_decide_1168_; 
v_head_1162_ = lean_ctor_get(v_x_1158_, 0);
v_tail_1163_ = lean_ctor_get(v_x_1158_, 1);
v_decide_1168_ = lean_nat_dec_eq(v_x_1159_, v_x_1160_);
if (v_decide_1168_ == 0)
{
uint32_t v___x_1169_; uint32_t v___x_1170_; uint8_t v___x_1171_; 
v___x_1169_ = 127;
v___x_1170_ = lean_unbox_uint32(v_head_1162_);
v___x_1171_ = lean_uint32_dec_le(v___x_1170_, v___x_1169_);
if (v___x_1171_ == 0)
{
uint32_t v___x_1172_; uint32_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1172_ = 2047;
v___x_1173_ = lean_unbox_uint32(v_head_1162_);
v___x_1174_ = lean_uint32_dec_le(v___x_1173_, v___x_1172_);
if (v___x_1174_ == 0)
{
uint32_t v___x_1175_; uint32_t v___x_1176_; uint8_t v___x_1177_; 
v___x_1175_ = 65535;
v___x_1176_ = lean_unbox_uint32(v_head_1162_);
v___x_1177_ = lean_uint32_dec_le(v___x_1176_, v___x_1175_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_unsigned_to_nat(4u);
v___y_1165_ = v___x_1178_;
goto v___jp_1164_;
}
else
{
lean_object* v___x_1179_; 
v___x_1179_ = lean_unsigned_to_nat(3u);
v___y_1165_ = v___x_1179_;
goto v___jp_1164_;
}
}
else
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_unsigned_to_nat(2u);
v___y_1165_ = v___x_1180_;
goto v___jp_1164_;
}
}
else
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_unsigned_to_nat(1u);
v___y_1165_ = v___x_1181_;
goto v___jp_1164_;
}
}
else
{
lean_object* v___x_1182_; 
lean_dec(v_x_1159_);
lean_inc(v_head_1162_);
v___x_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1182_, 0, v_head_1162_);
return v___x_1182_;
}
v___jp_1164_:
{
lean_object* v___x_1166_; 
v___x_1166_ = lean_nat_add(v_x_1159_, v___y_1165_);
lean_dec(v_x_1159_);
v_x_1158_ = v_tail_1163_;
v_x_1159_ = v___x_1166_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f___boxed(lean_object* v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l_String_Pos_Raw_utf8GetAux_x3f(v_x_1183_, v_x_1184_, v_x_1185_);
lean_dec(v_x_1185_);
lean_dec(v_x_1183_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f(lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_String_Pos_Raw_utf8GetAux_x3f(v_a_1187_, v_a_1188_, v_a_1189_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f___boxed(lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_String_utf8GetAux_x3f(v_a_1191_, v_a_1192_, v_a_1193_);
lean_dec(v_a_1193_);
lean_dec(v_a_1191_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1197_, lean_object* v_a_00___x40___internal___hyg_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1197_, v_a_00___x40___internal___hyg_1198_);
lean_dec(v_a_00___x40___internal___hyg_1198_);
lean_dec_ref(v_a_00___x40___internal___hyg_1197_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_String_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1202_, lean_object* v_a_00___x40___internal___hyg_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1202_, v_a_00___x40___internal___hyg_1203_);
lean_dec(v_a_00___x40___internal___hyg_1203_);
lean_dec_ref(v_a_00___x40___internal___hyg_1202_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x21___boxed(lean_object* v_s_1207_, lean_object* v_p_1208_){
_start:
{
uint32_t v_res_1209_; lean_object* v_r_1210_; 
v_res_1209_ = lean_string_utf8_get_bang(v_s_1207_, v_p_1208_);
lean_dec(v_p_1208_);
lean_dec_ref(v_s_1207_);
v_r_1210_ = lean_box_uint32(v_res_1209_);
return v_r_1210_;
}
}
LEAN_EXPORT lean_object* l_String_get_x21___boxed(lean_object* v_s_1213_, lean_object* v_p_1214_){
_start:
{
uint32_t v_res_1215_; lean_object* v_r_1216_; 
v_res_1215_ = lean_string_utf8_get_bang(v_s_1213_, v_p_1214_);
lean_dec(v_p_1214_);
lean_dec_ref(v_s_1213_);
v_r_1216_ = lean_box_uint32(v_res_1215_);
return v_r_1216_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux(uint32_t v_c_x27_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_, lean_object* v_x_1220_){
_start:
{
if (lean_obj_tag(v_x_1218_) == 0)
{
return v_x_1218_;
}
else
{
lean_object* v_head_1221_; lean_object* v_tail_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1249_; 
v_head_1221_ = lean_ctor_get(v_x_1218_, 0);
v_tail_1222_ = lean_ctor_get(v_x_1218_, 1);
v_isSharedCheck_1249_ = !lean_is_exclusive(v_x_1218_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1224_ = v_x_1218_;
v_isShared_1225_ = v_isSharedCheck_1249_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_tail_1222_);
lean_inc(v_head_1221_);
lean_dec(v_x_1218_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1249_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___y_1227_; uint8_t v_decide_1233_; 
v_decide_1233_ = lean_nat_dec_eq(v_x_1219_, v_x_1220_);
if (v_decide_1233_ == 0)
{
uint32_t v___x_1234_; uint32_t v___x_1235_; uint8_t v___x_1236_; 
v___x_1234_ = 127;
v___x_1235_ = lean_unbox_uint32(v_head_1221_);
v___x_1236_ = lean_uint32_dec_le(v___x_1235_, v___x_1234_);
if (v___x_1236_ == 0)
{
uint32_t v___x_1237_; uint32_t v___x_1238_; uint8_t v___x_1239_; 
v___x_1237_ = 2047;
v___x_1238_ = lean_unbox_uint32(v_head_1221_);
v___x_1239_ = lean_uint32_dec_le(v___x_1238_, v___x_1237_);
if (v___x_1239_ == 0)
{
uint32_t v___x_1240_; uint32_t v___x_1241_; uint8_t v___x_1242_; 
v___x_1240_ = 65535;
v___x_1241_ = lean_unbox_uint32(v_head_1221_);
v___x_1242_ = lean_uint32_dec_le(v___x_1241_, v___x_1240_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; 
v___x_1243_ = lean_unsigned_to_nat(4u);
v___y_1227_ = v___x_1243_;
goto v___jp_1226_;
}
else
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_unsigned_to_nat(3u);
v___y_1227_ = v___x_1244_;
goto v___jp_1226_;
}
}
else
{
lean_object* v___x_1245_; 
v___x_1245_ = lean_unsigned_to_nat(2u);
v___y_1227_ = v___x_1245_;
goto v___jp_1226_;
}
}
else
{
lean_object* v___x_1246_; 
v___x_1246_ = lean_unsigned_to_nat(1u);
v___y_1227_ = v___x_1246_;
goto v___jp_1226_;
}
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_del_object(v___x_1224_);
lean_dec(v_head_1221_);
v___x_1247_ = lean_box_uint32(v_c_x27_1217_);
v___x_1248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1247_);
lean_ctor_set(v___x_1248_, 1, v_tail_1222_);
return v___x_1248_;
}
v___jp_1226_:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1231_; 
v___x_1228_ = lean_nat_add(v_x_1219_, v___y_1227_);
v___x_1229_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1217_, v_tail_1222_, v___x_1228_, v_x_1220_);
lean_dec(v___x_1228_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v___x_1229_);
v___x_1231_ = v___x_1224_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_head_1221_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v___x_1229_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux___boxed(lean_object* v_c_x27_1250_, lean_object* v_x_1251_, lean_object* v_x_1252_, lean_object* v_x_1253_){
_start:
{
uint32_t v_c_x27_boxed_1254_; lean_object* v_res_1255_; 
v_c_x27_boxed_1254_ = lean_unbox_uint32(v_c_x27_1250_);
lean_dec(v_c_x27_1250_);
v_res_1255_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_boxed_1254_, v_x_1251_, v_x_1252_, v_x_1253_);
lean_dec(v_x_1253_);
lean_dec(v_x_1252_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux(uint32_t v_c_x27_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux___boxed(lean_object* v_c_x27_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_){
_start:
{
uint32_t v_c_x27_boxed_1265_; lean_object* v_res_1266_; 
v_c_x27_boxed_1265_ = lean_unbox_uint32(v_c_x27_1261_);
lean_dec(v_c_x27_1261_);
v_res_1266_ = l_String_utf8SetAux(v_c_x27_boxed_1265_, v_a_1262_, v_a_1263_, v_a_1264_);
lean_dec(v_a_1264_);
lean_dec(v_a_1263_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg(lean_object* v_s_1267_, lean_object* v_pos_1268_){
_start:
{
lean_object* v_str_1269_; lean_object* v_startInclusive_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v_str_1269_ = lean_ctor_get(v_s_1267_, 0);
v_startInclusive_1270_ = lean_ctor_get(v_s_1267_, 1);
v___x_1271_ = lean_nat_add(v_startInclusive_1270_, v_pos_1268_);
v___x_1272_ = lean_string_utf8_next_fast(v_str_1269_, v___x_1271_);
lean_dec(v___x_1271_);
v___x_1273_ = lean_nat_sub(v___x_1272_, v_startInclusive_1270_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg___boxed(lean_object* v_s_1274_, lean_object* v_pos_1275_){
_start:
{
lean_object* v_res_1276_; 
v_res_1276_ = l_String_Slice_Pos_nextFast___redArg(v_s_1274_, v_pos_1275_);
lean_dec(v_pos_1275_);
lean_dec_ref(v_s_1274_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast(lean_object* v_s_1277_, lean_object* v_pos_1278_, lean_object* v_h_1279_){
_start:
{
lean_object* v_str_1280_; lean_object* v_startInclusive_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v_str_1280_ = lean_ctor_get(v_s_1277_, 0);
v_startInclusive_1281_ = lean_ctor_get(v_s_1277_, 1);
v___x_1282_ = lean_nat_add(v_startInclusive_1281_, v_pos_1278_);
v___x_1283_ = lean_string_utf8_next_fast(v_str_1280_, v___x_1282_);
lean_dec(v___x_1282_);
v___x_1284_ = lean_nat_sub(v___x_1283_, v_startInclusive_1281_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___boxed(lean_object* v_s_1285_, lean_object* v_pos_1286_, lean_object* v_h_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_String_Slice_Pos_nextFast(v_s_1285_, v_pos_1286_, v_h_1287_);
lean_dec(v_pos_1286_);
lean_dec_ref(v_s_1285_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f(lean_object* v_s_1289_, lean_object* v_pos_1290_){
_start:
{
lean_object* v_str_1291_; lean_object* v_startInclusive_1292_; lean_object* v_endExclusive_1293_; lean_object* v___x_1294_; uint8_t v_decide_1295_; 
v_str_1291_ = lean_ctor_get(v_s_1289_, 0);
v_startInclusive_1292_ = lean_ctor_get(v_s_1289_, 1);
v_endExclusive_1293_ = lean_ctor_get(v_s_1289_, 2);
v___x_1294_ = lean_nat_sub(v_endExclusive_1293_, v_startInclusive_1292_);
v_decide_1295_ = lean_nat_dec_eq(v_pos_1290_, v___x_1294_);
lean_dec(v___x_1294_);
if (v_decide_1295_ == 0)
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1296_ = lean_nat_add(v_startInclusive_1292_, v_pos_1290_);
v___x_1297_ = lean_string_utf8_next_fast(v_str_1291_, v___x_1296_);
lean_dec(v___x_1296_);
v___x_1298_ = lean_nat_sub(v___x_1297_, v_startInclusive_1292_);
v___x_1299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
return v___x_1299_;
}
else
{
lean_object* v___x_1300_; 
v___x_1300_ = lean_box(0);
return v___x_1300_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f___boxed(lean_object* v_s_1301_, lean_object* v_pos_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_String_Slice_Pos_next_x3f(v_s_1301_, v_pos_1302_);
lean_dec(v_pos_1302_);
lean_dec_ref(v_s_1301_);
return v_res_1303_;
}
}
static lean_object* _init_l_String_Slice_Pos_next_x21___closed__2(void){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1306_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__1));
v___x_1307_ = lean_unsigned_to_nat(29u);
v___x_1308_ = lean_unsigned_to_nat(2077u);
v___x_1309_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__0));
v___x_1310_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1311_ = l_mkPanicMessageWithDecl(v___x_1310_, v___x_1309_, v___x_1308_, v___x_1307_, v___x_1306_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21(lean_object* v_s_1312_, lean_object* v_pos_1313_){
_start:
{
lean_object* v_str_1314_; lean_object* v_startInclusive_1315_; lean_object* v_endExclusive_1316_; lean_object* v___x_1317_; uint8_t v_decide_1318_; 
v_str_1314_ = lean_ctor_get(v_s_1312_, 0);
v_startInclusive_1315_ = lean_ctor_get(v_s_1312_, 1);
v_endExclusive_1316_ = lean_ctor_get(v_s_1312_, 2);
v___x_1317_ = lean_nat_sub(v_endExclusive_1316_, v_startInclusive_1315_);
v_decide_1318_ = lean_nat_dec_eq(v_pos_1313_, v___x_1317_);
lean_dec(v___x_1317_);
if (v_decide_1318_ == 0)
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = lean_nat_add(v_startInclusive_1315_, v_pos_1313_);
v___x_1320_ = lean_string_utf8_next_fast(v_str_1314_, v___x_1319_);
lean_dec(v___x_1319_);
v___x_1321_ = lean_nat_sub(v___x_1320_, v_startInclusive_1315_);
return v___x_1321_;
}
else
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1322_ = lean_obj_once(&l_String_Slice_Pos_next_x21___closed__2, &l_String_Slice_Pos_next_x21___closed__2_once, _init_l_String_Slice_Pos_next_x21___closed__2);
v___x_1323_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1322_);
return v___x_1323_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21___boxed(lean_object* v_s_1324_, lean_object* v_pos_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_String_Slice_Pos_next_x21(v_s_1324_, v_pos_1325_);
lean_dec(v_pos_1325_);
lean_dec_ref(v_s_1324_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f(lean_object* v_s_1327_, lean_object* v_pos_1328_){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1329_ = lean_unsigned_to_nat(0u);
v___x_1330_ = lean_string_utf8_byte_size(v_s_1327_);
v___x_1331_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1331_, 0, v_s_1327_);
lean_ctor_set(v___x_1331_, 1, v___x_1329_);
lean_ctor_set(v___x_1331_, 2, v___x_1330_);
v___x_1332_ = l_String_Slice_Pos_next_x3f(v___x_1331_, v_pos_1328_);
lean_dec_ref_known(v___x_1331_, 3);
if (lean_obj_tag(v___x_1332_) == 0)
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_box(0);
return v___x_1333_;
}
else
{
lean_object* v_val_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1341_; 
v_val_1334_ = lean_ctor_get(v___x_1332_, 0);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1336_ = v___x_1332_;
v_isShared_1337_ = v_isSharedCheck_1341_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_val_1334_);
lean_dec(v___x_1332_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1341_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1339_; 
if (v_isShared_1337_ == 0)
{
v___x_1339_ = v___x_1336_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_val_1334_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f___boxed(lean_object* v_s_1342_, lean_object* v_pos_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_String_Pos_next_x3f(v_s_1342_, v_pos_1343_);
lean_dec(v_pos_1343_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21(lean_object* v_s_1345_, lean_object* v_pos_1346_){
_start:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = lean_string_utf8_byte_size(v_s_1345_);
v___x_1349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1349_, 0, v_s_1345_);
lean_ctor_set(v___x_1349_, 1, v___x_1347_);
lean_ctor_set(v___x_1349_, 2, v___x_1348_);
v___x_1350_ = l_String_Slice_Pos_next_x21(v___x_1349_, v_pos_1346_);
lean_dec_ref_known(v___x_1349_, 3);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21___boxed(lean_object* v_s_1351_, lean_object* v_pos_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_String_Pos_next_x21(v_s_1351_, v_pos_1352_);
lean_dec(v_pos_1352_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_String_sliceTo(lean_object* v_s_1354_, lean_object* v_p_1355_){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = lean_unsigned_to_nat(0u);
v___x_1357_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1357_, 0, v_s_1354_);
lean_ctor_set(v___x_1357_, 1, v___x_1356_);
lean_ctor_set(v___x_1357_, 2, v_p_1355_);
return v___x_1357_;
}
}
LEAN_EXPORT lean_object* l_String_replaceEnd(lean_object* v_s_1358_, lean_object* v_p_1359_){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1360_ = lean_unsigned_to_nat(0u);
v___x_1361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1361_, 0, v_s_1358_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
lean_ctor_set(v___x_1361_, 2, v_p_1359_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_String_sliceFrom(lean_object* v_s_1362_, lean_object* v_p_1363_){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = lean_string_utf8_byte_size(v_s_1362_);
v___x_1365_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1365_, 0, v_s_1362_);
lean_ctor_set(v___x_1365_, 1, v_p_1363_);
lean_ctor_set(v___x_1365_, 2, v___x_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStart(lean_object* v_s_1366_, lean_object* v_p_1367_){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = lean_string_utf8_byte_size(v_s_1366_);
v___x_1369_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1369_, 0, v_s_1366_);
lean_ctor_set(v___x_1369_, 1, v_p_1367_);
lean_ctor_set(v___x_1369_, 2, v___x_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_String_slice___redArg(lean_object* v_s_1370_, lean_object* v_startInclusive_1371_, lean_object* v_endExclusive_1372_){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1373_, 0, v_s_1370_);
lean_ctor_set(v___x_1373_, 1, v_startInclusive_1371_);
lean_ctor_set(v___x_1373_, 2, v_endExclusive_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_String_slice(lean_object* v_s_1374_, lean_object* v_startInclusive_1375_, lean_object* v_endExclusive_1376_, lean_object* v_h_1377_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1378_, 0, v_s_1374_);
lean_ctor_set(v___x_1378_, 1, v_startInclusive_1375_);
lean_ctor_set(v___x_1378_, 2, v_endExclusive_1376_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x3f(lean_object* v_s_1379_, lean_object* v_startInclusive_1380_, lean_object* v_endExclusive_1381_){
_start:
{
uint8_t v___x_1382_; 
v___x_1382_ = lean_nat_dec_le(v_startInclusive_1380_, v_endExclusive_1381_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
lean_dec(v_endExclusive_1381_);
lean_dec(v_startInclusive_1380_);
lean_dec_ref(v_s_1379_);
v___x_1383_ = lean_box(0);
return v___x_1383_;
}
else
{
lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1384_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1384_, 0, v_s_1379_);
lean_ctor_set(v___x_1384_, 1, v_startInclusive_1380_);
lean_ctor_set(v___x_1384_, 2, v_endExclusive_1381_);
v___x_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
return v___x_1385_;
}
}
}
LEAN_EXPORT lean_object* l_String_slice_x21(lean_object* v_s_1386_, lean_object* v_p_u2081_1387_, lean_object* v_p_u2082_1388_){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1389_ = lean_unsigned_to_nat(0u);
v___x_1390_ = lean_string_utf8_byte_size(v_s_1386_);
v___x_1391_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1391_, 0, v_s_1386_);
lean_ctor_set(v___x_1391_, 1, v___x_1389_);
lean_ctor_set(v___x_1391_, 2, v___x_1390_);
v___x_1392_ = l_String_Slice_slice_x21(v___x_1391_, v_p_u2081_1387_, v_p_u2082_1388_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x21___boxed(lean_object* v_s_1393_, lean_object* v_p_u2081_1394_, lean_object* v_p_u2082_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_String_slice_x21(v_s_1393_, v_p_u2081_1394_, v_p_u2082_1395_);
lean_dec(v_p_u2082_1395_);
lean_dec(v_p_u2081_1394_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21(lean_object* v_s_1397_, lean_object* v_p_u2081_1398_, lean_object* v_p_u2082_1399_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = l_String_slice_x21(v_s_1397_, v_p_u2081_1398_, v_p_u2082_1399_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21___boxed(lean_object* v_s_1401_, lean_object* v_p_u2081_1402_, lean_object* v_p_u2082_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l_String_replaceStartEnd_x21(v_s_1401_, v_p_u2081_1402_, v_p_u2082_1403_);
lean_dec(v_p_u2082_1403_);
lean_dec(v_p_u2081_1402_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_1405_, lean_object* v_pos_1406_){
_start:
{
lean_object* v___x_1407_; 
v___x_1407_ = lean_nat_add(v_p_u2080_1405_, v_pos_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_1408_, lean_object* v_pos_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_String_Pos_ofSliceFrom___redArg(v_p_u2080_1408_, v_pos_1409_);
lean_dec(v_pos_1409_);
lean_dec(v_p_u2080_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom(lean_object* v_s_1411_, lean_object* v_p_u2080_1412_, lean_object* v_pos_1413_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = lean_nat_add(v_p_u2080_1412_, v_pos_1413_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___boxed(lean_object* v_s_1415_, lean_object* v_p_u2080_1416_, lean_object* v_pos_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_String_Pos_ofSliceFrom(v_s_1415_, v_p_u2080_1416_, v_pos_1417_);
lean_dec(v_pos_1417_);
lean_dec(v_p_u2080_1416_);
lean_dec_ref(v_s_1415_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_1419_, lean_object* v_pos_1420_){
_start:
{
lean_object* v___x_1421_; 
v___x_1421_ = lean_nat_add(v_p_u2080_1419_, v_pos_1420_);
return v___x_1421_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_1422_, lean_object* v_pos_1423_){
_start:
{
lean_object* v_res_1424_; 
v_res_1424_ = l_String_Pos_ofReplaceStart___redArg(v_p_u2080_1422_, v_pos_1423_);
lean_dec(v_pos_1423_);
lean_dec(v_p_u2080_1422_);
return v_res_1424_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart(lean_object* v_s_1425_, lean_object* v_p_u2080_1426_, lean_object* v_pos_1427_){
_start:
{
lean_object* v___x_1428_; 
v___x_1428_ = lean_nat_add(v_p_u2080_1426_, v_pos_1427_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___boxed(lean_object* v_s_1429_, lean_object* v_p_u2080_1430_, lean_object* v_pos_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_String_Pos_ofReplaceStart(v_s_1429_, v_p_u2080_1430_, v_pos_1431_);
lean_dec(v_pos_1431_);
lean_dec(v_p_u2080_1430_);
lean_dec_ref(v_s_1429_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg(lean_object* v_p_u2080_1433_, lean_object* v_pos_1434_){
_start:
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_nat_sub(v_pos_1434_, v_p_u2080_1433_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_1436_, lean_object* v_pos_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_String_Pos_sliceFrom___redArg(v_p_u2080_1436_, v_pos_1437_);
lean_dec(v_pos_1437_);
lean_dec(v_p_u2080_1436_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom(lean_object* v_s_1439_, lean_object* v_p_u2080_1440_, lean_object* v_pos_1441_, lean_object* v_h_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_nat_sub(v_pos_1441_, v_p_u2080_1440_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___boxed(lean_object* v_s_1444_, lean_object* v_p_u2080_1445_, lean_object* v_pos_1446_, lean_object* v_h_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l_String_Pos_sliceFrom(v_s_1444_, v_p_u2080_1445_, v_pos_1446_, v_h_1447_);
lean_dec(v_pos_1446_);
lean_dec(v_p_u2080_1445_);
lean_dec_ref(v_s_1444_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_1449_, lean_object* v_pos_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = lean_nat_sub(v_pos_1450_, v_p_u2080_1449_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_1452_, lean_object* v_pos_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_String_Pos_toReplaceStart___redArg(v_p_u2080_1452_, v_pos_1453_);
lean_dec(v_pos_1453_);
lean_dec(v_p_u2080_1452_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart(lean_object* v_s_1455_, lean_object* v_p_u2080_1456_, lean_object* v_pos_1457_, lean_object* v_h_1458_){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = lean_nat_sub(v_pos_1457_, v_p_u2080_1456_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___boxed(lean_object* v_s_1460_, lean_object* v_p_u2080_1461_, lean_object* v_pos_1462_, lean_object* v_h_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_String_Pos_toReplaceStart(v_s_1460_, v_p_u2080_1461_, v_pos_1462_, v_h_1463_);
lean_dec(v_pos_1462_);
lean_dec(v_p_u2080_1461_);
lean_dec_ref(v_s_1460_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg(lean_object* v_pos_1465_){
_start:
{
lean_inc(v_pos_1465_);
return v_pos_1465_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_String_Pos_ofSliceTo___redArg(v_pos_1466_);
lean_dec(v_pos_1466_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo(lean_object* v_s_1468_, lean_object* v_p_u2080_1469_, lean_object* v_pos_1470_){
_start:
{
lean_inc(v_pos_1470_);
return v_pos_1470_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___boxed(lean_object* v_s_1471_, lean_object* v_p_u2080_1472_, lean_object* v_pos_1473_){
_start:
{
lean_object* v_res_1474_; 
v_res_1474_ = l_String_Pos_ofSliceTo(v_s_1471_, v_p_u2080_1472_, v_pos_1473_);
lean_dec(v_pos_1473_);
lean_dec(v_p_u2080_1472_);
lean_dec_ref(v_s_1471_);
return v_res_1474_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg(lean_object* v_pos_1475_){
_start:
{
lean_inc(v_pos_1475_);
return v_pos_1475_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l_String_Pos_ofReplaceEnd___redArg(v_pos_1476_);
lean_dec(v_pos_1476_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd(lean_object* v_s_1478_, lean_object* v_p_u2080_1479_, lean_object* v_pos_1480_){
_start:
{
lean_inc(v_pos_1480_);
return v_pos_1480_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___boxed(lean_object* v_s_1481_, lean_object* v_p_u2080_1482_, lean_object* v_pos_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_String_Pos_ofReplaceEnd(v_s_1481_, v_p_u2080_1482_, v_pos_1483_);
lean_dec(v_pos_1483_);
lean_dec(v_p_u2080_1482_);
lean_dec_ref(v_s_1481_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg(lean_object* v_pos_1485_){
_start:
{
lean_inc(v_pos_1485_);
return v_pos_1485_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg___boxed(lean_object* v_pos_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_String_Pos_sliceTo___redArg(v_pos_1486_);
lean_dec(v_pos_1486_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo(lean_object* v_s_1488_, lean_object* v_p_u2080_1489_, lean_object* v_pos_1490_, lean_object* v_h_1491_){
_start:
{
lean_inc(v_pos_1490_);
return v_pos_1490_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___boxed(lean_object* v_s_1492_, lean_object* v_p_u2080_1493_, lean_object* v_pos_1494_, lean_object* v_h_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_String_Pos_sliceTo(v_s_1492_, v_p_u2080_1493_, v_pos_1494_, v_h_1495_);
lean_dec(v_pos_1494_);
lean_dec(v_p_u2080_1493_);
lean_dec_ref(v_s_1492_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg(lean_object* v_pos_1497_){
_start:
{
lean_inc(v_pos_1497_);
return v_pos_1497_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_String_Pos_toReplaceEnd___redArg(v_pos_1498_);
lean_dec(v_pos_1498_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd(lean_object* v_s_1500_, lean_object* v_p_u2080_1501_, lean_object* v_pos_1502_, lean_object* v_h_1503_){
_start:
{
lean_inc(v_pos_1502_);
return v_pos_1502_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___boxed(lean_object* v_s_1504_, lean_object* v_p_u2080_1505_, lean_object* v_pos_1506_, lean_object* v_h_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_String_Pos_toReplaceEnd(v_s_1504_, v_p_u2080_1505_, v_pos_1506_, v_h_1507_);
lean_dec(v_pos_1506_);
lean_dec(v_p_u2080_1505_);
lean_dec_ref(v_s_1504_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg(lean_object* v_p_u2080_1509_, lean_object* v_pos_1510_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = lean_nat_add(v_p_u2080_1509_, v_pos_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1512_, lean_object* v_pos_1513_){
_start:
{
lean_object* v_res_1514_; 
v_res_1514_ = l_String_Slice_Pos_ofSlice___redArg(v_p_u2080_1512_, v_pos_1513_);
lean_dec(v_pos_1513_);
lean_dec(v_p_u2080_1512_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice(lean_object* v_s_1515_, lean_object* v_p_u2080_1516_, lean_object* v_p_u2081_1517_, lean_object* v_h_1518_, lean_object* v_pos_1519_){
_start:
{
lean_object* v___x_1520_; 
v___x_1520_ = lean_nat_add(v_p_u2080_1516_, v_pos_1519_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___boxed(lean_object* v_s_1521_, lean_object* v_p_u2080_1522_, lean_object* v_p_u2081_1523_, lean_object* v_h_1524_, lean_object* v_pos_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l_String_Slice_Pos_ofSlice(v_s_1521_, v_p_u2080_1522_, v_p_u2081_1523_, v_h_1524_, v_pos_1525_);
lean_dec(v_pos_1525_);
lean_dec(v_p_u2081_1523_);
lean_dec(v_p_u2080_1522_);
lean_dec_ref(v_s_1521_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg(lean_object* v_p_u2080_1527_, lean_object* v_pos_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_nat_add(v_p_u2080_1527_, v_pos_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1530_, lean_object* v_pos_1531_){
_start:
{
lean_object* v_res_1532_; 
v_res_1532_ = l_String_Pos_ofSlice___redArg(v_p_u2080_1530_, v_pos_1531_);
lean_dec(v_pos_1531_);
lean_dec(v_p_u2080_1530_);
return v_res_1532_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice(lean_object* v_s_1533_, lean_object* v_p_u2080_1534_, lean_object* v_p_u2081_1535_, lean_object* v_h_1536_, lean_object* v_pos_1537_){
_start:
{
lean_object* v___x_1538_; 
v___x_1538_ = lean_nat_add(v_p_u2080_1534_, v_pos_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___boxed(lean_object* v_s_1539_, lean_object* v_p_u2080_1540_, lean_object* v_p_u2081_1541_, lean_object* v_h_1542_, lean_object* v_pos_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l_String_Pos_ofSlice(v_s_1539_, v_p_u2080_1540_, v_p_u2081_1541_, v_h_1542_, v_pos_1543_);
lean_dec(v_pos_1543_);
lean_dec(v_p_u2081_1541_);
lean_dec(v_p_u2080_1540_);
lean_dec_ref(v_s_1539_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg(lean_object* v_pos_1545_, lean_object* v_p_u2080_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_nat_sub(v_pos_1545_, v_p_u2080_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg___boxed(lean_object* v_pos_1548_, lean_object* v_p_u2080_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l_String_Slice_Pos_slice___redArg(v_pos_1548_, v_p_u2080_1549_);
lean_dec(v_p_u2080_1549_);
lean_dec(v_pos_1548_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice(lean_object* v_s_1551_, lean_object* v_pos_1552_, lean_object* v_p_u2080_1553_, lean_object* v_p_u2081_1554_, lean_object* v_h_u2081_1555_, lean_object* v_h_u2082_1556_){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_nat_sub(v_pos_1552_, v_p_u2080_1553_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___boxed(lean_object* v_s_1558_, lean_object* v_pos_1559_, lean_object* v_p_u2080_1560_, lean_object* v_p_u2081_1561_, lean_object* v_h_u2081_1562_, lean_object* v_h_u2082_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l_String_Slice_Pos_slice(v_s_1558_, v_pos_1559_, v_p_u2080_1560_, v_p_u2081_1561_, v_h_u2081_1562_, v_h_u2082_1563_);
lean_dec(v_p_u2081_1561_);
lean_dec(v_p_u2080_1560_);
lean_dec(v_pos_1559_);
lean_dec_ref(v_s_1558_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg(lean_object* v_pos_1565_, lean_object* v_p_u2080_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_nat_sub(v_pos_1565_, v_p_u2080_1566_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg___boxed(lean_object* v_pos_1568_, lean_object* v_p_u2080_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_String_Pos_slice___redArg(v_pos_1568_, v_p_u2080_1569_);
lean_dec(v_p_u2080_1569_);
lean_dec(v_pos_1568_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice(lean_object* v_s_1571_, lean_object* v_pos_1572_, lean_object* v_p_u2080_1573_, lean_object* v_p_u2081_1574_, lean_object* v_h_u2081_1575_, lean_object* v_h_u2082_1576_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_nat_sub(v_pos_1572_, v_p_u2080_1573_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___boxed(lean_object* v_s_1578_, lean_object* v_pos_1579_, lean_object* v_p_u2080_1580_, lean_object* v_p_u2081_1581_, lean_object* v_h_u2081_1582_, lean_object* v_h_u2082_1583_){
_start:
{
lean_object* v_res_1584_; 
v_res_1584_ = l_String_Pos_slice(v_s_1578_, v_pos_1579_, v_p_u2080_1580_, v_p_u2081_1581_, v_h_u2081_1582_, v_h_u2082_1583_);
lean_dec(v_p_u2081_1581_);
lean_dec(v_p_u2080_1580_);
lean_dec(v_pos_1579_);
lean_dec_ref(v_s_1578_);
return v_res_1584_;
}
}
static lean_object* _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1587_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__1));
v___x_1588_ = lean_unsigned_to_nat(4u);
v___x_1589_ = lean_unsigned_to_nat(2629u);
v___x_1590_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__0));
v___x_1591_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1592_ = l_mkPanicMessageWithDecl(v___x_1591_, v___x_1590_, v___x_1589_, v___x_1588_, v___x_1587_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg(lean_object* v_pos_1593_, lean_object* v_p_u2080_1594_, lean_object* v_p_u2081_1595_){
_start:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_le(v_p_u2080_1594_, v_pos_1593_);
if (v___x_1600_ == 0)
{
goto v___jp_1596_;
}
else
{
uint8_t v___x_1601_; 
v___x_1601_ = lean_nat_dec_le(v_pos_1593_, v_p_u2081_1595_);
if (v___x_1601_ == 0)
{
goto v___jp_1596_;
}
else
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_nat_sub(v_pos_1593_, v_p_u2080_1594_);
return v___x_1602_;
}
}
v___jp_1596_:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1597_ = lean_unsigned_to_nat(0u);
v___x_1598_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1599_ = l_panic___redArg(v___x_1597_, v___x_1598_);
return v___x_1599_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1603_, lean_object* v_p_u2080_1604_, lean_object* v_p_u2081_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_String_Slice_Pos_sliceOrPanic___redArg(v_pos_1603_, v_p_u2080_1604_, v_p_u2081_1605_);
lean_dec(v_p_u2081_1605_);
lean_dec(v_p_u2080_1604_);
lean_dec(v_pos_1603_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic(lean_object* v_s_1607_, lean_object* v_pos_1608_, lean_object* v_p_u2080_1609_, lean_object* v_p_u2081_1610_, lean_object* v_h_1611_){
_start:
{
uint8_t v___x_1616_; 
v___x_1616_ = lean_nat_dec_le(v_p_u2080_1609_, v_pos_1608_);
if (v___x_1616_ == 0)
{
goto v___jp_1612_;
}
else
{
uint8_t v___x_1617_; 
v___x_1617_ = lean_nat_dec_le(v_pos_1608_, v_p_u2081_1610_);
if (v___x_1617_ == 0)
{
goto v___jp_1612_;
}
else
{
lean_object* v___x_1618_; 
v___x_1618_ = lean_nat_sub(v_pos_1608_, v_p_u2080_1609_);
return v___x_1618_;
}
}
v___jp_1612_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1613_ = lean_unsigned_to_nat(0u);
v___x_1614_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1615_ = l_panic___redArg(v___x_1613_, v___x_1614_);
return v___x_1615_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___boxed(lean_object* v_s_1619_, lean_object* v_pos_1620_, lean_object* v_p_u2080_1621_, lean_object* v_p_u2081_1622_, lean_object* v_h_1623_){
_start:
{
lean_object* v_res_1624_; 
v_res_1624_ = l_String_Slice_Pos_sliceOrPanic(v_s_1619_, v_pos_1620_, v_p_u2080_1621_, v_p_u2081_1622_, v_h_1623_);
lean_dec(v_p_u2081_1622_);
lean_dec(v_p_u2080_1621_);
lean_dec(v_pos_1620_);
lean_dec_ref(v_s_1619_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg(lean_object* v_pos_1625_, lean_object* v_p_u2080_1626_, lean_object* v_p_u2081_1627_){
_start:
{
uint8_t v___x_1632_; 
v___x_1632_ = lean_nat_dec_le(v_p_u2080_1626_, v_pos_1625_);
if (v___x_1632_ == 0)
{
goto v___jp_1628_;
}
else
{
uint8_t v___x_1633_; 
v___x_1633_ = lean_nat_dec_le(v_pos_1625_, v_p_u2081_1627_);
if (v___x_1633_ == 0)
{
goto v___jp_1628_;
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_nat_sub(v_pos_1625_, v_p_u2080_1626_);
return v___x_1634_;
}
}
v___jp_1628_:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = lean_unsigned_to_nat(0u);
v___x_1630_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1631_ = l_panic___redArg(v___x_1629_, v___x_1630_);
return v___x_1631_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1635_, lean_object* v_p_u2080_1636_, lean_object* v_p_u2081_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l_String_Pos_sliceOrPanic___redArg(v_pos_1635_, v_p_u2080_1636_, v_p_u2081_1637_);
lean_dec(v_p_u2081_1637_);
lean_dec(v_p_u2080_1636_);
lean_dec(v_pos_1635_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic(lean_object* v_s_1639_, lean_object* v_pos_1640_, lean_object* v_p_u2080_1641_, lean_object* v_p_u2081_1642_, lean_object* v_h_1643_){
_start:
{
uint8_t v___x_1648_; 
v___x_1648_ = lean_nat_dec_le(v_p_u2080_1641_, v_pos_1640_);
if (v___x_1648_ == 0)
{
goto v___jp_1644_;
}
else
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_nat_dec_le(v_pos_1640_, v_p_u2081_1642_);
if (v___x_1649_ == 0)
{
goto v___jp_1644_;
}
else
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_nat_sub(v_pos_1640_, v_p_u2080_1641_);
return v___x_1650_;
}
}
v___jp_1644_:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1647_ = l_panic___redArg(v___x_1645_, v___x_1646_);
return v___x_1647_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___boxed(lean_object* v_s_1651_, lean_object* v_pos_1652_, lean_object* v_p_u2080_1653_, lean_object* v_p_u2081_1654_, lean_object* v_h_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_String_Pos_sliceOrPanic(v_s_1651_, v_pos_1652_, v_p_u2080_1653_, v_p_u2081_1654_, v_h_1655_);
lean_dec(v_p_u2081_1654_);
lean_dec(v_p_u2080_1653_);
lean_dec(v_pos_1652_);
lean_dec_ref(v_s_1651_);
return v_res_1656_;
}
}
static lean_object* _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1658_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_1659_ = lean_unsigned_to_nat(4u);
v___x_1660_ = lean_unsigned_to_nat(2653u);
v___x_1661_ = ((lean_object*)(l_String_Slice_Pos_ofSlice_x21___redArg___closed__0));
v___x_1662_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1663_ = l_mkPanicMessageWithDecl(v___x_1662_, v___x_1661_, v___x_1660_, v___x_1659_, v___x_1658_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1664_, lean_object* v_p_u2081_1665_, lean_object* v_pos_1666_){
_start:
{
uint8_t v___x_1667_; 
v___x_1667_ = lean_nat_dec_le(v_p_u2080_1664_, v_p_u2081_1665_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1668_ = lean_unsigned_to_nat(0u);
v___x_1669_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1670_ = l_panic___redArg(v___x_1668_, v___x_1669_);
return v___x_1670_;
}
else
{
lean_object* v___x_1671_; 
v___x_1671_ = lean_nat_add(v_p_u2080_1664_, v_pos_1666_);
return v___x_1671_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1672_, lean_object* v_p_u2081_1673_, lean_object* v_pos_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_String_Slice_Pos_ofSlice_x21___redArg(v_p_u2080_1672_, v_p_u2081_1673_, v_pos_1674_);
lean_dec(v_pos_1674_);
lean_dec(v_p_u2081_1673_);
lean_dec(v_p_u2080_1672_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21(lean_object* v_s_1676_, lean_object* v_p_u2080_1677_, lean_object* v_p_u2081_1678_, lean_object* v_pos_1679_){
_start:
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_nat_dec_le(v_p_u2080_1677_, v_p_u2081_1678_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = lean_unsigned_to_nat(0u);
v___x_1682_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1683_ = l_panic___redArg(v___x_1681_, v___x_1682_);
return v___x_1683_;
}
else
{
lean_object* v___x_1684_; 
v___x_1684_ = lean_nat_add(v_p_u2080_1677_, v_pos_1679_);
return v___x_1684_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___boxed(lean_object* v_s_1685_, lean_object* v_p_u2080_1686_, lean_object* v_p_u2081_1687_, lean_object* v_pos_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_String_Slice_Pos_ofSlice_x21(v_s_1685_, v_p_u2080_1686_, v_p_u2081_1687_, v_pos_1688_);
lean_dec(v_pos_1688_);
lean_dec(v_p_u2081_1687_);
lean_dec(v_p_u2080_1686_);
lean_dec_ref(v_s_1685_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1690_, lean_object* v_p_u2081_1691_, lean_object* v_pos_1692_){
_start:
{
uint8_t v___x_1693_; 
v___x_1693_ = lean_nat_dec_le(v_p_u2080_1690_, v_p_u2081_1691_);
if (v___x_1693_ == 0)
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1694_ = lean_unsigned_to_nat(0u);
v___x_1695_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1696_ = l_panic___redArg(v___x_1694_, v___x_1695_);
return v___x_1696_;
}
else
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_nat_add(v_p_u2080_1690_, v_pos_1692_);
return v___x_1697_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1698_, lean_object* v_p_u2081_1699_, lean_object* v_pos_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = l_String_Pos_ofSlice_x21___redArg(v_p_u2080_1698_, v_p_u2081_1699_, v_pos_1700_);
lean_dec(v_pos_1700_);
lean_dec(v_p_u2081_1699_);
lean_dec(v_p_u2080_1698_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21(lean_object* v_s_1702_, lean_object* v_p_u2080_1703_, lean_object* v_p_u2081_1704_, lean_object* v_pos_1705_){
_start:
{
uint8_t v___x_1706_; 
v___x_1706_ = lean_nat_dec_le(v_p_u2080_1703_, v_p_u2081_1704_);
if (v___x_1706_ == 0)
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1707_ = lean_unsigned_to_nat(0u);
v___x_1708_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1709_ = l_panic___redArg(v___x_1707_, v___x_1708_);
return v___x_1709_;
}
else
{
lean_object* v___x_1710_; 
v___x_1710_ = lean_nat_add(v_p_u2080_1703_, v_pos_1705_);
return v___x_1710_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___boxed(lean_object* v_s_1711_, lean_object* v_p_u2080_1712_, lean_object* v_p_u2081_1713_, lean_object* v_pos_1714_){
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l_String_Pos_ofSlice_x21(v_s_1711_, v_p_u2080_1712_, v_p_u2081_1713_, v_pos_1714_);
lean_dec(v_pos_1714_);
lean_dec(v_p_u2081_1713_);
lean_dec(v_p_u2080_1712_);
lean_dec_ref(v_s_1711_);
return v_res_1715_;
}
}
static lean_object* _init_l_String_Slice_Pos_slice_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1718_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__1));
v___x_1719_ = lean_unsigned_to_nat(4u);
v___x_1720_ = lean_unsigned_to_nat(2671u);
v___x_1721_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__0));
v___x_1722_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1723_ = l_mkPanicMessageWithDecl(v___x_1722_, v___x_1721_, v___x_1720_, v___x_1719_, v___x_1718_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg(lean_object* v_pos_1724_, lean_object* v_p_u2080_1725_, lean_object* v_p_u2081_1726_){
_start:
{
uint8_t v___x_1731_; 
v___x_1731_ = lean_nat_dec_le(v_p_u2080_1725_, v_pos_1724_);
if (v___x_1731_ == 0)
{
goto v___jp_1727_;
}
else
{
uint8_t v___x_1732_; 
v___x_1732_ = lean_nat_dec_le(v_pos_1724_, v_p_u2081_1726_);
if (v___x_1732_ == 0)
{
goto v___jp_1727_;
}
else
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_nat_sub(v_pos_1724_, v_p_u2080_1725_);
return v___x_1733_;
}
}
v___jp_1727_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1728_ = lean_unsigned_to_nat(0u);
v___x_1729_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1730_ = l_panic___redArg(v___x_1728_, v___x_1729_);
return v___x_1730_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1734_, lean_object* v_p_u2080_1735_, lean_object* v_p_u2081_1736_){
_start:
{
lean_object* v_res_1737_; 
v_res_1737_ = l_String_Slice_Pos_slice_x21___redArg(v_pos_1734_, v_p_u2080_1735_, v_p_u2081_1736_);
lean_dec(v_p_u2081_1736_);
lean_dec(v_p_u2080_1735_);
lean_dec(v_pos_1734_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21(lean_object* v_s_1738_, lean_object* v_pos_1739_, lean_object* v_p_u2080_1740_, lean_object* v_p_u2081_1741_){
_start:
{
uint8_t v___x_1746_; 
v___x_1746_ = lean_nat_dec_le(v_p_u2080_1740_, v_pos_1739_);
if (v___x_1746_ == 0)
{
goto v___jp_1742_;
}
else
{
uint8_t v___x_1747_; 
v___x_1747_ = lean_nat_dec_le(v_pos_1739_, v_p_u2081_1741_);
if (v___x_1747_ == 0)
{
goto v___jp_1742_;
}
else
{
lean_object* v___x_1748_; 
v___x_1748_ = lean_nat_sub(v_pos_1739_, v_p_u2080_1740_);
return v___x_1748_;
}
}
v___jp_1742_:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1743_ = lean_unsigned_to_nat(0u);
v___x_1744_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1745_ = l_panic___redArg(v___x_1743_, v___x_1744_);
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___boxed(lean_object* v_s_1749_, lean_object* v_pos_1750_, lean_object* v_p_u2080_1751_, lean_object* v_p_u2081_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l_String_Slice_Pos_slice_x21(v_s_1749_, v_pos_1750_, v_p_u2080_1751_, v_p_u2081_1752_);
lean_dec(v_p_u2081_1752_);
lean_dec(v_p_u2080_1751_);
lean_dec(v_pos_1750_);
lean_dec_ref(v_s_1749_);
return v_res_1753_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg(lean_object* v_pos_1754_, lean_object* v_p_u2080_1755_, lean_object* v_p_u2081_1756_){
_start:
{
uint8_t v___x_1761_; 
v___x_1761_ = lean_nat_dec_le(v_p_u2080_1755_, v_pos_1754_);
if (v___x_1761_ == 0)
{
goto v___jp_1757_;
}
else
{
uint8_t v___x_1762_; 
v___x_1762_ = lean_nat_dec_le(v_pos_1754_, v_p_u2081_1756_);
if (v___x_1762_ == 0)
{
goto v___jp_1757_;
}
else
{
lean_object* v___x_1763_; 
v___x_1763_ = lean_nat_sub(v_pos_1754_, v_p_u2080_1755_);
return v___x_1763_;
}
}
v___jp_1757_:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1758_ = lean_unsigned_to_nat(0u);
v___x_1759_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1760_ = l_panic___redArg(v___x_1758_, v___x_1759_);
return v___x_1760_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1764_, lean_object* v_p_u2080_1765_, lean_object* v_p_u2081_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_String_Pos_slice_x21___redArg(v_pos_1764_, v_p_u2080_1765_, v_p_u2081_1766_);
lean_dec(v_p_u2081_1766_);
lean_dec(v_p_u2080_1765_);
lean_dec(v_pos_1764_);
return v_res_1767_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21(lean_object* v_s_1768_, lean_object* v_pos_1769_, lean_object* v_p_u2080_1770_, lean_object* v_p_u2081_1771_){
_start:
{
uint8_t v___x_1776_; 
v___x_1776_ = lean_nat_dec_le(v_p_u2080_1770_, v_pos_1769_);
if (v___x_1776_ == 0)
{
goto v___jp_1772_;
}
else
{
uint8_t v___x_1777_; 
v___x_1777_ = lean_nat_dec_le(v_pos_1769_, v_p_u2081_1771_);
if (v___x_1777_ == 0)
{
goto v___jp_1772_;
}
else
{
lean_object* v___x_1778_; 
v___x_1778_ = lean_nat_sub(v_pos_1769_, v_p_u2080_1770_);
return v___x_1778_;
}
}
v___jp_1772_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1773_ = lean_unsigned_to_nat(0u);
v___x_1774_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1775_ = l_panic___redArg(v___x_1773_, v___x_1774_);
return v___x_1775_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___boxed(lean_object* v_s_1779_, lean_object* v_pos_1780_, lean_object* v_p_u2080_1781_, lean_object* v_p_u2081_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_String_Pos_slice_x21(v_s_1779_, v_pos_1780_, v_p_u2080_1781_, v_p_u2081_1782_);
lean_dec(v_p_u2081_1782_);
lean_dec(v_p_u2080_1781_);
lean_dec(v_pos_1780_);
lean_dec_ref(v_s_1779_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract(lean_object* v_s_1784_, lean_object* v_p_u2080_1785_, lean_object* v_p_u2081_1786_){
_start:
{
lean_object* v_str_1787_; lean_object* v_startInclusive_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v_str_1787_ = lean_ctor_get(v_s_1784_, 0);
v_startInclusive_1788_ = lean_ctor_get(v_s_1784_, 1);
v___x_1789_ = lean_nat_add(v_startInclusive_1788_, v_p_u2080_1785_);
v___x_1790_ = lean_nat_add(v_startInclusive_1788_, v_p_u2081_1786_);
v___x_1791_ = lean_string_utf8_extract_fast(v_str_1787_, v___x_1789_, v___x_1790_);
lean_dec(v___x_1790_);
lean_dec(v___x_1789_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract___boxed(lean_object* v_s_1792_, lean_object* v_p_u2080_1793_, lean_object* v_p_u2081_1794_){
_start:
{
lean_object* v_res_1795_; 
v_res_1795_ = l_String_Slice_extract(v_s_1792_, v_p_u2080_1793_, v_p_u2081_1794_);
lean_dec(v_p_u2081_1794_);
lean_dec(v_p_u2080_1793_);
lean_dec_ref(v_s_1792_);
return v_res_1795_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn(lean_object* v_s_1796_, lean_object* v_p_1797_, lean_object* v_n_1798_){
_start:
{
lean_object* v_zero_1799_; uint8_t v_isZero_1800_; 
v_zero_1799_ = lean_unsigned_to_nat(0u);
v_isZero_1800_ = lean_nat_dec_eq(v_n_1798_, v_zero_1799_);
if (v_isZero_1800_ == 1)
{
lean_dec(v_n_1798_);
return v_p_1797_;
}
else
{
lean_object* v_str_1801_; lean_object* v_startInclusive_1802_; lean_object* v_endExclusive_1803_; lean_object* v___x_1804_; uint8_t v_decide_1805_; 
v_str_1801_ = lean_ctor_get(v_s_1796_, 0);
v_startInclusive_1802_ = lean_ctor_get(v_s_1796_, 1);
v_endExclusive_1803_ = lean_ctor_get(v_s_1796_, 2);
v___x_1804_ = lean_nat_sub(v_endExclusive_1803_, v_startInclusive_1802_);
v_decide_1805_ = lean_nat_dec_eq(v_p_1797_, v___x_1804_);
lean_dec(v___x_1804_);
if (v_decide_1805_ == 0)
{
lean_object* v_one_1806_; lean_object* v_n_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_one_1806_ = lean_unsigned_to_nat(1u);
v_n_1807_ = lean_nat_sub(v_n_1798_, v_one_1806_);
lean_dec(v_n_1798_);
v___x_1808_ = lean_nat_add(v_startInclusive_1802_, v_p_1797_);
lean_dec(v_p_1797_);
v___x_1809_ = lean_string_utf8_next_fast(v_str_1801_, v___x_1808_);
lean_dec(v___x_1808_);
v___x_1810_ = lean_nat_sub(v___x_1809_, v_startInclusive_1802_);
v_p_1797_ = v___x_1810_;
v_n_1798_ = v_n_1807_;
goto _start;
}
else
{
lean_dec(v_n_1798_);
return v_p_1797_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn___boxed(lean_object* v_s_1812_, lean_object* v_p_1813_, lean_object* v_n_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l_String_Slice_Pos_nextn(v_s_1812_, v_p_1813_, v_n_1814_);
lean_dec_ref(v_s_1812_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_nextn(lean_object* v_s_1816_, lean_object* v_p_1817_, lean_object* v_n_1818_){
_start:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = lean_string_utf8_byte_size(v_s_1816_);
v___x_1821_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1821_, 0, v_s_1816_);
lean_ctor_set(v___x_1821_, 1, v___x_1819_);
lean_ctor_set(v___x_1821_, 2, v___x_1820_);
v___x_1822_ = l_String_Slice_Pos_nextn(v___x_1821_, v_p_1817_, v_n_1818_);
lean_dec_ref_known(v___x_1821_, 3);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next___boxed(lean_object* v_s_1825_, lean_object* v_p_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = lean_string_utf8_next(v_s_1825_, v_p_1826_);
lean_dec(v_p_1826_);
lean_dec_ref(v_s_1825_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_String_next___boxed(lean_object* v_s_1830_, lean_object* v_p_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = lean_string_utf8_next(v_s_1830_, v_p_1831_);
lean_dec(v_p_1831_);
lean_dec_ref(v_s_1830_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux(lean_object* v_x_1833_, lean_object* v_x_1834_, lean_object* v_x_1835_){
_start:
{
if (lean_obj_tag(v_x_1833_) == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
lean_dec(v_x_1834_);
v___x_1836_ = lean_unsigned_to_nat(1u);
v___x_1837_ = lean_nat_sub(v_x_1835_, v___x_1836_);
return v___x_1837_;
}
else
{
lean_object* v_head_1838_; lean_object* v_tail_1839_; lean_object* v___y_1841_; uint32_t v___x_1845_; uint32_t v___x_1846_; uint8_t v___x_1847_; 
v_head_1838_ = lean_ctor_get(v_x_1833_, 0);
v_tail_1839_ = lean_ctor_get(v_x_1833_, 1);
v___x_1845_ = 127;
v___x_1846_ = lean_unbox_uint32(v_head_1838_);
v___x_1847_ = lean_uint32_dec_le(v___x_1846_, v___x_1845_);
if (v___x_1847_ == 0)
{
uint32_t v___x_1848_; uint32_t v___x_1849_; uint8_t v___x_1850_; 
v___x_1848_ = 2047;
v___x_1849_ = lean_unbox_uint32(v_head_1838_);
v___x_1850_ = lean_uint32_dec_le(v___x_1849_, v___x_1848_);
if (v___x_1850_ == 0)
{
uint32_t v___x_1851_; uint32_t v___x_1852_; uint8_t v___x_1853_; 
v___x_1851_ = 65535;
v___x_1852_ = lean_unbox_uint32(v_head_1838_);
v___x_1853_ = lean_uint32_dec_le(v___x_1852_, v___x_1851_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_unsigned_to_nat(4u);
v___y_1841_ = v___x_1854_;
goto v___jp_1840_;
}
else
{
lean_object* v___x_1855_; 
v___x_1855_ = lean_unsigned_to_nat(3u);
v___y_1841_ = v___x_1855_;
goto v___jp_1840_;
}
}
else
{
lean_object* v___x_1856_; 
v___x_1856_ = lean_unsigned_to_nat(2u);
v___y_1841_ = v___x_1856_;
goto v___jp_1840_;
}
}
else
{
lean_object* v___x_1857_; 
v___x_1857_ = lean_unsigned_to_nat(1u);
v___y_1841_ = v___x_1857_;
goto v___jp_1840_;
}
v___jp_1840_:
{
lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = lean_nat_add(v_x_1834_, v___y_1841_);
v___x_1843_ = lean_nat_dec_le(v_x_1835_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_dec(v_x_1834_);
v_x_1833_ = v_tail_1839_;
v_x_1834_ = v___x_1842_;
goto _start;
}
else
{
lean_dec(v___x_1842_);
return v_x_1834_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux___boxed(lean_object* v_x_1858_, lean_object* v_x_1859_, lean_object* v_x_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l_String_Pos_Raw_utf8PrevAux(v_x_1858_, v_x_1859_, v_x_1860_);
lean_dec(v_x_1860_);
lean_dec(v_x_1858_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux(lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_String_Pos_Raw_utf8PrevAux(v_a_1862_, v_a_1863_, v_a_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux___boxed(lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v_res_1869_; 
v_res_1869_ = l_String_utf8PrevAux(v_a_1866_, v_a_1867_, v_a_1868_);
lean_dec(v_a_1868_);
lean_dec(v_a_1866_);
return v_res_1869_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1872_, lean_object* v_a_00___x40___internal___hyg_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1872_, v_a_00___x40___internal___hyg_1873_);
lean_dec(v_a_00___x40___internal___hyg_1873_);
lean_dec_ref(v_a_00___x40___internal___hyg_1872_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_String_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1877_, lean_object* v_a_00___x40___internal___hyg_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1877_, v_a_00___x40___internal___hyg_1878_);
lean_dec(v_a_00___x40___internal___hyg_1878_);
lean_dec_ref(v_a_00___x40___internal___hyg_1877_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1882_, lean_object* v_a_00___x40___internal___hyg_1883_){
_start:
{
uint8_t v_res_1884_; lean_object* v_r_1885_; 
v_res_1884_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1882_, v_a_00___x40___internal___hyg_1883_);
lean_dec(v_a_00___x40___internal___hyg_1883_);
lean_dec_ref(v_a_00___x40___internal___hyg_1882_);
v_r_1885_ = lean_box(v_res_1884_);
return v_r_1885_;
}
}
LEAN_EXPORT lean_object* l_String_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1888_, lean_object* v_a_00___x40___internal___hyg_1889_){
_start:
{
uint8_t v_res_1890_; lean_object* v_r_1891_; 
v_res_1890_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1888_, v_a_00___x40___internal___hyg_1889_);
lean_dec(v_a_00___x40___internal___hyg_1889_);
lean_dec_ref(v_a_00___x40___internal___hyg_1888_);
v_r_1891_ = lean_box(v_res_1890_);
return v_r_1891_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x27___boxed(lean_object* v_s_1895_, lean_object* v_p_1896_, lean_object* v_h_1897_){
_start:
{
uint32_t v_res_1898_; lean_object* v_r_1899_; 
v_res_1898_ = lean_string_utf8_get_fast(v_s_1895_, v_p_1896_);
lean_dec(v_p_1896_);
lean_dec_ref(v_s_1895_);
v_r_1899_ = lean_box_uint32(v_res_1898_);
return v_r_1899_;
}
}
LEAN_EXPORT lean_object* l_String_get_x27___boxed(lean_object* v_s_1903_, lean_object* v_p_1904_, lean_object* v_h_1905_){
_start:
{
uint32_t v_res_1906_; lean_object* v_r_1907_; 
v_res_1906_ = lean_string_utf8_get_fast(v_s_1903_, v_p_1904_);
lean_dec(v_p_1904_);
lean_dec_ref(v_s_1903_);
v_r_1907_ = lean_box_uint32(v_res_1906_);
return v_r_1907_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next_x27___boxed(lean_object* v_s_1911_, lean_object* v_p_1912_, lean_object* v_h_1913_){
_start:
{
lean_object* v_res_1914_; 
v_res_1914_ = lean_string_utf8_next_fast(v_s_1911_, v_p_1912_);
lean_dec(v_p_1912_);
lean_dec_ref(v_s_1911_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l_String_next_x27___boxed(lean_object* v_s_1918_, lean_object* v_p_1919_, lean_object* v_h_1920_){
_start:
{
lean_object* v_res_1921_; 
v_res_1921_ = lean_string_utf8_next_fast(v_s_1918_, v_p_1919_);
lean_dec(v_p_1919_);
lean_dec_ref(v_s_1918_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop(lean_object* v_a_1922_, lean_object* v_b_1923_, lean_object* v_stopPos_1924_, lean_object* v_i_1925_){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1926_ = lean_unsigned_to_nat(1u);
v___x_1927_ = lean_nat_add(v_i_1925_, v___x_1926_);
v___x_1928_ = lean_nat_dec_le(v___x_1927_, v_stopPos_1924_);
lean_dec(v___x_1927_);
if (v___x_1928_ == 0)
{
return v_i_1925_;
}
else
{
uint32_t v___x_1929_; uint32_t v___x_1930_; uint8_t v___x_1931_; 
v___x_1929_ = lean_string_utf8_get(v_a_1922_, v_i_1925_);
v___x_1930_ = lean_string_utf8_get(v_b_1923_, v_i_1925_);
v___x_1931_ = lean_uint32_dec_eq(v___x_1929_, v___x_1930_);
if (v___x_1931_ == 0)
{
return v_i_1925_;
}
else
{
lean_object* v___x_1932_; 
v___x_1932_ = lean_string_utf8_next(v_a_1922_, v_i_1925_);
lean_dec(v_i_1925_);
v_i_1925_ = v___x_1932_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop___boxed(lean_object* v_a_1934_, lean_object* v_b_1935_, lean_object* v_stopPos_1936_, lean_object* v_i_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_String_firstDiffPos_loop(v_a_1934_, v_b_1935_, v_stopPos_1936_, v_i_1937_);
lean_dec(v_stopPos_1936_);
lean_dec_ref(v_b_1935_);
lean_dec_ref(v_a_1934_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos(lean_object* v_a_1939_, lean_object* v_b_1940_){
_start:
{
lean_object* v___y_1942_; lean_object* v___x_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; 
v___x_1945_ = lean_string_utf8_byte_size(v_a_1939_);
v___x_1946_ = lean_string_utf8_byte_size(v_b_1940_);
v___x_1947_ = lean_nat_dec_le(v___x_1945_, v___x_1946_);
if (v___x_1947_ == 0)
{
v___y_1942_ = v___x_1946_;
goto v___jp_1941_;
}
else
{
v___y_1942_ = v___x_1945_;
goto v___jp_1941_;
}
v___jp_1941_:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1943_ = lean_unsigned_to_nat(0u);
v___x_1944_ = l_String_firstDiffPos_loop(v_a_1939_, v_b_1940_, v___y_1942_, v___x_1943_);
lean_dec(v___y_1942_);
return v___x_1944_;
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos___boxed(lean_object* v_a_1948_, lean_object* v_b_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l_String_firstDiffPos(v_a_1948_, v_b_1949_);
lean_dec_ref(v_b_1949_);
lean_dec_ref(v_a_1948_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082(lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_){
_start:
{
if (lean_obj_tag(v_a_1951_) == 0)
{
return v_a_1951_;
}
else
{
lean_object* v_head_1954_; lean_object* v_tail_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1981_; 
v_head_1954_ = lean_ctor_get(v_a_1951_, 0);
v_tail_1955_ = lean_ctor_get(v_a_1951_, 1);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_a_1951_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1957_ = v_a_1951_;
v_isShared_1958_ = v_isSharedCheck_1981_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_tail_1955_);
lean_inc(v_head_1954_);
lean_dec(v_a_1951_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1981_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___y_1960_; uint8_t v_decide_1966_; 
v_decide_1966_ = lean_nat_dec_eq(v_a_1952_, v_a_1953_);
if (v_decide_1966_ == 0)
{
uint32_t v___x_1967_; uint32_t v___x_1968_; uint8_t v___x_1969_; 
v___x_1967_ = 127;
v___x_1968_ = lean_unbox_uint32(v_head_1954_);
v___x_1969_ = lean_uint32_dec_le(v___x_1968_, v___x_1967_);
if (v___x_1969_ == 0)
{
uint32_t v___x_1970_; uint32_t v___x_1971_; uint8_t v___x_1972_; 
v___x_1970_ = 2047;
v___x_1971_ = lean_unbox_uint32(v_head_1954_);
v___x_1972_ = lean_uint32_dec_le(v___x_1971_, v___x_1970_);
if (v___x_1972_ == 0)
{
uint32_t v___x_1973_; uint32_t v___x_1974_; uint8_t v___x_1975_; 
v___x_1973_ = 65535;
v___x_1974_ = lean_unbox_uint32(v_head_1954_);
v___x_1975_ = lean_uint32_dec_le(v___x_1974_, v___x_1973_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; 
v___x_1976_ = lean_unsigned_to_nat(4u);
v___y_1960_ = v___x_1976_;
goto v___jp_1959_;
}
else
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_unsigned_to_nat(3u);
v___y_1960_ = v___x_1977_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1978_; 
v___x_1978_ = lean_unsigned_to_nat(2u);
v___y_1960_ = v___x_1978_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1979_; 
v___x_1979_ = lean_unsigned_to_nat(1u);
v___y_1960_ = v___x_1979_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1980_; 
lean_del_object(v___x_1957_);
lean_dec(v_tail_1955_);
lean_dec(v_head_1954_);
v___x_1980_ = lean_box(0);
return v___x_1980_;
}
v___jp_1959_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1964_; 
v___x_1961_ = lean_nat_add(v_a_1952_, v___y_1960_);
v___x_1962_ = l_String_Pos_Raw_extract_go_u2082(v_tail_1955_, v___x_1961_, v_a_1953_);
lean_dec(v___x_1961_);
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 1, v___x_1962_);
v___x_1964_ = v___x_1957_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_head_1954_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v___x_1962_);
v___x_1964_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
return v___x_1964_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082___boxed(lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = l_String_Pos_Raw_extract_go_u2082(v_a_1982_, v_a_1983_, v_a_1984_);
lean_dec(v_a_1984_);
lean_dec(v_a_1983_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081(lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
if (lean_obj_tag(v_a_1986_) == 0)
{
lean_dec(v_a_1987_);
return v_a_1986_;
}
else
{
lean_object* v_head_1990_; lean_object* v_tail_1991_; lean_object* v___y_1993_; uint8_t v_decide_1996_; 
v_head_1990_ = lean_ctor_get(v_a_1986_, 0);
v_tail_1991_ = lean_ctor_get(v_a_1986_, 1);
v_decide_1996_ = lean_nat_dec_eq(v_a_1987_, v_a_1988_);
if (v_decide_1996_ == 0)
{
uint32_t v___x_1997_; uint32_t v___x_1998_; uint8_t v___x_1999_; 
lean_inc(v_tail_1991_);
lean_inc(v_head_1990_);
lean_dec_ref_known(v_a_1986_, 2);
v___x_1997_ = 127;
v___x_1998_ = lean_unbox_uint32(v_head_1990_);
v___x_1999_ = lean_uint32_dec_le(v___x_1998_, v___x_1997_);
if (v___x_1999_ == 0)
{
uint32_t v___x_2000_; uint32_t v___x_2001_; uint8_t v___x_2002_; 
v___x_2000_ = 2047;
v___x_2001_ = lean_unbox_uint32(v_head_1990_);
v___x_2002_ = lean_uint32_dec_le(v___x_2001_, v___x_2000_);
if (v___x_2002_ == 0)
{
uint32_t v___x_2003_; uint32_t v___x_2004_; uint8_t v___x_2005_; 
v___x_2003_ = 65535;
v___x_2004_ = lean_unbox_uint32(v_head_1990_);
lean_dec(v_head_1990_);
v___x_2005_ = lean_uint32_dec_le(v___x_2004_, v___x_2003_);
if (v___x_2005_ == 0)
{
lean_object* v___x_2006_; 
v___x_2006_ = lean_unsigned_to_nat(4u);
v___y_1993_ = v___x_2006_;
goto v___jp_1992_;
}
else
{
lean_object* v___x_2007_; 
v___x_2007_ = lean_unsigned_to_nat(3u);
v___y_1993_ = v___x_2007_;
goto v___jp_1992_;
}
}
else
{
lean_object* v___x_2008_; 
lean_dec(v_head_1990_);
v___x_2008_ = lean_unsigned_to_nat(2u);
v___y_1993_ = v___x_2008_;
goto v___jp_1992_;
}
}
else
{
lean_object* v___x_2009_; 
lean_dec(v_head_1990_);
v___x_2009_ = lean_unsigned_to_nat(1u);
v___y_1993_ = v___x_2009_;
goto v___jp_1992_;
}
}
else
{
lean_object* v___x_2010_; 
v___x_2010_ = l_String_Pos_Raw_extract_go_u2082(v_a_1986_, v_a_1987_, v_a_1989_);
lean_dec(v_a_1987_);
return v___x_2010_;
}
v___jp_1992_:
{
lean_object* v___x_1994_; 
v___x_1994_ = lean_nat_add(v_a_1987_, v___y_1993_);
lean_dec(v_a_1987_);
v_a_1986_ = v_tail_1991_;
v_a_1987_ = v___x_1994_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081___boxed(lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l_String_Pos_Raw_extract_go_u2081(v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_);
lean_dec(v_a_2014_);
lean_dec(v_a_2013_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract___boxed(lean_object* v_a_00___x40___internal___hyg_2019_, lean_object* v_a_00___x40___internal___hyg_2020_, lean_object* v_a_00___x40___internal___hyg_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = lean_string_utf8_extract(v_a_00___x40___internal___hyg_2019_, v_a_00___x40___internal___hyg_2020_, v_a_00___x40___internal___hyg_2021_);
lean_dec(v_a_00___x40___internal___hyg_2021_);
lean_dec(v_a_00___x40___internal___hyg_2020_);
lean_dec_ref(v_a_00___x40___internal___hyg_2019_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object* v_s_2023_, lean_object* v_pos_2024_, lean_object* v_i_2025_, lean_object* v_offset_2026_){
_start:
{
uint8_t v___x_2027_; 
v___x_2027_ = lean_nat_dec_le(v_pos_2024_, v_i_2025_);
if (v___x_2027_ == 0)
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_string_utf8_at_end(v_s_2023_, v_i_2025_);
if (v___x_2028_ == 0)
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = lean_string_utf8_next(v_s_2023_, v_i_2025_);
lean_dec(v_i_2025_);
v___x_2030_ = lean_unsigned_to_nat(1u);
v___x_2031_ = lean_nat_add(v_offset_2026_, v___x_2030_);
lean_dec(v_offset_2026_);
v_i_2025_ = v___x_2029_;
v_offset_2026_ = v___x_2031_;
goto _start;
}
else
{
lean_dec(v_i_2025_);
return v_offset_2026_;
}
}
else
{
lean_dec(v_i_2025_);
return v_offset_2026_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux___boxed(lean_object* v_s_2033_, lean_object* v_pos_2034_, lean_object* v_i_2035_, lean_object* v_offset_2036_){
_start:
{
lean_object* v_res_2037_; 
v_res_2037_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2033_, v_pos_2034_, v_i_2035_, v_offset_2036_);
lean_dec(v_pos_2034_);
lean_dec_ref(v_s_2033_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos(lean_object* v_s_2038_, lean_object* v_pos_2039_){
_start:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2040_ = lean_unsigned_to_nat(0u);
v___x_2041_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2038_, v_pos_2039_, v___x_2040_, v___x_2040_);
return v___x_2041_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos___boxed(lean_object* v_s_2042_, lean_object* v_pos_2043_){
_start:
{
lean_object* v_res_2044_; 
v_res_2044_ = l_String_Pos_Raw_offsetOfPos(v_s_2042_, v_pos_2043_);
lean_dec(v_pos_2043_);
lean_dec_ref(v_s_2042_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos(lean_object* v_s_2045_, lean_object* v_pos_2046_){
_start:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; 
v___x_2047_ = lean_unsigned_to_nat(0u);
v___x_2048_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2045_, v_pos_2046_, v___x_2047_, v___x_2047_);
return v___x_2048_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos___boxed(lean_object* v_s_2049_, lean_object* v_pos_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_String_offsetOfPos(v_s_2049_, v_pos_2050_);
lean_dec(v_pos_2050_);
lean_dec_ref(v_s_2049_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* lean_string_offsetofpos(lean_object* v_s_2052_, lean_object* v_pos_2053_){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = lean_unsigned_to_nat(0u);
v___x_2055_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2052_, v_pos_2053_, v___x_2054_, v___x_2054_);
lean_dec(v_pos_2053_);
lean_dec_ref(v_s_2052_);
return v___x_2055_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(lean_object* v_s1_2056_, lean_object* v_s2_2057_, lean_object* v_off1_2058_, lean_object* v_off2_2059_, lean_object* v_stop1_2060_){
_start:
{
lean_object* v___y_2062_; lean_object* v___y_2063_; uint8_t v___x_2066_; 
v___x_2066_ = lean_nat_dec_lt(v_off1_2058_, v_stop1_2060_);
if (v___x_2066_ == 0)
{
uint8_t v___x_2067_; 
lean_dec(v_off2_2059_);
lean_dec(v_off1_2058_);
v___x_2067_ = 1;
return v___x_2067_;
}
else
{
uint32_t v_c_u2081_2068_; uint32_t v_c_u2082_2069_; lean_object* v___y_2071_; uint8_t v___x_2083_; 
v_c_u2081_2068_ = lean_string_utf8_get(v_s1_2056_, v_off1_2058_);
v_c_u2082_2069_ = lean_string_utf8_get(v_s2_2057_, v_off2_2059_);
v___x_2083_ = lean_uint32_dec_eq(v_c_u2081_2068_, v_c_u2082_2069_);
if (v___x_2083_ == 0)
{
lean_dec(v_off2_2059_);
lean_dec(v_off1_2058_);
return v___x_2083_;
}
else
{
uint32_t v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = 127;
v___x_2085_ = lean_uint32_dec_le(v_c_u2081_2068_, v___x_2084_);
if (v___x_2085_ == 0)
{
uint32_t v___x_2086_; uint8_t v___x_2087_; 
v___x_2086_ = 2047;
v___x_2087_ = lean_uint32_dec_le(v_c_u2081_2068_, v___x_2086_);
if (v___x_2087_ == 0)
{
uint32_t v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = 65535;
v___x_2089_ = lean_uint32_dec_le(v_c_u2081_2068_, v___x_2088_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; 
v___x_2090_ = lean_unsigned_to_nat(4u);
v___y_2071_ = v___x_2090_;
goto v___jp_2070_;
}
else
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_unsigned_to_nat(3u);
v___y_2071_ = v___x_2091_;
goto v___jp_2070_;
}
}
else
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_unsigned_to_nat(2u);
v___y_2071_ = v___x_2092_;
goto v___jp_2070_;
}
}
else
{
lean_object* v___x_2093_; 
v___x_2093_ = lean_unsigned_to_nat(1u);
v___y_2071_ = v___x_2093_;
goto v___jp_2070_;
}
}
v___jp_2070_:
{
lean_object* v___x_2072_; uint32_t v___x_2073_; uint8_t v___x_2074_; 
v___x_2072_ = lean_nat_add(v_off1_2058_, v___y_2071_);
lean_dec(v_off1_2058_);
v___x_2073_ = 127;
v___x_2074_ = lean_uint32_dec_le(v_c_u2082_2069_, v___x_2073_);
if (v___x_2074_ == 0)
{
uint32_t v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = 2047;
v___x_2076_ = lean_uint32_dec_le(v_c_u2082_2069_, v___x_2075_);
if (v___x_2076_ == 0)
{
uint32_t v___x_2077_; uint8_t v___x_2078_; 
v___x_2077_ = 65535;
v___x_2078_ = lean_uint32_dec_le(v_c_u2082_2069_, v___x_2077_);
if (v___x_2078_ == 0)
{
lean_object* v___x_2079_; 
v___x_2079_ = lean_unsigned_to_nat(4u);
v___y_2062_ = v___x_2072_;
v___y_2063_ = v___x_2079_;
goto v___jp_2061_;
}
else
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_unsigned_to_nat(3u);
v___y_2062_ = v___x_2072_;
v___y_2063_ = v___x_2080_;
goto v___jp_2061_;
}
}
else
{
lean_object* v___x_2081_; 
v___x_2081_ = lean_unsigned_to_nat(2u);
v___y_2062_ = v___x_2072_;
v___y_2063_ = v___x_2081_;
goto v___jp_2061_;
}
}
else
{
lean_object* v___x_2082_; 
v___x_2082_ = lean_unsigned_to_nat(1u);
v___y_2062_ = v___x_2072_;
v___y_2063_ = v___x_2082_;
goto v___jp_2061_;
}
}
}
v___jp_2061_:
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_nat_add(v_off2_2059_, v___y_2063_);
lean_dec(v_off2_2059_);
v_off1_2058_ = v___y_2062_;
v_off2_2059_ = v___x_2064_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop___boxed(lean_object* v_s1_2094_, lean_object* v_s2_2095_, lean_object* v_off1_2096_, lean_object* v_off2_2097_, lean_object* v_stop1_2098_){
_start:
{
uint8_t v_res_2099_; lean_object* v_r_2100_; 
v_res_2099_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2094_, v_s2_2095_, v_off1_2096_, v_off2_2097_, v_stop1_2098_);
lean_dec(v_stop1_2098_);
lean_dec_ref(v_s2_2095_);
lean_dec_ref(v_s1_2094_);
v_r_2100_ = lean_box(v_res_2099_);
return v_r_2100_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_substrEq(lean_object* v_s1_2101_, lean_object* v_pos1_2102_, lean_object* v_s2_2103_, lean_object* v_pos2_2104_, lean_object* v_sz_2105_){
_start:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; uint8_t v___x_2108_; 
v___x_2106_ = lean_nat_add(v_pos1_2102_, v_sz_2105_);
v___x_2107_ = lean_string_utf8_byte_size(v_s1_2101_);
v___x_2108_ = lean_nat_dec_le(v___x_2106_, v___x_2107_);
if (v___x_2108_ == 0)
{
lean_dec(v___x_2106_);
lean_dec(v_pos2_2104_);
lean_dec(v_pos1_2102_);
return v___x_2108_;
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2110_; uint8_t v___x_2111_; 
v___x_2109_ = lean_nat_add(v_pos2_2104_, v_sz_2105_);
v___x_2110_ = lean_string_utf8_byte_size(v_s2_2103_);
v___x_2111_ = lean_nat_dec_le(v___x_2109_, v___x_2110_);
lean_dec(v___x_2109_);
if (v___x_2111_ == 0)
{
lean_dec(v___x_2106_);
lean_dec(v_pos2_2104_);
lean_dec(v_pos1_2102_);
return v___x_2111_;
}
else
{
uint8_t v___x_2112_; 
v___x_2112_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2101_, v_s2_2103_, v_pos1_2102_, v_pos2_2104_, v___x_2106_);
lean_dec(v___x_2106_);
return v___x_2112_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_substrEq___boxed(lean_object* v_s1_2113_, lean_object* v_pos1_2114_, lean_object* v_s2_2115_, lean_object* v_pos2_2116_, lean_object* v_sz_2117_){
_start:
{
uint8_t v_res_2118_; lean_object* v_r_2119_; 
v_res_2118_ = l_String_Pos_Raw_substrEq(v_s1_2113_, v_pos1_2114_, v_s2_2115_, v_pos2_2116_, v_sz_2117_);
lean_dec(v_sz_2117_);
lean_dec_ref(v_s2_2115_);
lean_dec_ref(v_s1_2113_);
v_r_2119_ = lean_box(v_res_2118_);
return v_r_2119_;
}
}
LEAN_EXPORT uint8_t l_String_substrEq(lean_object* v_s1_2120_, lean_object* v_pos1_2121_, lean_object* v_s2_2122_, lean_object* v_pos2_2123_, lean_object* v_sz_2124_){
_start:
{
uint8_t v___x_2125_; 
v___x_2125_ = l_String_Pos_Raw_substrEq(v_s1_2120_, v_pos1_2121_, v_s2_2122_, v_pos2_2123_, v_sz_2124_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_String_substrEq___boxed(lean_object* v_s1_2126_, lean_object* v_pos1_2127_, lean_object* v_s2_2128_, lean_object* v_pos2_2129_, lean_object* v_sz_2130_){
_start:
{
uint8_t v_res_2131_; lean_object* v_r_2132_; 
v_res_2131_ = l_String_substrEq(v_s1_2126_, v_pos1_2127_, v_s2_2128_, v_pos2_2129_, v_sz_2130_);
lean_dec(v_sz_2130_);
lean_dec_ref(v_s2_2128_);
lean_dec_ref(v_s1_2126_);
v_r_2132_ = lean_box(v_res_2131_);
return v_r_2132_;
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
