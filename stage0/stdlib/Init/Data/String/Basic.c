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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_land(uint8_t, uint8_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_instDecidableIsValidUTF8(lean_object* v_b_313_){
_start:
{
uint8_t v___x_314_; 
v___x_314_ = lean_string_validate_utf8(v_b_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_instDecidableIsValidUTF8___boxed(lean_object* v_b_315_){
_start:
{
uint8_t v_res_316_; lean_object* v_r_317_; 
v_res_316_ = l_instDecidableIsValidUTF8(v_b_315_);
lean_dec_ref(v_b_315_);
v_r_317_ = lean_box(v_res_316_);
return v_r_317_;
}
}
LEAN_EXPORT lean_object* l_String_fromUTF8_x3f(lean_object* v_a_318_){
_start:
{
uint8_t v___x_319_; 
v___x_319_ = lean_string_validate_utf8(v_a_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; 
lean_dec_ref(v_a_318_);
v___x_320_ = lean_box(0);
return v___x_320_;
}
else
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_string_from_utf8_unchecked(v_a_318_);
v___x_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
}
}
static lean_object* _init_l_String_fromUTF8_x21___closed__4(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_327_ = ((lean_object*)(l_String_fromUTF8_x21___closed__3));
v___x_328_ = lean_unsigned_to_nat(46u);
v___x_329_ = lean_unsigned_to_nat(193u);
v___x_330_ = ((lean_object*)(l_String_fromUTF8_x21___closed__2));
v___x_331_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_332_ = l_mkPanicMessageWithDecl(v___x_331_, v___x_330_, v___x_329_, v___x_328_, v___x_327_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_String_fromUTF8_x21(lean_object* v_a_333_){
_start:
{
uint8_t v___x_334_; 
v___x_334_ = lean_string_validate_utf8(v_a_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
lean_dec_ref(v_a_333_);
v___x_335_ = ((lean_object*)(l_String_fromUTF8_x21___closed__0));
v___x_336_ = lean_obj_once(&l_String_fromUTF8_x21___closed__4, &l_String_fromUTF8_x21___closed__4_once, _init_l_String_fromUTF8_x21___closed__4);
v___x_337_ = l_panic___redArg(v___x_335_, v___x_336_);
return v___x_337_;
}
else
{
lean_object* v___x_338_; 
v___x_338_ = lean_string_from_utf8_unchecked(v_a_333_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l_String_Internal_toArray(lean_object* v_b_339_){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v_val_344_; 
v___x_340_ = lean_string_to_utf8(v_b_339_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = ((lean_object*)(l_ByteArray_utf8Decode_x3f___closed__0));
v___x_343_ = l_ByteArray_utf8Decode_x3f_go___redArg(v___x_340_, v___x_341_, v___x_342_);
lean_dec_ref(v___x_340_);
v_val_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_val_344_);
lean_dec(v___x_343_);
return v_val_344_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValid___boxed(lean_object* v_s_347_, lean_object* v_p_348_){
_start:
{
uint8_t v_res_349_; lean_object* v_r_350_; 
v_res_349_ = lean_string_is_valid_pos(v_s_347_, v_p_348_);
lean_dec(v_p_348_);
lean_dec_ref(v_s_347_);
v_r_350_ = lean_box(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValid(lean_object* v_s_351_, lean_object* v_p_352_){
_start:
{
uint8_t v___x_353_; 
v___x_353_ = lean_string_is_valid_pos(v_s_351_, v_p_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValid___boxed(lean_object* v_s_354_, lean_object* v_p_355_){
_start:
{
uint8_t v_res_356_; lean_object* v_r_357_; 
v_res_356_ = l_String_instDecidableIsValid(v_s_354_, v_p_355_);
lean_dec(v_p_355_);
lean_dec_ref(v_s_354_);
v_r_357_ = lean_box(v_res_356_);
return v_r_357_;
}
}
LEAN_EXPORT lean_object* l_String_extract___boxed(lean_object* v_s_361_, lean_object* v_b_362_, lean_object* v_e_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = lean_string_utf8_extract_fast(v_s_361_, v_b_362_, v_e_363_);
lean_dec(v_e_363_);
lean_dec(v_b_362_);
lean_dec_ref(v_s_361_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract(lean_object* v_s_365_, lean_object* v_b_366_, lean_object* v_e_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_string_utf8_extract_fast(v_s_365_, v_b_366_, v_e_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_extract___boxed(lean_object* v_s_369_, lean_object* v_b_370_, lean_object* v_e_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_String_Pos_extract(v_s_369_, v_b_370_, v_e_371_);
lean_dec(v_e_371_);
lean_dec(v_b_370_);
lean_dec_ref(v_s_369_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy(lean_object* v_s_373_){
_start:
{
lean_object* v_str_374_; lean_object* v_startInclusive_375_; lean_object* v_endExclusive_376_; lean_object* v___x_377_; 
v_str_374_ = lean_ctor_get(v_s_373_, 0);
v_startInclusive_375_ = lean_ctor_get(v_s_373_, 1);
v_endExclusive_376_ = lean_ctor_get(v_s_373_, 2);
v___x_377_ = lean_string_utf8_extract_fast(v_str_374_, v_startInclusive_375_, v_endExclusive_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_copy___boxed(lean_object* v_s_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_String_Slice_copy(v_s_378_);
lean_dec_ref(v_s_378_);
return v_res_379_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_isValidForSlice(lean_object* v_s_380_, lean_object* v_p_381_){
_start:
{
lean_object* v_str_382_; lean_object* v_startInclusive_383_; lean_object* v_endExclusive_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v_str_382_ = lean_ctor_get(v_s_380_, 0);
v_startInclusive_383_ = lean_ctor_get(v_s_380_, 1);
v_endExclusive_384_ = lean_ctor_get(v_s_380_, 2);
v___x_385_ = lean_nat_sub(v_endExclusive_384_, v_startInclusive_383_);
v___x_386_ = lean_nat_dec_lt(v_p_381_, v___x_385_);
if (v___x_386_ == 0)
{
uint8_t v_decide_387_; 
v_decide_387_ = lean_nat_dec_eq(v_p_381_, v___x_385_);
lean_dec(v___x_385_);
return v_decide_387_;
}
else
{
lean_object* v___x_388_; uint8_t v___x_389_; uint8_t v___x_390_; uint8_t v___x_391_; uint8_t v___x_392_; uint8_t v___x_393_; 
lean_dec(v___x_385_);
v___x_388_ = lean_nat_add(v_startInclusive_383_, v_p_381_);
v___x_389_ = lean_string_get_byte_fast(v_str_382_, v___x_388_);
v___x_390_ = 128;
v___x_391_ = lean_uint8_land(v___x_389_, v___x_390_);
v___x_392_ = 0;
v___x_393_ = lean_uint8_dec_eq(v___x_391_, v___x_392_);
if (v___x_393_ == 0)
{
uint8_t v___x_394_; uint8_t v___x_395_; uint8_t v___x_396_; uint8_t v___x_397_; 
v___x_394_ = 224;
v___x_395_ = lean_uint8_land(v___x_389_, v___x_394_);
v___x_396_ = 192;
v___x_397_ = lean_uint8_dec_eq(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; uint8_t v___x_399_; uint8_t v___x_400_; 
v___x_398_ = 240;
v___x_399_ = lean_uint8_land(v___x_389_, v___x_398_);
v___x_400_ = lean_uint8_dec_eq(v___x_399_, v___x_394_);
if (v___x_400_ == 0)
{
uint8_t v___x_401_; uint8_t v___x_402_; uint8_t v___x_403_; 
v___x_401_ = 248;
v___x_402_ = lean_uint8_land(v___x_389_, v___x_401_);
v___x_403_ = lean_uint8_dec_eq(v___x_402_, v___x_398_);
return v___x_403_;
}
else
{
return v___x_400_;
}
}
else
{
return v___x_397_;
}
}
else
{
return v___x_393_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValidForSlice___boxed(lean_object* v_s_404_, lean_object* v_p_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l_String_Pos_Raw_isValidForSlice(v_s_404_, v_p_405_);
lean_dec(v_p_405_);
lean_dec_ref(v_s_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValidForSlice(lean_object* v_s_408_, lean_object* v_p_409_){
_start:
{
uint8_t v___x_410_; 
v___x_410_ = l_String_Pos_Raw_isValidForSlice(v_s_408_, v_p_409_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValidForSlice___boxed(lean_object* v_s_411_, lean_object* v_p_412_){
_start:
{
uint8_t v_res_413_; lean_object* v_r_414_; 
v_res_413_ = l_String_instDecidableIsValidForSlice(v_s_411_, v_p_412_);
lean_dec(v_p_412_);
lean_dec_ref(v_s_411_);
v_r_414_ = lean_box(v_res_413_);
return v_r_414_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str(lean_object* v_s_415_, lean_object* v_pos_416_){
_start:
{
lean_object* v_startInclusive_417_; lean_object* v___x_418_; 
v_startInclusive_417_ = lean_ctor_get(v_s_415_, 1);
v___x_418_ = lean_nat_add(v_startInclusive_417_, v_pos_416_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str___boxed(lean_object* v_s_419_, lean_object* v_pos_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_String_Slice_Pos_str(v_s_419_, v_pos_420_);
lean_dec(v_pos_420_);
lean_dec_ref(v_s_419_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg(lean_object* v_s_422_, lean_object* v_pos_423_){
_start:
{
lean_object* v_startInclusive_424_; lean_object* v___x_425_; 
v_startInclusive_424_ = lean_ctor_get(v_s_422_, 1);
v___x_425_ = lean_nat_sub(v_pos_423_, v_startInclusive_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg___boxed(lean_object* v_s_426_, lean_object* v_pos_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_String_Slice_Pos_ofStr___redArg(v_s_426_, v_pos_427_);
lean_dec(v_pos_427_);
lean_dec_ref(v_s_426_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr(lean_object* v_s_429_, lean_object* v_pos_430_, lean_object* v_h_u2081_431_, lean_object* v_h_u2082_432_){
_start:
{
lean_object* v_startInclusive_433_; lean_object* v___x_434_; 
v_startInclusive_433_ = lean_ctor_get(v_s_429_, 1);
v___x_434_ = lean_nat_sub(v_pos_430_, v_startInclusive_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___boxed(lean_object* v_s_435_, lean_object* v_pos_436_, lean_object* v_h_u2081_437_, lean_object* v_h_u2082_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_String_Slice_Pos_ofStr(v_s_435_, v_pos_436_, v_h_u2081_437_, v_h_u2082_438_);
lean_dec(v_pos_436_);
lean_dec_ref(v_s_435_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom(lean_object* v_s_440_, lean_object* v_pos_441_){
_start:
{
lean_object* v_str_442_; lean_object* v_startInclusive_443_; lean_object* v_endExclusive_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_452_; 
v_str_442_ = lean_ctor_get(v_s_440_, 0);
v_startInclusive_443_ = lean_ctor_get(v_s_440_, 1);
v_endExclusive_444_ = lean_ctor_get(v_s_440_, 2);
v_isSharedCheck_452_ = !lean_is_exclusive(v_s_440_);
if (v_isSharedCheck_452_ == 0)
{
v___x_446_ = v_s_440_;
v_isShared_447_ = v_isSharedCheck_452_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_endExclusive_444_);
lean_inc(v_startInclusive_443_);
lean_inc(v_str_442_);
lean_dec(v_s_440_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_452_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_448_; lean_object* v___x_450_; 
v___x_448_ = lean_nat_add(v_startInclusive_443_, v_pos_441_);
lean_dec(v_startInclusive_443_);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 1, v___x_448_);
v___x_450_ = v___x_446_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_str_442_);
lean_ctor_set(v_reuseFailAlloc_451_, 1, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_451_, 2, v_endExclusive_444_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom___boxed(lean_object* v_s_453_, lean_object* v_pos_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_String_Slice_sliceFrom(v_s_453_, v_pos_454_);
lean_dec(v_pos_454_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart(lean_object* v_s_456_, lean_object* v_pos_457_){
_start:
{
lean_object* v_str_458_; lean_object* v_startInclusive_459_; lean_object* v_endExclusive_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_468_; 
v_str_458_ = lean_ctor_get(v_s_456_, 0);
v_startInclusive_459_ = lean_ctor_get(v_s_456_, 1);
v_endExclusive_460_ = lean_ctor_get(v_s_456_, 2);
v_isSharedCheck_468_ = !lean_is_exclusive(v_s_456_);
if (v_isSharedCheck_468_ == 0)
{
v___x_462_ = v_s_456_;
v_isShared_463_ = v_isSharedCheck_468_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_endExclusive_460_);
lean_inc(v_startInclusive_459_);
lean_inc(v_str_458_);
lean_dec(v_s_456_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_468_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_464_ = lean_nat_add(v_startInclusive_459_, v_pos_457_);
lean_dec(v_startInclusive_459_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 1, v___x_464_);
v___x_466_ = v___x_462_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_str_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_endExclusive_460_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart___boxed(lean_object* v_s_469_, lean_object* v_pos_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l_String_Slice_replaceStart(v_s_469_, v_pos_470_);
lean_dec(v_pos_470_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo(lean_object* v_s_472_, lean_object* v_pos_473_){
_start:
{
lean_object* v_str_474_; lean_object* v_startInclusive_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_483_; 
v_str_474_ = lean_ctor_get(v_s_472_, 0);
v_startInclusive_475_ = lean_ctor_get(v_s_472_, 1);
v_isSharedCheck_483_ = !lean_is_exclusive(v_s_472_);
if (v_isSharedCheck_483_ == 0)
{
lean_object* v_unused_484_; 
v_unused_484_ = lean_ctor_get(v_s_472_, 2);
lean_dec(v_unused_484_);
v___x_477_ = v_s_472_;
v_isShared_478_ = v_isSharedCheck_483_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_startInclusive_475_);
lean_inc(v_str_474_);
lean_dec(v_s_472_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_483_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_479_; lean_object* v___x_481_; 
v___x_479_ = lean_nat_add(v_startInclusive_475_, v_pos_473_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 2, v___x_479_);
v___x_481_ = v___x_477_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_str_474_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_startInclusive_475_);
lean_ctor_set(v_reuseFailAlloc_482_, 2, v___x_479_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo___boxed(lean_object* v_s_485_, lean_object* v_pos_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_String_Slice_sliceTo(v_s_485_, v_pos_486_);
lean_dec(v_pos_486_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd(lean_object* v_s_488_, lean_object* v_pos_489_){
_start:
{
lean_object* v_str_490_; lean_object* v_startInclusive_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_499_; 
v_str_490_ = lean_ctor_get(v_s_488_, 0);
v_startInclusive_491_ = lean_ctor_get(v_s_488_, 1);
v_isSharedCheck_499_ = !lean_is_exclusive(v_s_488_);
if (v_isSharedCheck_499_ == 0)
{
lean_object* v_unused_500_; 
v_unused_500_ = lean_ctor_get(v_s_488_, 2);
lean_dec(v_unused_500_);
v___x_493_ = v_s_488_;
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_startInclusive_491_);
lean_inc(v_str_490_);
lean_dec(v_s_488_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_495_ = lean_nat_add(v_startInclusive_491_, v_pos_489_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 2, v___x_495_);
v___x_497_ = v___x_493_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_str_490_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_startInclusive_491_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v___x_495_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd___boxed(lean_object* v_s_501_, lean_object* v_pos_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_String_Slice_replaceEnd(v_s_501_, v_pos_502_);
lean_dec(v_pos_502_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg(lean_object* v_s_504_, lean_object* v_newStart_505_, lean_object* v_newEnd_506_){
_start:
{
lean_object* v_str_507_; lean_object* v_startInclusive_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_517_; 
v_str_507_ = lean_ctor_get(v_s_504_, 0);
v_startInclusive_508_ = lean_ctor_get(v_s_504_, 1);
v_isSharedCheck_517_ = !lean_is_exclusive(v_s_504_);
if (v_isSharedCheck_517_ == 0)
{
lean_object* v_unused_518_; 
v_unused_518_ = lean_ctor_get(v_s_504_, 2);
lean_dec(v_unused_518_);
v___x_510_ = v_s_504_;
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_startInclusive_508_);
lean_inc(v_str_507_);
lean_dec(v_s_504_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_512_ = lean_nat_add(v_startInclusive_508_, v_newStart_505_);
v___x_513_ = lean_nat_add(v_startInclusive_508_, v_newEnd_506_);
lean_dec(v_startInclusive_508_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 2, v___x_513_);
lean_ctor_set(v___x_510_, 1, v___x_512_);
v___x_515_ = v___x_510_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_str_507_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg___boxed(lean_object* v_s_519_, lean_object* v_newStart_520_, lean_object* v_newEnd_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_String_Slice_slice___redArg(v_s_519_, v_newStart_520_, v_newEnd_521_);
lean_dec(v_newEnd_521_);
lean_dec(v_newStart_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice(lean_object* v_s_523_, lean_object* v_newStart_524_, lean_object* v_newEnd_525_, lean_object* v_h_526_){
_start:
{
lean_object* v_str_527_; lean_object* v_startInclusive_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_537_; 
v_str_527_ = lean_ctor_get(v_s_523_, 0);
v_startInclusive_528_ = lean_ctor_get(v_s_523_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_s_523_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; 
v_unused_538_ = lean_ctor_get(v_s_523_, 2);
lean_dec(v_unused_538_);
v___x_530_ = v_s_523_;
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_startInclusive_528_);
lean_inc(v_str_527_);
lean_dec(v_s_523_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_532_ = lean_nat_add(v_startInclusive_528_, v_newStart_524_);
v___x_533_ = lean_nat_add(v_startInclusive_528_, v_newEnd_525_);
lean_dec(v_startInclusive_528_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 2, v___x_533_);
lean_ctor_set(v___x_530_, 1, v___x_532_);
v___x_535_ = v___x_530_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_str_527_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v___x_532_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___boxed(lean_object* v_s_539_, lean_object* v_newStart_540_, lean_object* v_newEnd_541_, lean_object* v_h_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_String_Slice_slice(v_s_539_, v_newStart_540_, v_newEnd_541_, v_h_542_);
lean_dec(v_newEnd_541_);
lean_dec(v_newStart_540_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg(lean_object* v_s_544_, lean_object* v_newStart_545_, lean_object* v_newEnd_546_){
_start:
{
lean_object* v_str_547_; lean_object* v_startInclusive_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_557_; 
v_str_547_ = lean_ctor_get(v_s_544_, 0);
v_startInclusive_548_ = lean_ctor_get(v_s_544_, 1);
v_isSharedCheck_557_ = !lean_is_exclusive(v_s_544_);
if (v_isSharedCheck_557_ == 0)
{
lean_object* v_unused_558_; 
v_unused_558_ = lean_ctor_get(v_s_544_, 2);
lean_dec(v_unused_558_);
v___x_550_ = v_s_544_;
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_startInclusive_548_);
lean_inc(v_str_547_);
lean_dec(v_s_544_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_552_ = lean_nat_add(v_startInclusive_548_, v_newStart_545_);
v___x_553_ = lean_nat_add(v_startInclusive_548_, v_newEnd_546_);
lean_dec(v_startInclusive_548_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 2, v___x_553_);
lean_ctor_set(v___x_550_, 1, v___x_552_);
v___x_555_ = v___x_550_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_str_547_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v___x_552_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v___x_553_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg___boxed(lean_object* v_s_559_, lean_object* v_newStart_560_, lean_object* v_newEnd_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_String_Slice_replaceStartEnd___redArg(v_s_559_, v_newStart_560_, v_newEnd_561_);
lean_dec(v_newEnd_561_);
lean_dec(v_newStart_560_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd(lean_object* v_s_563_, lean_object* v_newStart_564_, lean_object* v_newEnd_565_, lean_object* v_h_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_String_Slice_replaceStartEnd___redArg(v_s_563_, v_newStart_564_, v_newEnd_565_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___boxed(lean_object* v_s_568_, lean_object* v_newStart_569_, lean_object* v_newEnd_570_, lean_object* v_h_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_String_Slice_replaceStartEnd(v_s_568_, v_newStart_569_, v_newEnd_570_, v_h_571_);
lean_dec(v_newEnd_570_);
lean_dec(v_newStart_569_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f(lean_object* v_s_573_, lean_object* v_newStart_574_, lean_object* v_newEnd_575_){
_start:
{
uint8_t v___x_576_; 
v___x_576_ = lean_nat_dec_le(v_newStart_574_, v_newEnd_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; 
lean_dec_ref(v_s_573_);
v___x_577_ = lean_box(0);
return v___x_577_;
}
else
{
lean_object* v_str_578_; lean_object* v_startInclusive_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_589_; 
v_str_578_ = lean_ctor_get(v_s_573_, 0);
v_startInclusive_579_ = lean_ctor_get(v_s_573_, 1);
v_isSharedCheck_589_ = !lean_is_exclusive(v_s_573_);
if (v_isSharedCheck_589_ == 0)
{
lean_object* v_unused_590_; 
v_unused_590_ = lean_ctor_get(v_s_573_, 2);
lean_dec(v_unused_590_);
v___x_581_ = v_s_573_;
v_isShared_582_ = v_isSharedCheck_589_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_startInclusive_579_);
lean_inc(v_str_578_);
lean_dec(v_s_573_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_589_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_583_ = lean_nat_add(v_startInclusive_579_, v_newStart_574_);
v___x_584_ = lean_nat_add(v_startInclusive_579_, v_newEnd_575_);
lean_dec(v_startInclusive_579_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 2, v___x_584_);
lean_ctor_set(v___x_581_, 1, v___x_583_);
v___x_586_ = v___x_581_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_str_578_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v___x_584_);
v___x_586_ = v_reuseFailAlloc_588_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_587_; 
v___x_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
return v___x_587_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f___boxed(lean_object* v_s_591_, lean_object* v_newStart_592_, lean_object* v_newEnd_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_String_Slice_slice_x3f(v_s_591_, v_newStart_592_, v_newEnd_593_);
lean_dec(v_newEnd_593_);
lean_dec(v_newStart_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_slice_x21_spec__0(lean_object* v_msg_595_){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = l_String_instInhabitedSlice;
v___x_597_ = lean_panic_fn_borrowed(v___x_596_, v_msg_595_);
return v___x_597_;
}
}
static lean_object* _init_l_String_Slice_slice_x21___closed__2(void){
_start:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_600_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_601_ = lean_unsigned_to_nat(4u);
v___x_602_ = lean_unsigned_to_nat(1054u);
v___x_603_ = ((lean_object*)(l_String_Slice_slice_x21___closed__0));
v___x_604_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_605_ = l_mkPanicMessageWithDecl(v___x_604_, v___x_603_, v___x_602_, v___x_601_, v___x_600_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21(lean_object* v_s_606_, lean_object* v_newStart_607_, lean_object* v_newEnd_608_){
_start:
{
uint8_t v___x_609_; 
v___x_609_ = lean_nat_dec_le(v_newStart_607_, v_newEnd_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; 
lean_dec_ref(v_s_606_);
v___x_610_ = lean_obj_once(&l_String_Slice_slice_x21___closed__2, &l_String_Slice_slice_x21___closed__2_once, _init_l_String_Slice_slice_x21___closed__2);
v___x_611_ = l_panic___at___00String_Slice_slice_x21_spec__0(v___x_610_);
return v___x_611_;
}
else
{
lean_object* v_str_612_; lean_object* v_startInclusive_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_622_; 
v_str_612_ = lean_ctor_get(v_s_606_, 0);
v_startInclusive_613_ = lean_ctor_get(v_s_606_, 1);
v_isSharedCheck_622_ = !lean_is_exclusive(v_s_606_);
if (v_isSharedCheck_622_ == 0)
{
lean_object* v_unused_623_; 
v_unused_623_ = lean_ctor_get(v_s_606_, 2);
lean_dec(v_unused_623_);
v___x_615_ = v_s_606_;
v_isShared_616_ = v_isSharedCheck_622_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_startInclusive_613_);
lean_inc(v_str_612_);
lean_dec(v_s_606_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_622_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_617_ = lean_nat_add(v_startInclusive_613_, v_newStart_607_);
v___x_618_ = lean_nat_add(v_startInclusive_613_, v_newEnd_608_);
lean_dec(v_startInclusive_613_);
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 2, v___x_618_);
lean_ctor_set(v___x_615_, 1, v___x_617_);
v___x_620_ = v___x_615_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_str_612_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v___x_618_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21___boxed(lean_object* v_s_624_, lean_object* v_newStart_625_, lean_object* v_newEnd_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_String_Slice_slice_x21(v_s_624_, v_newStart_625_, v_newEnd_626_);
lean_dec(v_newEnd_626_);
lean_dec(v_newStart_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21(lean_object* v_s_628_, lean_object* v_newStart_629_, lean_object* v_newEnd_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_String_Slice_slice_x21(v_s_628_, v_newStart_629_, v_newEnd_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21___boxed(lean_object* v_s_632_, lean_object* v_newStart_633_, lean_object* v_newEnd_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l_String_Slice_replaceStartEnd_x21(v_s_632_, v_newStart_633_, v_newEnd_634_);
lean_dec(v_newEnd_634_);
lean_dec(v_newStart_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_String_decodeChar___boxed(lean_object* v_s_639_, lean_object* v_byteIdx_640_, lean_object* v_h_641_){
_start:
{
uint32_t v_res_642_; lean_object* v_r_643_; 
v_res_642_ = lean_string_utf8_get_fast(v_s_639_, v_byteIdx_640_);
lean_dec(v_byteIdx_640_);
lean_dec_ref(v_s_639_);
v_r_643_ = lean_box_uint32(v_res_642_);
return v_r_643_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get___redArg(lean_object* v_s_644_, lean_object* v_pos_645_){
_start:
{
lean_object* v_str_646_; lean_object* v_startInclusive_647_; lean_object* v___x_648_; uint32_t v___x_649_; 
v_str_646_ = lean_ctor_get(v_s_644_, 0);
v_startInclusive_647_ = lean_ctor_get(v_s_644_, 1);
v___x_648_ = lean_nat_add(v_startInclusive_647_, v_pos_645_);
v___x_649_ = lean_string_utf8_get_fast(v_str_646_, v___x_648_);
lean_dec(v___x_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___redArg___boxed(lean_object* v_s_650_, lean_object* v_pos_651_){
_start:
{
uint32_t v_res_652_; lean_object* v_r_653_; 
v_res_652_ = l_String_Slice_Pos_get___redArg(v_s_650_, v_pos_651_);
lean_dec(v_pos_651_);
lean_dec_ref(v_s_650_);
v_r_653_ = lean_box_uint32(v_res_652_);
return v_r_653_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get(lean_object* v_s_654_, lean_object* v_pos_655_, lean_object* v_h_656_){
_start:
{
lean_object* v_str_657_; lean_object* v_startInclusive_658_; lean_object* v___x_659_; uint32_t v___x_660_; 
v_str_657_ = lean_ctor_get(v_s_654_, 0);
v_startInclusive_658_ = lean_ctor_get(v_s_654_, 1);
v___x_659_ = lean_nat_add(v_startInclusive_658_, v_pos_655_);
v___x_660_ = lean_string_utf8_get_fast(v_str_657_, v___x_659_);
lean_dec(v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___boxed(lean_object* v_s_661_, lean_object* v_pos_662_, lean_object* v_h_663_){
_start:
{
uint32_t v_res_664_; lean_object* v_r_665_; 
v_res_664_ = l_String_Slice_Pos_get(v_s_661_, v_pos_662_, v_h_663_);
lean_dec(v_pos_662_);
lean_dec_ref(v_s_661_);
v_r_665_ = lean_box_uint32(v_res_664_);
return v_r_665_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f(lean_object* v_s_666_, lean_object* v_pos_667_){
_start:
{
lean_object* v_str_668_; lean_object* v_startInclusive_669_; lean_object* v_endExclusive_670_; lean_object* v___x_671_; uint8_t v_decide_672_; 
v_str_668_ = lean_ctor_get(v_s_666_, 0);
v_startInclusive_669_ = lean_ctor_get(v_s_666_, 1);
v_endExclusive_670_ = lean_ctor_get(v_s_666_, 2);
v___x_671_ = lean_nat_sub(v_endExclusive_670_, v_startInclusive_669_);
v_decide_672_ = lean_nat_dec_eq(v_pos_667_, v___x_671_);
lean_dec(v___x_671_);
if (v_decide_672_ == 0)
{
lean_object* v___x_673_; uint32_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_673_ = lean_nat_add(v_startInclusive_669_, v_pos_667_);
v___x_674_ = lean_string_utf8_get_fast(v_str_668_, v___x_673_);
lean_dec(v___x_673_);
v___x_675_ = lean_box_uint32(v___x_674_);
v___x_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
return v___x_676_;
}
else
{
lean_object* v___x_677_; 
v___x_677_ = lean_box(0);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f___boxed(lean_object* v_s_678_, lean_object* v_pos_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_String_Slice_Pos_get_x3f(v_s_678_, v_pos_679_);
lean_dec(v_pos_679_);
lean_dec_ref(v_s_678_);
return v_res_680_;
}
}
static lean_object* _init_l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1(void){
_start:
{
uint32_t v___x_681_; lean_object* v___x_682_; 
v___x_681_ = 65;
v___x_682_ = lean_box_uint32(v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT uint32_t l_panic___at___00String_Slice_Pos_get_x21_spec__0(lean_object* v_msg_683_){
_start:
{
lean_object* v___x_684_; lean_object* v___x_685_; uint32_t v___x_686_; 
v___x_684_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1;
v___x_685_ = lean_panic_fn_borrowed(v___x_684_, v_msg_683_);
v___x_686_ = lean_unbox_uint32(v___x_685_);
lean_dec(v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed(lean_object* v_msg_687_){
_start:
{
uint32_t v_res_688_; lean_object* v_r_689_; 
v_res_688_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v_msg_687_);
v_r_689_ = lean_box_uint32(v_res_688_);
return v_r_689_;
}
}
static lean_object* _init_l_String_Slice_Pos_get_x21___closed__2(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_692_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__1));
v___x_693_ = lean_unsigned_to_nat(29u);
v___x_694_ = lean_unsigned_to_nat(1139u);
v___x_695_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__0));
v___x_696_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_697_ = l_mkPanicMessageWithDecl(v___x_696_, v___x_695_, v___x_694_, v___x_693_, v___x_692_);
return v___x_697_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get_x21(lean_object* v_s_698_, lean_object* v_pos_699_){
_start:
{
lean_object* v_str_700_; lean_object* v_startInclusive_701_; lean_object* v_endExclusive_702_; lean_object* v___x_703_; uint8_t v_decide_704_; 
v_str_700_ = lean_ctor_get(v_s_698_, 0);
v_startInclusive_701_ = lean_ctor_get(v_s_698_, 1);
v_endExclusive_702_ = lean_ctor_get(v_s_698_, 2);
v___x_703_ = lean_nat_sub(v_endExclusive_702_, v_startInclusive_701_);
v_decide_704_ = lean_nat_dec_eq(v_pos_699_, v___x_703_);
lean_dec(v___x_703_);
if (v_decide_704_ == 0)
{
lean_object* v___x_705_; uint32_t v___x_706_; 
v___x_705_ = lean_nat_add(v_startInclusive_701_, v_pos_699_);
v___x_706_ = lean_string_utf8_get_fast(v_str_700_, v___x_705_);
lean_dec(v___x_705_);
return v___x_706_;
}
else
{
lean_object* v___x_707_; uint32_t v___x_708_; 
v___x_707_ = lean_obj_once(&l_String_Slice_Pos_get_x21___closed__2, &l_String_Slice_Pos_get_x21___closed__2_once, _init_l_String_Slice_Pos_get_x21___closed__2);
v___x_708_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v___x_707_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x21___boxed(lean_object* v_s_709_, lean_object* v_pos_710_){
_start:
{
uint32_t v_res_711_; lean_object* v_r_712_; 
v_res_711_ = l_String_Slice_Pos_get_x21(v_s_709_, v_pos_710_);
lean_dec(v_pos_710_);
lean_dec_ref(v_s_709_);
v_r_712_ = lean_box_uint32(v_res_711_);
return v_r_712_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg(lean_object* v_pos_713_){
_start:
{
lean_inc(v_pos_713_);
return v_pos_713_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg___boxed(lean_object* v_pos_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_String_Pos_toSlice___redArg(v_pos_714_);
lean_dec(v_pos_714_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice(lean_object* v_s_716_, lean_object* v_pos_717_){
_start:
{
lean_inc(v_pos_717_);
return v_pos_717_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___boxed(lean_object* v_s_718_, lean_object* v_pos_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_String_Pos_toSlice(v_s_718_, v_pos_719_);
lean_dec(v_pos_719_);
lean_dec_ref(v_s_718_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg(lean_object* v_pos_721_){
_start:
{
lean_inc(v_pos_721_);
return v_pos_721_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg___boxed(lean_object* v_pos_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l_String_Pos_ofToSlice___redArg(v_pos_722_);
lean_dec(v_pos_722_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice(lean_object* v_s_724_, lean_object* v_pos_725_){
_start:
{
lean_inc(v_pos_725_);
return v_pos_725_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___boxed(lean_object* v_s_726_, lean_object* v_pos_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_String_Pos_ofToSlice(v_s_726_, v_pos_727_);
lean_dec(v_pos_727_);
lean_dec_ref(v_s_726_);
return v_res_728_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get___redArg(lean_object* v_s_729_, lean_object* v_pos_730_){
_start:
{
uint32_t v___x_731_; 
v___x_731_ = lean_string_utf8_get_fast(v_s_729_, v_pos_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___redArg___boxed(lean_object* v_s_732_, lean_object* v_pos_733_){
_start:
{
uint32_t v_res_734_; lean_object* v_r_735_; 
v_res_734_ = l_String_Pos_get___redArg(v_s_732_, v_pos_733_);
lean_dec(v_pos_733_);
lean_dec_ref(v_s_732_);
v_r_735_ = lean_box_uint32(v_res_734_);
return v_r_735_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get(lean_object* v_s_736_, lean_object* v_pos_737_, lean_object* v_h_738_){
_start:
{
uint32_t v___x_739_; 
v___x_739_ = lean_string_utf8_get_fast(v_s_736_, v_pos_737_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___boxed(lean_object* v_s_740_, lean_object* v_pos_741_, lean_object* v_h_742_){
_start:
{
uint32_t v_res_743_; lean_object* v_r_744_; 
v_res_743_ = l_String_Pos_get(v_s_740_, v_pos_741_, v_h_742_);
lean_dec(v_pos_741_);
lean_dec_ref(v_s_740_);
v_r_744_ = lean_box_uint32(v_res_743_);
return v_r_744_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f(lean_object* v_s_745_, lean_object* v_pos_746_){
_start:
{
lean_object* v___x_747_; uint8_t v_decide_748_; 
v___x_747_ = lean_string_utf8_byte_size(v_s_745_);
v_decide_748_ = lean_nat_dec_eq(v_pos_746_, v___x_747_);
if (v_decide_748_ == 0)
{
uint32_t v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_749_ = lean_string_utf8_get_fast(v_s_745_, v_pos_746_);
v___x_750_ = lean_box_uint32(v___x_749_);
v___x_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_751_, 0, v___x_750_);
return v___x_751_;
}
else
{
lean_object* v___x_752_; 
v___x_752_ = lean_box(0);
return v___x_752_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f___boxed(lean_object* v_s_753_, lean_object* v_pos_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_String_Pos_get_x3f(v_s_753_, v_pos_754_);
lean_dec(v_pos_754_);
lean_dec_ref(v_s_753_);
return v_res_755_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get_x21(lean_object* v_s_756_, lean_object* v_pos_757_){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; uint32_t v___x_761_; 
v___x_758_ = lean_unsigned_to_nat(0u);
v___x_759_ = lean_string_utf8_byte_size(v_s_756_);
v___x_760_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_760_, 0, v_s_756_);
lean_ctor_set(v___x_760_, 1, v___x_758_);
lean_ctor_set(v___x_760_, 2, v___x_759_);
v___x_761_ = l_String_Slice_Pos_get_x21(v___x_760_, v_pos_757_);
lean_dec_ref_known(v___x_760_, 3);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x21___boxed(lean_object* v_s_762_, lean_object* v_pos_763_){
_start:
{
uint32_t v_res_764_; lean_object* v_r_765_; 
v_res_764_ = l_String_Pos_get_x21(v_s_762_, v_pos_763_);
lean_dec(v_pos_763_);
v_r_765_ = lean_box_uint32(v_res_764_);
return v_r_765_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte___redArg(lean_object* v_s_766_, lean_object* v_pos_767_){
_start:
{
uint8_t v___x_768_; 
v___x_768_ = lean_string_get_byte_fast(v_s_766_, v_pos_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___redArg___boxed(lean_object* v_s_769_, lean_object* v_pos_770_){
_start:
{
uint8_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = l_String_Pos_byte___redArg(v_s_769_, v_pos_770_);
lean_dec_ref(v_s_769_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte(lean_object* v_s_773_, lean_object* v_pos_774_, lean_object* v_h_775_){
_start:
{
uint8_t v___x_776_; 
v___x_776_ = lean_string_get_byte_fast(v_s_773_, v_pos_774_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___boxed(lean_object* v_s_777_, lean_object* v_pos_778_, lean_object* v_h_779_){
_start:
{
uint8_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l_String_Pos_byte(v_s_777_, v_pos_778_, v_h_779_);
lean_dec_ref(v_s_777_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg(lean_object* v_pos_782_){
_start:
{
lean_inc(v_pos_782_);
return v_pos_782_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg___boxed(lean_object* v_pos_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_String_Pos_ofCopy___redArg(v_pos_783_);
lean_dec(v_pos_783_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy(lean_object* v_s_785_, lean_object* v_pos_786_){
_start:
{
lean_inc(v_pos_786_);
return v_pos_786_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___boxed(lean_object* v_s_787_, lean_object* v_pos_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_String_Pos_ofCopy(v_s_787_, v_pos_788_);
lean_dec(v_pos_788_);
lean_dec_ref(v_s_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg(lean_object* v_pos_790_){
_start:
{
lean_inc(v_pos_790_);
return v_pos_790_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg___boxed(lean_object* v_pos_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_String_Slice_Pos_copy___redArg(v_pos_791_);
lean_dec(v_pos_791_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy(lean_object* v_s_793_, lean_object* v_pos_794_){
_start:
{
lean_inc(v_pos_794_);
return v_pos_794_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___boxed(lean_object* v_s_795_, lean_object* v_pos_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l_String_Slice_Pos_copy(v_s_795_, v_pos_796_);
lean_dec(v_pos_796_);
lean_dec_ref(v_s_795_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg(lean_object* v_pos_798_){
_start:
{
lean_inc(v_pos_798_);
return v_pos_798_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg___boxed(lean_object* v_pos_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_String_Slice_Pos_toCopy___redArg(v_pos_799_);
lean_dec(v_pos_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy(lean_object* v_s_801_, lean_object* v_pos_802_){
_start:
{
lean_inc(v_pos_802_);
return v_pos_802_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___boxed(lean_object* v_s_803_, lean_object* v_pos_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_String_Slice_Pos_toCopy(v_s_803_, v_pos_804_);
lean_dec(v_pos_804_);
lean_dec_ref(v_s_803_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_806_, lean_object* v_pos_807_){
_start:
{
lean_object* v___x_808_; 
v___x_808_ = lean_nat_add(v_p_u2080_806_, v_pos_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_809_, lean_object* v_pos_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l_String_Slice_Pos_ofSliceFrom___redArg(v_p_u2080_809_, v_pos_810_);
lean_dec(v_pos_810_);
lean_dec(v_p_u2080_809_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom(lean_object* v_s_812_, lean_object* v_p_u2080_813_, lean_object* v_pos_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = lean_nat_add(v_p_u2080_813_, v_pos_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___boxed(lean_object* v_s_816_, lean_object* v_p_u2080_817_, lean_object* v_pos_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_String_Slice_Pos_ofSliceFrom(v_s_816_, v_p_u2080_817_, v_pos_818_);
lean_dec(v_pos_818_);
lean_dec(v_p_u2080_817_);
lean_dec_ref(v_s_816_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_820_, lean_object* v_pos_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = lean_nat_add(v_p_u2080_820_, v_pos_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_823_, lean_object* v_pos_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_String_Slice_Pos_ofReplaceStart___redArg(v_p_u2080_823_, v_pos_824_);
lean_dec(v_pos_824_);
lean_dec(v_p_u2080_823_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart(lean_object* v_s_826_, lean_object* v_p_u2080_827_, lean_object* v_pos_828_){
_start:
{
lean_object* v___x_829_; 
v___x_829_ = lean_nat_add(v_p_u2080_827_, v_pos_828_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___boxed(lean_object* v_s_830_, lean_object* v_p_u2080_831_, lean_object* v_pos_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_String_Slice_Pos_ofReplaceStart(v_s_830_, v_p_u2080_831_, v_pos_832_);
lean_dec(v_pos_832_);
lean_dec(v_p_u2080_831_);
lean_dec_ref(v_s_830_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg(lean_object* v_p_u2080_834_, lean_object* v_pos_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = lean_nat_sub(v_pos_835_, v_p_u2080_834_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_837_, lean_object* v_pos_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l_String_Slice_Pos_sliceFrom___redArg(v_p_u2080_837_, v_pos_838_);
lean_dec(v_pos_838_);
lean_dec(v_p_u2080_837_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom(lean_object* v_s_840_, lean_object* v_p_u2080_841_, lean_object* v_pos_842_, lean_object* v_h_843_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = lean_nat_sub(v_pos_842_, v_p_u2080_841_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___boxed(lean_object* v_s_845_, lean_object* v_p_u2080_846_, lean_object* v_pos_847_, lean_object* v_h_848_){
_start:
{
lean_object* v_res_849_; 
v_res_849_ = l_String_Slice_Pos_sliceFrom(v_s_845_, v_p_u2080_846_, v_pos_847_, v_h_848_);
lean_dec(v_pos_847_);
lean_dec(v_p_u2080_846_);
lean_dec_ref(v_s_845_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_850_, lean_object* v_pos_851_){
_start:
{
lean_object* v___x_852_; 
v___x_852_ = lean_nat_sub(v_pos_851_, v_p_u2080_850_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_853_, lean_object* v_pos_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_String_Slice_Pos_toReplaceStart___redArg(v_p_u2080_853_, v_pos_854_);
lean_dec(v_pos_854_);
lean_dec(v_p_u2080_853_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart(lean_object* v_s_856_, lean_object* v_p_u2080_857_, lean_object* v_pos_858_, lean_object* v_h_859_){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = lean_nat_sub(v_pos_858_, v_p_u2080_857_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___boxed(lean_object* v_s_861_, lean_object* v_p_u2080_862_, lean_object* v_pos_863_, lean_object* v_h_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_String_Slice_Pos_toReplaceStart(v_s_861_, v_p_u2080_862_, v_pos_863_, v_h_864_);
lean_dec(v_pos_863_);
lean_dec(v_p_u2080_862_);
lean_dec_ref(v_s_861_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg(lean_object* v_pos_866_){
_start:
{
lean_inc(v_pos_866_);
return v_pos_866_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_String_Slice_Pos_ofSliceTo___redArg(v_pos_867_);
lean_dec(v_pos_867_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo(lean_object* v_s_869_, lean_object* v_p_u2080_870_, lean_object* v_pos_871_){
_start:
{
lean_inc(v_pos_871_);
return v_pos_871_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___boxed(lean_object* v_s_872_, lean_object* v_p_u2080_873_, lean_object* v_pos_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_String_Slice_Pos_ofSliceTo(v_s_872_, v_p_u2080_873_, v_pos_874_);
lean_dec(v_pos_874_);
lean_dec(v_p_u2080_873_);
lean_dec_ref(v_s_872_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg(lean_object* v_pos_876_){
_start:
{
lean_inc(v_pos_876_);
return v_pos_876_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_String_Slice_Pos_ofReplaceEnd___redArg(v_pos_877_);
lean_dec(v_pos_877_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd(lean_object* v_s_879_, lean_object* v_p_u2080_880_, lean_object* v_pos_881_){
_start:
{
lean_inc(v_pos_881_);
return v_pos_881_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___boxed(lean_object* v_s_882_, lean_object* v_p_u2080_883_, lean_object* v_pos_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_String_Slice_Pos_ofReplaceEnd(v_s_882_, v_p_u2080_883_, v_pos_884_);
lean_dec(v_pos_884_);
lean_dec(v_p_u2080_883_);
lean_dec_ref(v_s_882_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg(lean_object* v_pos_886_){
_start:
{
lean_inc(v_pos_886_);
return v_pos_886_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg___boxed(lean_object* v_pos_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_String_Slice_Pos_sliceTo___redArg(v_pos_887_);
lean_dec(v_pos_887_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo(lean_object* v_s_889_, lean_object* v_p_u2080_890_, lean_object* v_pos_891_, lean_object* v_h_892_){
_start:
{
lean_inc(v_pos_891_);
return v_pos_891_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___boxed(lean_object* v_s_893_, lean_object* v_p_u2080_894_, lean_object* v_pos_895_, lean_object* v_h_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_String_Slice_Pos_sliceTo(v_s_893_, v_p_u2080_894_, v_pos_895_, v_h_896_);
lean_dec(v_pos_895_);
lean_dec(v_p_u2080_894_);
lean_dec_ref(v_s_893_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg(lean_object* v_pos_898_){
_start:
{
lean_inc(v_pos_898_);
return v_pos_898_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_String_Slice_Pos_toReplaceEnd___redArg(v_pos_899_);
lean_dec(v_pos_899_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd(lean_object* v_s_901_, lean_object* v_p_u2080_902_, lean_object* v_pos_903_, lean_object* v_h_904_){
_start:
{
lean_inc(v_pos_903_);
return v_pos_903_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___boxed(lean_object* v_s_905_, lean_object* v_p_u2080_906_, lean_object* v_pos_907_, lean_object* v_h_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_String_Slice_Pos_toReplaceEnd(v_s_905_, v_p_u2080_906_, v_pos_907_, v_h_908_);
lean_dec(v_pos_907_);
lean_dec(v_p_u2080_906_);
lean_dec_ref(v_s_905_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg(lean_object* v_s_910_, lean_object* v_off_911_){
_start:
{
lean_object* v_str_912_; lean_object* v_startInclusive_913_; lean_object* v___x_914_; uint8_t v___x_915_; uint8_t v___x_916_; uint8_t v___x_917_; uint8_t v___x_918_; uint8_t v___x_919_; 
v_str_912_ = lean_ctor_get(v_s_910_, 0);
v_startInclusive_913_ = lean_ctor_get(v_s_910_, 1);
v___x_914_ = lean_nat_add(v_startInclusive_913_, v_off_911_);
v___x_915_ = lean_string_get_byte_fast(v_str_912_, v___x_914_);
v___x_916_ = 128;
v___x_917_ = lean_uint8_land(v___x_915_, v___x_916_);
v___x_918_ = 0;
v___x_919_ = lean_uint8_dec_eq(v___x_917_, v___x_918_);
if (v___x_919_ == 0)
{
uint8_t v___x_920_; uint8_t v___x_921_; uint8_t v___x_922_; uint8_t v___x_923_; 
v___x_920_ = 224;
v___x_921_ = lean_uint8_land(v___x_915_, v___x_920_);
v___x_922_ = 192;
v___x_923_ = lean_uint8_dec_eq(v___x_921_, v___x_922_);
if (v___x_923_ == 0)
{
uint8_t v___x_924_; uint8_t v___x_925_; uint8_t v___x_926_; 
v___x_924_ = 240;
v___x_925_ = lean_uint8_land(v___x_915_, v___x_924_);
v___x_926_ = lean_uint8_dec_eq(v___x_925_, v___x_920_);
if (v___x_926_ == 0)
{
uint8_t v___x_927_; uint8_t v___x_928_; uint8_t v___x_929_; 
v___x_927_ = 248;
v___x_928_ = lean_uint8_land(v___x_915_, v___x_927_);
v___x_929_ = lean_uint8_dec_eq(v___x_928_, v___x_924_);
if (v___x_929_ == 0)
{
lean_object* v_zero_930_; uint8_t v_isZero_931_; lean_object* v_one_932_; lean_object* v_n_933_; 
v_zero_930_ = lean_unsigned_to_nat(0u);
v_isZero_931_ = lean_nat_dec_eq(v_off_911_, v_zero_930_);
v_one_932_ = lean_unsigned_to_nat(1u);
v_n_933_ = lean_nat_sub(v_off_911_, v_one_932_);
lean_dec(v_off_911_);
v_off_911_ = v_n_933_;
goto _start;
}
else
{
return v_off_911_;
}
}
else
{
return v_off_911_;
}
}
else
{
return v_off_911_;
}
}
else
{
return v_off_911_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg___boxed(lean_object* v_s_935_, lean_object* v_off_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_935_, v_off_936_);
lean_dec_ref(v_s_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go(lean_object* v_s_938_, lean_object* v_off_939_, lean_object* v_h_u2081_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_938_, v_off_939_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___boxed(lean_object* v_s_942_, lean_object* v_off_943_, lean_object* v_h_u2081_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_String_Slice_Pos_prevAux_go(v_s_942_, v_off_943_, v_h_u2081_944_);
lean_dec_ref(v_s_942_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg(lean_object* v_s_946_, lean_object* v_pos_947_){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_948_ = lean_unsigned_to_nat(1u);
v___x_949_ = lean_nat_sub(v_pos_947_, v___x_948_);
v___x_950_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_946_, v___x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg___boxed(lean_object* v_s_951_, lean_object* v_pos_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_String_Slice_Pos_prevAux___redArg(v_s_951_, v_pos_952_);
lean_dec(v_pos_952_);
lean_dec_ref(v_s_951_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux(lean_object* v_s_954_, lean_object* v_pos_955_, lean_object* v_h_956_){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_957_ = lean_unsigned_to_nat(1u);
v___x_958_ = lean_nat_sub(v_pos_955_, v___x_957_);
v___x_959_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_954_, v___x_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___boxed(lean_object* v_s_960_, lean_object* v_pos_961_, lean_object* v_h_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l_String_Slice_Pos_prevAux(v_s_960_, v_pos_961_, v_h_962_);
lean_dec(v_pos_961_);
lean_dec_ref(v_s_960_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg(lean_object* v_off_964_){
_start:
{
lean_inc(v_off_964_);
return v_off_964_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg___boxed(lean_object* v_off_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_String_Slice_pos___redArg(v_off_965_);
lean_dec(v_off_965_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos(lean_object* v_s_967_, lean_object* v_off_968_, lean_object* v_h_969_){
_start:
{
lean_inc(v_off_968_);
return v_off_968_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___boxed(lean_object* v_s_970_, lean_object* v_off_971_, lean_object* v_h_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_String_Slice_pos(v_s_970_, v_off_971_, v_h_972_);
lean_dec(v_off_971_);
lean_dec_ref(v_s_970_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f(lean_object* v_s_974_, lean_object* v_off_975_){
_start:
{
uint8_t v___x_976_; 
v___x_976_ = l_String_Pos_Raw_isValidForSlice(v_s_974_, v_off_975_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; 
lean_dec(v_off_975_);
v___x_977_ = lean_box(0);
return v___x_977_;
}
else
{
lean_object* v___x_978_; 
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v_off_975_);
return v___x_978_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f___boxed(lean_object* v_s_979_, lean_object* v_off_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_String_Slice_pos_x3f(v_s_979_, v_off_980_);
lean_dec_ref(v_s_979_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___redArg(lean_object* v_msg_982_){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = lean_unsigned_to_nat(0u);
v___x_984_ = lean_panic_fn_borrowed(v___x_983_, v_msg_982_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0(lean_object* v_s_985_, lean_object* v_msg_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v_msg_986_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___boxed(lean_object* v_s_988_, lean_object* v_msg_989_){
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l_panic___at___00String_Slice_pos_x21_spec__0(v_s_988_, v_msg_989_);
lean_dec_ref(v_s_988_);
return v_res_990_;
}
}
static lean_object* _init_l_String_Slice_pos_x21___closed__2(void){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_993_ = ((lean_object*)(l_String_Slice_pos_x21___closed__1));
v___x_994_ = lean_unsigned_to_nat(4u);
v___x_995_ = lean_unsigned_to_nat(1602u);
v___x_996_ = ((lean_object*)(l_String_Slice_pos_x21___closed__0));
v___x_997_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_998_ = l_mkPanicMessageWithDecl(v___x_997_, v___x_996_, v___x_995_, v___x_994_, v___x_993_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21(lean_object* v_s_999_, lean_object* v_off_1000_){
_start:
{
uint8_t v___x_1001_; 
v___x_1001_ = l_String_Pos_Raw_isValidForSlice(v_s_999_, v_off_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = lean_obj_once(&l_String_Slice_pos_x21___closed__2, &l_String_Slice_pos_x21___closed__2_once, _init_l_String_Slice_pos_x21___closed__2);
v___x_1003_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1002_);
return v___x_1003_;
}
else
{
lean_inc(v_off_1000_);
return v_off_1000_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21___boxed(lean_object* v_s_1004_, lean_object* v_off_1005_){
_start:
{
lean_object* v_res_1006_; 
v_res_1006_ = l_String_Slice_pos_x21(v_s_1004_, v_off_1005_);
lean_dec(v_off_1005_);
lean_dec_ref(v_s_1004_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next___boxed(lean_object* v_s_1010_, lean_object* v_pos_1011_, lean_object* v_h_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = lean_string_utf8_next_fast(v_s_1010_, v_pos_1011_);
lean_dec(v_pos_1011_);
lean_dec_ref(v_s_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg(lean_object* v_off_1014_){
_start:
{
lean_inc(v_off_1014_);
return v_off_1014_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg___boxed(lean_object* v_off_1015_){
_start:
{
lean_object* v_res_1016_; 
v_res_1016_ = l_String_pos___redArg(v_off_1015_);
lean_dec(v_off_1015_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_String_pos(lean_object* v_s_1017_, lean_object* v_off_1018_, lean_object* v_h_1019_){
_start:
{
lean_inc(v_off_1018_);
return v_off_1018_;
}
}
LEAN_EXPORT lean_object* l_String_pos___boxed(lean_object* v_s_1020_, lean_object* v_off_1021_, lean_object* v_h_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l_String_pos(v_s_1020_, v_off_1021_, v_h_1022_);
lean_dec(v_off_1021_);
lean_dec_ref(v_s_1020_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x3f(lean_object* v_s_1024_, lean_object* v_off_1025_){
_start:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1026_ = lean_unsigned_to_nat(0u);
v___x_1027_ = lean_string_utf8_byte_size(v_s_1024_);
v___x_1028_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1028_, 0, v_s_1024_);
lean_ctor_set(v___x_1028_, 1, v___x_1026_);
lean_ctor_set(v___x_1028_, 2, v___x_1027_);
v___x_1029_ = l_String_Slice_pos_x3f(v___x_1028_, v_off_1025_);
lean_dec_ref_known(v___x_1028_, 3);
if (!lean_is_scalar(v___x_1029_))
{
lean_object* v_val_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1038_; 
v_val_1031_ = lean_ctor_get(v___x_1029_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1033_ = v___x_1029_;
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_val_1031_);
lean_dec(v___x_1029_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1036_; 
if (v_isShared_1034_ == 0)
{
v___x_1036_ = v___x_1033_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_val_1031_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
else
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_box(0);
return v___x_1030_;
}
}
}
LEAN_EXPORT lean_object* l_String_pos_x21(lean_object* v_s_1039_, lean_object* v_off_1040_){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_string_utf8_byte_size(v_s_1039_);
v___x_1043_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1043_, 0, v_s_1039_);
lean_ctor_set(v___x_1043_, 1, v___x_1041_);
lean_ctor_set(v___x_1043_, 2, v___x_1042_);
v___x_1044_ = l_String_Slice_pos_x21(v___x_1043_, v_off_1040_);
lean_dec_ref_known(v___x_1043_, 3);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x21___boxed(lean_object* v_s_1045_, lean_object* v_off_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_String_pos_x21(v_s_1045_, v_off_1046_);
lean_dec(v_off_1046_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg(lean_object* v_pos_1048_){
_start:
{
lean_inc(v_pos_1048_);
return v_pos_1048_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg___boxed(lean_object* v_pos_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_String_Slice_Pos_cast___redArg(v_pos_1049_);
lean_dec(v_pos_1049_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast(lean_object* v_s_1051_, lean_object* v_t_1052_, lean_object* v_pos_1053_, lean_object* v_h_1054_){
_start:
{
lean_inc(v_pos_1053_);
return v_pos_1053_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___boxed(lean_object* v_s_1055_, lean_object* v_t_1056_, lean_object* v_pos_1057_, lean_object* v_h_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_String_Slice_Pos_cast(v_s_1055_, v_t_1056_, v_pos_1057_, v_h_1058_);
lean_dec(v_pos_1057_);
lean_dec_ref(v_t_1056_);
lean_dec_ref(v_s_1055_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg(lean_object* v_pos_1060_){
_start:
{
lean_inc(v_pos_1060_);
return v_pos_1060_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg___boxed(lean_object* v_pos_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_String_Pos_cast___redArg(v_pos_1061_);
lean_dec(v_pos_1061_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast(lean_object* v_s_1063_, lean_object* v_t_1064_, lean_object* v_pos_1065_, lean_object* v_h_1066_){
_start:
{
lean_inc(v_pos_1065_);
return v_pos_1065_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___boxed(lean_object* v_s_1067_, lean_object* v_t_1068_, lean_object* v_pos_1069_, lean_object* v_h_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l_String_Pos_cast(v_s_1067_, v_t_1068_, v_pos_1069_, v_h_1070_);
lean_dec(v_pos_1069_);
lean_dec_ref(v_t_1068_);
lean_dec_ref(v_s_1067_);
return v_res_1071_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_Raw_utf8GetAux(lean_object* v_x_1072_, lean_object* v_x_1073_, lean_object* v_x_1074_){
_start:
{
if (!lean_is_scalar(v_x_1072_))
{
lean_object* v_head_1076_; lean_object* v_tail_1077_; lean_object* v___y_1079_; uint8_t v_decide_1082_; 
v_head_1076_ = lean_ctor_get(v_x_1072_, 0);
v_tail_1077_ = lean_ctor_get(v_x_1072_, 1);
v_decide_1082_ = lean_nat_dec_eq(v_x_1073_, v_x_1074_);
if (v_decide_1082_ == 0)
{
uint32_t v___x_1083_; uint32_t v___x_1084_; uint8_t v___x_1085_; 
v___x_1083_ = 127;
v___x_1084_ = lean_unbox_uint32(v_head_1076_);
v___x_1085_ = lean_uint32_dec_le(v___x_1084_, v___x_1083_);
if (v___x_1085_ == 0)
{
uint32_t v___x_1086_; uint32_t v___x_1087_; uint8_t v___x_1088_; 
v___x_1086_ = 2047;
v___x_1087_ = lean_unbox_uint32(v_head_1076_);
v___x_1088_ = lean_uint32_dec_le(v___x_1087_, v___x_1086_);
if (v___x_1088_ == 0)
{
uint32_t v___x_1089_; uint32_t v___x_1090_; uint8_t v___x_1091_; 
v___x_1089_ = 65535;
v___x_1090_ = lean_unbox_uint32(v_head_1076_);
v___x_1091_ = lean_uint32_dec_le(v___x_1090_, v___x_1089_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_unsigned_to_nat(4u);
v___y_1079_ = v___x_1092_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1093_; 
v___x_1093_ = lean_unsigned_to_nat(3u);
v___y_1079_ = v___x_1093_;
goto v___jp_1078_;
}
}
else
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_unsigned_to_nat(2u);
v___y_1079_ = v___x_1094_;
goto v___jp_1078_;
}
}
else
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_unsigned_to_nat(1u);
v___y_1079_ = v___x_1095_;
goto v___jp_1078_;
}
}
else
{
uint32_t v___x_1096_; 
lean_dec(v_x_1073_);
v___x_1096_ = lean_unbox_uint32(v_head_1076_);
return v___x_1096_;
}
v___jp_1078_:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_nat_add(v_x_1073_, v___y_1079_);
lean_dec(v_x_1073_);
v_x_1072_ = v_tail_1077_;
v_x_1073_ = v___x_1080_;
goto _start;
}
}
else
{
uint32_t v___x_1075_; 
lean_dec(v_x_1073_);
v___x_1075_ = 65;
return v___x_1075_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux___boxed(lean_object* v_x_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_){
_start:
{
uint32_t v_res_1100_; lean_object* v_r_1101_; 
v_res_1100_ = l_String_Pos_Raw_utf8GetAux(v_x_1097_, v_x_1098_, v_x_1099_);
lean_dec(v_x_1099_);
lean_dec(v_x_1097_);
v_r_1101_ = lean_box_uint32(v_res_1100_);
return v_r_1101_;
}
}
LEAN_EXPORT uint32_t l_String_utf8GetAux(lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_){
_start:
{
uint32_t v___x_1105_; 
v___x_1105_ = l_String_Pos_Raw_utf8GetAux(v_a_1102_, v_a_1103_, v_a_1104_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux___boxed(lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_){
_start:
{
uint32_t v_res_1109_; lean_object* v_r_1110_; 
v_res_1109_ = l_String_utf8GetAux(v_a_1106_, v_a_1107_, v_a_1108_);
lean_dec(v_a_1108_);
lean_dec(v_a_1106_);
v_r_1110_ = lean_box_uint32(v_res_1109_);
return v_r_1110_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get___boxed(lean_object* v_s_1113_, lean_object* v_p_1114_){
_start:
{
uint32_t v_res_1115_; lean_object* v_r_1116_; 
v_res_1115_ = lean_string_utf8_get(v_s_1113_, v_p_1114_);
lean_dec(v_p_1114_);
lean_dec_ref(v_s_1113_);
v_r_1116_ = lean_box_uint32(v_res_1115_);
return v_r_1116_;
}
}
LEAN_EXPORT lean_object* l_String_get___boxed(lean_object* v_s_1119_, lean_object* v_p_1120_){
_start:
{
uint32_t v_res_1121_; lean_object* v_r_1122_; 
v_res_1121_ = lean_string_utf8_get(v_s_1119_, v_p_1120_);
lean_dec(v_p_1120_);
lean_dec_ref(v_s_1119_);
v_r_1122_ = lean_box_uint32(v_res_1121_);
return v_r_1122_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f(lean_object* v_x_1123_, lean_object* v_x_1124_, lean_object* v_x_1125_){
_start:
{
if (!lean_is_scalar(v_x_1123_))
{
lean_object* v_head_1127_; lean_object* v_tail_1128_; lean_object* v___y_1130_; uint8_t v_decide_1133_; 
v_head_1127_ = lean_ctor_get(v_x_1123_, 0);
v_tail_1128_ = lean_ctor_get(v_x_1123_, 1);
v_decide_1133_ = lean_nat_dec_eq(v_x_1124_, v_x_1125_);
if (v_decide_1133_ == 0)
{
uint32_t v___x_1134_; uint32_t v___x_1135_; uint8_t v___x_1136_; 
v___x_1134_ = 127;
v___x_1135_ = lean_unbox_uint32(v_head_1127_);
v___x_1136_ = lean_uint32_dec_le(v___x_1135_, v___x_1134_);
if (v___x_1136_ == 0)
{
uint32_t v___x_1137_; uint32_t v___x_1138_; uint8_t v___x_1139_; 
v___x_1137_ = 2047;
v___x_1138_ = lean_unbox_uint32(v_head_1127_);
v___x_1139_ = lean_uint32_dec_le(v___x_1138_, v___x_1137_);
if (v___x_1139_ == 0)
{
uint32_t v___x_1140_; uint32_t v___x_1141_; uint8_t v___x_1142_; 
v___x_1140_ = 65535;
v___x_1141_ = lean_unbox_uint32(v_head_1127_);
v___x_1142_ = lean_uint32_dec_le(v___x_1141_, v___x_1140_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_unsigned_to_nat(4u);
v___y_1130_ = v___x_1143_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1144_; 
v___x_1144_ = lean_unsigned_to_nat(3u);
v___y_1130_ = v___x_1144_;
goto v___jp_1129_;
}
}
else
{
lean_object* v___x_1145_; 
v___x_1145_ = lean_unsigned_to_nat(2u);
v___y_1130_ = v___x_1145_;
goto v___jp_1129_;
}
}
else
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_unsigned_to_nat(1u);
v___y_1130_ = v___x_1146_;
goto v___jp_1129_;
}
}
else
{
lean_object* v___x_1147_; 
lean_dec(v_x_1124_);
lean_inc(v_head_1127_);
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v_head_1127_);
return v___x_1147_;
}
v___jp_1129_:
{
lean_object* v___x_1131_; 
v___x_1131_ = lean_nat_add(v_x_1124_, v___y_1130_);
lean_dec(v_x_1124_);
v_x_1123_ = v_tail_1128_;
v_x_1124_ = v___x_1131_;
goto _start;
}
}
else
{
lean_object* v___x_1126_; 
lean_dec(v_x_1124_);
v___x_1126_ = lean_box(0);
return v___x_1126_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f___boxed(lean_object* v_x_1148_, lean_object* v_x_1149_, lean_object* v_x_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_String_Pos_Raw_utf8GetAux_x3f(v_x_1148_, v_x_1149_, v_x_1150_);
lean_dec(v_x_1150_);
lean_dec(v_x_1148_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f(lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_String_Pos_Raw_utf8GetAux_x3f(v_a_1152_, v_a_1153_, v_a_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f___boxed(lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_String_utf8GetAux_x3f(v_a_1156_, v_a_1157_, v_a_1158_);
lean_dec(v_a_1158_);
lean_dec(v_a_1156_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1162_, lean_object* v_a_00___x40___internal___hyg_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1162_, v_a_00___x40___internal___hyg_1163_);
lean_dec(v_a_00___x40___internal___hyg_1163_);
lean_dec_ref(v_a_00___x40___internal___hyg_1162_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_String_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1167_, lean_object* v_a_00___x40___internal___hyg_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1167_, v_a_00___x40___internal___hyg_1168_);
lean_dec(v_a_00___x40___internal___hyg_1168_);
lean_dec_ref(v_a_00___x40___internal___hyg_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x21___boxed(lean_object* v_s_1172_, lean_object* v_p_1173_){
_start:
{
uint32_t v_res_1174_; lean_object* v_r_1175_; 
v_res_1174_ = lean_string_utf8_get_bang(v_s_1172_, v_p_1173_);
lean_dec(v_p_1173_);
lean_dec_ref(v_s_1172_);
v_r_1175_ = lean_box_uint32(v_res_1174_);
return v_r_1175_;
}
}
LEAN_EXPORT lean_object* l_String_get_x21___boxed(lean_object* v_s_1178_, lean_object* v_p_1179_){
_start:
{
uint32_t v_res_1180_; lean_object* v_r_1181_; 
v_res_1180_ = lean_string_utf8_get_bang(v_s_1178_, v_p_1179_);
lean_dec(v_p_1179_);
lean_dec_ref(v_s_1178_);
v_r_1181_ = lean_box_uint32(v_res_1180_);
return v_r_1181_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux(uint32_t v_c_x27_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_){
_start:
{
if (!lean_is_scalar(v_x_1183_))
{
lean_object* v_head_1186_; lean_object* v_tail_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1214_; 
v_head_1186_ = lean_ctor_get(v_x_1183_, 0);
v_tail_1187_ = lean_ctor_get(v_x_1183_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_x_1183_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1189_ = v_x_1183_;
v_isShared_1190_ = v_isSharedCheck_1214_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_tail_1187_);
lean_inc(v_head_1186_);
lean_dec(v_x_1183_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1214_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v___y_1192_; uint8_t v_decide_1198_; 
v_decide_1198_ = lean_nat_dec_eq(v_x_1184_, v_x_1185_);
if (v_decide_1198_ == 0)
{
uint32_t v___x_1199_; uint32_t v___x_1200_; uint8_t v___x_1201_; 
v___x_1199_ = 127;
v___x_1200_ = lean_unbox_uint32(v_head_1186_);
v___x_1201_ = lean_uint32_dec_le(v___x_1200_, v___x_1199_);
if (v___x_1201_ == 0)
{
uint32_t v___x_1202_; uint32_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1202_ = 2047;
v___x_1203_ = lean_unbox_uint32(v_head_1186_);
v___x_1204_ = lean_uint32_dec_le(v___x_1203_, v___x_1202_);
if (v___x_1204_ == 0)
{
uint32_t v___x_1205_; uint32_t v___x_1206_; uint8_t v___x_1207_; 
v___x_1205_ = 65535;
v___x_1206_ = lean_unbox_uint32(v_head_1186_);
v___x_1207_ = lean_uint32_dec_le(v___x_1206_, v___x_1205_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; 
v___x_1208_ = lean_unsigned_to_nat(4u);
v___y_1192_ = v___x_1208_;
goto v___jp_1191_;
}
else
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_unsigned_to_nat(3u);
v___y_1192_ = v___x_1209_;
goto v___jp_1191_;
}
}
else
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_unsigned_to_nat(2u);
v___y_1192_ = v___x_1210_;
goto v___jp_1191_;
}
}
else
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_unsigned_to_nat(1u);
v___y_1192_ = v___x_1211_;
goto v___jp_1191_;
}
}
else
{
lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_del_object(v___x_1189_);
lean_dec(v_head_1186_);
v___x_1212_ = lean_box_uint32(v_c_x27_1182_);
v___x_1213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
lean_ctor_set(v___x_1213_, 1, v_tail_1187_);
return v___x_1213_;
}
v___jp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1196_; 
v___x_1193_ = lean_nat_add(v_x_1184_, v___y_1192_);
v___x_1194_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1182_, v_tail_1187_, v___x_1193_, v_x_1185_);
lean_dec(v___x_1193_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 1, v___x_1194_);
v___x_1196_ = v___x_1189_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_head_1186_);
lean_ctor_set(v_reuseFailAlloc_1197_, 1, v___x_1194_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
}
}
else
{
return v_x_1183_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux___boxed(lean_object* v_c_x27_1215_, lean_object* v_x_1216_, lean_object* v_x_1217_, lean_object* v_x_1218_){
_start:
{
uint32_t v_c_x27_boxed_1219_; lean_object* v_res_1220_; 
v_c_x27_boxed_1219_ = lean_unbox_uint32(v_c_x27_1215_);
lean_dec(v_c_x27_1215_);
v_res_1220_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_boxed_1219_, v_x_1216_, v_x_1217_, v_x_1218_);
lean_dec(v_x_1218_);
lean_dec(v_x_1217_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux(uint32_t v_c_x27_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1221_, v_a_1222_, v_a_1223_, v_a_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux___boxed(lean_object* v_c_x27_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
uint32_t v_c_x27_boxed_1230_; lean_object* v_res_1231_; 
v_c_x27_boxed_1230_ = lean_unbox_uint32(v_c_x27_1226_);
lean_dec(v_c_x27_1226_);
v_res_1231_ = l_String_utf8SetAux(v_c_x27_boxed_1230_, v_a_1227_, v_a_1228_, v_a_1229_);
lean_dec(v_a_1229_);
lean_dec(v_a_1228_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg(lean_object* v_s_1232_, lean_object* v_pos_1233_){
_start:
{
lean_object* v_str_1234_; lean_object* v_startInclusive_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v_str_1234_ = lean_ctor_get(v_s_1232_, 0);
v_startInclusive_1235_ = lean_ctor_get(v_s_1232_, 1);
v___x_1236_ = lean_nat_add(v_startInclusive_1235_, v_pos_1233_);
v___x_1237_ = lean_string_utf8_next_fast(v_str_1234_, v___x_1236_);
lean_dec(v___x_1236_);
v___x_1238_ = lean_nat_sub(v___x_1237_, v_startInclusive_1235_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg___boxed(lean_object* v_s_1239_, lean_object* v_pos_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_String_Slice_Pos_nextFast___redArg(v_s_1239_, v_pos_1240_);
lean_dec(v_pos_1240_);
lean_dec_ref(v_s_1239_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast(lean_object* v_s_1242_, lean_object* v_pos_1243_, lean_object* v_h_1244_){
_start:
{
lean_object* v_str_1245_; lean_object* v_startInclusive_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v_str_1245_ = lean_ctor_get(v_s_1242_, 0);
v_startInclusive_1246_ = lean_ctor_get(v_s_1242_, 1);
v___x_1247_ = lean_nat_add(v_startInclusive_1246_, v_pos_1243_);
v___x_1248_ = lean_string_utf8_next_fast(v_str_1245_, v___x_1247_);
lean_dec(v___x_1247_);
v___x_1249_ = lean_nat_sub(v___x_1248_, v_startInclusive_1246_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___boxed(lean_object* v_s_1250_, lean_object* v_pos_1251_, lean_object* v_h_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_String_Slice_Pos_nextFast(v_s_1250_, v_pos_1251_, v_h_1252_);
lean_dec(v_pos_1251_);
lean_dec_ref(v_s_1250_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f(lean_object* v_s_1254_, lean_object* v_pos_1255_){
_start:
{
lean_object* v_str_1256_; lean_object* v_startInclusive_1257_; lean_object* v_endExclusive_1258_; lean_object* v___x_1259_; uint8_t v_decide_1260_; 
v_str_1256_ = lean_ctor_get(v_s_1254_, 0);
v_startInclusive_1257_ = lean_ctor_get(v_s_1254_, 1);
v_endExclusive_1258_ = lean_ctor_get(v_s_1254_, 2);
v___x_1259_ = lean_nat_sub(v_endExclusive_1258_, v_startInclusive_1257_);
v_decide_1260_ = lean_nat_dec_eq(v_pos_1255_, v___x_1259_);
lean_dec(v___x_1259_);
if (v_decide_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1261_ = lean_nat_add(v_startInclusive_1257_, v_pos_1255_);
v___x_1262_ = lean_string_utf8_next_fast(v_str_1256_, v___x_1261_);
lean_dec(v___x_1261_);
v___x_1263_ = lean_nat_sub(v___x_1262_, v_startInclusive_1257_);
v___x_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
return v___x_1264_;
}
else
{
lean_object* v___x_1265_; 
v___x_1265_ = lean_box(0);
return v___x_1265_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f___boxed(lean_object* v_s_1266_, lean_object* v_pos_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_String_Slice_Pos_next_x3f(v_s_1266_, v_pos_1267_);
lean_dec(v_pos_1267_);
lean_dec_ref(v_s_1266_);
return v_res_1268_;
}
}
static lean_object* _init_l_String_Slice_Pos_next_x21___closed__2(void){
_start:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1271_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__1));
v___x_1272_ = lean_unsigned_to_nat(29u);
v___x_1273_ = lean_unsigned_to_nat(2077u);
v___x_1274_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__0));
v___x_1275_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1276_ = l_mkPanicMessageWithDecl(v___x_1275_, v___x_1274_, v___x_1273_, v___x_1272_, v___x_1271_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21(lean_object* v_s_1277_, lean_object* v_pos_1278_){
_start:
{
lean_object* v_str_1279_; lean_object* v_startInclusive_1280_; lean_object* v_endExclusive_1281_; lean_object* v___x_1282_; uint8_t v_decide_1283_; 
v_str_1279_ = lean_ctor_get(v_s_1277_, 0);
v_startInclusive_1280_ = lean_ctor_get(v_s_1277_, 1);
v_endExclusive_1281_ = lean_ctor_get(v_s_1277_, 2);
v___x_1282_ = lean_nat_sub(v_endExclusive_1281_, v_startInclusive_1280_);
v_decide_1283_ = lean_nat_dec_eq(v_pos_1278_, v___x_1282_);
lean_dec(v___x_1282_);
if (v_decide_1283_ == 0)
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1284_ = lean_nat_add(v_startInclusive_1280_, v_pos_1278_);
v___x_1285_ = lean_string_utf8_next_fast(v_str_1279_, v___x_1284_);
lean_dec(v___x_1284_);
v___x_1286_ = lean_nat_sub(v___x_1285_, v_startInclusive_1280_);
return v___x_1286_;
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_obj_once(&l_String_Slice_Pos_next_x21___closed__2, &l_String_Slice_Pos_next_x21___closed__2_once, _init_l_String_Slice_Pos_next_x21___closed__2);
v___x_1288_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1287_);
return v___x_1288_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21___boxed(lean_object* v_s_1289_, lean_object* v_pos_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_String_Slice_Pos_next_x21(v_s_1289_, v_pos_1290_);
lean_dec(v_pos_1290_);
lean_dec_ref(v_s_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f(lean_object* v_s_1292_, lean_object* v_pos_1293_){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = lean_string_utf8_byte_size(v_s_1292_);
v___x_1296_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1296_, 0, v_s_1292_);
lean_ctor_set(v___x_1296_, 1, v___x_1294_);
lean_ctor_set(v___x_1296_, 2, v___x_1295_);
v___x_1297_ = l_String_Slice_Pos_next_x3f(v___x_1296_, v_pos_1293_);
lean_dec_ref_known(v___x_1296_, 3);
if (!lean_is_scalar(v___x_1297_))
{
lean_object* v_val_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1306_; 
v_val_1299_ = lean_ctor_get(v___x_1297_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1297_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1301_ = v___x_1297_;
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_val_1299_);
lean_dec(v___x_1297_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1304_; 
if (v_isShared_1302_ == 0)
{
v___x_1304_ = v___x_1301_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_val_1299_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
else
{
lean_object* v___x_1298_; 
v___x_1298_ = lean_box(0);
return v___x_1298_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f___boxed(lean_object* v_s_1307_, lean_object* v_pos_1308_){
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l_String_Pos_next_x3f(v_s_1307_, v_pos_1308_);
lean_dec(v_pos_1308_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21(lean_object* v_s_1310_, lean_object* v_pos_1311_){
_start:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1312_ = lean_unsigned_to_nat(0u);
v___x_1313_ = lean_string_utf8_byte_size(v_s_1310_);
v___x_1314_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1314_, 0, v_s_1310_);
lean_ctor_set(v___x_1314_, 1, v___x_1312_);
lean_ctor_set(v___x_1314_, 2, v___x_1313_);
v___x_1315_ = l_String_Slice_Pos_next_x21(v___x_1314_, v_pos_1311_);
lean_dec_ref_known(v___x_1314_, 3);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21___boxed(lean_object* v_s_1316_, lean_object* v_pos_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_String_Pos_next_x21(v_s_1316_, v_pos_1317_);
lean_dec(v_pos_1317_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_String_sliceTo(lean_object* v_s_1319_, lean_object* v_p_1320_){
_start:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = lean_unsigned_to_nat(0u);
v___x_1322_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1322_, 0, v_s_1319_);
lean_ctor_set(v___x_1322_, 1, v___x_1321_);
lean_ctor_set(v___x_1322_, 2, v_p_1320_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l_String_replaceEnd(lean_object* v_s_1323_, lean_object* v_p_1324_){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___x_1326_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1326_, 0, v_s_1323_);
lean_ctor_set(v___x_1326_, 1, v___x_1325_);
lean_ctor_set(v___x_1326_, 2, v_p_1324_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_String_sliceFrom(lean_object* v_s_1327_, lean_object* v_p_1328_){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = lean_string_utf8_byte_size(v_s_1327_);
v___x_1330_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1330_, 0, v_s_1327_);
lean_ctor_set(v___x_1330_, 1, v_p_1328_);
lean_ctor_set(v___x_1330_, 2, v___x_1329_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStart(lean_object* v_s_1331_, lean_object* v_p_1332_){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = lean_string_utf8_byte_size(v_s_1331_);
v___x_1334_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1334_, 0, v_s_1331_);
lean_ctor_set(v___x_1334_, 1, v_p_1332_);
lean_ctor_set(v___x_1334_, 2, v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_String_slice___redArg(lean_object* v_s_1335_, lean_object* v_startInclusive_1336_, lean_object* v_endExclusive_1337_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1338_, 0, v_s_1335_);
lean_ctor_set(v___x_1338_, 1, v_startInclusive_1336_);
lean_ctor_set(v___x_1338_, 2, v_endExclusive_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_String_slice(lean_object* v_s_1339_, lean_object* v_startInclusive_1340_, lean_object* v_endExclusive_1341_, lean_object* v_h_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1343_, 0, v_s_1339_);
lean_ctor_set(v___x_1343_, 1, v_startInclusive_1340_);
lean_ctor_set(v___x_1343_, 2, v_endExclusive_1341_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x3f(lean_object* v_s_1344_, lean_object* v_startInclusive_1345_, lean_object* v_endExclusive_1346_){
_start:
{
uint8_t v___x_1347_; 
v___x_1347_ = lean_nat_dec_le(v_startInclusive_1345_, v_endExclusive_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; 
lean_dec(v_endExclusive_1346_);
lean_dec(v_startInclusive_1345_);
lean_dec_ref(v_s_1344_);
v___x_1348_ = lean_box(0);
return v___x_1348_;
}
else
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1349_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1349_, 0, v_s_1344_);
lean_ctor_set(v___x_1349_, 1, v_startInclusive_1345_);
lean_ctor_set(v___x_1349_, 2, v_endExclusive_1346_);
v___x_1350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
return v___x_1350_;
}
}
}
LEAN_EXPORT lean_object* l_String_slice_x21(lean_object* v_s_1351_, lean_object* v_p_u2081_1352_, lean_object* v_p_u2082_1353_){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_string_utf8_byte_size(v_s_1351_);
v___x_1356_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1356_, 0, v_s_1351_);
lean_ctor_set(v___x_1356_, 1, v___x_1354_);
lean_ctor_set(v___x_1356_, 2, v___x_1355_);
v___x_1357_ = l_String_Slice_slice_x21(v___x_1356_, v_p_u2081_1352_, v_p_u2082_1353_);
return v___x_1357_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x21___boxed(lean_object* v_s_1358_, lean_object* v_p_u2081_1359_, lean_object* v_p_u2082_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_String_slice_x21(v_s_1358_, v_p_u2081_1359_, v_p_u2082_1360_);
lean_dec(v_p_u2082_1360_);
lean_dec(v_p_u2081_1359_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21(lean_object* v_s_1362_, lean_object* v_p_u2081_1363_, lean_object* v_p_u2082_1364_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_String_slice_x21(v_s_1362_, v_p_u2081_1363_, v_p_u2082_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21___boxed(lean_object* v_s_1366_, lean_object* v_p_u2081_1367_, lean_object* v_p_u2082_1368_){
_start:
{
lean_object* v_res_1369_; 
v_res_1369_ = l_String_replaceStartEnd_x21(v_s_1366_, v_p_u2081_1367_, v_p_u2082_1368_);
lean_dec(v_p_u2082_1368_);
lean_dec(v_p_u2081_1367_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_1370_, lean_object* v_pos_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_nat_add(v_p_u2080_1370_, v_pos_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_1373_, lean_object* v_pos_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l_String_Pos_ofSliceFrom___redArg(v_p_u2080_1373_, v_pos_1374_);
lean_dec(v_pos_1374_);
lean_dec(v_p_u2080_1373_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom(lean_object* v_s_1376_, lean_object* v_p_u2080_1377_, lean_object* v_pos_1378_){
_start:
{
lean_object* v___x_1379_; 
v___x_1379_ = lean_nat_add(v_p_u2080_1377_, v_pos_1378_);
return v___x_1379_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___boxed(lean_object* v_s_1380_, lean_object* v_p_u2080_1381_, lean_object* v_pos_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_String_Pos_ofSliceFrom(v_s_1380_, v_p_u2080_1381_, v_pos_1382_);
lean_dec(v_pos_1382_);
lean_dec(v_p_u2080_1381_);
lean_dec_ref(v_s_1380_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_1384_, lean_object* v_pos_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = lean_nat_add(v_p_u2080_1384_, v_pos_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_1387_, lean_object* v_pos_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_String_Pos_ofReplaceStart___redArg(v_p_u2080_1387_, v_pos_1388_);
lean_dec(v_pos_1388_);
lean_dec(v_p_u2080_1387_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart(lean_object* v_s_1390_, lean_object* v_p_u2080_1391_, lean_object* v_pos_1392_){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = lean_nat_add(v_p_u2080_1391_, v_pos_1392_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___boxed(lean_object* v_s_1394_, lean_object* v_p_u2080_1395_, lean_object* v_pos_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l_String_Pos_ofReplaceStart(v_s_1394_, v_p_u2080_1395_, v_pos_1396_);
lean_dec(v_pos_1396_);
lean_dec(v_p_u2080_1395_);
lean_dec_ref(v_s_1394_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg(lean_object* v_p_u2080_1398_, lean_object* v_pos_1399_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_nat_sub(v_pos_1399_, v_p_u2080_1398_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_1401_, lean_object* v_pos_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_String_Pos_sliceFrom___redArg(v_p_u2080_1401_, v_pos_1402_);
lean_dec(v_pos_1402_);
lean_dec(v_p_u2080_1401_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom(lean_object* v_s_1404_, lean_object* v_p_u2080_1405_, lean_object* v_pos_1406_, lean_object* v_h_1407_){
_start:
{
lean_object* v___x_1408_; 
v___x_1408_ = lean_nat_sub(v_pos_1406_, v_p_u2080_1405_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___boxed(lean_object* v_s_1409_, lean_object* v_p_u2080_1410_, lean_object* v_pos_1411_, lean_object* v_h_1412_){
_start:
{
lean_object* v_res_1413_; 
v_res_1413_ = l_String_Pos_sliceFrom(v_s_1409_, v_p_u2080_1410_, v_pos_1411_, v_h_1412_);
lean_dec(v_pos_1411_);
lean_dec(v_p_u2080_1410_);
lean_dec_ref(v_s_1409_);
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_1414_, lean_object* v_pos_1415_){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = lean_nat_sub(v_pos_1415_, v_p_u2080_1414_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_1417_, lean_object* v_pos_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l_String_Pos_toReplaceStart___redArg(v_p_u2080_1417_, v_pos_1418_);
lean_dec(v_pos_1418_);
lean_dec(v_p_u2080_1417_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart(lean_object* v_s_1420_, lean_object* v_p_u2080_1421_, lean_object* v_pos_1422_, lean_object* v_h_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = lean_nat_sub(v_pos_1422_, v_p_u2080_1421_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___boxed(lean_object* v_s_1425_, lean_object* v_p_u2080_1426_, lean_object* v_pos_1427_, lean_object* v_h_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_String_Pos_toReplaceStart(v_s_1425_, v_p_u2080_1426_, v_pos_1427_, v_h_1428_);
lean_dec(v_pos_1427_);
lean_dec(v_p_u2080_1426_);
lean_dec_ref(v_s_1425_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg(lean_object* v_pos_1430_){
_start:
{
lean_inc(v_pos_1430_);
return v_pos_1430_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_String_Pos_ofSliceTo___redArg(v_pos_1431_);
lean_dec(v_pos_1431_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo(lean_object* v_s_1433_, lean_object* v_p_u2080_1434_, lean_object* v_pos_1435_){
_start:
{
lean_inc(v_pos_1435_);
return v_pos_1435_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___boxed(lean_object* v_s_1436_, lean_object* v_p_u2080_1437_, lean_object* v_pos_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_String_Pos_ofSliceTo(v_s_1436_, v_p_u2080_1437_, v_pos_1438_);
lean_dec(v_pos_1438_);
lean_dec(v_p_u2080_1437_);
lean_dec_ref(v_s_1436_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg(lean_object* v_pos_1440_){
_start:
{
lean_inc(v_pos_1440_);
return v_pos_1440_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_String_Pos_ofReplaceEnd___redArg(v_pos_1441_);
lean_dec(v_pos_1441_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd(lean_object* v_s_1443_, lean_object* v_p_u2080_1444_, lean_object* v_pos_1445_){
_start:
{
lean_inc(v_pos_1445_);
return v_pos_1445_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___boxed(lean_object* v_s_1446_, lean_object* v_p_u2080_1447_, lean_object* v_pos_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_String_Pos_ofReplaceEnd(v_s_1446_, v_p_u2080_1447_, v_pos_1448_);
lean_dec(v_pos_1448_);
lean_dec(v_p_u2080_1447_);
lean_dec_ref(v_s_1446_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg(lean_object* v_pos_1450_){
_start:
{
lean_inc(v_pos_1450_);
return v_pos_1450_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg___boxed(lean_object* v_pos_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_String_Pos_sliceTo___redArg(v_pos_1451_);
lean_dec(v_pos_1451_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo(lean_object* v_s_1453_, lean_object* v_p_u2080_1454_, lean_object* v_pos_1455_, lean_object* v_h_1456_){
_start:
{
lean_inc(v_pos_1455_);
return v_pos_1455_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___boxed(lean_object* v_s_1457_, lean_object* v_p_u2080_1458_, lean_object* v_pos_1459_, lean_object* v_h_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_String_Pos_sliceTo(v_s_1457_, v_p_u2080_1458_, v_pos_1459_, v_h_1460_);
lean_dec(v_pos_1459_);
lean_dec(v_p_u2080_1458_);
lean_dec_ref(v_s_1457_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg(lean_object* v_pos_1462_){
_start:
{
lean_inc(v_pos_1462_);
return v_pos_1462_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_String_Pos_toReplaceEnd___redArg(v_pos_1463_);
lean_dec(v_pos_1463_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd(lean_object* v_s_1465_, lean_object* v_p_u2080_1466_, lean_object* v_pos_1467_, lean_object* v_h_1468_){
_start:
{
lean_inc(v_pos_1467_);
return v_pos_1467_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___boxed(lean_object* v_s_1469_, lean_object* v_p_u2080_1470_, lean_object* v_pos_1471_, lean_object* v_h_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_String_Pos_toReplaceEnd(v_s_1469_, v_p_u2080_1470_, v_pos_1471_, v_h_1472_);
lean_dec(v_pos_1471_);
lean_dec(v_p_u2080_1470_);
lean_dec_ref(v_s_1469_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg(lean_object* v_p_u2080_1474_, lean_object* v_pos_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = lean_nat_add(v_p_u2080_1474_, v_pos_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1477_, lean_object* v_pos_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l_String_Slice_Pos_ofSlice___redArg(v_p_u2080_1477_, v_pos_1478_);
lean_dec(v_pos_1478_);
lean_dec(v_p_u2080_1477_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice(lean_object* v_s_1480_, lean_object* v_p_u2080_1481_, lean_object* v_p_u2081_1482_, lean_object* v_h_1483_, lean_object* v_pos_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_nat_add(v_p_u2080_1481_, v_pos_1484_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___boxed(lean_object* v_s_1486_, lean_object* v_p_u2080_1487_, lean_object* v_p_u2081_1488_, lean_object* v_h_1489_, lean_object* v_pos_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_String_Slice_Pos_ofSlice(v_s_1486_, v_p_u2080_1487_, v_p_u2081_1488_, v_h_1489_, v_pos_1490_);
lean_dec(v_pos_1490_);
lean_dec(v_p_u2081_1488_);
lean_dec(v_p_u2080_1487_);
lean_dec_ref(v_s_1486_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg(lean_object* v_p_u2080_1492_, lean_object* v_pos_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_nat_add(v_p_u2080_1492_, v_pos_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1495_, lean_object* v_pos_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_String_Pos_ofSlice___redArg(v_p_u2080_1495_, v_pos_1496_);
lean_dec(v_pos_1496_);
lean_dec(v_p_u2080_1495_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice(lean_object* v_s_1498_, lean_object* v_p_u2080_1499_, lean_object* v_p_u2081_1500_, lean_object* v_h_1501_, lean_object* v_pos_1502_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = lean_nat_add(v_p_u2080_1499_, v_pos_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___boxed(lean_object* v_s_1504_, lean_object* v_p_u2080_1505_, lean_object* v_p_u2081_1506_, lean_object* v_h_1507_, lean_object* v_pos_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_String_Pos_ofSlice(v_s_1504_, v_p_u2080_1505_, v_p_u2081_1506_, v_h_1507_, v_pos_1508_);
lean_dec(v_pos_1508_);
lean_dec(v_p_u2081_1506_);
lean_dec(v_p_u2080_1505_);
lean_dec_ref(v_s_1504_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg(lean_object* v_pos_1510_, lean_object* v_p_u2080_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_nat_sub(v_pos_1510_, v_p_u2080_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg___boxed(lean_object* v_pos_1513_, lean_object* v_p_u2080_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_String_Slice_Pos_slice___redArg(v_pos_1513_, v_p_u2080_1514_);
lean_dec(v_p_u2080_1514_);
lean_dec(v_pos_1513_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice(lean_object* v_s_1516_, lean_object* v_pos_1517_, lean_object* v_p_u2080_1518_, lean_object* v_p_u2081_1519_, lean_object* v_h_u2081_1520_, lean_object* v_h_u2082_1521_){
_start:
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_nat_sub(v_pos_1517_, v_p_u2080_1518_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___boxed(lean_object* v_s_1523_, lean_object* v_pos_1524_, lean_object* v_p_u2080_1525_, lean_object* v_p_u2081_1526_, lean_object* v_h_u2081_1527_, lean_object* v_h_u2082_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_String_Slice_Pos_slice(v_s_1523_, v_pos_1524_, v_p_u2080_1525_, v_p_u2081_1526_, v_h_u2081_1527_, v_h_u2082_1528_);
lean_dec(v_p_u2081_1526_);
lean_dec(v_p_u2080_1525_);
lean_dec(v_pos_1524_);
lean_dec_ref(v_s_1523_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg(lean_object* v_pos_1530_, lean_object* v_p_u2080_1531_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_nat_sub(v_pos_1530_, v_p_u2080_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg___boxed(lean_object* v_pos_1533_, lean_object* v_p_u2080_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_String_Pos_slice___redArg(v_pos_1533_, v_p_u2080_1534_);
lean_dec(v_p_u2080_1534_);
lean_dec(v_pos_1533_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice(lean_object* v_s_1536_, lean_object* v_pos_1537_, lean_object* v_p_u2080_1538_, lean_object* v_p_u2081_1539_, lean_object* v_h_u2081_1540_, lean_object* v_h_u2082_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = lean_nat_sub(v_pos_1537_, v_p_u2080_1538_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___boxed(lean_object* v_s_1543_, lean_object* v_pos_1544_, lean_object* v_p_u2080_1545_, lean_object* v_p_u2081_1546_, lean_object* v_h_u2081_1547_, lean_object* v_h_u2082_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_String_Pos_slice(v_s_1543_, v_pos_1544_, v_p_u2080_1545_, v_p_u2081_1546_, v_h_u2081_1547_, v_h_u2082_1548_);
lean_dec(v_p_u2081_1546_);
lean_dec(v_p_u2080_1545_);
lean_dec(v_pos_1544_);
lean_dec_ref(v_s_1543_);
return v_res_1549_;
}
}
static lean_object* _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; 
v___x_1552_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__1));
v___x_1553_ = lean_unsigned_to_nat(4u);
v___x_1554_ = lean_unsigned_to_nat(2629u);
v___x_1555_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__0));
v___x_1556_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1557_ = l_mkPanicMessageWithDecl(v___x_1556_, v___x_1555_, v___x_1554_, v___x_1553_, v___x_1552_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg(lean_object* v_pos_1558_, lean_object* v_p_u2080_1559_, lean_object* v_p_u2081_1560_){
_start:
{
uint8_t v___x_1565_; 
v___x_1565_ = lean_nat_dec_le(v_p_u2080_1559_, v_pos_1558_);
if (v___x_1565_ == 0)
{
goto v___jp_1561_;
}
else
{
uint8_t v___x_1566_; 
v___x_1566_ = lean_nat_dec_le(v_pos_1558_, v_p_u2081_1560_);
if (v___x_1566_ == 0)
{
goto v___jp_1561_;
}
else
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_nat_sub(v_pos_1558_, v_p_u2080_1559_);
return v___x_1567_;
}
}
v___jp_1561_:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1562_ = lean_unsigned_to_nat(0u);
v___x_1563_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1564_ = l_panic___redArg(v___x_1562_, v___x_1563_);
return v___x_1564_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1568_, lean_object* v_p_u2080_1569_, lean_object* v_p_u2081_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_String_Slice_Pos_sliceOrPanic___redArg(v_pos_1568_, v_p_u2080_1569_, v_p_u2081_1570_);
lean_dec(v_p_u2081_1570_);
lean_dec(v_p_u2080_1569_);
lean_dec(v_pos_1568_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic(lean_object* v_s_1572_, lean_object* v_pos_1573_, lean_object* v_p_u2080_1574_, lean_object* v_p_u2081_1575_, lean_object* v_h_1576_){
_start:
{
uint8_t v___x_1581_; 
v___x_1581_ = lean_nat_dec_le(v_p_u2080_1574_, v_pos_1573_);
if (v___x_1581_ == 0)
{
goto v___jp_1577_;
}
else
{
uint8_t v___x_1582_; 
v___x_1582_ = lean_nat_dec_le(v_pos_1573_, v_p_u2081_1575_);
if (v___x_1582_ == 0)
{
goto v___jp_1577_;
}
else
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_nat_sub(v_pos_1573_, v_p_u2080_1574_);
return v___x_1583_;
}
}
v___jp_1577_:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1578_ = lean_unsigned_to_nat(0u);
v___x_1579_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1580_ = l_panic___redArg(v___x_1578_, v___x_1579_);
return v___x_1580_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___boxed(lean_object* v_s_1584_, lean_object* v_pos_1585_, lean_object* v_p_u2080_1586_, lean_object* v_p_u2081_1587_, lean_object* v_h_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_String_Slice_Pos_sliceOrPanic(v_s_1584_, v_pos_1585_, v_p_u2080_1586_, v_p_u2081_1587_, v_h_1588_);
lean_dec(v_p_u2081_1587_);
lean_dec(v_p_u2080_1586_);
lean_dec(v_pos_1585_);
lean_dec_ref(v_s_1584_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg(lean_object* v_pos_1590_, lean_object* v_p_u2080_1591_, lean_object* v_p_u2081_1592_){
_start:
{
uint8_t v___x_1597_; 
v___x_1597_ = lean_nat_dec_le(v_p_u2080_1591_, v_pos_1590_);
if (v___x_1597_ == 0)
{
goto v___jp_1593_;
}
else
{
uint8_t v___x_1598_; 
v___x_1598_ = lean_nat_dec_le(v_pos_1590_, v_p_u2081_1592_);
if (v___x_1598_ == 0)
{
goto v___jp_1593_;
}
else
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_nat_sub(v_pos_1590_, v_p_u2080_1591_);
return v___x_1599_;
}
}
v___jp_1593_:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1594_ = lean_unsigned_to_nat(0u);
v___x_1595_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1596_ = l_panic___redArg(v___x_1594_, v___x_1595_);
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1600_, lean_object* v_p_u2080_1601_, lean_object* v_p_u2081_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_String_Pos_sliceOrPanic___redArg(v_pos_1600_, v_p_u2080_1601_, v_p_u2081_1602_);
lean_dec(v_p_u2081_1602_);
lean_dec(v_p_u2080_1601_);
lean_dec(v_pos_1600_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic(lean_object* v_s_1604_, lean_object* v_pos_1605_, lean_object* v_p_u2080_1606_, lean_object* v_p_u2081_1607_, lean_object* v_h_1608_){
_start:
{
uint8_t v___x_1613_; 
v___x_1613_ = lean_nat_dec_le(v_p_u2080_1606_, v_pos_1605_);
if (v___x_1613_ == 0)
{
goto v___jp_1609_;
}
else
{
uint8_t v___x_1614_; 
v___x_1614_ = lean_nat_dec_le(v_pos_1605_, v_p_u2081_1607_);
if (v___x_1614_ == 0)
{
goto v___jp_1609_;
}
else
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_nat_sub(v_pos_1605_, v_p_u2080_1606_);
return v___x_1615_;
}
}
v___jp_1609_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1610_ = lean_unsigned_to_nat(0u);
v___x_1611_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1612_ = l_panic___redArg(v___x_1610_, v___x_1611_);
return v___x_1612_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___boxed(lean_object* v_s_1616_, lean_object* v_pos_1617_, lean_object* v_p_u2080_1618_, lean_object* v_p_u2081_1619_, lean_object* v_h_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_String_Pos_sliceOrPanic(v_s_1616_, v_pos_1617_, v_p_u2080_1618_, v_p_u2081_1619_, v_h_1620_);
lean_dec(v_p_u2081_1619_);
lean_dec(v_p_u2080_1618_);
lean_dec(v_pos_1617_);
lean_dec_ref(v_s_1616_);
return v_res_1621_;
}
}
static lean_object* _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1623_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_1624_ = lean_unsigned_to_nat(4u);
v___x_1625_ = lean_unsigned_to_nat(2653u);
v___x_1626_ = ((lean_object*)(l_String_Slice_Pos_ofSlice_x21___redArg___closed__0));
v___x_1627_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1628_ = l_mkPanicMessageWithDecl(v___x_1627_, v___x_1626_, v___x_1625_, v___x_1624_, v___x_1623_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1629_, lean_object* v_p_u2081_1630_, lean_object* v_pos_1631_){
_start:
{
uint8_t v___x_1632_; 
v___x_1632_ = lean_nat_dec_le(v_p_u2080_1629_, v_p_u2081_1630_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_unsigned_to_nat(0u);
v___x_1634_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1635_ = l_panic___redArg(v___x_1633_, v___x_1634_);
return v___x_1635_;
}
else
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_nat_add(v_p_u2080_1629_, v_pos_1631_);
return v___x_1636_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1637_, lean_object* v_p_u2081_1638_, lean_object* v_pos_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_String_Slice_Pos_ofSlice_x21___redArg(v_p_u2080_1637_, v_p_u2081_1638_, v_pos_1639_);
lean_dec(v_pos_1639_);
lean_dec(v_p_u2081_1638_);
lean_dec(v_p_u2080_1637_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21(lean_object* v_s_1641_, lean_object* v_p_u2080_1642_, lean_object* v_p_u2081_1643_, lean_object* v_pos_1644_){
_start:
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_nat_dec_le(v_p_u2080_1642_, v_p_u2081_1643_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = lean_unsigned_to_nat(0u);
v___x_1647_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1648_ = l_panic___redArg(v___x_1646_, v___x_1647_);
return v___x_1648_;
}
else
{
lean_object* v___x_1649_; 
v___x_1649_ = lean_nat_add(v_p_u2080_1642_, v_pos_1644_);
return v___x_1649_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___boxed(lean_object* v_s_1650_, lean_object* v_p_u2080_1651_, lean_object* v_p_u2081_1652_, lean_object* v_pos_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l_String_Slice_Pos_ofSlice_x21(v_s_1650_, v_p_u2080_1651_, v_p_u2081_1652_, v_pos_1653_);
lean_dec(v_pos_1653_);
lean_dec(v_p_u2081_1652_);
lean_dec(v_p_u2080_1651_);
lean_dec_ref(v_s_1650_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1655_, lean_object* v_p_u2081_1656_, lean_object* v_pos_1657_){
_start:
{
uint8_t v___x_1658_; 
v___x_1658_ = lean_nat_dec_le(v_p_u2080_1655_, v_p_u2081_1656_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1661_ = l_panic___redArg(v___x_1659_, v___x_1660_);
return v___x_1661_;
}
else
{
lean_object* v___x_1662_; 
v___x_1662_ = lean_nat_add(v_p_u2080_1655_, v_pos_1657_);
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1663_, lean_object* v_p_u2081_1664_, lean_object* v_pos_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_String_Pos_ofSlice_x21___redArg(v_p_u2080_1663_, v_p_u2081_1664_, v_pos_1665_);
lean_dec(v_pos_1665_);
lean_dec(v_p_u2081_1664_);
lean_dec(v_p_u2080_1663_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21(lean_object* v_s_1667_, lean_object* v_p_u2080_1668_, lean_object* v_p_u2081_1669_, lean_object* v_pos_1670_){
_start:
{
uint8_t v___x_1671_; 
v___x_1671_ = lean_nat_dec_le(v_p_u2080_1668_, v_p_u2081_1669_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1672_ = lean_unsigned_to_nat(0u);
v___x_1673_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1674_ = l_panic___redArg(v___x_1672_, v___x_1673_);
return v___x_1674_;
}
else
{
lean_object* v___x_1675_; 
v___x_1675_ = lean_nat_add(v_p_u2080_1668_, v_pos_1670_);
return v___x_1675_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___boxed(lean_object* v_s_1676_, lean_object* v_p_u2080_1677_, lean_object* v_p_u2081_1678_, lean_object* v_pos_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l_String_Pos_ofSlice_x21(v_s_1676_, v_p_u2080_1677_, v_p_u2081_1678_, v_pos_1679_);
lean_dec(v_pos_1679_);
lean_dec(v_p_u2081_1678_);
lean_dec(v_p_u2080_1677_);
lean_dec_ref(v_s_1676_);
return v_res_1680_;
}
}
static lean_object* _init_l_String_Slice_Pos_slice_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1683_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__1));
v___x_1684_ = lean_unsigned_to_nat(4u);
v___x_1685_ = lean_unsigned_to_nat(2671u);
v___x_1686_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__0));
v___x_1687_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1688_ = l_mkPanicMessageWithDecl(v___x_1687_, v___x_1686_, v___x_1685_, v___x_1684_, v___x_1683_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg(lean_object* v_pos_1689_, lean_object* v_p_u2080_1690_, lean_object* v_p_u2081_1691_){
_start:
{
uint8_t v___x_1696_; 
v___x_1696_ = lean_nat_dec_le(v_p_u2080_1690_, v_pos_1689_);
if (v___x_1696_ == 0)
{
goto v___jp_1692_;
}
else
{
uint8_t v___x_1697_; 
v___x_1697_ = lean_nat_dec_le(v_pos_1689_, v_p_u2081_1691_);
if (v___x_1697_ == 0)
{
goto v___jp_1692_;
}
else
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_nat_sub(v_pos_1689_, v_p_u2080_1690_);
return v___x_1698_;
}
}
v___jp_1692_:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1693_ = lean_unsigned_to_nat(0u);
v___x_1694_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1695_ = l_panic___redArg(v___x_1693_, v___x_1694_);
return v___x_1695_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1699_, lean_object* v_p_u2080_1700_, lean_object* v_p_u2081_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l_String_Slice_Pos_slice_x21___redArg(v_pos_1699_, v_p_u2080_1700_, v_p_u2081_1701_);
lean_dec(v_p_u2081_1701_);
lean_dec(v_p_u2080_1700_);
lean_dec(v_pos_1699_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21(lean_object* v_s_1703_, lean_object* v_pos_1704_, lean_object* v_p_u2080_1705_, lean_object* v_p_u2081_1706_){
_start:
{
uint8_t v___x_1711_; 
v___x_1711_ = lean_nat_dec_le(v_p_u2080_1705_, v_pos_1704_);
if (v___x_1711_ == 0)
{
goto v___jp_1707_;
}
else
{
uint8_t v___x_1712_; 
v___x_1712_ = lean_nat_dec_le(v_pos_1704_, v_p_u2081_1706_);
if (v___x_1712_ == 0)
{
goto v___jp_1707_;
}
else
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_nat_sub(v_pos_1704_, v_p_u2080_1705_);
return v___x_1713_;
}
}
v___jp_1707_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1708_ = lean_unsigned_to_nat(0u);
v___x_1709_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1710_ = l_panic___redArg(v___x_1708_, v___x_1709_);
return v___x_1710_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___boxed(lean_object* v_s_1714_, lean_object* v_pos_1715_, lean_object* v_p_u2080_1716_, lean_object* v_p_u2081_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_String_Slice_Pos_slice_x21(v_s_1714_, v_pos_1715_, v_p_u2080_1716_, v_p_u2081_1717_);
lean_dec(v_p_u2081_1717_);
lean_dec(v_p_u2080_1716_);
lean_dec(v_pos_1715_);
lean_dec_ref(v_s_1714_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg(lean_object* v_pos_1719_, lean_object* v_p_u2080_1720_, lean_object* v_p_u2081_1721_){
_start:
{
uint8_t v___x_1726_; 
v___x_1726_ = lean_nat_dec_le(v_p_u2080_1720_, v_pos_1719_);
if (v___x_1726_ == 0)
{
goto v___jp_1722_;
}
else
{
uint8_t v___x_1727_; 
v___x_1727_ = lean_nat_dec_le(v_pos_1719_, v_p_u2081_1721_);
if (v___x_1727_ == 0)
{
goto v___jp_1722_;
}
else
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_nat_sub(v_pos_1719_, v_p_u2080_1720_);
return v___x_1728_;
}
}
v___jp_1722_:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1723_ = lean_unsigned_to_nat(0u);
v___x_1724_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1725_ = l_panic___redArg(v___x_1723_, v___x_1724_);
return v___x_1725_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1729_, lean_object* v_p_u2080_1730_, lean_object* v_p_u2081_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l_String_Pos_slice_x21___redArg(v_pos_1729_, v_p_u2080_1730_, v_p_u2081_1731_);
lean_dec(v_p_u2081_1731_);
lean_dec(v_p_u2080_1730_);
lean_dec(v_pos_1729_);
return v_res_1732_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21(lean_object* v_s_1733_, lean_object* v_pos_1734_, lean_object* v_p_u2080_1735_, lean_object* v_p_u2081_1736_){
_start:
{
uint8_t v___x_1741_; 
v___x_1741_ = lean_nat_dec_le(v_p_u2080_1735_, v_pos_1734_);
if (v___x_1741_ == 0)
{
goto v___jp_1737_;
}
else
{
uint8_t v___x_1742_; 
v___x_1742_ = lean_nat_dec_le(v_pos_1734_, v_p_u2081_1736_);
if (v___x_1742_ == 0)
{
goto v___jp_1737_;
}
else
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_nat_sub(v_pos_1734_, v_p_u2080_1735_);
return v___x_1743_;
}
}
v___jp_1737_:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1740_ = l_panic___redArg(v___x_1738_, v___x_1739_);
return v___x_1740_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___boxed(lean_object* v_s_1744_, lean_object* v_pos_1745_, lean_object* v_p_u2080_1746_, lean_object* v_p_u2081_1747_){
_start:
{
lean_object* v_res_1748_; 
v_res_1748_ = l_String_Pos_slice_x21(v_s_1744_, v_pos_1745_, v_p_u2080_1746_, v_p_u2081_1747_);
lean_dec(v_p_u2081_1747_);
lean_dec(v_p_u2080_1746_);
lean_dec(v_pos_1745_);
lean_dec_ref(v_s_1744_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract(lean_object* v_s_1749_, lean_object* v_p_u2080_1750_, lean_object* v_p_u2081_1751_){
_start:
{
lean_object* v_str_1752_; lean_object* v_startInclusive_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v_str_1752_ = lean_ctor_get(v_s_1749_, 0);
v_startInclusive_1753_ = lean_ctor_get(v_s_1749_, 1);
v___x_1754_ = lean_nat_add(v_startInclusive_1753_, v_p_u2080_1750_);
v___x_1755_ = lean_nat_add(v_startInclusive_1753_, v_p_u2081_1751_);
v___x_1756_ = lean_string_utf8_extract_fast(v_str_1752_, v___x_1754_, v___x_1755_);
lean_dec(v___x_1755_);
lean_dec(v___x_1754_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract___boxed(lean_object* v_s_1757_, lean_object* v_p_u2080_1758_, lean_object* v_p_u2081_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_String_Slice_extract(v_s_1757_, v_p_u2080_1758_, v_p_u2081_1759_);
lean_dec(v_p_u2081_1759_);
lean_dec(v_p_u2080_1758_);
lean_dec_ref(v_s_1757_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn(lean_object* v_s_1761_, lean_object* v_p_1762_, lean_object* v_n_1763_){
_start:
{
lean_object* v_zero_1764_; uint8_t v_isZero_1765_; 
v_zero_1764_ = lean_unsigned_to_nat(0u);
v_isZero_1765_ = lean_nat_dec_eq(v_n_1763_, v_zero_1764_);
if (v_isZero_1765_ == 1)
{
lean_dec(v_n_1763_);
return v_p_1762_;
}
else
{
lean_object* v_str_1766_; lean_object* v_startInclusive_1767_; lean_object* v_endExclusive_1768_; lean_object* v___x_1769_; uint8_t v_decide_1770_; 
v_str_1766_ = lean_ctor_get(v_s_1761_, 0);
v_startInclusive_1767_ = lean_ctor_get(v_s_1761_, 1);
v_endExclusive_1768_ = lean_ctor_get(v_s_1761_, 2);
v___x_1769_ = lean_nat_sub(v_endExclusive_1768_, v_startInclusive_1767_);
v_decide_1770_ = lean_nat_dec_eq(v_p_1762_, v___x_1769_);
lean_dec(v___x_1769_);
if (v_decide_1770_ == 0)
{
lean_object* v_one_1771_; lean_object* v_n_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v_one_1771_ = lean_unsigned_to_nat(1u);
v_n_1772_ = lean_nat_sub(v_n_1763_, v_one_1771_);
lean_dec(v_n_1763_);
v___x_1773_ = lean_nat_add(v_startInclusive_1767_, v_p_1762_);
lean_dec(v_p_1762_);
v___x_1774_ = lean_string_utf8_next_fast(v_str_1766_, v___x_1773_);
lean_dec(v___x_1773_);
v___x_1775_ = lean_nat_sub(v___x_1774_, v_startInclusive_1767_);
v_p_1762_ = v___x_1775_;
v_n_1763_ = v_n_1772_;
goto _start;
}
else
{
lean_dec(v_n_1763_);
return v_p_1762_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn___boxed(lean_object* v_s_1777_, lean_object* v_p_1778_, lean_object* v_n_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_String_Slice_Pos_nextn(v_s_1777_, v_p_1778_, v_n_1779_);
lean_dec_ref(v_s_1777_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_nextn(lean_object* v_s_1781_, lean_object* v_p_1782_, lean_object* v_n_1783_){
_start:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1784_ = lean_unsigned_to_nat(0u);
v___x_1785_ = lean_string_utf8_byte_size(v_s_1781_);
v___x_1786_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1786_, 0, v_s_1781_);
lean_ctor_set(v___x_1786_, 1, v___x_1784_);
lean_ctor_set(v___x_1786_, 2, v___x_1785_);
v___x_1787_ = l_String_Slice_Pos_nextn(v___x_1786_, v_p_1782_, v_n_1783_);
lean_dec_ref_known(v___x_1786_, 3);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next___boxed(lean_object* v_s_1790_, lean_object* v_p_1791_){
_start:
{
lean_object* v_res_1792_; 
v_res_1792_ = lean_string_utf8_next(v_s_1790_, v_p_1791_);
lean_dec(v_p_1791_);
lean_dec_ref(v_s_1790_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_String_next___boxed(lean_object* v_s_1795_, lean_object* v_p_1796_){
_start:
{
lean_object* v_res_1797_; 
v_res_1797_ = lean_string_utf8_next(v_s_1795_, v_p_1796_);
lean_dec(v_p_1796_);
lean_dec_ref(v_s_1795_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux(lean_object* v_x_1798_, lean_object* v_x_1799_, lean_object* v_x_1800_){
_start:
{
if (!lean_is_scalar(v_x_1798_))
{
lean_object* v_head_1803_; lean_object* v_tail_1804_; lean_object* v___y_1806_; uint32_t v___x_1810_; uint32_t v___x_1811_; uint8_t v___x_1812_; 
v_head_1803_ = lean_ctor_get(v_x_1798_, 0);
v_tail_1804_ = lean_ctor_get(v_x_1798_, 1);
v___x_1810_ = 127;
v___x_1811_ = lean_unbox_uint32(v_head_1803_);
v___x_1812_ = lean_uint32_dec_le(v___x_1811_, v___x_1810_);
if (v___x_1812_ == 0)
{
uint32_t v___x_1813_; uint32_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1813_ = 2047;
v___x_1814_ = lean_unbox_uint32(v_head_1803_);
v___x_1815_ = lean_uint32_dec_le(v___x_1814_, v___x_1813_);
if (v___x_1815_ == 0)
{
uint32_t v___x_1816_; uint32_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1816_ = 65535;
v___x_1817_ = lean_unbox_uint32(v_head_1803_);
v___x_1818_ = lean_uint32_dec_le(v___x_1817_, v___x_1816_);
if (v___x_1818_ == 0)
{
lean_object* v___x_1819_; 
v___x_1819_ = lean_unsigned_to_nat(4u);
v___y_1806_ = v___x_1819_;
goto v___jp_1805_;
}
else
{
lean_object* v___x_1820_; 
v___x_1820_ = lean_unsigned_to_nat(3u);
v___y_1806_ = v___x_1820_;
goto v___jp_1805_;
}
}
else
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_unsigned_to_nat(2u);
v___y_1806_ = v___x_1821_;
goto v___jp_1805_;
}
}
else
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_unsigned_to_nat(1u);
v___y_1806_ = v___x_1822_;
goto v___jp_1805_;
}
v___jp_1805_:
{
lean_object* v___x_1807_; uint8_t v___x_1808_; 
v___x_1807_ = lean_nat_add(v_x_1799_, v___y_1806_);
v___x_1808_ = lean_nat_dec_le(v_x_1800_, v___x_1807_);
if (v___x_1808_ == 0)
{
lean_dec(v_x_1799_);
v_x_1798_ = v_tail_1804_;
v_x_1799_ = v___x_1807_;
goto _start;
}
else
{
lean_dec(v___x_1807_);
return v_x_1799_;
}
}
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
lean_dec(v_x_1799_);
v___x_1801_ = lean_unsigned_to_nat(1u);
v___x_1802_ = lean_nat_sub(v_x_1800_, v___x_1801_);
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux___boxed(lean_object* v_x_1823_, lean_object* v_x_1824_, lean_object* v_x_1825_){
_start:
{
lean_object* v_res_1826_; 
v_res_1826_ = l_String_Pos_Raw_utf8PrevAux(v_x_1823_, v_x_1824_, v_x_1825_);
lean_dec(v_x_1825_);
lean_dec(v_x_1823_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux(lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_){
_start:
{
lean_object* v___x_1830_; 
v___x_1830_ = l_String_Pos_Raw_utf8PrevAux(v_a_1827_, v_a_1828_, v_a_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux___boxed(lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_String_utf8PrevAux(v_a_1831_, v_a_1832_, v_a_1833_);
lean_dec(v_a_1833_);
lean_dec(v_a_1831_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1837_, lean_object* v_a_00___x40___internal___hyg_1838_){
_start:
{
lean_object* v_res_1839_; 
v_res_1839_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1837_, v_a_00___x40___internal___hyg_1838_);
lean_dec(v_a_00___x40___internal___hyg_1838_);
lean_dec_ref(v_a_00___x40___internal___hyg_1837_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l_String_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1842_, lean_object* v_a_00___x40___internal___hyg_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1842_, v_a_00___x40___internal___hyg_1843_);
lean_dec(v_a_00___x40___internal___hyg_1843_);
lean_dec_ref(v_a_00___x40___internal___hyg_1842_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1847_, lean_object* v_a_00___x40___internal___hyg_1848_){
_start:
{
uint8_t v_res_1849_; lean_object* v_r_1850_; 
v_res_1849_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1847_, v_a_00___x40___internal___hyg_1848_);
lean_dec(v_a_00___x40___internal___hyg_1848_);
lean_dec_ref(v_a_00___x40___internal___hyg_1847_);
v_r_1850_ = lean_box(v_res_1849_);
return v_r_1850_;
}
}
LEAN_EXPORT lean_object* l_String_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1853_, lean_object* v_a_00___x40___internal___hyg_1854_){
_start:
{
uint8_t v_res_1855_; lean_object* v_r_1856_; 
v_res_1855_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1853_, v_a_00___x40___internal___hyg_1854_);
lean_dec(v_a_00___x40___internal___hyg_1854_);
lean_dec_ref(v_a_00___x40___internal___hyg_1853_);
v_r_1856_ = lean_box(v_res_1855_);
return v_r_1856_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x27___boxed(lean_object* v_s_1860_, lean_object* v_p_1861_, lean_object* v_h_1862_){
_start:
{
uint32_t v_res_1863_; lean_object* v_r_1864_; 
v_res_1863_ = lean_string_utf8_get_fast(v_s_1860_, v_p_1861_);
lean_dec(v_p_1861_);
lean_dec_ref(v_s_1860_);
v_r_1864_ = lean_box_uint32(v_res_1863_);
return v_r_1864_;
}
}
LEAN_EXPORT lean_object* l_String_get_x27___boxed(lean_object* v_s_1868_, lean_object* v_p_1869_, lean_object* v_h_1870_){
_start:
{
uint32_t v_res_1871_; lean_object* v_r_1872_; 
v_res_1871_ = lean_string_utf8_get_fast(v_s_1868_, v_p_1869_);
lean_dec(v_p_1869_);
lean_dec_ref(v_s_1868_);
v_r_1872_ = lean_box_uint32(v_res_1871_);
return v_r_1872_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next_x27___boxed(lean_object* v_s_1876_, lean_object* v_p_1877_, lean_object* v_h_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = lean_string_utf8_next_fast(v_s_1876_, v_p_1877_);
lean_dec(v_p_1877_);
lean_dec_ref(v_s_1876_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l_String_next_x27___boxed(lean_object* v_s_1883_, lean_object* v_p_1884_, lean_object* v_h_1885_){
_start:
{
lean_object* v_res_1886_; 
v_res_1886_ = lean_string_utf8_next_fast(v_s_1883_, v_p_1884_);
lean_dec(v_p_1884_);
lean_dec_ref(v_s_1883_);
return v_res_1886_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop(lean_object* v_a_1887_, lean_object* v_b_1888_, lean_object* v_stopPos_1889_, lean_object* v_i_1890_){
_start:
{
uint8_t v___x_1891_; 
v___x_1891_ = lean_nat_dec_lt(v_i_1890_, v_stopPos_1889_);
if (v___x_1891_ == 0)
{
return v_i_1890_;
}
else
{
uint32_t v___x_1892_; uint32_t v___x_1893_; uint8_t v___x_1894_; 
v___x_1892_ = lean_string_utf8_get(v_a_1887_, v_i_1890_);
v___x_1893_ = lean_string_utf8_get(v_b_1888_, v_i_1890_);
v___x_1894_ = lean_uint32_dec_eq(v___x_1892_, v___x_1893_);
if (v___x_1894_ == 0)
{
return v_i_1890_;
}
else
{
lean_object* v___x_1895_; 
v___x_1895_ = lean_string_utf8_next(v_a_1887_, v_i_1890_);
lean_dec(v_i_1890_);
v_i_1890_ = v___x_1895_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop___boxed(lean_object* v_a_1897_, lean_object* v_b_1898_, lean_object* v_stopPos_1899_, lean_object* v_i_1900_){
_start:
{
lean_object* v_res_1901_; 
v_res_1901_ = l_String_firstDiffPos_loop(v_a_1897_, v_b_1898_, v_stopPos_1899_, v_i_1900_);
lean_dec(v_stopPos_1899_);
lean_dec_ref(v_b_1898_);
lean_dec_ref(v_a_1897_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos(lean_object* v_a_1902_, lean_object* v_b_1903_){
_start:
{
lean_object* v___y_1905_; lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1908_ = lean_string_utf8_byte_size(v_a_1902_);
v___x_1909_ = lean_string_utf8_byte_size(v_b_1903_);
v___x_1910_ = lean_nat_dec_le(v___x_1908_, v___x_1909_);
if (v___x_1910_ == 0)
{
v___y_1905_ = v___x_1909_;
goto v___jp_1904_;
}
else
{
v___y_1905_ = v___x_1908_;
goto v___jp_1904_;
}
v___jp_1904_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = lean_unsigned_to_nat(0u);
v___x_1907_ = l_String_firstDiffPos_loop(v_a_1902_, v_b_1903_, v___y_1905_, v___x_1906_);
lean_dec(v___y_1905_);
return v___x_1907_;
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos___boxed(lean_object* v_a_1911_, lean_object* v_b_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l_String_firstDiffPos(v_a_1911_, v_b_1912_);
lean_dec_ref(v_b_1912_);
lean_dec_ref(v_a_1911_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082(lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
if (!lean_is_scalar(v_a_1914_))
{
lean_object* v_head_1917_; lean_object* v_tail_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1944_; 
v_head_1917_ = lean_ctor_get(v_a_1914_, 0);
v_tail_1918_ = lean_ctor_get(v_a_1914_, 1);
v_isSharedCheck_1944_ = !lean_is_exclusive(v_a_1914_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1920_ = v_a_1914_;
v_isShared_1921_ = v_isSharedCheck_1944_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_tail_1918_);
lean_inc(v_head_1917_);
lean_dec(v_a_1914_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1944_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v___y_1923_; uint8_t v_decide_1929_; 
v_decide_1929_ = lean_nat_dec_eq(v_a_1915_, v_a_1916_);
if (v_decide_1929_ == 0)
{
uint32_t v___x_1930_; uint32_t v___x_1931_; uint8_t v___x_1932_; 
v___x_1930_ = 127;
v___x_1931_ = lean_unbox_uint32(v_head_1917_);
v___x_1932_ = lean_uint32_dec_le(v___x_1931_, v___x_1930_);
if (v___x_1932_ == 0)
{
uint32_t v___x_1933_; uint32_t v___x_1934_; uint8_t v___x_1935_; 
v___x_1933_ = 2047;
v___x_1934_ = lean_unbox_uint32(v_head_1917_);
v___x_1935_ = lean_uint32_dec_le(v___x_1934_, v___x_1933_);
if (v___x_1935_ == 0)
{
uint32_t v___x_1936_; uint32_t v___x_1937_; uint8_t v___x_1938_; 
v___x_1936_ = 65535;
v___x_1937_ = lean_unbox_uint32(v_head_1917_);
v___x_1938_ = lean_uint32_dec_le(v___x_1937_, v___x_1936_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_unsigned_to_nat(4u);
v___y_1923_ = v___x_1939_;
goto v___jp_1922_;
}
else
{
lean_object* v___x_1940_; 
v___x_1940_ = lean_unsigned_to_nat(3u);
v___y_1923_ = v___x_1940_;
goto v___jp_1922_;
}
}
else
{
lean_object* v___x_1941_; 
v___x_1941_ = lean_unsigned_to_nat(2u);
v___y_1923_ = v___x_1941_;
goto v___jp_1922_;
}
}
else
{
lean_object* v___x_1942_; 
v___x_1942_ = lean_unsigned_to_nat(1u);
v___y_1923_ = v___x_1942_;
goto v___jp_1922_;
}
}
else
{
lean_object* v___x_1943_; 
lean_del_object(v___x_1920_);
lean_dec(v_tail_1918_);
lean_dec(v_head_1917_);
v___x_1943_ = lean_box(0);
return v___x_1943_;
}
v___jp_1922_:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1924_ = lean_nat_add(v_a_1915_, v___y_1923_);
v___x_1925_ = l_String_Pos_Raw_extract_go_u2082(v_tail_1918_, v___x_1924_, v_a_1916_);
lean_dec(v___x_1924_);
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 1, v___x_1925_);
v___x_1927_ = v___x_1920_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v_head_1917_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
}
else
{
return v_a_1914_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082___boxed(lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_String_Pos_Raw_extract_go_u2082(v_a_1945_, v_a_1946_, v_a_1947_);
lean_dec(v_a_1947_);
lean_dec(v_a_1946_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081(lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_){
_start:
{
if (!lean_is_scalar(v_a_1949_))
{
lean_object* v_head_1953_; lean_object* v_tail_1954_; lean_object* v___y_1956_; uint8_t v_decide_1959_; 
v_head_1953_ = lean_ctor_get(v_a_1949_, 0);
v_tail_1954_ = lean_ctor_get(v_a_1949_, 1);
v_decide_1959_ = lean_nat_dec_eq(v_a_1950_, v_a_1951_);
if (v_decide_1959_ == 0)
{
uint32_t v___x_1960_; uint32_t v___x_1961_; uint8_t v___x_1962_; 
lean_inc(v_tail_1954_);
lean_inc(v_head_1953_);
lean_dec_ref_known(v_a_1949_, 2);
v___x_1960_ = 127;
v___x_1961_ = lean_unbox_uint32(v_head_1953_);
v___x_1962_ = lean_uint32_dec_le(v___x_1961_, v___x_1960_);
if (v___x_1962_ == 0)
{
uint32_t v___x_1963_; uint32_t v___x_1964_; uint8_t v___x_1965_; 
v___x_1963_ = 2047;
v___x_1964_ = lean_unbox_uint32(v_head_1953_);
v___x_1965_ = lean_uint32_dec_le(v___x_1964_, v___x_1963_);
if (v___x_1965_ == 0)
{
uint32_t v___x_1966_; uint32_t v___x_1967_; uint8_t v___x_1968_; 
v___x_1966_ = 65535;
v___x_1967_ = lean_unbox_uint32(v_head_1953_);
lean_dec(v_head_1953_);
v___x_1968_ = lean_uint32_dec_le(v___x_1967_, v___x_1966_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; 
v___x_1969_ = lean_unsigned_to_nat(4u);
v___y_1956_ = v___x_1969_;
goto v___jp_1955_;
}
else
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_unsigned_to_nat(3u);
v___y_1956_ = v___x_1970_;
goto v___jp_1955_;
}
}
else
{
lean_object* v___x_1971_; 
lean_dec(v_head_1953_);
v___x_1971_ = lean_unsigned_to_nat(2u);
v___y_1956_ = v___x_1971_;
goto v___jp_1955_;
}
}
else
{
lean_object* v___x_1972_; 
lean_dec(v_head_1953_);
v___x_1972_ = lean_unsigned_to_nat(1u);
v___y_1956_ = v___x_1972_;
goto v___jp_1955_;
}
}
else
{
lean_object* v___x_1973_; 
v___x_1973_ = l_String_Pos_Raw_extract_go_u2082(v_a_1949_, v_a_1950_, v_a_1952_);
lean_dec(v_a_1950_);
return v___x_1973_;
}
v___jp_1955_:
{
lean_object* v___x_1957_; 
v___x_1957_ = lean_nat_add(v_a_1950_, v___y_1956_);
lean_dec(v_a_1950_);
v_a_1949_ = v_tail_1954_;
v_a_1950_ = v___x_1957_;
goto _start;
}
}
else
{
lean_dec(v_a_1950_);
return v_a_1949_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081___boxed(lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v_res_1978_; 
v_res_1978_ = l_String_Pos_Raw_extract_go_u2081(v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_);
lean_dec(v_a_1977_);
lean_dec(v_a_1976_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract___boxed(lean_object* v_a_00___x40___internal___hyg_1982_, lean_object* v_a_00___x40___internal___hyg_1983_, lean_object* v_a_00___x40___internal___hyg_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = lean_string_utf8_extract(v_a_00___x40___internal___hyg_1982_, v_a_00___x40___internal___hyg_1983_, v_a_00___x40___internal___hyg_1984_);
lean_dec(v_a_00___x40___internal___hyg_1984_);
lean_dec(v_a_00___x40___internal___hyg_1983_);
lean_dec_ref(v_a_00___x40___internal___hyg_1982_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object* v_s_1986_, lean_object* v_pos_1987_, lean_object* v_i_1988_, lean_object* v_offset_1989_){
_start:
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_nat_dec_le(v_pos_1987_, v_i_1988_);
if (v___x_1990_ == 0)
{
uint8_t v___x_1991_; 
v___x_1991_ = lean_string_utf8_at_end(v_s_1986_, v_i_1988_);
if (v___x_1991_ == 0)
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1992_ = lean_string_utf8_next(v_s_1986_, v_i_1988_);
lean_dec(v_i_1988_);
v___x_1993_ = lean_unsigned_to_nat(1u);
v___x_1994_ = lean_nat_add(v_offset_1989_, v___x_1993_);
lean_dec(v_offset_1989_);
v_i_1988_ = v___x_1992_;
v_offset_1989_ = v___x_1994_;
goto _start;
}
else
{
lean_dec(v_i_1988_);
return v_offset_1989_;
}
}
else
{
lean_dec(v_i_1988_);
return v_offset_1989_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux___boxed(lean_object* v_s_1996_, lean_object* v_pos_1997_, lean_object* v_i_1998_, lean_object* v_offset_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l_String_Pos_Raw_offsetOfPosAux(v_s_1996_, v_pos_1997_, v_i_1998_, v_offset_1999_);
lean_dec(v_pos_1997_);
lean_dec_ref(v_s_1996_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos(lean_object* v_s_2001_, lean_object* v_pos_2002_){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2001_, v_pos_2002_, v___x_2003_, v___x_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos___boxed(lean_object* v_s_2005_, lean_object* v_pos_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l_String_Pos_Raw_offsetOfPos(v_s_2005_, v_pos_2006_);
lean_dec(v_pos_2006_);
lean_dec_ref(v_s_2005_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos(lean_object* v_s_2008_, lean_object* v_pos_2009_){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = lean_unsigned_to_nat(0u);
v___x_2011_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2008_, v_pos_2009_, v___x_2010_, v___x_2010_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos___boxed(lean_object* v_s_2012_, lean_object* v_pos_2013_){
_start:
{
lean_object* v_res_2014_; 
v_res_2014_ = l_String_offsetOfPos(v_s_2012_, v_pos_2013_);
lean_dec(v_pos_2013_);
lean_dec_ref(v_s_2012_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* lean_string_offsetofpos(lean_object* v_s_2015_, lean_object* v_pos_2016_){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = lean_unsigned_to_nat(0u);
v___x_2018_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2015_, v_pos_2016_, v___x_2017_, v___x_2017_);
lean_dec(v_pos_2016_);
lean_dec_ref(v_s_2015_);
return v___x_2018_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(lean_object* v_s1_2019_, lean_object* v_s2_2020_, lean_object* v_off1_2021_, lean_object* v_off2_2022_, lean_object* v_stop1_2023_){
_start:
{
lean_object* v___y_2025_; lean_object* v___y_2026_; uint8_t v___x_2029_; 
v___x_2029_ = lean_nat_dec_lt(v_off1_2021_, v_stop1_2023_);
if (v___x_2029_ == 0)
{
uint8_t v___x_2030_; 
lean_dec(v_off2_2022_);
lean_dec(v_off1_2021_);
v___x_2030_ = 1;
return v___x_2030_;
}
else
{
uint32_t v_c_u2081_2031_; uint32_t v_c_u2082_2032_; lean_object* v___y_2034_; uint8_t v___x_2046_; 
v_c_u2081_2031_ = lean_string_utf8_get(v_s1_2019_, v_off1_2021_);
v_c_u2082_2032_ = lean_string_utf8_get(v_s2_2020_, v_off2_2022_);
v___x_2046_ = lean_uint32_dec_eq(v_c_u2081_2031_, v_c_u2082_2032_);
if (v___x_2046_ == 0)
{
lean_dec(v_off2_2022_);
lean_dec(v_off1_2021_);
return v___x_2046_;
}
else
{
uint32_t v___x_2047_; uint8_t v___x_2048_; 
v___x_2047_ = 127;
v___x_2048_ = lean_uint32_dec_le(v_c_u2081_2031_, v___x_2047_);
if (v___x_2048_ == 0)
{
uint32_t v___x_2049_; uint8_t v___x_2050_; 
v___x_2049_ = 2047;
v___x_2050_ = lean_uint32_dec_le(v_c_u2081_2031_, v___x_2049_);
if (v___x_2050_ == 0)
{
uint32_t v___x_2051_; uint8_t v___x_2052_; 
v___x_2051_ = 65535;
v___x_2052_ = lean_uint32_dec_le(v_c_u2081_2031_, v___x_2051_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2053_; 
v___x_2053_ = lean_unsigned_to_nat(4u);
v___y_2034_ = v___x_2053_;
goto v___jp_2033_;
}
else
{
lean_object* v___x_2054_; 
v___x_2054_ = lean_unsigned_to_nat(3u);
v___y_2034_ = v___x_2054_;
goto v___jp_2033_;
}
}
else
{
lean_object* v___x_2055_; 
v___x_2055_ = lean_unsigned_to_nat(2u);
v___y_2034_ = v___x_2055_;
goto v___jp_2033_;
}
}
else
{
lean_object* v___x_2056_; 
v___x_2056_ = lean_unsigned_to_nat(1u);
v___y_2034_ = v___x_2056_;
goto v___jp_2033_;
}
}
v___jp_2033_:
{
lean_object* v___x_2035_; uint32_t v___x_2036_; uint8_t v___x_2037_; 
v___x_2035_ = lean_nat_add(v_off1_2021_, v___y_2034_);
lean_dec(v_off1_2021_);
v___x_2036_ = 127;
v___x_2037_ = lean_uint32_dec_le(v_c_u2082_2032_, v___x_2036_);
if (v___x_2037_ == 0)
{
uint32_t v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = 2047;
v___x_2039_ = lean_uint32_dec_le(v_c_u2082_2032_, v___x_2038_);
if (v___x_2039_ == 0)
{
uint32_t v___x_2040_; uint8_t v___x_2041_; 
v___x_2040_ = 65535;
v___x_2041_ = lean_uint32_dec_le(v_c_u2082_2032_, v___x_2040_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; 
v___x_2042_ = lean_unsigned_to_nat(4u);
v___y_2025_ = v___x_2035_;
v___y_2026_ = v___x_2042_;
goto v___jp_2024_;
}
else
{
lean_object* v___x_2043_; 
v___x_2043_ = lean_unsigned_to_nat(3u);
v___y_2025_ = v___x_2035_;
v___y_2026_ = v___x_2043_;
goto v___jp_2024_;
}
}
else
{
lean_object* v___x_2044_; 
v___x_2044_ = lean_unsigned_to_nat(2u);
v___y_2025_ = v___x_2035_;
v___y_2026_ = v___x_2044_;
goto v___jp_2024_;
}
}
else
{
lean_object* v___x_2045_; 
v___x_2045_ = lean_unsigned_to_nat(1u);
v___y_2025_ = v___x_2035_;
v___y_2026_ = v___x_2045_;
goto v___jp_2024_;
}
}
}
v___jp_2024_:
{
lean_object* v___x_2027_; 
v___x_2027_ = lean_nat_add(v_off2_2022_, v___y_2026_);
lean_dec(v_off2_2022_);
v_off1_2021_ = v___y_2025_;
v_off2_2022_ = v___x_2027_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop___boxed(lean_object* v_s1_2057_, lean_object* v_s2_2058_, lean_object* v_off1_2059_, lean_object* v_off2_2060_, lean_object* v_stop1_2061_){
_start:
{
uint8_t v_res_2062_; lean_object* v_r_2063_; 
v_res_2062_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2057_, v_s2_2058_, v_off1_2059_, v_off2_2060_, v_stop1_2061_);
lean_dec(v_stop1_2061_);
lean_dec_ref(v_s2_2058_);
lean_dec_ref(v_s1_2057_);
v_r_2063_ = lean_box(v_res_2062_);
return v_r_2063_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_substrEq(lean_object* v_s1_2064_, lean_object* v_pos1_2065_, lean_object* v_s2_2066_, lean_object* v_pos2_2067_, lean_object* v_sz_2068_){
_start:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; uint8_t v___x_2071_; 
v___x_2069_ = lean_nat_add(v_pos1_2065_, v_sz_2068_);
v___x_2070_ = lean_string_utf8_byte_size(v_s1_2064_);
v___x_2071_ = lean_nat_dec_le(v___x_2069_, v___x_2070_);
if (v___x_2071_ == 0)
{
lean_dec(v___x_2069_);
lean_dec(v_pos2_2067_);
lean_dec(v_pos1_2065_);
return v___x_2071_;
}
else
{
lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; 
v___x_2072_ = lean_nat_add(v_pos2_2067_, v_sz_2068_);
v___x_2073_ = lean_string_utf8_byte_size(v_s2_2066_);
v___x_2074_ = lean_nat_dec_le(v___x_2072_, v___x_2073_);
lean_dec(v___x_2072_);
if (v___x_2074_ == 0)
{
lean_dec(v___x_2069_);
lean_dec(v_pos2_2067_);
lean_dec(v_pos1_2065_);
return v___x_2074_;
}
else
{
uint8_t v___x_2075_; 
v___x_2075_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2064_, v_s2_2066_, v_pos1_2065_, v_pos2_2067_, v___x_2069_);
lean_dec(v___x_2069_);
return v___x_2075_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_substrEq___boxed(lean_object* v_s1_2076_, lean_object* v_pos1_2077_, lean_object* v_s2_2078_, lean_object* v_pos2_2079_, lean_object* v_sz_2080_){
_start:
{
uint8_t v_res_2081_; lean_object* v_r_2082_; 
v_res_2081_ = l_String_Pos_Raw_substrEq(v_s1_2076_, v_pos1_2077_, v_s2_2078_, v_pos2_2079_, v_sz_2080_);
lean_dec(v_sz_2080_);
lean_dec_ref(v_s2_2078_);
lean_dec_ref(v_s1_2076_);
v_r_2082_ = lean_box(v_res_2081_);
return v_r_2082_;
}
}
LEAN_EXPORT uint8_t l_String_substrEq(lean_object* v_s1_2083_, lean_object* v_pos1_2084_, lean_object* v_s2_2085_, lean_object* v_pos2_2086_, lean_object* v_sz_2087_){
_start:
{
uint8_t v___x_2088_; 
v___x_2088_ = l_String_Pos_Raw_substrEq(v_s1_2083_, v_pos1_2084_, v_s2_2085_, v_pos2_2086_, v_sz_2087_);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l_String_substrEq___boxed(lean_object* v_s1_2089_, lean_object* v_pos1_2090_, lean_object* v_s2_2091_, lean_object* v_pos2_2092_, lean_object* v_sz_2093_){
_start:
{
uint8_t v_res_2094_; lean_object* v_r_2095_; 
v_res_2094_ = l_String_substrEq(v_s1_2089_, v_pos1_2090_, v_s2_2091_, v_pos2_2092_, v_sz_2093_);
lean_dec(v_sz_2093_);
lean_dec_ref(v_s2_2091_);
lean_dec_ref(v_s1_2089_);
v_r_2095_ = lean_box(v_res_2094_);
return v_r_2095_;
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
