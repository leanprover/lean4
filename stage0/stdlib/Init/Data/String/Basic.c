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
lean_object* v_str_382_; lean_object* v_startInclusive_383_; lean_object* v_endExclusive_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_str_382_ = lean_ctor_get(v_s_380_, 0);
v_startInclusive_383_ = lean_ctor_get(v_s_380_, 1);
v_endExclusive_384_ = lean_ctor_get(v_s_380_, 2);
v___x_385_ = lean_nat_sub(v_endExclusive_384_, v_startInclusive_383_);
v___x_386_ = lean_unsigned_to_nat(1u);
v___x_387_ = lean_nat_add(v_p_381_, v___x_386_);
v___x_388_ = lean_nat_dec_le(v___x_387_, v___x_385_);
lean_dec(v___x_387_);
if (v___x_388_ == 0)
{
uint8_t v_decide_389_; 
v_decide_389_ = lean_nat_dec_eq(v_p_381_, v___x_385_);
lean_dec(v___x_385_);
return v_decide_389_;
}
else
{
lean_object* v___x_390_; uint8_t v___x_391_; uint8_t v___x_392_; uint8_t v___x_393_; uint8_t v___x_394_; uint8_t v___x_395_; 
lean_dec(v___x_385_);
v___x_390_ = lean_nat_add(v_startInclusive_383_, v_p_381_);
v___x_391_ = lean_string_get_byte_fast(v_str_382_, v___x_390_);
v___x_392_ = 128;
v___x_393_ = lean_uint8_land(v___x_391_, v___x_392_);
v___x_394_ = 0;
v___x_395_ = lean_uint8_dec_eq(v___x_393_, v___x_394_);
if (v___x_395_ == 0)
{
uint8_t v___x_396_; uint8_t v___x_397_; uint8_t v___x_398_; uint8_t v___x_399_; 
v___x_396_ = 224;
v___x_397_ = lean_uint8_land(v___x_391_, v___x_396_);
v___x_398_ = 192;
v___x_399_ = lean_uint8_dec_eq(v___x_397_, v___x_398_);
if (v___x_399_ == 0)
{
uint8_t v___x_400_; uint8_t v___x_401_; uint8_t v___x_402_; 
v___x_400_ = 240;
v___x_401_ = lean_uint8_land(v___x_391_, v___x_400_);
v___x_402_ = lean_uint8_dec_eq(v___x_401_, v___x_396_);
if (v___x_402_ == 0)
{
uint8_t v___x_403_; uint8_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = 248;
v___x_404_ = lean_uint8_land(v___x_391_, v___x_403_);
v___x_405_ = lean_uint8_dec_eq(v___x_404_, v___x_400_);
return v___x_405_;
}
else
{
return v___x_402_;
}
}
else
{
return v___x_399_;
}
}
else
{
return v___x_395_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_isValidForSlice___boxed(lean_object* v_s_406_, lean_object* v_p_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l_String_Pos_Raw_isValidForSlice(v_s_406_, v_p_407_);
lean_dec(v_p_407_);
lean_dec_ref(v_s_406_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsValidForSlice(lean_object* v_s_410_, lean_object* v_p_411_){
_start:
{
uint8_t v___x_412_; 
v___x_412_ = l_String_Pos_Raw_isValidForSlice(v_s_410_, v_p_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsValidForSlice___boxed(lean_object* v_s_413_, lean_object* v_p_414_){
_start:
{
uint8_t v_res_415_; lean_object* v_r_416_; 
v_res_415_ = l_String_instDecidableIsValidForSlice(v_s_413_, v_p_414_);
lean_dec(v_p_414_);
lean_dec_ref(v_s_413_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str(lean_object* v_s_417_, lean_object* v_pos_418_){
_start:
{
lean_object* v_startInclusive_419_; lean_object* v___x_420_; 
v_startInclusive_419_ = lean_ctor_get(v_s_417_, 1);
v___x_420_ = lean_nat_add(v_startInclusive_419_, v_pos_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_str___boxed(lean_object* v_s_421_, lean_object* v_pos_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_String_Slice_Pos_str(v_s_421_, v_pos_422_);
lean_dec(v_pos_422_);
lean_dec_ref(v_s_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg(lean_object* v_s_424_, lean_object* v_pos_425_){
_start:
{
lean_object* v_startInclusive_426_; lean_object* v___x_427_; 
v_startInclusive_426_ = lean_ctor_get(v_s_424_, 1);
v___x_427_ = lean_nat_sub(v_pos_425_, v_startInclusive_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___redArg___boxed(lean_object* v_s_428_, lean_object* v_pos_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_String_Slice_Pos_ofStr___redArg(v_s_428_, v_pos_429_);
lean_dec(v_pos_429_);
lean_dec_ref(v_s_428_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr(lean_object* v_s_431_, lean_object* v_pos_432_, lean_object* v_h_u2081_433_, lean_object* v_h_u2082_434_){
_start:
{
lean_object* v_startInclusive_435_; lean_object* v___x_436_; 
v_startInclusive_435_ = lean_ctor_get(v_s_431_, 1);
v___x_436_ = lean_nat_sub(v_pos_432_, v_startInclusive_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofStr___boxed(lean_object* v_s_437_, lean_object* v_pos_438_, lean_object* v_h_u2081_439_, lean_object* v_h_u2082_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_String_Slice_Pos_ofStr(v_s_437_, v_pos_438_, v_h_u2081_439_, v_h_u2082_440_);
lean_dec(v_pos_438_);
lean_dec_ref(v_s_437_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom(lean_object* v_s_442_, lean_object* v_pos_443_){
_start:
{
lean_object* v_str_444_; lean_object* v_startInclusive_445_; lean_object* v_endExclusive_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_454_; 
v_str_444_ = lean_ctor_get(v_s_442_, 0);
v_startInclusive_445_ = lean_ctor_get(v_s_442_, 1);
v_endExclusive_446_ = lean_ctor_get(v_s_442_, 2);
v_isSharedCheck_454_ = !lean_is_exclusive(v_s_442_);
if (v_isSharedCheck_454_ == 0)
{
v___x_448_ = v_s_442_;
v_isShared_449_ = v_isSharedCheck_454_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_endExclusive_446_);
lean_inc(v_startInclusive_445_);
lean_inc(v_str_444_);
lean_dec(v_s_442_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_454_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v___x_452_; 
v___x_450_ = lean_nat_add(v_startInclusive_445_, v_pos_443_);
lean_dec(v_startInclusive_445_);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 1, v___x_450_);
v___x_452_ = v___x_448_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_str_444_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v___x_450_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_endExclusive_446_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceFrom___boxed(lean_object* v_s_455_, lean_object* v_pos_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_String_Slice_sliceFrom(v_s_455_, v_pos_456_);
lean_dec(v_pos_456_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart(lean_object* v_s_458_, lean_object* v_pos_459_){
_start:
{
lean_object* v_str_460_; lean_object* v_startInclusive_461_; lean_object* v_endExclusive_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_470_; 
v_str_460_ = lean_ctor_get(v_s_458_, 0);
v_startInclusive_461_ = lean_ctor_get(v_s_458_, 1);
v_endExclusive_462_ = lean_ctor_get(v_s_458_, 2);
v_isSharedCheck_470_ = !lean_is_exclusive(v_s_458_);
if (v_isSharedCheck_470_ == 0)
{
v___x_464_ = v_s_458_;
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_endExclusive_462_);
lean_inc(v_startInclusive_461_);
lean_inc(v_str_460_);
lean_dec(v_s_458_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = lean_nat_add(v_startInclusive_461_, v_pos_459_);
lean_dec(v_startInclusive_461_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_466_);
v___x_468_ = v___x_464_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_str_460_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v_endExclusive_462_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStart___boxed(lean_object* v_s_471_, lean_object* v_pos_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_String_Slice_replaceStart(v_s_471_, v_pos_472_);
lean_dec(v_pos_472_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo(lean_object* v_s_474_, lean_object* v_pos_475_){
_start:
{
lean_object* v_str_476_; lean_object* v_startInclusive_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_485_; 
v_str_476_ = lean_ctor_get(v_s_474_, 0);
v_startInclusive_477_ = lean_ctor_get(v_s_474_, 1);
v_isSharedCheck_485_ = !lean_is_exclusive(v_s_474_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; 
v_unused_486_ = lean_ctor_get(v_s_474_, 2);
lean_dec(v_unused_486_);
v___x_479_ = v_s_474_;
v_isShared_480_ = v_isSharedCheck_485_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_startInclusive_477_);
lean_inc(v_str_476_);
lean_dec(v_s_474_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_485_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_481_; lean_object* v___x_483_; 
v___x_481_ = lean_nat_add(v_startInclusive_477_, v_pos_475_);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 2, v___x_481_);
v___x_483_ = v___x_479_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_str_476_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_startInclusive_477_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v___x_481_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_sliceTo___boxed(lean_object* v_s_487_, lean_object* v_pos_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_String_Slice_sliceTo(v_s_487_, v_pos_488_);
lean_dec(v_pos_488_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd(lean_object* v_s_490_, lean_object* v_pos_491_){
_start:
{
lean_object* v_str_492_; lean_object* v_startInclusive_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_501_; 
v_str_492_ = lean_ctor_get(v_s_490_, 0);
v_startInclusive_493_ = lean_ctor_get(v_s_490_, 1);
v_isSharedCheck_501_ = !lean_is_exclusive(v_s_490_);
if (v_isSharedCheck_501_ == 0)
{
lean_object* v_unused_502_; 
v_unused_502_ = lean_ctor_get(v_s_490_, 2);
lean_dec(v_unused_502_);
v___x_495_ = v_s_490_;
v_isShared_496_ = v_isSharedCheck_501_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_startInclusive_493_);
lean_inc(v_str_492_);
lean_dec(v_s_490_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_501_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_497_ = lean_nat_add(v_startInclusive_493_, v_pos_491_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 2, v___x_497_);
v___x_499_ = v___x_495_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_str_492_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_startInclusive_493_);
lean_ctor_set(v_reuseFailAlloc_500_, 2, v___x_497_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceEnd___boxed(lean_object* v_s_503_, lean_object* v_pos_504_){
_start:
{
lean_object* v_res_505_; 
v_res_505_ = l_String_Slice_replaceEnd(v_s_503_, v_pos_504_);
lean_dec(v_pos_504_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg(lean_object* v_s_506_, lean_object* v_newStart_507_, lean_object* v_newEnd_508_){
_start:
{
lean_object* v_str_509_; lean_object* v_startInclusive_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_519_; 
v_str_509_ = lean_ctor_get(v_s_506_, 0);
v_startInclusive_510_ = lean_ctor_get(v_s_506_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v_s_506_);
if (v_isSharedCheck_519_ == 0)
{
lean_object* v_unused_520_; 
v_unused_520_ = lean_ctor_get(v_s_506_, 2);
lean_dec(v_unused_520_);
v___x_512_ = v_s_506_;
v_isShared_513_ = v_isSharedCheck_519_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_startInclusive_510_);
lean_inc(v_str_509_);
lean_dec(v_s_506_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_519_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_514_ = lean_nat_add(v_startInclusive_510_, v_newStart_507_);
v___x_515_ = lean_nat_add(v_startInclusive_510_, v_newEnd_508_);
lean_dec(v_startInclusive_510_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 2, v___x_515_);
lean_ctor_set(v___x_512_, 1, v___x_514_);
v___x_517_ = v___x_512_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_str_509_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_518_, 2, v___x_515_);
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
LEAN_EXPORT lean_object* l_String_Slice_slice___redArg___boxed(lean_object* v_s_521_, lean_object* v_newStart_522_, lean_object* v_newEnd_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_String_Slice_slice___redArg(v_s_521_, v_newStart_522_, v_newEnd_523_);
lean_dec(v_newEnd_523_);
lean_dec(v_newStart_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice(lean_object* v_s_525_, lean_object* v_newStart_526_, lean_object* v_newEnd_527_, lean_object* v_h_528_){
_start:
{
lean_object* v_str_529_; lean_object* v_startInclusive_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_539_; 
v_str_529_ = lean_ctor_get(v_s_525_, 0);
v_startInclusive_530_ = lean_ctor_get(v_s_525_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v_s_525_);
if (v_isSharedCheck_539_ == 0)
{
lean_object* v_unused_540_; 
v_unused_540_ = lean_ctor_get(v_s_525_, 2);
lean_dec(v_unused_540_);
v___x_532_ = v_s_525_;
v_isShared_533_ = v_isSharedCheck_539_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_startInclusive_530_);
lean_inc(v_str_529_);
lean_dec(v_s_525_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_539_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_537_; 
v___x_534_ = lean_nat_add(v_startInclusive_530_, v_newStart_526_);
v___x_535_ = lean_nat_add(v_startInclusive_530_, v_newEnd_527_);
lean_dec(v_startInclusive_530_);
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 2, v___x_535_);
lean_ctor_set(v___x_532_, 1, v___x_534_);
v___x_537_ = v___x_532_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_str_529_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v___x_534_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v___x_535_);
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
LEAN_EXPORT lean_object* l_String_Slice_slice___boxed(lean_object* v_s_541_, lean_object* v_newStart_542_, lean_object* v_newEnd_543_, lean_object* v_h_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_String_Slice_slice(v_s_541_, v_newStart_542_, v_newEnd_543_, v_h_544_);
lean_dec(v_newEnd_543_);
lean_dec(v_newStart_542_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg(lean_object* v_s_546_, lean_object* v_newStart_547_, lean_object* v_newEnd_548_){
_start:
{
lean_object* v_str_549_; lean_object* v_startInclusive_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_559_; 
v_str_549_ = lean_ctor_get(v_s_546_, 0);
v_startInclusive_550_ = lean_ctor_get(v_s_546_, 1);
v_isSharedCheck_559_ = !lean_is_exclusive(v_s_546_);
if (v_isSharedCheck_559_ == 0)
{
lean_object* v_unused_560_; 
v_unused_560_ = lean_ctor_get(v_s_546_, 2);
lean_dec(v_unused_560_);
v___x_552_ = v_s_546_;
v_isShared_553_ = v_isSharedCheck_559_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_startInclusive_550_);
lean_inc(v_str_549_);
lean_dec(v_s_546_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_559_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_554_ = lean_nat_add(v_startInclusive_550_, v_newStart_547_);
v___x_555_ = lean_nat_add(v_startInclusive_550_, v_newEnd_548_);
lean_dec(v_startInclusive_550_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 2, v___x_555_);
lean_ctor_set(v___x_552_, 1, v___x_554_);
v___x_557_ = v___x_552_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_str_549_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v___x_554_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v___x_555_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___redArg___boxed(lean_object* v_s_561_, lean_object* v_newStart_562_, lean_object* v_newEnd_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_String_Slice_replaceStartEnd___redArg(v_s_561_, v_newStart_562_, v_newEnd_563_);
lean_dec(v_newEnd_563_);
lean_dec(v_newStart_562_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd(lean_object* v_s_565_, lean_object* v_newStart_566_, lean_object* v_newEnd_567_, lean_object* v_h_568_){
_start:
{
lean_object* v___x_569_; 
v___x_569_ = l_String_Slice_replaceStartEnd___redArg(v_s_565_, v_newStart_566_, v_newEnd_567_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd___boxed(lean_object* v_s_570_, lean_object* v_newStart_571_, lean_object* v_newEnd_572_, lean_object* v_h_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_String_Slice_replaceStartEnd(v_s_570_, v_newStart_571_, v_newEnd_572_, v_h_573_);
lean_dec(v_newEnd_572_);
lean_dec(v_newStart_571_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f(lean_object* v_s_575_, lean_object* v_newStart_576_, lean_object* v_newEnd_577_){
_start:
{
uint8_t v___x_578_; 
v___x_578_ = lean_nat_dec_le(v_newStart_576_, v_newEnd_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
lean_dec_ref(v_s_575_);
v___x_579_ = lean_box(0);
return v___x_579_;
}
else
{
lean_object* v_str_580_; lean_object* v_startInclusive_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_591_; 
v_str_580_ = lean_ctor_get(v_s_575_, 0);
v_startInclusive_581_ = lean_ctor_get(v_s_575_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_s_575_);
if (v_isSharedCheck_591_ == 0)
{
lean_object* v_unused_592_; 
v_unused_592_ = lean_ctor_get(v_s_575_, 2);
lean_dec(v_unused_592_);
v___x_583_ = v_s_575_;
v_isShared_584_ = v_isSharedCheck_591_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_startInclusive_581_);
lean_inc(v_str_580_);
lean_dec(v_s_575_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_591_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_585_ = lean_nat_add(v_startInclusive_581_, v_newStart_576_);
v___x_586_ = lean_nat_add(v_startInclusive_581_, v_newEnd_577_);
lean_dec(v_startInclusive_581_);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 2, v___x_586_);
lean_ctor_set(v___x_583_, 1, v___x_585_);
v___x_588_ = v___x_583_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_str_580_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v___x_585_);
lean_ctor_set(v_reuseFailAlloc_590_, 2, v___x_586_);
v___x_588_ = v_reuseFailAlloc_590_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
lean_object* v___x_589_; 
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
return v___x_589_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x3f___boxed(lean_object* v_s_593_, lean_object* v_newStart_594_, lean_object* v_newEnd_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_String_Slice_slice_x3f(v_s_593_, v_newStart_594_, v_newEnd_595_);
lean_dec(v_newEnd_595_);
lean_dec(v_newStart_594_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_slice_x21_spec__0(lean_object* v_msg_597_){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = l_String_instInhabitedSlice;
v___x_599_ = lean_panic_fn_borrowed(v___x_598_, v_msg_597_);
return v___x_599_;
}
}
static lean_object* _init_l_String_Slice_slice_x21___closed__2(void){
_start:
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_602_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_603_ = lean_unsigned_to_nat(4u);
v___x_604_ = lean_unsigned_to_nat(1054u);
v___x_605_ = ((lean_object*)(l_String_Slice_slice_x21___closed__0));
v___x_606_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_607_ = l_mkPanicMessageWithDecl(v___x_606_, v___x_605_, v___x_604_, v___x_603_, v___x_602_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21(lean_object* v_s_608_, lean_object* v_newStart_609_, lean_object* v_newEnd_610_){
_start:
{
uint8_t v___x_611_; 
v___x_611_ = lean_nat_dec_le(v_newStart_609_, v_newEnd_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; 
lean_dec_ref(v_s_608_);
v___x_612_ = lean_obj_once(&l_String_Slice_slice_x21___closed__2, &l_String_Slice_slice_x21___closed__2_once, _init_l_String_Slice_slice_x21___closed__2);
v___x_613_ = l_panic___at___00String_Slice_slice_x21_spec__0(v___x_612_);
return v___x_613_;
}
else
{
lean_object* v_str_614_; lean_object* v_startInclusive_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_624_; 
v_str_614_ = lean_ctor_get(v_s_608_, 0);
v_startInclusive_615_ = lean_ctor_get(v_s_608_, 1);
v_isSharedCheck_624_ = !lean_is_exclusive(v_s_608_);
if (v_isSharedCheck_624_ == 0)
{
lean_object* v_unused_625_; 
v_unused_625_ = lean_ctor_get(v_s_608_, 2);
lean_dec(v_unused_625_);
v___x_617_ = v_s_608_;
v_isShared_618_ = v_isSharedCheck_624_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_startInclusive_615_);
lean_inc(v_str_614_);
lean_dec(v_s_608_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_624_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
v___x_619_ = lean_nat_add(v_startInclusive_615_, v_newStart_609_);
v___x_620_ = lean_nat_add(v_startInclusive_615_, v_newEnd_610_);
lean_dec(v_startInclusive_615_);
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 2, v___x_620_);
lean_ctor_set(v___x_617_, 1, v___x_619_);
v___x_622_ = v___x_617_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v_str_614_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_623_, 2, v___x_620_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
return v___x_622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_slice_x21___boxed(lean_object* v_s_626_, lean_object* v_newStart_627_, lean_object* v_newEnd_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_String_Slice_slice_x21(v_s_626_, v_newStart_627_, v_newEnd_628_);
lean_dec(v_newEnd_628_);
lean_dec(v_newStart_627_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21(lean_object* v_s_630_, lean_object* v_newStart_631_, lean_object* v_newEnd_632_){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = l_String_Slice_slice_x21(v_s_630_, v_newStart_631_, v_newEnd_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replaceStartEnd_x21___boxed(lean_object* v_s_634_, lean_object* v_newStart_635_, lean_object* v_newEnd_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_String_Slice_replaceStartEnd_x21(v_s_634_, v_newStart_635_, v_newEnd_636_);
lean_dec(v_newEnd_636_);
lean_dec(v_newStart_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_String_decodeChar___boxed(lean_object* v_s_641_, lean_object* v_byteIdx_642_, lean_object* v_h_643_){
_start:
{
uint32_t v_res_644_; lean_object* v_r_645_; 
v_res_644_ = lean_string_utf8_get_fast(v_s_641_, v_byteIdx_642_);
lean_dec(v_byteIdx_642_);
lean_dec_ref(v_s_641_);
v_r_645_ = lean_box_uint32(v_res_644_);
return v_r_645_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get___redArg(lean_object* v_s_646_, lean_object* v_pos_647_){
_start:
{
lean_object* v_str_648_; lean_object* v_startInclusive_649_; lean_object* v___x_650_; uint32_t v___x_651_; 
v_str_648_ = lean_ctor_get(v_s_646_, 0);
v_startInclusive_649_ = lean_ctor_get(v_s_646_, 1);
v___x_650_ = lean_nat_add(v_startInclusive_649_, v_pos_647_);
v___x_651_ = lean_string_utf8_get_fast(v_str_648_, v___x_650_);
lean_dec(v___x_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___redArg___boxed(lean_object* v_s_652_, lean_object* v_pos_653_){
_start:
{
uint32_t v_res_654_; lean_object* v_r_655_; 
v_res_654_ = l_String_Slice_Pos_get___redArg(v_s_652_, v_pos_653_);
lean_dec(v_pos_653_);
lean_dec_ref(v_s_652_);
v_r_655_ = lean_box_uint32(v_res_654_);
return v_r_655_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get(lean_object* v_s_656_, lean_object* v_pos_657_, lean_object* v_h_658_){
_start:
{
lean_object* v_str_659_; lean_object* v_startInclusive_660_; lean_object* v___x_661_; uint32_t v___x_662_; 
v_str_659_ = lean_ctor_get(v_s_656_, 0);
v_startInclusive_660_ = lean_ctor_get(v_s_656_, 1);
v___x_661_ = lean_nat_add(v_startInclusive_660_, v_pos_657_);
v___x_662_ = lean_string_utf8_get_fast(v_str_659_, v___x_661_);
lean_dec(v___x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get___boxed(lean_object* v_s_663_, lean_object* v_pos_664_, lean_object* v_h_665_){
_start:
{
uint32_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_String_Slice_Pos_get(v_s_663_, v_pos_664_, v_h_665_);
lean_dec(v_pos_664_);
lean_dec_ref(v_s_663_);
v_r_667_ = lean_box_uint32(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f(lean_object* v_s_668_, lean_object* v_pos_669_){
_start:
{
lean_object* v_str_670_; lean_object* v_startInclusive_671_; lean_object* v_endExclusive_672_; lean_object* v___x_673_; uint8_t v_decide_674_; 
v_str_670_ = lean_ctor_get(v_s_668_, 0);
v_startInclusive_671_ = lean_ctor_get(v_s_668_, 1);
v_endExclusive_672_ = lean_ctor_get(v_s_668_, 2);
v___x_673_ = lean_nat_sub(v_endExclusive_672_, v_startInclusive_671_);
v_decide_674_ = lean_nat_dec_eq(v_pos_669_, v___x_673_);
lean_dec(v___x_673_);
if (v_decide_674_ == 0)
{
lean_object* v___x_675_; uint32_t v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_675_ = lean_nat_add(v_startInclusive_671_, v_pos_669_);
v___x_676_ = lean_string_utf8_get_fast(v_str_670_, v___x_675_);
lean_dec(v___x_675_);
v___x_677_ = lean_box_uint32(v___x_676_);
v___x_678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
return v___x_678_;
}
else
{
lean_object* v___x_679_; 
v___x_679_ = lean_box(0);
return v___x_679_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x3f___boxed(lean_object* v_s_680_, lean_object* v_pos_681_){
_start:
{
lean_object* v_res_682_; 
v_res_682_ = l_String_Slice_Pos_get_x3f(v_s_680_, v_pos_681_);
lean_dec(v_pos_681_);
lean_dec_ref(v_s_680_);
return v_res_682_;
}
}
static lean_object* _init_l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1(void){
_start:
{
uint32_t v___x_683_; lean_object* v___x_684_; 
v___x_683_ = 65;
v___x_684_ = lean_box_uint32(v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT uint32_t l_panic___at___00String_Slice_Pos_get_x21_spec__0(lean_object* v_msg_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; uint32_t v___x_688_; 
v___x_686_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1;
v___x_687_ = lean_panic_fn_borrowed(v___x_686_, v_msg_685_);
v___x_688_ = lean_unbox_uint32(v___x_687_);
lean_dec(v___x_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed(lean_object* v_msg_689_){
_start:
{
uint32_t v_res_690_; lean_object* v_r_691_; 
v_res_690_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v_msg_689_);
v_r_691_ = lean_box_uint32(v_res_690_);
return v_r_691_;
}
}
static lean_object* _init_l_String_Slice_Pos_get_x21___closed__2(void){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_694_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__1));
v___x_695_ = lean_unsigned_to_nat(29u);
v___x_696_ = lean_unsigned_to_nat(1139u);
v___x_697_ = ((lean_object*)(l_String_Slice_Pos_get_x21___closed__0));
v___x_698_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_699_ = l_mkPanicMessageWithDecl(v___x_698_, v___x_697_, v___x_696_, v___x_695_, v___x_694_);
return v___x_699_;
}
}
LEAN_EXPORT uint32_t l_String_Slice_Pos_get_x21(lean_object* v_s_700_, lean_object* v_pos_701_){
_start:
{
lean_object* v_str_702_; lean_object* v_startInclusive_703_; lean_object* v_endExclusive_704_; lean_object* v___x_705_; uint8_t v_decide_706_; 
v_str_702_ = lean_ctor_get(v_s_700_, 0);
v_startInclusive_703_ = lean_ctor_get(v_s_700_, 1);
v_endExclusive_704_ = lean_ctor_get(v_s_700_, 2);
v___x_705_ = lean_nat_sub(v_endExclusive_704_, v_startInclusive_703_);
v_decide_706_ = lean_nat_dec_eq(v_pos_701_, v___x_705_);
lean_dec(v___x_705_);
if (v_decide_706_ == 0)
{
lean_object* v___x_707_; uint32_t v___x_708_; 
v___x_707_ = lean_nat_add(v_startInclusive_703_, v_pos_701_);
v___x_708_ = lean_string_utf8_get_fast(v_str_702_, v___x_707_);
lean_dec(v___x_707_);
return v___x_708_;
}
else
{
lean_object* v___x_709_; uint32_t v___x_710_; 
v___x_709_ = lean_obj_once(&l_String_Slice_Pos_get_x21___closed__2, &l_String_Slice_Pos_get_x21___closed__2_once, _init_l_String_Slice_Pos_get_x21___closed__2);
v___x_710_ = l_panic___at___00String_Slice_Pos_get_x21_spec__0(v___x_709_);
return v___x_710_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_get_x21___boxed(lean_object* v_s_711_, lean_object* v_pos_712_){
_start:
{
uint32_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_String_Slice_Pos_get_x21(v_s_711_, v_pos_712_);
lean_dec(v_pos_712_);
lean_dec_ref(v_s_711_);
v_r_714_ = lean_box_uint32(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg(lean_object* v_pos_715_){
_start:
{
lean_inc(v_pos_715_);
return v_pos_715_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___redArg___boxed(lean_object* v_pos_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_String_Pos_toSlice___redArg(v_pos_716_);
lean_dec(v_pos_716_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice(lean_object* v_s_718_, lean_object* v_pos_719_){
_start:
{
lean_inc(v_pos_719_);
return v_pos_719_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toSlice___boxed(lean_object* v_s_720_, lean_object* v_pos_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_String_Pos_toSlice(v_s_720_, v_pos_721_);
lean_dec(v_pos_721_);
lean_dec_ref(v_s_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg(lean_object* v_pos_723_){
_start:
{
lean_inc(v_pos_723_);
return v_pos_723_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___redArg___boxed(lean_object* v_pos_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_String_Pos_ofToSlice___redArg(v_pos_724_);
lean_dec(v_pos_724_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice(lean_object* v_s_726_, lean_object* v_pos_727_){
_start:
{
lean_inc(v_pos_727_);
return v_pos_727_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofToSlice___boxed(lean_object* v_s_728_, lean_object* v_pos_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l_String_Pos_ofToSlice(v_s_728_, v_pos_729_);
lean_dec(v_pos_729_);
lean_dec_ref(v_s_728_);
return v_res_730_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get___redArg(lean_object* v_s_731_, lean_object* v_pos_732_){
_start:
{
uint32_t v___x_733_; 
v___x_733_ = lean_string_utf8_get_fast(v_s_731_, v_pos_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___redArg___boxed(lean_object* v_s_734_, lean_object* v_pos_735_){
_start:
{
uint32_t v_res_736_; lean_object* v_r_737_; 
v_res_736_ = l_String_Pos_get___redArg(v_s_734_, v_pos_735_);
lean_dec(v_pos_735_);
lean_dec_ref(v_s_734_);
v_r_737_ = lean_box_uint32(v_res_736_);
return v_r_737_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get(lean_object* v_s_738_, lean_object* v_pos_739_, lean_object* v_h_740_){
_start:
{
uint32_t v___x_741_; 
v___x_741_ = lean_string_utf8_get_fast(v_s_738_, v_pos_739_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get___boxed(lean_object* v_s_742_, lean_object* v_pos_743_, lean_object* v_h_744_){
_start:
{
uint32_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_String_Pos_get(v_s_742_, v_pos_743_, v_h_744_);
lean_dec(v_pos_743_);
lean_dec_ref(v_s_742_);
v_r_746_ = lean_box_uint32(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f(lean_object* v_s_747_, lean_object* v_pos_748_){
_start:
{
lean_object* v___x_749_; uint8_t v_decide_750_; 
v___x_749_ = lean_string_utf8_byte_size(v_s_747_);
v_decide_750_ = lean_nat_dec_eq(v_pos_748_, v___x_749_);
if (v_decide_750_ == 0)
{
uint32_t v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_751_ = lean_string_utf8_get_fast(v_s_747_, v_pos_748_);
v___x_752_ = lean_box_uint32(v___x_751_);
v___x_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
return v___x_753_;
}
else
{
lean_object* v___x_754_; 
v___x_754_ = lean_box(0);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x3f___boxed(lean_object* v_s_755_, lean_object* v_pos_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_String_Pos_get_x3f(v_s_755_, v_pos_756_);
lean_dec(v_pos_756_);
lean_dec_ref(v_s_755_);
return v_res_757_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_get_x21(lean_object* v_s_758_, lean_object* v_pos_759_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; uint32_t v___x_763_; 
v___x_760_ = lean_unsigned_to_nat(0u);
v___x_761_ = lean_string_utf8_byte_size(v_s_758_);
v___x_762_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_762_, 0, v_s_758_);
lean_ctor_set(v___x_762_, 1, v___x_760_);
lean_ctor_set(v___x_762_, 2, v___x_761_);
v___x_763_ = l_String_Slice_Pos_get_x21(v___x_762_, v_pos_759_);
lean_dec_ref_known(v___x_762_, 3);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_get_x21___boxed(lean_object* v_s_764_, lean_object* v_pos_765_){
_start:
{
uint32_t v_res_766_; lean_object* v_r_767_; 
v_res_766_ = l_String_Pos_get_x21(v_s_764_, v_pos_765_);
lean_dec(v_pos_765_);
v_r_767_ = lean_box_uint32(v_res_766_);
return v_r_767_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte___redArg(lean_object* v_s_768_, lean_object* v_pos_769_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = lean_string_get_byte_fast(v_s_768_, v_pos_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___redArg___boxed(lean_object* v_s_771_, lean_object* v_pos_772_){
_start:
{
uint8_t v_res_773_; lean_object* v_r_774_; 
v_res_773_ = l_String_Pos_byte___redArg(v_s_771_, v_pos_772_);
lean_dec_ref(v_s_771_);
v_r_774_ = lean_box(v_res_773_);
return v_r_774_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_byte(lean_object* v_s_775_, lean_object* v_pos_776_, lean_object* v_h_777_){
_start:
{
uint8_t v___x_778_; 
v___x_778_ = lean_string_get_byte_fast(v_s_775_, v_pos_776_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_byte___boxed(lean_object* v_s_779_, lean_object* v_pos_780_, lean_object* v_h_781_){
_start:
{
uint8_t v_res_782_; lean_object* v_r_783_; 
v_res_782_ = l_String_Pos_byte(v_s_779_, v_pos_780_, v_h_781_);
lean_dec_ref(v_s_779_);
v_r_783_ = lean_box(v_res_782_);
return v_r_783_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg(lean_object* v_pos_784_){
_start:
{
lean_inc(v_pos_784_);
return v_pos_784_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___redArg___boxed(lean_object* v_pos_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_String_Pos_ofCopy___redArg(v_pos_785_);
lean_dec(v_pos_785_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy(lean_object* v_s_787_, lean_object* v_pos_788_){
_start:
{
lean_inc(v_pos_788_);
return v_pos_788_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofCopy___boxed(lean_object* v_s_789_, lean_object* v_pos_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_String_Pos_ofCopy(v_s_789_, v_pos_790_);
lean_dec(v_pos_790_);
lean_dec_ref(v_s_789_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg(lean_object* v_pos_792_){
_start:
{
lean_inc(v_pos_792_);
return v_pos_792_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___redArg___boxed(lean_object* v_pos_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_String_Slice_Pos_copy___redArg(v_pos_793_);
lean_dec(v_pos_793_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy(lean_object* v_s_795_, lean_object* v_pos_796_){
_start:
{
lean_inc(v_pos_796_);
return v_pos_796_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_copy___boxed(lean_object* v_s_797_, lean_object* v_pos_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_String_Slice_Pos_copy(v_s_797_, v_pos_798_);
lean_dec(v_pos_798_);
lean_dec_ref(v_s_797_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg(lean_object* v_pos_800_){
_start:
{
lean_inc(v_pos_800_);
return v_pos_800_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___redArg___boxed(lean_object* v_pos_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l_String_Slice_Pos_toCopy___redArg(v_pos_801_);
lean_dec(v_pos_801_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy(lean_object* v_s_803_, lean_object* v_pos_804_){
_start:
{
lean_inc(v_pos_804_);
return v_pos_804_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toCopy___boxed(lean_object* v_s_805_, lean_object* v_pos_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_String_Slice_Pos_toCopy(v_s_805_, v_pos_806_);
lean_dec(v_pos_806_);
lean_dec_ref(v_s_805_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_808_, lean_object* v_pos_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = lean_nat_add(v_p_u2080_808_, v_pos_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_811_, lean_object* v_pos_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l_String_Slice_Pos_ofSliceFrom___redArg(v_p_u2080_811_, v_pos_812_);
lean_dec(v_pos_812_);
lean_dec(v_p_u2080_811_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom(lean_object* v_s_814_, lean_object* v_p_u2080_815_, lean_object* v_pos_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = lean_nat_add(v_p_u2080_815_, v_pos_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceFrom___boxed(lean_object* v_s_818_, lean_object* v_p_u2080_819_, lean_object* v_pos_820_){
_start:
{
lean_object* v_res_821_; 
v_res_821_ = l_String_Slice_Pos_ofSliceFrom(v_s_818_, v_p_u2080_819_, v_pos_820_);
lean_dec(v_pos_820_);
lean_dec(v_p_u2080_819_);
lean_dec_ref(v_s_818_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_822_, lean_object* v_pos_823_){
_start:
{
lean_object* v___x_824_; 
v___x_824_ = lean_nat_add(v_p_u2080_822_, v_pos_823_);
return v___x_824_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_825_, lean_object* v_pos_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l_String_Slice_Pos_ofReplaceStart___redArg(v_p_u2080_825_, v_pos_826_);
lean_dec(v_pos_826_);
lean_dec(v_p_u2080_825_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart(lean_object* v_s_828_, lean_object* v_p_u2080_829_, lean_object* v_pos_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = lean_nat_add(v_p_u2080_829_, v_pos_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceStart___boxed(lean_object* v_s_832_, lean_object* v_p_u2080_833_, lean_object* v_pos_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l_String_Slice_Pos_ofReplaceStart(v_s_832_, v_p_u2080_833_, v_pos_834_);
lean_dec(v_pos_834_);
lean_dec(v_p_u2080_833_);
lean_dec_ref(v_s_832_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg(lean_object* v_p_u2080_836_, lean_object* v_pos_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = lean_nat_sub(v_pos_837_, v_p_u2080_836_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_839_, lean_object* v_pos_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_String_Slice_Pos_sliceFrom___redArg(v_p_u2080_839_, v_pos_840_);
lean_dec(v_pos_840_);
lean_dec(v_p_u2080_839_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom(lean_object* v_s_842_, lean_object* v_p_u2080_843_, lean_object* v_pos_844_, lean_object* v_h_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = lean_nat_sub(v_pos_844_, v_p_u2080_843_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceFrom___boxed(lean_object* v_s_847_, lean_object* v_p_u2080_848_, lean_object* v_pos_849_, lean_object* v_h_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l_String_Slice_Pos_sliceFrom(v_s_847_, v_p_u2080_848_, v_pos_849_, v_h_850_);
lean_dec(v_pos_849_);
lean_dec(v_p_u2080_848_);
lean_dec_ref(v_s_847_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_852_, lean_object* v_pos_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = lean_nat_sub(v_pos_853_, v_p_u2080_852_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_855_, lean_object* v_pos_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_String_Slice_Pos_toReplaceStart___redArg(v_p_u2080_855_, v_pos_856_);
lean_dec(v_pos_856_);
lean_dec(v_p_u2080_855_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart(lean_object* v_s_858_, lean_object* v_p_u2080_859_, lean_object* v_pos_860_, lean_object* v_h_861_){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = lean_nat_sub(v_pos_860_, v_p_u2080_859_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceStart___boxed(lean_object* v_s_863_, lean_object* v_p_u2080_864_, lean_object* v_pos_865_, lean_object* v_h_866_){
_start:
{
lean_object* v_res_867_; 
v_res_867_ = l_String_Slice_Pos_toReplaceStart(v_s_863_, v_p_u2080_864_, v_pos_865_, v_h_866_);
lean_dec(v_pos_865_);
lean_dec(v_p_u2080_864_);
lean_dec_ref(v_s_863_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg(lean_object* v_pos_868_){
_start:
{
lean_inc(v_pos_868_);
return v_pos_868_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_String_Slice_Pos_ofSliceTo___redArg(v_pos_869_);
lean_dec(v_pos_869_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo(lean_object* v_s_871_, lean_object* v_p_u2080_872_, lean_object* v_pos_873_){
_start:
{
lean_inc(v_pos_873_);
return v_pos_873_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSliceTo___boxed(lean_object* v_s_874_, lean_object* v_p_u2080_875_, lean_object* v_pos_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_String_Slice_Pos_ofSliceTo(v_s_874_, v_p_u2080_875_, v_pos_876_);
lean_dec(v_pos_876_);
lean_dec(v_p_u2080_875_);
lean_dec_ref(v_s_874_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg(lean_object* v_pos_878_){
_start:
{
lean_inc(v_pos_878_);
return v_pos_878_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_String_Slice_Pos_ofReplaceEnd___redArg(v_pos_879_);
lean_dec(v_pos_879_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd(lean_object* v_s_881_, lean_object* v_p_u2080_882_, lean_object* v_pos_883_){
_start:
{
lean_inc(v_pos_883_);
return v_pos_883_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofReplaceEnd___boxed(lean_object* v_s_884_, lean_object* v_p_u2080_885_, lean_object* v_pos_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_String_Slice_Pos_ofReplaceEnd(v_s_884_, v_p_u2080_885_, v_pos_886_);
lean_dec(v_pos_886_);
lean_dec(v_p_u2080_885_);
lean_dec_ref(v_s_884_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg(lean_object* v_pos_888_){
_start:
{
lean_inc(v_pos_888_);
return v_pos_888_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___redArg___boxed(lean_object* v_pos_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_String_Slice_Pos_sliceTo___redArg(v_pos_889_);
lean_dec(v_pos_889_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo(lean_object* v_s_891_, lean_object* v_p_u2080_892_, lean_object* v_pos_893_, lean_object* v_h_894_){
_start:
{
lean_inc(v_pos_893_);
return v_pos_893_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceTo___boxed(lean_object* v_s_895_, lean_object* v_p_u2080_896_, lean_object* v_pos_897_, lean_object* v_h_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l_String_Slice_Pos_sliceTo(v_s_895_, v_p_u2080_896_, v_pos_897_, v_h_898_);
lean_dec(v_pos_897_);
lean_dec(v_p_u2080_896_);
lean_dec_ref(v_s_895_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg(lean_object* v_pos_900_){
_start:
{
lean_inc(v_pos_900_);
return v_pos_900_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_String_Slice_Pos_toReplaceEnd___redArg(v_pos_901_);
lean_dec(v_pos_901_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd(lean_object* v_s_903_, lean_object* v_p_u2080_904_, lean_object* v_pos_905_, lean_object* v_h_906_){
_start:
{
lean_inc(v_pos_905_);
return v_pos_905_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_toReplaceEnd___boxed(lean_object* v_s_907_, lean_object* v_p_u2080_908_, lean_object* v_pos_909_, lean_object* v_h_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l_String_Slice_Pos_toReplaceEnd(v_s_907_, v_p_u2080_908_, v_pos_909_, v_h_910_);
lean_dec(v_pos_909_);
lean_dec(v_p_u2080_908_);
lean_dec_ref(v_s_907_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg(lean_object* v_s_912_, lean_object* v_off_913_){
_start:
{
lean_object* v_str_914_; lean_object* v_startInclusive_915_; lean_object* v___x_916_; uint8_t v___x_917_; uint8_t v___x_918_; uint8_t v___x_919_; uint8_t v___x_920_; uint8_t v___x_921_; 
v_str_914_ = lean_ctor_get(v_s_912_, 0);
v_startInclusive_915_ = lean_ctor_get(v_s_912_, 1);
v___x_916_ = lean_nat_add(v_startInclusive_915_, v_off_913_);
v___x_917_ = lean_string_get_byte_fast(v_str_914_, v___x_916_);
v___x_918_ = 128;
v___x_919_ = lean_uint8_land(v___x_917_, v___x_918_);
v___x_920_ = 0;
v___x_921_ = lean_uint8_dec_eq(v___x_919_, v___x_920_);
if (v___x_921_ == 0)
{
uint8_t v___x_922_; uint8_t v___x_923_; uint8_t v___x_924_; uint8_t v___x_925_; 
v___x_922_ = 224;
v___x_923_ = lean_uint8_land(v___x_917_, v___x_922_);
v___x_924_ = 192;
v___x_925_ = lean_uint8_dec_eq(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
uint8_t v___x_926_; uint8_t v___x_927_; uint8_t v___x_928_; 
v___x_926_ = 240;
v___x_927_ = lean_uint8_land(v___x_917_, v___x_926_);
v___x_928_ = lean_uint8_dec_eq(v___x_927_, v___x_922_);
if (v___x_928_ == 0)
{
uint8_t v___x_929_; uint8_t v___x_930_; uint8_t v___x_931_; 
v___x_929_ = 248;
v___x_930_ = lean_uint8_land(v___x_917_, v___x_929_);
v___x_931_ = lean_uint8_dec_eq(v___x_930_, v___x_926_);
if (v___x_931_ == 0)
{
lean_object* v_zero_932_; uint8_t v_isZero_933_; lean_object* v_one_934_; lean_object* v_n_935_; 
v_zero_932_ = lean_unsigned_to_nat(0u);
v_isZero_933_ = lean_nat_dec_eq(v_off_913_, v_zero_932_);
v_one_934_ = lean_unsigned_to_nat(1u);
v_n_935_ = lean_nat_sub(v_off_913_, v_one_934_);
lean_dec(v_off_913_);
v_off_913_ = v_n_935_;
goto _start;
}
else
{
return v_off_913_;
}
}
else
{
return v_off_913_;
}
}
else
{
return v_off_913_;
}
}
else
{
return v_off_913_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___redArg___boxed(lean_object* v_s_937_, lean_object* v_off_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_937_, v_off_938_);
lean_dec_ref(v_s_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go(lean_object* v_s_940_, lean_object* v_off_941_, lean_object* v_h_u2081_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_940_, v_off_941_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux_go___boxed(lean_object* v_s_944_, lean_object* v_off_945_, lean_object* v_h_u2081_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_String_Slice_Pos_prevAux_go(v_s_944_, v_off_945_, v_h_u2081_946_);
lean_dec_ref(v_s_944_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg(lean_object* v_s_948_, lean_object* v_pos_949_){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_950_ = lean_unsigned_to_nat(1u);
v___x_951_ = lean_nat_sub(v_pos_949_, v___x_950_);
v___x_952_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_948_, v___x_951_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___redArg___boxed(lean_object* v_s_953_, lean_object* v_pos_954_){
_start:
{
lean_object* v_res_955_; 
v_res_955_ = l_String_Slice_Pos_prevAux___redArg(v_s_953_, v_pos_954_);
lean_dec(v_pos_954_);
lean_dec_ref(v_s_953_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux(lean_object* v_s_956_, lean_object* v_pos_957_, lean_object* v_h_958_){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = lean_unsigned_to_nat(1u);
v___x_960_ = lean_nat_sub(v_pos_957_, v___x_959_);
v___x_961_ = l_String_Slice_Pos_prevAux_go___redArg(v_s_956_, v___x_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_prevAux___boxed(lean_object* v_s_962_, lean_object* v_pos_963_, lean_object* v_h_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l_String_Slice_Pos_prevAux(v_s_962_, v_pos_963_, v_h_964_);
lean_dec(v_pos_963_);
lean_dec_ref(v_s_962_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg(lean_object* v_off_966_){
_start:
{
lean_inc(v_off_966_);
return v_off_966_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___redArg___boxed(lean_object* v_off_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_String_Slice_pos___redArg(v_off_967_);
lean_dec(v_off_967_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos(lean_object* v_s_969_, lean_object* v_off_970_, lean_object* v_h_971_){
_start:
{
lean_inc(v_off_970_);
return v_off_970_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos___boxed(lean_object* v_s_972_, lean_object* v_off_973_, lean_object* v_h_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_String_Slice_pos(v_s_972_, v_off_973_, v_h_974_);
lean_dec(v_off_973_);
lean_dec_ref(v_s_972_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f(lean_object* v_s_976_, lean_object* v_off_977_){
_start:
{
uint8_t v___x_978_; 
v___x_978_ = l_String_Pos_Raw_isValidForSlice(v_s_976_, v_off_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; 
lean_dec(v_off_977_);
v___x_979_ = lean_box(0);
return v___x_979_;
}
else
{
lean_object* v___x_980_; 
v___x_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_980_, 0, v_off_977_);
return v___x_980_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x3f___boxed(lean_object* v_s_981_, lean_object* v_off_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_String_Slice_pos_x3f(v_s_981_, v_off_982_);
lean_dec_ref(v_s_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___redArg(lean_object* v_msg_984_){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = lean_panic_fn_borrowed(v___x_985_, v_msg_984_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0(lean_object* v_s_987_, lean_object* v_msg_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v_msg_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_pos_x21_spec__0___boxed(lean_object* v_s_990_, lean_object* v_msg_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l_panic___at___00String_Slice_pos_x21_spec__0(v_s_990_, v_msg_991_);
lean_dec_ref(v_s_990_);
return v_res_992_;
}
}
static lean_object* _init_l_String_Slice_pos_x21___closed__2(void){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_995_ = ((lean_object*)(l_String_Slice_pos_x21___closed__1));
v___x_996_ = lean_unsigned_to_nat(4u);
v___x_997_ = lean_unsigned_to_nat(1602u);
v___x_998_ = ((lean_object*)(l_String_Slice_pos_x21___closed__0));
v___x_999_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1000_ = l_mkPanicMessageWithDecl(v___x_999_, v___x_998_, v___x_997_, v___x_996_, v___x_995_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21(lean_object* v_s_1001_, lean_object* v_off_1002_){
_start:
{
uint8_t v___x_1003_; 
v___x_1003_ = l_String_Pos_Raw_isValidForSlice(v_s_1001_, v_off_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = lean_obj_once(&l_String_Slice_pos_x21___closed__2, &l_String_Slice_pos_x21___closed__2_once, _init_l_String_Slice_pos_x21___closed__2);
v___x_1005_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1004_);
return v___x_1005_;
}
else
{
lean_inc(v_off_1002_);
return v_off_1002_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_pos_x21___boxed(lean_object* v_s_1006_, lean_object* v_off_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_String_Slice_pos_x21(v_s_1006_, v_off_1007_);
lean_dec(v_off_1007_);
lean_dec_ref(v_s_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next___boxed(lean_object* v_s_1012_, lean_object* v_pos_1013_, lean_object* v_h_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = lean_string_utf8_next_fast(v_s_1012_, v_pos_1013_);
lean_dec(v_pos_1013_);
lean_dec_ref(v_s_1012_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg(lean_object* v_off_1016_){
_start:
{
lean_inc(v_off_1016_);
return v_off_1016_;
}
}
LEAN_EXPORT lean_object* l_String_pos___redArg___boxed(lean_object* v_off_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_String_pos___redArg(v_off_1017_);
lean_dec(v_off_1017_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_String_pos(lean_object* v_s_1019_, lean_object* v_off_1020_, lean_object* v_h_1021_){
_start:
{
lean_inc(v_off_1020_);
return v_off_1020_;
}
}
LEAN_EXPORT lean_object* l_String_pos___boxed(lean_object* v_s_1022_, lean_object* v_off_1023_, lean_object* v_h_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_String_pos(v_s_1022_, v_off_1023_, v_h_1024_);
lean_dec(v_off_1023_);
lean_dec_ref(v_s_1022_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x3f(lean_object* v_s_1026_, lean_object* v_off_1027_){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = lean_string_utf8_byte_size(v_s_1026_);
v___x_1030_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1030_, 0, v_s_1026_);
lean_ctor_set(v___x_1030_, 1, v___x_1028_);
lean_ctor_set(v___x_1030_, 2, v___x_1029_);
v___x_1031_ = l_String_Slice_pos_x3f(v___x_1030_, v_off_1027_);
lean_dec_ref_known(v___x_1030_, 3);
if (lean_obj_tag(v___x_1031_) == 0)
{
lean_object* v___x_1032_; 
v___x_1032_ = lean_box(0);
return v___x_1032_;
}
else
{
lean_object* v_val_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1040_; 
v_val_1033_ = lean_ctor_get(v___x_1031_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1031_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1035_ = v___x_1031_;
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_val_1033_);
lean_dec(v___x_1031_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_val_1033_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_pos_x21(lean_object* v_s_1041_, lean_object* v_off_1042_){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1043_ = lean_unsigned_to_nat(0u);
v___x_1044_ = lean_string_utf8_byte_size(v_s_1041_);
v___x_1045_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1045_, 0, v_s_1041_);
lean_ctor_set(v___x_1045_, 1, v___x_1043_);
lean_ctor_set(v___x_1045_, 2, v___x_1044_);
v___x_1046_ = l_String_Slice_pos_x21(v___x_1045_, v_off_1042_);
lean_dec_ref_known(v___x_1045_, 3);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l_String_pos_x21___boxed(lean_object* v_s_1047_, lean_object* v_off_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_String_pos_x21(v_s_1047_, v_off_1048_);
lean_dec(v_off_1048_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg(lean_object* v_pos_1050_){
_start:
{
lean_inc(v_pos_1050_);
return v_pos_1050_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___redArg___boxed(lean_object* v_pos_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_String_Slice_Pos_cast___redArg(v_pos_1051_);
lean_dec(v_pos_1051_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast(lean_object* v_s_1053_, lean_object* v_t_1054_, lean_object* v_pos_1055_, lean_object* v_h_1056_){
_start:
{
lean_inc(v_pos_1055_);
return v_pos_1055_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_cast___boxed(lean_object* v_s_1057_, lean_object* v_t_1058_, lean_object* v_pos_1059_, lean_object* v_h_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l_String_Slice_Pos_cast(v_s_1057_, v_t_1058_, v_pos_1059_, v_h_1060_);
lean_dec(v_pos_1059_);
lean_dec_ref(v_t_1058_);
lean_dec_ref(v_s_1057_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg(lean_object* v_pos_1062_){
_start:
{
lean_inc(v_pos_1062_);
return v_pos_1062_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___redArg___boxed(lean_object* v_pos_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_String_Pos_cast___redArg(v_pos_1063_);
lean_dec(v_pos_1063_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast(lean_object* v_s_1065_, lean_object* v_t_1066_, lean_object* v_pos_1067_, lean_object* v_h_1068_){
_start:
{
lean_inc(v_pos_1067_);
return v_pos_1067_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_cast___boxed(lean_object* v_s_1069_, lean_object* v_t_1070_, lean_object* v_pos_1071_, lean_object* v_h_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l_String_Pos_cast(v_s_1069_, v_t_1070_, v_pos_1071_, v_h_1072_);
lean_dec(v_pos_1071_);
lean_dec_ref(v_t_1070_);
lean_dec_ref(v_s_1069_);
return v_res_1073_;
}
}
LEAN_EXPORT uint32_t l_String_Pos_Raw_utf8GetAux(lean_object* v_x_1074_, lean_object* v_x_1075_, lean_object* v_x_1076_){
_start:
{
if (lean_obj_tag(v_x_1074_) == 0)
{
uint32_t v___x_1077_; 
lean_dec(v_x_1075_);
v___x_1077_ = 65;
return v___x_1077_;
}
else
{
lean_object* v_head_1078_; lean_object* v_tail_1079_; lean_object* v___y_1081_; uint8_t v_decide_1084_; 
v_head_1078_ = lean_ctor_get(v_x_1074_, 0);
v_tail_1079_ = lean_ctor_get(v_x_1074_, 1);
v_decide_1084_ = lean_nat_dec_eq(v_x_1075_, v_x_1076_);
if (v_decide_1084_ == 0)
{
uint32_t v___x_1085_; uint32_t v___x_1086_; uint8_t v___x_1087_; 
v___x_1085_ = 127;
v___x_1086_ = lean_unbox_uint32(v_head_1078_);
v___x_1087_ = lean_uint32_dec_le(v___x_1086_, v___x_1085_);
if (v___x_1087_ == 0)
{
uint32_t v___x_1088_; uint32_t v___x_1089_; uint8_t v___x_1090_; 
v___x_1088_ = 2047;
v___x_1089_ = lean_unbox_uint32(v_head_1078_);
v___x_1090_ = lean_uint32_dec_le(v___x_1089_, v___x_1088_);
if (v___x_1090_ == 0)
{
uint32_t v___x_1091_; uint32_t v___x_1092_; uint8_t v___x_1093_; 
v___x_1091_ = 65535;
v___x_1092_ = lean_unbox_uint32(v_head_1078_);
v___x_1093_ = lean_uint32_dec_le(v___x_1092_, v___x_1091_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_unsigned_to_nat(4u);
v___y_1081_ = v___x_1094_;
goto v___jp_1080_;
}
else
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_unsigned_to_nat(3u);
v___y_1081_ = v___x_1095_;
goto v___jp_1080_;
}
}
else
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_unsigned_to_nat(2u);
v___y_1081_ = v___x_1096_;
goto v___jp_1080_;
}
}
else
{
lean_object* v___x_1097_; 
v___x_1097_ = lean_unsigned_to_nat(1u);
v___y_1081_ = v___x_1097_;
goto v___jp_1080_;
}
}
else
{
uint32_t v___x_1098_; 
lean_dec(v_x_1075_);
v___x_1098_ = lean_unbox_uint32(v_head_1078_);
return v___x_1098_;
}
v___jp_1080_:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_nat_add(v_x_1075_, v___y_1081_);
lean_dec(v_x_1075_);
v_x_1074_ = v_tail_1079_;
v_x_1075_ = v___x_1082_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux___boxed(lean_object* v_x_1099_, lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
uint32_t v_res_1102_; lean_object* v_r_1103_; 
v_res_1102_ = l_String_Pos_Raw_utf8GetAux(v_x_1099_, v_x_1100_, v_x_1101_);
lean_dec(v_x_1101_);
lean_dec(v_x_1099_);
v_r_1103_ = lean_box_uint32(v_res_1102_);
return v_r_1103_;
}
}
LEAN_EXPORT uint32_t l_String_utf8GetAux(lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_){
_start:
{
uint32_t v___x_1107_; 
v___x_1107_ = l_String_Pos_Raw_utf8GetAux(v_a_1104_, v_a_1105_, v_a_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux___boxed(lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_){
_start:
{
uint32_t v_res_1111_; lean_object* v_r_1112_; 
v_res_1111_ = l_String_utf8GetAux(v_a_1108_, v_a_1109_, v_a_1110_);
lean_dec(v_a_1110_);
lean_dec(v_a_1108_);
v_r_1112_ = lean_box_uint32(v_res_1111_);
return v_r_1112_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get___boxed(lean_object* v_s_1115_, lean_object* v_p_1116_){
_start:
{
uint32_t v_res_1117_; lean_object* v_r_1118_; 
v_res_1117_ = lean_string_utf8_get(v_s_1115_, v_p_1116_);
lean_dec(v_p_1116_);
lean_dec_ref(v_s_1115_);
v_r_1118_ = lean_box_uint32(v_res_1117_);
return v_r_1118_;
}
}
LEAN_EXPORT lean_object* l_String_get___boxed(lean_object* v_s_1121_, lean_object* v_p_1122_){
_start:
{
uint32_t v_res_1123_; lean_object* v_r_1124_; 
v_res_1123_ = lean_string_utf8_get(v_s_1121_, v_p_1122_);
lean_dec(v_p_1122_);
lean_dec_ref(v_s_1121_);
v_r_1124_ = lean_box_uint32(v_res_1123_);
return v_r_1124_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f(lean_object* v_x_1125_, lean_object* v_x_1126_, lean_object* v_x_1127_){
_start:
{
if (lean_obj_tag(v_x_1125_) == 0)
{
lean_object* v___x_1128_; 
lean_dec(v_x_1126_);
v___x_1128_ = lean_box(0);
return v___x_1128_;
}
else
{
lean_object* v_head_1129_; lean_object* v_tail_1130_; lean_object* v___y_1132_; uint8_t v_decide_1135_; 
v_head_1129_ = lean_ctor_get(v_x_1125_, 0);
v_tail_1130_ = lean_ctor_get(v_x_1125_, 1);
v_decide_1135_ = lean_nat_dec_eq(v_x_1126_, v_x_1127_);
if (v_decide_1135_ == 0)
{
uint32_t v___x_1136_; uint32_t v___x_1137_; uint8_t v___x_1138_; 
v___x_1136_ = 127;
v___x_1137_ = lean_unbox_uint32(v_head_1129_);
v___x_1138_ = lean_uint32_dec_le(v___x_1137_, v___x_1136_);
if (v___x_1138_ == 0)
{
uint32_t v___x_1139_; uint32_t v___x_1140_; uint8_t v___x_1141_; 
v___x_1139_ = 2047;
v___x_1140_ = lean_unbox_uint32(v_head_1129_);
v___x_1141_ = lean_uint32_dec_le(v___x_1140_, v___x_1139_);
if (v___x_1141_ == 0)
{
uint32_t v___x_1142_; uint32_t v___x_1143_; uint8_t v___x_1144_; 
v___x_1142_ = 65535;
v___x_1143_ = lean_unbox_uint32(v_head_1129_);
v___x_1144_ = lean_uint32_dec_le(v___x_1143_, v___x_1142_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; 
v___x_1145_ = lean_unsigned_to_nat(4u);
v___y_1132_ = v___x_1145_;
goto v___jp_1131_;
}
else
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_unsigned_to_nat(3u);
v___y_1132_ = v___x_1146_;
goto v___jp_1131_;
}
}
else
{
lean_object* v___x_1147_; 
v___x_1147_ = lean_unsigned_to_nat(2u);
v___y_1132_ = v___x_1147_;
goto v___jp_1131_;
}
}
else
{
lean_object* v___x_1148_; 
v___x_1148_ = lean_unsigned_to_nat(1u);
v___y_1132_ = v___x_1148_;
goto v___jp_1131_;
}
}
else
{
lean_object* v___x_1149_; 
lean_dec(v_x_1126_);
lean_inc(v_head_1129_);
v___x_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1149_, 0, v_head_1129_);
return v___x_1149_;
}
v___jp_1131_:
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_nat_add(v_x_1126_, v___y_1132_);
lean_dec(v_x_1126_);
v_x_1125_ = v_tail_1130_;
v_x_1126_ = v___x_1133_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8GetAux_x3f___boxed(lean_object* v_x_1150_, lean_object* v_x_1151_, lean_object* v_x_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_String_Pos_Raw_utf8GetAux_x3f(v_x_1150_, v_x_1151_, v_x_1152_);
lean_dec(v_x_1152_);
lean_dec(v_x_1150_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f(lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_String_Pos_Raw_utf8GetAux_x3f(v_a_1154_, v_a_1155_, v_a_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_String_utf8GetAux_x3f___boxed(lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_String_utf8GetAux_x3f(v_a_1158_, v_a_1159_, v_a_1160_);
lean_dec(v_a_1160_);
lean_dec(v_a_1158_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1164_, lean_object* v_a_00___x40___internal___hyg_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1164_, v_a_00___x40___internal___hyg_1165_);
lean_dec(v_a_00___x40___internal___hyg_1165_);
lean_dec_ref(v_a_00___x40___internal___hyg_1164_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_String_get_x3f___boxed(lean_object* v_a_00___x40___internal___hyg_1169_, lean_object* v_a_00___x40___internal___hyg_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = lean_string_utf8_get_opt(v_a_00___x40___internal___hyg_1169_, v_a_00___x40___internal___hyg_1170_);
lean_dec(v_a_00___x40___internal___hyg_1170_);
lean_dec_ref(v_a_00___x40___internal___hyg_1169_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x21___boxed(lean_object* v_s_1174_, lean_object* v_p_1175_){
_start:
{
uint32_t v_res_1176_; lean_object* v_r_1177_; 
v_res_1176_ = lean_string_utf8_get_bang(v_s_1174_, v_p_1175_);
lean_dec(v_p_1175_);
lean_dec_ref(v_s_1174_);
v_r_1177_ = lean_box_uint32(v_res_1176_);
return v_r_1177_;
}
}
LEAN_EXPORT lean_object* l_String_get_x21___boxed(lean_object* v_s_1180_, lean_object* v_p_1181_){
_start:
{
uint32_t v_res_1182_; lean_object* v_r_1183_; 
v_res_1182_ = lean_string_utf8_get_bang(v_s_1180_, v_p_1181_);
lean_dec(v_p_1181_);
lean_dec_ref(v_s_1180_);
v_r_1183_ = lean_box_uint32(v_res_1182_);
return v_r_1183_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux(uint32_t v_c_x27_1184_, lean_object* v_x_1185_, lean_object* v_x_1186_, lean_object* v_x_1187_){
_start:
{
if (lean_obj_tag(v_x_1185_) == 0)
{
return v_x_1185_;
}
else
{
lean_object* v_head_1188_; lean_object* v_tail_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1216_; 
v_head_1188_ = lean_ctor_get(v_x_1185_, 0);
v_tail_1189_ = lean_ctor_get(v_x_1185_, 1);
v_isSharedCheck_1216_ = !lean_is_exclusive(v_x_1185_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1191_ = v_x_1185_;
v_isShared_1192_ = v_isSharedCheck_1216_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_tail_1189_);
lean_inc(v_head_1188_);
lean_dec(v_x_1185_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1216_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___y_1194_; uint8_t v_decide_1200_; 
v_decide_1200_ = lean_nat_dec_eq(v_x_1186_, v_x_1187_);
if (v_decide_1200_ == 0)
{
uint32_t v___x_1201_; uint32_t v___x_1202_; uint8_t v___x_1203_; 
v___x_1201_ = 127;
v___x_1202_ = lean_unbox_uint32(v_head_1188_);
v___x_1203_ = lean_uint32_dec_le(v___x_1202_, v___x_1201_);
if (v___x_1203_ == 0)
{
uint32_t v___x_1204_; uint32_t v___x_1205_; uint8_t v___x_1206_; 
v___x_1204_ = 2047;
v___x_1205_ = lean_unbox_uint32(v_head_1188_);
v___x_1206_ = lean_uint32_dec_le(v___x_1205_, v___x_1204_);
if (v___x_1206_ == 0)
{
uint32_t v___x_1207_; uint32_t v___x_1208_; uint8_t v___x_1209_; 
v___x_1207_ = 65535;
v___x_1208_ = lean_unbox_uint32(v_head_1188_);
v___x_1209_ = lean_uint32_dec_le(v___x_1208_, v___x_1207_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_unsigned_to_nat(4u);
v___y_1194_ = v___x_1210_;
goto v___jp_1193_;
}
else
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_unsigned_to_nat(3u);
v___y_1194_ = v___x_1211_;
goto v___jp_1193_;
}
}
else
{
lean_object* v___x_1212_; 
v___x_1212_ = lean_unsigned_to_nat(2u);
v___y_1194_ = v___x_1212_;
goto v___jp_1193_;
}
}
else
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_unsigned_to_nat(1u);
v___y_1194_ = v___x_1213_;
goto v___jp_1193_;
}
}
else
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_del_object(v___x_1191_);
lean_dec(v_head_1188_);
v___x_1214_ = lean_box_uint32(v_c_x27_1184_);
v___x_1215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v_tail_1189_);
return v___x_1215_;
}
v___jp_1193_:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1195_ = lean_nat_add(v_x_1186_, v___y_1194_);
v___x_1196_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1184_, v_tail_1189_, v___x_1195_, v_x_1187_);
lean_dec(v___x_1195_);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 1, v___x_1196_);
v___x_1198_ = v___x_1191_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_head_1188_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v___x_1196_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8SetAux___boxed(lean_object* v_c_x27_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_, lean_object* v_x_1220_){
_start:
{
uint32_t v_c_x27_boxed_1221_; lean_object* v_res_1222_; 
v_c_x27_boxed_1221_ = lean_unbox_uint32(v_c_x27_1217_);
lean_dec(v_c_x27_1217_);
v_res_1222_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_boxed_1221_, v_x_1218_, v_x_1219_, v_x_1220_);
lean_dec(v_x_1220_);
lean_dec(v_x_1219_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux(uint32_t v_c_x27_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_String_Pos_Raw_utf8SetAux(v_c_x27_1223_, v_a_1224_, v_a_1225_, v_a_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_String_utf8SetAux___boxed(lean_object* v_c_x27_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
uint32_t v_c_x27_boxed_1232_; lean_object* v_res_1233_; 
v_c_x27_boxed_1232_ = lean_unbox_uint32(v_c_x27_1228_);
lean_dec(v_c_x27_1228_);
v_res_1233_ = l_String_utf8SetAux(v_c_x27_boxed_1232_, v_a_1229_, v_a_1230_, v_a_1231_);
lean_dec(v_a_1231_);
lean_dec(v_a_1230_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg(lean_object* v_s_1234_, lean_object* v_pos_1235_){
_start:
{
lean_object* v_str_1236_; lean_object* v_startInclusive_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v_str_1236_ = lean_ctor_get(v_s_1234_, 0);
v_startInclusive_1237_ = lean_ctor_get(v_s_1234_, 1);
v___x_1238_ = lean_nat_add(v_startInclusive_1237_, v_pos_1235_);
v___x_1239_ = lean_string_utf8_next_fast(v_str_1236_, v___x_1238_);
lean_dec(v___x_1238_);
v___x_1240_ = lean_nat_sub(v___x_1239_, v_startInclusive_1237_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___redArg___boxed(lean_object* v_s_1241_, lean_object* v_pos_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_String_Slice_Pos_nextFast___redArg(v_s_1241_, v_pos_1242_);
lean_dec(v_pos_1242_);
lean_dec_ref(v_s_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast(lean_object* v_s_1244_, lean_object* v_pos_1245_, lean_object* v_h_1246_){
_start:
{
lean_object* v_str_1247_; lean_object* v_startInclusive_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v_str_1247_ = lean_ctor_get(v_s_1244_, 0);
v_startInclusive_1248_ = lean_ctor_get(v_s_1244_, 1);
v___x_1249_ = lean_nat_add(v_startInclusive_1248_, v_pos_1245_);
v___x_1250_ = lean_string_utf8_next_fast(v_str_1247_, v___x_1249_);
lean_dec(v___x_1249_);
v___x_1251_ = lean_nat_sub(v___x_1250_, v_startInclusive_1248_);
return v___x_1251_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextFast___boxed(lean_object* v_s_1252_, lean_object* v_pos_1253_, lean_object* v_h_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_String_Slice_Pos_nextFast(v_s_1252_, v_pos_1253_, v_h_1254_);
lean_dec(v_pos_1253_);
lean_dec_ref(v_s_1252_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f(lean_object* v_s_1256_, lean_object* v_pos_1257_){
_start:
{
lean_object* v_str_1258_; lean_object* v_startInclusive_1259_; lean_object* v_endExclusive_1260_; lean_object* v___x_1261_; uint8_t v_decide_1262_; 
v_str_1258_ = lean_ctor_get(v_s_1256_, 0);
v_startInclusive_1259_ = lean_ctor_get(v_s_1256_, 1);
v_endExclusive_1260_ = lean_ctor_get(v_s_1256_, 2);
v___x_1261_ = lean_nat_sub(v_endExclusive_1260_, v_startInclusive_1259_);
v_decide_1262_ = lean_nat_dec_eq(v_pos_1257_, v___x_1261_);
lean_dec(v___x_1261_);
if (v_decide_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1263_ = lean_nat_add(v_startInclusive_1259_, v_pos_1257_);
v___x_1264_ = lean_string_utf8_next_fast(v_str_1258_, v___x_1263_);
lean_dec(v___x_1263_);
v___x_1265_ = lean_nat_sub(v___x_1264_, v_startInclusive_1259_);
v___x_1266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1265_);
return v___x_1266_;
}
else
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_box(0);
return v___x_1267_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x3f___boxed(lean_object* v_s_1268_, lean_object* v_pos_1269_){
_start:
{
lean_object* v_res_1270_; 
v_res_1270_ = l_String_Slice_Pos_next_x3f(v_s_1268_, v_pos_1269_);
lean_dec(v_pos_1269_);
lean_dec_ref(v_s_1268_);
return v_res_1270_;
}
}
static lean_object* _init_l_String_Slice_Pos_next_x21___closed__2(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1273_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__1));
v___x_1274_ = lean_unsigned_to_nat(29u);
v___x_1275_ = lean_unsigned_to_nat(2077u);
v___x_1276_ = ((lean_object*)(l_String_Slice_Pos_next_x21___closed__0));
v___x_1277_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1278_ = l_mkPanicMessageWithDecl(v___x_1277_, v___x_1276_, v___x_1275_, v___x_1274_, v___x_1273_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21(lean_object* v_s_1279_, lean_object* v_pos_1280_){
_start:
{
lean_object* v_str_1281_; lean_object* v_startInclusive_1282_; lean_object* v_endExclusive_1283_; lean_object* v___x_1284_; uint8_t v_decide_1285_; 
v_str_1281_ = lean_ctor_get(v_s_1279_, 0);
v_startInclusive_1282_ = lean_ctor_get(v_s_1279_, 1);
v_endExclusive_1283_ = lean_ctor_get(v_s_1279_, 2);
v___x_1284_ = lean_nat_sub(v_endExclusive_1283_, v_startInclusive_1282_);
v_decide_1285_ = lean_nat_dec_eq(v_pos_1280_, v___x_1284_);
lean_dec(v___x_1284_);
if (v_decide_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1286_ = lean_nat_add(v_startInclusive_1282_, v_pos_1280_);
v___x_1287_ = lean_string_utf8_next_fast(v_str_1281_, v___x_1286_);
lean_dec(v___x_1286_);
v___x_1288_ = lean_nat_sub(v___x_1287_, v_startInclusive_1282_);
return v___x_1288_;
}
else
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = lean_obj_once(&l_String_Slice_Pos_next_x21___closed__2, &l_String_Slice_Pos_next_x21___closed__2_once, _init_l_String_Slice_Pos_next_x21___closed__2);
v___x_1290_ = l_panic___at___00String_Slice_pos_x21_spec__0___redArg(v___x_1289_);
return v___x_1290_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_next_x21___boxed(lean_object* v_s_1291_, lean_object* v_pos_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l_String_Slice_Pos_next_x21(v_s_1291_, v_pos_1292_);
lean_dec(v_pos_1292_);
lean_dec_ref(v_s_1291_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f(lean_object* v_s_1294_, lean_object* v_pos_1295_){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_string_utf8_byte_size(v_s_1294_);
v___x_1298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1298_, 0, v_s_1294_);
lean_ctor_set(v___x_1298_, 1, v___x_1296_);
lean_ctor_set(v___x_1298_, 2, v___x_1297_);
v___x_1299_ = l_String_Slice_Pos_next_x3f(v___x_1298_, v_pos_1295_);
lean_dec_ref_known(v___x_1298_, 3);
if (lean_obj_tag(v___x_1299_) == 0)
{
lean_object* v___x_1300_; 
v___x_1300_ = lean_box(0);
return v___x_1300_;
}
else
{
lean_object* v_val_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
v_val_1301_ = lean_ctor_get(v___x_1299_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1303_ = v___x_1299_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_val_1301_);
lean_dec(v___x_1299_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_val_1301_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x3f___boxed(lean_object* v_s_1309_, lean_object* v_pos_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_String_Pos_next_x3f(v_s_1309_, v_pos_1310_);
lean_dec(v_pos_1310_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21(lean_object* v_s_1312_, lean_object* v_pos_1313_){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v___x_1314_ = lean_unsigned_to_nat(0u);
v___x_1315_ = lean_string_utf8_byte_size(v_s_1312_);
v___x_1316_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1316_, 0, v_s_1312_);
lean_ctor_set(v___x_1316_, 1, v___x_1314_);
lean_ctor_set(v___x_1316_, 2, v___x_1315_);
v___x_1317_ = l_String_Slice_Pos_next_x21(v___x_1316_, v_pos_1313_);
lean_dec_ref_known(v___x_1316_, 3);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_next_x21___boxed(lean_object* v_s_1318_, lean_object* v_pos_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_String_Pos_next_x21(v_s_1318_, v_pos_1319_);
lean_dec(v_pos_1319_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_String_sliceTo(lean_object* v_s_1321_, lean_object* v_p_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_unsigned_to_nat(0u);
v___x_1324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1324_, 0, v_s_1321_);
lean_ctor_set(v___x_1324_, 1, v___x_1323_);
lean_ctor_set(v___x_1324_, 2, v_p_1322_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_String_replaceEnd(lean_object* v_s_1325_, lean_object* v_p_1326_){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1328_, 0, v_s_1325_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
lean_ctor_set(v___x_1328_, 2, v_p_1326_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_String_sliceFrom(lean_object* v_s_1329_, lean_object* v_p_1330_){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_string_utf8_byte_size(v_s_1329_);
v___x_1332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1332_, 0, v_s_1329_);
lean_ctor_set(v___x_1332_, 1, v_p_1330_);
lean_ctor_set(v___x_1332_, 2, v___x_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStart(lean_object* v_s_1333_, lean_object* v_p_1334_){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = lean_string_utf8_byte_size(v_s_1333_);
v___x_1336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1336_, 0, v_s_1333_);
lean_ctor_set(v___x_1336_, 1, v_p_1334_);
lean_ctor_set(v___x_1336_, 2, v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_String_slice___redArg(lean_object* v_s_1337_, lean_object* v_startInclusive_1338_, lean_object* v_endExclusive_1339_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1340_, 0, v_s_1337_);
lean_ctor_set(v___x_1340_, 1, v_startInclusive_1338_);
lean_ctor_set(v___x_1340_, 2, v_endExclusive_1339_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_String_slice(lean_object* v_s_1341_, lean_object* v_startInclusive_1342_, lean_object* v_endExclusive_1343_, lean_object* v_h_1344_){
_start:
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1345_, 0, v_s_1341_);
lean_ctor_set(v___x_1345_, 1, v_startInclusive_1342_);
lean_ctor_set(v___x_1345_, 2, v_endExclusive_1343_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x3f(lean_object* v_s_1346_, lean_object* v_startInclusive_1347_, lean_object* v_endExclusive_1348_){
_start:
{
uint8_t v___x_1349_; 
v___x_1349_ = lean_nat_dec_le(v_startInclusive_1347_, v_endExclusive_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; 
lean_dec(v_endExclusive_1348_);
lean_dec(v_startInclusive_1347_);
lean_dec_ref(v_s_1346_);
v___x_1350_ = lean_box(0);
return v___x_1350_;
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1351_, 0, v_s_1346_);
lean_ctor_set(v___x_1351_, 1, v_startInclusive_1347_);
lean_ctor_set(v___x_1351_, 2, v_endExclusive_1348_);
v___x_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1351_);
return v___x_1352_;
}
}
}
LEAN_EXPORT lean_object* l_String_slice_x21(lean_object* v_s_1353_, lean_object* v_p_u2081_1354_, lean_object* v_p_u2082_1355_){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = lean_unsigned_to_nat(0u);
v___x_1357_ = lean_string_utf8_byte_size(v_s_1353_);
v___x_1358_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1358_, 0, v_s_1353_);
lean_ctor_set(v___x_1358_, 1, v___x_1356_);
lean_ctor_set(v___x_1358_, 2, v___x_1357_);
v___x_1359_ = l_String_Slice_slice_x21(v___x_1358_, v_p_u2081_1354_, v_p_u2082_1355_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_String_slice_x21___boxed(lean_object* v_s_1360_, lean_object* v_p_u2081_1361_, lean_object* v_p_u2082_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_String_slice_x21(v_s_1360_, v_p_u2081_1361_, v_p_u2082_1362_);
lean_dec(v_p_u2082_1362_);
lean_dec(v_p_u2081_1361_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21(lean_object* v_s_1364_, lean_object* v_p_u2081_1365_, lean_object* v_p_u2082_1366_){
_start:
{
lean_object* v___x_1367_; 
v___x_1367_ = l_String_slice_x21(v_s_1364_, v_p_u2081_1365_, v_p_u2082_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_String_replaceStartEnd_x21___boxed(lean_object* v_s_1368_, lean_object* v_p_u2081_1369_, lean_object* v_p_u2082_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_String_replaceStartEnd_x21(v_s_1368_, v_p_u2081_1369_, v_p_u2082_1370_);
lean_dec(v_p_u2082_1370_);
lean_dec(v_p_u2081_1369_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg(lean_object* v_p_u2080_1372_, lean_object* v_pos_1373_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_nat_add(v_p_u2080_1372_, v_pos_1373_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___redArg___boxed(lean_object* v_p_u2080_1375_, lean_object* v_pos_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_String_Pos_ofSliceFrom___redArg(v_p_u2080_1375_, v_pos_1376_);
lean_dec(v_pos_1376_);
lean_dec(v_p_u2080_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom(lean_object* v_s_1378_, lean_object* v_p_u2080_1379_, lean_object* v_pos_1380_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_nat_add(v_p_u2080_1379_, v_pos_1380_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceFrom___boxed(lean_object* v_s_1382_, lean_object* v_p_u2080_1383_, lean_object* v_pos_1384_){
_start:
{
lean_object* v_res_1385_; 
v_res_1385_ = l_String_Pos_ofSliceFrom(v_s_1382_, v_p_u2080_1383_, v_pos_1384_);
lean_dec(v_pos_1384_);
lean_dec(v_p_u2080_1383_);
lean_dec_ref(v_s_1382_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg(lean_object* v_p_u2080_1386_, lean_object* v_pos_1387_){
_start:
{
lean_object* v___x_1388_; 
v___x_1388_ = lean_nat_add(v_p_u2080_1386_, v_pos_1387_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___redArg___boxed(lean_object* v_p_u2080_1389_, lean_object* v_pos_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_String_Pos_ofReplaceStart___redArg(v_p_u2080_1389_, v_pos_1390_);
lean_dec(v_pos_1390_);
lean_dec(v_p_u2080_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart(lean_object* v_s_1392_, lean_object* v_p_u2080_1393_, lean_object* v_pos_1394_){
_start:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_nat_add(v_p_u2080_1393_, v_pos_1394_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceStart___boxed(lean_object* v_s_1396_, lean_object* v_p_u2080_1397_, lean_object* v_pos_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_String_Pos_ofReplaceStart(v_s_1396_, v_p_u2080_1397_, v_pos_1398_);
lean_dec(v_pos_1398_);
lean_dec(v_p_u2080_1397_);
lean_dec_ref(v_s_1396_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg(lean_object* v_p_u2080_1400_, lean_object* v_pos_1401_){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = lean_nat_sub(v_pos_1401_, v_p_u2080_1400_);
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___redArg___boxed(lean_object* v_p_u2080_1403_, lean_object* v_pos_1404_){
_start:
{
lean_object* v_res_1405_; 
v_res_1405_ = l_String_Pos_sliceFrom___redArg(v_p_u2080_1403_, v_pos_1404_);
lean_dec(v_pos_1404_);
lean_dec(v_p_u2080_1403_);
return v_res_1405_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom(lean_object* v_s_1406_, lean_object* v_p_u2080_1407_, lean_object* v_pos_1408_, lean_object* v_h_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_nat_sub(v_pos_1408_, v_p_u2080_1407_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceFrom___boxed(lean_object* v_s_1411_, lean_object* v_p_u2080_1412_, lean_object* v_pos_1413_, lean_object* v_h_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l_String_Pos_sliceFrom(v_s_1411_, v_p_u2080_1412_, v_pos_1413_, v_h_1414_);
lean_dec(v_pos_1413_);
lean_dec(v_p_u2080_1412_);
lean_dec_ref(v_s_1411_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg(lean_object* v_p_u2080_1416_, lean_object* v_pos_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = lean_nat_sub(v_pos_1417_, v_p_u2080_1416_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___redArg___boxed(lean_object* v_p_u2080_1419_, lean_object* v_pos_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_String_Pos_toReplaceStart___redArg(v_p_u2080_1419_, v_pos_1420_);
lean_dec(v_pos_1420_);
lean_dec(v_p_u2080_1419_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart(lean_object* v_s_1422_, lean_object* v_p_u2080_1423_, lean_object* v_pos_1424_, lean_object* v_h_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = lean_nat_sub(v_pos_1424_, v_p_u2080_1423_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceStart___boxed(lean_object* v_s_1427_, lean_object* v_p_u2080_1428_, lean_object* v_pos_1429_, lean_object* v_h_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_String_Pos_toReplaceStart(v_s_1427_, v_p_u2080_1428_, v_pos_1429_, v_h_1430_);
lean_dec(v_pos_1429_);
lean_dec(v_p_u2080_1428_);
lean_dec_ref(v_s_1427_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg(lean_object* v_pos_1432_){
_start:
{
lean_inc(v_pos_1432_);
return v_pos_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___redArg___boxed(lean_object* v_pos_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_String_Pos_ofSliceTo___redArg(v_pos_1433_);
lean_dec(v_pos_1433_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo(lean_object* v_s_1435_, lean_object* v_p_u2080_1436_, lean_object* v_pos_1437_){
_start:
{
lean_inc(v_pos_1437_);
return v_pos_1437_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSliceTo___boxed(lean_object* v_s_1438_, lean_object* v_p_u2080_1439_, lean_object* v_pos_1440_){
_start:
{
lean_object* v_res_1441_; 
v_res_1441_ = l_String_Pos_ofSliceTo(v_s_1438_, v_p_u2080_1439_, v_pos_1440_);
lean_dec(v_pos_1440_);
lean_dec(v_p_u2080_1439_);
lean_dec_ref(v_s_1438_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg(lean_object* v_pos_1442_){
_start:
{
lean_inc(v_pos_1442_);
return v_pos_1442_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___redArg___boxed(lean_object* v_pos_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_String_Pos_ofReplaceEnd___redArg(v_pos_1443_);
lean_dec(v_pos_1443_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd(lean_object* v_s_1445_, lean_object* v_p_u2080_1446_, lean_object* v_pos_1447_){
_start:
{
lean_inc(v_pos_1447_);
return v_pos_1447_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofReplaceEnd___boxed(lean_object* v_s_1448_, lean_object* v_p_u2080_1449_, lean_object* v_pos_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_String_Pos_ofReplaceEnd(v_s_1448_, v_p_u2080_1449_, v_pos_1450_);
lean_dec(v_pos_1450_);
lean_dec(v_p_u2080_1449_);
lean_dec_ref(v_s_1448_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg(lean_object* v_pos_1452_){
_start:
{
lean_inc(v_pos_1452_);
return v_pos_1452_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___redArg___boxed(lean_object* v_pos_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_String_Pos_sliceTo___redArg(v_pos_1453_);
lean_dec(v_pos_1453_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo(lean_object* v_s_1455_, lean_object* v_p_u2080_1456_, lean_object* v_pos_1457_, lean_object* v_h_1458_){
_start:
{
lean_inc(v_pos_1457_);
return v_pos_1457_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceTo___boxed(lean_object* v_s_1459_, lean_object* v_p_u2080_1460_, lean_object* v_pos_1461_, lean_object* v_h_1462_){
_start:
{
lean_object* v_res_1463_; 
v_res_1463_ = l_String_Pos_sliceTo(v_s_1459_, v_p_u2080_1460_, v_pos_1461_, v_h_1462_);
lean_dec(v_pos_1461_);
lean_dec(v_p_u2080_1460_);
lean_dec_ref(v_s_1459_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg(lean_object* v_pos_1464_){
_start:
{
lean_inc(v_pos_1464_);
return v_pos_1464_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___redArg___boxed(lean_object* v_pos_1465_){
_start:
{
lean_object* v_res_1466_; 
v_res_1466_ = l_String_Pos_toReplaceEnd___redArg(v_pos_1465_);
lean_dec(v_pos_1465_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd(lean_object* v_s_1467_, lean_object* v_p_u2080_1468_, lean_object* v_pos_1469_, lean_object* v_h_1470_){
_start:
{
lean_inc(v_pos_1469_);
return v_pos_1469_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_toReplaceEnd___boxed(lean_object* v_s_1471_, lean_object* v_p_u2080_1472_, lean_object* v_pos_1473_, lean_object* v_h_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_String_Pos_toReplaceEnd(v_s_1471_, v_p_u2080_1472_, v_pos_1473_, v_h_1474_);
lean_dec(v_pos_1473_);
lean_dec(v_p_u2080_1472_);
lean_dec_ref(v_s_1471_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg(lean_object* v_p_u2080_1476_, lean_object* v_pos_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = lean_nat_add(v_p_u2080_1476_, v_pos_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1479_, lean_object* v_pos_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_String_Slice_Pos_ofSlice___redArg(v_p_u2080_1479_, v_pos_1480_);
lean_dec(v_pos_1480_);
lean_dec(v_p_u2080_1479_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice(lean_object* v_s_1482_, lean_object* v_p_u2080_1483_, lean_object* v_p_u2081_1484_, lean_object* v_h_1485_, lean_object* v_pos_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_nat_add(v_p_u2080_1483_, v_pos_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice___boxed(lean_object* v_s_1488_, lean_object* v_p_u2080_1489_, lean_object* v_p_u2081_1490_, lean_object* v_h_1491_, lean_object* v_pos_1492_){
_start:
{
lean_object* v_res_1493_; 
v_res_1493_ = l_String_Slice_Pos_ofSlice(v_s_1488_, v_p_u2080_1489_, v_p_u2081_1490_, v_h_1491_, v_pos_1492_);
lean_dec(v_pos_1492_);
lean_dec(v_p_u2081_1490_);
lean_dec(v_p_u2080_1489_);
lean_dec_ref(v_s_1488_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg(lean_object* v_p_u2080_1494_, lean_object* v_pos_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_nat_add(v_p_u2080_1494_, v_pos_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___redArg___boxed(lean_object* v_p_u2080_1497_, lean_object* v_pos_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_String_Pos_ofSlice___redArg(v_p_u2080_1497_, v_pos_1498_);
lean_dec(v_pos_1498_);
lean_dec(v_p_u2080_1497_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice(lean_object* v_s_1500_, lean_object* v_p_u2080_1501_, lean_object* v_p_u2081_1502_, lean_object* v_h_1503_, lean_object* v_pos_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = lean_nat_add(v_p_u2080_1501_, v_pos_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice___boxed(lean_object* v_s_1506_, lean_object* v_p_u2080_1507_, lean_object* v_p_u2081_1508_, lean_object* v_h_1509_, lean_object* v_pos_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_String_Pos_ofSlice(v_s_1506_, v_p_u2080_1507_, v_p_u2081_1508_, v_h_1509_, v_pos_1510_);
lean_dec(v_pos_1510_);
lean_dec(v_p_u2081_1508_);
lean_dec(v_p_u2080_1507_);
lean_dec_ref(v_s_1506_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg(lean_object* v_pos_1512_, lean_object* v_p_u2080_1513_){
_start:
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_nat_sub(v_pos_1512_, v_p_u2080_1513_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___redArg___boxed(lean_object* v_pos_1515_, lean_object* v_p_u2080_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_String_Slice_Pos_slice___redArg(v_pos_1515_, v_p_u2080_1516_);
lean_dec(v_p_u2080_1516_);
lean_dec(v_pos_1515_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice(lean_object* v_s_1518_, lean_object* v_pos_1519_, lean_object* v_p_u2080_1520_, lean_object* v_p_u2081_1521_, lean_object* v_h_u2081_1522_, lean_object* v_h_u2082_1523_){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_nat_sub(v_pos_1519_, v_p_u2080_1520_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice___boxed(lean_object* v_s_1525_, lean_object* v_pos_1526_, lean_object* v_p_u2080_1527_, lean_object* v_p_u2081_1528_, lean_object* v_h_u2081_1529_, lean_object* v_h_u2082_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l_String_Slice_Pos_slice(v_s_1525_, v_pos_1526_, v_p_u2080_1527_, v_p_u2081_1528_, v_h_u2081_1529_, v_h_u2082_1530_);
lean_dec(v_p_u2081_1528_);
lean_dec(v_p_u2080_1527_);
lean_dec(v_pos_1526_);
lean_dec_ref(v_s_1525_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg(lean_object* v_pos_1532_, lean_object* v_p_u2080_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_nat_sub(v_pos_1532_, v_p_u2080_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___redArg___boxed(lean_object* v_pos_1535_, lean_object* v_p_u2080_1536_){
_start:
{
lean_object* v_res_1537_; 
v_res_1537_ = l_String_Pos_slice___redArg(v_pos_1535_, v_p_u2080_1536_);
lean_dec(v_p_u2080_1536_);
lean_dec(v_pos_1535_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice(lean_object* v_s_1538_, lean_object* v_pos_1539_, lean_object* v_p_u2080_1540_, lean_object* v_p_u2081_1541_, lean_object* v_h_u2081_1542_, lean_object* v_h_u2082_1543_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_nat_sub(v_pos_1539_, v_p_u2080_1540_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice___boxed(lean_object* v_s_1545_, lean_object* v_pos_1546_, lean_object* v_p_u2080_1547_, lean_object* v_p_u2081_1548_, lean_object* v_h_u2081_1549_, lean_object* v_h_u2082_1550_){
_start:
{
lean_object* v_res_1551_; 
v_res_1551_ = l_String_Pos_slice(v_s_1545_, v_pos_1546_, v_p_u2080_1547_, v_p_u2081_1548_, v_h_u2081_1549_, v_h_u2082_1550_);
lean_dec(v_p_u2081_1548_);
lean_dec(v_p_u2080_1547_);
lean_dec(v_pos_1546_);
lean_dec_ref(v_s_1545_);
return v_res_1551_;
}
}
static lean_object* _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2(void){
_start:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1554_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__1));
v___x_1555_ = lean_unsigned_to_nat(4u);
v___x_1556_ = lean_unsigned_to_nat(2629u);
v___x_1557_ = ((lean_object*)(l_String_Slice_Pos_sliceOrPanic___redArg___closed__0));
v___x_1558_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1559_ = l_mkPanicMessageWithDecl(v___x_1558_, v___x_1557_, v___x_1556_, v___x_1555_, v___x_1554_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg(lean_object* v_pos_1560_, lean_object* v_p_u2080_1561_, lean_object* v_p_u2081_1562_){
_start:
{
uint8_t v___x_1567_; 
v___x_1567_ = lean_nat_dec_le(v_p_u2080_1561_, v_pos_1560_);
if (v___x_1567_ == 0)
{
goto v___jp_1563_;
}
else
{
uint8_t v___x_1568_; 
v___x_1568_ = lean_nat_dec_le(v_pos_1560_, v_p_u2081_1562_);
if (v___x_1568_ == 0)
{
goto v___jp_1563_;
}
else
{
lean_object* v___x_1569_; 
v___x_1569_ = lean_nat_sub(v_pos_1560_, v_p_u2080_1561_);
return v___x_1569_;
}
}
v___jp_1563_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1564_ = lean_unsigned_to_nat(0u);
v___x_1565_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1566_ = l_panic___redArg(v___x_1564_, v___x_1565_);
return v___x_1566_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1570_, lean_object* v_p_u2080_1571_, lean_object* v_p_u2081_1572_){
_start:
{
lean_object* v_res_1573_; 
v_res_1573_ = l_String_Slice_Pos_sliceOrPanic___redArg(v_pos_1570_, v_p_u2080_1571_, v_p_u2081_1572_);
lean_dec(v_p_u2081_1572_);
lean_dec(v_p_u2080_1571_);
lean_dec(v_pos_1570_);
return v_res_1573_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic(lean_object* v_s_1574_, lean_object* v_pos_1575_, lean_object* v_p_u2080_1576_, lean_object* v_p_u2081_1577_, lean_object* v_h_1578_){
_start:
{
uint8_t v___x_1583_; 
v___x_1583_ = lean_nat_dec_le(v_p_u2080_1576_, v_pos_1575_);
if (v___x_1583_ == 0)
{
goto v___jp_1579_;
}
else
{
uint8_t v___x_1584_; 
v___x_1584_ = lean_nat_dec_le(v_pos_1575_, v_p_u2081_1577_);
if (v___x_1584_ == 0)
{
goto v___jp_1579_;
}
else
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_nat_sub(v_pos_1575_, v_p_u2080_1576_);
return v___x_1585_;
}
}
v___jp_1579_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1580_ = lean_unsigned_to_nat(0u);
v___x_1581_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1582_ = l_panic___redArg(v___x_1580_, v___x_1581_);
return v___x_1582_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_sliceOrPanic___boxed(lean_object* v_s_1586_, lean_object* v_pos_1587_, lean_object* v_p_u2080_1588_, lean_object* v_p_u2081_1589_, lean_object* v_h_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_String_Slice_Pos_sliceOrPanic(v_s_1586_, v_pos_1587_, v_p_u2080_1588_, v_p_u2081_1589_, v_h_1590_);
lean_dec(v_p_u2081_1589_);
lean_dec(v_p_u2080_1588_);
lean_dec(v_pos_1587_);
lean_dec_ref(v_s_1586_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg(lean_object* v_pos_1592_, lean_object* v_p_u2080_1593_, lean_object* v_p_u2081_1594_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = lean_nat_dec_le(v_p_u2080_1593_, v_pos_1592_);
if (v___x_1599_ == 0)
{
goto v___jp_1595_;
}
else
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_le(v_pos_1592_, v_p_u2081_1594_);
if (v___x_1600_ == 0)
{
goto v___jp_1595_;
}
else
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_nat_sub(v_pos_1592_, v_p_u2080_1593_);
return v___x_1601_;
}
}
v___jp_1595_:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1596_ = lean_unsigned_to_nat(0u);
v___x_1597_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1598_ = l_panic___redArg(v___x_1596_, v___x_1597_);
return v___x_1598_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___redArg___boxed(lean_object* v_pos_1602_, lean_object* v_p_u2080_1603_, lean_object* v_p_u2081_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_String_Pos_sliceOrPanic___redArg(v_pos_1602_, v_p_u2080_1603_, v_p_u2081_1604_);
lean_dec(v_p_u2081_1604_);
lean_dec(v_p_u2080_1603_);
lean_dec(v_pos_1602_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic(lean_object* v_s_1606_, lean_object* v_pos_1607_, lean_object* v_p_u2080_1608_, lean_object* v_p_u2081_1609_, lean_object* v_h_1610_){
_start:
{
uint8_t v___x_1615_; 
v___x_1615_ = lean_nat_dec_le(v_p_u2080_1608_, v_pos_1607_);
if (v___x_1615_ == 0)
{
goto v___jp_1611_;
}
else
{
uint8_t v___x_1616_; 
v___x_1616_ = lean_nat_dec_le(v_pos_1607_, v_p_u2081_1609_);
if (v___x_1616_ == 0)
{
goto v___jp_1611_;
}
else
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_nat_sub(v_pos_1607_, v_p_u2080_1608_);
return v___x_1617_;
}
}
v___jp_1611_:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = lean_unsigned_to_nat(0u);
v___x_1613_ = lean_obj_once(&l_String_Slice_Pos_sliceOrPanic___redArg___closed__2, &l_String_Slice_Pos_sliceOrPanic___redArg___closed__2_once, _init_l_String_Slice_Pos_sliceOrPanic___redArg___closed__2);
v___x_1614_ = l_panic___redArg(v___x_1612_, v___x_1613_);
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_sliceOrPanic___boxed(lean_object* v_s_1618_, lean_object* v_pos_1619_, lean_object* v_p_u2080_1620_, lean_object* v_p_u2081_1621_, lean_object* v_h_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_String_Pos_sliceOrPanic(v_s_1618_, v_pos_1619_, v_p_u2080_1620_, v_p_u2081_1621_, v_h_1622_);
lean_dec(v_p_u2081_1621_);
lean_dec(v_p_u2080_1620_);
lean_dec(v_pos_1619_);
lean_dec_ref(v_s_1618_);
return v_res_1623_;
}
}
static lean_object* _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1625_ = ((lean_object*)(l_String_Slice_slice_x21___closed__1));
v___x_1626_ = lean_unsigned_to_nat(4u);
v___x_1627_ = lean_unsigned_to_nat(2653u);
v___x_1628_ = ((lean_object*)(l_String_Slice_Pos_ofSlice_x21___redArg___closed__0));
v___x_1629_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1630_ = l_mkPanicMessageWithDecl(v___x_1629_, v___x_1628_, v___x_1627_, v___x_1626_, v___x_1625_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1631_, lean_object* v_p_u2081_1632_, lean_object* v_pos_1633_){
_start:
{
uint8_t v___x_1634_; 
v___x_1634_ = lean_nat_dec_le(v_p_u2080_1631_, v_p_u2081_1632_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1635_ = lean_unsigned_to_nat(0u);
v___x_1636_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1637_ = l_panic___redArg(v___x_1635_, v___x_1636_);
return v___x_1637_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_nat_add(v_p_u2080_1631_, v_pos_1633_);
return v___x_1638_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1639_, lean_object* v_p_u2081_1640_, lean_object* v_pos_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_String_Slice_Pos_ofSlice_x21___redArg(v_p_u2080_1639_, v_p_u2081_1640_, v_pos_1641_);
lean_dec(v_pos_1641_);
lean_dec(v_p_u2081_1640_);
lean_dec(v_p_u2080_1639_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21(lean_object* v_s_1643_, lean_object* v_p_u2080_1644_, lean_object* v_p_u2081_1645_, lean_object* v_pos_1646_){
_start:
{
uint8_t v___x_1647_; 
v___x_1647_ = lean_nat_dec_le(v_p_u2080_1644_, v_p_u2081_1645_);
if (v___x_1647_ == 0)
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = lean_unsigned_to_nat(0u);
v___x_1649_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1650_ = l_panic___redArg(v___x_1648_, v___x_1649_);
return v___x_1650_;
}
else
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_nat_add(v_p_u2080_1644_, v_pos_1646_);
return v___x_1651_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_ofSlice_x21___boxed(lean_object* v_s_1652_, lean_object* v_p_u2080_1653_, lean_object* v_p_u2081_1654_, lean_object* v_pos_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_String_Slice_Pos_ofSlice_x21(v_s_1652_, v_p_u2080_1653_, v_p_u2081_1654_, v_pos_1655_);
lean_dec(v_pos_1655_);
lean_dec(v_p_u2081_1654_);
lean_dec(v_p_u2080_1653_);
lean_dec_ref(v_s_1652_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg(lean_object* v_p_u2080_1657_, lean_object* v_p_u2081_1658_, lean_object* v_pos_1659_){
_start:
{
uint8_t v___x_1660_; 
v___x_1660_ = lean_nat_dec_le(v_p_u2080_1657_, v_p_u2081_1658_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1663_ = l_panic___redArg(v___x_1661_, v___x_1662_);
return v___x_1663_;
}
else
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_nat_add(v_p_u2080_1657_, v_pos_1659_);
return v___x_1664_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___redArg___boxed(lean_object* v_p_u2080_1665_, lean_object* v_p_u2081_1666_, lean_object* v_pos_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_String_Pos_ofSlice_x21___redArg(v_p_u2080_1665_, v_p_u2081_1666_, v_pos_1667_);
lean_dec(v_pos_1667_);
lean_dec(v_p_u2081_1666_);
lean_dec(v_p_u2080_1665_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21(lean_object* v_s_1669_, lean_object* v_p_u2080_1670_, lean_object* v_p_u2081_1671_, lean_object* v_pos_1672_){
_start:
{
uint8_t v___x_1673_; 
v___x_1673_ = lean_nat_dec_le(v_p_u2080_1670_, v_p_u2081_1671_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1674_ = lean_unsigned_to_nat(0u);
v___x_1675_ = lean_obj_once(&l_String_Slice_Pos_ofSlice_x21___redArg___closed__1, &l_String_Slice_Pos_ofSlice_x21___redArg___closed__1_once, _init_l_String_Slice_Pos_ofSlice_x21___redArg___closed__1);
v___x_1676_ = l_panic___redArg(v___x_1674_, v___x_1675_);
return v___x_1676_;
}
else
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_nat_add(v_p_u2080_1670_, v_pos_1672_);
return v___x_1677_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_ofSlice_x21___boxed(lean_object* v_s_1678_, lean_object* v_p_u2080_1679_, lean_object* v_p_u2081_1680_, lean_object* v_pos_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l_String_Pos_ofSlice_x21(v_s_1678_, v_p_u2080_1679_, v_p_u2081_1680_, v_pos_1681_);
lean_dec(v_pos_1681_);
lean_dec(v_p_u2081_1680_);
lean_dec(v_p_u2080_1679_);
lean_dec_ref(v_s_1678_);
return v_res_1682_;
}
}
static lean_object* _init_l_String_Slice_Pos_slice_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1685_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__1));
v___x_1686_ = lean_unsigned_to_nat(4u);
v___x_1687_ = lean_unsigned_to_nat(2671u);
v___x_1688_ = ((lean_object*)(l_String_Slice_Pos_slice_x21___redArg___closed__0));
v___x_1689_ = ((lean_object*)(l_String_fromUTF8_x21___closed__1));
v___x_1690_ = l_mkPanicMessageWithDecl(v___x_1689_, v___x_1688_, v___x_1687_, v___x_1686_, v___x_1685_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg(lean_object* v_pos_1691_, lean_object* v_p_u2080_1692_, lean_object* v_p_u2081_1693_){
_start:
{
uint8_t v___x_1698_; 
v___x_1698_ = lean_nat_dec_le(v_p_u2080_1692_, v_pos_1691_);
if (v___x_1698_ == 0)
{
goto v___jp_1694_;
}
else
{
uint8_t v___x_1699_; 
v___x_1699_ = lean_nat_dec_le(v_pos_1691_, v_p_u2081_1693_);
if (v___x_1699_ == 0)
{
goto v___jp_1694_;
}
else
{
lean_object* v___x_1700_; 
v___x_1700_ = lean_nat_sub(v_pos_1691_, v_p_u2080_1692_);
return v___x_1700_;
}
}
v___jp_1694_:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1697_ = l_panic___redArg(v___x_1695_, v___x_1696_);
return v___x_1697_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1701_, lean_object* v_p_u2080_1702_, lean_object* v_p_u2081_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l_String_Slice_Pos_slice_x21___redArg(v_pos_1701_, v_p_u2080_1702_, v_p_u2081_1703_);
lean_dec(v_p_u2081_1703_);
lean_dec(v_p_u2080_1702_);
lean_dec(v_pos_1701_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21(lean_object* v_s_1705_, lean_object* v_pos_1706_, lean_object* v_p_u2080_1707_, lean_object* v_p_u2081_1708_){
_start:
{
uint8_t v___x_1713_; 
v___x_1713_ = lean_nat_dec_le(v_p_u2080_1707_, v_pos_1706_);
if (v___x_1713_ == 0)
{
goto v___jp_1709_;
}
else
{
uint8_t v___x_1714_; 
v___x_1714_ = lean_nat_dec_le(v_pos_1706_, v_p_u2081_1708_);
if (v___x_1714_ == 0)
{
goto v___jp_1709_;
}
else
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_nat_sub(v_pos_1706_, v_p_u2080_1707_);
return v___x_1715_;
}
}
v___jp_1709_:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1712_ = l_panic___redArg(v___x_1710_, v___x_1711_);
return v___x_1712_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_slice_x21___boxed(lean_object* v_s_1716_, lean_object* v_pos_1717_, lean_object* v_p_u2080_1718_, lean_object* v_p_u2081_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_String_Slice_Pos_slice_x21(v_s_1716_, v_pos_1717_, v_p_u2080_1718_, v_p_u2081_1719_);
lean_dec(v_p_u2081_1719_);
lean_dec(v_p_u2080_1718_);
lean_dec(v_pos_1717_);
lean_dec_ref(v_s_1716_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg(lean_object* v_pos_1721_, lean_object* v_p_u2080_1722_, lean_object* v_p_u2081_1723_){
_start:
{
uint8_t v___x_1728_; 
v___x_1728_ = lean_nat_dec_le(v_p_u2080_1722_, v_pos_1721_);
if (v___x_1728_ == 0)
{
goto v___jp_1724_;
}
else
{
uint8_t v___x_1729_; 
v___x_1729_ = lean_nat_dec_le(v_pos_1721_, v_p_u2081_1723_);
if (v___x_1729_ == 0)
{
goto v___jp_1724_;
}
else
{
lean_object* v___x_1730_; 
v___x_1730_ = lean_nat_sub(v_pos_1721_, v_p_u2080_1722_);
return v___x_1730_;
}
}
v___jp_1724_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1725_ = lean_unsigned_to_nat(0u);
v___x_1726_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1727_ = l_panic___redArg(v___x_1725_, v___x_1726_);
return v___x_1727_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___redArg___boxed(lean_object* v_pos_1731_, lean_object* v_p_u2080_1732_, lean_object* v_p_u2081_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_String_Pos_slice_x21___redArg(v_pos_1731_, v_p_u2080_1732_, v_p_u2081_1733_);
lean_dec(v_p_u2081_1733_);
lean_dec(v_p_u2080_1732_);
lean_dec(v_pos_1731_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21(lean_object* v_s_1735_, lean_object* v_pos_1736_, lean_object* v_p_u2080_1737_, lean_object* v_p_u2081_1738_){
_start:
{
uint8_t v___x_1743_; 
v___x_1743_ = lean_nat_dec_le(v_p_u2080_1737_, v_pos_1736_);
if (v___x_1743_ == 0)
{
goto v___jp_1739_;
}
else
{
uint8_t v___x_1744_; 
v___x_1744_ = lean_nat_dec_le(v_pos_1736_, v_p_u2081_1738_);
if (v___x_1744_ == 0)
{
goto v___jp_1739_;
}
else
{
lean_object* v___x_1745_; 
v___x_1745_ = lean_nat_sub(v_pos_1736_, v_p_u2080_1737_);
return v___x_1745_;
}
}
v___jp_1739_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1740_ = lean_unsigned_to_nat(0u);
v___x_1741_ = lean_obj_once(&l_String_Slice_Pos_slice_x21___redArg___closed__2, &l_String_Slice_Pos_slice_x21___redArg___closed__2_once, _init_l_String_Slice_Pos_slice_x21___redArg___closed__2);
v___x_1742_ = l_panic___redArg(v___x_1740_, v___x_1741_);
return v___x_1742_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_slice_x21___boxed(lean_object* v_s_1746_, lean_object* v_pos_1747_, lean_object* v_p_u2080_1748_, lean_object* v_p_u2081_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = l_String_Pos_slice_x21(v_s_1746_, v_pos_1747_, v_p_u2080_1748_, v_p_u2081_1749_);
lean_dec(v_p_u2081_1749_);
lean_dec(v_p_u2080_1748_);
lean_dec(v_pos_1747_);
lean_dec_ref(v_s_1746_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract(lean_object* v_s_1751_, lean_object* v_p_u2080_1752_, lean_object* v_p_u2081_1753_){
_start:
{
lean_object* v_str_1754_; lean_object* v_startInclusive_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_str_1754_ = lean_ctor_get(v_s_1751_, 0);
v_startInclusive_1755_ = lean_ctor_get(v_s_1751_, 1);
v___x_1756_ = lean_nat_add(v_startInclusive_1755_, v_p_u2080_1752_);
v___x_1757_ = lean_nat_add(v_startInclusive_1755_, v_p_u2081_1753_);
v___x_1758_ = lean_string_utf8_extract_fast(v_str_1754_, v___x_1756_, v___x_1757_);
lean_dec(v___x_1757_);
lean_dec(v___x_1756_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_extract___boxed(lean_object* v_s_1759_, lean_object* v_p_u2080_1760_, lean_object* v_p_u2081_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l_String_Slice_extract(v_s_1759_, v_p_u2080_1760_, v_p_u2081_1761_);
lean_dec(v_p_u2081_1761_);
lean_dec(v_p_u2080_1760_);
lean_dec_ref(v_s_1759_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn(lean_object* v_s_1763_, lean_object* v_p_1764_, lean_object* v_n_1765_){
_start:
{
lean_object* v_zero_1766_; uint8_t v_isZero_1767_; 
v_zero_1766_ = lean_unsigned_to_nat(0u);
v_isZero_1767_ = lean_nat_dec_eq(v_n_1765_, v_zero_1766_);
if (v_isZero_1767_ == 1)
{
lean_dec(v_n_1765_);
return v_p_1764_;
}
else
{
lean_object* v_str_1768_; lean_object* v_startInclusive_1769_; lean_object* v_endExclusive_1770_; lean_object* v___x_1771_; uint8_t v_decide_1772_; 
v_str_1768_ = lean_ctor_get(v_s_1763_, 0);
v_startInclusive_1769_ = lean_ctor_get(v_s_1763_, 1);
v_endExclusive_1770_ = lean_ctor_get(v_s_1763_, 2);
v___x_1771_ = lean_nat_sub(v_endExclusive_1770_, v_startInclusive_1769_);
v_decide_1772_ = lean_nat_dec_eq(v_p_1764_, v___x_1771_);
lean_dec(v___x_1771_);
if (v_decide_1772_ == 0)
{
lean_object* v_one_1773_; lean_object* v_n_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v_one_1773_ = lean_unsigned_to_nat(1u);
v_n_1774_ = lean_nat_sub(v_n_1765_, v_one_1773_);
lean_dec(v_n_1765_);
v___x_1775_ = lean_nat_add(v_startInclusive_1769_, v_p_1764_);
lean_dec(v_p_1764_);
v___x_1776_ = lean_string_utf8_next_fast(v_str_1768_, v___x_1775_);
lean_dec(v___x_1775_);
v___x_1777_ = lean_nat_sub(v___x_1776_, v_startInclusive_1769_);
v_p_1764_ = v___x_1777_;
v_n_1765_ = v_n_1774_;
goto _start;
}
else
{
lean_dec(v_n_1765_);
return v_p_1764_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_nextn___boxed(lean_object* v_s_1779_, lean_object* v_p_1780_, lean_object* v_n_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_String_Slice_Pos_nextn(v_s_1779_, v_p_1780_, v_n_1781_);
lean_dec_ref(v_s_1779_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_nextn(lean_object* v_s_1783_, lean_object* v_p_1784_, lean_object* v_n_1785_){
_start:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1786_ = lean_unsigned_to_nat(0u);
v___x_1787_ = lean_string_utf8_byte_size(v_s_1783_);
v___x_1788_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1788_, 0, v_s_1783_);
lean_ctor_set(v___x_1788_, 1, v___x_1786_);
lean_ctor_set(v___x_1788_, 2, v___x_1787_);
v___x_1789_ = l_String_Slice_Pos_nextn(v___x_1788_, v_p_1784_, v_n_1785_);
lean_dec_ref_known(v___x_1788_, 3);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next___boxed(lean_object* v_s_1792_, lean_object* v_p_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = lean_string_utf8_next(v_s_1792_, v_p_1793_);
lean_dec(v_p_1793_);
lean_dec_ref(v_s_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_String_next___boxed(lean_object* v_s_1797_, lean_object* v_p_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = lean_string_utf8_next(v_s_1797_, v_p_1798_);
lean_dec(v_p_1798_);
lean_dec_ref(v_s_1797_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux(lean_object* v_x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_){
_start:
{
if (lean_obj_tag(v_x_1800_) == 0)
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
lean_dec(v_x_1801_);
v___x_1803_ = lean_unsigned_to_nat(1u);
v___x_1804_ = lean_nat_sub(v_x_1802_, v___x_1803_);
return v___x_1804_;
}
else
{
lean_object* v_head_1805_; lean_object* v_tail_1806_; lean_object* v___y_1808_; uint32_t v___x_1812_; uint32_t v___x_1813_; uint8_t v___x_1814_; 
v_head_1805_ = lean_ctor_get(v_x_1800_, 0);
v_tail_1806_ = lean_ctor_get(v_x_1800_, 1);
v___x_1812_ = 127;
v___x_1813_ = lean_unbox_uint32(v_head_1805_);
v___x_1814_ = lean_uint32_dec_le(v___x_1813_, v___x_1812_);
if (v___x_1814_ == 0)
{
uint32_t v___x_1815_; uint32_t v___x_1816_; uint8_t v___x_1817_; 
v___x_1815_ = 2047;
v___x_1816_ = lean_unbox_uint32(v_head_1805_);
v___x_1817_ = lean_uint32_dec_le(v___x_1816_, v___x_1815_);
if (v___x_1817_ == 0)
{
uint32_t v___x_1818_; uint32_t v___x_1819_; uint8_t v___x_1820_; 
v___x_1818_ = 65535;
v___x_1819_ = lean_unbox_uint32(v_head_1805_);
v___x_1820_ = lean_uint32_dec_le(v___x_1819_, v___x_1818_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_unsigned_to_nat(4u);
v___y_1808_ = v___x_1821_;
goto v___jp_1807_;
}
else
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_unsigned_to_nat(3u);
v___y_1808_ = v___x_1822_;
goto v___jp_1807_;
}
}
else
{
lean_object* v___x_1823_; 
v___x_1823_ = lean_unsigned_to_nat(2u);
v___y_1808_ = v___x_1823_;
goto v___jp_1807_;
}
}
else
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_unsigned_to_nat(1u);
v___y_1808_ = v___x_1824_;
goto v___jp_1807_;
}
v___jp_1807_:
{
lean_object* v___x_1809_; uint8_t v___x_1810_; 
v___x_1809_ = lean_nat_add(v_x_1801_, v___y_1808_);
v___x_1810_ = lean_nat_dec_le(v_x_1802_, v___x_1809_);
if (v___x_1810_ == 0)
{
lean_dec(v_x_1801_);
v_x_1800_ = v_tail_1806_;
v_x_1801_ = v___x_1809_;
goto _start;
}
else
{
lean_dec(v___x_1809_);
return v_x_1801_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_utf8PrevAux___boxed(lean_object* v_x_1825_, lean_object* v_x_1826_, lean_object* v_x_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l_String_Pos_Raw_utf8PrevAux(v_x_1825_, v_x_1826_, v_x_1827_);
lean_dec(v_x_1827_);
lean_dec(v_x_1825_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux(lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v___x_1832_; 
v___x_1832_ = l_String_Pos_Raw_utf8PrevAux(v_a_1829_, v_a_1830_, v_a_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_String_utf8PrevAux___boxed(lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_String_utf8PrevAux(v_a_1833_, v_a_1834_, v_a_1835_);
lean_dec(v_a_1835_);
lean_dec(v_a_1833_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1839_, lean_object* v_a_00___x40___internal___hyg_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1839_, v_a_00___x40___internal___hyg_1840_);
lean_dec(v_a_00___x40___internal___hyg_1840_);
lean_dec_ref(v_a_00___x40___internal___hyg_1839_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l_String_prev___boxed(lean_object* v_a_00___x40___internal___hyg_1844_, lean_object* v_a_00___x40___internal___hyg_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = lean_string_utf8_prev(v_a_00___x40___internal___hyg_1844_, v_a_00___x40___internal___hyg_1845_);
lean_dec(v_a_00___x40___internal___hyg_1845_);
lean_dec_ref(v_a_00___x40___internal___hyg_1844_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1849_, lean_object* v_a_00___x40___internal___hyg_1850_){
_start:
{
uint8_t v_res_1851_; lean_object* v_r_1852_; 
v_res_1851_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1849_, v_a_00___x40___internal___hyg_1850_);
lean_dec(v_a_00___x40___internal___hyg_1850_);
lean_dec_ref(v_a_00___x40___internal___hyg_1849_);
v_r_1852_ = lean_box(v_res_1851_);
return v_r_1852_;
}
}
LEAN_EXPORT lean_object* l_String_atEnd___boxed(lean_object* v_a_00___x40___internal___hyg_1855_, lean_object* v_a_00___x40___internal___hyg_1856_){
_start:
{
uint8_t v_res_1857_; lean_object* v_r_1858_; 
v_res_1857_ = lean_string_utf8_at_end(v_a_00___x40___internal___hyg_1855_, v_a_00___x40___internal___hyg_1856_);
lean_dec(v_a_00___x40___internal___hyg_1856_);
lean_dec_ref(v_a_00___x40___internal___hyg_1855_);
v_r_1858_ = lean_box(v_res_1857_);
return v_r_1858_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_get_x27___boxed(lean_object* v_s_1862_, lean_object* v_p_1863_, lean_object* v_h_1864_){
_start:
{
uint32_t v_res_1865_; lean_object* v_r_1866_; 
v_res_1865_ = lean_string_utf8_get_fast(v_s_1862_, v_p_1863_);
lean_dec(v_p_1863_);
lean_dec_ref(v_s_1862_);
v_r_1866_ = lean_box_uint32(v_res_1865_);
return v_r_1866_;
}
}
LEAN_EXPORT lean_object* l_String_get_x27___boxed(lean_object* v_s_1870_, lean_object* v_p_1871_, lean_object* v_h_1872_){
_start:
{
uint32_t v_res_1873_; lean_object* v_r_1874_; 
v_res_1873_ = lean_string_utf8_get_fast(v_s_1870_, v_p_1871_);
lean_dec(v_p_1871_);
lean_dec_ref(v_s_1870_);
v_r_1874_ = lean_box_uint32(v_res_1873_);
return v_r_1874_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_next_x27___boxed(lean_object* v_s_1878_, lean_object* v_p_1879_, lean_object* v_h_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = lean_string_utf8_next_fast(v_s_1878_, v_p_1879_);
lean_dec(v_p_1879_);
lean_dec_ref(v_s_1878_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l_String_next_x27___boxed(lean_object* v_s_1885_, lean_object* v_p_1886_, lean_object* v_h_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = lean_string_utf8_next_fast(v_s_1885_, v_p_1886_);
lean_dec(v_p_1886_);
lean_dec_ref(v_s_1885_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop(lean_object* v_a_1889_, lean_object* v_b_1890_, lean_object* v_stopPos_1891_, lean_object* v_i_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; 
v___x_1893_ = lean_unsigned_to_nat(1u);
v___x_1894_ = lean_nat_add(v_i_1892_, v___x_1893_);
v___x_1895_ = lean_nat_dec_le(v___x_1894_, v_stopPos_1891_);
lean_dec(v___x_1894_);
if (v___x_1895_ == 0)
{
return v_i_1892_;
}
else
{
uint32_t v___x_1896_; uint32_t v___x_1897_; uint8_t v___x_1898_; 
v___x_1896_ = lean_string_utf8_get(v_a_1889_, v_i_1892_);
v___x_1897_ = lean_string_utf8_get(v_b_1890_, v_i_1892_);
v___x_1898_ = lean_uint32_dec_eq(v___x_1896_, v___x_1897_);
if (v___x_1898_ == 0)
{
return v_i_1892_;
}
else
{
lean_object* v___x_1899_; 
v___x_1899_ = lean_string_utf8_next(v_a_1889_, v_i_1892_);
lean_dec(v_i_1892_);
v_i_1892_ = v___x_1899_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos_loop___boxed(lean_object* v_a_1901_, lean_object* v_b_1902_, lean_object* v_stopPos_1903_, lean_object* v_i_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = l_String_firstDiffPos_loop(v_a_1901_, v_b_1902_, v_stopPos_1903_, v_i_1904_);
lean_dec(v_stopPos_1903_);
lean_dec_ref(v_b_1902_);
lean_dec_ref(v_a_1901_);
return v_res_1905_;
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos(lean_object* v_a_1906_, lean_object* v_b_1907_){
_start:
{
lean_object* v___y_1909_; lean_object* v___x_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; 
v___x_1912_ = lean_string_utf8_byte_size(v_a_1906_);
v___x_1913_ = lean_string_utf8_byte_size(v_b_1907_);
v___x_1914_ = lean_nat_dec_le(v___x_1912_, v___x_1913_);
if (v___x_1914_ == 0)
{
v___y_1909_ = v___x_1913_;
goto v___jp_1908_;
}
else
{
v___y_1909_ = v___x_1912_;
goto v___jp_1908_;
}
v___jp_1908_:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1910_ = lean_unsigned_to_nat(0u);
v___x_1911_ = l_String_firstDiffPos_loop(v_a_1906_, v_b_1907_, v___y_1909_, v___x_1910_);
lean_dec(v___y_1909_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l_String_firstDiffPos___boxed(lean_object* v_a_1915_, lean_object* v_b_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_String_firstDiffPos(v_a_1915_, v_b_1916_);
lean_dec_ref(v_b_1916_);
lean_dec_ref(v_a_1915_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082(lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_){
_start:
{
if (lean_obj_tag(v_a_1918_) == 0)
{
return v_a_1918_;
}
else
{
lean_object* v_head_1921_; lean_object* v_tail_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1948_; 
v_head_1921_ = lean_ctor_get(v_a_1918_, 0);
v_tail_1922_ = lean_ctor_get(v_a_1918_, 1);
v_isSharedCheck_1948_ = !lean_is_exclusive(v_a_1918_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1924_ = v_a_1918_;
v_isShared_1925_ = v_isSharedCheck_1948_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_tail_1922_);
lean_inc(v_head_1921_);
lean_dec(v_a_1918_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1948_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___y_1927_; uint8_t v_decide_1933_; 
v_decide_1933_ = lean_nat_dec_eq(v_a_1919_, v_a_1920_);
if (v_decide_1933_ == 0)
{
uint32_t v___x_1934_; uint32_t v___x_1935_; uint8_t v___x_1936_; 
v___x_1934_ = 127;
v___x_1935_ = lean_unbox_uint32(v_head_1921_);
v___x_1936_ = lean_uint32_dec_le(v___x_1935_, v___x_1934_);
if (v___x_1936_ == 0)
{
uint32_t v___x_1937_; uint32_t v___x_1938_; uint8_t v___x_1939_; 
v___x_1937_ = 2047;
v___x_1938_ = lean_unbox_uint32(v_head_1921_);
v___x_1939_ = lean_uint32_dec_le(v___x_1938_, v___x_1937_);
if (v___x_1939_ == 0)
{
uint32_t v___x_1940_; uint32_t v___x_1941_; uint8_t v___x_1942_; 
v___x_1940_ = 65535;
v___x_1941_ = lean_unbox_uint32(v_head_1921_);
v___x_1942_ = lean_uint32_dec_le(v___x_1941_, v___x_1940_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; 
v___x_1943_ = lean_unsigned_to_nat(4u);
v___y_1927_ = v___x_1943_;
goto v___jp_1926_;
}
else
{
lean_object* v___x_1944_; 
v___x_1944_ = lean_unsigned_to_nat(3u);
v___y_1927_ = v___x_1944_;
goto v___jp_1926_;
}
}
else
{
lean_object* v___x_1945_; 
v___x_1945_ = lean_unsigned_to_nat(2u);
v___y_1927_ = v___x_1945_;
goto v___jp_1926_;
}
}
else
{
lean_object* v___x_1946_; 
v___x_1946_ = lean_unsigned_to_nat(1u);
v___y_1927_ = v___x_1946_;
goto v___jp_1926_;
}
}
else
{
lean_object* v___x_1947_; 
lean_del_object(v___x_1924_);
lean_dec(v_tail_1922_);
lean_dec(v_head_1921_);
v___x_1947_ = lean_box(0);
return v___x_1947_;
}
v___jp_1926_:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
v___x_1928_ = lean_nat_add(v_a_1919_, v___y_1927_);
v___x_1929_ = l_String_Pos_Raw_extract_go_u2082(v_tail_1922_, v___x_1928_, v_a_1920_);
lean_dec(v___x_1928_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 1, v___x_1929_);
v___x_1931_ = v___x_1924_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_head_1921_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v___x_1929_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2082___boxed(lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l_String_Pos_Raw_extract_go_u2082(v_a_1949_, v_a_1950_, v_a_1951_);
lean_dec(v_a_1951_);
lean_dec(v_a_1950_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081(lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_){
_start:
{
if (lean_obj_tag(v_a_1953_) == 0)
{
lean_dec(v_a_1954_);
return v_a_1953_;
}
else
{
lean_object* v_head_1957_; lean_object* v_tail_1958_; lean_object* v___y_1960_; uint8_t v_decide_1963_; 
v_head_1957_ = lean_ctor_get(v_a_1953_, 0);
v_tail_1958_ = lean_ctor_get(v_a_1953_, 1);
v_decide_1963_ = lean_nat_dec_eq(v_a_1954_, v_a_1955_);
if (v_decide_1963_ == 0)
{
uint32_t v___x_1964_; uint32_t v___x_1965_; uint8_t v___x_1966_; 
lean_inc(v_tail_1958_);
lean_inc(v_head_1957_);
lean_dec_ref_known(v_a_1953_, 2);
v___x_1964_ = 127;
v___x_1965_ = lean_unbox_uint32(v_head_1957_);
v___x_1966_ = lean_uint32_dec_le(v___x_1965_, v___x_1964_);
if (v___x_1966_ == 0)
{
uint32_t v___x_1967_; uint32_t v___x_1968_; uint8_t v___x_1969_; 
v___x_1967_ = 2047;
v___x_1968_ = lean_unbox_uint32(v_head_1957_);
v___x_1969_ = lean_uint32_dec_le(v___x_1968_, v___x_1967_);
if (v___x_1969_ == 0)
{
uint32_t v___x_1970_; uint32_t v___x_1971_; uint8_t v___x_1972_; 
v___x_1970_ = 65535;
v___x_1971_ = lean_unbox_uint32(v_head_1957_);
lean_dec(v_head_1957_);
v___x_1972_ = lean_uint32_dec_le(v___x_1971_, v___x_1970_);
if (v___x_1972_ == 0)
{
lean_object* v___x_1973_; 
v___x_1973_ = lean_unsigned_to_nat(4u);
v___y_1960_ = v___x_1973_;
goto v___jp_1959_;
}
else
{
lean_object* v___x_1974_; 
v___x_1974_ = lean_unsigned_to_nat(3u);
v___y_1960_ = v___x_1974_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1975_; 
lean_dec(v_head_1957_);
v___x_1975_ = lean_unsigned_to_nat(2u);
v___y_1960_ = v___x_1975_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1976_; 
lean_dec(v_head_1957_);
v___x_1976_ = lean_unsigned_to_nat(1u);
v___y_1960_ = v___x_1976_;
goto v___jp_1959_;
}
}
else
{
lean_object* v___x_1977_; 
v___x_1977_ = l_String_Pos_Raw_extract_go_u2082(v_a_1953_, v_a_1954_, v_a_1956_);
lean_dec(v_a_1954_);
return v___x_1977_;
}
v___jp_1959_:
{
lean_object* v___x_1961_; 
v___x_1961_ = lean_nat_add(v_a_1954_, v___y_1960_);
lean_dec(v_a_1954_);
v_a_1953_ = v_tail_1958_;
v_a_1954_ = v___x_1961_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract_go_u2081___boxed(lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_){
_start:
{
lean_object* v_res_1982_; 
v_res_1982_ = l_String_Pos_Raw_extract_go_u2081(v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_);
lean_dec(v_a_1981_);
lean_dec(v_a_1980_);
return v_res_1982_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_extract___boxed(lean_object* v_a_00___x40___internal___hyg_1986_, lean_object* v_a_00___x40___internal___hyg_1987_, lean_object* v_a_00___x40___internal___hyg_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = lean_string_utf8_extract(v_a_00___x40___internal___hyg_1986_, v_a_00___x40___internal___hyg_1987_, v_a_00___x40___internal___hyg_1988_);
lean_dec(v_a_00___x40___internal___hyg_1988_);
lean_dec(v_a_00___x40___internal___hyg_1987_);
lean_dec_ref(v_a_00___x40___internal___hyg_1986_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object* v_s_1990_, lean_object* v_pos_1991_, lean_object* v_i_1992_, lean_object* v_offset_1993_){
_start:
{
uint8_t v___x_1994_; 
v___x_1994_ = lean_nat_dec_le(v_pos_1991_, v_i_1992_);
if (v___x_1994_ == 0)
{
uint8_t v___x_1995_; 
v___x_1995_ = lean_string_utf8_at_end(v_s_1990_, v_i_1992_);
if (v___x_1995_ == 0)
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1996_ = lean_string_utf8_next(v_s_1990_, v_i_1992_);
lean_dec(v_i_1992_);
v___x_1997_ = lean_unsigned_to_nat(1u);
v___x_1998_ = lean_nat_add(v_offset_1993_, v___x_1997_);
lean_dec(v_offset_1993_);
v_i_1992_ = v___x_1996_;
v_offset_1993_ = v___x_1998_;
goto _start;
}
else
{
lean_dec(v_i_1992_);
return v_offset_1993_;
}
}
else
{
lean_dec(v_i_1992_);
return v_offset_1993_;
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPosAux___boxed(lean_object* v_s_2000_, lean_object* v_pos_2001_, lean_object* v_i_2002_, lean_object* v_offset_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2000_, v_pos_2001_, v_i_2002_, v_offset_2003_);
lean_dec(v_pos_2001_);
lean_dec_ref(v_s_2000_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos(lean_object* v_s_2005_, lean_object* v_pos_2006_){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = lean_unsigned_to_nat(0u);
v___x_2008_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2005_, v_pos_2006_, v___x_2007_, v___x_2007_);
return v___x_2008_;
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_offsetOfPos___boxed(lean_object* v_s_2009_, lean_object* v_pos_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l_String_Pos_Raw_offsetOfPos(v_s_2009_, v_pos_2010_);
lean_dec(v_pos_2010_);
lean_dec_ref(v_s_2009_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos(lean_object* v_s_2012_, lean_object* v_pos_2013_){
_start:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2014_ = lean_unsigned_to_nat(0u);
v___x_2015_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2012_, v_pos_2013_, v___x_2014_, v___x_2014_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_String_offsetOfPos___boxed(lean_object* v_s_2016_, lean_object* v_pos_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_String_offsetOfPos(v_s_2016_, v_pos_2017_);
lean_dec(v_pos_2017_);
lean_dec_ref(v_s_2016_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* lean_string_offsetofpos(lean_object* v_s_2019_, lean_object* v_pos_2020_){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = lean_unsigned_to_nat(0u);
v___x_2022_ = l_String_Pos_Raw_offsetOfPosAux(v_s_2019_, v_pos_2020_, v___x_2021_, v___x_2021_);
lean_dec(v_pos_2020_);
lean_dec_ref(v_s_2019_);
return v___x_2022_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(lean_object* v_s1_2023_, lean_object* v_s2_2024_, lean_object* v_off1_2025_, lean_object* v_off2_2026_, lean_object* v_stop1_2027_){
_start:
{
lean_object* v___y_2029_; lean_object* v___y_2030_; uint8_t v___x_2033_; 
v___x_2033_ = lean_nat_dec_lt(v_off1_2025_, v_stop1_2027_);
if (v___x_2033_ == 0)
{
uint8_t v___x_2034_; 
lean_dec(v_off2_2026_);
lean_dec(v_off1_2025_);
v___x_2034_ = 1;
return v___x_2034_;
}
else
{
uint32_t v_c_u2081_2035_; uint32_t v_c_u2082_2036_; lean_object* v___y_2038_; uint8_t v___x_2050_; 
v_c_u2081_2035_ = lean_string_utf8_get(v_s1_2023_, v_off1_2025_);
v_c_u2082_2036_ = lean_string_utf8_get(v_s2_2024_, v_off2_2026_);
v___x_2050_ = lean_uint32_dec_eq(v_c_u2081_2035_, v_c_u2082_2036_);
if (v___x_2050_ == 0)
{
lean_dec(v_off2_2026_);
lean_dec(v_off1_2025_);
return v___x_2050_;
}
else
{
uint32_t v___x_2051_; uint8_t v___x_2052_; 
v___x_2051_ = 127;
v___x_2052_ = lean_uint32_dec_le(v_c_u2081_2035_, v___x_2051_);
if (v___x_2052_ == 0)
{
uint32_t v___x_2053_; uint8_t v___x_2054_; 
v___x_2053_ = 2047;
v___x_2054_ = lean_uint32_dec_le(v_c_u2081_2035_, v___x_2053_);
if (v___x_2054_ == 0)
{
uint32_t v___x_2055_; uint8_t v___x_2056_; 
v___x_2055_ = 65535;
v___x_2056_ = lean_uint32_dec_le(v_c_u2081_2035_, v___x_2055_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_unsigned_to_nat(4u);
v___y_2038_ = v___x_2057_;
goto v___jp_2037_;
}
else
{
lean_object* v___x_2058_; 
v___x_2058_ = lean_unsigned_to_nat(3u);
v___y_2038_ = v___x_2058_;
goto v___jp_2037_;
}
}
else
{
lean_object* v___x_2059_; 
v___x_2059_ = lean_unsigned_to_nat(2u);
v___y_2038_ = v___x_2059_;
goto v___jp_2037_;
}
}
else
{
lean_object* v___x_2060_; 
v___x_2060_ = lean_unsigned_to_nat(1u);
v___y_2038_ = v___x_2060_;
goto v___jp_2037_;
}
}
v___jp_2037_:
{
lean_object* v___x_2039_; uint32_t v___x_2040_; uint8_t v___x_2041_; 
v___x_2039_ = lean_nat_add(v_off1_2025_, v___y_2038_);
lean_dec(v_off1_2025_);
v___x_2040_ = 127;
v___x_2041_ = lean_uint32_dec_le(v_c_u2082_2036_, v___x_2040_);
if (v___x_2041_ == 0)
{
uint32_t v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = 2047;
v___x_2043_ = lean_uint32_dec_le(v_c_u2082_2036_, v___x_2042_);
if (v___x_2043_ == 0)
{
uint32_t v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = 65535;
v___x_2045_ = lean_uint32_dec_le(v_c_u2082_2036_, v___x_2044_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; 
v___x_2046_ = lean_unsigned_to_nat(4u);
v___y_2029_ = v___x_2039_;
v___y_2030_ = v___x_2046_;
goto v___jp_2028_;
}
else
{
lean_object* v___x_2047_; 
v___x_2047_ = lean_unsigned_to_nat(3u);
v___y_2029_ = v___x_2039_;
v___y_2030_ = v___x_2047_;
goto v___jp_2028_;
}
}
else
{
lean_object* v___x_2048_; 
v___x_2048_ = lean_unsigned_to_nat(2u);
v___y_2029_ = v___x_2039_;
v___y_2030_ = v___x_2048_;
goto v___jp_2028_;
}
}
else
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_unsigned_to_nat(1u);
v___y_2029_ = v___x_2039_;
v___y_2030_ = v___x_2049_;
goto v___jp_2028_;
}
}
}
v___jp_2028_:
{
lean_object* v___x_2031_; 
v___x_2031_ = lean_nat_add(v_off2_2026_, v___y_2030_);
lean_dec(v_off2_2026_);
v_off1_2025_ = v___y_2029_;
v_off2_2026_ = v___x_2031_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop___boxed(lean_object* v_s1_2061_, lean_object* v_s2_2062_, lean_object* v_off1_2063_, lean_object* v_off2_2064_, lean_object* v_stop1_2065_){
_start:
{
uint8_t v_res_2066_; lean_object* v_r_2067_; 
v_res_2066_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2061_, v_s2_2062_, v_off1_2063_, v_off2_2064_, v_stop1_2065_);
lean_dec(v_stop1_2065_);
lean_dec_ref(v_s2_2062_);
lean_dec_ref(v_s1_2061_);
v_r_2067_ = lean_box(v_res_2066_);
return v_r_2067_;
}
}
LEAN_EXPORT uint8_t l_String_Pos_Raw_substrEq(lean_object* v_s1_2068_, lean_object* v_pos1_2069_, lean_object* v_s2_2070_, lean_object* v_pos2_2071_, lean_object* v_sz_2072_){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
v___x_2073_ = lean_nat_add(v_pos1_2069_, v_sz_2072_);
v___x_2074_ = lean_string_utf8_byte_size(v_s1_2068_);
v___x_2075_ = lean_nat_dec_le(v___x_2073_, v___x_2074_);
if (v___x_2075_ == 0)
{
lean_dec(v___x_2073_);
lean_dec(v_pos2_2071_);
lean_dec(v_pos1_2069_);
return v___x_2075_;
}
else
{
lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v___x_2076_ = lean_nat_add(v_pos2_2071_, v_sz_2072_);
v___x_2077_ = lean_string_utf8_byte_size(v_s2_2070_);
v___x_2078_ = lean_nat_dec_le(v___x_2076_, v___x_2077_);
lean_dec(v___x_2076_);
if (v___x_2078_ == 0)
{
lean_dec(v___x_2073_);
lean_dec(v_pos2_2071_);
lean_dec(v_pos1_2069_);
return v___x_2078_;
}
else
{
uint8_t v___x_2079_; 
v___x_2079_ = l___private_Init_Data_String_Basic_0__String_Pos_Raw_substrEq_loop(v_s1_2068_, v_s2_2070_, v_pos1_2069_, v_pos2_2071_, v___x_2073_);
lean_dec(v___x_2073_);
return v___x_2079_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Pos_Raw_substrEq___boxed(lean_object* v_s1_2080_, lean_object* v_pos1_2081_, lean_object* v_s2_2082_, lean_object* v_pos2_2083_, lean_object* v_sz_2084_){
_start:
{
uint8_t v_res_2085_; lean_object* v_r_2086_; 
v_res_2085_ = l_String_Pos_Raw_substrEq(v_s1_2080_, v_pos1_2081_, v_s2_2082_, v_pos2_2083_, v_sz_2084_);
lean_dec(v_sz_2084_);
lean_dec_ref(v_s2_2082_);
lean_dec_ref(v_s1_2080_);
v_r_2086_ = lean_box(v_res_2085_);
return v_r_2086_;
}
}
LEAN_EXPORT uint8_t l_String_substrEq(lean_object* v_s1_2087_, lean_object* v_pos1_2088_, lean_object* v_s2_2089_, lean_object* v_pos2_2090_, lean_object* v_sz_2091_){
_start:
{
uint8_t v___x_2092_; 
v___x_2092_ = l_String_Pos_Raw_substrEq(v_s1_2087_, v_pos1_2088_, v_s2_2089_, v_pos2_2090_, v_sz_2091_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_String_substrEq___boxed(lean_object* v_s1_2093_, lean_object* v_pos1_2094_, lean_object* v_s2_2095_, lean_object* v_pos2_2096_, lean_object* v_sz_2097_){
_start:
{
uint8_t v_res_2098_; lean_object* v_r_2099_; 
v_res_2098_ = l_String_substrEq(v_s1_2093_, v_pos1_2094_, v_s2_2095_, v_pos2_2096_, v_sz_2097_);
lean_dec(v_sz_2097_);
lean_dec_ref(v_s2_2095_);
lean_dec_ref(v_s1_2093_);
v_r_2099_ = lean_box(v_res_2098_);
return v_r_2099_;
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
