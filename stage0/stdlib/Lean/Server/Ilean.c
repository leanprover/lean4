// Lean compiler output
// Module: Lean.Server.Ilean
// Imports: public import Lean.Data.Lsp.Internal public import Lean.Data.Json.FromToJson.Basic import Std.Data.HashMap.Basic import Init.Data.ByteArray.Extra import Init.While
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefIdent_fromJson_x3f(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Json_getNat_x3f(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Lsp_instOrdRefIdent_ord(lean_object*, lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint64_t lean_uint32_to_uint64(uint32_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint64_t lean_byte_array_hash(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_mk(lean_object*, lean_object*);
uint32_t lean_uint32_land(uint32_t, uint32_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_String_hash___boxed(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObj_x3f(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint32_t lean_uint64_to_uint32(uint64_t);
uint8_t lean_uint32_to_uint8(uint32_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_getArr_x3f(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_Lean_Lsp_DeclInfo_selectionRange(lean_object*);
lean_object* l_Lean_Lsp_DeclInfo_range(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_range(lean_object*);
lean_object* l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(lean_object*);
lean_object* l_IO_FS_readBinFile(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
extern lean_object* l_ByteArray_empty;
uint32_t lean_io_process_get_pid();
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_flush(lean_object*);
lean_object* lean_io_replace_file(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_read(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected array, got other JSON type"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Expected list of length 8, not length "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected list"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Expected list of length 4 or 5, not "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "usages"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected even-length array"};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value;
static const lean_ctor_object l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__0_value)}};
static const lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1 = (const lean_object*)&l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__1 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__2 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Ilean"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__3 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(244, 170, 53, 225, 48, 57, 13, 173)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__4 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__5;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__6 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__7;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 13, 181, 135, 119, 7, 66, 71)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__8 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__9;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__10;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__11 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__12;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "directImports"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__13 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(113, 107, 65, 139, 239, 150, 173, 242)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__14 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__15;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__16;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__17;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "references"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__18 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(52, 234, 189, 66, 81, 216, 208, 197)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__19 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__20;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__21;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__22;
static const lean_string_object l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decls"};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__23 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value;
static const lean_ctor_object l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__23_value),LEAN_SCALAR_PTR_LITERAL(44, 160, 58, 0, 137, 124, 237, 95)}};
static const lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__24 = (const lean_object*)&l_Lean_Server_instFromJsonIlean_fromJson___closed__24_value;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__25;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__26;
static lean_once_cell_t l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instFromJsonIlean_fromJson___closed__27;
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instFromJsonIlean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instFromJsonIlean_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instFromJsonIlean___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instFromJsonIlean = (const lean_object*)&l_Lean_Server_instFromJsonIlean___closed__0_value;
LEAN_EXPORT uint32_t l_Lean_Server_Ilean_formatVersion;
static const lean_string_object l_Lean_Server_Ilean_magic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ileanbin"};
static const lean_object* l_Lean_Server_Ilean_magic___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_magic___closed__0_value;
static lean_once_cell_t l_Lean_Server_Ilean_magic___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_magic___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_magic;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_headerSize;
static const lean_ctor_object l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instInhabitedHeader_default = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instInhabitedHeader = (const lean_object*)&l_Lean_Server_Ilean_instInhabitedHeader_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqHeader_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqHeader_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instBEqHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instBEqHeader_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instBEqHeader___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instBEqHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instBEqHeader = (const lean_object*)&l_Lean_Server_Ilean_instBEqHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_Ilean_instReprHeader_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "version"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "contentHash"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bodySize"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15;
static const lean_string_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17;
static lean_once_cell_t l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instReprHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instReprHeader_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instReprHeader___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instReprHeader = (const lean_object*)&l_Lean_Server_Ilean_instReprHeader___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instInhabitedReadError_default;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instInhabitedReadError;
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqReadError_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqReadError_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instBEqReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instBEqReadError_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instBEqReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instBEqReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instBEqReadError = (const lean_object*)&l_Lean_Server_Ilean_instBEqReadError___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Server.Ilean.ReadError.hashMismatch"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__0_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Server.Ilean.ReadError.truncated"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__2_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Server.Ilean.ReadError.badMagic"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__4_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__5_value;
static lean_once_cell_t l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__6;
static lean_once_cell_t l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__7;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Server.Ilean.ReadError.badVersion"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__8 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__8_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__9 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__10 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__10_value;
static const lean_string_object l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Server.Ilean.ReadError.malformed"};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__11 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__11_value)}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__12 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value;
static const lean_ctor_object l_Lean_Server_Ilean_instReprReadError_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_instReprReadError_repr___closed__13 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError_repr___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instReprReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instReprReadError_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instReprReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instReprReadError = (const lean_object*)&l_Lean_Server_Ilean_instReprReadError___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not a binary .ilean file"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unsupported .ilean format version "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (expected "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "7"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "truncated .ilean file"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ".ilean content does not match its hash"};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6_value;
static const lean_string_object l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "malformed .ilean file: "};
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_instToStringReadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_instToStringReadError___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_Ilean_instToStringReadError = (const lean_object*)&l_Lean_Server_Ilean_instToStringReadError___closed__0_value;
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32___boxed(lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString;
static lean_once_cell_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0;
static const lean_closure_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__1 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(uint32_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_Ilean_encodeBody___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_Ilean_encodeBody___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_Ilean_encodeBody___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_encodeBody___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__1;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__2;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__3;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__4;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__5;
static const lean_array_object l_Lean_Server_Ilean_encodeBody___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_Ilean_encodeBody___closed__6 = (const lean_object*)&l_Lean_Server_Ilean_encodeBody___closed__6_value;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__7;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l_Lean_Server_Ilean_encodeBody___closed__8;
static lean_once_cell_t l_Lean_Server_Ilean_encodeBody___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeBody___closed__9;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___boxed__const__1;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__0;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__1;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__2;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__3;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__4;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__5;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__6;
static lean_once_cell_t l_Lean_Server_Ilean_encodeHeader___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_encodeHeader___closed__7;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encode(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_Ilean_decodeHeader___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_Ilean_decodeHeader___closed__0;
static const lean_ctor_object l_Lean_Server_Ilean_decodeHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decodeHeader___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_decodeHeader___closed__1_value;
static const lean_ctor_object l_Lean_Server_Ilean_decodeHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decodeHeader___closed__2 = (const lean_object*)&l_Lean_Server_Ilean_decodeHeader___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader___boxed(lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = " extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "range extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " has an invalid string index "};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString(lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "ident has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "ident has an invalid kind "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "ident extends past the end of the file"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__2_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__3_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "declaration has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "declaration extends past the end of the file"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__2_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__3_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "reference has an invalid ident index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "parent has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "reference extends past the end of the file"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__2_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__3_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "string is not valid UTF-8"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "string extends past the end of the file"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__3_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__4_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "import has an invalid string index "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "import extends past the end of the file"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__1_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__2_value)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected data after the declarations"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__0_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__1_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "declarations extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__3_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__4_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "references extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__6_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__7_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "idents extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__9_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__10_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__11 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__11_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "imports extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__12 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__12_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__12_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__13 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__13_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__14 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__14_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "module name has an invalid string index "};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__15 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__15_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "module name extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__16 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__16_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__16_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__17 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__17_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__17_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__18 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__18_value;
static const lean_string_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "string table extends past the end of the file"};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__19 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__19_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__19_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__20 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__20_value;
static const lean_ctor_object l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__20_value)}};
static const lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__21 = (const lean_object*)&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__21_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeBody(lean_object*);
static const lean_ctor_object l_Lean_Server_Ilean_decode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decode___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_decode___closed__0_value;
static const lean_ctor_object l_Lean_Server_Ilean_decode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Server_Ilean_decode___closed__1 = (const lean_object*)&l_Lean_Server_Ilean_decode___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_Ilean_write___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tmp."};
static const lean_object* l_Lean_Server_Ilean_write___closed__0 = (const lean_object*)&l_Lean_Server_Ilean_write___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(lean_object* v_j_1_, lean_object* v_k_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = l_Lean_Json_getObjValD(v_j_1_, v_k_2_);
v___x_4_ = l_Lean_Name_fromJson_x3f(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0___boxed(lean_object* v_j_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_j_5_, v_k_6_);
lean_dec_ref(v_k_6_);
return v_res_7_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(size_t v_sz_11_, size_t v_i_12_, lean_object* v_bs_13_){
_start:
{
uint8_t v___x_16_; 
v___x_16_ = lean_usize_dec_lt(v_i_12_, v_sz_11_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; 
v___x_17_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_17_, 0, v_bs_13_);
return v___x_17_;
}
else
{
lean_object* v_v_18_; 
v_v_18_ = lean_array_uget_borrowed(v_bs_13_, v_i_12_);
if (lean_obj_tag(v_v_18_) == 4)
{
lean_object* v_elems_19_; lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v___x_22_; 
v_elems_19_ = lean_ctor_get(v_v_18_, 0);
v___x_20_ = lean_array_get_size(v_elems_19_);
v___x_21_ = lean_unsigned_to_nat(4u);
v___x_22_ = lean_nat_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_dec_ref(v_bs_13_);
goto v___jp_14_;
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_23_ = lean_unsigned_to_nat(0u);
v___x_24_ = lean_array_fget_borrowed(v_elems_19_, v___x_23_);
lean_inc(v___x_24_);
v___x_25_ = l_Lean_Json_getStr_x3f(v___x_24_);
if (lean_obj_tag(v___x_25_) == 0)
{
lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_33_; 
lean_dec_ref(v_bs_13_);
v_a_26_ = lean_ctor_get(v___x_25_, 0);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_25_);
if (v_isSharedCheck_33_ == 0)
{
v___x_28_ = v___x_25_;
v_isShared_29_ = v_isSharedCheck_33_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_dec(v___x_25_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_33_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_31_; 
if (v_isShared_29_ == 0)
{
v___x_31_ = v___x_28_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v_a_26_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
else
{
lean_object* v_a_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_a_34_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_a_34_);
lean_dec_ref_known(v___x_25_, 1);
v___x_35_ = lean_unsigned_to_nat(1u);
v___x_36_ = lean_array_fget_borrowed(v_elems_19_, v___x_35_);
v___x_37_ = l_Lean_Json_getBool_x3f(v___x_36_);
if (lean_obj_tag(v___x_37_) == 0)
{
lean_object* v_a_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_45_; 
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_38_ = lean_ctor_get(v___x_37_, 0);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_45_ == 0)
{
v___x_40_ = v___x_37_;
v_isShared_41_ = v_isSharedCheck_45_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_a_38_);
lean_dec(v___x_37_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_45_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_43_; 
if (v_isShared_41_ == 0)
{
v___x_43_ = v___x_40_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_a_38_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_object* v_a_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_a_46_ = lean_ctor_get(v___x_37_, 0);
lean_inc(v_a_46_);
lean_dec_ref_known(v___x_37_, 1);
v___x_47_ = lean_unsigned_to_nat(2u);
v___x_48_ = lean_array_fget_borrowed(v_elems_19_, v___x_47_);
v___x_49_ = l_Lean_Json_getBool_x3f(v___x_48_);
if (lean_obj_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_57_; 
lean_dec(v_a_46_);
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_50_ = lean_ctor_get(v___x_49_, 0);
v_isSharedCheck_57_ = !lean_is_exclusive(v___x_49_);
if (v_isSharedCheck_57_ == 0)
{
v___x_52_ = v___x_49_;
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_a_50_);
lean_dec(v___x_49_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_55_; 
if (v_isShared_53_ == 0)
{
v___x_55_ = v___x_52_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_a_50_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
}
else
{
lean_object* v_a_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v_a_58_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_58_);
lean_dec_ref_known(v___x_49_, 1);
v___x_59_ = lean_unsigned_to_nat(3u);
v___x_60_ = lean_array_fget_borrowed(v_elems_19_, v___x_59_);
v___x_61_ = l_Lean_Json_getBool_x3f(v___x_60_);
if (lean_obj_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_69_; 
lean_dec(v_a_58_);
lean_dec(v_a_46_);
lean_dec(v_a_34_);
lean_dec_ref(v_bs_13_);
v_a_62_ = lean_ctor_get(v___x_61_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_69_ == 0)
{
v___x_64_ = v___x_61_;
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v___x_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_a_62_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
else
{
lean_object* v_a_70_; lean_object* v_bs_x27_71_; lean_object* v___x_72_; uint8_t v___x_73_; uint8_t v___x_74_; uint8_t v___x_75_; size_t v___x_76_; size_t v___x_77_; lean_object* v___x_78_; 
v_a_70_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_61_, 1);
v_bs_x27_71_ = lean_array_uset(v_bs_13_, v_i_12_, v___x_23_);
v___x_72_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_72_, 0, v_a_34_);
v___x_73_ = lean_unbox(v_a_46_);
lean_dec(v_a_46_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___x_73_);
v___x_74_ = lean_unbox(v_a_58_);
lean_dec(v_a_58_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1 + 1, v___x_74_);
v___x_75_ = lean_unbox(v_a_70_);
lean_dec(v_a_70_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1 + 2, v___x_75_);
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_add(v_i_12_, v___x_76_);
v___x_78_ = lean_array_uset(v_bs_x27_71_, v_i_12_, v___x_72_);
v_i_12_ = v___x_77_;
v_bs_13_ = v___x_78_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v_bs_13_);
goto v___jp_14_;
}
}
v___jp_14_:
{
lean_object* v___x_15_; 
v___x_15_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___closed__1));
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_80_, lean_object* v_i_81_, lean_object* v_bs_82_){
_start:
{
size_t v_sz_boxed_83_; size_t v_i_boxed_84_; lean_object* v_res_85_; 
v_sz_boxed_83_ = lean_unbox_usize(v_sz_80_);
lean_dec(v_sz_80_);
v_i_boxed_84_ = lean_unbox_usize(v_i_81_);
lean_dec(v_i_81_);
v_res_85_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_83_, v_i_boxed_84_, v_bs_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(lean_object* v_x_88_){
_start:
{
if (lean_obj_tag(v_x_88_) == 4)
{
lean_object* v_elems_89_; size_t v_sz_90_; size_t v___x_91_; lean_object* v___x_92_; 
v_elems_89_ = lean_ctor_get(v_x_88_, 0);
lean_inc_ref(v_elems_89_);
lean_dec_ref_known(v_x_88_, 1);
v_sz_90_ = lean_array_size(v_elems_89_);
v___x_91_ = ((size_t)0ULL);
v___x_92_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1_spec__2(v_sz_90_, v___x_91_, v_elems_89_);
return v___x_92_;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_93_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_94_ = lean_unsigned_to_nat(80u);
v___x_95_ = l_Lean_Json_pretty(v_x_88_, v___x_94_);
v___x_96_ = lean_string_append(v___x_93_, v___x_95_);
lean_dec_ref(v___x_95_);
v___x_97_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_98_ = lean_string_append(v___x_96_, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(lean_object* v_j_100_, lean_object* v_k_101_){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = l_Lean_Json_getObjValD(v_j_100_, v_k_101_);
v___x_103_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1(v___x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1___boxed(lean_object* v_j_104_, lean_object* v_k_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_j_104_, v_k_105_);
lean_dec_ref(v_k_105_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(lean_object* v_k_107_, lean_object* v_v_108_, lean_object* v_t_109_){
_start:
{
if (lean_obj_tag(v_t_109_) == 0)
{
lean_object* v_size_110_; lean_object* v_k_111_; lean_object* v_v_112_; lean_object* v_l_113_; lean_object* v_r_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_394_; 
v_size_110_ = lean_ctor_get(v_t_109_, 0);
v_k_111_ = lean_ctor_get(v_t_109_, 1);
v_v_112_ = lean_ctor_get(v_t_109_, 2);
v_l_113_ = lean_ctor_get(v_t_109_, 3);
v_r_114_ = lean_ctor_get(v_t_109_, 4);
v_isSharedCheck_394_ = !lean_is_exclusive(v_t_109_);
if (v_isSharedCheck_394_ == 0)
{
v___x_116_ = v_t_109_;
v_isShared_117_ = v_isSharedCheck_394_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_r_114_);
lean_inc(v_l_113_);
lean_inc(v_v_112_);
lean_inc(v_k_111_);
lean_inc(v_size_110_);
lean_dec(v_t_109_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_394_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
uint8_t v___x_118_; 
v___x_118_ = lean_string_compare(v_k_107_, v_k_111_);
switch(v___x_118_)
{
case 0:
{
lean_object* v_impl_119_; lean_object* v___x_120_; 
lean_dec(v_size_110_);
v_impl_119_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_107_, v_v_108_, v_l_113_);
v___x_120_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_114_) == 0)
{
lean_object* v_size_121_; lean_object* v_size_122_; lean_object* v_k_123_; lean_object* v_v_124_; lean_object* v_l_125_; lean_object* v_r_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_size_121_ = lean_ctor_get(v_r_114_, 0);
v_size_122_ = lean_ctor_get(v_impl_119_, 0);
v_k_123_ = lean_ctor_get(v_impl_119_, 1);
v_v_124_ = lean_ctor_get(v_impl_119_, 2);
v_l_125_ = lean_ctor_get(v_impl_119_, 3);
v_r_126_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_126_);
v___x_127_ = lean_unsigned_to_nat(3u);
v___x_128_ = lean_nat_mul(v___x_127_, v_size_121_);
v___x_129_ = lean_nat_dec_lt(v___x_128_, v_size_122_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
lean_dec(v_r_126_);
v___x_130_ = lean_nat_add(v___x_120_, v_size_122_);
v___x_131_ = lean_nat_add(v___x_130_, v_size_121_);
lean_dec(v___x_130_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 3, v_impl_119_);
lean_ctor_set(v___x_116_, 0, v___x_131_);
v___x_133_ = v___x_116_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v_r_114_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
else
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_200_; 
lean_inc(v_l_125_);
lean_inc(v_v_124_);
lean_inc(v_k_123_);
lean_inc(v_size_122_);
v_isSharedCheck_200_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_200_ == 0)
{
lean_object* v_unused_201_; lean_object* v_unused_202_; lean_object* v_unused_203_; lean_object* v_unused_204_; lean_object* v_unused_205_; 
v_unused_201_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_201_);
v_unused_202_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_202_);
v_unused_203_ = lean_ctor_get(v_impl_119_, 2);
lean_dec(v_unused_203_);
v_unused_204_ = lean_ctor_get(v_impl_119_, 1);
lean_dec(v_unused_204_);
v_unused_205_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_205_);
v___x_136_ = v_impl_119_;
v_isShared_137_ = v_isSharedCheck_200_;
goto v_resetjp_135_;
}
else
{
lean_dec(v_impl_119_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_200_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v_size_138_; lean_object* v_size_139_; lean_object* v_k_140_; lean_object* v_v_141_; lean_object* v_l_142_; lean_object* v_r_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v_size_138_ = lean_ctor_get(v_l_125_, 0);
v_size_139_ = lean_ctor_get(v_r_126_, 0);
v_k_140_ = lean_ctor_get(v_r_126_, 1);
v_v_141_ = lean_ctor_get(v_r_126_, 2);
v_l_142_ = lean_ctor_get(v_r_126_, 3);
v_r_143_ = lean_ctor_get(v_r_126_, 4);
v___x_144_ = lean_unsigned_to_nat(2u);
v___x_145_ = lean_nat_mul(v___x_144_, v_size_138_);
v___x_146_ = lean_nat_dec_lt(v_size_139_, v___x_145_);
lean_dec(v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_175_; 
lean_inc(v_r_143_);
lean_inc(v_l_142_);
lean_inc(v_v_141_);
lean_inc(v_k_140_);
v_isSharedCheck_175_ = !lean_is_exclusive(v_r_126_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; lean_object* v_unused_180_; 
v_unused_176_ = lean_ctor_get(v_r_126_, 4);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_r_126_, 3);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_r_126_, 2);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_r_126_, 1);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_r_126_, 0);
lean_dec(v_unused_180_);
v___x_148_ = v_r_126_;
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
else
{
lean_dec(v_r_126_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___x_163_; lean_object* v___y_165_; 
v___x_150_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_151_ = lean_nat_add(v___x_150_, v_size_121_);
lean_dec(v___x_150_);
v___x_163_ = lean_nat_add(v___x_120_, v_size_138_);
if (lean_obj_tag(v_l_142_) == 0)
{
lean_object* v_size_173_; 
v_size_173_ = lean_ctor_get(v_l_142_, 0);
lean_inc(v_size_173_);
v___y_165_ = v_size_173_;
goto v___jp_164_;
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_unsigned_to_nat(0u);
v___y_165_ = v___x_174_;
goto v___jp_164_;
}
v___jp_152_:
{
lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_156_ = lean_nat_add(v___y_154_, v___y_155_);
lean_dec(v___y_155_);
lean_dec(v___y_154_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 4, v_r_114_);
lean_ctor_set(v___x_148_, 3, v_r_143_);
lean_ctor_set(v___x_148_, 2, v_v_112_);
lean_ctor_set(v___x_148_, 1, v_k_111_);
lean_ctor_set(v___x_148_, 0, v___x_156_);
v___x_158_ = v___x_148_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_r_143_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_r_114_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_160_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v___x_158_);
lean_ctor_set(v___x_136_, 3, v___y_153_);
lean_ctor_set(v___x_136_, 2, v_v_141_);
lean_ctor_set(v___x_136_, 1, v_k_140_);
lean_ctor_set(v___x_136_, 0, v___x_151_);
v___x_160_ = v___x_136_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_140_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_141_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v___y_153_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
v___jp_164_:
{
lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_166_ = lean_nat_add(v___x_163_, v___y_165_);
lean_dec(v___y_165_);
lean_dec(v___x_163_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_l_142_);
lean_ctor_set(v___x_116_, 3, v_l_125_);
lean_ctor_set(v___x_116_, 2, v_v_124_);
lean_ctor_set(v___x_116_, 1, v_k_123_);
lean_ctor_set(v___x_116_, 0, v___x_166_);
v___x_168_ = v___x_116_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_l_142_);
v___x_168_ = v_reuseFailAlloc_172_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; 
v___x_169_ = lean_nat_add(v___x_120_, v_size_121_);
if (lean_obj_tag(v_r_143_) == 0)
{
lean_object* v_size_170_; 
v_size_170_ = lean_ctor_get(v_r_143_, 0);
lean_inc(v_size_170_);
v___y_153_ = v___x_168_;
v___y_154_ = v___x_169_;
v___y_155_ = v_size_170_;
goto v___jp_152_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = lean_unsigned_to_nat(0u);
v___y_153_ = v___x_168_;
v___y_154_ = v___x_169_;
v___y_155_ = v___x_171_;
goto v___jp_152_;
}
}
}
}
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
lean_del_object(v___x_116_);
v___x_181_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_182_ = lean_nat_add(v___x_181_, v_size_121_);
lean_dec(v___x_181_);
v___x_183_ = lean_nat_add(v___x_120_, v_size_121_);
v___x_184_ = lean_nat_add(v___x_183_, v_size_139_);
lean_dec(v___x_183_);
lean_inc_ref(v_r_114_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v_r_114_);
lean_ctor_set(v___x_136_, 3, v_r_126_);
lean_ctor_set(v___x_136_, 2, v_v_112_);
lean_ctor_set(v___x_136_, 1, v_k_111_);
lean_ctor_set(v___x_136_, 0, v___x_184_);
v___x_186_ = v___x_136_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_r_126_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_r_114_);
v___x_186_ = v_reuseFailAlloc_199_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_193_; 
v_isSharedCheck_193_ = !lean_is_exclusive(v_r_114_);
if (v_isSharedCheck_193_ == 0)
{
lean_object* v_unused_194_; lean_object* v_unused_195_; lean_object* v_unused_196_; lean_object* v_unused_197_; lean_object* v_unused_198_; 
v_unused_194_ = lean_ctor_get(v_r_114_, 4);
lean_dec(v_unused_194_);
v_unused_195_ = lean_ctor_get(v_r_114_, 3);
lean_dec(v_unused_195_);
v_unused_196_ = lean_ctor_get(v_r_114_, 2);
lean_dec(v_unused_196_);
v_unused_197_ = lean_ctor_get(v_r_114_, 1);
lean_dec(v_unused_197_);
v_unused_198_ = lean_ctor_get(v_r_114_, 0);
lean_dec(v_unused_198_);
v___x_188_ = v_r_114_;
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
else
{
lean_dec(v_r_114_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_193_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_191_; 
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v___x_186_);
lean_ctor_set(v___x_188_, 3, v_l_125_);
lean_ctor_set(v___x_188_, 2, v_v_124_);
lean_ctor_set(v___x_188_, 1, v_k_123_);
lean_ctor_set(v___x_188_, 0, v___x_182_);
v___x_191_ = v___x_188_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_192_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_192_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_192_, 4, v___x_186_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_206_; 
v_l_206_ = lean_ctor_get(v_impl_119_, 3);
if (lean_obj_tag(v_l_206_) == 0)
{
lean_object* v_r_207_; lean_object* v_k_208_; lean_object* v_v_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_220_; 
lean_inc_ref(v_l_206_);
v_r_207_ = lean_ctor_get(v_impl_119_, 4);
v_k_208_ = lean_ctor_get(v_impl_119_, 1);
v_v_209_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_220_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_220_ == 0)
{
lean_object* v_unused_221_; lean_object* v_unused_222_; 
v_unused_221_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_222_);
v___x_211_ = v_impl_119_;
v_isShared_212_ = v_isSharedCheck_220_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_r_207_);
lean_inc(v_v_209_);
lean_inc(v_k_208_);
lean_dec(v_impl_119_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_220_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_207_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 3, v_r_207_);
lean_ctor_set(v___x_211_, 2, v_v_112_);
lean_ctor_set(v___x_211_, 1, v_k_111_);
lean_ctor_set(v___x_211_, 0, v___x_120_);
v___x_215_ = v___x_211_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v_r_207_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v_r_207_);
v___x_215_ = v_reuseFailAlloc_219_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_217_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_215_);
lean_ctor_set(v___x_116_, 3, v_l_206_);
lean_ctor_set(v___x_116_, 2, v_v_209_);
lean_ctor_set(v___x_116_, 1, v_k_208_);
lean_ctor_set(v___x_116_, 0, v___x_213_);
v___x_217_ = v___x_116_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v___x_215_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
}
}
else
{
lean_object* v_r_223_; 
v_r_223_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_223_);
if (lean_obj_tag(v_r_223_) == 0)
{
lean_object* v_k_224_; lean_object* v_v_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_248_; 
lean_inc(v_l_206_);
v_k_224_ = lean_ctor_get(v_impl_119_, 1);
v_v_225_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_248_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_248_ == 0)
{
lean_object* v_unused_249_; lean_object* v_unused_250_; lean_object* v_unused_251_; 
v_unused_249_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_251_);
v___x_227_ = v_impl_119_;
v_isShared_228_ = v_isSharedCheck_248_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_v_225_);
lean_inc(v_k_224_);
lean_dec(v_impl_119_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_248_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v_k_229_; lean_object* v_v_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_244_; 
v_k_229_ = lean_ctor_get(v_r_223_, 1);
v_v_230_ = lean_ctor_get(v_r_223_, 2);
v_isSharedCheck_244_ = !lean_is_exclusive(v_r_223_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; lean_object* v_unused_246_; lean_object* v_unused_247_; 
v_unused_245_ = lean_ctor_get(v_r_223_, 4);
lean_dec(v_unused_245_);
v_unused_246_ = lean_ctor_get(v_r_223_, 3);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_r_223_, 0);
lean_dec(v_unused_247_);
v___x_232_ = v_r_223_;
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_v_230_);
lean_inc(v_k_229_);
lean_dec(v_r_223_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = lean_unsigned_to_nat(3u);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 4, v_l_206_);
lean_ctor_set(v___x_232_, 3, v_l_206_);
lean_ctor_set(v___x_232_, 2, v_v_225_);
lean_ctor_set(v___x_232_, 1, v_k_224_);
lean_ctor_set(v___x_232_, 0, v___x_120_);
v___x_236_ = v___x_232_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_k_224_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_v_225_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v_l_206_);
v___x_236_ = v_reuseFailAlloc_243_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_238_; 
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 4, v_l_206_);
lean_ctor_set(v___x_227_, 2, v_v_112_);
lean_ctor_set(v___x_227_, 1, v_k_111_);
lean_ctor_set(v___x_227_, 0, v___x_120_);
v___x_238_ = v___x_227_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_l_206_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_l_206_);
v___x_238_ = v_reuseFailAlloc_242_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_240_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_238_);
lean_ctor_set(v___x_116_, 3, v___x_236_);
lean_ctor_set(v___x_116_, 2, v_v_230_);
lean_ctor_set(v___x_116_, 1, v_k_229_);
lean_ctor_set(v___x_116_, 0, v___x_234_);
v___x_240_ = v___x_116_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_k_229_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_v_230_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_unsigned_to_nat(2u);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_r_223_);
lean_ctor_set(v___x_116_, 3, v_impl_119_);
lean_ctor_set(v___x_116_, 0, v___x_252_);
v___x_254_ = v___x_116_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_r_223_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
case 1:
{
lean_object* v___x_257_; 
lean_dec(v_v_112_);
lean_dec(v_k_111_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 2, v_v_108_);
lean_ctor_set(v___x_116_, 1, v_k_107_);
v___x_257_ = v___x_116_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_size_110_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_k_107_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_v_108_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v_r_114_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
default: 
{
lean_object* v_impl_259_; lean_object* v___x_260_; 
lean_dec(v_size_110_);
v_impl_259_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_107_, v_v_108_, v_r_114_);
v___x_260_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_113_) == 0)
{
lean_object* v_size_261_; lean_object* v_size_262_; lean_object* v_k_263_; lean_object* v_v_264_; lean_object* v_l_265_; lean_object* v_r_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v_size_261_ = lean_ctor_get(v_l_113_, 0);
v_size_262_ = lean_ctor_get(v_impl_259_, 0);
v_k_263_ = lean_ctor_get(v_impl_259_, 1);
v_v_264_ = lean_ctor_get(v_impl_259_, 2);
v_l_265_ = lean_ctor_get(v_impl_259_, 3);
lean_inc(v_l_265_);
v_r_266_ = lean_ctor_get(v_impl_259_, 4);
v___x_267_ = lean_unsigned_to_nat(3u);
v___x_268_ = lean_nat_mul(v___x_267_, v_size_261_);
v___x_269_ = lean_nat_dec_lt(v___x_268_, v_size_262_);
lean_dec(v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_273_; 
lean_dec(v_l_265_);
v___x_270_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_271_ = lean_nat_add(v___x_270_, v_size_262_);
lean_dec(v___x_270_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_impl_259_);
lean_ctor_set(v___x_116_, 0, v___x_271_);
v___x_273_ = v___x_116_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v_impl_259_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
else
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_338_; 
lean_inc(v_r_266_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
lean_inc(v_size_262_);
v_isSharedCheck_338_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_338_ == 0)
{
lean_object* v_unused_339_; lean_object* v_unused_340_; lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; 
v_unused_339_ = lean_ctor_get(v_impl_259_, 4);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_340_);
v_unused_341_ = lean_ctor_get(v_impl_259_, 2);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_impl_259_, 1);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_343_);
v___x_276_ = v_impl_259_;
v_isShared_277_ = v_isSharedCheck_338_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_impl_259_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_338_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_size_278_; lean_object* v_k_279_; lean_object* v_v_280_; lean_object* v_l_281_; lean_object* v_r_282_; lean_object* v_size_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v_size_278_ = lean_ctor_get(v_l_265_, 0);
v_k_279_ = lean_ctor_get(v_l_265_, 1);
v_v_280_ = lean_ctor_get(v_l_265_, 2);
v_l_281_ = lean_ctor_get(v_l_265_, 3);
v_r_282_ = lean_ctor_get(v_l_265_, 4);
v_size_283_ = lean_ctor_get(v_r_266_, 0);
v___x_284_ = lean_unsigned_to_nat(2u);
v___x_285_ = lean_nat_mul(v___x_284_, v_size_283_);
v___x_286_ = lean_nat_dec_lt(v_size_278_, v___x_285_);
lean_dec(v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_314_; 
lean_inc(v_r_282_);
lean_inc(v_l_281_);
lean_inc(v_v_280_);
lean_inc(v_k_279_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_l_265_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; lean_object* v_unused_317_; lean_object* v_unused_318_; lean_object* v_unused_319_; 
v_unused_315_ = lean_ctor_get(v_l_265_, 4);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_l_265_, 3);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_l_265_, 2);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_l_265_, 1);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v_l_265_, 0);
lean_dec(v_unused_319_);
v___x_288_ = v_l_265_;
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
else
{
lean_dec(v_l_265_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v___y_304_; 
v___x_290_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_291_ = lean_nat_add(v___x_290_, v_size_262_);
lean_dec(v_size_262_);
if (lean_obj_tag(v_l_281_) == 0)
{
lean_object* v_size_312_; 
v_size_312_ = lean_ctor_get(v_l_281_, 0);
lean_inc(v_size_312_);
v___y_304_ = v_size_312_;
goto v___jp_303_;
}
else
{
lean_object* v___x_313_; 
v___x_313_ = lean_unsigned_to_nat(0u);
v___y_304_ = v___x_313_;
goto v___jp_303_;
}
v___jp_292_:
{
lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_296_ = lean_nat_add(v___y_294_, v___y_295_);
lean_dec(v___y_295_);
lean_dec(v___y_294_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 4, v_r_266_);
lean_ctor_set(v___x_288_, 3, v_r_282_);
lean_ctor_set(v___x_288_, 2, v_v_264_);
lean_ctor_set(v___x_288_, 1, v_k_263_);
lean_ctor_set(v___x_288_, 0, v___x_296_);
v___x_298_ = v___x_288_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v_r_282_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_r_266_);
v___x_298_ = v_reuseFailAlloc_302_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_300_; 
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v___x_298_);
lean_ctor_set(v___x_276_, 3, v___y_293_);
lean_ctor_set(v___x_276_, 2, v_v_280_);
lean_ctor_set(v___x_276_, 1, v_k_279_);
lean_ctor_set(v___x_276_, 0, v___x_291_);
v___x_300_ = v___x_276_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_k_279_);
lean_ctor_set(v_reuseFailAlloc_301_, 2, v_v_280_);
lean_ctor_set(v_reuseFailAlloc_301_, 3, v___y_293_);
lean_ctor_set(v_reuseFailAlloc_301_, 4, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
v___jp_303_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = lean_nat_add(v___x_290_, v___y_304_);
lean_dec(v___y_304_);
lean_dec(v___x_290_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_l_281_);
lean_ctor_set(v___x_116_, 0, v___x_305_);
v___x_307_ = v___x_116_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_311_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_311_, 4, v_l_281_);
v___x_307_ = v_reuseFailAlloc_311_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; 
v___x_308_ = lean_nat_add(v___x_260_, v_size_283_);
if (lean_obj_tag(v_r_282_) == 0)
{
lean_object* v_size_309_; 
v_size_309_ = lean_ctor_get(v_r_282_, 0);
lean_inc(v_size_309_);
v___y_293_ = v___x_307_;
v___y_294_ = v___x_308_;
v___y_295_ = v_size_309_;
goto v___jp_292_;
}
else
{
lean_object* v___x_310_; 
v___x_310_ = lean_unsigned_to_nat(0u);
v___y_293_ = v___x_307_;
v___y_294_ = v___x_308_;
v___y_295_ = v___x_310_;
goto v___jp_292_;
}
}
}
}
}
else
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
lean_del_object(v___x_116_);
v___x_320_ = lean_nat_add(v___x_260_, v_size_261_);
v___x_321_ = lean_nat_add(v___x_320_, v_size_262_);
lean_dec(v_size_262_);
v___x_322_ = lean_nat_add(v___x_320_, v_size_278_);
lean_dec(v___x_320_);
lean_inc_ref(v_l_113_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 4, v_l_265_);
lean_ctor_set(v___x_276_, 3, v_l_113_);
lean_ctor_set(v___x_276_, 2, v_v_112_);
lean_ctor_set(v___x_276_, 1, v_k_111_);
lean_ctor_set(v___x_276_, 0, v___x_322_);
v___x_324_ = v___x_276_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_337_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_337_, 3, v_l_113_);
lean_ctor_set(v_reuseFailAlloc_337_, 4, v_l_265_);
v___x_324_ = v_reuseFailAlloc_337_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_331_; 
v_isSharedCheck_331_ = !lean_is_exclusive(v_l_113_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; 
v_unused_332_ = lean_ctor_get(v_l_113_, 4);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_l_113_, 3);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_l_113_, 2);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_l_113_, 1);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_l_113_, 0);
lean_dec(v_unused_336_);
v___x_326_ = v_l_113_;
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
else
{
lean_dec(v_l_113_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_329_; 
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 4, v_r_266_);
lean_ctor_set(v___x_326_, 3, v___x_324_);
lean_ctor_set(v___x_326_, 2, v_v_264_);
lean_ctor_set(v___x_326_, 1, v_k_263_);
lean_ctor_set(v___x_326_, 0, v___x_321_);
v___x_329_ = v___x_326_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v_r_266_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_344_; 
v_l_344_ = lean_ctor_get(v_impl_259_, 3);
lean_inc(v_l_344_);
if (lean_obj_tag(v_l_344_) == 0)
{
lean_object* v_r_345_; lean_object* v_k_346_; lean_object* v_v_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_370_; 
v_r_345_ = lean_ctor_get(v_impl_259_, 4);
v_k_346_ = lean_ctor_get(v_impl_259_, 1);
v_v_347_ = lean_ctor_get(v_impl_259_, 2);
v_isSharedCheck_370_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; lean_object* v_unused_372_; 
v_unused_371_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_371_);
v_unused_372_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_372_);
v___x_349_ = v_impl_259_;
v_isShared_350_ = v_isSharedCheck_370_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_r_345_);
lean_inc(v_v_347_);
lean_inc(v_k_346_);
lean_dec(v_impl_259_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_370_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v_k_351_; lean_object* v_v_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_366_; 
v_k_351_ = lean_ctor_get(v_l_344_, 1);
v_v_352_ = lean_ctor_get(v_l_344_, 2);
v_isSharedCheck_366_ = !lean_is_exclusive(v_l_344_);
if (v_isSharedCheck_366_ == 0)
{
lean_object* v_unused_367_; lean_object* v_unused_368_; lean_object* v_unused_369_; 
v_unused_367_ = lean_ctor_get(v_l_344_, 4);
lean_dec(v_unused_367_);
v_unused_368_ = lean_ctor_get(v_l_344_, 3);
lean_dec(v_unused_368_);
v_unused_369_ = lean_ctor_get(v_l_344_, 0);
lean_dec(v_unused_369_);
v___x_354_ = v_l_344_;
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_v_352_);
lean_inc(v_k_351_);
lean_dec(v_l_344_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_356_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_345_, 2);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 4, v_r_345_);
lean_ctor_set(v___x_354_, 3, v_r_345_);
lean_ctor_set(v___x_354_, 2, v_v_112_);
lean_ctor_set(v___x_354_, 1, v_k_111_);
lean_ctor_set(v___x_354_, 0, v___x_260_);
v___x_358_ = v___x_354_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_r_345_);
lean_ctor_set(v_reuseFailAlloc_365_, 4, v_r_345_);
v___x_358_ = v_reuseFailAlloc_365_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_360_; 
lean_inc(v_r_345_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 3, v_r_345_);
lean_ctor_set(v___x_349_, 0, v___x_260_);
v___x_360_ = v___x_349_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_k_346_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_v_347_);
lean_ctor_set(v_reuseFailAlloc_364_, 3, v_r_345_);
lean_ctor_set(v_reuseFailAlloc_364_, 4, v_r_345_);
v___x_360_ = v_reuseFailAlloc_364_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_362_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___x_360_);
lean_ctor_set(v___x_116_, 3, v___x_358_);
lean_ctor_set(v___x_116_, 2, v_v_352_);
lean_ctor_set(v___x_116_, 1, v_k_351_);
lean_ctor_set(v___x_116_, 0, v___x_356_);
v___x_362_ = v___x_116_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_k_351_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_v_352_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v___x_360_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
}
}
else
{
lean_object* v_r_373_; 
v_r_373_ = lean_ctor_get(v_impl_259_, 4);
lean_inc(v_r_373_);
if (lean_obj_tag(v_r_373_) == 0)
{
lean_object* v_k_374_; lean_object* v_v_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_386_; 
v_k_374_ = lean_ctor_get(v_impl_259_, 1);
v_v_375_ = lean_ctor_get(v_impl_259_, 2);
v_isSharedCheck_386_ = !lean_is_exclusive(v_impl_259_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; lean_object* v_unused_388_; lean_object* v_unused_389_; 
v_unused_387_ = lean_ctor_get(v_impl_259_, 4);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_impl_259_, 3);
lean_dec(v_unused_388_);
v_unused_389_ = lean_ctor_get(v_impl_259_, 0);
lean_dec(v_unused_389_);
v___x_377_ = v_impl_259_;
v_isShared_378_ = v_isSharedCheck_386_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_v_375_);
lean_inc(v_k_374_);
lean_dec(v_impl_259_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_386_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_unsigned_to_nat(3u);
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 4, v_l_344_);
lean_ctor_set(v___x_377_, 2, v_v_112_);
lean_ctor_set(v___x_377_, 1, v_k_111_);
lean_ctor_set(v___x_377_, 0, v___x_260_);
v___x_381_ = v___x_377_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_385_, 3, v_l_344_);
lean_ctor_set(v_reuseFailAlloc_385_, 4, v_l_344_);
v___x_381_ = v_reuseFailAlloc_385_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_383_; 
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_r_373_);
lean_ctor_set(v___x_116_, 3, v___x_381_);
lean_ctor_set(v___x_116_, 2, v_v_375_);
lean_ctor_set(v___x_116_, 1, v_k_374_);
lean_ctor_set(v___x_116_, 0, v___x_379_);
v___x_383_ = v___x_116_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_379_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_k_374_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v_v_375_);
lean_ctor_set(v_reuseFailAlloc_384_, 3, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_384_, 4, v_r_373_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = lean_unsigned_to_nat(2u);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_impl_259_);
lean_ctor_set(v___x_116_, 3, v_r_373_);
lean_ctor_set(v___x_116_, 0, v___x_390_);
v___x_392_ = v___x_116_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v_r_373_);
lean_ctor_set(v_reuseFailAlloc_393_, 4, v_impl_259_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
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
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
lean_ctor_set(v___x_396_, 1, v_k_107_);
lean_ctor_set(v___x_396_, 2, v_v_108_);
lean_ctor_set(v___x_396_, 3, v_t_109_);
lean_ctor_set(v___x_396_, 4, v_t_109_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(lean_object* v_init_401_, lean_object* v_x_402_){
_start:
{
if (lean_obj_tag(v_x_402_) == 0)
{
lean_object* v_k_403_; lean_object* v_v_404_; lean_object* v_l_405_; lean_object* v_r_406_; lean_object* v___x_407_; 
v_k_403_ = lean_ctor_get(v_x_402_, 1);
lean_inc(v_k_403_);
v_v_404_ = lean_ctor_get(v_x_402_, 2);
lean_inc(v_v_404_);
v_l_405_ = lean_ctor_get(v_x_402_, 3);
lean_inc(v_l_405_);
v_r_406_ = lean_ctor_get(v_x_402_, 4);
lean_inc(v_r_406_);
lean_dec_ref_known(v_x_402_, 5);
v___x_407_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(v_init_401_, v_l_405_);
if (lean_obj_tag(v___x_407_) == 0)
{
lean_dec(v_r_406_);
lean_dec(v_v_404_);
lean_dec(v_k_403_);
return v___x_407_;
}
else
{
if (lean_obj_tag(v_v_404_) == 4)
{
lean_object* v_a_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_522_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_522_ == 0)
{
v___x_410_ = v___x_407_;
v_isShared_411_ = v_isSharedCheck_522_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_a_408_);
lean_dec(v___x_407_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_522_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_elems_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_elems_412_ = lean_ctor_get(v_v_404_, 0);
lean_inc_ref(v_elems_412_);
lean_dec_ref_known(v_v_404_, 1);
v___x_413_ = lean_array_get_size(v_elems_412_);
v___x_414_ = lean_unsigned_to_nat(8u);
v___x_415_ = lean_nat_dec_eq(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_420_; 
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v___x_416_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__0));
v___x_417_ = l_Nat_reprFast(v___x_413_);
v___x_418_ = lean_string_append(v___x_416_, v___x_417_);
lean_dec_ref(v___x_417_);
if (v_isShared_411_ == 0)
{
lean_ctor_set_tag(v___x_410_, 0);
lean_ctor_set(v___x_410_, 0, v___x_418_);
v___x_420_ = v___x_410_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v___x_418_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
else
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
lean_del_object(v___x_410_);
v___x_422_ = lean_box(0);
v___x_423_ = lean_unsigned_to_nat(0u);
v___x_424_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_423_);
lean_inc(v___x_424_);
v___x_425_ = l_Lean_Json_getNat_x3f(v___x_424_);
if (lean_obj_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_433_; 
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_433_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_433_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_431_; 
if (v_isShared_429_ == 0)
{
v___x_431_ = v___x_428_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_426_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
else
{
lean_object* v_a_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v_a_434_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_425_, 1);
v___x_435_ = lean_unsigned_to_nat(1u);
v___x_436_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_435_);
lean_inc(v___x_436_);
v___x_437_ = l_Lean_Json_getNat_x3f(v___x_436_);
if (lean_obj_tag(v___x_437_) == 0)
{
lean_object* v_a_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_445_; 
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_438_ = lean_ctor_get(v___x_437_, 0);
v_isSharedCheck_445_ = !lean_is_exclusive(v___x_437_);
if (v_isSharedCheck_445_ == 0)
{
v___x_440_ = v___x_437_;
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_a_438_);
lean_dec(v___x_437_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_445_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_443_; 
if (v_isShared_441_ == 0)
{
v___x_443_ = v___x_440_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_a_438_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
}
else
{
lean_object* v_a_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v_a_446_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v___x_437_, 1);
v___x_447_ = lean_unsigned_to_nat(2u);
v___x_448_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_447_);
lean_inc(v___x_448_);
v___x_449_ = l_Lean_Json_getNat_x3f(v___x_448_);
if (lean_obj_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_450_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_449_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v_a_458_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_458_);
lean_dec_ref_known(v___x_449_, 1);
v___x_459_ = lean_unsigned_to_nat(3u);
v___x_460_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_459_);
lean_inc(v___x_460_);
v___x_461_ = l_Lean_Json_getNat_x3f(v___x_460_);
if (lean_obj_tag(v___x_461_) == 0)
{
lean_object* v_a_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_469_; 
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_462_ = lean_ctor_get(v___x_461_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_461_);
if (v_isSharedCheck_469_ == 0)
{
v___x_464_ = v___x_461_;
v_isShared_465_ = v_isSharedCheck_469_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_a_462_);
lean_dec(v___x_461_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_469_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_467_; 
if (v_isShared_465_ == 0)
{
v___x_467_ = v___x_464_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_a_462_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
else
{
lean_object* v_a_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_a_470_ = lean_ctor_get(v___x_461_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_461_, 1);
v___x_471_ = lean_unsigned_to_nat(4u);
v___x_472_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_471_);
lean_inc(v___x_472_);
v___x_473_ = l_Lean_Json_getNat_x3f(v___x_472_);
if (lean_obj_tag(v___x_473_) == 0)
{
lean_object* v_a_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_481_; 
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_474_ = lean_ctor_get(v___x_473_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_473_);
if (v_isSharedCheck_481_ == 0)
{
v___x_476_ = v___x_473_;
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_a_474_);
lean_dec(v___x_473_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_481_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v___x_479_; 
if (v_isShared_477_ == 0)
{
v___x_479_ = v___x_476_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_a_474_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
}
else
{
lean_object* v_a_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_a_482_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_a_482_);
lean_dec_ref_known(v___x_473_, 1);
v___x_483_ = lean_unsigned_to_nat(5u);
v___x_484_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_483_);
lean_inc(v___x_484_);
v___x_485_ = l_Lean_Json_getNat_x3f(v___x_484_);
if (lean_obj_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
else
{
lean_object* v_a_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v_a_494_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_494_);
lean_dec_ref_known(v___x_485_, 1);
v___x_495_ = lean_unsigned_to_nat(6u);
v___x_496_ = lean_array_get_borrowed(v___x_422_, v_elems_412_, v___x_495_);
lean_inc(v___x_496_);
v___x_497_ = l_Lean_Json_getNat_x3f(v___x_496_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
lean_dec(v_a_494_);
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec_ref(v_elems_412_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_498_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_497_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_497_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v_a_506_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_497_, 1);
v___x_507_ = lean_unsigned_to_nat(7u);
v___x_508_ = lean_array_get(v___x_422_, v_elems_412_, v___x_507_);
lean_dec_ref(v_elems_412_);
v___x_509_ = l_Lean_Json_getNat_x3f(v___x_508_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_517_; 
lean_dec(v_a_506_);
lean_dec(v_a_494_);
lean_dec(v_a_482_);
lean_dec(v_a_470_);
lean_dec(v_a_458_);
lean_dec(v_a_446_);
lean_dec(v_a_434_);
lean_dec(v_a_408_);
lean_dec(v_r_406_);
lean_dec(v_k_403_);
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_517_ == 0)
{
v___x_512_ = v___x_509_;
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_513_ == 0)
{
v___x_515_ = v___x_512_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_a_510_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
else
{
lean_object* v_a_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v_a_518_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v___x_509_, 1);
v___x_519_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_519_, 0, v_a_434_);
lean_ctor_set(v___x_519_, 1, v_a_446_);
lean_ctor_set(v___x_519_, 2, v_a_458_);
lean_ctor_set(v___x_519_, 3, v_a_470_);
lean_ctor_set(v___x_519_, 4, v_a_482_);
lean_ctor_set(v___x_519_, 5, v_a_494_);
lean_ctor_set(v___x_519_, 6, v_a_506_);
lean_ctor_set(v___x_519_, 7, v_a_518_);
v___x_520_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_403_, v___x_519_, v_a_408_);
v_init_401_ = v___x_520_;
v_x_402_ = v_r_406_;
goto _start;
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
}
else
{
lean_object* v___x_523_; 
lean_dec_ref_known(v___x_407_, 1);
lean_dec(v_r_406_);
lean_dec(v_v_404_);
lean_dec(v_k_403_);
v___x_523_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10___closed__2));
return v___x_523_;
}
}
}
else
{
lean_object* v___x_524_; 
v___x_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_524_, 0, v_init_401_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(lean_object* v_j_525_, lean_object* v_k_526_){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = l_Lean_Json_getObjValD(v_j_525_, v_k_526_);
v___x_528_ = l_Lean_Json_getObj_x3f(v___x_527_);
if (lean_obj_tag(v___x_528_) == 0)
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
v_a_529_ = lean_ctor_get(v___x_528_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_528_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_528_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_528_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
else
{
lean_object* v_a_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v_a_537_ = lean_ctor_get(v___x_528_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_528_, 1);
v___x_538_ = lean_box(1);
v___x_539_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__10(v___x_538_, v_a_537_);
return v___x_539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3___boxed(lean_object* v_j_540_, lean_object* v_k_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_j_540_, v_k_541_);
lean_dec_ref(v_k_541_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(lean_object* v_k_543_, lean_object* v_v_544_, lean_object* v_t_545_){
_start:
{
if (lean_obj_tag(v_t_545_) == 0)
{
lean_object* v_size_546_; lean_object* v_k_547_; lean_object* v_v_548_; lean_object* v_l_549_; lean_object* v_r_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_830_; 
v_size_546_ = lean_ctor_get(v_t_545_, 0);
v_k_547_ = lean_ctor_get(v_t_545_, 1);
v_v_548_ = lean_ctor_get(v_t_545_, 2);
v_l_549_ = lean_ctor_get(v_t_545_, 3);
v_r_550_ = lean_ctor_get(v_t_545_, 4);
v_isSharedCheck_830_ = !lean_is_exclusive(v_t_545_);
if (v_isSharedCheck_830_ == 0)
{
v___x_552_ = v_t_545_;
v_isShared_553_ = v_isSharedCheck_830_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_r_550_);
lean_inc(v_l_549_);
lean_inc(v_v_548_);
lean_inc(v_k_547_);
lean_inc(v_size_546_);
lean_dec(v_t_545_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_830_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_Lsp_instOrdRefIdent_ord(v_k_543_, v_k_547_);
switch(v___x_554_)
{
case 0:
{
lean_object* v_impl_555_; lean_object* v___x_556_; 
lean_dec(v_size_546_);
v_impl_555_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_543_, v_v_544_, v_l_549_);
v___x_556_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_550_) == 0)
{
lean_object* v_size_557_; lean_object* v_size_558_; lean_object* v_k_559_; lean_object* v_v_560_; lean_object* v_l_561_; lean_object* v_r_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v_size_557_ = lean_ctor_get(v_r_550_, 0);
v_size_558_ = lean_ctor_get(v_impl_555_, 0);
v_k_559_ = lean_ctor_get(v_impl_555_, 1);
v_v_560_ = lean_ctor_get(v_impl_555_, 2);
v_l_561_ = lean_ctor_get(v_impl_555_, 3);
v_r_562_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_562_);
v___x_563_ = lean_unsigned_to_nat(3u);
v___x_564_ = lean_nat_mul(v___x_563_, v_size_557_);
v___x_565_ = lean_nat_dec_lt(v___x_564_, v_size_558_);
lean_dec(v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
lean_dec(v_r_562_);
v___x_566_ = lean_nat_add(v___x_556_, v_size_558_);
v___x_567_ = lean_nat_add(v___x_566_, v_size_557_);
lean_dec(v___x_566_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 3, v_impl_555_);
lean_ctor_set(v___x_552_, 0, v___x_567_);
v___x_569_ = v___x_552_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_550_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
else
{
lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_636_; 
lean_inc(v_l_561_);
lean_inc(v_v_560_);
lean_inc(v_k_559_);
lean_inc(v_size_558_);
v_isSharedCheck_636_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; lean_object* v_unused_638_; lean_object* v_unused_639_; lean_object* v_unused_640_; lean_object* v_unused_641_; 
v_unused_637_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_638_);
v_unused_639_ = lean_ctor_get(v_impl_555_, 2);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v_impl_555_, 1);
lean_dec(v_unused_640_);
v_unused_641_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_641_);
v___x_572_ = v_impl_555_;
v_isShared_573_ = v_isSharedCheck_636_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_impl_555_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_636_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v_size_574_; lean_object* v_size_575_; lean_object* v_k_576_; lean_object* v_v_577_; lean_object* v_l_578_; lean_object* v_r_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_size_574_ = lean_ctor_get(v_l_561_, 0);
v_size_575_ = lean_ctor_get(v_r_562_, 0);
v_k_576_ = lean_ctor_get(v_r_562_, 1);
v_v_577_ = lean_ctor_get(v_r_562_, 2);
v_l_578_ = lean_ctor_get(v_r_562_, 3);
v_r_579_ = lean_ctor_get(v_r_562_, 4);
v___x_580_ = lean_unsigned_to_nat(2u);
v___x_581_ = lean_nat_mul(v___x_580_, v_size_574_);
v___x_582_ = lean_nat_dec_lt(v_size_575_, v___x_581_);
lean_dec(v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_611_; 
lean_inc(v_r_579_);
lean_inc(v_l_578_);
lean_inc(v_v_577_);
lean_inc(v_k_576_);
v_isSharedCheck_611_ = !lean_is_exclusive(v_r_562_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; lean_object* v_unused_615_; lean_object* v_unused_616_; 
v_unused_612_ = lean_ctor_get(v_r_562_, 4);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v_r_562_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_r_562_, 2);
lean_dec(v_unused_614_);
v_unused_615_ = lean_ctor_get(v_r_562_, 1);
lean_dec(v_unused_615_);
v_unused_616_ = lean_ctor_get(v_r_562_, 0);
lean_dec(v_unused_616_);
v___x_584_ = v_r_562_;
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
else
{
lean_dec(v_r_562_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_611_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___x_599_; lean_object* v___y_601_; 
v___x_586_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_587_ = lean_nat_add(v___x_586_, v_size_557_);
lean_dec(v___x_586_);
v___x_599_ = lean_nat_add(v___x_556_, v_size_574_);
if (lean_obj_tag(v_l_578_) == 0)
{
lean_object* v_size_609_; 
v_size_609_ = lean_ctor_get(v_l_578_, 0);
lean_inc(v_size_609_);
v___y_601_ = v_size_609_;
goto v___jp_600_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_unsigned_to_nat(0u);
v___y_601_ = v___x_610_;
goto v___jp_600_;
}
v___jp_588_:
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = lean_nat_add(v___y_589_, v___y_591_);
lean_dec(v___y_591_);
lean_dec(v___y_589_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 4, v_r_550_);
lean_ctor_set(v___x_584_, 3, v_r_579_);
lean_ctor_set(v___x_584_, 2, v_v_548_);
lean_ctor_set(v___x_584_, 1, v_k_547_);
lean_ctor_set(v___x_584_, 0, v___x_592_);
v___x_594_ = v___x_584_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v_r_579_);
lean_ctor_set(v_reuseFailAlloc_598_, 4, v_r_550_);
v___x_594_ = v_reuseFailAlloc_598_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_596_; 
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v___x_594_);
lean_ctor_set(v___x_572_, 3, v___y_590_);
lean_ctor_set(v___x_572_, 2, v_v_577_);
lean_ctor_set(v___x_572_, 1, v_k_576_);
lean_ctor_set(v___x_572_, 0, v___x_587_);
v___x_596_ = v___x_572_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_k_576_);
lean_ctor_set(v_reuseFailAlloc_597_, 2, v_v_577_);
lean_ctor_set(v_reuseFailAlloc_597_, 3, v___y_590_);
lean_ctor_set(v_reuseFailAlloc_597_, 4, v___x_594_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_602_ = lean_nat_add(v___x_599_, v___y_601_);
lean_dec(v___y_601_);
lean_dec(v___x_599_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_l_578_);
lean_ctor_set(v___x_552_, 3, v_l_561_);
lean_ctor_set(v___x_552_, 2, v_v_560_);
lean_ctor_set(v___x_552_, 1, v_k_559_);
lean_ctor_set(v___x_552_, 0, v___x_602_);
v___x_604_ = v___x_552_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v_l_578_);
v___x_604_ = v_reuseFailAlloc_608_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; 
v___x_605_ = lean_nat_add(v___x_556_, v_size_557_);
if (lean_obj_tag(v_r_579_) == 0)
{
lean_object* v_size_606_; 
v_size_606_ = lean_ctor_get(v_r_579_, 0);
lean_inc(v_size_606_);
v___y_589_ = v___x_605_;
v___y_590_ = v___x_604_;
v___y_591_ = v_size_606_;
goto v___jp_588_;
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_unsigned_to_nat(0u);
v___y_589_ = v___x_605_;
v___y_590_ = v___x_604_;
v___y_591_ = v___x_607_;
goto v___jp_588_;
}
}
}
}
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
lean_del_object(v___x_552_);
v___x_617_ = lean_nat_add(v___x_556_, v_size_558_);
lean_dec(v_size_558_);
v___x_618_ = lean_nat_add(v___x_617_, v_size_557_);
lean_dec(v___x_617_);
v___x_619_ = lean_nat_add(v___x_556_, v_size_557_);
v___x_620_ = lean_nat_add(v___x_619_, v_size_575_);
lean_dec(v___x_619_);
lean_inc_ref(v_r_550_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v_r_550_);
lean_ctor_set(v___x_572_, 3, v_r_562_);
lean_ctor_set(v___x_572_, 2, v_v_548_);
lean_ctor_set(v___x_572_, 1, v_k_547_);
lean_ctor_set(v___x_572_, 0, v___x_620_);
v___x_622_ = v___x_572_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_635_, 3, v_r_562_);
lean_ctor_set(v_reuseFailAlloc_635_, 4, v_r_550_);
v___x_622_ = v_reuseFailAlloc_635_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_629_; 
v_isSharedCheck_629_ = !lean_is_exclusive(v_r_550_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; lean_object* v_unused_631_; lean_object* v_unused_632_; lean_object* v_unused_633_; lean_object* v_unused_634_; 
v_unused_630_ = lean_ctor_get(v_r_550_, 4);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_r_550_, 3);
lean_dec(v_unused_631_);
v_unused_632_ = lean_ctor_get(v_r_550_, 2);
lean_dec(v_unused_632_);
v_unused_633_ = lean_ctor_get(v_r_550_, 1);
lean_dec(v_unused_633_);
v_unused_634_ = lean_ctor_get(v_r_550_, 0);
lean_dec(v_unused_634_);
v___x_624_ = v_r_550_;
v_isShared_625_ = v_isSharedCheck_629_;
goto v_resetjp_623_;
}
else
{
lean_dec(v_r_550_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_629_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_627_; 
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v___x_622_);
lean_ctor_set(v___x_624_, 3, v_l_561_);
lean_ctor_set(v___x_624_, 2, v_v_560_);
lean_ctor_set(v___x_624_, 1, v_k_559_);
lean_ctor_set(v___x_624_, 0, v___x_618_);
v___x_627_ = v___x_624_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_k_559_);
lean_ctor_set(v_reuseFailAlloc_628_, 2, v_v_560_);
lean_ctor_set(v_reuseFailAlloc_628_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_628_, 4, v___x_622_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_642_; 
v_l_642_ = lean_ctor_get(v_impl_555_, 3);
if (lean_obj_tag(v_l_642_) == 0)
{
lean_object* v_r_643_; lean_object* v_k_644_; lean_object* v_v_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_656_; 
lean_inc_ref(v_l_642_);
v_r_643_ = lean_ctor_get(v_impl_555_, 4);
v_k_644_ = lean_ctor_get(v_impl_555_, 1);
v_v_645_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_656_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; lean_object* v_unused_658_; 
v_unused_657_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_657_);
v_unused_658_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_658_);
v___x_647_ = v_impl_555_;
v_isShared_648_ = v_isSharedCheck_656_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_r_643_);
lean_inc(v_v_645_);
lean_inc(v_k_644_);
lean_dec(v_impl_555_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_656_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v___x_651_; 
v___x_649_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_643_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 3, v_r_643_);
lean_ctor_set(v___x_647_, 2, v_v_548_);
lean_ctor_set(v___x_647_, 1, v_k_547_);
lean_ctor_set(v___x_647_, 0, v___x_556_);
v___x_651_ = v___x_647_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_655_, 3, v_r_643_);
lean_ctor_set(v_reuseFailAlloc_655_, 4, v_r_643_);
v___x_651_ = v_reuseFailAlloc_655_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_object* v___x_653_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_651_);
lean_ctor_set(v___x_552_, 3, v_l_642_);
lean_ctor_set(v___x_552_, 2, v_v_645_);
lean_ctor_set(v___x_552_, 1, v_k_644_);
lean_ctor_set(v___x_552_, 0, v___x_649_);
v___x_653_ = v___x_552_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_k_644_);
lean_ctor_set(v_reuseFailAlloc_654_, 2, v_v_645_);
lean_ctor_set(v_reuseFailAlloc_654_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_654_, 4, v___x_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
else
{
lean_object* v_r_659_; 
v_r_659_ = lean_ctor_get(v_impl_555_, 4);
lean_inc(v_r_659_);
if (lean_obj_tag(v_r_659_) == 0)
{
lean_object* v_k_660_; lean_object* v_v_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_684_; 
lean_inc(v_l_642_);
v_k_660_ = lean_ctor_get(v_impl_555_, 1);
v_v_661_ = lean_ctor_get(v_impl_555_, 2);
v_isSharedCheck_684_ = !lean_is_exclusive(v_impl_555_);
if (v_isSharedCheck_684_ == 0)
{
lean_object* v_unused_685_; lean_object* v_unused_686_; lean_object* v_unused_687_; 
v_unused_685_ = lean_ctor_get(v_impl_555_, 4);
lean_dec(v_unused_685_);
v_unused_686_ = lean_ctor_get(v_impl_555_, 3);
lean_dec(v_unused_686_);
v_unused_687_ = lean_ctor_get(v_impl_555_, 0);
lean_dec(v_unused_687_);
v___x_663_ = v_impl_555_;
v_isShared_664_ = v_isSharedCheck_684_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_v_661_);
lean_inc(v_k_660_);
lean_dec(v_impl_555_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_684_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v_k_665_; lean_object* v_v_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_680_; 
v_k_665_ = lean_ctor_get(v_r_659_, 1);
v_v_666_ = lean_ctor_get(v_r_659_, 2);
v_isSharedCheck_680_ = !lean_is_exclusive(v_r_659_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; lean_object* v_unused_682_; lean_object* v_unused_683_; 
v_unused_681_ = lean_ctor_get(v_r_659_, 4);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v_r_659_, 3);
lean_dec(v_unused_682_);
v_unused_683_ = lean_ctor_get(v_r_659_, 0);
lean_dec(v_unused_683_);
v___x_668_ = v_r_659_;
v_isShared_669_ = v_isSharedCheck_680_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_v_666_);
lean_inc(v_k_665_);
lean_dec(v_r_659_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_680_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = lean_unsigned_to_nat(3u);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 4, v_l_642_);
lean_ctor_set(v___x_668_, 3, v_l_642_);
lean_ctor_set(v___x_668_, 2, v_v_661_);
lean_ctor_set(v___x_668_, 1, v_k_660_);
lean_ctor_set(v___x_668_, 0, v___x_556_);
v___x_672_ = v___x_668_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_k_660_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_v_661_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v_l_642_);
v___x_672_ = v_reuseFailAlloc_679_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_674_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_l_642_);
lean_ctor_set(v___x_663_, 2, v_v_548_);
lean_ctor_set(v___x_663_, 1, v_k_547_);
lean_ctor_set(v___x_663_, 0, v___x_556_);
v___x_674_ = v___x_663_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_678_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_678_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_678_, 3, v_l_642_);
lean_ctor_set(v_reuseFailAlloc_678_, 4, v_l_642_);
v___x_674_ = v_reuseFailAlloc_678_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_676_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_674_);
lean_ctor_set(v___x_552_, 3, v___x_672_);
lean_ctor_set(v___x_552_, 2, v_v_666_);
lean_ctor_set(v___x_552_, 1, v_k_665_);
lean_ctor_set(v___x_552_, 0, v___x_670_);
v___x_676_ = v___x_552_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_k_665_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v_v_666_);
lean_ctor_set(v_reuseFailAlloc_677_, 3, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_677_, 4, v___x_674_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
}
}
else
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = lean_unsigned_to_nat(2u);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_r_659_);
lean_ctor_set(v___x_552_, 3, v_impl_555_);
lean_ctor_set(v___x_552_, 0, v___x_688_);
v___x_690_ = v___x_552_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_impl_555_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_r_659_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
case 1:
{
lean_object* v___x_693_; 
lean_dec(v_v_548_);
lean_dec(v_k_547_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 2, v_v_544_);
lean_ctor_set(v___x_552_, 1, v_k_543_);
v___x_693_ = v___x_552_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_size_546_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_k_543_);
lean_ctor_set(v_reuseFailAlloc_694_, 2, v_v_544_);
lean_ctor_set(v_reuseFailAlloc_694_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_694_, 4, v_r_550_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
default: 
{
lean_object* v_impl_695_; lean_object* v___x_696_; 
lean_dec(v_size_546_);
v_impl_695_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_543_, v_v_544_, v_r_550_);
v___x_696_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_549_) == 0)
{
lean_object* v_size_697_; lean_object* v_size_698_; lean_object* v_k_699_; lean_object* v_v_700_; lean_object* v_l_701_; lean_object* v_r_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_size_697_ = lean_ctor_get(v_l_549_, 0);
v_size_698_ = lean_ctor_get(v_impl_695_, 0);
v_k_699_ = lean_ctor_get(v_impl_695_, 1);
v_v_700_ = lean_ctor_get(v_impl_695_, 2);
v_l_701_ = lean_ctor_get(v_impl_695_, 3);
lean_inc(v_l_701_);
v_r_702_ = lean_ctor_get(v_impl_695_, 4);
v___x_703_ = lean_unsigned_to_nat(3u);
v___x_704_ = lean_nat_mul(v___x_703_, v_size_697_);
v___x_705_ = lean_nat_dec_lt(v___x_704_, v_size_698_);
lean_dec(v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
lean_dec(v_l_701_);
v___x_706_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_707_ = lean_nat_add(v___x_706_, v_size_698_);
lean_dec(v___x_706_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_impl_695_);
lean_ctor_set(v___x_552_, 0, v___x_707_);
v___x_709_ = v___x_552_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v_impl_695_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
else
{
lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_774_; 
lean_inc(v_r_702_);
lean_inc(v_v_700_);
lean_inc(v_k_699_);
lean_inc(v_size_698_);
v_isSharedCheck_774_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; lean_object* v_unused_776_; lean_object* v_unused_777_; lean_object* v_unused_778_; lean_object* v_unused_779_; 
v_unused_775_ = lean_ctor_get(v_impl_695_, 4);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_impl_695_, 2);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_impl_695_, 1);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_779_);
v___x_712_ = v_impl_695_;
v_isShared_713_ = v_isSharedCheck_774_;
goto v_resetjp_711_;
}
else
{
lean_dec(v_impl_695_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_774_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v_size_714_; lean_object* v_k_715_; lean_object* v_v_716_; lean_object* v_l_717_; lean_object* v_r_718_; lean_object* v_size_719_; lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v_size_714_ = lean_ctor_get(v_l_701_, 0);
v_k_715_ = lean_ctor_get(v_l_701_, 1);
v_v_716_ = lean_ctor_get(v_l_701_, 2);
v_l_717_ = lean_ctor_get(v_l_701_, 3);
v_r_718_ = lean_ctor_get(v_l_701_, 4);
v_size_719_ = lean_ctor_get(v_r_702_, 0);
v___x_720_ = lean_unsigned_to_nat(2u);
v___x_721_ = lean_nat_mul(v___x_720_, v_size_719_);
v___x_722_ = lean_nat_dec_lt(v_size_714_, v___x_721_);
lean_dec(v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_750_; 
lean_inc(v_r_718_);
lean_inc(v_l_717_);
lean_inc(v_v_716_);
lean_inc(v_k_715_);
v_isSharedCheck_750_ = !lean_is_exclusive(v_l_701_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; lean_object* v_unused_754_; lean_object* v_unused_755_; 
v_unused_751_ = lean_ctor_get(v_l_701_, 4);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_l_701_, 3);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_l_701_, 2);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_l_701_, 1);
lean_dec(v_unused_754_);
v_unused_755_ = lean_ctor_get(v_l_701_, 0);
lean_dec(v_unused_755_);
v___x_724_ = v_l_701_;
v_isShared_725_ = v_isSharedCheck_750_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_l_701_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_750_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_740_; 
v___x_726_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_727_ = lean_nat_add(v___x_726_, v_size_698_);
lean_dec(v_size_698_);
if (lean_obj_tag(v_l_717_) == 0)
{
lean_object* v_size_748_; 
v_size_748_ = lean_ctor_get(v_l_717_, 0);
lean_inc(v_size_748_);
v___y_740_ = v_size_748_;
goto v___jp_739_;
}
else
{
lean_object* v___x_749_; 
v___x_749_ = lean_unsigned_to_nat(0u);
v___y_740_ = v___x_749_;
goto v___jp_739_;
}
v___jp_728_:
{
lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_732_ = lean_nat_add(v___y_729_, v___y_731_);
lean_dec(v___y_731_);
lean_dec(v___y_729_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 4, v_r_702_);
lean_ctor_set(v___x_724_, 3, v_r_718_);
lean_ctor_set(v___x_724_, 2, v_v_700_);
lean_ctor_set(v___x_724_, 1, v_k_699_);
lean_ctor_set(v___x_724_, 0, v___x_732_);
v___x_734_ = v___x_724_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_k_699_);
lean_ctor_set(v_reuseFailAlloc_738_, 2, v_v_700_);
lean_ctor_set(v_reuseFailAlloc_738_, 3, v_r_718_);
lean_ctor_set(v_reuseFailAlloc_738_, 4, v_r_702_);
v___x_734_ = v_reuseFailAlloc_738_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 4, v___x_734_);
lean_ctor_set(v___x_712_, 3, v___y_730_);
lean_ctor_set(v___x_712_, 2, v_v_716_);
lean_ctor_set(v___x_712_, 1, v_k_715_);
lean_ctor_set(v___x_712_, 0, v___x_727_);
v___x_736_ = v___x_712_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_k_715_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_v_716_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v___y_730_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v___x_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
v___jp_739_:
{
lean_object* v___x_741_; lean_object* v___x_743_; 
v___x_741_ = lean_nat_add(v___x_726_, v___y_740_);
lean_dec(v___y_740_);
lean_dec(v___x_726_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_l_717_);
lean_ctor_set(v___x_552_, 0, v___x_741_);
v___x_743_ = v___x_552_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_l_717_);
v___x_743_ = v_reuseFailAlloc_747_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = lean_nat_add(v___x_696_, v_size_719_);
if (lean_obj_tag(v_r_718_) == 0)
{
lean_object* v_size_745_; 
v_size_745_ = lean_ctor_get(v_r_718_, 0);
lean_inc(v_size_745_);
v___y_729_ = v___x_744_;
v___y_730_ = v___x_743_;
v___y_731_ = v_size_745_;
goto v___jp_728_;
}
else
{
lean_object* v___x_746_; 
v___x_746_ = lean_unsigned_to_nat(0u);
v___y_729_ = v___x_744_;
v___y_730_ = v___x_743_;
v___y_731_ = v___x_746_;
goto v___jp_728_;
}
}
}
}
}
else
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
lean_del_object(v___x_552_);
v___x_756_ = lean_nat_add(v___x_696_, v_size_697_);
v___x_757_ = lean_nat_add(v___x_756_, v_size_698_);
lean_dec(v_size_698_);
v___x_758_ = lean_nat_add(v___x_756_, v_size_714_);
lean_dec(v___x_756_);
lean_inc_ref(v_l_549_);
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 4, v_l_701_);
lean_ctor_set(v___x_712_, 3, v_l_549_);
lean_ctor_set(v___x_712_, 2, v_v_548_);
lean_ctor_set(v___x_712_, 1, v_k_547_);
lean_ctor_set(v___x_712_, 0, v___x_758_);
v___x_760_ = v___x_712_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_l_549_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v_l_701_);
v___x_760_ = v_reuseFailAlloc_773_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
v_isSharedCheck_767_ = !lean_is_exclusive(v_l_549_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; lean_object* v_unused_769_; lean_object* v_unused_770_; lean_object* v_unused_771_; lean_object* v_unused_772_; 
v_unused_768_ = lean_ctor_get(v_l_549_, 4);
lean_dec(v_unused_768_);
v_unused_769_ = lean_ctor_get(v_l_549_, 3);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_l_549_, 2);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_l_549_, 1);
lean_dec(v_unused_771_);
v_unused_772_ = lean_ctor_get(v_l_549_, 0);
lean_dec(v_unused_772_);
v___x_762_ = v_l_549_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_dec(v_l_549_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 4, v_r_702_);
lean_ctor_set(v___x_762_, 3, v___x_760_);
lean_ctor_set(v___x_762_, 2, v_v_700_);
lean_ctor_set(v___x_762_, 1, v_k_699_);
lean_ctor_set(v___x_762_, 0, v___x_757_);
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_k_699_);
lean_ctor_set(v_reuseFailAlloc_766_, 2, v_v_700_);
lean_ctor_set(v_reuseFailAlloc_766_, 3, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_766_, 4, v_r_702_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_780_; 
v_l_780_ = lean_ctor_get(v_impl_695_, 3);
lean_inc(v_l_780_);
if (lean_obj_tag(v_l_780_) == 0)
{
lean_object* v_r_781_; lean_object* v_k_782_; lean_object* v_v_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_806_; 
v_r_781_ = lean_ctor_get(v_impl_695_, 4);
v_k_782_ = lean_ctor_get(v_impl_695_, 1);
v_v_783_ = lean_ctor_get(v_impl_695_, 2);
v_isSharedCheck_806_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_806_ == 0)
{
lean_object* v_unused_807_; lean_object* v_unused_808_; 
v_unused_807_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_807_);
v_unused_808_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_808_);
v___x_785_ = v_impl_695_;
v_isShared_786_ = v_isSharedCheck_806_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_r_781_);
lean_inc(v_v_783_);
lean_inc(v_k_782_);
lean_dec(v_impl_695_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_806_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v_k_787_; lean_object* v_v_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_802_; 
v_k_787_ = lean_ctor_get(v_l_780_, 1);
v_v_788_ = lean_ctor_get(v_l_780_, 2);
v_isSharedCheck_802_ = !lean_is_exclusive(v_l_780_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; lean_object* v_unused_804_; lean_object* v_unused_805_; 
v_unused_803_ = lean_ctor_get(v_l_780_, 4);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_780_, 3);
lean_dec(v_unused_804_);
v_unused_805_ = lean_ctor_get(v_l_780_, 0);
lean_dec(v_unused_805_);
v___x_790_ = v_l_780_;
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_v_788_);
lean_inc(v_k_787_);
lean_dec(v_l_780_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_802_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_781_, 2);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 4, v_r_781_);
lean_ctor_set(v___x_790_, 3, v_r_781_);
lean_ctor_set(v___x_790_, 2, v_v_548_);
lean_ctor_set(v___x_790_, 1, v_k_547_);
lean_ctor_set(v___x_790_, 0, v___x_696_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_r_781_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_r_781_);
v___x_794_ = v_reuseFailAlloc_801_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_796_; 
lean_inc(v_r_781_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 3, v_r_781_);
lean_ctor_set(v___x_785_, 0, v___x_696_);
v___x_796_ = v___x_785_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_k_782_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_v_783_);
lean_ctor_set(v_reuseFailAlloc_800_, 3, v_r_781_);
lean_ctor_set(v_reuseFailAlloc_800_, 4, v_r_781_);
v___x_796_ = v_reuseFailAlloc_800_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_798_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v___x_796_);
lean_ctor_set(v___x_552_, 3, v___x_794_);
lean_ctor_set(v___x_552_, 2, v_v_788_);
lean_ctor_set(v___x_552_, 1, v_k_787_);
lean_ctor_set(v___x_552_, 0, v___x_792_);
v___x_798_ = v___x_552_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_787_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_788_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v___x_796_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
return v___x_798_;
}
}
}
}
}
}
else
{
lean_object* v_r_809_; 
v_r_809_ = lean_ctor_get(v_impl_695_, 4);
lean_inc(v_r_809_);
if (lean_obj_tag(v_r_809_) == 0)
{
lean_object* v_k_810_; lean_object* v_v_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_822_; 
v_k_810_ = lean_ctor_get(v_impl_695_, 1);
v_v_811_ = lean_ctor_get(v_impl_695_, 2);
v_isSharedCheck_822_ = !lean_is_exclusive(v_impl_695_);
if (v_isSharedCheck_822_ == 0)
{
lean_object* v_unused_823_; lean_object* v_unused_824_; lean_object* v_unused_825_; 
v_unused_823_ = lean_ctor_get(v_impl_695_, 4);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_impl_695_, 3);
lean_dec(v_unused_824_);
v_unused_825_ = lean_ctor_get(v_impl_695_, 0);
lean_dec(v_unused_825_);
v___x_813_ = v_impl_695_;
v_isShared_814_ = v_isSharedCheck_822_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_v_811_);
lean_inc(v_k_810_);
lean_dec(v_impl_695_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_822_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_817_; 
v___x_815_ = lean_unsigned_to_nat(3u);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 4, v_l_780_);
lean_ctor_set(v___x_813_, 2, v_v_548_);
lean_ctor_set(v___x_813_, 1, v_k_547_);
lean_ctor_set(v___x_813_, 0, v___x_696_);
v___x_817_ = v___x_813_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_821_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_821_, 3, v_l_780_);
lean_ctor_set(v_reuseFailAlloc_821_, 4, v_l_780_);
v___x_817_ = v_reuseFailAlloc_821_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_object* v___x_819_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_r_809_);
lean_ctor_set(v___x_552_, 3, v___x_817_);
lean_ctor_set(v___x_552_, 2, v_v_811_);
lean_ctor_set(v___x_552_, 1, v_k_810_);
lean_ctor_set(v___x_552_, 0, v___x_815_);
v___x_819_ = v___x_552_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_815_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_k_810_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_v_811_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_r_809_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
else
{
lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_826_ = lean_unsigned_to_nat(2u);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 4, v_impl_695_);
lean_ctor_set(v___x_552_, 3, v_r_809_);
lean_ctor_set(v___x_552_, 0, v___x_826_);
v___x_828_ = v___x_552_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v_k_547_);
lean_ctor_set(v_reuseFailAlloc_829_, 2, v_v_548_);
lean_ctor_set(v_reuseFailAlloc_829_, 3, v_r_809_);
lean_ctor_set(v_reuseFailAlloc_829_, 4, v_impl_695_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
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
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_unsigned_to_nat(1u);
v___x_832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v_k_543_);
lean_ctor_set(v___x_832_, 2, v_v_544_);
lean_ctor_set(v___x_832_, 3, v_t_545_);
lean_ctor_set(v___x_832_, 4, v_t_545_);
return v___x_832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(size_t v_sz_833_, size_t v_i_834_, lean_object* v_bs_835_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_834_, v_sz_833_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
v___x_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_837_, 0, v_bs_835_);
return v___x_837_;
}
else
{
lean_object* v_v_838_; lean_object* v___x_839_; lean_object* v_bs_x27_840_; size_t v___x_841_; size_t v___x_842_; lean_object* v___x_843_; 
v_v_838_ = lean_array_uget(v_bs_835_, v_i_834_);
v___x_839_ = lean_unsigned_to_nat(0u);
v_bs_x27_840_ = lean_array_uset(v_bs_835_, v_i_834_, v___x_839_);
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_add(v_i_834_, v___x_841_);
v___x_843_ = lean_array_uset(v_bs_x27_840_, v_i_834_, v_v_838_);
v_i_834_ = v___x_842_;
v_bs_835_ = v___x_843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14___boxed(lean_object* v_sz_845_, lean_object* v_i_846_, lean_object* v_bs_847_){
_start:
{
size_t v_sz_boxed_848_; size_t v_i_boxed_849_; lean_object* v_res_850_; 
v_sz_boxed_848_ = lean_unbox_usize(v_sz_845_);
lean_dec(v_sz_845_);
v_i_boxed_849_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_res_850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(v_sz_boxed_848_, v_i_boxed_849_, v_bs_847_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(lean_object* v_x_851_){
_start:
{
if (lean_obj_tag(v_x_851_) == 4)
{
lean_object* v_elems_852_; size_t v_sz_853_; size_t v___x_854_; lean_object* v___x_855_; 
v_elems_852_ = lean_ctor_get(v_x_851_, 0);
lean_inc_ref(v_elems_852_);
lean_dec_ref_known(v_x_851_, 1);
v_sz_853_ = lean_array_size(v_elems_852_);
v___x_854_ = ((size_t)0ULL);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7_spec__14(v_sz_853_, v___x_854_, v_elems_852_);
return v___x_855_;
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_856_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_857_ = lean_unsigned_to_nat(80u);
v___x_858_ = l_Lean_Json_pretty(v_x_851_, v___x_857_);
v___x_859_ = lean_string_append(v___x_856_, v___x_858_);
lean_dec_ref(v___x_858_);
v___x_860_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_861_ = lean_string_append(v___x_859_, v___x_860_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(size_t v_sz_863_, size_t v_i_864_, lean_object* v_bs_865_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = lean_usize_dec_lt(v_i_864_, v_sz_863_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
v___x_867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_867_, 0, v_bs_865_);
return v___x_867_;
}
else
{
lean_object* v_v_868_; lean_object* v___x_869_; 
v_v_868_ = lean_array_uget_borrowed(v_bs_865_, v_i_864_);
lean_inc(v_v_868_);
v___x_869_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(v_v_868_);
if (lean_obj_tag(v___x_869_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_dec_ref(v_bs_865_);
v_a_870_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_877_ == 0)
{
v___x_872_ = v___x_869_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v___x_869_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_a_870_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
else
{
lean_object* v_a_878_; lean_object* v___x_879_; lean_object* v_bs_x27_880_; size_t v___x_881_; size_t v___x_882_; lean_object* v___x_883_; 
v_a_878_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_a_878_);
lean_dec_ref_known(v___x_869_, 1);
v___x_879_ = lean_unsigned_to_nat(0u);
v_bs_x27_880_ = lean_array_uset(v_bs_865_, v_i_864_, v___x_879_);
v___x_881_ = ((size_t)1ULL);
v___x_882_ = lean_usize_add(v_i_864_, v___x_881_);
v___x_883_ = lean_array_uset(v_bs_x27_880_, v_i_864_, v_a_878_);
v_i_864_ = v___x_882_;
v_bs_865_ = v___x_883_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_sz_885_, lean_object* v_i_886_, lean_object* v_bs_887_){
_start:
{
size_t v_sz_boxed_888_; size_t v_i_boxed_889_; lean_object* v_res_890_; 
v_sz_boxed_888_ = lean_unbox_usize(v_sz_885_);
lean_dec(v_sz_885_);
v_i_boxed_889_ = lean_unbox_usize(v_i_886_);
lean_dec(v_i_886_);
v_res_890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(v_sz_boxed_888_, v_i_boxed_889_, v_bs_887_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(lean_object* v_x_891_){
_start:
{
if (lean_obj_tag(v_x_891_) == 4)
{
lean_object* v_elems_892_; size_t v_sz_893_; size_t v___x_894_; lean_object* v___x_895_; 
v_elems_892_ = lean_ctor_get(v_x_891_, 0);
lean_inc_ref(v_elems_892_);
lean_dec_ref_known(v_x_891_, 1);
v_sz_893_ = lean_array_size(v_elems_892_);
v___x_894_ = ((size_t)0ULL);
v___x_895_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__8(v_sz_893_, v___x_894_, v_elems_892_);
return v___x_895_;
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_896_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__0));
v___x_897_ = lean_unsigned_to_nat(80u);
v___x_898_ = l_Lean_Json_pretty(v_x_891_, v___x_897_);
v___x_899_ = lean_string_append(v___x_896_, v___x_898_);
lean_dec_ref(v___x_898_);
v___x_900_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1_spec__1___closed__1));
v___x_901_ = lean_string_append(v___x_899_, v___x_900_);
v___x_902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(lean_object* v_j_903_, lean_object* v_k_904_){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = l_Lean_Json_getObjValD(v_j_903_, v_k_904_);
v___x_906_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5(v___x_905_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3___boxed(lean_object* v_j_907_, lean_object* v_k_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(v_j_907_, v_k_908_);
lean_dec_ref(v_k_908_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(lean_object* v_x_912_){
_start:
{
if (lean_obj_tag(v_x_912_) == 0)
{
lean_object* v___x_913_; 
v___x_913_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9___closed__0));
return v___x_913_;
}
else
{
lean_object* v___x_914_; 
v___x_914_ = l_Lean_Array_fromJson_x3f___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3_spec__5_spec__7(v_x_912_);
if (lean_obj_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_914_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_914_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
else
{
lean_object* v_a_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_931_; 
v_a_923_ = lean_ctor_get(v___x_914_, 0);
v_isSharedCheck_931_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_931_ == 0)
{
v___x_925_ = v___x_914_;
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_a_923_);
lean_dec(v___x_914_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_a_923_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 0, v___x_927_);
v___x_929_ = v___x_925_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(lean_object* v_j_932_, lean_object* v_k_933_){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = l_Lean_Json_getObjValD(v_j_932_, v_k_933_);
v___x_935_ = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6_spec__9(v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6___boxed(lean_object* v_j_936_, lean_object* v_k_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(v_j_936_, v_k_937_);
lean_dec_ref(v_k_937_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(size_t v_sz_941_, size_t v_i_942_, lean_object* v_bs_943_){
_start:
{
uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_i_942_, v_sz_941_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_bs_943_);
return v___x_945_;
}
else
{
lean_object* v_v_946_; lean_object* v___x_947_; lean_object* v_bs_x27_948_; lean_object* v_a_950_; lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_1021_; 
v_v_946_ = lean_array_uget(v_bs_943_, v_i_942_);
v___x_947_ = lean_unsigned_to_nat(0u);
v_bs_x27_948_ = lean_array_uset(v_bs_943_, v_i_942_, v___x_947_);
v___x_955_ = lean_array_get_size(v_v_946_);
v___x_956_ = lean_unsigned_to_nat(4u);
v___x_1021_ = lean_nat_dec_eq(v___x_955_, v___x_956_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1022_ = lean_unsigned_to_nat(5u);
v___x_1023_ = lean_nat_dec_eq(v___x_955_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v___x_1024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1));
v___x_1025_ = l_Nat_reprFast(v___x_955_);
v___x_1026_ = lean_string_append(v___x_1024_, v___x_1025_);
lean_dec_ref(v___x_1025_);
v___x_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
return v___x_1027_;
}
else
{
goto v___jp_957_;
}
}
else
{
goto v___jp_957_;
}
v___jp_949_:
{
size_t v___x_951_; size_t v___x_952_; lean_object* v___x_953_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_942_, v___x_951_);
v___x_953_ = lean_array_uset(v_bs_x27_948_, v_i_942_, v_a_950_);
v_i_942_ = v___x_952_;
v_bs_943_ = v___x_953_;
goto _start;
}
v___jp_957_:
{
lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_958_ = lean_array_fget_borrowed(v_v_946_, v___x_947_);
lean_inc(v___x_958_);
v___x_959_ = l_Lean_Json_getNat_x3f(v___x_958_);
if (lean_obj_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_967_; 
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_960_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_967_ == 0)
{
v___x_962_ = v___x_959_;
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v___x_959_);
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
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_a_960_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
else
{
lean_object* v_a_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v_a_968_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_959_, 1);
v___x_969_ = lean_unsigned_to_nat(1u);
v___x_970_ = lean_array_fget_borrowed(v_v_946_, v___x_969_);
lean_inc(v___x_970_);
v___x_971_ = l_Lean_Json_getNat_x3f(v___x_970_);
if (lean_obj_tag(v___x_971_) == 0)
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_972_ = lean_ctor_get(v___x_971_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_971_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_971_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
else
{
lean_object* v_a_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v_a_980_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_980_);
lean_dec_ref_known(v___x_971_, 1);
v___x_981_ = lean_unsigned_to_nat(2u);
v___x_982_ = lean_array_fget_borrowed(v_v_946_, v___x_981_);
lean_inc(v___x_982_);
v___x_983_ = l_Lean_Json_getNat_x3f(v___x_982_);
if (lean_obj_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_991_; 
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_984_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_991_ == 0)
{
v___x_986_ = v___x_983_;
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_a_984_);
lean_dec(v___x_983_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_991_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_989_; 
if (v_isShared_987_ == 0)
{
v___x_989_ = v___x_986_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_a_984_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
else
{
lean_object* v_a_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v_a_992_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_983_, 1);
v___x_993_ = lean_unsigned_to_nat(3u);
v___x_994_ = lean_array_fget_borrowed(v_v_946_, v___x_993_);
lean_inc(v___x_994_);
v___x_995_ = l_Lean_Json_getNat_x3f(v___x_994_);
if (lean_obj_tag(v___x_995_) == 0)
{
lean_object* v_a_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1003_; 
lean_dec(v_a_992_);
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
lean_dec(v_v_946_);
v_a_996_ = lean_ctor_get(v___x_995_, 0);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_998_ = v___x_995_;
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_a_996_);
lean_dec(v___x_995_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1003_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1001_; 
if (v_isShared_999_ == 0)
{
v___x_1001_ = v___x_998_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_a_996_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
else
{
lean_object* v_a_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v_a_1004_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_a_1004_);
lean_dec_ref_known(v___x_995_, 1);
v___x_1005_ = lean_unsigned_to_nat(5u);
v___x_1006_ = lean_nat_dec_eq(v___x_955_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_dec(v_v_946_);
v___x_1007_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0));
v___x_1008_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1008_, 0, v_a_968_);
lean_ctor_set(v___x_1008_, 1, v_a_980_);
lean_ctor_set(v___x_1008_, 2, v_a_992_);
lean_ctor_set(v___x_1008_, 3, v_a_1004_);
lean_ctor_set(v___x_1008_, 4, v___x_1007_);
v_a_950_ = v___x_1008_;
goto v___jp_949_;
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = lean_array_fget(v_v_946_, v___x_956_);
lean_dec(v_v_946_);
v___x_1010_ = l_Lean_Json_getStr_x3f(v___x_1009_);
if (lean_obj_tag(v___x_1010_) == 0)
{
lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v_a_1004_);
lean_dec(v_a_992_);
lean_dec(v_a_980_);
lean_dec(v_a_968_);
lean_dec_ref(v_bs_x27_948_);
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1013_ = v___x_1010_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_1010_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1011_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
else
{
lean_object* v_a_1019_; lean_object* v___x_1020_; 
v_a_1019_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_a_1019_);
lean_dec_ref_known(v___x_1010_, 1);
v___x_1020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1020_, 0, v_a_968_);
lean_ctor_set(v___x_1020_, 1, v_a_980_);
lean_ctor_set(v___x_1020_, 2, v_a_992_);
lean_ctor_set(v___x_1020_, 3, v_a_1004_);
lean_ctor_set(v___x_1020_, 4, v_a_1019_);
v_a_950_ = v___x_1020_;
goto v___jp_949_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___boxed(lean_object* v_sz_1028_, lean_object* v_i_1029_, lean_object* v_bs_1030_){
_start:
{
size_t v_sz_boxed_1031_; size_t v_i_boxed_1032_; lean_object* v_res_1033_; 
v_sz_boxed_1031_ = lean_unbox_usize(v_sz_1028_);
lean_dec(v_sz_1028_);
v_i_boxed_1032_ = lean_unbox_usize(v_i_1029_);
lean_dec(v_i_1029_);
v_res_1033_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(v_sz_boxed_1031_, v_i_boxed_1032_, v_bs_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(lean_object* v_upperBound_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_){
_start:
{
uint8_t v___x_1040_; 
v___x_1040_ = lean_nat_dec_lt(v_a_1038_, v_upperBound_1036_);
if (v___x_1040_ == 0)
{
lean_object* v___x_1041_; 
lean_dec(v_a_1038_);
v___x_1041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1041_, 0, v_b_1039_);
return v___x_1041_;
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1042_ = lean_unsigned_to_nat(2u);
v___x_1043_ = lean_nat_mul(v___x_1042_, v_a_1038_);
v___x_1044_ = lean_array_fget_borrowed(v_a_1037_, v___x_1043_);
lean_inc(v___x_1044_);
v___x_1045_ = l_Lean_Lsp_RefIdent_fromJson_x3f(v___x_1044_);
if (lean_obj_tag(v___x_1045_) == 0)
{
lean_object* v_a_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1053_; 
lean_dec(v___x_1043_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1046_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1053_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1053_ == 0)
{
v___x_1048_ = v___x_1045_;
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_a_1046_);
lean_dec(v___x_1045_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1051_; 
if (v_isShared_1049_ == 0)
{
v___x_1051_ = v___x_1048_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_a_1046_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
else
{
lean_object* v_a_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v_definition_x3f_1059_; lean_object* v_a_1088_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_a_1054_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_a_1054_);
lean_dec_ref_known(v___x_1045_, 1);
v___x_1055_ = lean_unsigned_to_nat(1u);
v___x_1056_ = lean_nat_add(v___x_1043_, v___x_1055_);
lean_dec(v___x_1043_);
v___x_1057_ = lean_array_fget_borrowed(v_a_1037_, v___x_1056_);
lean_dec(v___x_1056_);
v___x_1090_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__1));
lean_inc(v___x_1057_);
v___x_1091_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__6(v___x_1057_, v___x_1090_);
if (lean_obj_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1099_; 
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v___x_1091_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1094_ = v___x_1091_;
v_isShared_1095_ = v_isSharedCheck_1099_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_a_1092_);
lean_dec(v___x_1091_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1099_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1097_; 
if (v_isShared_1095_ == 0)
{
v___x_1097_ = v___x_1094_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v_a_1092_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
else
{
lean_object* v_a_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1180_; 
v_a_1100_ = lean_ctor_get(v___x_1091_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1091_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1102_ = v___x_1091_;
v_isShared_1103_ = v_isSharedCheck_1180_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_a_1100_);
lean_dec(v___x_1091_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1180_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
if (lean_obj_tag(v_a_1100_) == 0)
{
lean_object* v___x_1104_; 
lean_del_object(v___x_1102_);
v___x_1104_ = lean_box(0);
v_definition_x3f_1059_ = v___x_1104_;
goto v___jp_1058_;
}
else
{
lean_object* v_val_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1171_; 
v_val_1105_ = lean_ctor_get(v_a_1100_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v_a_1100_, 1);
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1107_ = lean_array_get_size(v_val_1105_);
v___x_1108_ = lean_unsigned_to_nat(4u);
v___x_1171_ = lean_nat_dec_eq(v___x_1107_, v___x_1108_);
if (v___x_1171_ == 0)
{
lean_object* v___x_1172_; uint8_t v___x_1173_; 
v___x_1172_ = lean_unsigned_to_nat(5u);
v___x_1173_ = lean_nat_dec_eq(v___x_1107_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v___x_1174_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__1));
v___x_1175_ = l_Nat_reprFast(v___x_1107_);
v___x_1176_ = lean_string_append(v___x_1174_, v___x_1175_);
lean_dec_ref(v___x_1175_);
if (v_isShared_1103_ == 0)
{
lean_ctor_set_tag(v___x_1102_, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1176_);
v___x_1178_ = v___x_1102_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
else
{
lean_del_object(v___x_1102_);
goto v___jp_1109_;
}
}
else
{
lean_del_object(v___x_1102_);
goto v___jp_1109_;
}
v___jp_1109_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = lean_array_fget_borrowed(v_val_1105_, v___x_1106_);
lean_inc(v___x_1110_);
v___x_1111_ = l_Lean_Json_getNat_x3f(v___x_1110_);
if (lean_obj_tag(v___x_1111_) == 0)
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1112_ = lean_ctor_get(v___x_1111_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1114_ = v___x_1111_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___x_1111_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1112_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
else
{
lean_object* v_a_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v_a_1120_ = lean_ctor_get(v___x_1111_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1111_, 1);
v___x_1121_ = lean_array_fget_borrowed(v_val_1105_, v___x_1055_);
lean_inc(v___x_1121_);
v___x_1122_ = l_Lean_Json_getNat_x3f(v___x_1121_);
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1130_; 
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1125_ = v___x_1122_;
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1122_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1128_; 
if (v_isShared_1126_ == 0)
{
v___x_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_a_1123_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
else
{
lean_object* v_a_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_a_1131_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_1122_, 1);
v___x_1132_ = lean_array_fget_borrowed(v_val_1105_, v___x_1042_);
lean_inc(v___x_1132_);
v___x_1133_ = l_Lean_Json_getNat_x3f(v___x_1132_);
if (lean_obj_tag(v___x_1133_) == 0)
{
lean_object* v_a_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1141_; 
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1134_ = lean_ctor_get(v___x_1133_, 0);
v_isSharedCheck_1141_ = !lean_is_exclusive(v___x_1133_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1136_ = v___x_1133_;
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_a_1134_);
lean_dec(v___x_1133_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v___x_1139_; 
if (v_isShared_1137_ == 0)
{
v___x_1139_ = v___x_1136_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_a_1134_);
v___x_1139_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
return v___x_1139_;
}
}
}
else
{
lean_object* v_a_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v_a_1142_ = lean_ctor_get(v___x_1133_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1133_, 1);
v___x_1143_ = lean_unsigned_to_nat(3u);
v___x_1144_ = lean_array_fget_borrowed(v_val_1105_, v___x_1143_);
lean_inc(v___x_1144_);
v___x_1145_ = l_Lean_Json_getNat_x3f(v___x_1144_);
if (lean_obj_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
lean_dec(v_a_1142_);
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_val_1105_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v___x_1145_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1145_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v_a_1154_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1154_);
lean_dec_ref_known(v___x_1145_, 1);
v___x_1155_ = lean_unsigned_to_nat(5u);
v___x_1156_ = lean_nat_dec_eq(v___x_1107_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
lean_dec(v_val_1105_);
v___x_1157_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4___closed__0));
v___x_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1158_, 0, v_a_1120_);
lean_ctor_set(v___x_1158_, 1, v_a_1131_);
lean_ctor_set(v___x_1158_, 2, v_a_1142_);
lean_ctor_set(v___x_1158_, 3, v_a_1154_);
lean_ctor_set(v___x_1158_, 4, v___x_1157_);
v_a_1088_ = v___x_1158_;
goto v___jp_1087_;
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1159_ = lean_array_fget(v_val_1105_, v___x_1108_);
lean_dec(v_val_1105_);
v___x_1160_ = l_Lean_Json_getStr_x3f(v___x_1159_);
if (lean_obj_tag(v___x_1160_) == 0)
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec(v_a_1154_);
lean_dec(v_a_1142_);
lean_dec(v_a_1131_);
lean_dec(v_a_1120_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1161_ = lean_ctor_get(v___x_1160_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1160_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1160_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
else
{
lean_object* v_a_1169_; lean_object* v___x_1170_; 
v_a_1169_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_a_1169_);
lean_dec_ref_known(v___x_1160_, 1);
v___x_1170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1170_, 0, v_a_1120_);
lean_ctor_set(v___x_1170_, 1, v_a_1131_);
lean_ctor_set(v___x_1170_, 2, v_a_1142_);
lean_ctor_set(v___x_1170_, 3, v_a_1154_);
lean_ctor_set(v___x_1170_, 4, v_a_1169_);
v_a_1088_ = v___x_1170_;
goto v___jp_1087_;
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
v___jp_1058_:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___closed__0));
lean_inc(v___x_1057_);
v___x_1061_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__3(v___x_1057_, v___x_1060_);
if (lean_obj_tag(v___x_1061_) == 0)
{
lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
lean_dec(v_definition_x3f_1059_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_1061_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1061_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_a_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
else
{
lean_object* v_a_1070_; size_t v_sz_1071_; size_t v___x_1072_; lean_object* v___x_1073_; 
v_a_1070_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_1061_, 1);
v_sz_1071_ = lean_array_size(v_a_1070_);
v___x_1072_ = ((size_t)0ULL);
v___x_1073_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__4(v_sz_1071_, v___x_1072_, v_a_1070_);
if (lean_obj_tag(v___x_1073_) == 0)
{
lean_object* v_a_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1081_; 
lean_dec(v_definition_x3f_1059_);
lean_dec(v_a_1054_);
lean_dec(v_b_1039_);
lean_dec(v_a_1038_);
v_a_1074_ = lean_ctor_get(v___x_1073_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1073_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1076_ = v___x_1073_;
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_a_1074_);
lean_dec(v___x_1073_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1079_; 
if (v_isShared_1077_ == 0)
{
v___x_1079_ = v___x_1076_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_a_1074_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
else
{
lean_object* v_a_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v_a_1082_ = lean_ctor_get(v___x_1073_, 0);
lean_inc(v_a_1082_);
lean_dec_ref_known(v___x_1073_, 1);
v___x_1083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1083_, 0, v_definition_x3f_1059_);
lean_ctor_set(v___x_1083_, 1, v_a_1082_);
v___x_1084_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_a_1054_, v___x_1083_, v_b_1039_);
v___x_1085_ = lean_nat_add(v_a_1038_, v___x_1055_);
lean_dec(v_a_1038_);
v_a_1038_ = v___x_1085_;
v_b_1039_ = v___x_1084_;
goto _start;
}
}
}
v___jp_1087_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v_a_1088_);
v_definition_x3f_1059_ = v___x_1089_;
goto v___jp_1058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg___boxed(lean_object* v_upperBound_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_b_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v_upperBound_1181_, v_a_1182_, v_a_1183_, v_b_1184_);
lean_dec_ref(v_a_1182_);
lean_dec(v_upperBound_1181_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(lean_object* v_j_1189_, lean_object* v_k_1190_){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = l_Lean_Json_getObjValD(v_j_1189_, v_k_1190_);
v___x_1192_ = l_Lean_Json_getArr_x3f(v___x_1191_);
if (lean_obj_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1192_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1192_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
else
{
lean_object* v_a_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_a_1201_ = lean_ctor_get(v___x_1192_, 0);
lean_inc(v_a_1201_);
lean_dec_ref_known(v___x_1192_, 1);
v___x_1202_ = lean_array_get_size(v_a_1201_);
v___x_1203_ = lean_unsigned_to_nat(2u);
v___x_1204_ = lean_nat_mod(v___x_1202_, v___x_1203_);
v___x_1205_ = lean_unsigned_to_nat(0u);
v___x_1206_ = lean_nat_dec_eq(v___x_1204_, v___x_1205_);
lean_dec(v___x_1204_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; 
lean_dec(v_a_1201_);
v___x_1207_ = ((lean_object*)(l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___closed__1));
return v___x_1207_;
}
else
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1208_ = lean_box(1);
v___x_1209_ = lean_unsigned_to_nat(1u);
v___x_1210_ = lean_nat_shiftr(v___x_1202_, v___x_1209_);
v___x_1211_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v___x_1210_, v_a_1201_, v___x_1205_, v___x_1208_);
lean_dec(v_a_1201_);
lean_dec(v___x_1210_);
return v___x_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2___boxed(lean_object* v_j_1212_, lean_object* v_k_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_j_1212_, v_k_1213_);
lean_dec_ref(v_k_1213_);
return v_res_1214_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1223_ = 1;
v___x_1224_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__4));
v___x_1225_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1224_, v___x_1223_);
return v___x_1225_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1227_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__6));
v___x_1228_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__5, &l_Lean_Server_instFromJsonIlean_fromJson___closed__5_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__5);
v___x_1229_ = lean_string_append(v___x_1228_, v___x_1227_);
return v___x_1229_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9(void){
_start:
{
uint8_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = 1;
v___x_1233_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__8));
v___x_1234_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1233_, v___x_1232_);
return v___x_1234_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__9, &l_Lean_Server_instFromJsonIlean_fromJson___closed__9_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__9);
v___x_1236_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1237_ = lean_string_append(v___x_1236_, v___x_1235_);
return v___x_1237_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1239_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1240_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__10, &l_Lean_Server_instFromJsonIlean_fromJson___closed__10_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__10);
v___x_1241_ = lean_string_append(v___x_1240_, v___x_1239_);
return v___x_1241_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15(void){
_start:
{
uint8_t v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1245_ = 1;
v___x_1246_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__14));
v___x_1247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1246_, v___x_1245_);
return v___x_1247_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__15, &l_Lean_Server_instFromJsonIlean_fromJson___closed__15_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__15);
v___x_1249_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1250_ = lean_string_append(v___x_1249_, v___x_1248_);
return v___x_1250_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1252_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__16, &l_Lean_Server_instFromJsonIlean_fromJson___closed__16_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__16);
v___x_1253_ = lean_string_append(v___x_1252_, v___x_1251_);
return v___x_1253_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20(void){
_start:
{
uint8_t v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = 1;
v___x_1258_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__19));
v___x_1259_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1258_, v___x_1257_);
return v___x_1259_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1260_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__20, &l_Lean_Server_instFromJsonIlean_fromJson___closed__20_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__20);
v___x_1261_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1262_ = lean_string_append(v___x_1261_, v___x_1260_);
return v___x_1262_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22(void){
_start:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1264_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__21, &l_Lean_Server_instFromJsonIlean_fromJson___closed__21_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__21);
v___x_1265_ = lean_string_append(v___x_1264_, v___x_1263_);
return v___x_1265_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25(void){
_start:
{
uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1269_ = 1;
v___x_1270_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__24));
v___x_1271_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1270_, v___x_1269_);
return v___x_1271_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1272_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__25, &l_Lean_Server_instFromJsonIlean_fromJson___closed__25_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__25);
v___x_1273_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__7, &l_Lean_Server_instFromJsonIlean_fromJson___closed__7_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__7);
v___x_1274_ = lean_string_append(v___x_1273_, v___x_1272_);
return v___x_1274_;
}
}
static lean_object* _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__11));
v___x_1276_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__26, &l_Lean_Server_instFromJsonIlean_fromJson___closed__26_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__26);
v___x_1277_ = lean_string_append(v___x_1276_, v___x_1275_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonIlean_fromJson(lean_object* v_json_1278_){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1279_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__0));
lean_inc(v_json_1278_);
v___x_1280_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__0(v_json_1278_, v___x_1279_);
if (lean_obj_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1290_; 
lean_dec(v_json_1278_);
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1283_ = v___x_1280_;
v_isShared_1284_ = v_isSharedCheck_1290_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_a_1281_);
lean_dec(v___x_1280_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1290_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1288_; 
v___x_1285_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__12, &l_Lean_Server_instFromJsonIlean_fromJson___closed__12_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__12);
v___x_1286_ = lean_string_append(v___x_1285_, v_a_1281_);
lean_dec(v_a_1281_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1286_);
v___x_1288_ = v___x_1283_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1286_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
else
{
lean_object* v_a_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v_a_1291_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1291_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1292_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__13));
lean_inc(v_json_1278_);
v___x_1293_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__1(v_json_1278_, v___x_1292_);
if (lean_obj_tag(v___x_1293_) == 0)
{
lean_object* v_a_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1303_; 
lean_dec(v_a_1291_);
lean_dec(v_json_1278_);
v_a_1294_ = lean_ctor_get(v___x_1293_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___x_1293_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1296_ = v___x_1293_;
v_isShared_1297_ = v_isSharedCheck_1303_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_a_1294_);
lean_dec(v___x_1293_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1303_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1301_; 
v___x_1298_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__17, &l_Lean_Server_instFromJsonIlean_fromJson___closed__17_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__17);
v___x_1299_ = lean_string_append(v___x_1298_, v_a_1294_);
lean_dec(v_a_1294_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1299_);
v___x_1301_ = v___x_1296_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1299_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
}
else
{
lean_object* v_a_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v_a_1304_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_a_1304_);
lean_dec_ref_known(v___x_1293_, 1);
v___x_1305_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__18));
lean_inc(v_json_1278_);
v___x_1306_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2(v_json_1278_, v___x_1305_);
if (lean_obj_tag(v___x_1306_) == 0)
{
lean_object* v_a_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1316_; 
lean_dec(v_a_1304_);
lean_dec(v_a_1291_);
lean_dec(v_json_1278_);
v_a_1307_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1309_ = v___x_1306_;
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_a_1307_);
lean_dec(v___x_1306_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1311_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__22, &l_Lean_Server_instFromJsonIlean_fromJson___closed__22_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__22);
v___x_1312_ = lean_string_append(v___x_1311_, v_a_1307_);
lean_dec(v_a_1307_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v___x_1312_);
v___x_1314_ = v___x_1309_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
else
{
lean_object* v_a_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_a_1317_ = lean_ctor_get(v___x_1306_, 0);
lean_inc(v_a_1317_);
lean_dec_ref_known(v___x_1306_, 1);
v___x_1318_ = ((lean_object*)(l_Lean_Server_instFromJsonIlean_fromJson___closed__23));
v___x_1319_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3(v_json_1278_, v___x_1318_);
if (lean_obj_tag(v___x_1319_) == 0)
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1329_; 
lean_dec(v_a_1317_);
lean_dec(v_a_1304_);
lean_dec(v_a_1291_);
v_a_1320_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1322_ = v___x_1319_;
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1319_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1329_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1324_ = lean_obj_once(&l_Lean_Server_instFromJsonIlean_fromJson___closed__27, &l_Lean_Server_instFromJsonIlean_fromJson___closed__27_once, _init_l_Lean_Server_instFromJsonIlean_fromJson___closed__27);
v___x_1325_ = lean_string_append(v___x_1324_, v_a_1320_);
lean_dec(v_a_1320_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1325_);
v___x_1327_ = v___x_1322_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1338_; 
v_a_1330_ = lean_ctor_get(v___x_1319_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1319_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1332_ = v___x_1319_;
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1319_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1334_; lean_object* v___x_1336_; 
v___x_1334_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1334_, 0, v_a_1291_);
lean_ctor_set(v___x_1334_, 1, v_a_1304_);
lean_ctor_set(v___x_1334_, 2, v_a_1317_);
lean_ctor_set(v___x_1334_, 3, v_a_1330_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1334_);
v___x_1336_ = v___x_1332_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5(lean_object* v_00_u03b2_1339_, lean_object* v_k_1340_, lean_object* v_v_1341_, lean_object* v_t_1342_, lean_object* v_hl_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_k_1340_, v_v_1341_, v_t_1342_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(lean_object* v_upperBound_1345_, lean_object* v_a_1346_, lean_object* v_inst_1347_, lean_object* v_R_1348_, lean_object* v_a_1349_, lean_object* v_b_1350_, lean_object* v_c_1351_){
_start:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___redArg(v_upperBound_1345_, v_a_1346_, v_a_1349_, v_b_1350_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7___boxed(lean_object* v_upperBound_1353_, lean_object* v_a_1354_, lean_object* v_inst_1355_, lean_object* v_R_1356_, lean_object* v_a_1357_, lean_object* v_b_1358_, lean_object* v_c_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__7(v_upperBound_1353_, v_a_1354_, v_inst_1355_, v_R_1356_, v_a_1357_, v_b_1358_, v_c_1359_);
lean_dec_ref(v_a_1354_);
lean_dec(v_upperBound_1353_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9(lean_object* v_00_u03b2_1361_, lean_object* v_k_1362_, lean_object* v_v_1363_, lean_object* v_t_1364_, lean_object* v_hl_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v_k_1362_, v_v_1363_, v_t_1364_);
return v___x_1366_;
}
}
static uint32_t _init_l_Lean_Server_Ilean_formatVersion(void){
_start:
{
uint32_t v___x_1369_; 
v___x_1369_ = 7;
return v___x_1369_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_magic___closed__1(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l_Lean_Server_Ilean_magic___closed__0));
v___x_1372_ = lean_string_to_utf8(v___x_1371_);
return v___x_1372_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_magic(void){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_obj_once(&l_Lean_Server_Ilean_magic___closed__1, &l_Lean_Server_Ilean_magic___closed__1_once, _init_l_Lean_Server_Ilean_magic___closed__1);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_headerSize(void){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_unsigned_to_nat(32u);
return v___x_1374_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqHeader_beq(lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
uint32_t v_version_1382_; uint64_t v_contentHash_1383_; uint64_t v_bodySize_1384_; uint32_t v_version_1385_; uint64_t v_contentHash_1386_; uint64_t v_bodySize_1387_; uint8_t v___x_1388_; 
v_version_1382_ = lean_ctor_get_uint32(v_x_1380_, 16);
v_contentHash_1383_ = lean_ctor_get_uint64(v_x_1380_, 0);
v_bodySize_1384_ = lean_ctor_get_uint64(v_x_1380_, 8);
v_version_1385_ = lean_ctor_get_uint32(v_x_1381_, 16);
v_contentHash_1386_ = lean_ctor_get_uint64(v_x_1381_, 0);
v_bodySize_1387_ = lean_ctor_get_uint64(v_x_1381_, 8);
v___x_1388_ = lean_uint32_dec_eq(v_version_1382_, v_version_1385_);
if (v___x_1388_ == 0)
{
return v___x_1388_;
}
else
{
uint8_t v___x_1389_; 
v___x_1389_ = lean_uint64_dec_eq(v_contentHash_1383_, v_contentHash_1386_);
if (v___x_1389_ == 0)
{
return v___x_1389_;
}
else
{
uint8_t v___x_1390_; 
v___x_1390_ = lean_uint64_dec_eq(v_bodySize_1384_, v_bodySize_1387_);
return v___x_1390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqHeader_beq___boxed(lean_object* v_x_1391_, lean_object* v_x_1392_){
_start:
{
uint8_t v_res_1393_; lean_object* v_r_1394_; 
v_res_1393_ = l_Lean_Server_Ilean_instBEqHeader_beq(v_x_1391_, v_x_1392_);
lean_dec_ref(v_x_1392_);
lean_dec_ref(v_x_1391_);
v_r_1394_ = lean_box(v_res_1393_);
return v_r_1394_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_Ilean_instReprHeader_repr_spec__0(lean_object* v_a_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = lean_nat_to_int(v_a_1397_);
return v___x_1398_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = lean_unsigned_to_nat(11u);
v___x_1413_ = lean_nat_to_int(v___x_1412_);
return v___x_1413_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = lean_unsigned_to_nat(15u);
v___x_1421_ = lean_nat_to_int(v___x_1420_);
return v___x_1421_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1425_ = lean_unsigned_to_nat(12u);
v___x_1426_ = lean_nat_to_int(v___x_1425_);
return v___x_1426_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__0));
v___x_1429_ = lean_string_length(v___x_1428_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__17);
v___x_1431_ = lean_nat_to_int(v___x_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg(lean_object* v_x_1436_){
_start:
{
uint32_t v_version_1437_; uint64_t v_contentHash_1438_; uint64_t v_bodySize_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v_version_1437_ = lean_ctor_get_uint32(v_x_1436_, 16);
v_contentHash_1438_ = lean_ctor_get_uint64(v_x_1436_, 0);
v_bodySize_1439_ = lean_ctor_get_uint64(v_x_1436_, 8);
v___x_1440_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__5));
v___x_1441_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__6));
v___x_1442_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__7);
v___x_1443_ = lean_uint32_to_nat(v_version_1437_);
v___x_1444_ = l_Nat_reprFast(v___x_1443_);
lean_dec(v___x_1443_);
v___x_1445_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
v___x_1446_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1442_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
v___x_1447_ = 0;
v___x_1448_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1448_, 0, v___x_1446_);
lean_ctor_set_uint8(v___x_1448_, sizeof(void*)*1, v___x_1447_);
v___x_1449_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1441_);
lean_ctor_set(v___x_1449_, 1, v___x_1448_);
v___x_1450_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__9));
v___x_1451_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = lean_box(1);
v___x_1453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__11));
v___x_1455_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v___x_1440_);
v___x_1457_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__12);
v___x_1458_ = lean_uint64_to_nat(v_contentHash_1438_);
v___x_1459_ = l_Nat_reprFast(v___x_1458_);
lean_dec(v___x_1458_);
v___x_1460_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
v___x_1461_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1457_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
lean_ctor_set_uint8(v___x_1462_, sizeof(void*)*1, v___x_1447_);
v___x_1463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1456_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
lean_ctor_set(v___x_1464_, 1, v___x_1450_);
v___x_1465_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
lean_ctor_set(v___x_1465_, 1, v___x_1452_);
v___x_1466_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__14));
v___x_1467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v___x_1440_);
v___x_1469_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__15);
v___x_1470_ = lean_uint64_to_nat(v_bodySize_1439_);
v___x_1471_ = l_Nat_reprFast(v___x_1470_);
lean_dec(v___x_1470_);
v___x_1472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1471_);
v___x_1473_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1469_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_ctor_set_uint8(v___x_1474_, sizeof(void*)*1, v___x_1447_);
v___x_1475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1468_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_obj_once(&l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18, &l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18_once, _init_l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__18);
v___x_1477_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__19));
v___x_1478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___x_1475_);
v___x_1479_ = ((lean_object*)(l_Lean_Server_Ilean_instReprHeader_repr___redArg___closed__20));
v___x_1480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1476_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set_uint8(v___x_1482_, sizeof(void*)*1, v___x_1447_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___redArg___boxed(lean_object* v_x_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_Server_Ilean_instReprHeader_repr___redArg(v_x_1483_);
lean_dec_ref(v_x_1483_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr(lean_object* v_x_1485_, lean_object* v_prec_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_Server_Ilean_instReprHeader_repr___redArg(v_x_1485_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprHeader_repr___boxed(lean_object* v_x_1488_, lean_object* v_prec_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Lean_Server_Ilean_instReprHeader_repr(v_x_1488_, v_prec_1489_);
lean_dec(v_prec_1489_);
lean_dec_ref(v_x_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl(lean_object* v_x_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_obj_tag_nat(v_x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorIdx___impl___boxed(lean_object* v_x_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Server_Ilean_ReadError_ctorIdx___impl(v_x_1495_);
lean_dec(v_x_1495_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___redArg(lean_object* v_t_1497_, lean_object* v_k_1498_){
_start:
{
switch(lean_obj_tag(v_t_1497_))
{
case 1:
{
uint32_t v_version_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v_version_1499_ = lean_ctor_get_uint32(v_t_1497_, 0);
lean_dec_ref_known(v_t_1497_, 0);
v___x_1500_ = lean_box_uint32(v_version_1499_);
v___x_1501_ = lean_apply_1(v_k_1498_, v___x_1500_);
return v___x_1501_;
}
case 4:
{
lean_object* v_msg_1502_; lean_object* v___x_1503_; 
v_msg_1502_ = lean_ctor_get(v_t_1497_, 0);
lean_inc_ref(v_msg_1502_);
lean_dec_ref_known(v_t_1497_, 1);
v___x_1503_ = lean_apply_1(v_k_1498_, v_msg_1502_);
return v___x_1503_;
}
default: 
{
lean_dec(v_t_1497_);
return v_k_1498_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim(lean_object* v_motive_1504_, lean_object* v_ctorIdx_1505_, lean_object* v_t_1506_, lean_object* v_h_1507_, lean_object* v_k_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1506_, v_k_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_ctorElim___boxed(lean_object* v_motive_1510_, lean_object* v_ctorIdx_1511_, lean_object* v_t_1512_, lean_object* v_h_1513_, lean_object* v_k_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_Server_Ilean_ReadError_ctorElim(v_motive_1510_, v_ctorIdx_1511_, v_t_1512_, v_h_1513_, v_k_1514_);
lean_dec(v_ctorIdx_1511_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim___redArg(lean_object* v_t_1516_, lean_object* v_badMagic_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1516_, v_badMagic_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badMagic_elim(lean_object* v_motive_1519_, lean_object* v_t_1520_, lean_object* v_h_1521_, lean_object* v_badMagic_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1520_, v_badMagic_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim___redArg(lean_object* v_t_1524_, lean_object* v_badVersion_1525_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1524_, v_badVersion_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_badVersion_elim(lean_object* v_motive_1527_, lean_object* v_t_1528_, lean_object* v_h_1529_, lean_object* v_badVersion_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1528_, v_badVersion_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim___redArg(lean_object* v_t_1532_, lean_object* v_truncated_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1532_, v_truncated_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_truncated_elim(lean_object* v_motive_1535_, lean_object* v_t_1536_, lean_object* v_h_1537_, lean_object* v_truncated_1538_){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1536_, v_truncated_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim___redArg(lean_object* v_t_1540_, lean_object* v_hashMismatch_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1540_, v_hashMismatch_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_hashMismatch_elim(lean_object* v_motive_1543_, lean_object* v_t_1544_, lean_object* v_h_1545_, lean_object* v_hashMismatch_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1544_, v_hashMismatch_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim___redArg(lean_object* v_t_1548_, lean_object* v_malformed_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1548_, v_malformed_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_ReadError_malformed_elim(lean_object* v_motive_1551_, lean_object* v_t_1552_, lean_object* v_h_1553_, lean_object* v_malformed_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Lean_Server_Ilean_ReadError_ctorElim___redArg(v_t_1552_, v_malformed_1554_);
return v___x_1555_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instInhabitedReadError_default(void){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = lean_box(0);
return v___x_1556_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instInhabitedReadError(void){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_box(0);
return v___x_1557_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_Ilean_instBEqReadError_beq(lean_object* v_x_1558_, lean_object* v_x_1559_){
_start:
{
switch(lean_obj_tag(v_x_1558_))
{
case 0:
{
if (lean_obj_tag(v_x_1559_) == 0)
{
uint8_t v___x_1560_; 
v___x_1560_ = 1;
return v___x_1560_;
}
else
{
uint8_t v___x_1561_; 
v___x_1561_ = 0;
return v___x_1561_;
}
}
case 1:
{
if (lean_obj_tag(v_x_1559_) == 1)
{
uint32_t v_version_1562_; uint32_t v_version_1563_; uint8_t v___x_1564_; 
v_version_1562_ = lean_ctor_get_uint32(v_x_1558_, 0);
v_version_1563_ = lean_ctor_get_uint32(v_x_1559_, 0);
v___x_1564_ = lean_uint32_dec_eq(v_version_1562_, v_version_1563_);
return v___x_1564_;
}
else
{
uint8_t v___x_1565_; 
v___x_1565_ = 0;
return v___x_1565_;
}
}
case 2:
{
if (lean_obj_tag(v_x_1559_) == 2)
{
uint8_t v___x_1566_; 
v___x_1566_ = 1;
return v___x_1566_;
}
else
{
uint8_t v___x_1567_; 
v___x_1567_ = 0;
return v___x_1567_;
}
}
case 3:
{
if (lean_obj_tag(v_x_1559_) == 3)
{
uint8_t v___x_1568_; 
v___x_1568_ = 1;
return v___x_1568_;
}
else
{
uint8_t v___x_1569_; 
v___x_1569_ = 0;
return v___x_1569_;
}
}
default: 
{
if (lean_obj_tag(v_x_1559_) == 4)
{
lean_object* v_msg_1570_; lean_object* v_msg_1571_; uint8_t v___x_1572_; 
v_msg_1570_ = lean_ctor_get(v_x_1558_, 0);
v_msg_1571_ = lean_ctor_get(v_x_1559_, 0);
v___x_1572_ = lean_string_dec_eq(v_msg_1570_, v_msg_1571_);
return v___x_1572_;
}
else
{
uint8_t v___x_1573_; 
v___x_1573_ = 0;
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instBEqReadError_beq___boxed(lean_object* v_x_1574_, lean_object* v_x_1575_){
_start:
{
uint8_t v_res_1576_; lean_object* v_r_1577_; 
v_res_1576_ = l_Lean_Server_Ilean_instBEqReadError_beq(v_x_1574_, v_x_1575_);
lean_dec(v_x_1575_);
lean_dec(v_x_1574_);
v_r_1577_ = lean_box(v_res_1576_);
return v_r_1577_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = lean_unsigned_to_nat(2u);
v___x_1590_ = lean_nat_to_int(v___x_1589_);
return v___x_1590_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7(void){
_start:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = lean_unsigned_to_nat(1u);
v___x_1592_ = lean_nat_to_int(v___x_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr(lean_object* v_x_1605_, lean_object* v_prec_1606_){
_start:
{
lean_object* v___y_1608_; lean_object* v___y_1615_; lean_object* v___y_1622_; 
switch(lean_obj_tag(v_x_1605_))
{
case 0:
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = lean_unsigned_to_nat(1024u);
v___x_1629_ = lean_nat_dec_le(v___x_1628_, v_prec_1606_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; 
v___x_1630_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1622_ = v___x_1630_;
goto v___jp_1621_;
}
else
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1622_ = v___x_1631_;
goto v___jp_1621_;
}
}
case 1:
{
uint32_t v_version_1632_; lean_object* v___y_1634_; lean_object* v___x_1644_; uint8_t v___x_1645_; 
v_version_1632_ = lean_ctor_get_uint32(v_x_1605_, 0);
lean_dec_ref_known(v_x_1605_, 0);
v___x_1644_ = lean_unsigned_to_nat(1024u);
v___x_1645_ = lean_nat_dec_le(v___x_1644_, v_prec_1606_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; 
v___x_1646_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1634_ = v___x_1646_;
goto v___jp_1633_;
}
else
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1634_ = v___x_1647_;
goto v___jp_1633_;
}
v___jp_1633_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1635_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__10));
v___x_1636_ = lean_uint32_to_nat(v_version_1632_);
v___x_1637_ = l_Nat_reprFast(v___x_1636_);
lean_dec(v___x_1636_);
v___x_1638_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
v___x_1639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1635_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
lean_inc(v___y_1634_);
v___x_1640_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___y_1634_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = 0;
v___x_1642_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1642_, 0, v___x_1640_);
lean_ctor_set_uint8(v___x_1642_, sizeof(void*)*1, v___x_1641_);
v___x_1643_ = l_Repr_addAppParen(v___x_1642_, v_prec_1606_);
return v___x_1643_;
}
}
case 2:
{
lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1648_ = lean_unsigned_to_nat(1024u);
v___x_1649_ = lean_nat_dec_le(v___x_1648_, v_prec_1606_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1615_ = v___x_1650_;
goto v___jp_1614_;
}
else
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1615_ = v___x_1651_;
goto v___jp_1614_;
}
}
case 3:
{
lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1652_ = lean_unsigned_to_nat(1024u);
v___x_1653_ = lean_nat_dec_le(v___x_1652_, v_prec_1606_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; 
v___x_1654_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1608_ = v___x_1654_;
goto v___jp_1607_;
}
else
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1608_ = v___x_1655_;
goto v___jp_1607_;
}
}
default: 
{
lean_object* v_msg_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1676_; 
v_msg_1656_ = lean_ctor_get(v_x_1605_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_x_1605_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1658_ = v_x_1605_;
v_isShared_1659_ = v_isSharedCheck_1676_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_msg_1656_);
lean_dec(v_x_1605_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1676_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___y_1661_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = lean_unsigned_to_nat(1024u);
v___x_1673_ = lean_nat_dec_le(v___x_1672_, v_prec_1606_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; 
v___x_1674_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__6, &l_Lean_Server_Ilean_instReprReadError_repr___closed__6_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__6);
v___y_1661_ = v___x_1674_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1675_; 
v___x_1675_ = lean_obj_once(&l_Lean_Server_Ilean_instReprReadError_repr___closed__7, &l_Lean_Server_Ilean_instReprReadError_repr___closed__7_once, _init_l_Lean_Server_Ilean_instReprReadError_repr___closed__7);
v___y_1661_ = v___x_1675_;
goto v___jp_1660_;
}
v___jp_1660_:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1665_; 
v___x_1662_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__13));
v___x_1663_ = l_String_quote(v_msg_1656_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set_tag(v___x_1658_, 3);
lean_ctor_set(v___x_1658_, 0, v___x_1663_);
v___x_1665_ = v___x_1658_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1666_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1662_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
lean_inc(v___y_1661_);
v___x_1667_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___y_1661_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = 0;
v___x_1669_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set_uint8(v___x_1669_, sizeof(void*)*1, v___x_1668_);
v___x_1670_ = l_Repr_addAppParen(v___x_1669_, v_prec_1606_);
return v___x_1670_;
}
}
}
}
}
v___jp_1607_:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; uint8_t v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1609_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__1));
lean_inc(v___y_1608_);
v___x_1610_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___y_1608_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
v___x_1611_ = 0;
v___x_1612_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1612_, 0, v___x_1610_);
lean_ctor_set_uint8(v___x_1612_, sizeof(void*)*1, v___x_1611_);
v___x_1613_ = l_Repr_addAppParen(v___x_1612_, v_prec_1606_);
return v___x_1613_;
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1616_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__3));
lean_inc(v___y_1615_);
v___x_1617_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1617_, 0, v___y_1615_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
v___x_1618_ = 0;
v___x_1619_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*1, v___x_1618_);
v___x_1620_ = l_Repr_addAppParen(v___x_1619_, v_prec_1606_);
return v___x_1620_;
}
v___jp_1621_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1623_ = ((lean_object*)(l_Lean_Server_Ilean_instReprReadError_repr___closed__5));
lean_inc(v___y_1622_);
v___x_1624_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___y_1622_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = 0;
v___x_1626_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1626_, 0, v___x_1624_);
lean_ctor_set_uint8(v___x_1626_, sizeof(void*)*1, v___x_1625_);
v___x_1627_ = l_Repr_addAppParen(v___x_1626_, v_prec_1606_);
return v___x_1627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instReprReadError_repr___boxed(lean_object* v_x_1677_, lean_object* v_prec_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l_Lean_Server_Ilean_instReprReadError_repr(v_x_1677_, v_prec_1678_);
lean_dec(v_prec_1678_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0(lean_object* v_x_1690_){
_start:
{
switch(lean_obj_tag(v_x_1690_))
{
case 0:
{
lean_object* v___x_1691_; 
v___x_1691_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__0));
return v___x_1691_;
}
case 1:
{
uint32_t v_version_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v_version_1692_ = lean_ctor_get_uint32(v_x_1690_, 0);
v___x_1693_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__1));
v___x_1694_ = lean_uint32_to_nat(v_version_1692_);
v___x_1695_ = l_Nat_reprFast(v___x_1694_);
lean_dec(v___x_1694_);
v___x_1696_ = lean_string_append(v___x_1693_, v___x_1695_);
lean_dec_ref(v___x_1695_);
v___x_1697_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__2));
v___x_1698_ = lean_string_append(v___x_1696_, v___x_1697_);
v___x_1699_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__3));
v___x_1700_ = lean_string_append(v___x_1698_, v___x_1699_);
v___x_1701_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__4));
v___x_1702_ = lean_string_append(v___x_1700_, v___x_1701_);
return v___x_1702_;
}
case 2:
{
lean_object* v___x_1703_; 
v___x_1703_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__5));
return v___x_1703_;
}
case 3:
{
lean_object* v___x_1704_; 
v___x_1704_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__6));
return v___x_1704_;
}
default: 
{
lean_object* v_msg_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_msg_1705_ = lean_ctor_get(v_x_1690_, 0);
v___x_1706_ = ((lean_object*)(l_Lean_Server_Ilean_instToStringReadError___lam__0___closed__7));
v___x_1707_ = lean_string_append(v___x_1706_, v_msg_1705_);
return v___x_1707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_instToStringReadError___lam__0___boxed(lean_object* v_x_1708_){
_start:
{
lean_object* v_res_1709_; 
v_res_1709_ = l_Lean_Server_Ilean_instToStringReadError___lam__0(v_x_1708_);
lean_dec(v_x_1708_);
return v_res_1709_;
}
}
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(lean_object* v_n_1712_){
_start:
{
lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1713_ = lean_unsigned_to_nat(4294967295u);
v___x_1714_ = lean_nat_dec_lt(v_n_1712_, v___x_1713_);
lean_dec(v___x_1713_);
if (v___x_1714_ == 0)
{
uint32_t v___x_1715_; 
v___x_1715_ = 4294967295;
return v___x_1715_;
}
else
{
uint32_t v___x_1716_; 
v___x_1716_ = lean_uint32_of_nat(v_n_1712_);
return v___x_1716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32___boxed(lean_object* v_n_1717_){
_start:
{
uint32_t v_res_1718_; lean_object* v_r_1719_; 
v_res_1718_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_clampU32(v_n_1717_);
lean_dec(v_n_1717_);
v_r_1719_ = lean_box_uint32(v_res_1718_);
return v_r_1719_;
}
}
static uint32_t _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString(void){
_start:
{
uint32_t v___x_1720_; 
v___x_1720_ = 4294967295;
return v___x_1720_;
}
}
static lean_object* _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0(void){
_start:
{
lean_object* v___x_1721_; lean_object* v___f_1722_; 
v___x_1721_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
v___f_1722_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1722_, 0, v___x_1721_);
return v___f_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern(lean_object* v_enc_1724_, lean_object* v_s_1725_){
_start:
{
lean_object* v_strings_1726_; lean_object* v_table_1727_; lean_object* v___f_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v_strings_1726_ = lean_ctor_get(v_enc_1724_, 0);
v_table_1727_ = lean_ctor_get(v_enc_1724_, 1);
v___f_1728_ = lean_obj_once(&l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0, &l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0_once, _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__0);
v___x_1729_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_Encoder_intern___closed__1));
lean_inc_ref(v_s_1725_);
v___x_1730_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_1728_, v___x_1729_, v_strings_1726_, v_s_1725_);
if (lean_obj_tag(v___x_1730_) == 0)
{
lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1743_; 
lean_inc_ref(v_table_1727_);
lean_inc_ref(v_strings_1726_);
v_isSharedCheck_1743_ = !lean_is_exclusive(v_enc_1724_);
if (v_isSharedCheck_1743_ == 0)
{
lean_object* v_unused_1744_; lean_object* v_unused_1745_; 
v_unused_1744_ = lean_ctor_get(v_enc_1724_, 1);
lean_dec(v_unused_1744_);
v_unused_1745_ = lean_ctor_get(v_enc_1724_, 0);
lean_dec(v_unused_1745_);
v___x_1732_ = v_enc_1724_;
v_isShared_1733_ = v_isSharedCheck_1743_;
goto v_resetjp_1731_;
}
else
{
lean_dec(v_enc_1724_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1743_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1734_; uint32_t v_index_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1740_; 
v___x_1734_ = lean_array_get_size(v_table_1727_);
v_index_1735_ = lean_uint32_of_nat(v___x_1734_);
v___x_1736_ = lean_box_uint32(v_index_1735_);
lean_inc_ref(v_s_1725_);
v___x_1737_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_1728_, v___x_1729_, v_strings_1726_, v_s_1725_, v___x_1736_);
v___x_1738_ = lean_array_push(v_table_1727_, v_s_1725_);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 1, v___x_1738_);
lean_ctor_set(v___x_1732_, 0, v___x_1737_);
v___x_1740_ = v___x_1732_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1742_, 1, v___x_1738_);
v___x_1740_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
lean_ctor_set_uint32(v___x_1741_, sizeof(void*)*1, v_index_1735_);
return v___x_1741_;
}
}
}
else
{
lean_object* v_val_1746_; lean_object* v___x_1747_; uint32_t v___x_1748_; 
lean_dec_ref(v_s_1725_);
v_val_1746_ = lean_ctor_get(v___x_1730_, 0);
lean_inc(v_val_1746_);
lean_dec_ref_known(v___x_1730_, 1);
v___x_1747_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_1747_, 0, v_enc_1724_);
v___x_1748_ = lean_unbox_uint32(v_val_1746_);
lean_dec(v_val_1746_);
lean_ctor_set_uint32(v___x_1747_, sizeof(void*)*1, v___x_1748_);
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(lean_object* v_b_1749_, uint32_t v_v_1750_){
_start:
{
uint8_t v___x_1751_; lean_object* v___x_1752_; uint32_t v___x_1753_; uint32_t v___x_1754_; uint8_t v___x_1755_; lean_object* v___x_1756_; uint32_t v___x_1757_; uint32_t v___x_1758_; uint8_t v___x_1759_; lean_object* v___x_1760_; uint32_t v___x_1761_; uint32_t v___x_1762_; uint8_t v___x_1763_; lean_object* v___x_1764_; 
v___x_1751_ = lean_uint32_to_uint8(v_v_1750_);
v___x_1752_ = lean_byte_array_push(v_b_1749_, v___x_1751_);
v___x_1753_ = 8;
v___x_1754_ = lean_uint32_shift_right(v_v_1750_, v___x_1753_);
v___x_1755_ = lean_uint32_to_uint8(v___x_1754_);
v___x_1756_ = lean_byte_array_push(v___x_1752_, v___x_1755_);
v___x_1757_ = 16;
v___x_1758_ = lean_uint32_shift_right(v_v_1750_, v___x_1757_);
v___x_1759_ = lean_uint32_to_uint8(v___x_1758_);
v___x_1760_ = lean_byte_array_push(v___x_1756_, v___x_1759_);
v___x_1761_ = 24;
v___x_1762_ = lean_uint32_shift_right(v_v_1750_, v___x_1761_);
v___x_1763_ = lean_uint32_to_uint8(v___x_1762_);
v___x_1764_ = lean_byte_array_push(v___x_1760_, v___x_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32___boxed(lean_object* v_b_1765_, lean_object* v_v_1766_){
_start:
{
uint32_t v_v_boxed_1767_; lean_object* v_res_1768_; 
v_v_boxed_1767_ = lean_unbox_uint32(v_v_1766_);
lean_dec(v_v_1766_);
v_res_1768_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU32(v_b_1765_, v_v_boxed_1767_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(lean_object* v_b_1769_, uint64_t v_v_1770_){
_start:
{
uint32_t v___x_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; uint32_t v___x_1774_; uint32_t v___x_1775_; uint8_t v___x_1776_; lean_object* v___x_1777_; uint32_t v___x_1778_; uint32_t v___x_1779_; uint8_t v___x_1780_; lean_object* v___x_1781_; uint32_t v___x_1782_; uint32_t v___x_1783_; uint8_t v___x_1784_; lean_object* v___x_1785_; uint64_t v___x_1786_; uint64_t v___x_1787_; uint32_t v___x_1788_; uint8_t v___x_1789_; lean_object* v___x_1790_; uint32_t v___x_1791_; uint8_t v___x_1792_; lean_object* v___x_1793_; uint32_t v___x_1794_; uint8_t v___x_1795_; lean_object* v___x_1796_; uint32_t v___x_1797_; uint8_t v___x_1798_; lean_object* v___x_1799_; 
v___x_1771_ = lean_uint64_to_uint32(v_v_1770_);
v___x_1772_ = lean_uint32_to_uint8(v___x_1771_);
v___x_1773_ = lean_byte_array_push(v_b_1769_, v___x_1772_);
v___x_1774_ = 8;
v___x_1775_ = lean_uint32_shift_right(v___x_1771_, v___x_1774_);
v___x_1776_ = lean_uint32_to_uint8(v___x_1775_);
v___x_1777_ = lean_byte_array_push(v___x_1773_, v___x_1776_);
v___x_1778_ = 16;
v___x_1779_ = lean_uint32_shift_right(v___x_1771_, v___x_1778_);
v___x_1780_ = lean_uint32_to_uint8(v___x_1779_);
v___x_1781_ = lean_byte_array_push(v___x_1777_, v___x_1780_);
v___x_1782_ = 24;
v___x_1783_ = lean_uint32_shift_right(v___x_1771_, v___x_1782_);
v___x_1784_ = lean_uint32_to_uint8(v___x_1783_);
v___x_1785_ = lean_byte_array_push(v___x_1781_, v___x_1784_);
v___x_1786_ = 32ULL;
v___x_1787_ = lean_uint64_shift_right(v_v_1770_, v___x_1786_);
v___x_1788_ = lean_uint64_to_uint32(v___x_1787_);
v___x_1789_ = lean_uint32_to_uint8(v___x_1788_);
v___x_1790_ = lean_byte_array_push(v___x_1785_, v___x_1789_);
v___x_1791_ = lean_uint32_shift_right(v___x_1788_, v___x_1774_);
v___x_1792_ = lean_uint32_to_uint8(v___x_1791_);
v___x_1793_ = lean_byte_array_push(v___x_1790_, v___x_1792_);
v___x_1794_ = lean_uint32_shift_right(v___x_1788_, v___x_1778_);
v___x_1795_ = lean_uint32_to_uint8(v___x_1794_);
v___x_1796_ = lean_byte_array_push(v___x_1793_, v___x_1795_);
v___x_1797_ = lean_uint32_shift_right(v___x_1788_, v___x_1782_);
v___x_1798_ = lean_uint32_to_uint8(v___x_1797_);
v___x_1799_ = lean_byte_array_push(v___x_1796_, v___x_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64___boxed(lean_object* v_b_1800_, lean_object* v_v_1801_){
_start:
{
uint64_t v_v_boxed_1802_; lean_object* v_res_1803_; 
v_v_boxed_1802_ = lean_unbox_uint64(v_v_1801_);
lean_dec_ref(v_v_1801_);
v_res_1803_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushU64(v_b_1800_, v_v_boxed_1802_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(lean_object* v_b_1804_, lean_object* v_n_1805_){
_start:
{
uint32_t v___y_1807_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = lean_unsigned_to_nat(4294967295u);
v___x_1823_ = lean_nat_dec_lt(v_n_1805_, v___x_1822_);
lean_dec(v___x_1822_);
if (v___x_1823_ == 0)
{
uint32_t v___x_1824_; 
v___x_1824_ = 4294967295;
v___y_1807_ = v___x_1824_;
goto v___jp_1806_;
}
else
{
uint32_t v___x_1825_; 
v___x_1825_ = lean_uint32_of_nat(v_n_1805_);
v___y_1807_ = v___x_1825_;
goto v___jp_1806_;
}
v___jp_1806_:
{
uint8_t v___x_1808_; lean_object* v___x_1809_; uint32_t v___x_1810_; uint32_t v___x_1811_; uint8_t v___x_1812_; lean_object* v___x_1813_; uint32_t v___x_1814_; uint32_t v___x_1815_; uint8_t v___x_1816_; lean_object* v___x_1817_; uint32_t v___x_1818_; uint32_t v___x_1819_; uint8_t v___x_1820_; lean_object* v___x_1821_; 
v___x_1808_ = lean_uint32_to_uint8(v___y_1807_);
v___x_1809_ = lean_byte_array_push(v_b_1804_, v___x_1808_);
v___x_1810_ = 8;
v___x_1811_ = lean_uint32_shift_right(v___y_1807_, v___x_1810_);
v___x_1812_ = lean_uint32_to_uint8(v___x_1811_);
v___x_1813_ = lean_byte_array_push(v___x_1809_, v___x_1812_);
v___x_1814_ = 16;
v___x_1815_ = lean_uint32_shift_right(v___y_1807_, v___x_1814_);
v___x_1816_ = lean_uint32_to_uint8(v___x_1815_);
v___x_1817_ = lean_byte_array_push(v___x_1813_, v___x_1816_);
v___x_1818_ = 24;
v___x_1819_ = lean_uint32_shift_right(v___y_1807_, v___x_1818_);
v___x_1820_ = lean_uint32_to_uint8(v___x_1819_);
v___x_1821_ = lean_byte_array_push(v___x_1817_, v___x_1820_);
return v___x_1821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat___boxed(lean_object* v_b_1826_, lean_object* v_n_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushNat(v_b_1826_, v_n_1827_);
lean_dec(v_n_1827_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(lean_object* v_b_1829_, lean_object* v_r_1830_){
_start:
{
lean_object* v___y_1832_; uint32_t v___y_1833_; uint32_t v___y_1834_; uint32_t v___y_1835_; uint32_t v___y_1836_; lean_object* v_start_1848_; lean_object* v_end_1849_; uint32_t v___y_1851_; uint32_t v___y_1852_; uint32_t v___y_1853_; lean_object* v___y_1854_; uint32_t v___y_1855_; lean_object* v___y_1873_; uint32_t v___y_1874_; uint32_t v___y_1875_; uint32_t v___y_1876_; uint32_t v___y_1877_; lean_object* v_line_1894_; lean_object* v_character_1895_; uint32_t v___y_1897_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
v_start_1848_ = lean_ctor_get(v_r_1830_, 0);
v_end_1849_ = lean_ctor_get(v_r_1830_, 1);
v_line_1894_ = lean_ctor_get(v_start_1848_, 0);
v_character_1895_ = lean_ctor_get(v_start_1848_, 1);
v___x_1916_ = lean_unsigned_to_nat(4294967295u);
v___x_1917_ = lean_nat_dec_lt(v_line_1894_, v___x_1916_);
lean_dec(v___x_1916_);
if (v___x_1917_ == 0)
{
uint32_t v___x_1918_; 
v___x_1918_ = 4294967295;
v___y_1897_ = v___x_1918_;
goto v___jp_1896_;
}
else
{
uint32_t v___x_1919_; 
v___x_1919_ = lean_uint32_of_nat(v_line_1894_);
v___y_1897_ = v___x_1919_;
goto v___jp_1896_;
}
v___jp_1831_:
{
uint8_t v___x_1837_; lean_object* v___x_1838_; uint32_t v___x_1839_; uint8_t v___x_1840_; lean_object* v___x_1841_; uint32_t v___x_1842_; uint8_t v___x_1843_; lean_object* v___x_1844_; uint32_t v___x_1845_; uint8_t v___x_1846_; lean_object* v___x_1847_; 
v___x_1837_ = lean_uint32_to_uint8(v___y_1836_);
v___x_1838_ = lean_byte_array_push(v___y_1832_, v___x_1837_);
v___x_1839_ = lean_uint32_shift_right(v___y_1836_, v___y_1833_);
v___x_1840_ = lean_uint32_to_uint8(v___x_1839_);
v___x_1841_ = lean_byte_array_push(v___x_1838_, v___x_1840_);
v___x_1842_ = lean_uint32_shift_right(v___y_1836_, v___y_1834_);
v___x_1843_ = lean_uint32_to_uint8(v___x_1842_);
v___x_1844_ = lean_byte_array_push(v___x_1841_, v___x_1843_);
v___x_1845_ = lean_uint32_shift_right(v___y_1836_, v___y_1835_);
v___x_1846_ = lean_uint32_to_uint8(v___x_1845_);
v___x_1847_ = lean_byte_array_push(v___x_1844_, v___x_1846_);
return v___x_1847_;
}
v___jp_1850_:
{
uint8_t v___x_1856_; lean_object* v_character_1857_; uint32_t v___x_1858_; uint32_t v___x_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; lean_object* v___x_1864_; uint32_t v___x_1865_; uint8_t v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; uint8_t v___x_1869_; 
v___x_1856_ = lean_uint32_to_uint8(v___y_1855_);
v_character_1857_ = lean_ctor_get(v_end_1849_, 1);
v___x_1858_ = lean_uint32_shift_right(v___y_1855_, v___y_1851_);
v___x_1859_ = lean_uint32_shift_right(v___y_1855_, v___y_1852_);
v___x_1860_ = lean_byte_array_push(v___y_1854_, v___x_1856_);
v___x_1861_ = lean_uint32_to_uint8(v___x_1858_);
v___x_1862_ = lean_byte_array_push(v___x_1860_, v___x_1861_);
v___x_1863_ = lean_uint32_to_uint8(v___x_1859_);
v___x_1864_ = lean_byte_array_push(v___x_1862_, v___x_1863_);
v___x_1865_ = lean_uint32_shift_right(v___y_1855_, v___y_1853_);
v___x_1866_ = lean_uint32_to_uint8(v___x_1865_);
v___x_1867_ = lean_byte_array_push(v___x_1864_, v___x_1866_);
v___x_1868_ = lean_unsigned_to_nat(4294967295u);
v___x_1869_ = lean_nat_dec_lt(v_character_1857_, v___x_1868_);
lean_dec(v___x_1868_);
if (v___x_1869_ == 0)
{
uint32_t v___x_1870_; 
v___x_1870_ = 4294967295;
v___y_1832_ = v___x_1867_;
v___y_1833_ = v___y_1851_;
v___y_1834_ = v___y_1852_;
v___y_1835_ = v___y_1853_;
v___y_1836_ = v___x_1870_;
goto v___jp_1831_;
}
else
{
uint32_t v___x_1871_; 
v___x_1871_ = lean_uint32_of_nat(v_character_1857_);
v___y_1832_ = v___x_1867_;
v___y_1833_ = v___y_1851_;
v___y_1834_ = v___y_1852_;
v___y_1835_ = v___y_1853_;
v___y_1836_ = v___x_1871_;
goto v___jp_1831_;
}
}
v___jp_1872_:
{
uint8_t v___x_1878_; lean_object* v_line_1879_; uint32_t v___x_1880_; uint32_t v___x_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; lean_object* v___x_1886_; uint32_t v___x_1887_; uint8_t v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1878_ = lean_uint32_to_uint8(v___y_1877_);
v_line_1879_ = lean_ctor_get(v_end_1849_, 0);
v___x_1880_ = lean_uint32_shift_right(v___y_1877_, v___y_1874_);
v___x_1881_ = lean_uint32_shift_right(v___y_1877_, v___y_1875_);
v___x_1882_ = lean_byte_array_push(v___y_1873_, v___x_1878_);
v___x_1883_ = lean_uint32_to_uint8(v___x_1880_);
v___x_1884_ = lean_byte_array_push(v___x_1882_, v___x_1883_);
v___x_1885_ = lean_uint32_to_uint8(v___x_1881_);
v___x_1886_ = lean_byte_array_push(v___x_1884_, v___x_1885_);
v___x_1887_ = lean_uint32_shift_right(v___y_1877_, v___y_1876_);
v___x_1888_ = lean_uint32_to_uint8(v___x_1887_);
v___x_1889_ = lean_byte_array_push(v___x_1886_, v___x_1888_);
v___x_1890_ = lean_unsigned_to_nat(4294967295u);
v___x_1891_ = lean_nat_dec_lt(v_line_1879_, v___x_1890_);
lean_dec(v___x_1890_);
if (v___x_1891_ == 0)
{
uint32_t v___x_1892_; 
v___x_1892_ = 4294967295;
v___y_1851_ = v___y_1874_;
v___y_1852_ = v___y_1875_;
v___y_1853_ = v___y_1876_;
v___y_1854_ = v___x_1889_;
v___y_1855_ = v___x_1892_;
goto v___jp_1850_;
}
else
{
uint32_t v___x_1893_; 
v___x_1893_ = lean_uint32_of_nat(v_line_1879_);
v___y_1851_ = v___y_1874_;
v___y_1852_ = v___y_1875_;
v___y_1853_ = v___y_1876_;
v___y_1854_ = v___x_1889_;
v___y_1855_ = v___x_1893_;
goto v___jp_1850_;
}
}
v___jp_1896_:
{
uint8_t v___x_1898_; uint32_t v___x_1899_; uint32_t v___x_1900_; uint32_t v___x_1901_; uint32_t v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; lean_object* v___x_1905_; uint8_t v___x_1906_; lean_object* v___x_1907_; uint32_t v___x_1908_; uint32_t v___x_1909_; uint8_t v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v___x_1898_ = lean_uint32_to_uint8(v___y_1897_);
v___x_1899_ = 8;
v___x_1900_ = lean_uint32_shift_right(v___y_1897_, v___x_1899_);
v___x_1901_ = 16;
v___x_1902_ = lean_uint32_shift_right(v___y_1897_, v___x_1901_);
v___x_1903_ = lean_byte_array_push(v_b_1829_, v___x_1898_);
v___x_1904_ = lean_uint32_to_uint8(v___x_1900_);
v___x_1905_ = lean_byte_array_push(v___x_1903_, v___x_1904_);
v___x_1906_ = lean_uint32_to_uint8(v___x_1902_);
v___x_1907_ = lean_byte_array_push(v___x_1905_, v___x_1906_);
v___x_1908_ = 24;
v___x_1909_ = lean_uint32_shift_right(v___y_1897_, v___x_1908_);
v___x_1910_ = lean_uint32_to_uint8(v___x_1909_);
v___x_1911_ = lean_byte_array_push(v___x_1907_, v___x_1910_);
v___x_1912_ = lean_unsigned_to_nat(4294967295u);
v___x_1913_ = lean_nat_dec_lt(v_character_1895_, v___x_1912_);
lean_dec(v___x_1912_);
if (v___x_1913_ == 0)
{
uint32_t v___x_1914_; 
v___x_1914_ = 4294967295;
v___y_1873_ = v___x_1911_;
v___y_1874_ = v___x_1899_;
v___y_1875_ = v___x_1901_;
v___y_1876_ = v___x_1908_;
v___y_1877_ = v___x_1914_;
goto v___jp_1872_;
}
else
{
uint32_t v___x_1915_; 
v___x_1915_ = lean_uint32_of_nat(v_character_1895_);
v___y_1873_ = v___x_1911_;
v___y_1874_ = v___x_1899_;
v___y_1875_ = v___x_1901_;
v___y_1876_ = v___x_1908_;
v___y_1877_ = v___x_1915_;
goto v___jp_1872_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange___boxed(lean_object* v_b_1920_, lean_object* v_r_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_pushRange(v_b_1920_, v_r_1921_);
lean_dec_ref(v_r_1921_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10___redArg(lean_object* v_x_1923_, lean_object* v_x_1924_){
_start:
{
if (lean_obj_tag(v_x_1924_) == 0)
{
return v_x_1923_;
}
else
{
lean_object* v_key_1925_; lean_object* v_value_1926_; lean_object* v_tail_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1950_; 
v_key_1925_ = lean_ctor_get(v_x_1924_, 0);
v_value_1926_ = lean_ctor_get(v_x_1924_, 1);
v_tail_1927_ = lean_ctor_get(v_x_1924_, 2);
v_isSharedCheck_1950_ = !lean_is_exclusive(v_x_1924_);
if (v_isSharedCheck_1950_ == 0)
{
v___x_1929_ = v_x_1924_;
v_isShared_1930_ = v_isSharedCheck_1950_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_tail_1927_);
lean_inc(v_value_1926_);
lean_inc(v_key_1925_);
lean_dec(v_x_1924_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1950_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1931_; uint64_t v___x_1932_; uint64_t v___x_1933_; uint64_t v___x_1934_; uint64_t v_fold_1935_; uint64_t v___x_1936_; uint64_t v___x_1937_; uint64_t v___x_1938_; size_t v___x_1939_; size_t v___x_1940_; size_t v___x_1941_; size_t v___x_1942_; size_t v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1946_; 
v___x_1931_ = lean_array_get_size(v_x_1923_);
v___x_1932_ = lean_string_hash(v_key_1925_);
v___x_1933_ = 32ULL;
v___x_1934_ = lean_uint64_shift_right(v___x_1932_, v___x_1933_);
v_fold_1935_ = lean_uint64_xor(v___x_1932_, v___x_1934_);
v___x_1936_ = 16ULL;
v___x_1937_ = lean_uint64_shift_right(v_fold_1935_, v___x_1936_);
v___x_1938_ = lean_uint64_xor(v_fold_1935_, v___x_1937_);
v___x_1939_ = lean_uint64_to_usize(v___x_1938_);
v___x_1940_ = lean_usize_of_nat(v___x_1931_);
v___x_1941_ = ((size_t)1ULL);
v___x_1942_ = lean_usize_sub(v___x_1940_, v___x_1941_);
v___x_1943_ = lean_usize_land(v___x_1939_, v___x_1942_);
v___x_1944_ = lean_array_uget_borrowed(v_x_1923_, v___x_1943_);
lean_inc(v___x_1944_);
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 2, v___x_1944_);
v___x_1946_ = v___x_1929_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v_key_1925_);
lean_ctor_set(v_reuseFailAlloc_1949_, 1, v_value_1926_);
lean_ctor_set(v_reuseFailAlloc_1949_, 2, v___x_1944_);
v___x_1946_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
lean_object* v___x_1947_; 
v___x_1947_ = lean_array_uset(v_x_1923_, v___x_1943_, v___x_1946_);
v_x_1923_ = v___x_1947_;
v_x_1924_ = v_tail_1927_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1951_, lean_object* v_source_1952_, lean_object* v_target_1953_){
_start:
{
lean_object* v___x_1954_; uint8_t v___x_1955_; 
v___x_1954_ = lean_array_get_size(v_source_1952_);
v___x_1955_ = lean_nat_dec_lt(v_i_1951_, v___x_1954_);
if (v___x_1955_ == 0)
{
lean_dec_ref(v_source_1952_);
lean_dec(v_i_1951_);
return v_target_1953_;
}
else
{
lean_object* v_es_1956_; lean_object* v___x_1957_; lean_object* v_source_1958_; lean_object* v_target_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; 
v_es_1956_ = lean_array_fget(v_source_1952_, v_i_1951_);
v___x_1957_ = lean_box(0);
v_source_1958_ = lean_array_fset(v_source_1952_, v_i_1951_, v___x_1957_);
v_target_1959_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10___redArg(v_target_1953_, v_es_1956_);
v___x_1960_ = lean_unsigned_to_nat(1u);
v___x_1961_ = lean_nat_add(v_i_1951_, v___x_1960_);
lean_dec(v_i_1951_);
v_i_1951_ = v___x_1961_;
v_source_1952_ = v_source_1958_;
v_target_1953_ = v_target_1959_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3___redArg(lean_object* v_data_1963_){
_start:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v_nbuckets_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1964_ = lean_array_get_size(v_data_1963_);
v___x_1965_ = lean_unsigned_to_nat(2u);
v_nbuckets_1966_ = lean_nat_mul(v___x_1964_, v___x_1965_);
v___x_1967_ = lean_unsigned_to_nat(0u);
v___x_1968_ = lean_box(0);
v___x_1969_ = lean_mk_array(v_nbuckets_1966_, v___x_1968_);
v___x_1970_ = lean_array_propagate_mark(v_data_1963_, v___x_1969_);
v___x_1971_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4___redArg(v___x_1967_, v_data_1963_, v___x_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg(lean_object* v_a_1972_, lean_object* v_x_1973_){
_start:
{
if (lean_obj_tag(v_x_1973_) == 0)
{
uint8_t v___x_1974_; 
v___x_1974_ = 0;
return v___x_1974_;
}
else
{
lean_object* v_key_1975_; lean_object* v_tail_1976_; uint8_t v___x_1977_; 
v_key_1975_ = lean_ctor_get(v_x_1973_, 0);
v_tail_1976_ = lean_ctor_get(v_x_1973_, 2);
v___x_1977_ = lean_string_dec_eq(v_key_1975_, v_a_1972_);
if (v___x_1977_ == 0)
{
v_x_1973_ = v_tail_1976_;
goto _start;
}
else
{
return v___x_1977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg___boxed(lean_object* v_a_1979_, lean_object* v_x_1980_){
_start:
{
uint8_t v_res_1981_; lean_object* v_r_1982_; 
v_res_1981_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg(v_a_1979_, v_x_1980_);
lean_dec(v_x_1980_);
lean_dec_ref(v_a_1979_);
v_r_1982_ = lean_box(v_res_1981_);
return v_r_1982_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4___redArg(lean_object* v_a_1983_, lean_object* v_b_1984_, lean_object* v_x_1985_){
_start:
{
if (lean_obj_tag(v_x_1985_) == 0)
{
lean_dec(v_b_1984_);
lean_dec_ref(v_a_1983_);
return v_x_1985_;
}
else
{
lean_object* v_key_1986_; lean_object* v_value_1987_; lean_object* v_tail_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2000_; 
v_key_1986_ = lean_ctor_get(v_x_1985_, 0);
v_value_1987_ = lean_ctor_get(v_x_1985_, 1);
v_tail_1988_ = lean_ctor_get(v_x_1985_, 2);
v_isSharedCheck_2000_ = !lean_is_exclusive(v_x_1985_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1990_ = v_x_1985_;
v_isShared_1991_ = v_isSharedCheck_2000_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_tail_1988_);
lean_inc(v_value_1987_);
lean_inc(v_key_1986_);
lean_dec(v_x_1985_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2000_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
uint8_t v___x_1992_; 
v___x_1992_ = lean_string_dec_eq(v_key_1986_, v_a_1983_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1993_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4___redArg(v_a_1983_, v_b_1984_, v_tail_1988_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 2, v___x_1993_);
v___x_1995_ = v___x_1990_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_key_1986_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_value_1987_);
lean_ctor_set(v_reuseFailAlloc_1996_, 2, v___x_1993_);
v___x_1995_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
return v___x_1995_;
}
}
else
{
lean_object* v___x_1998_; 
lean_dec(v_value_1987_);
lean_dec(v_key_1986_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 1, v_b_1984_);
lean_ctor_set(v___x_1990_, 0, v_a_1983_);
v___x_1998_ = v___x_1990_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1983_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_b_1984_);
lean_ctor_set(v_reuseFailAlloc_1999_, 2, v_tail_1988_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(lean_object* v_m_2001_, lean_object* v_a_2002_, lean_object* v_b_2003_){
_start:
{
lean_object* v_size_2004_; lean_object* v_buckets_2005_; lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2048_; 
v_size_2004_ = lean_ctor_get(v_m_2001_, 0);
v_buckets_2005_ = lean_ctor_get(v_m_2001_, 1);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_m_2001_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2007_ = v_m_2001_;
v_isShared_2008_ = v_isSharedCheck_2048_;
goto v_resetjp_2006_;
}
else
{
lean_inc(v_buckets_2005_);
lean_inc(v_size_2004_);
lean_dec(v_m_2001_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2048_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v___x_2009_; uint64_t v___x_2010_; uint64_t v___x_2011_; uint64_t v___x_2012_; uint64_t v_fold_2013_; uint64_t v___x_2014_; uint64_t v___x_2015_; uint64_t v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; size_t v___x_2020_; size_t v___x_2021_; lean_object* v_bkt_2022_; uint8_t v___x_2023_; 
v___x_2009_ = lean_array_get_size(v_buckets_2005_);
v___x_2010_ = lean_string_hash(v_a_2002_);
v___x_2011_ = 32ULL;
v___x_2012_ = lean_uint64_shift_right(v___x_2010_, v___x_2011_);
v_fold_2013_ = lean_uint64_xor(v___x_2010_, v___x_2012_);
v___x_2014_ = 16ULL;
v___x_2015_ = lean_uint64_shift_right(v_fold_2013_, v___x_2014_);
v___x_2016_ = lean_uint64_xor(v_fold_2013_, v___x_2015_);
v___x_2017_ = lean_uint64_to_usize(v___x_2016_);
v___x_2018_ = lean_usize_of_nat(v___x_2009_);
v___x_2019_ = ((size_t)1ULL);
v___x_2020_ = lean_usize_sub(v___x_2018_, v___x_2019_);
v___x_2021_ = lean_usize_land(v___x_2017_, v___x_2020_);
v_bkt_2022_ = lean_array_uget_borrowed(v_buckets_2005_, v___x_2021_);
v___x_2023_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg(v_a_2002_, v_bkt_2022_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; lean_object* v_size_x27_2025_; lean_object* v___x_2026_; lean_object* v_buckets_x27_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; uint8_t v___x_2033_; 
v___x_2024_ = lean_unsigned_to_nat(1u);
v_size_x27_2025_ = lean_nat_add(v_size_2004_, v___x_2024_);
lean_dec(v_size_2004_);
lean_inc(v_bkt_2022_);
v___x_2026_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2026_, 0, v_a_2002_);
lean_ctor_set(v___x_2026_, 1, v_b_2003_);
lean_ctor_set(v___x_2026_, 2, v_bkt_2022_);
v_buckets_x27_2027_ = lean_array_uset(v_buckets_2005_, v___x_2021_, v___x_2026_);
v___x_2028_ = lean_unsigned_to_nat(4u);
v___x_2029_ = lean_nat_mul(v_size_x27_2025_, v___x_2028_);
v___x_2030_ = lean_unsigned_to_nat(3u);
v___x_2031_ = lean_nat_div(v___x_2029_, v___x_2030_);
lean_dec(v___x_2029_);
v___x_2032_ = lean_array_get_size(v_buckets_x27_2027_);
v___x_2033_ = lean_nat_dec_le(v___x_2031_, v___x_2032_);
lean_dec(v___x_2031_);
if (v___x_2033_ == 0)
{
lean_object* v_val_2034_; lean_object* v___x_2036_; 
v_val_2034_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3___redArg(v_buckets_x27_2027_);
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 1, v_val_2034_);
lean_ctor_set(v___x_2007_, 0, v_size_x27_2025_);
v___x_2036_ = v___x_2007_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_size_x27_2025_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_val_2034_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
else
{
lean_object* v___x_2039_; 
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 1, v_buckets_x27_2027_);
lean_ctor_set(v___x_2007_, 0, v_size_x27_2025_);
v___x_2039_ = v___x_2007_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_size_x27_2025_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_buckets_x27_2027_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
else
{
lean_object* v___x_2041_; lean_object* v_buckets_x27_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2046_; 
lean_inc(v_bkt_2022_);
v___x_2041_ = lean_box(0);
v_buckets_x27_2042_ = lean_array_uset(v_buckets_2005_, v___x_2021_, v___x_2041_);
v___x_2043_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4___redArg(v_a_2002_, v_b_2003_, v_bkt_2022_);
v___x_2044_ = lean_array_uset(v_buckets_x27_2042_, v___x_2021_, v___x_2043_);
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 1, v___x_2044_);
v___x_2046_ = v___x_2007_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_size_2004_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v___x_2044_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg(lean_object* v_a_2049_, lean_object* v_x_2050_){
_start:
{
if (lean_obj_tag(v_x_2050_) == 0)
{
lean_object* v___x_2051_; 
v___x_2051_ = lean_box(0);
return v___x_2051_;
}
else
{
lean_object* v_key_2052_; lean_object* v_value_2053_; lean_object* v_tail_2054_; uint8_t v___x_2055_; 
v_key_2052_ = lean_ctor_get(v_x_2050_, 0);
v_value_2053_ = lean_ctor_get(v_x_2050_, 1);
v_tail_2054_ = lean_ctor_get(v_x_2050_, 2);
v___x_2055_ = lean_string_dec_eq(v_key_2052_, v_a_2049_);
if (v___x_2055_ == 0)
{
v_x_2050_ = v_tail_2054_;
goto _start;
}
else
{
lean_object* v___x_2057_; 
lean_inc(v_value_2053_);
v___x_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2057_, 0, v_value_2053_);
return v___x_2057_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg___boxed(lean_object* v_a_2058_, lean_object* v_x_2059_){
_start:
{
lean_object* v_res_2060_; 
v_res_2060_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg(v_a_2058_, v_x_2059_);
lean_dec(v_x_2059_);
lean_dec_ref(v_a_2058_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(lean_object* v_m_2061_, lean_object* v_a_2062_){
_start:
{
lean_object* v_buckets_2063_; lean_object* v___x_2064_; uint64_t v___x_2065_; uint64_t v___x_2066_; uint64_t v___x_2067_; uint64_t v_fold_2068_; uint64_t v___x_2069_; uint64_t v___x_2070_; uint64_t v___x_2071_; size_t v___x_2072_; size_t v___x_2073_; size_t v___x_2074_; size_t v___x_2075_; size_t v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v_buckets_2063_ = lean_ctor_get(v_m_2061_, 1);
v___x_2064_ = lean_array_get_size(v_buckets_2063_);
v___x_2065_ = lean_string_hash(v_a_2062_);
v___x_2066_ = 32ULL;
v___x_2067_ = lean_uint64_shift_right(v___x_2065_, v___x_2066_);
v_fold_2068_ = lean_uint64_xor(v___x_2065_, v___x_2067_);
v___x_2069_ = 16ULL;
v___x_2070_ = lean_uint64_shift_right(v_fold_2068_, v___x_2069_);
v___x_2071_ = lean_uint64_xor(v_fold_2068_, v___x_2070_);
v___x_2072_ = lean_uint64_to_usize(v___x_2071_);
v___x_2073_ = lean_usize_of_nat(v___x_2064_);
v___x_2074_ = ((size_t)1ULL);
v___x_2075_ = lean_usize_sub(v___x_2073_, v___x_2074_);
v___x_2076_ = lean_usize_land(v___x_2072_, v___x_2075_);
v___x_2077_ = lean_array_uget_borrowed(v_buckets_2063_, v___x_2076_);
v___x_2078_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg(v_a_2062_, v___x_2077_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg___boxed(lean_object* v_m_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v_res_2081_; 
v_res_2081_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_m_2079_, v_a_2080_);
lean_dec_ref(v_a_2080_);
lean_dec_ref(v_m_2079_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody___lam__0(lean_object* v_x_2082_, lean_object* v_____s_2083_){
_start:
{
lean_object* v_snd_2084_; lean_object* v_fst_2085_; lean_object* v_snd_2086_; lean_object* v_fst_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2342_; 
v_snd_2084_ = lean_ctor_get(v_____s_2083_, 1);
lean_inc(v_snd_2084_);
v_fst_2085_ = lean_ctor_get(v_x_2082_, 0);
lean_inc(v_fst_2085_);
v_snd_2086_ = lean_ctor_get(v_x_2082_, 1);
lean_inc(v_snd_2086_);
lean_dec_ref(v_x_2082_);
v_fst_2087_ = lean_ctor_get(v_____s_2083_, 0);
v_isSharedCheck_2342_ = !lean_is_exclusive(v_____s_2083_);
if (v_isSharedCheck_2342_ == 0)
{
lean_object* v_unused_2343_; 
v_unused_2343_ = lean_ctor_get(v_____s_2083_, 1);
lean_dec(v_unused_2343_);
v___x_2089_ = v_____s_2083_;
v_isShared_2090_ = v_isSharedCheck_2342_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_fst_2087_);
lean_dec(v_____s_2083_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2342_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v_fst_2091_; lean_object* v_snd_2092_; lean_object* v___x_2094_; uint8_t v_isShared_2095_; uint8_t v_isSharedCheck_2341_; 
v_fst_2091_ = lean_ctor_get(v_snd_2084_, 0);
v_snd_2092_ = lean_ctor_get(v_snd_2084_, 1);
v_isSharedCheck_2341_ = !lean_is_exclusive(v_snd_2084_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2094_ = v_snd_2084_;
v_isShared_2095_ = v_isSharedCheck_2341_;
goto v_resetjp_2093_;
}
else
{
lean_inc(v_snd_2092_);
lean_inc(v_fst_2091_);
lean_dec(v_snd_2084_);
v___x_2094_ = lean_box(0);
v_isShared_2095_ = v_isSharedCheck_2341_;
goto v_resetjp_2093_;
}
v_resetjp_2093_:
{
lean_object* v___y_2097_; uint32_t v___y_2098_; lean_object* v___y_2099_; uint32_t v___y_2100_; uint32_t v___y_2101_; uint32_t v___y_2102_; lean_object* v___y_2126_; uint32_t v___y_2127_; lean_object* v___y_2128_; uint32_t v___y_2129_; uint32_t v___y_2130_; lean_object* v_character_2131_; uint32_t v___y_2132_; uint32_t v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; uint32_t v___y_2152_; uint32_t v___y_2153_; lean_object* v___y_2154_; uint32_t v___y_2155_; uint32_t v___y_2174_; lean_object* v___y_2175_; uint32_t v___y_2176_; lean_object* v___y_2177_; uint32_t v___y_2178_; lean_object* v_character_2179_; lean_object* v___y_2180_; uint32_t v___y_2181_; uint32_t v___y_2198_; lean_object* v___y_2199_; uint32_t v___y_2200_; uint32_t v___y_2201_; lean_object* v___y_2202_; uint32_t v___y_2203_; lean_object* v___y_2225_; uint32_t v___y_2226_; lean_object* v_character_2227_; lean_object* v___y_2228_; uint32_t v___y_2229_; uint32_t v___y_2230_; uint32_t v___y_2231_; uint32_t v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; uint32_t v___y_2251_; uint32_t v___y_2252_; lean_object* v___y_2253_; uint32_t v___y_2254_; lean_object* v___y_2273_; uint32_t v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v_character_2277_; uint32_t v___y_2278_; uint32_t v___y_2279_; uint32_t v___y_2280_; uint32_t v_index_2297_; lean_object* v_encoder_2298_; lean_object* v_strings_2322_; lean_object* v_table_2323_; lean_object* v___x_2324_; 
v_strings_2322_ = lean_ctor_get(v_fst_2087_, 0);
v_table_2323_ = lean_ctor_get(v_fst_2087_, 1);
v___x_2324_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_strings_2322_, v_fst_2085_);
if (lean_obj_tag(v___x_2324_) == 0)
{
lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2336_; 
lean_inc_ref(v_table_2323_);
lean_inc_ref(v_strings_2322_);
v_isSharedCheck_2336_ = !lean_is_exclusive(v_fst_2087_);
if (v_isSharedCheck_2336_ == 0)
{
lean_object* v_unused_2337_; lean_object* v_unused_2338_; 
v_unused_2337_ = lean_ctor_get(v_fst_2087_, 1);
lean_dec(v_unused_2337_);
v_unused_2338_ = lean_ctor_get(v_fst_2087_, 0);
lean_dec(v_unused_2338_);
v___x_2326_ = v_fst_2087_;
v_isShared_2327_ = v_isSharedCheck_2336_;
goto v_resetjp_2325_;
}
else
{
lean_dec(v_fst_2087_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2336_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; uint32_t v_index_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2328_ = lean_array_get_size(v_table_2323_);
v_index_2329_ = lean_uint32_of_nat(v___x_2328_);
v___x_2330_ = lean_box_uint32(v_index_2329_);
lean_inc(v_fst_2085_);
v___x_2331_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_strings_2322_, v_fst_2085_, v___x_2330_);
v___x_2332_ = lean_array_push(v_table_2323_, v_fst_2085_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v___x_2332_);
lean_ctor_set(v___x_2326_, 0, v___x_2331_);
v___x_2334_ = v___x_2326_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v___x_2331_);
lean_ctor_set(v_reuseFailAlloc_2335_, 1, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
v_index_2297_ = v_index_2329_;
v_encoder_2298_ = v___x_2334_;
goto v___jp_2296_;
}
}
}
else
{
lean_object* v_val_2339_; uint32_t v___x_2340_; 
lean_dec(v_fst_2085_);
v_val_2339_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_val_2339_);
lean_dec_ref_known(v___x_2324_, 1);
v___x_2340_ = lean_unbox_uint32(v_val_2339_);
lean_dec(v_val_2339_);
v_index_2297_ = v___x_2340_;
v_encoder_2298_ = v_fst_2087_;
goto v___jp_2296_;
}
v___jp_2096_:
{
uint8_t v___x_2103_; lean_object* v___x_2104_; uint32_t v___x_2105_; uint8_t v___x_2106_; lean_object* v___x_2107_; uint32_t v___x_2108_; uint8_t v___x_2109_; lean_object* v___x_2110_; uint32_t v___x_2111_; uint8_t v___x_2112_; lean_object* v___x_2113_; uint32_t v___x_2114_; uint32_t v___x_2115_; uint32_t v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2103_ = lean_uint32_to_uint8(v___y_2102_);
v___x_2104_ = lean_byte_array_push(v___y_2097_, v___x_2103_);
v___x_2105_ = lean_uint32_shift_right(v___y_2102_, v___y_2101_);
v___x_2106_ = lean_uint32_to_uint8(v___x_2105_);
v___x_2107_ = lean_byte_array_push(v___x_2104_, v___x_2106_);
v___x_2108_ = lean_uint32_shift_right(v___y_2102_, v___y_2098_);
v___x_2109_ = lean_uint32_to_uint8(v___x_2108_);
v___x_2110_ = lean_byte_array_push(v___x_2107_, v___x_2109_);
v___x_2111_ = lean_uint32_shift_right(v___y_2102_, v___y_2100_);
v___x_2112_ = lean_uint32_to_uint8(v___x_2111_);
v___x_2113_ = lean_byte_array_push(v___x_2110_, v___x_2112_);
v___x_2114_ = 1;
v___x_2115_ = lean_unbox_uint32(v_snd_2092_);
lean_dec(v_snd_2092_);
v___x_2116_ = lean_uint32_add(v___x_2115_, v___x_2114_);
v___x_2117_ = lean_box_uint32(v___x_2116_);
if (v_isShared_2095_ == 0)
{
lean_ctor_set(v___x_2094_, 1, v___x_2117_);
lean_ctor_set(v___x_2094_, 0, v___x_2113_);
v___x_2119_ = v___x_2094_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2113_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v___x_2117_);
v___x_2119_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
lean_object* v___x_2121_; 
if (v_isShared_2090_ == 0)
{
lean_ctor_set(v___x_2089_, 1, v___x_2119_);
lean_ctor_set(v___x_2089_, 0, v___y_2099_);
v___x_2121_ = v___x_2089_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___y_2099_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v___x_2119_);
v___x_2121_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
lean_object* v___x_2122_; 
v___x_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2121_);
return v___x_2122_;
}
}
}
v___jp_2125_:
{
uint8_t v___x_2133_; uint32_t v___x_2134_; uint32_t v___x_2135_; lean_object* v___x_2136_; uint8_t v___x_2137_; lean_object* v___x_2138_; uint8_t v___x_2139_; lean_object* v___x_2140_; uint32_t v___x_2141_; uint8_t v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2133_ = lean_uint32_to_uint8(v___y_2132_);
v___x_2134_ = lean_uint32_shift_right(v___y_2132_, v___y_2130_);
v___x_2135_ = lean_uint32_shift_right(v___y_2132_, v___y_2127_);
v___x_2136_ = lean_byte_array_push(v___y_2126_, v___x_2133_);
v___x_2137_ = lean_uint32_to_uint8(v___x_2134_);
v___x_2138_ = lean_byte_array_push(v___x_2136_, v___x_2137_);
v___x_2139_ = lean_uint32_to_uint8(v___x_2135_);
v___x_2140_ = lean_byte_array_push(v___x_2138_, v___x_2139_);
v___x_2141_ = lean_uint32_shift_right(v___y_2132_, v___y_2129_);
v___x_2142_ = lean_uint32_to_uint8(v___x_2141_);
v___x_2143_ = lean_byte_array_push(v___x_2140_, v___x_2142_);
v___x_2144_ = lean_unsigned_to_nat(4294967295u);
v___x_2145_ = lean_nat_dec_lt(v_character_2131_, v___x_2144_);
lean_dec(v___x_2144_);
if (v___x_2145_ == 0)
{
uint32_t v___x_2146_; 
lean_dec(v_character_2131_);
v___x_2146_ = 4294967295;
v___y_2097_ = v___x_2143_;
v___y_2098_ = v___y_2127_;
v___y_2099_ = v___y_2128_;
v___y_2100_ = v___y_2129_;
v___y_2101_ = v___y_2130_;
v___y_2102_ = v___x_2146_;
goto v___jp_2096_;
}
else
{
uint32_t v___x_2147_; 
v___x_2147_ = lean_uint32_of_nat(v_character_2131_);
lean_dec(v_character_2131_);
v___y_2097_ = v___x_2143_;
v___y_2098_ = v___y_2127_;
v___y_2099_ = v___y_2128_;
v___y_2100_ = v___y_2129_;
v___y_2101_ = v___y_2130_;
v___y_2102_ = v___x_2147_;
goto v___jp_2096_;
}
}
v___jp_2148_:
{
lean_object* v_line_2156_; lean_object* v_character_2157_; uint8_t v___x_2158_; uint32_t v___x_2159_; uint32_t v___x_2160_; lean_object* v___x_2161_; uint8_t v___x_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; lean_object* v___x_2165_; uint32_t v___x_2166_; uint8_t v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v___x_2170_; 
v_line_2156_ = lean_ctor_get(v___y_2154_, 0);
lean_inc(v_line_2156_);
v_character_2157_ = lean_ctor_get(v___y_2154_, 1);
lean_inc(v_character_2157_);
lean_dec_ref(v___y_2154_);
v___x_2158_ = lean_uint32_to_uint8(v___y_2155_);
v___x_2159_ = lean_uint32_shift_right(v___y_2155_, v___y_2153_);
v___x_2160_ = lean_uint32_shift_right(v___y_2155_, v___y_2149_);
v___x_2161_ = lean_byte_array_push(v___y_2150_, v___x_2158_);
v___x_2162_ = lean_uint32_to_uint8(v___x_2159_);
v___x_2163_ = lean_byte_array_push(v___x_2161_, v___x_2162_);
v___x_2164_ = lean_uint32_to_uint8(v___x_2160_);
v___x_2165_ = lean_byte_array_push(v___x_2163_, v___x_2164_);
v___x_2166_ = lean_uint32_shift_right(v___y_2155_, v___y_2152_);
v___x_2167_ = lean_uint32_to_uint8(v___x_2166_);
v___x_2168_ = lean_byte_array_push(v___x_2165_, v___x_2167_);
v___x_2169_ = lean_unsigned_to_nat(4294967295u);
v___x_2170_ = lean_nat_dec_lt(v_line_2156_, v___x_2169_);
lean_dec(v___x_2169_);
if (v___x_2170_ == 0)
{
uint32_t v___x_2171_; 
lean_dec(v_line_2156_);
v___x_2171_ = 4294967295;
v___y_2126_ = v___x_2168_;
v___y_2127_ = v___y_2149_;
v___y_2128_ = v___y_2151_;
v___y_2129_ = v___y_2152_;
v___y_2130_ = v___y_2153_;
v_character_2131_ = v_character_2157_;
v___y_2132_ = v___x_2171_;
goto v___jp_2125_;
}
else
{
uint32_t v___x_2172_; 
v___x_2172_ = lean_uint32_of_nat(v_line_2156_);
lean_dec(v_line_2156_);
v___y_2126_ = v___x_2168_;
v___y_2127_ = v___y_2149_;
v___y_2128_ = v___y_2151_;
v___y_2129_ = v___y_2152_;
v___y_2130_ = v___y_2153_;
v_character_2131_ = v_character_2157_;
v___y_2132_ = v___x_2172_;
goto v___jp_2125_;
}
}
v___jp_2173_:
{
uint8_t v___x_2182_; uint32_t v___x_2183_; uint32_t v___x_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; lean_object* v___x_2189_; uint32_t v___x_2190_; uint8_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; uint8_t v___x_2194_; 
v___x_2182_ = lean_uint32_to_uint8(v___y_2181_);
v___x_2183_ = lean_uint32_shift_right(v___y_2181_, v___y_2178_);
v___x_2184_ = lean_uint32_shift_right(v___y_2181_, v___y_2174_);
v___x_2185_ = lean_byte_array_push(v___y_2177_, v___x_2182_);
v___x_2186_ = lean_uint32_to_uint8(v___x_2183_);
v___x_2187_ = lean_byte_array_push(v___x_2185_, v___x_2186_);
v___x_2188_ = lean_uint32_to_uint8(v___x_2184_);
v___x_2189_ = lean_byte_array_push(v___x_2187_, v___x_2188_);
v___x_2190_ = lean_uint32_shift_right(v___y_2181_, v___y_2176_);
v___x_2191_ = lean_uint32_to_uint8(v___x_2190_);
v___x_2192_ = lean_byte_array_push(v___x_2189_, v___x_2191_);
v___x_2193_ = lean_unsigned_to_nat(4294967295u);
v___x_2194_ = lean_nat_dec_lt(v_character_2179_, v___x_2193_);
lean_dec(v___x_2193_);
if (v___x_2194_ == 0)
{
uint32_t v___x_2195_; 
lean_dec(v_character_2179_);
v___x_2195_ = 4294967295;
v___y_2149_ = v___y_2174_;
v___y_2150_ = v___x_2192_;
v___y_2151_ = v___y_2175_;
v___y_2152_ = v___y_2176_;
v___y_2153_ = v___y_2178_;
v___y_2154_ = v___y_2180_;
v___y_2155_ = v___x_2195_;
goto v___jp_2148_;
}
else
{
uint32_t v___x_2196_; 
v___x_2196_ = lean_uint32_of_nat(v_character_2179_);
lean_dec(v_character_2179_);
v___y_2149_ = v___y_2174_;
v___y_2150_ = v___x_2192_;
v___y_2151_ = v___y_2175_;
v___y_2152_ = v___y_2176_;
v___y_2153_ = v___y_2178_;
v___y_2154_ = v___y_2180_;
v___y_2155_ = v___x_2196_;
goto v___jp_2148_;
}
}
v___jp_2197_:
{
lean_object* v___x_2204_; lean_object* v_start_2205_; lean_object* v_end_2206_; lean_object* v_line_2207_; lean_object* v_character_2208_; uint8_t v___x_2209_; uint32_t v___x_2210_; uint32_t v___x_2211_; lean_object* v___x_2212_; uint8_t v___x_2213_; lean_object* v___x_2214_; uint8_t v___x_2215_; lean_object* v___x_2216_; uint32_t v___x_2217_; uint8_t v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; uint8_t v___x_2221_; 
v___x_2204_ = l_Lean_Lsp_DeclInfo_selectionRange(v_snd_2086_);
lean_dec(v_snd_2086_);
v_start_2205_ = lean_ctor_get(v___x_2204_, 0);
lean_inc_ref(v_start_2205_);
v_end_2206_ = lean_ctor_get(v___x_2204_, 1);
lean_inc_ref(v_end_2206_);
lean_dec_ref(v___x_2204_);
v_line_2207_ = lean_ctor_get(v_start_2205_, 0);
lean_inc(v_line_2207_);
v_character_2208_ = lean_ctor_get(v_start_2205_, 1);
lean_inc(v_character_2208_);
lean_dec_ref(v_start_2205_);
v___x_2209_ = lean_uint32_to_uint8(v___y_2203_);
v___x_2210_ = lean_uint32_shift_right(v___y_2203_, v___y_2201_);
v___x_2211_ = lean_uint32_shift_right(v___y_2203_, v___y_2198_);
v___x_2212_ = lean_byte_array_push(v___y_2202_, v___x_2209_);
v___x_2213_ = lean_uint32_to_uint8(v___x_2210_);
v___x_2214_ = lean_byte_array_push(v___x_2212_, v___x_2213_);
v___x_2215_ = lean_uint32_to_uint8(v___x_2211_);
v___x_2216_ = lean_byte_array_push(v___x_2214_, v___x_2215_);
v___x_2217_ = lean_uint32_shift_right(v___y_2203_, v___y_2200_);
v___x_2218_ = lean_uint32_to_uint8(v___x_2217_);
v___x_2219_ = lean_byte_array_push(v___x_2216_, v___x_2218_);
v___x_2220_ = lean_unsigned_to_nat(4294967295u);
v___x_2221_ = lean_nat_dec_lt(v_line_2207_, v___x_2220_);
lean_dec(v___x_2220_);
if (v___x_2221_ == 0)
{
uint32_t v___x_2222_; 
lean_dec(v_line_2207_);
v___x_2222_ = 4294967295;
v___y_2174_ = v___y_2198_;
v___y_2175_ = v___y_2199_;
v___y_2176_ = v___y_2200_;
v___y_2177_ = v___x_2219_;
v___y_2178_ = v___y_2201_;
v_character_2179_ = v_character_2208_;
v___y_2180_ = v_end_2206_;
v___y_2181_ = v___x_2222_;
goto v___jp_2173_;
}
else
{
uint32_t v___x_2223_; 
v___x_2223_ = lean_uint32_of_nat(v_line_2207_);
lean_dec(v_line_2207_);
v___y_2174_ = v___y_2198_;
v___y_2175_ = v___y_2199_;
v___y_2176_ = v___y_2200_;
v___y_2177_ = v___x_2219_;
v___y_2178_ = v___y_2201_;
v_character_2179_ = v_character_2208_;
v___y_2180_ = v_end_2206_;
v___y_2181_ = v___x_2223_;
goto v___jp_2173_;
}
}
v___jp_2224_:
{
uint8_t v___x_2232_; uint32_t v___x_2233_; uint32_t v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; lean_object* v___x_2237_; uint8_t v___x_2238_; lean_object* v___x_2239_; uint32_t v___x_2240_; uint8_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; uint8_t v___x_2244_; 
v___x_2232_ = lean_uint32_to_uint8(v___y_2231_);
v___x_2233_ = lean_uint32_shift_right(v___y_2231_, v___y_2230_);
v___x_2234_ = lean_uint32_shift_right(v___y_2231_, v___y_2226_);
v___x_2235_ = lean_byte_array_push(v___y_2225_, v___x_2232_);
v___x_2236_ = lean_uint32_to_uint8(v___x_2233_);
v___x_2237_ = lean_byte_array_push(v___x_2235_, v___x_2236_);
v___x_2238_ = lean_uint32_to_uint8(v___x_2234_);
v___x_2239_ = lean_byte_array_push(v___x_2237_, v___x_2238_);
v___x_2240_ = lean_uint32_shift_right(v___y_2231_, v___y_2229_);
v___x_2241_ = lean_uint32_to_uint8(v___x_2240_);
v___x_2242_ = lean_byte_array_push(v___x_2239_, v___x_2241_);
v___x_2243_ = lean_unsigned_to_nat(4294967295u);
v___x_2244_ = lean_nat_dec_lt(v_character_2227_, v___x_2243_);
lean_dec(v___x_2243_);
if (v___x_2244_ == 0)
{
uint32_t v___x_2245_; 
lean_dec(v_character_2227_);
v___x_2245_ = 4294967295;
v___y_2198_ = v___y_2226_;
v___y_2199_ = v___y_2228_;
v___y_2200_ = v___y_2229_;
v___y_2201_ = v___y_2230_;
v___y_2202_ = v___x_2242_;
v___y_2203_ = v___x_2245_;
goto v___jp_2197_;
}
else
{
uint32_t v___x_2246_; 
v___x_2246_ = lean_uint32_of_nat(v_character_2227_);
lean_dec(v_character_2227_);
v___y_2198_ = v___y_2226_;
v___y_2199_ = v___y_2228_;
v___y_2200_ = v___y_2229_;
v___y_2201_ = v___y_2230_;
v___y_2202_ = v___x_2242_;
v___y_2203_ = v___x_2246_;
goto v___jp_2197_;
}
}
v___jp_2247_:
{
lean_object* v_line_2255_; lean_object* v_character_2256_; uint8_t v___x_2257_; uint32_t v___x_2258_; uint32_t v___x_2259_; lean_object* v___x_2260_; uint8_t v___x_2261_; lean_object* v___x_2262_; uint8_t v___x_2263_; lean_object* v___x_2264_; uint32_t v___x_2265_; uint8_t v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v_line_2255_ = lean_ctor_get(v___y_2250_, 0);
lean_inc(v_line_2255_);
v_character_2256_ = lean_ctor_get(v___y_2250_, 1);
lean_inc(v_character_2256_);
lean_dec_ref(v___y_2250_);
v___x_2257_ = lean_uint32_to_uint8(v___y_2254_);
v___x_2258_ = lean_uint32_shift_right(v___y_2254_, v___y_2252_);
v___x_2259_ = lean_uint32_shift_right(v___y_2254_, v___y_2248_);
v___x_2260_ = lean_byte_array_push(v___y_2253_, v___x_2257_);
v___x_2261_ = lean_uint32_to_uint8(v___x_2258_);
v___x_2262_ = lean_byte_array_push(v___x_2260_, v___x_2261_);
v___x_2263_ = lean_uint32_to_uint8(v___x_2259_);
v___x_2264_ = lean_byte_array_push(v___x_2262_, v___x_2263_);
v___x_2265_ = lean_uint32_shift_right(v___y_2254_, v___y_2251_);
v___x_2266_ = lean_uint32_to_uint8(v___x_2265_);
v___x_2267_ = lean_byte_array_push(v___x_2264_, v___x_2266_);
v___x_2268_ = lean_unsigned_to_nat(4294967295u);
v___x_2269_ = lean_nat_dec_lt(v_line_2255_, v___x_2268_);
lean_dec(v___x_2268_);
if (v___x_2269_ == 0)
{
uint32_t v___x_2270_; 
lean_dec(v_line_2255_);
v___x_2270_ = 4294967295;
v___y_2225_ = v___x_2267_;
v___y_2226_ = v___y_2248_;
v_character_2227_ = v_character_2256_;
v___y_2228_ = v___y_2249_;
v___y_2229_ = v___y_2251_;
v___y_2230_ = v___y_2252_;
v___y_2231_ = v___x_2270_;
goto v___jp_2224_;
}
else
{
uint32_t v___x_2271_; 
v___x_2271_ = lean_uint32_of_nat(v_line_2255_);
lean_dec(v_line_2255_);
v___y_2225_ = v___x_2267_;
v___y_2226_ = v___y_2248_;
v_character_2227_ = v_character_2256_;
v___y_2228_ = v___y_2249_;
v___y_2229_ = v___y_2251_;
v___y_2230_ = v___y_2252_;
v___y_2231_ = v___x_2271_;
goto v___jp_2224_;
}
}
v___jp_2272_:
{
uint8_t v___x_2281_; uint32_t v___x_2282_; uint32_t v___x_2283_; lean_object* v___x_2284_; uint8_t v___x_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; lean_object* v___x_2288_; uint32_t v___x_2289_; uint8_t v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; 
v___x_2281_ = lean_uint32_to_uint8(v___y_2280_);
v___x_2282_ = lean_uint32_shift_right(v___y_2280_, v___y_2279_);
v___x_2283_ = lean_uint32_shift_right(v___y_2280_, v___y_2274_);
v___x_2284_ = lean_byte_array_push(v___y_2273_, v___x_2281_);
v___x_2285_ = lean_uint32_to_uint8(v___x_2282_);
v___x_2286_ = lean_byte_array_push(v___x_2284_, v___x_2285_);
v___x_2287_ = lean_uint32_to_uint8(v___x_2283_);
v___x_2288_ = lean_byte_array_push(v___x_2286_, v___x_2287_);
v___x_2289_ = lean_uint32_shift_right(v___y_2280_, v___y_2278_);
v___x_2290_ = lean_uint32_to_uint8(v___x_2289_);
v___x_2291_ = lean_byte_array_push(v___x_2288_, v___x_2290_);
v___x_2292_ = lean_unsigned_to_nat(4294967295u);
v___x_2293_ = lean_nat_dec_lt(v_character_2277_, v___x_2292_);
lean_dec(v___x_2292_);
if (v___x_2293_ == 0)
{
uint32_t v___x_2294_; 
lean_dec(v_character_2277_);
v___x_2294_ = 4294967295;
v___y_2248_ = v___y_2274_;
v___y_2249_ = v___y_2276_;
v___y_2250_ = v___y_2275_;
v___y_2251_ = v___y_2278_;
v___y_2252_ = v___y_2279_;
v___y_2253_ = v___x_2291_;
v___y_2254_ = v___x_2294_;
goto v___jp_2247_;
}
else
{
uint32_t v___x_2295_; 
v___x_2295_ = lean_uint32_of_nat(v_character_2277_);
lean_dec(v_character_2277_);
v___y_2248_ = v___y_2274_;
v___y_2249_ = v___y_2276_;
v___y_2250_ = v___y_2275_;
v___y_2251_ = v___y_2278_;
v___y_2252_ = v___y_2279_;
v___y_2253_ = v___x_2291_;
v___y_2254_ = v___x_2295_;
goto v___jp_2247_;
}
}
v___jp_2296_:
{
lean_object* v___x_2299_; lean_object* v_start_2300_; lean_object* v_end_2301_; lean_object* v_line_2302_; lean_object* v_character_2303_; uint8_t v___x_2304_; uint32_t v___x_2305_; uint32_t v___x_2306_; uint32_t v___x_2307_; uint32_t v___x_2308_; lean_object* v___x_2309_; uint8_t v___x_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; lean_object* v___x_2313_; uint32_t v___x_2314_; uint32_t v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; uint8_t v___x_2319_; 
v___x_2299_ = l_Lean_Lsp_DeclInfo_range(v_snd_2086_);
v_start_2300_ = lean_ctor_get(v___x_2299_, 0);
lean_inc_ref(v_start_2300_);
v_end_2301_ = lean_ctor_get(v___x_2299_, 1);
lean_inc_ref(v_end_2301_);
lean_dec_ref(v___x_2299_);
v_line_2302_ = lean_ctor_get(v_start_2300_, 0);
lean_inc(v_line_2302_);
v_character_2303_ = lean_ctor_get(v_start_2300_, 1);
lean_inc(v_character_2303_);
lean_dec_ref(v_start_2300_);
v___x_2304_ = lean_uint32_to_uint8(v_index_2297_);
v___x_2305_ = 8;
v___x_2306_ = lean_uint32_shift_right(v_index_2297_, v___x_2305_);
v___x_2307_ = 16;
v___x_2308_ = lean_uint32_shift_right(v_index_2297_, v___x_2307_);
v___x_2309_ = lean_byte_array_push(v_fst_2091_, v___x_2304_);
v___x_2310_ = lean_uint32_to_uint8(v___x_2306_);
v___x_2311_ = lean_byte_array_push(v___x_2309_, v___x_2310_);
v___x_2312_ = lean_uint32_to_uint8(v___x_2308_);
v___x_2313_ = lean_byte_array_push(v___x_2311_, v___x_2312_);
v___x_2314_ = 24;
v___x_2315_ = lean_uint32_shift_right(v_index_2297_, v___x_2314_);
v___x_2316_ = lean_uint32_to_uint8(v___x_2315_);
v___x_2317_ = lean_byte_array_push(v___x_2313_, v___x_2316_);
v___x_2318_ = lean_unsigned_to_nat(4294967295u);
v___x_2319_ = lean_nat_dec_lt(v_line_2302_, v___x_2318_);
lean_dec(v___x_2318_);
if (v___x_2319_ == 0)
{
uint32_t v___x_2320_; 
lean_dec(v_line_2302_);
v___x_2320_ = 4294967295;
v___y_2273_ = v___x_2317_;
v___y_2274_ = v___x_2307_;
v___y_2275_ = v_end_2301_;
v___y_2276_ = v_encoder_2298_;
v_character_2277_ = v_character_2303_;
v___y_2278_ = v___x_2314_;
v___y_2279_ = v___x_2305_;
v___y_2280_ = v___x_2320_;
goto v___jp_2272_;
}
else
{
uint32_t v___x_2321_; 
v___x_2321_ = lean_uint32_of_nat(v_line_2302_);
lean_dec(v_line_2302_);
v___y_2273_ = v___x_2317_;
v___y_2274_ = v___x_2307_;
v___y_2275_ = v_end_2301_;
v___y_2276_ = v_encoder_2298_;
v_character_2277_ = v_character_2303_;
v___y_2278_ = v___x_2314_;
v___y_2279_ = v___x_2305_;
v___y_2280_ = v___x_2321_;
goto v___jp_2272_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2(lean_object* v_as_2344_, size_t v_sz_2345_, size_t v_i_2346_, lean_object* v_b_2347_){
_start:
{
uint8_t v___x_2348_; 
v___x_2348_ = lean_usize_dec_lt(v_i_2346_, v_sz_2345_);
if (v___x_2348_ == 0)
{
return v_b_2347_;
}
else
{
lean_object* v_fst_2349_; lean_object* v_snd_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2434_; 
v_fst_2349_ = lean_ctor_get(v_b_2347_, 0);
v_snd_2350_ = lean_ctor_get(v_b_2347_, 1);
v_isSharedCheck_2434_ = !lean_is_exclusive(v_b_2347_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2352_ = v_b_2347_;
v_isShared_2353_ = v_isSharedCheck_2434_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_snd_2350_);
lean_inc(v_fst_2349_);
lean_dec(v_b_2347_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2434_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
uint32_t v___y_2355_; uint32_t v___y_2356_; lean_object* v___y_2357_; uint32_t v___y_2358_; lean_object* v_a_2391_; lean_object* v_module_2392_; uint8_t v_isPrivate_2393_; uint8_t v_isAll_2394_; uint8_t v_isMeta_2395_; uint32_t v___y_2397_; uint32_t v___y_2398_; lean_object* v___y_2399_; uint32_t v___y_2400_; uint32_t v___y_2405_; lean_object* v___y_2406_; uint32_t v___y_2407_; uint32_t v_index_2411_; lean_object* v_encoder_2412_; lean_object* v_strings_2415_; lean_object* v_table_2416_; lean_object* v___x_2417_; 
v_a_2391_ = lean_array_uget_borrowed(v_as_2344_, v_i_2346_);
v_module_2392_ = lean_ctor_get(v_a_2391_, 0);
v_isPrivate_2393_ = lean_ctor_get_uint8(v_a_2391_, sizeof(void*)*1);
v_isAll_2394_ = lean_ctor_get_uint8(v_a_2391_, sizeof(void*)*1 + 1);
v_isMeta_2395_ = lean_ctor_get_uint8(v_a_2391_, sizeof(void*)*1 + 2);
v_strings_2415_ = lean_ctor_get(v_fst_2349_, 0);
v_table_2416_ = lean_ctor_get(v_fst_2349_, 1);
v___x_2417_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_strings_2415_, v_module_2392_);
if (lean_obj_tag(v___x_2417_) == 0)
{
lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2429_; 
lean_inc_ref(v_table_2416_);
lean_inc_ref(v_strings_2415_);
v_isSharedCheck_2429_ = !lean_is_exclusive(v_fst_2349_);
if (v_isSharedCheck_2429_ == 0)
{
lean_object* v_unused_2430_; lean_object* v_unused_2431_; 
v_unused_2430_ = lean_ctor_get(v_fst_2349_, 1);
lean_dec(v_unused_2430_);
v_unused_2431_ = lean_ctor_get(v_fst_2349_, 0);
lean_dec(v_unused_2431_);
v___x_2419_ = v_fst_2349_;
v_isShared_2420_ = v_isSharedCheck_2429_;
goto v_resetjp_2418_;
}
else
{
lean_dec(v_fst_2349_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2429_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v___x_2421_; uint32_t v_index_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2427_; 
v___x_2421_ = lean_array_get_size(v_table_2416_);
v_index_2422_ = lean_uint32_of_nat(v___x_2421_);
v___x_2423_ = lean_box_uint32(v_index_2422_);
lean_inc_ref_n(v_module_2392_, 2);
v___x_2424_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_strings_2415_, v_module_2392_, v___x_2423_);
v___x_2425_ = lean_array_push(v_table_2416_, v_module_2392_);
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 1, v___x_2425_);
lean_ctor_set(v___x_2419_, 0, v___x_2424_);
v___x_2427_ = v___x_2419_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v___x_2424_);
lean_ctor_set(v_reuseFailAlloc_2428_, 1, v___x_2425_);
v___x_2427_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
v_index_2411_ = v_index_2422_;
v_encoder_2412_ = v___x_2427_;
goto v___jp_2410_;
}
}
}
else
{
lean_object* v_val_2432_; uint32_t v___x_2433_; 
v_val_2432_ = lean_ctor_get(v___x_2417_, 0);
lean_inc(v_val_2432_);
lean_dec_ref_known(v___x_2417_, 1);
v___x_2433_ = lean_unbox_uint32(v_val_2432_);
lean_dec(v_val_2432_);
v_index_2411_ = v___x_2433_;
v_encoder_2412_ = v_fst_2349_;
goto v___jp_2410_;
}
v___jp_2354_:
{
uint32_t v___x_2359_; uint8_t v___x_2360_; lean_object* v___x_2361_; uint32_t v___x_2362_; uint32_t v___x_2363_; uint8_t v___x_2364_; lean_object* v___x_2365_; uint32_t v___x_2366_; uint32_t v___x_2367_; uint8_t v___x_2368_; lean_object* v___x_2369_; uint32_t v___x_2370_; uint32_t v___x_2371_; uint8_t v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; lean_object* v___x_2375_; uint32_t v___x_2376_; uint8_t v___x_2377_; lean_object* v___x_2378_; uint32_t v___x_2379_; uint8_t v___x_2380_; lean_object* v___x_2381_; uint32_t v___x_2382_; uint8_t v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2386_; 
v___x_2359_ = lean_uint32_lor(v___y_2355_, v___y_2358_);
v___x_2360_ = lean_uint32_to_uint8(v___y_2356_);
v___x_2361_ = lean_byte_array_push(v_snd_2350_, v___x_2360_);
v___x_2362_ = 8;
v___x_2363_ = lean_uint32_shift_right(v___y_2356_, v___x_2362_);
v___x_2364_ = lean_uint32_to_uint8(v___x_2363_);
v___x_2365_ = lean_byte_array_push(v___x_2361_, v___x_2364_);
v___x_2366_ = 16;
v___x_2367_ = lean_uint32_shift_right(v___y_2356_, v___x_2366_);
v___x_2368_ = lean_uint32_to_uint8(v___x_2367_);
v___x_2369_ = lean_byte_array_push(v___x_2365_, v___x_2368_);
v___x_2370_ = 24;
v___x_2371_ = lean_uint32_shift_right(v___y_2356_, v___x_2370_);
v___x_2372_ = lean_uint32_to_uint8(v___x_2371_);
v___x_2373_ = lean_byte_array_push(v___x_2369_, v___x_2372_);
v___x_2374_ = lean_uint32_to_uint8(v___x_2359_);
v___x_2375_ = lean_byte_array_push(v___x_2373_, v___x_2374_);
v___x_2376_ = lean_uint32_shift_right(v___x_2359_, v___x_2362_);
v___x_2377_ = lean_uint32_to_uint8(v___x_2376_);
v___x_2378_ = lean_byte_array_push(v___x_2375_, v___x_2377_);
v___x_2379_ = lean_uint32_shift_right(v___x_2359_, v___x_2366_);
v___x_2380_ = lean_uint32_to_uint8(v___x_2379_);
v___x_2381_ = lean_byte_array_push(v___x_2378_, v___x_2380_);
v___x_2382_ = lean_uint32_shift_right(v___x_2359_, v___x_2370_);
v___x_2383_ = lean_uint32_to_uint8(v___x_2382_);
v___x_2384_ = lean_byte_array_push(v___x_2381_, v___x_2383_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 1, v___x_2384_);
lean_ctor_set(v___x_2352_, 0, v___y_2357_);
v___x_2386_ = v___x_2352_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___y_2357_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v___x_2384_);
v___x_2386_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
size_t v___x_2387_; size_t v___x_2388_; 
v___x_2387_ = ((size_t)1ULL);
v___x_2388_ = lean_usize_add(v_i_2346_, v___x_2387_);
v_i_2346_ = v___x_2388_;
v_b_2347_ = v___x_2386_;
goto _start;
}
}
v___jp_2396_:
{
uint32_t v___x_2401_; 
v___x_2401_ = lean_uint32_lor(v___y_2397_, v___y_2400_);
if (v_isMeta_2395_ == 0)
{
uint32_t v___x_2402_; 
v___x_2402_ = 0;
v___y_2355_ = v___x_2401_;
v___y_2356_ = v___y_2398_;
v___y_2357_ = v___y_2399_;
v___y_2358_ = v___x_2402_;
goto v___jp_2354_;
}
else
{
uint32_t v___x_2403_; 
v___x_2403_ = 4;
v___y_2355_ = v___x_2401_;
v___y_2356_ = v___y_2398_;
v___y_2357_ = v___y_2399_;
v___y_2358_ = v___x_2403_;
goto v___jp_2354_;
}
}
v___jp_2404_:
{
if (v_isAll_2394_ == 0)
{
uint32_t v___x_2408_; 
v___x_2408_ = 0;
v___y_2397_ = v___y_2407_;
v___y_2398_ = v___y_2405_;
v___y_2399_ = v___y_2406_;
v___y_2400_ = v___x_2408_;
goto v___jp_2396_;
}
else
{
uint32_t v___x_2409_; 
v___x_2409_ = 2;
v___y_2397_ = v___y_2407_;
v___y_2398_ = v___y_2405_;
v___y_2399_ = v___y_2406_;
v___y_2400_ = v___x_2409_;
goto v___jp_2396_;
}
}
v___jp_2410_:
{
if (v_isPrivate_2393_ == 0)
{
uint32_t v___x_2413_; 
v___x_2413_ = 0;
v___y_2405_ = v_index_2411_;
v___y_2406_ = v_encoder_2412_;
v___y_2407_ = v___x_2413_;
goto v___jp_2404_;
}
else
{
uint32_t v___x_2414_; 
v___x_2414_ = 1;
v___y_2405_ = v_index_2411_;
v___y_2406_ = v_encoder_2412_;
v___y_2407_ = v___x_2414_;
goto v___jp_2404_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2___boxed(lean_object* v_as_2435_, lean_object* v_sz_2436_, lean_object* v_i_2437_, lean_object* v_b_2438_){
_start:
{
size_t v_sz_boxed_2439_; size_t v_i_boxed_2440_; lean_object* v_res_2441_; 
v_sz_boxed_2439_ = lean_unbox_usize(v_sz_2436_);
lean_dec(v_sz_2436_);
v_i_boxed_2440_ = lean_unbox_usize(v_i_2437_);
lean_dec(v_i_2437_);
v_res_2441_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2(v_as_2435_, v_sz_boxed_2439_, v_i_boxed_2440_, v_b_2438_);
lean_dec_ref(v_as_2435_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(uint32_t v___x_2442_, lean_object* v_as_2443_, size_t v_sz_2444_, size_t v_i_2445_, lean_object* v_b_2446_){
_start:
{
uint8_t v___x_2447_; 
v___x_2447_ = lean_usize_dec_lt(v_i_2445_, v_sz_2444_);
if (v___x_2447_ == 0)
{
return v_b_2446_;
}
else
{
lean_object* v_a_2448_; lean_object* v_snd_2449_; lean_object* v_fst_2450_; lean_object* v_snd_2451_; lean_object* v_fst_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2650_; 
v_a_2448_ = lean_array_uget_borrowed(v_as_2443_, v_i_2445_);
v_snd_2449_ = lean_ctor_get(v_b_2446_, 1);
lean_inc(v_snd_2449_);
v_fst_2450_ = lean_ctor_get(v_a_2448_, 0);
v_snd_2451_ = lean_ctor_get(v_a_2448_, 1);
v_fst_2452_ = lean_ctor_get(v_b_2446_, 0);
v_isSharedCheck_2650_ = !lean_is_exclusive(v_b_2446_);
if (v_isSharedCheck_2650_ == 0)
{
lean_object* v_unused_2651_; 
v_unused_2651_ = lean_ctor_get(v_b_2446_, 1);
lean_dec(v_unused_2651_);
v___x_2454_ = v_b_2446_;
v_isShared_2455_ = v_isSharedCheck_2650_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_fst_2452_);
lean_dec(v_b_2446_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2650_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v_fst_2456_; lean_object* v_snd_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2649_; 
v_fst_2456_ = lean_ctor_get(v_snd_2449_, 0);
v_snd_2457_ = lean_ctor_get(v_snd_2449_, 1);
v_isSharedCheck_2649_ = !lean_is_exclusive(v_snd_2449_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2459_ = v_snd_2449_;
v_isShared_2460_ = v_isSharedCheck_2649_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_snd_2457_);
lean_inc(v_fst_2456_);
lean_dec(v_snd_2449_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2649_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___y_2462_; uint32_t v___y_2463_; uint32_t v___y_2464_; uint32_t v___y_2465_; uint32_t v___y_2466_; lean_object* v___y_2467_; uint32_t v___y_2468_; uint32_t v___y_2505_; uint32_t v___y_2506_; uint32_t v___y_2507_; lean_object* v___y_2508_; uint32_t v___y_2509_; lean_object* v___y_2510_; lean_object* v___y_2511_; uint32_t v___y_2512_; uint32_t v___y_2530_; lean_object* v___y_2531_; uint32_t v___y_2532_; uint32_t v___y_2533_; uint32_t v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2536_; uint32_t v___y_2537_; uint32_t v___y_2555_; uint32_t v___y_2556_; uint32_t v___y_2557_; uint32_t v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; uint32_t v___y_2563_; uint32_t v___y_2581_; lean_object* v___y_2582_; uint32_t v___y_2583_; uint32_t v___y_2584_; uint32_t v___y_2585_; lean_object* v___y_2586_; uint32_t v___y_2587_; uint32_t v___x_2607_; lean_object* v_enc_2609_; uint32_t v_parent_2610_; lean_object* v___x_2627_; 
v___x_2607_ = 0;
v___x_2627_ = l_Lean_Lsp_RefInfo_Location_parentDecl_x3f(v_fst_2450_);
if (lean_obj_tag(v___x_2627_) == 1)
{
lean_object* v_val_2628_; lean_object* v_strings_2629_; lean_object* v_table_2630_; lean_object* v___x_2631_; 
v_val_2628_ = lean_ctor_get(v___x_2627_, 0);
lean_inc(v_val_2628_);
lean_dec_ref_known(v___x_2627_, 1);
v_strings_2629_ = lean_ctor_get(v_fst_2452_, 0);
v_table_2630_ = lean_ctor_get(v_fst_2452_, 1);
v___x_2631_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_strings_2629_, v_val_2628_);
if (lean_obj_tag(v___x_2631_) == 0)
{
lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2643_; 
lean_inc_ref(v_table_2630_);
lean_inc_ref(v_strings_2629_);
v_isSharedCheck_2643_ = !lean_is_exclusive(v_fst_2452_);
if (v_isSharedCheck_2643_ == 0)
{
lean_object* v_unused_2644_; lean_object* v_unused_2645_; 
v_unused_2644_ = lean_ctor_get(v_fst_2452_, 1);
lean_dec(v_unused_2644_);
v_unused_2645_ = lean_ctor_get(v_fst_2452_, 0);
lean_dec(v_unused_2645_);
v___x_2633_ = v_fst_2452_;
v_isShared_2634_ = v_isSharedCheck_2643_;
goto v_resetjp_2632_;
}
else
{
lean_dec(v_fst_2452_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2643_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2635_; uint32_t v_index_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2641_; 
v___x_2635_ = lean_array_get_size(v_table_2630_);
v_index_2636_ = lean_uint32_of_nat(v___x_2635_);
v___x_2637_ = lean_box_uint32(v_index_2636_);
lean_inc(v_val_2628_);
v___x_2638_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_strings_2629_, v_val_2628_, v___x_2637_);
v___x_2639_ = lean_array_push(v_table_2630_, v_val_2628_);
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 1, v___x_2639_);
lean_ctor_set(v___x_2633_, 0, v___x_2638_);
v___x_2641_ = v___x_2633_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v___x_2638_);
lean_ctor_set(v_reuseFailAlloc_2642_, 1, v___x_2639_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
v_enc_2609_ = v___x_2641_;
v_parent_2610_ = v_index_2636_;
goto v___jp_2608_;
}
}
}
else
{
lean_object* v_val_2646_; uint32_t v___x_2647_; 
lean_dec(v_val_2628_);
v_val_2646_ = lean_ctor_get(v___x_2631_, 0);
lean_inc(v_val_2646_);
lean_dec_ref_known(v___x_2631_, 1);
v___x_2647_ = lean_unbox_uint32(v_val_2646_);
lean_dec(v_val_2646_);
v_enc_2609_ = v_fst_2452_;
v_parent_2610_ = v___x_2647_;
goto v___jp_2608_;
}
}
else
{
uint32_t v___x_2648_; 
lean_dec(v___x_2627_);
v___x_2648_ = 4294967295;
v_enc_2609_ = v_fst_2452_;
v_parent_2610_ = v___x_2648_;
goto v___jp_2608_;
}
v___jp_2461_:
{
uint8_t v___x_2469_; lean_object* v___x_2470_; uint32_t v___x_2471_; uint8_t v___x_2472_; lean_object* v___x_2473_; uint32_t v___x_2474_; uint8_t v___x_2475_; lean_object* v___x_2476_; uint32_t v___x_2477_; uint8_t v___x_2478_; lean_object* v___x_2479_; uint8_t v___x_2480_; lean_object* v___x_2481_; uint32_t v___x_2482_; uint8_t v___x_2483_; lean_object* v___x_2484_; uint32_t v___x_2485_; uint8_t v___x_2486_; lean_object* v___x_2487_; uint32_t v___x_2488_; uint8_t v___x_2489_; lean_object* v___x_2490_; uint32_t v___x_2491_; uint32_t v___x_2492_; uint32_t v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2496_; 
v___x_2469_ = lean_uint32_to_uint8(v___y_2468_);
v___x_2470_ = lean_byte_array_push(v___y_2462_, v___x_2469_);
v___x_2471_ = lean_uint32_shift_right(v___y_2468_, v___y_2466_);
v___x_2472_ = lean_uint32_to_uint8(v___x_2471_);
v___x_2473_ = lean_byte_array_push(v___x_2470_, v___x_2472_);
v___x_2474_ = lean_uint32_shift_right(v___y_2468_, v___y_2464_);
v___x_2475_ = lean_uint32_to_uint8(v___x_2474_);
v___x_2476_ = lean_byte_array_push(v___x_2473_, v___x_2475_);
v___x_2477_ = lean_uint32_shift_right(v___y_2468_, v___y_2463_);
v___x_2478_ = lean_uint32_to_uint8(v___x_2477_);
v___x_2479_ = lean_byte_array_push(v___x_2476_, v___x_2478_);
v___x_2480_ = lean_uint32_to_uint8(v___y_2465_);
v___x_2481_ = lean_byte_array_push(v___x_2479_, v___x_2480_);
v___x_2482_ = lean_uint32_shift_right(v___y_2465_, v___y_2466_);
v___x_2483_ = lean_uint32_to_uint8(v___x_2482_);
v___x_2484_ = lean_byte_array_push(v___x_2481_, v___x_2483_);
v___x_2485_ = lean_uint32_shift_right(v___y_2465_, v___y_2464_);
v___x_2486_ = lean_uint32_to_uint8(v___x_2485_);
v___x_2487_ = lean_byte_array_push(v___x_2484_, v___x_2486_);
v___x_2488_ = lean_uint32_shift_right(v___y_2465_, v___y_2463_);
v___x_2489_ = lean_uint32_to_uint8(v___x_2488_);
v___x_2490_ = lean_byte_array_push(v___x_2487_, v___x_2489_);
v___x_2491_ = 1;
v___x_2492_ = lean_unbox_uint32(v_snd_2457_);
lean_dec(v_snd_2457_);
v___x_2493_ = lean_uint32_add(v___x_2492_, v___x_2491_);
v___x_2494_ = lean_box_uint32(v___x_2493_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2494_);
lean_ctor_set(v___x_2459_, 0, v___x_2490_);
v___x_2496_ = v___x_2459_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v___x_2490_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v___x_2494_);
v___x_2496_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
lean_object* v___x_2498_; 
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 1, v___x_2496_);
lean_ctor_set(v___x_2454_, 0, v___y_2467_);
v___x_2498_ = v___x_2454_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___y_2467_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
size_t v___x_2499_; size_t v___x_2500_; 
v___x_2499_ = ((size_t)1ULL);
v___x_2500_ = lean_usize_add(v_i_2445_, v___x_2499_);
v_i_2445_ = v___x_2500_;
v_b_2446_ = v___x_2498_;
goto _start;
}
}
}
v___jp_2504_:
{
uint8_t v___x_2513_; uint32_t v___x_2514_; lean_object* v_character_2515_; uint32_t v___x_2516_; lean_object* v___x_2517_; uint8_t v___x_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; lean_object* v___x_2521_; uint32_t v___x_2522_; uint8_t v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; uint8_t v___x_2526_; 
v___x_2513_ = lean_uint32_to_uint8(v___y_2512_);
v___x_2514_ = lean_uint32_shift_right(v___y_2512_, v___y_2509_);
v_character_2515_ = lean_ctor_get(v___y_2511_, 1);
lean_inc(v_character_2515_);
lean_dec_ref(v___y_2511_);
v___x_2516_ = lean_uint32_shift_right(v___y_2512_, v___y_2506_);
v___x_2517_ = lean_byte_array_push(v___y_2508_, v___x_2513_);
v___x_2518_ = lean_uint32_to_uint8(v___x_2514_);
v___x_2519_ = lean_byte_array_push(v___x_2517_, v___x_2518_);
v___x_2520_ = lean_uint32_to_uint8(v___x_2516_);
v___x_2521_ = lean_byte_array_push(v___x_2519_, v___x_2520_);
v___x_2522_ = lean_uint32_shift_right(v___y_2512_, v___y_2505_);
v___x_2523_ = lean_uint32_to_uint8(v___x_2522_);
v___x_2524_ = lean_byte_array_push(v___x_2521_, v___x_2523_);
v___x_2525_ = lean_unsigned_to_nat(4294967295u);
v___x_2526_ = lean_nat_dec_lt(v_character_2515_, v___x_2525_);
lean_dec(v___x_2525_);
if (v___x_2526_ == 0)
{
uint32_t v___x_2527_; 
lean_dec(v_character_2515_);
v___x_2527_ = 4294967295;
v___y_2462_ = v___x_2524_;
v___y_2463_ = v___y_2505_;
v___y_2464_ = v___y_2506_;
v___y_2465_ = v___y_2507_;
v___y_2466_ = v___y_2509_;
v___y_2467_ = v___y_2510_;
v___y_2468_ = v___x_2527_;
goto v___jp_2461_;
}
else
{
uint32_t v___x_2528_; 
v___x_2528_ = lean_uint32_of_nat(v_character_2515_);
lean_dec(v_character_2515_);
v___y_2462_ = v___x_2524_;
v___y_2463_ = v___y_2505_;
v___y_2464_ = v___y_2506_;
v___y_2465_ = v___y_2507_;
v___y_2466_ = v___y_2509_;
v___y_2467_ = v___y_2510_;
v___y_2468_ = v___x_2528_;
goto v___jp_2461_;
}
}
v___jp_2529_:
{
uint8_t v___x_2538_; uint32_t v___x_2539_; lean_object* v_line_2540_; uint32_t v___x_2541_; lean_object* v___x_2542_; uint8_t v___x_2543_; lean_object* v___x_2544_; uint8_t v___x_2545_; lean_object* v___x_2546_; uint32_t v___x_2547_; uint8_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; uint8_t v___x_2551_; 
v___x_2538_ = lean_uint32_to_uint8(v___y_2537_);
v___x_2539_ = lean_uint32_shift_right(v___y_2537_, v___y_2534_);
v_line_2540_ = lean_ctor_get(v___y_2536_, 0);
v___x_2541_ = lean_uint32_shift_right(v___y_2537_, v___y_2532_);
v___x_2542_ = lean_byte_array_push(v___y_2531_, v___x_2538_);
v___x_2543_ = lean_uint32_to_uint8(v___x_2539_);
v___x_2544_ = lean_byte_array_push(v___x_2542_, v___x_2543_);
v___x_2545_ = lean_uint32_to_uint8(v___x_2541_);
v___x_2546_ = lean_byte_array_push(v___x_2544_, v___x_2545_);
v___x_2547_ = lean_uint32_shift_right(v___y_2537_, v___y_2530_);
v___x_2548_ = lean_uint32_to_uint8(v___x_2547_);
v___x_2549_ = lean_byte_array_push(v___x_2546_, v___x_2548_);
v___x_2550_ = lean_unsigned_to_nat(4294967295u);
v___x_2551_ = lean_nat_dec_lt(v_line_2540_, v___x_2550_);
lean_dec(v___x_2550_);
if (v___x_2551_ == 0)
{
uint32_t v___x_2552_; 
v___x_2552_ = 4294967295;
v___y_2505_ = v___y_2530_;
v___y_2506_ = v___y_2532_;
v___y_2507_ = v___y_2533_;
v___y_2508_ = v___x_2549_;
v___y_2509_ = v___y_2534_;
v___y_2510_ = v___y_2535_;
v___y_2511_ = v___y_2536_;
v___y_2512_ = v___x_2552_;
goto v___jp_2504_;
}
else
{
uint32_t v___x_2553_; 
v___x_2553_ = lean_uint32_of_nat(v_line_2540_);
v___y_2505_ = v___y_2530_;
v___y_2506_ = v___y_2532_;
v___y_2507_ = v___y_2533_;
v___y_2508_ = v___x_2549_;
v___y_2509_ = v___y_2534_;
v___y_2510_ = v___y_2535_;
v___y_2511_ = v___y_2536_;
v___y_2512_ = v___x_2553_;
goto v___jp_2504_;
}
}
v___jp_2554_:
{
uint8_t v___x_2564_; uint32_t v___x_2565_; lean_object* v_character_2566_; uint32_t v___x_2567_; lean_object* v___x_2568_; uint8_t v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; lean_object* v___x_2572_; uint32_t v___x_2573_; uint8_t v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; uint8_t v___x_2577_; 
v___x_2564_ = lean_uint32_to_uint8(v___y_2563_);
v___x_2565_ = lean_uint32_shift_right(v___y_2563_, v___y_2558_);
v_character_2566_ = lean_ctor_get(v___y_2560_, 1);
lean_inc(v_character_2566_);
lean_dec_ref(v___y_2560_);
v___x_2567_ = lean_uint32_shift_right(v___y_2563_, v___y_2556_);
v___x_2568_ = lean_byte_array_push(v___y_2561_, v___x_2564_);
v___x_2569_ = lean_uint32_to_uint8(v___x_2565_);
v___x_2570_ = lean_byte_array_push(v___x_2568_, v___x_2569_);
v___x_2571_ = lean_uint32_to_uint8(v___x_2567_);
v___x_2572_ = lean_byte_array_push(v___x_2570_, v___x_2571_);
v___x_2573_ = lean_uint32_shift_right(v___y_2563_, v___y_2555_);
v___x_2574_ = lean_uint32_to_uint8(v___x_2573_);
v___x_2575_ = lean_byte_array_push(v___x_2572_, v___x_2574_);
v___x_2576_ = lean_unsigned_to_nat(4294967295u);
v___x_2577_ = lean_nat_dec_lt(v_character_2566_, v___x_2576_);
lean_dec(v___x_2576_);
if (v___x_2577_ == 0)
{
uint32_t v___x_2578_; 
lean_dec(v_character_2566_);
v___x_2578_ = 4294967295;
v___y_2530_ = v___y_2555_;
v___y_2531_ = v___x_2575_;
v___y_2532_ = v___y_2556_;
v___y_2533_ = v___y_2557_;
v___y_2534_ = v___y_2558_;
v___y_2535_ = v___y_2559_;
v___y_2536_ = v___y_2562_;
v___y_2537_ = v___x_2578_;
goto v___jp_2529_;
}
else
{
uint32_t v___x_2579_; 
v___x_2579_ = lean_uint32_of_nat(v_character_2566_);
lean_dec(v_character_2566_);
v___y_2530_ = v___y_2555_;
v___y_2531_ = v___x_2575_;
v___y_2532_ = v___y_2556_;
v___y_2533_ = v___y_2557_;
v___y_2534_ = v___y_2558_;
v___y_2535_ = v___y_2559_;
v___y_2536_ = v___y_2562_;
v___y_2537_ = v___x_2579_;
goto v___jp_2529_;
}
}
v___jp_2580_:
{
uint8_t v___x_2588_; uint32_t v___x_2589_; lean_object* v___x_2590_; lean_object* v_start_2591_; lean_object* v_end_2592_; lean_object* v_line_2593_; uint32_t v___x_2594_; lean_object* v___x_2595_; uint8_t v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; lean_object* v___x_2599_; uint32_t v___x_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2588_ = lean_uint32_to_uint8(v___y_2587_);
v___x_2589_ = lean_uint32_shift_right(v___y_2587_, v___y_2585_);
v___x_2590_ = l_Lean_Lsp_RefInfo_Location_range(v_fst_2450_);
v_start_2591_ = lean_ctor_get(v___x_2590_, 0);
lean_inc_ref(v_start_2591_);
v_end_2592_ = lean_ctor_get(v___x_2590_, 1);
lean_inc_ref(v_end_2592_);
lean_dec_ref(v___x_2590_);
v_line_2593_ = lean_ctor_get(v_start_2591_, 0);
v___x_2594_ = lean_uint32_shift_right(v___y_2587_, v___y_2583_);
v___x_2595_ = lean_byte_array_push(v___y_2582_, v___x_2588_);
v___x_2596_ = lean_uint32_to_uint8(v___x_2589_);
v___x_2597_ = lean_byte_array_push(v___x_2595_, v___x_2596_);
v___x_2598_ = lean_uint32_to_uint8(v___x_2594_);
v___x_2599_ = lean_byte_array_push(v___x_2597_, v___x_2598_);
v___x_2600_ = lean_uint32_shift_right(v___y_2587_, v___y_2581_);
v___x_2601_ = lean_uint32_to_uint8(v___x_2600_);
v___x_2602_ = lean_byte_array_push(v___x_2599_, v___x_2601_);
v___x_2603_ = lean_unsigned_to_nat(4294967295u);
v___x_2604_ = lean_nat_dec_lt(v_line_2593_, v___x_2603_);
lean_dec(v___x_2603_);
if (v___x_2604_ == 0)
{
uint32_t v___x_2605_; 
v___x_2605_ = 4294967295;
v___y_2555_ = v___y_2581_;
v___y_2556_ = v___y_2583_;
v___y_2557_ = v___y_2584_;
v___y_2558_ = v___y_2585_;
v___y_2559_ = v___y_2586_;
v___y_2560_ = v_start_2591_;
v___y_2561_ = v___x_2602_;
v___y_2562_ = v_end_2592_;
v___y_2563_ = v___x_2605_;
goto v___jp_2554_;
}
else
{
uint32_t v___x_2606_; 
v___x_2606_ = lean_uint32_of_nat(v_line_2593_);
v___y_2555_ = v___y_2581_;
v___y_2556_ = v___y_2583_;
v___y_2557_ = v___y_2584_;
v___y_2558_ = v___y_2585_;
v___y_2559_ = v___y_2586_;
v___y_2560_ = v_start_2591_;
v___y_2561_ = v___x_2602_;
v___y_2562_ = v_end_2592_;
v___y_2563_ = v___x_2606_;
goto v___jp_2554_;
}
}
v___jp_2608_:
{
uint8_t v___x_2611_; lean_object* v___x_2612_; uint32_t v___x_2613_; uint32_t v___x_2614_; uint8_t v___x_2615_; lean_object* v___x_2616_; uint32_t v___x_2617_; uint32_t v___x_2618_; uint8_t v___x_2619_; lean_object* v___x_2620_; uint32_t v___x_2621_; uint32_t v___x_2622_; uint8_t v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v___x_2611_ = lean_uint32_to_uint8(v___x_2442_);
v___x_2612_ = lean_byte_array_push(v_fst_2456_, v___x_2611_);
v___x_2613_ = 8;
v___x_2614_ = lean_uint32_shift_right(v___x_2442_, v___x_2613_);
v___x_2615_ = lean_uint32_to_uint8(v___x_2614_);
v___x_2616_ = lean_byte_array_push(v___x_2612_, v___x_2615_);
v___x_2617_ = 16;
v___x_2618_ = lean_uint32_shift_right(v___x_2442_, v___x_2617_);
v___x_2619_ = lean_uint32_to_uint8(v___x_2618_);
v___x_2620_ = lean_byte_array_push(v___x_2616_, v___x_2619_);
v___x_2621_ = 24;
v___x_2622_ = lean_uint32_shift_right(v___x_2442_, v___x_2621_);
v___x_2623_ = lean_uint32_to_uint8(v___x_2622_);
v___x_2624_ = lean_byte_array_push(v___x_2620_, v___x_2623_);
v___x_2625_ = lean_unbox(v_snd_2451_);
if (v___x_2625_ == 0)
{
v___y_2581_ = v___x_2621_;
v___y_2582_ = v___x_2624_;
v___y_2583_ = v___x_2617_;
v___y_2584_ = v_parent_2610_;
v___y_2585_ = v___x_2613_;
v___y_2586_ = v_enc_2609_;
v___y_2587_ = v___x_2607_;
goto v___jp_2580_;
}
else
{
uint32_t v___x_2626_; 
v___x_2626_ = 1;
v___y_2581_ = v___x_2621_;
v___y_2582_ = v___x_2624_;
v___y_2583_ = v___x_2617_;
v___y_2584_ = v_parent_2610_;
v___y_2585_ = v___x_2613_;
v___y_2586_ = v_enc_2609_;
v___y_2587_ = v___x_2626_;
goto v___jp_2580_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3___boxed(lean_object* v___x_2652_, lean_object* v_as_2653_, lean_object* v_sz_2654_, lean_object* v_i_2655_, lean_object* v_b_2656_){
_start:
{
uint32_t v___x_11684__boxed_2657_; size_t v_sz_boxed_2658_; size_t v_i_boxed_2659_; lean_object* v_res_2660_; 
v___x_11684__boxed_2657_ = lean_unbox_uint32(v___x_2652_);
lean_dec(v___x_2652_);
v_sz_boxed_2658_ = lean_unbox_usize(v_sz_2654_);
lean_dec(v_sz_2654_);
v_i_boxed_2659_ = lean_unbox_usize(v_i_2655_);
lean_dec(v_i_2655_);
v_res_2660_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(v___x_11684__boxed_2657_, v_as_2653_, v_sz_boxed_2658_, v_i_boxed_2659_, v_b_2656_);
lean_dec_ref(v_as_2653_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4(size_t v_sz_2661_, size_t v_i_2662_, lean_object* v_bs_2663_){
_start:
{
uint8_t v___x_2664_; 
v___x_2664_ = lean_usize_dec_lt(v_i_2662_, v_sz_2661_);
if (v___x_2664_ == 0)
{
return v_bs_2663_;
}
else
{
lean_object* v_v_2665_; lean_object* v___x_2666_; lean_object* v_bs_x27_2667_; uint8_t v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; size_t v___x_2671_; size_t v___x_2672_; lean_object* v___x_2673_; 
v_v_2665_ = lean_array_uget(v_bs_2663_, v_i_2662_);
v___x_2666_ = lean_unsigned_to_nat(0u);
v_bs_x27_2667_ = lean_array_uset(v_bs_2663_, v_i_2662_, v___x_2666_);
v___x_2668_ = 0;
v___x_2669_ = lean_box(v___x_2668_);
v___x_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2670_, 0, v_v_2665_);
lean_ctor_set(v___x_2670_, 1, v___x_2669_);
v___x_2671_ = ((size_t)1ULL);
v___x_2672_ = lean_usize_add(v_i_2662_, v___x_2671_);
v___x_2673_ = lean_array_uset(v_bs_x27_2667_, v_i_2662_, v___x_2670_);
v_i_2662_ = v___x_2672_;
v_bs_2663_ = v___x_2673_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4___boxed(lean_object* v_sz_2675_, lean_object* v_i_2676_, lean_object* v_bs_2677_){
_start:
{
size_t v_sz_boxed_2678_; size_t v_i_boxed_2679_; lean_object* v_res_2680_; 
v_sz_boxed_2678_ = lean_unbox_usize(v_sz_2675_);
lean_dec(v_sz_2675_);
v_i_boxed_2679_ = lean_unbox_usize(v_i_2676_);
lean_dec(v_i_2676_);
v_res_2680_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4(v_sz_boxed_2678_, v_i_boxed_2679_, v_bs_2677_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__6(lean_object* v_init_2681_, lean_object* v_x_2682_){
_start:
{
if (lean_obj_tag(v_x_2682_) == 0)
{
lean_object* v_k_2683_; lean_object* v_v_2684_; lean_object* v_l_2685_; lean_object* v_r_2686_; lean_object* v___x_2687_; lean_object* v_a_2688_; lean_object* v_snd_2689_; lean_object* v_snd_2690_; lean_object* v_snd_2691_; lean_object* v_fst_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2865_; 
v_k_2683_ = lean_ctor_get(v_x_2682_, 1);
lean_inc(v_k_2683_);
v_v_2684_ = lean_ctor_get(v_x_2682_, 2);
lean_inc(v_v_2684_);
v_l_2685_ = lean_ctor_get(v_x_2682_, 3);
lean_inc(v_l_2685_);
v_r_2686_ = lean_ctor_get(v_x_2682_, 4);
lean_inc(v_r_2686_);
lean_dec_ref_known(v_x_2682_, 5);
v___x_2687_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__6(v_init_2681_, v_l_2685_);
v_a_2688_ = lean_ctor_get(v___x_2687_, 0);
lean_inc(v_a_2688_);
lean_dec_ref(v___x_2687_);
v_snd_2689_ = lean_ctor_get(v_a_2688_, 1);
lean_inc(v_snd_2689_);
v_snd_2690_ = lean_ctor_get(v_snd_2689_, 1);
lean_inc(v_snd_2690_);
v_snd_2691_ = lean_ctor_get(v_snd_2690_, 1);
lean_inc(v_snd_2691_);
v_fst_2692_ = lean_ctor_get(v_a_2688_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_a_2688_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; 
v_unused_2866_ = lean_ctor_get(v_a_2688_, 1);
lean_dec(v_unused_2866_);
v___x_2694_ = v_a_2688_;
v_isShared_2695_ = v_isSharedCheck_2865_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_fst_2692_);
lean_dec(v_a_2688_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2865_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v_fst_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2863_; 
v_fst_2696_ = lean_ctor_get(v_snd_2689_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_snd_2689_);
if (v_isSharedCheck_2863_ == 0)
{
lean_object* v_unused_2864_; 
v_unused_2864_ = lean_ctor_get(v_snd_2689_, 1);
lean_dec(v_unused_2864_);
v___x_2698_ = v_snd_2689_;
v_isShared_2699_ = v_isSharedCheck_2863_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_fst_2696_);
lean_dec(v_snd_2689_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2863_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v_fst_2700_; lean_object* v___x_2702_; uint8_t v_isShared_2703_; uint8_t v_isSharedCheck_2861_; 
v_fst_2700_ = lean_ctor_get(v_snd_2690_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_snd_2690_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; 
v_unused_2862_ = lean_ctor_get(v_snd_2690_, 1);
lean_dec(v_unused_2862_);
v___x_2702_ = v_snd_2690_;
v_isShared_2703_ = v_isSharedCheck_2861_;
goto v_resetjp_2701_;
}
else
{
lean_inc(v_fst_2700_);
lean_dec(v_snd_2690_);
v___x_2702_ = lean_box(0);
v_isShared_2703_ = v_isSharedCheck_2861_;
goto v_resetjp_2701_;
}
v_resetjp_2701_:
{
lean_object* v_fst_2704_; lean_object* v_snd_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2860_; 
v_fst_2704_ = lean_ctor_get(v_snd_2691_, 0);
v_snd_2705_ = lean_ctor_get(v_snd_2691_, 1);
v_isSharedCheck_2860_ = !lean_is_exclusive(v_snd_2691_);
if (v_isSharedCheck_2860_ == 0)
{
v___x_2707_ = v_snd_2691_;
v_isShared_2708_ = v_isSharedCheck_2860_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_snd_2705_);
lean_inc(v_fst_2704_);
lean_dec(v_snd_2691_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2860_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; uint32_t v___y_2753_; uint32_t v___y_2754_; uint32_t v_index_2755_; lean_object* v_encoder_2756_; uint32_t v___y_2816_; lean_object* v___y_2817_; uint32_t v_index_2818_; lean_object* v_encoder_2819_; lean_object* v_strings_2820_; lean_object* v_table_2821_; uint32_t v_fst_2832_; lean_object* v_fst_2833_; lean_object* v_snd_2834_; 
if (lean_obj_tag(v_k_2683_) == 0)
{
lean_object* v_moduleName_2854_; lean_object* v_identName_2855_; uint32_t v___x_2856_; 
v_moduleName_2854_ = lean_ctor_get(v_k_2683_, 0);
lean_inc_ref(v_moduleName_2854_);
v_identName_2855_ = lean_ctor_get(v_k_2683_, 1);
lean_inc_ref(v_identName_2855_);
lean_dec_ref_known(v_k_2683_, 2);
v___x_2856_ = 0;
v_fst_2832_ = v___x_2856_;
v_fst_2833_ = v_moduleName_2854_;
v_snd_2834_ = v_identName_2855_;
goto v___jp_2831_;
}
else
{
lean_object* v_moduleName_2857_; lean_object* v_id_2858_; uint32_t v___x_2859_; 
v_moduleName_2857_ = lean_ctor_get(v_k_2683_, 0);
lean_inc_ref(v_moduleName_2857_);
v_id_2858_ = lean_ctor_get(v_k_2683_, 1);
lean_inc_ref(v_id_2858_);
lean_dec_ref_known(v_k_2683_, 2);
v___x_2859_ = 1;
v_fst_2832_ = v___x_2859_;
v_fst_2833_ = v_moduleName_2857_;
v_snd_2834_ = v_id_2858_;
goto v___jp_2831_;
}
v___jp_2709_:
{
lean_object* v___x_2714_; 
if (v_isShared_2708_ == 0)
{
v___x_2714_ = v___x_2707_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_fst_2704_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_snd_2705_);
v___x_2714_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
lean_object* v___x_2716_; 
if (v_isShared_2703_ == 0)
{
lean_ctor_set(v___x_2702_, 1, v___x_2714_);
lean_ctor_set(v___x_2702_, 0, v___y_2711_);
v___x_2716_ = v___x_2702_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v___y_2711_);
lean_ctor_set(v_reuseFailAlloc_2750_, 1, v___x_2714_);
v___x_2716_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
size_t v_sz_2717_; size_t v___x_2718_; uint32_t v___x_2719_; lean_object* v___x_2720_; lean_object* v_snd_2721_; lean_object* v_fst_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2749_; 
v_sz_2717_ = lean_array_size(v___y_2712_);
v___x_2718_ = ((size_t)0ULL);
v___x_2719_ = lean_unbox_uint32(v_fst_2700_);
v___x_2720_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__3(v___x_2719_, v___y_2712_, v_sz_2717_, v___x_2718_, v___x_2716_);
lean_dec_ref(v___y_2712_);
v_snd_2721_ = lean_ctor_get(v___x_2720_, 1);
v_fst_2722_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2724_ = v___x_2720_;
v_isShared_2725_ = v_isSharedCheck_2749_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_snd_2721_);
lean_inc(v_fst_2722_);
lean_dec(v___x_2720_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2749_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v_fst_2726_; lean_object* v_snd_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2748_; 
v_fst_2726_ = lean_ctor_get(v_snd_2721_, 0);
v_snd_2727_ = lean_ctor_get(v_snd_2721_, 1);
v_isSharedCheck_2748_ = !lean_is_exclusive(v_snd_2721_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2729_ = v_snd_2721_;
v_isShared_2730_ = v_isSharedCheck_2748_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_snd_2727_);
lean_inc(v_fst_2726_);
lean_dec(v_snd_2721_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2748_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
uint32_t v___x_2731_; uint32_t v___x_2732_; uint32_t v___x_2733_; lean_object* v___x_2735_; 
v___x_2731_ = 1;
v___x_2732_ = lean_unbox_uint32(v_fst_2700_);
lean_dec(v_fst_2700_);
v___x_2733_ = lean_uint32_add(v___x_2732_, v___x_2731_);
if (v_isShared_2730_ == 0)
{
v___x_2735_ = v___x_2729_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v_fst_2726_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_snd_2727_);
v___x_2735_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
lean_object* v___x_2736_; lean_object* v___x_2738_; 
v___x_2736_ = lean_box_uint32(v___x_2733_);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 1, v___x_2735_);
lean_ctor_set(v___x_2724_, 0, v___x_2736_);
v___x_2738_ = v___x_2724_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2736_);
lean_ctor_set(v_reuseFailAlloc_2746_, 1, v___x_2735_);
v___x_2738_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
lean_object* v___x_2740_; 
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 1, v___x_2738_);
lean_ctor_set(v___x_2698_, 0, v___y_2710_);
v___x_2740_ = v___x_2698_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___y_2710_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v___x_2738_);
v___x_2740_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
lean_object* v___x_2742_; 
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 1, v___x_2740_);
lean_ctor_set(v___x_2694_, 0, v_fst_2722_);
v___x_2742_ = v___x_2694_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2744_, 0, v_fst_2722_);
lean_ctor_set(v_reuseFailAlloc_2744_, 1, v___x_2740_);
v___x_2742_ = v_reuseFailAlloc_2744_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
v_init_2681_ = v___x_2742_;
v_x_2682_ = v_r_2686_;
goto _start;
}
}
}
}
}
}
}
}
}
v___jp_2752_:
{
uint8_t v___x_2757_; uint32_t v___x_2758_; uint32_t v___x_2759_; uint32_t v___x_2760_; uint32_t v___x_2761_; uint32_t v___x_2762_; uint32_t v___x_2763_; uint8_t v___x_2764_; uint32_t v___x_2765_; uint32_t v___x_2766_; uint8_t v___x_2767_; uint32_t v___x_2768_; lean_object* v_definition_x3f_2769_; lean_object* v_usages_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2814_; 
v___x_2757_ = lean_uint32_to_uint8(v___y_2753_);
v___x_2758_ = 8;
v___x_2759_ = lean_uint32_shift_right(v___y_2753_, v___x_2758_);
v___x_2760_ = 16;
v___x_2761_ = lean_uint32_shift_right(v___y_2753_, v___x_2760_);
v___x_2762_ = 24;
v___x_2763_ = lean_uint32_shift_right(v___y_2753_, v___x_2762_);
v___x_2764_ = lean_uint32_to_uint8(v___y_2754_);
v___x_2765_ = lean_uint32_shift_right(v___y_2754_, v___x_2758_);
v___x_2766_ = lean_uint32_shift_right(v___y_2754_, v___x_2760_);
v___x_2767_ = lean_uint32_to_uint8(v_index_2755_);
v___x_2768_ = lean_uint32_shift_right(v_index_2755_, v___x_2758_);
v_definition_x3f_2769_ = lean_ctor_get(v_v_2684_, 0);
v_usages_2770_ = lean_ctor_get(v_v_2684_, 1);
v_isSharedCheck_2814_ = !lean_is_exclusive(v_v_2684_);
if (v_isSharedCheck_2814_ == 0)
{
v___x_2772_ = v_v_2684_;
v_isShared_2773_ = v_isSharedCheck_2814_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_usages_2770_);
lean_inc(v_definition_x3f_2769_);
lean_dec(v_v_2684_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2814_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
uint32_t v___x_2774_; uint32_t v___x_2775_; lean_object* v___x_2776_; uint8_t v___x_2777_; lean_object* v___x_2778_; uint8_t v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; lean_object* v___x_2785_; uint8_t v___x_2786_; lean_object* v___x_2787_; uint8_t v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; uint8_t v___x_2791_; lean_object* v___x_2792_; uint8_t v___x_2793_; lean_object* v___x_2794_; uint32_t v___x_2795_; uint8_t v___x_2796_; lean_object* v___x_2797_; 
v___x_2774_ = lean_uint32_shift_right(v___y_2754_, v___x_2762_);
v___x_2775_ = lean_uint32_shift_right(v_index_2755_, v___x_2760_);
v___x_2776_ = lean_byte_array_push(v_fst_2696_, v___x_2757_);
v___x_2777_ = lean_uint32_to_uint8(v___x_2759_);
v___x_2778_ = lean_byte_array_push(v___x_2776_, v___x_2777_);
v___x_2779_ = lean_uint32_to_uint8(v___x_2761_);
v___x_2780_ = lean_byte_array_push(v___x_2778_, v___x_2779_);
v___x_2781_ = lean_uint32_to_uint8(v___x_2763_);
v___x_2782_ = lean_byte_array_push(v___x_2780_, v___x_2781_);
v___x_2783_ = lean_byte_array_push(v___x_2782_, v___x_2764_);
v___x_2784_ = lean_uint32_to_uint8(v___x_2765_);
v___x_2785_ = lean_byte_array_push(v___x_2783_, v___x_2784_);
v___x_2786_ = lean_uint32_to_uint8(v___x_2766_);
v___x_2787_ = lean_byte_array_push(v___x_2785_, v___x_2786_);
v___x_2788_ = lean_uint32_to_uint8(v___x_2774_);
v___x_2789_ = lean_byte_array_push(v___x_2787_, v___x_2788_);
v___x_2790_ = lean_byte_array_push(v___x_2789_, v___x_2767_);
v___x_2791_ = lean_uint32_to_uint8(v___x_2768_);
v___x_2792_ = lean_byte_array_push(v___x_2790_, v___x_2791_);
v___x_2793_ = lean_uint32_to_uint8(v___x_2775_);
v___x_2794_ = lean_byte_array_push(v___x_2792_, v___x_2793_);
v___x_2795_ = lean_uint32_shift_right(v_index_2755_, v___x_2762_);
v___x_2796_ = lean_uint32_to_uint8(v___x_2795_);
v___x_2797_ = lean_byte_array_push(v___x_2794_, v___x_2796_);
if (lean_obj_tag(v_definition_x3f_2769_) == 0)
{
size_t v_sz_2798_; size_t v___x_2799_; lean_object* v___x_2800_; 
lean_del_object(v___x_2772_);
v_sz_2798_ = lean_array_size(v_usages_2770_);
v___x_2799_ = ((size_t)0ULL);
v___x_2800_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4(v_sz_2798_, v___x_2799_, v_usages_2770_);
v___y_2710_ = v___x_2797_;
v___y_2711_ = v_encoder_2756_;
v___y_2712_ = v___x_2800_;
goto v___jp_2709_;
}
else
{
lean_object* v_val_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2805_; 
v_val_2801_ = lean_ctor_get(v_definition_x3f_2769_, 0);
lean_inc(v_val_2801_);
lean_dec_ref_known(v_definition_x3f_2769_, 1);
v___x_2802_ = 1;
v___x_2803_ = lean_box(v___x_2802_);
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 1, v___x_2803_);
lean_ctor_set(v___x_2772_, 0, v_val_2801_);
v___x_2805_ = v___x_2772_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v_val_2801_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v___x_2803_);
v___x_2805_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; size_t v_sz_2809_; size_t v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2806_ = lean_unsigned_to_nat(1u);
v___x_2807_ = lean_mk_empty_array_with_capacity(v___x_2806_);
v___x_2808_ = lean_array_push(v___x_2807_, v___x_2805_);
v_sz_2809_ = lean_array_size(v_usages_2770_);
v___x_2810_ = ((size_t)0ULL);
v___x_2811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_Ilean_encodeBody_spec__4(v_sz_2809_, v___x_2810_, v_usages_2770_);
v___x_2812_ = l_Array_append___redArg(v___x_2808_, v___x_2811_);
lean_dec_ref(v___x_2811_);
v___y_2710_ = v___x_2797_;
v___y_2711_ = v_encoder_2756_;
v___y_2712_ = v___x_2812_;
goto v___jp_2709_;
}
}
}
}
v___jp_2815_:
{
lean_object* v___x_2822_; 
v___x_2822_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_strings_2820_, v___y_2817_);
if (lean_obj_tag(v___x_2822_) == 0)
{
lean_object* v___x_2823_; uint32_t v_index_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
lean_dec_ref(v_encoder_2819_);
v___x_2823_ = lean_array_get_size(v_table_2821_);
v_index_2824_ = lean_uint32_of_nat(v___x_2823_);
v___x_2825_ = lean_box_uint32(v_index_2824_);
lean_inc_ref(v___y_2817_);
v___x_2826_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_strings_2820_, v___y_2817_, v___x_2825_);
v___x_2827_ = lean_array_push(v_table_2821_, v___y_2817_);
v___x_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2826_);
lean_ctor_set(v___x_2828_, 1, v___x_2827_);
v___y_2753_ = v___y_2816_;
v___y_2754_ = v_index_2818_;
v_index_2755_ = v_index_2824_;
v_encoder_2756_ = v___x_2828_;
goto v___jp_2752_;
}
else
{
lean_object* v_val_2829_; uint32_t v___x_2830_; 
lean_dec_ref(v_table_2821_);
lean_dec_ref(v_strings_2820_);
lean_dec_ref(v___y_2817_);
v_val_2829_ = lean_ctor_get(v___x_2822_, 0);
lean_inc(v_val_2829_);
lean_dec_ref_known(v___x_2822_, 1);
v___x_2830_ = lean_unbox_uint32(v_val_2829_);
lean_dec(v_val_2829_);
v___y_2753_ = v___y_2816_;
v___y_2754_ = v_index_2818_;
v_index_2755_ = v___x_2830_;
v_encoder_2756_ = v_encoder_2819_;
goto v___jp_2752_;
}
}
v___jp_2831_:
{
lean_object* v_strings_2835_; lean_object* v_table_2836_; lean_object* v___x_2837_; 
v_strings_2835_ = lean_ctor_get(v_fst_2692_, 0);
lean_inc_ref(v_strings_2835_);
v_table_2836_ = lean_ctor_get(v_fst_2692_, 1);
lean_inc_ref(v_table_2836_);
v___x_2837_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_strings_2835_, v_fst_2833_);
if (lean_obj_tag(v___x_2837_) == 0)
{
lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2849_; 
v_isSharedCheck_2849_ = !lean_is_exclusive(v_fst_2692_);
if (v_isSharedCheck_2849_ == 0)
{
lean_object* v_unused_2850_; lean_object* v_unused_2851_; 
v_unused_2850_ = lean_ctor_get(v_fst_2692_, 1);
lean_dec(v_unused_2850_);
v_unused_2851_ = lean_ctor_get(v_fst_2692_, 0);
lean_dec(v_unused_2851_);
v___x_2839_ = v_fst_2692_;
v_isShared_2840_ = v_isSharedCheck_2849_;
goto v_resetjp_2838_;
}
else
{
lean_dec(v_fst_2692_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2849_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v___x_2841_; uint32_t v_index_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2847_; 
v___x_2841_ = lean_array_get_size(v_table_2836_);
v_index_2842_ = lean_uint32_of_nat(v___x_2841_);
v___x_2843_ = lean_box_uint32(v_index_2842_);
lean_inc_ref(v_fst_2833_);
v___x_2844_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_strings_2835_, v_fst_2833_, v___x_2843_);
v___x_2845_ = lean_array_push(v_table_2836_, v_fst_2833_);
lean_inc_ref(v___x_2845_);
lean_inc_ref(v___x_2844_);
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 1, v___x_2845_);
lean_ctor_set(v___x_2839_, 0, v___x_2844_);
v___x_2847_ = v___x_2839_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v___x_2844_);
lean_ctor_set(v_reuseFailAlloc_2848_, 1, v___x_2845_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
v___y_2816_ = v_fst_2832_;
v___y_2817_ = v_snd_2834_;
v_index_2818_ = v_index_2842_;
v_encoder_2819_ = v___x_2847_;
v_strings_2820_ = v___x_2844_;
v_table_2821_ = v___x_2845_;
goto v___jp_2815_;
}
}
}
else
{
lean_object* v_val_2852_; uint32_t v___x_2853_; 
lean_dec_ref(v_fst_2833_);
v_val_2852_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_val_2852_);
lean_dec_ref_known(v___x_2837_, 1);
v___x_2853_ = lean_unbox_uint32(v_val_2852_);
lean_dec(v_val_2852_);
v___y_2816_ = v_fst_2832_;
v___y_2817_ = v_snd_2834_;
v_index_2818_ = v___x_2853_;
v_encoder_2819_ = v_fst_2692_;
v_strings_2820_ = v_strings_2835_;
v_table_2821_ = v_table_2836_;
goto v___jp_2815_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2867_; 
v___x_2867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2867_, 0, v_init_2681_);
return v___x_2867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5(lean_object* v_as_2868_, size_t v_sz_2869_, size_t v_i_2870_, lean_object* v_b_2871_){
_start:
{
uint8_t v___x_2872_; 
v___x_2872_ = lean_usize_dec_lt(v_i_2870_, v_sz_2869_);
if (v___x_2872_ == 0)
{
return v_b_2871_;
}
else
{
lean_object* v_a_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; uint32_t v___x_2876_; uint8_t v___x_2877_; lean_object* v___x_2878_; uint32_t v___x_2879_; uint32_t v___x_2880_; uint8_t v___x_2881_; lean_object* v___x_2882_; uint32_t v___x_2883_; uint32_t v___x_2884_; uint8_t v___x_2885_; lean_object* v___x_2886_; uint32_t v___x_2887_; uint32_t v___x_2888_; uint8_t v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; uint8_t v___x_2893_; lean_object* v___x_2894_; size_t v___x_2895_; size_t v___x_2896_; 
v_a_2873_ = lean_array_uget_borrowed(v_as_2868_, v_i_2870_);
lean_inc(v_a_2873_);
v___x_2874_ = lean_string_to_utf8(v_a_2873_);
v___x_2875_ = lean_byte_array_size(v___x_2874_);
v___x_2876_ = lean_uint32_of_nat(v___x_2875_);
v___x_2877_ = lean_uint32_to_uint8(v___x_2876_);
v___x_2878_ = lean_byte_array_push(v_b_2871_, v___x_2877_);
v___x_2879_ = 8;
v___x_2880_ = lean_uint32_shift_right(v___x_2876_, v___x_2879_);
v___x_2881_ = lean_uint32_to_uint8(v___x_2880_);
v___x_2882_ = lean_byte_array_push(v___x_2878_, v___x_2881_);
v___x_2883_ = 16;
v___x_2884_ = lean_uint32_shift_right(v___x_2876_, v___x_2883_);
v___x_2885_ = lean_uint32_to_uint8(v___x_2884_);
v___x_2886_ = lean_byte_array_push(v___x_2882_, v___x_2885_);
v___x_2887_ = 24;
v___x_2888_ = lean_uint32_shift_right(v___x_2876_, v___x_2887_);
v___x_2889_ = lean_uint32_to_uint8(v___x_2888_);
v___x_2890_ = lean_byte_array_push(v___x_2886_, v___x_2889_);
v___x_2891_ = lean_unsigned_to_nat(0u);
v___x_2892_ = lean_byte_array_size(v___x_2890_);
v___x_2893_ = 0;
v___x_2894_ = lean_byte_array_copy_slice(v___x_2874_, v___x_2891_, v___x_2890_, v___x_2892_, v___x_2875_, v___x_2893_);
lean_dec_ref(v___x_2874_);
v___x_2895_ = ((size_t)1ULL);
v___x_2896_ = lean_usize_add(v_i_2870_, v___x_2895_);
v_i_2870_ = v___x_2896_;
v_b_2871_ = v___x_2894_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5___boxed(lean_object* v_as_2898_, lean_object* v_sz_2899_, lean_object* v_i_2900_, lean_object* v_b_2901_){
_start:
{
size_t v_sz_boxed_2902_; size_t v_i_boxed_2903_; lean_object* v_res_2904_; 
v_sz_boxed_2902_ = lean_unbox_usize(v_sz_2899_);
lean_dec(v_sz_2899_);
v_i_boxed_2903_ = lean_unbox_usize(v_i_2900_);
lean_dec(v_i_2900_);
v_res_2904_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5(v_as_2898_, v_sz_boxed_2902_, v_i_boxed_2903_, v_b_2901_);
lean_dec_ref(v_as_2898_);
return v_res_2904_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_2906_; lean_object* v___x_2907_; 
v___x_2906_ = 0;
v___x_2907_ = lean_box_uint32(v___x_2906_);
return v___x_2907_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__1(void){
_start:
{
lean_object* v_imports_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
v_imports_2908_ = l_ByteArray_empty;
v___x_2909_ = l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1;
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v_imports_2908_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
return v___x_2910_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__2(void){
_start:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
v___x_2911_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__1, &l_Lean_Server_Ilean_encodeBody___closed__1_once, _init_l_Lean_Server_Ilean_encodeBody___closed__1);
v___x_2912_ = l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1;
v___x_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2912_);
lean_ctor_set(v___x_2913_, 1, v___x_2911_);
return v___x_2913_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__3(void){
_start:
{
lean_object* v___x_2914_; lean_object* v_imports_2915_; lean_object* v___x_2916_; 
v___x_2914_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__2, &l_Lean_Server_Ilean_encodeBody___closed__2_once, _init_l_Lean_Server_Ilean_encodeBody___closed__2);
v_imports_2915_ = l_ByteArray_empty;
v___x_2916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2916_, 0, v_imports_2915_);
lean_ctor_set(v___x_2916_, 1, v___x_2914_);
return v___x_2916_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__4(void){
_start:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2917_ = lean_box(0);
v___x_2918_ = lean_unsigned_to_nat(16u);
v___x_2919_ = lean_mk_array(v___x_2918_, v___x_2917_);
return v___x_2919_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__5(void){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2920_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__4, &l_Lean_Server_Ilean_encodeBody___closed__4_once, _init_l_Lean_Server_Ilean_encodeBody___closed__4);
v___x_2921_ = lean_unsigned_to_nat(0u);
v___x_2922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2922_, 0, v___x_2921_);
lean_ctor_set(v___x_2922_, 1, v___x_2920_);
return v___x_2922_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__7(void){
_start:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2925_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__6));
v___x_2926_ = lean_array_get_size(v___x_2925_);
return v___x_2926_;
}
}
static uint32_t _init_l_Lean_Server_Ilean_encodeBody___closed__8(void){
_start:
{
lean_object* v___x_2927_; uint32_t v_index_2928_; 
v___x_2927_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__7, &l_Lean_Server_Ilean_encodeBody___closed__7_once, _init_l_Lean_Server_Ilean_encodeBody___closed__7);
v_index_2928_ = lean_uint32_of_nat(v___x_2927_);
return v_index_2928_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___closed__9(void){
_start:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v_enc_2931_; 
v___x_2929_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__6));
v___x_2930_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__5, &l_Lean_Server_Ilean_encodeBody___closed__5_once, _init_l_Lean_Server_Ilean_encodeBody___closed__5);
v_enc_2931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_enc_2931_, 0, v___x_2930_);
lean_ctor_set(v_enc_2931_, 1, v___x_2929_);
return v_enc_2931_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeBody___boxed__const__1(void){
_start:
{
uint32_t v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_uint32_once(&l_Lean_Server_Ilean_encodeBody___closed__8, &l_Lean_Server_Ilean_encodeBody___closed__8_once, _init_l_Lean_Server_Ilean_encodeBody___closed__8);
v___x_2933_ = lean_box_uint32(v___x_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeBody(lean_object* v_ilean_2934_){
_start:
{
lean_object* v_module_2935_; lean_object* v_directImports_2936_; lean_object* v_references_2937_; lean_object* v_decls_2938_; lean_object* v___f_2939_; uint32_t v___y_2941_; size_t v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; uint32_t v_index_3072_; lean_object* v_encoder_3073_; lean_object* v___x_3092_; lean_object* v___x_3093_; uint8_t v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; 
v_module_2935_ = lean_ctor_get(v_ilean_2934_, 0);
lean_inc(v_module_2935_);
v_directImports_2936_ = lean_ctor_get(v_ilean_2934_, 1);
lean_inc_ref(v_directImports_2936_);
v_references_2937_ = lean_ctor_get(v_ilean_2934_, 2);
lean_inc(v_references_2937_);
v_decls_2938_ = lean_ctor_get(v_ilean_2934_, 3);
lean_inc(v_decls_2938_);
lean_dec_ref(v_ilean_2934_);
v___f_2939_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__0));
v___x_3092_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__5, &l_Lean_Server_Ilean_encodeBody___closed__5_once, _init_l_Lean_Server_Ilean_encodeBody___closed__5);
v___x_3093_ = ((lean_object*)(l_Lean_Server_Ilean_encodeBody___closed__6));
v___x_3094_ = 1;
v___x_3095_ = l_Lean_Name_toString(v_module_2935_, v___x_3094_);
v___x_3096_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v___x_3092_, v___x_3095_);
if (lean_obj_tag(v___x_3096_) == 0)
{
uint32_t v_index_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; 
v_index_3097_ = lean_uint32_once(&l_Lean_Server_Ilean_encodeBody___closed__8, &l_Lean_Server_Ilean_encodeBody___closed__8_once, _init_l_Lean_Server_Ilean_encodeBody___closed__8);
v___x_3098_ = l_Lean_Server_Ilean_encodeBody___boxed__const__1;
lean_inc_ref(v___x_3095_);
v___x_3099_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v___x_3092_, v___x_3095_, v___x_3098_);
v___x_3100_ = lean_array_push(v___x_3093_, v___x_3095_);
v___x_3101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3101_, 0, v___x_3099_);
lean_ctor_set(v___x_3101_, 1, v___x_3100_);
v_index_3072_ = v_index_3097_;
v_encoder_3073_ = v___x_3101_;
goto v___jp_3071_;
}
else
{
lean_object* v_val_3102_; lean_object* v_enc_3103_; uint32_t v___x_3104_; 
lean_dec_ref(v___x_3095_);
v_val_3102_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_val_3102_);
lean_dec_ref_known(v___x_3096_, 1);
v_enc_3103_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__9, &l_Lean_Server_Ilean_encodeBody___closed__9_once, _init_l_Lean_Server_Ilean_encodeBody___closed__9);
v___x_3104_ = lean_unbox_uint32(v_val_3102_);
lean_dec(v_val_3102_);
v_index_3072_ = v___x_3104_;
v_encoder_3073_ = v_enc_3103_;
goto v___jp_3071_;
}
v___jp_2940_:
{
lean_object* v_snd_2949_; lean_object* v_snd_2950_; lean_object* v_snd_2951_; lean_object* v_fst_2952_; lean_object* v_fst_2953_; lean_object* v_fst_2954_; lean_object* v_fst_2955_; lean_object* v_snd_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_3070_; 
v_snd_2949_ = lean_ctor_get(v___y_2948_, 1);
lean_inc(v_snd_2949_);
v_snd_2950_ = lean_ctor_get(v_snd_2949_, 1);
lean_inc(v_snd_2950_);
v_snd_2951_ = lean_ctor_get(v_snd_2950_, 1);
lean_inc(v_snd_2951_);
v_fst_2952_ = lean_ctor_get(v___y_2948_, 0);
lean_inc(v_fst_2952_);
lean_dec_ref(v___y_2948_);
v_fst_2953_ = lean_ctor_get(v_snd_2949_, 0);
lean_inc(v_fst_2953_);
lean_dec(v_snd_2949_);
v_fst_2954_ = lean_ctor_get(v_snd_2950_, 0);
lean_inc(v_fst_2954_);
lean_dec(v_snd_2950_);
v_fst_2955_ = lean_ctor_get(v_snd_2951_, 0);
v_snd_2956_ = lean_ctor_get(v_snd_2951_, 1);
v_isSharedCheck_3070_ = !lean_is_exclusive(v_snd_2951_);
if (v_isSharedCheck_3070_ == 0)
{
v___x_2958_ = v_snd_2951_;
v_isShared_2959_ = v_isSharedCheck_3070_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_snd_2956_);
lean_inc(v_fst_2955_);
lean_dec(v_snd_2951_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_3070_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v___x_2961_; 
lean_inc_ref(v___y_2944_);
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 1, v___y_2944_);
lean_ctor_set(v___x_2958_, 0, v_fst_2952_);
v___x_2961_ = v___x_2958_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_fst_2952_);
lean_ctor_set(v_reuseFailAlloc_3069_, 1, v___y_2944_);
v___x_2961_ = v_reuseFailAlloc_3069_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
lean_object* v___x_2962_; lean_object* v_snd_2963_; lean_object* v_fst_2964_; lean_object* v_fst_2965_; lean_object* v_snd_2966_; lean_object* v_table_2967_; lean_object* v___x_2968_; uint32_t v___x_2969_; uint8_t v___x_2970_; lean_object* v___x_2971_; uint32_t v___x_2972_; uint32_t v___x_2973_; uint8_t v___x_2974_; lean_object* v___x_2975_; uint32_t v___x_2976_; uint32_t v___x_2977_; uint8_t v___x_2978_; lean_object* v___x_2979_; uint32_t v___x_2980_; uint32_t v___x_2981_; uint8_t v___x_2982_; lean_object* v___x_2983_; size_t v_sz_2984_; lean_object* v___x_2985_; uint8_t v___x_2986_; lean_object* v___x_2987_; uint32_t v___x_2988_; uint8_t v___x_2989_; lean_object* v___x_2990_; uint32_t v___x_2991_; uint8_t v___x_2992_; lean_object* v___x_2993_; uint32_t v___x_2994_; uint8_t v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; uint32_t v___x_2998_; uint8_t v___x_2999_; lean_object* v___x_3000_; uint32_t v___x_3001_; uint8_t v___x_3002_; lean_object* v___x_3003_; uint32_t v___x_3004_; uint8_t v___x_3005_; lean_object* v___x_3006_; uint32_t v___x_3007_; uint8_t v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; uint8_t v___x_3013_; lean_object* v___x_3014_; uint32_t v___x_3015_; uint8_t v___x_3016_; lean_object* v___x_3017_; uint32_t v___x_3018_; uint32_t v___x_3019_; uint8_t v___x_3020_; lean_object* v___x_3021_; uint32_t v___x_3022_; uint32_t v___x_3023_; uint8_t v___x_3024_; lean_object* v___x_3025_; uint32_t v___x_3026_; uint32_t v___x_3027_; uint8_t v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; uint32_t v___x_3033_; uint8_t v___x_3034_; lean_object* v___x_3035_; uint32_t v___x_3036_; uint32_t v___x_3037_; uint8_t v___x_3038_; lean_object* v___x_3039_; uint32_t v___x_3040_; uint32_t v___x_3041_; uint8_t v___x_3042_; lean_object* v___x_3043_; uint32_t v___x_3044_; uint32_t v___x_3045_; uint8_t v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; uint32_t v___x_3051_; uint8_t v___x_3052_; lean_object* v___x_3053_; uint32_t v___x_3054_; uint32_t v___x_3055_; uint8_t v___x_3056_; lean_object* v___x_3057_; uint32_t v___x_3058_; uint32_t v___x_3059_; uint8_t v___x_3060_; lean_object* v___x_3061_; uint32_t v___x_3062_; uint32_t v___x_3063_; uint8_t v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_2962_ = l_Lean_Lsp_instForInIdDeclsProdStringDeclInfo___lam__0(lean_box(0), v___y_2943_, v___x_2961_, v___f_2939_);
lean_dec(v___y_2943_);
v_snd_2963_ = lean_ctor_get(v___x_2962_, 1);
lean_inc(v_snd_2963_);
v_fst_2964_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_fst_2964_);
lean_dec(v___x_2962_);
v_fst_2965_ = lean_ctor_get(v_snd_2963_, 0);
lean_inc(v_fst_2965_);
v_snd_2966_ = lean_ctor_get(v_snd_2963_, 1);
lean_inc(v_snd_2966_);
lean_dec(v_snd_2963_);
v_table_2967_ = lean_ctor_get(v_fst_2964_, 1);
lean_inc_ref(v_table_2967_);
lean_dec(v_fst_2964_);
v___x_2968_ = lean_array_get_size(v_table_2967_);
v___x_2969_ = lean_uint32_of_nat(v___x_2968_);
v___x_2970_ = lean_uint32_to_uint8(v___x_2969_);
lean_inc_ref(v___y_2947_);
v___x_2971_ = lean_byte_array_push(v___y_2947_, v___x_2970_);
v___x_2972_ = 8;
v___x_2973_ = lean_uint32_shift_right(v___x_2969_, v___x_2972_);
v___x_2974_ = lean_uint32_to_uint8(v___x_2973_);
v___x_2975_ = lean_byte_array_push(v___x_2971_, v___x_2974_);
v___x_2976_ = 16;
v___x_2977_ = lean_uint32_shift_right(v___x_2969_, v___x_2976_);
v___x_2978_ = lean_uint32_to_uint8(v___x_2977_);
v___x_2979_ = lean_byte_array_push(v___x_2975_, v___x_2978_);
v___x_2980_ = 24;
v___x_2981_ = lean_uint32_shift_right(v___x_2969_, v___x_2980_);
v___x_2982_ = lean_uint32_to_uint8(v___x_2981_);
v___x_2983_ = lean_byte_array_push(v___x_2979_, v___x_2982_);
v_sz_2984_ = lean_array_size(v_table_2967_);
v___x_2985_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__5(v_table_2967_, v_sz_2984_, v___y_2942_, v___x_2983_);
lean_dec_ref(v_table_2967_);
v___x_2986_ = lean_uint32_to_uint8(v___y_2941_);
v___x_2987_ = lean_byte_array_push(v___x_2985_, v___x_2986_);
v___x_2988_ = lean_uint32_shift_right(v___y_2941_, v___x_2972_);
v___x_2989_ = lean_uint32_to_uint8(v___x_2988_);
v___x_2990_ = lean_byte_array_push(v___x_2987_, v___x_2989_);
v___x_2991_ = lean_uint32_shift_right(v___y_2941_, v___x_2976_);
v___x_2992_ = lean_uint32_to_uint8(v___x_2991_);
v___x_2993_ = lean_byte_array_push(v___x_2990_, v___x_2992_);
v___x_2994_ = lean_uint32_shift_right(v___y_2941_, v___x_2980_);
v___x_2995_ = lean_uint32_to_uint8(v___x_2994_);
v___x_2996_ = lean_byte_array_push(v___x_2993_, v___x_2995_);
v___x_2997_ = lean_array_get_size(v___y_2946_);
lean_dec_ref(v___y_2946_);
v___x_2998_ = lean_uint32_of_nat(v___x_2997_);
v___x_2999_ = lean_uint32_to_uint8(v___x_2998_);
v___x_3000_ = lean_byte_array_push(v___x_2996_, v___x_2999_);
v___x_3001_ = lean_uint32_shift_right(v___x_2998_, v___x_2972_);
v___x_3002_ = lean_uint32_to_uint8(v___x_3001_);
v___x_3003_ = lean_byte_array_push(v___x_3000_, v___x_3002_);
v___x_3004_ = lean_uint32_shift_right(v___x_2998_, v___x_2976_);
v___x_3005_ = lean_uint32_to_uint8(v___x_3004_);
v___x_3006_ = lean_byte_array_push(v___x_3003_, v___x_3005_);
v___x_3007_ = lean_uint32_shift_right(v___x_2998_, v___x_2980_);
v___x_3008_ = lean_uint32_to_uint8(v___x_3007_);
v___x_3009_ = lean_byte_array_push(v___x_3006_, v___x_3008_);
v___x_3010_ = lean_unsigned_to_nat(0u);
v___x_3011_ = lean_byte_array_size(v___x_3009_);
v___x_3012_ = lean_byte_array_size(v___y_2945_);
v___x_3013_ = 0;
v___x_3014_ = lean_byte_array_copy_slice(v___y_2945_, v___x_3010_, v___x_3009_, v___x_3011_, v___x_3012_, v___x_3013_);
lean_dec(v___y_2945_);
v___x_3015_ = lean_unbox_uint32(v_fst_2954_);
v___x_3016_ = lean_uint32_to_uint8(v___x_3015_);
v___x_3017_ = lean_byte_array_push(v___x_3014_, v___x_3016_);
v___x_3018_ = lean_unbox_uint32(v_fst_2954_);
v___x_3019_ = lean_uint32_shift_right(v___x_3018_, v___x_2972_);
v___x_3020_ = lean_uint32_to_uint8(v___x_3019_);
v___x_3021_ = lean_byte_array_push(v___x_3017_, v___x_3020_);
v___x_3022_ = lean_unbox_uint32(v_fst_2954_);
v___x_3023_ = lean_uint32_shift_right(v___x_3022_, v___x_2976_);
v___x_3024_ = lean_uint32_to_uint8(v___x_3023_);
v___x_3025_ = lean_byte_array_push(v___x_3021_, v___x_3024_);
v___x_3026_ = lean_unbox_uint32(v_fst_2954_);
lean_dec(v_fst_2954_);
v___x_3027_ = lean_uint32_shift_right(v___x_3026_, v___x_2980_);
v___x_3028_ = lean_uint32_to_uint8(v___x_3027_);
v___x_3029_ = lean_byte_array_push(v___x_3025_, v___x_3028_);
v___x_3030_ = lean_byte_array_size(v___x_3029_);
v___x_3031_ = lean_byte_array_size(v_fst_2953_);
v___x_3032_ = lean_byte_array_copy_slice(v_fst_2953_, v___x_3010_, v___x_3029_, v___x_3030_, v___x_3031_, v___x_3013_);
lean_dec(v_fst_2953_);
v___x_3033_ = lean_unbox_uint32(v_snd_2956_);
v___x_3034_ = lean_uint32_to_uint8(v___x_3033_);
v___x_3035_ = lean_byte_array_push(v___x_3032_, v___x_3034_);
v___x_3036_ = lean_unbox_uint32(v_snd_2956_);
v___x_3037_ = lean_uint32_shift_right(v___x_3036_, v___x_2972_);
v___x_3038_ = lean_uint32_to_uint8(v___x_3037_);
v___x_3039_ = lean_byte_array_push(v___x_3035_, v___x_3038_);
v___x_3040_ = lean_unbox_uint32(v_snd_2956_);
v___x_3041_ = lean_uint32_shift_right(v___x_3040_, v___x_2976_);
v___x_3042_ = lean_uint32_to_uint8(v___x_3041_);
v___x_3043_ = lean_byte_array_push(v___x_3039_, v___x_3042_);
v___x_3044_ = lean_unbox_uint32(v_snd_2956_);
lean_dec(v_snd_2956_);
v___x_3045_ = lean_uint32_shift_right(v___x_3044_, v___x_2980_);
v___x_3046_ = lean_uint32_to_uint8(v___x_3045_);
v___x_3047_ = lean_byte_array_push(v___x_3043_, v___x_3046_);
v___x_3048_ = lean_byte_array_size(v___x_3047_);
v___x_3049_ = lean_byte_array_size(v_fst_2955_);
v___x_3050_ = lean_byte_array_copy_slice(v_fst_2955_, v___x_3010_, v___x_3047_, v___x_3048_, v___x_3049_, v___x_3013_);
lean_dec(v_fst_2955_);
v___x_3051_ = lean_unbox_uint32(v_snd_2966_);
v___x_3052_ = lean_uint32_to_uint8(v___x_3051_);
v___x_3053_ = lean_byte_array_push(v___x_3050_, v___x_3052_);
v___x_3054_ = lean_unbox_uint32(v_snd_2966_);
v___x_3055_ = lean_uint32_shift_right(v___x_3054_, v___x_2972_);
v___x_3056_ = lean_uint32_to_uint8(v___x_3055_);
v___x_3057_ = lean_byte_array_push(v___x_3053_, v___x_3056_);
v___x_3058_ = lean_unbox_uint32(v_snd_2966_);
v___x_3059_ = lean_uint32_shift_right(v___x_3058_, v___x_2976_);
v___x_3060_ = lean_uint32_to_uint8(v___x_3059_);
v___x_3061_ = lean_byte_array_push(v___x_3057_, v___x_3060_);
v___x_3062_ = lean_unbox_uint32(v_snd_2966_);
lean_dec(v_snd_2966_);
v___x_3063_ = lean_uint32_shift_right(v___x_3062_, v___x_2980_);
v___x_3064_ = lean_uint32_to_uint8(v___x_3063_);
v___x_3065_ = lean_byte_array_push(v___x_3061_, v___x_3064_);
v___x_3066_ = lean_byte_array_size(v___x_3065_);
v___x_3067_ = lean_byte_array_size(v_fst_2965_);
v___x_3068_ = lean_byte_array_copy_slice(v_fst_2965_, v___x_3010_, v___x_3065_, v___x_3066_, v___x_3067_, v___x_3013_);
lean_dec(v_fst_2965_);
return v___x_3068_;
}
}
}
v___jp_3071_:
{
lean_object* v_imports_3074_; lean_object* v___x_3075_; size_t v_sz_3076_; size_t v___x_3077_; lean_object* v___x_3078_; lean_object* v_fst_3079_; lean_object* v_snd_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3091_; 
v_imports_3074_ = l_ByteArray_empty;
v___x_3075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3075_, 0, v_encoder_3073_);
lean_ctor_set(v___x_3075_, 1, v_imports_3074_);
v_sz_3076_ = lean_array_size(v_directImports_2936_);
v___x_3077_ = ((size_t)0ULL);
v___x_3078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Ilean_encodeBody_spec__2(v_directImports_2936_, v_sz_3076_, v___x_3077_, v___x_3075_);
v_fst_3079_ = lean_ctor_get(v___x_3078_, 0);
v_snd_3080_ = lean_ctor_get(v___x_3078_, 1);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3082_ = v___x_3078_;
v_isShared_3083_ = v_isSharedCheck_3091_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_snd_3080_);
lean_inc(v_fst_3079_);
lean_dec(v___x_3078_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3091_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3087_; 
v___x_3084_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__1, &l_Lean_Server_Ilean_encodeBody___closed__1_once, _init_l_Lean_Server_Ilean_encodeBody___closed__1);
v___x_3085_ = lean_obj_once(&l_Lean_Server_Ilean_encodeBody___closed__3, &l_Lean_Server_Ilean_encodeBody___closed__3_once, _init_l_Lean_Server_Ilean_encodeBody___closed__3);
if (v_isShared_3083_ == 0)
{
lean_ctor_set(v___x_3082_, 1, v___x_3085_);
v___x_3087_ = v___x_3082_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_fst_3079_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v___x_3085_);
v___x_3087_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
lean_object* v___x_3088_; lean_object* v_a_3089_; 
v___x_3088_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Server_Ilean_encodeBody_spec__6(v___x_3087_, v_references_2937_);
v_a_3089_ = lean_ctor_get(v___x_3088_, 0);
lean_inc(v_a_3089_);
lean_dec_ref(v___x_3088_);
v___y_2941_ = v_index_3072_;
v___y_2942_ = v___x_3077_;
v___y_2943_ = v_decls_2938_;
v___y_2944_ = v___x_3084_;
v___y_2945_ = v_snd_3080_;
v___y_2946_ = v_directImports_2936_;
v___y_2947_ = v_imports_3074_;
v___y_2948_ = v_a_3089_;
goto v___jp_2940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0(lean_object* v_00_u03b2_3105_, lean_object* v_m_3106_, lean_object* v_a_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___redArg(v_m_3106_, v_a_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0___boxed(lean_object* v_00_u03b2_3109_, lean_object* v_m_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0(v_00_u03b2_3109_, v_m_3110_, v_a_3111_);
lean_dec_ref(v_a_3111_);
lean_dec_ref(v_m_3110_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1(lean_object* v_00_u03b2_3113_, lean_object* v_m_3114_, lean_object* v_a_3115_, lean_object* v_b_3116_){
_start:
{
lean_object* v___x_3117_; 
v___x_3117_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1___redArg(v_m_3114_, v_a_3115_, v_b_3116_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0(lean_object* v_00_u03b2_3118_, lean_object* v_a_3119_, lean_object* v_x_3120_){
_start:
{
lean_object* v___x_3121_; 
v___x_3121_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___redArg(v_a_3119_, v_x_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3122_, lean_object* v_a_3123_, lean_object* v_x_3124_){
_start:
{
lean_object* v_res_3125_; 
v_res_3125_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Server_Ilean_encodeBody_spec__0_spec__0(v_00_u03b2_3122_, v_a_3123_, v_x_3124_);
lean_dec(v_x_3124_);
lean_dec_ref(v_a_3123_);
return v_res_3125_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2(lean_object* v_00_u03b2_3126_, lean_object* v_a_3127_, lean_object* v_x_3128_){
_start:
{
uint8_t v___x_3129_; 
v___x_3129_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___redArg(v_a_3127_, v_x_3128_);
return v___x_3129_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3130_, lean_object* v_a_3131_, lean_object* v_x_3132_){
_start:
{
uint8_t v_res_3133_; lean_object* v_r_3134_; 
v_res_3133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__2(v_00_u03b2_3130_, v_a_3131_, v_x_3132_);
lean_dec(v_x_3132_);
lean_dec_ref(v_a_3131_);
v_r_3134_ = lean_box(v_res_3133_);
return v_r_3134_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3(lean_object* v_00_u03b2_3135_, lean_object* v_data_3136_){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3___redArg(v_data_3136_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4(lean_object* v_00_u03b2_3138_, lean_object* v_a_3139_, lean_object* v_b_3140_, lean_object* v_x_3141_){
_start:
{
lean_object* v___x_3142_; 
v___x_3142_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__4___redArg(v_a_3139_, v_b_3140_, v_x_3141_);
return v___x_3142_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3143_, lean_object* v_i_3144_, lean_object* v_source_3145_, lean_object* v_target_3146_){
_start:
{
lean_object* v___x_3147_; 
v___x_3147_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4___redArg(v_i_3144_, v_source_3145_, v_target_3146_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10(lean_object* v_00_u03b2_3148_, lean_object* v_x_3149_, lean_object* v_x_3150_){
_start:
{
lean_object* v___x_3151_; 
v___x_3151_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Server_Ilean_encodeBody_spec__1_spec__3_spec__4_spec__10___redArg(v_x_3149_, v_x_3150_);
return v___x_3151_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__0(void){
_start:
{
uint8_t v___x_3152_; lean_object* v_b_3153_; lean_object* v___x_3154_; 
v___x_3152_ = 7;
v_b_3153_ = l_Lean_Server_Ilean_magic;
v___x_3154_ = lean_byte_array_push(v_b_3153_, v___x_3152_);
return v___x_3154_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__1(void){
_start:
{
uint8_t v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3155_ = 0;
v___x_3156_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__0, &l_Lean_Server_Ilean_encodeHeader___closed__0_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__0);
v___x_3157_ = lean_byte_array_push(v___x_3156_, v___x_3155_);
return v___x_3157_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__2(void){
_start:
{
uint8_t v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3158_ = 0;
v___x_3159_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__1, &l_Lean_Server_Ilean_encodeHeader___closed__1_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__1);
v___x_3160_ = lean_byte_array_push(v___x_3159_, v___x_3158_);
return v___x_3160_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__3(void){
_start:
{
uint8_t v___x_3161_; lean_object* v___x_3162_; lean_object* v_b_3163_; 
v___x_3161_ = 0;
v___x_3162_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__2, &l_Lean_Server_Ilean_encodeHeader___closed__2_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__2);
v_b_3163_ = lean_byte_array_push(v___x_3162_, v___x_3161_);
return v_b_3163_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__4(void){
_start:
{
uint8_t v___x_3164_; lean_object* v_b_3165_; lean_object* v___x_3166_; 
v___x_3164_ = 0;
v_b_3165_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__3, &l_Lean_Server_Ilean_encodeHeader___closed__3_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__3);
v___x_3166_ = lean_byte_array_push(v_b_3165_, v___x_3164_);
return v___x_3166_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__5(void){
_start:
{
uint8_t v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
v___x_3167_ = 0;
v___x_3168_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__4, &l_Lean_Server_Ilean_encodeHeader___closed__4_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__4);
v___x_3169_ = lean_byte_array_push(v___x_3168_, v___x_3167_);
return v___x_3169_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__6(void){
_start:
{
uint8_t v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; 
v___x_3170_ = 0;
v___x_3171_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__5, &l_Lean_Server_Ilean_encodeHeader___closed__5_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__5);
v___x_3172_ = lean_byte_array_push(v___x_3171_, v___x_3170_);
return v___x_3172_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_encodeHeader___closed__7(void){
_start:
{
uint8_t v___x_3173_; lean_object* v___x_3174_; lean_object* v_b_3175_; 
v___x_3173_ = 0;
v___x_3174_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__6, &l_Lean_Server_Ilean_encodeHeader___closed__6_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__6);
v_b_3175_ = lean_byte_array_push(v___x_3174_, v___x_3173_);
return v_b_3175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader(lean_object* v_body_3176_){
_start:
{
lean_object* v_b_3177_; uint64_t v___x_3178_; uint32_t v___x_3179_; uint8_t v___x_3180_; lean_object* v___x_3181_; uint32_t v___x_3182_; uint32_t v___x_3183_; uint8_t v___x_3184_; lean_object* v___x_3185_; uint32_t v___x_3186_; uint32_t v___x_3187_; uint8_t v___x_3188_; lean_object* v___x_3189_; uint32_t v___x_3190_; uint32_t v___x_3191_; uint8_t v___x_3192_; lean_object* v___x_3193_; uint64_t v___x_3194_; uint64_t v___x_3195_; uint32_t v___x_3196_; uint8_t v___x_3197_; lean_object* v___x_3198_; uint32_t v___x_3199_; uint8_t v___x_3200_; lean_object* v___x_3201_; uint32_t v___x_3202_; uint8_t v___x_3203_; lean_object* v___x_3204_; uint32_t v___x_3205_; uint8_t v___x_3206_; lean_object* v_b_3207_; lean_object* v___x_3208_; uint64_t v___x_3209_; uint32_t v___x_3210_; uint8_t v___x_3211_; lean_object* v___x_3212_; uint32_t v___x_3213_; uint8_t v___x_3214_; lean_object* v___x_3215_; uint32_t v___x_3216_; uint8_t v___x_3217_; lean_object* v___x_3218_; uint32_t v___x_3219_; uint8_t v___x_3220_; lean_object* v___x_3221_; uint64_t v___x_3222_; uint32_t v___x_3223_; uint8_t v___x_3224_; lean_object* v___x_3225_; uint32_t v___x_3226_; uint8_t v___x_3227_; lean_object* v___x_3228_; uint32_t v___x_3229_; uint8_t v___x_3230_; lean_object* v___x_3231_; uint32_t v___x_3232_; uint8_t v___x_3233_; lean_object* v___x_3234_; 
v_b_3177_ = lean_obj_once(&l_Lean_Server_Ilean_encodeHeader___closed__7, &l_Lean_Server_Ilean_encodeHeader___closed__7_once, _init_l_Lean_Server_Ilean_encodeHeader___closed__7);
v___x_3178_ = lean_byte_array_hash(v_body_3176_);
v___x_3179_ = lean_uint64_to_uint32(v___x_3178_);
v___x_3180_ = lean_uint32_to_uint8(v___x_3179_);
v___x_3181_ = lean_byte_array_push(v_b_3177_, v___x_3180_);
v___x_3182_ = 8;
v___x_3183_ = lean_uint32_shift_right(v___x_3179_, v___x_3182_);
v___x_3184_ = lean_uint32_to_uint8(v___x_3183_);
v___x_3185_ = lean_byte_array_push(v___x_3181_, v___x_3184_);
v___x_3186_ = 16;
v___x_3187_ = lean_uint32_shift_right(v___x_3179_, v___x_3186_);
v___x_3188_ = lean_uint32_to_uint8(v___x_3187_);
v___x_3189_ = lean_byte_array_push(v___x_3185_, v___x_3188_);
v___x_3190_ = 24;
v___x_3191_ = lean_uint32_shift_right(v___x_3179_, v___x_3190_);
v___x_3192_ = lean_uint32_to_uint8(v___x_3191_);
v___x_3193_ = lean_byte_array_push(v___x_3189_, v___x_3192_);
v___x_3194_ = 32ULL;
v___x_3195_ = lean_uint64_shift_right(v___x_3178_, v___x_3194_);
v___x_3196_ = lean_uint64_to_uint32(v___x_3195_);
v___x_3197_ = lean_uint32_to_uint8(v___x_3196_);
v___x_3198_ = lean_byte_array_push(v___x_3193_, v___x_3197_);
v___x_3199_ = lean_uint32_shift_right(v___x_3196_, v___x_3182_);
v___x_3200_ = lean_uint32_to_uint8(v___x_3199_);
v___x_3201_ = lean_byte_array_push(v___x_3198_, v___x_3200_);
v___x_3202_ = lean_uint32_shift_right(v___x_3196_, v___x_3186_);
v___x_3203_ = lean_uint32_to_uint8(v___x_3202_);
v___x_3204_ = lean_byte_array_push(v___x_3201_, v___x_3203_);
v___x_3205_ = lean_uint32_shift_right(v___x_3196_, v___x_3190_);
v___x_3206_ = lean_uint32_to_uint8(v___x_3205_);
v_b_3207_ = lean_byte_array_push(v___x_3204_, v___x_3206_);
v___x_3208_ = lean_byte_array_size(v_body_3176_);
v___x_3209_ = lean_uint64_of_nat(v___x_3208_);
v___x_3210_ = lean_uint64_to_uint32(v___x_3209_);
v___x_3211_ = lean_uint32_to_uint8(v___x_3210_);
v___x_3212_ = lean_byte_array_push(v_b_3207_, v___x_3211_);
v___x_3213_ = lean_uint32_shift_right(v___x_3210_, v___x_3182_);
v___x_3214_ = lean_uint32_to_uint8(v___x_3213_);
v___x_3215_ = lean_byte_array_push(v___x_3212_, v___x_3214_);
v___x_3216_ = lean_uint32_shift_right(v___x_3210_, v___x_3186_);
v___x_3217_ = lean_uint32_to_uint8(v___x_3216_);
v___x_3218_ = lean_byte_array_push(v___x_3215_, v___x_3217_);
v___x_3219_ = lean_uint32_shift_right(v___x_3210_, v___x_3190_);
v___x_3220_ = lean_uint32_to_uint8(v___x_3219_);
v___x_3221_ = lean_byte_array_push(v___x_3218_, v___x_3220_);
v___x_3222_ = lean_uint64_shift_right(v___x_3209_, v___x_3194_);
v___x_3223_ = lean_uint64_to_uint32(v___x_3222_);
v___x_3224_ = lean_uint32_to_uint8(v___x_3223_);
v___x_3225_ = lean_byte_array_push(v___x_3221_, v___x_3224_);
v___x_3226_ = lean_uint32_shift_right(v___x_3223_, v___x_3182_);
v___x_3227_ = lean_uint32_to_uint8(v___x_3226_);
v___x_3228_ = lean_byte_array_push(v___x_3225_, v___x_3227_);
v___x_3229_ = lean_uint32_shift_right(v___x_3223_, v___x_3186_);
v___x_3230_ = lean_uint32_to_uint8(v___x_3229_);
v___x_3231_ = lean_byte_array_push(v___x_3228_, v___x_3230_);
v___x_3232_ = lean_uint32_shift_right(v___x_3223_, v___x_3190_);
v___x_3233_ = lean_uint32_to_uint8(v___x_3232_);
v___x_3234_ = lean_byte_array_push(v___x_3231_, v___x_3233_);
return v___x_3234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encodeHeader___boxed(lean_object* v_body_3235_){
_start:
{
lean_object* v_res_3236_; 
v_res_3236_ = l_Lean_Server_Ilean_encodeHeader(v_body_3235_);
lean_dec_ref(v_body_3235_);
return v_res_3236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_encode(lean_object* v_ilean_3237_){
_start:
{
lean_object* v_body_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; uint8_t v___x_3243_; lean_object* v___x_3244_; 
v_body_3238_ = l_Lean_Server_Ilean_encodeBody(v_ilean_3237_);
v___x_3239_ = l_Lean_Server_Ilean_encodeHeader(v_body_3238_);
v___x_3240_ = lean_unsigned_to_nat(0u);
v___x_3241_ = lean_byte_array_size(v___x_3239_);
v___x_3242_ = lean_byte_array_size(v_body_3238_);
v___x_3243_ = 0;
v___x_3244_ = lean_byte_array_copy_slice(v_body_3238_, v___x_3240_, v___x_3239_, v___x_3241_, v___x_3242_, v___x_3243_);
lean_dec_ref(v_body_3238_);
return v___x_3244_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(lean_object* v_xs_3245_, lean_object* v_i_3246_){
_start:
{
lean_object* v___x_3247_; uint8_t v___x_3248_; 
v___x_3247_ = lean_byte_array_size(v_xs_3245_);
v___x_3248_ = lean_nat_dec_lt(v_i_3246_, v___x_3247_);
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0___boxed(lean_object* v_xs_3249_, lean_object* v_i_3250_){
_start:
{
uint8_t v_res_3251_; lean_object* v_r_3252_; 
v_res_3251_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_xs_3249_, v_i_3250_);
lean_dec(v_i_3250_);
lean_dec_ref(v_xs_3249_);
v_r_3252_ = lean_box(v_res_3251_);
return v_r_3252_;
}
}
LEAN_EXPORT uint32_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(lean_object* v_b_3253_, lean_object* v_pos_3254_){
_start:
{
uint32_t v___y_3256_; uint8_t v___y_3257_; uint8_t v___x_3262_; uint32_t v___y_3264_; uint8_t v___y_3265_; uint32_t v___y_3278_; uint8_t v___y_3279_; uint8_t v___y_3292_; uint8_t v___x_3301_; 
v___x_3262_ = 0;
v___x_3301_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3253_, v_pos_3254_);
if (v___x_3301_ == 0)
{
lean_object* v___x_3302_; lean_object* v___x_3303_; uint8_t v___x_3304_; 
v___x_3302_ = lean_box(v___x_3262_);
v___x_3303_ = l_outOfBounds___redArg(v___x_3302_);
lean_dec(v___x_3302_);
v___x_3304_ = lean_unbox(v___x_3303_);
lean_dec(v___x_3303_);
v___y_3292_ = v___x_3304_;
goto v___jp_3291_;
}
else
{
uint8_t v___x_3305_; 
v___x_3305_ = lean_byte_array_fget(v_b_3253_, v_pos_3254_);
v___y_3292_ = v___x_3305_;
goto v___jp_3291_;
}
v___jp_3255_:
{
uint32_t v___x_3258_; uint32_t v___x_3259_; uint32_t v___x_3260_; uint32_t v___x_3261_; 
v___x_3258_ = lean_uint8_to_uint32(v___y_3257_);
v___x_3259_ = 24;
v___x_3260_ = lean_uint32_shift_left(v___x_3258_, v___x_3259_);
v___x_3261_ = lean_uint32_lor(v___y_3256_, v___x_3260_);
return v___x_3261_;
}
v___jp_3263_:
{
uint32_t v___x_3266_; uint32_t v___x_3267_; uint32_t v___x_3268_; uint32_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; uint8_t v___x_3272_; 
v___x_3266_ = lean_uint8_to_uint32(v___y_3265_);
v___x_3267_ = 16;
v___x_3268_ = lean_uint32_shift_left(v___x_3266_, v___x_3267_);
v___x_3269_ = lean_uint32_lor(v___y_3264_, v___x_3268_);
v___x_3270_ = lean_unsigned_to_nat(3u);
v___x_3271_ = lean_nat_add(v_pos_3254_, v___x_3270_);
v___x_3272_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3253_, v___x_3271_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3274_; uint8_t v___x_3275_; 
lean_dec(v___x_3271_);
v___x_3273_ = lean_box(v___x_3262_);
v___x_3274_ = l_outOfBounds___redArg(v___x_3273_);
lean_dec(v___x_3273_);
v___x_3275_ = lean_unbox(v___x_3274_);
lean_dec(v___x_3274_);
v___y_3256_ = v___x_3269_;
v___y_3257_ = v___x_3275_;
goto v___jp_3255_;
}
else
{
uint8_t v___x_3276_; 
v___x_3276_ = lean_byte_array_fget(v_b_3253_, v___x_3271_);
lean_dec(v___x_3271_);
v___y_3256_ = v___x_3269_;
v___y_3257_ = v___x_3276_;
goto v___jp_3255_;
}
}
v___jp_3277_:
{
uint32_t v___x_3280_; uint32_t v___x_3281_; uint32_t v___x_3282_; uint32_t v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; uint8_t v___x_3286_; 
v___x_3280_ = lean_uint8_to_uint32(v___y_3279_);
v___x_3281_ = 8;
v___x_3282_ = lean_uint32_shift_left(v___x_3280_, v___x_3281_);
v___x_3283_ = lean_uint32_lor(v___y_3278_, v___x_3282_);
v___x_3284_ = lean_unsigned_to_nat(2u);
v___x_3285_ = lean_nat_add(v_pos_3254_, v___x_3284_);
v___x_3286_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3253_, v___x_3285_);
if (v___x_3286_ == 0)
{
lean_object* v___x_3287_; lean_object* v___x_3288_; uint8_t v___x_3289_; 
lean_dec(v___x_3285_);
v___x_3287_ = lean_box(v___x_3262_);
v___x_3288_ = l_outOfBounds___redArg(v___x_3287_);
lean_dec(v___x_3287_);
v___x_3289_ = lean_unbox(v___x_3288_);
lean_dec(v___x_3288_);
v___y_3264_ = v___x_3283_;
v___y_3265_ = v___x_3289_;
goto v___jp_3263_;
}
else
{
uint8_t v___x_3290_; 
v___x_3290_ = lean_byte_array_fget(v_b_3253_, v___x_3285_);
lean_dec(v___x_3285_);
v___y_3264_ = v___x_3283_;
v___y_3265_ = v___x_3290_;
goto v___jp_3263_;
}
}
v___jp_3291_:
{
uint32_t v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; uint8_t v___x_3296_; 
v___x_3293_ = lean_uint8_to_uint32(v___y_3292_);
v___x_3294_ = lean_unsigned_to_nat(1u);
v___x_3295_ = lean_nat_add(v_pos_3254_, v___x_3294_);
v___x_3296_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3253_, v___x_3295_);
if (v___x_3296_ == 0)
{
lean_object* v___x_3297_; lean_object* v___x_3298_; uint8_t v___x_3299_; 
lean_dec(v___x_3295_);
v___x_3297_ = lean_box(v___x_3262_);
v___x_3298_ = l_outOfBounds___redArg(v___x_3297_);
lean_dec(v___x_3297_);
v___x_3299_ = lean_unbox(v___x_3298_);
lean_dec(v___x_3298_);
v___y_3278_ = v___x_3293_;
v___y_3279_ = v___x_3299_;
goto v___jp_3277_;
}
else
{
uint8_t v___x_3300_; 
v___x_3300_ = lean_byte_array_fget(v_b_3253_, v___x_3295_);
lean_dec(v___x_3295_);
v___y_3278_ = v___x_3293_;
v___y_3279_ = v___x_3300_;
goto v___jp_3277_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___boxed(lean_object* v_b_3306_, lean_object* v_pos_3307_){
_start:
{
uint32_t v_res_3308_; lean_object* v_r_3309_; 
v_res_3308_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32(v_b_3306_, v_pos_3307_);
lean_dec(v_pos_3307_);
lean_dec_ref(v_b_3306_);
v_r_3309_ = lean_box_uint32(v_res_3308_);
return v_r_3309_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(lean_object* v_b_3310_, lean_object* v_pos_3311_){
_start:
{
uint32_t v___y_3313_; uint64_t v___y_3314_; uint32_t v___y_3315_; uint8_t v___y_3316_; uint8_t v___x_3324_; uint32_t v___y_3326_; uint32_t v___y_3327_; uint32_t v___y_3328_; uint64_t v___y_3329_; lean_object* v___y_3330_; uint8_t v___y_3331_; uint32_t v___y_3343_; uint32_t v___y_3344_; uint32_t v___y_3345_; uint64_t v___y_3346_; uint32_t v___y_3347_; lean_object* v___y_3348_; uint8_t v___y_3349_; uint32_t v___y_3361_; uint32_t v___y_3362_; uint32_t v___y_3363_; uint64_t v___y_3364_; lean_object* v___y_3365_; uint8_t v___y_3366_; uint32_t v___y_3376_; uint32_t v___y_3377_; uint32_t v___y_3378_; uint8_t v___y_3379_; uint32_t v___y_3393_; uint32_t v___y_3394_; uint8_t v___y_3395_; uint32_t v___y_3408_; uint8_t v___y_3409_; uint8_t v___y_3422_; uint8_t v___x_3431_; 
v___x_3324_ = 0;
v___x_3431_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v_pos_3311_);
if (v___x_3431_ == 0)
{
lean_object* v___x_3432_; lean_object* v___x_3433_; uint8_t v___x_3434_; 
v___x_3432_ = lean_box(v___x_3324_);
v___x_3433_ = l_outOfBounds___redArg(v___x_3432_);
lean_dec(v___x_3432_);
v___x_3434_ = lean_unbox(v___x_3433_);
lean_dec(v___x_3433_);
v___y_3422_ = v___x_3434_;
goto v___jp_3421_;
}
else
{
uint8_t v___x_3435_; 
v___x_3435_ = lean_byte_array_fget(v_b_3310_, v_pos_3311_);
v___y_3422_ = v___x_3435_;
goto v___jp_3421_;
}
v___jp_3312_:
{
uint32_t v___x_3317_; uint32_t v___x_3318_; uint32_t v___x_3319_; uint64_t v___x_3320_; uint64_t v___x_3321_; uint64_t v___x_3322_; uint64_t v___x_3323_; 
v___x_3317_ = lean_uint8_to_uint32(v___y_3316_);
v___x_3318_ = lean_uint32_shift_left(v___x_3317_, v___y_3313_);
v___x_3319_ = lean_uint32_lor(v___y_3315_, v___x_3318_);
v___x_3320_ = lean_uint32_to_uint64(v___x_3319_);
v___x_3321_ = 32ULL;
v___x_3322_ = lean_uint64_shift_left(v___x_3320_, v___x_3321_);
v___x_3323_ = lean_uint64_lor(v___y_3314_, v___x_3322_);
return v___x_3323_;
}
v___jp_3325_:
{
uint32_t v___x_3332_; uint32_t v___x_3333_; uint32_t v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; uint8_t v___x_3337_; 
v___x_3332_ = lean_uint8_to_uint32(v___y_3331_);
v___x_3333_ = lean_uint32_shift_left(v___x_3332_, v___y_3326_);
v___x_3334_ = lean_uint32_lor(v___y_3328_, v___x_3333_);
v___x_3335_ = lean_unsigned_to_nat(3u);
v___x_3336_ = lean_nat_add(v___y_3330_, v___x_3335_);
lean_dec(v___y_3330_);
v___x_3337_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3336_);
if (v___x_3337_ == 0)
{
lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; 
lean_dec(v___x_3336_);
v___x_3338_ = lean_box(v___x_3324_);
v___x_3339_ = l_outOfBounds___redArg(v___x_3338_);
lean_dec(v___x_3338_);
v___x_3340_ = lean_unbox(v___x_3339_);
lean_dec(v___x_3339_);
v___y_3313_ = v___y_3327_;
v___y_3314_ = v___y_3329_;
v___y_3315_ = v___x_3334_;
v___y_3316_ = v___x_3340_;
goto v___jp_3312_;
}
else
{
uint8_t v___x_3341_; 
v___x_3341_ = lean_byte_array_fget(v_b_3310_, v___x_3336_);
lean_dec(v___x_3336_);
v___y_3313_ = v___y_3327_;
v___y_3314_ = v___y_3329_;
v___y_3315_ = v___x_3334_;
v___y_3316_ = v___x_3341_;
goto v___jp_3312_;
}
}
v___jp_3342_:
{
uint32_t v___x_3350_; uint32_t v___x_3351_; uint32_t v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v___x_3350_ = lean_uint8_to_uint32(v___y_3349_);
v___x_3351_ = lean_uint32_shift_left(v___x_3350_, v___y_3347_);
v___x_3352_ = lean_uint32_lor(v___y_3345_, v___x_3351_);
v___x_3353_ = lean_unsigned_to_nat(2u);
v___x_3354_ = lean_nat_add(v___y_3348_, v___x_3353_);
v___x_3355_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3354_);
if (v___x_3355_ == 0)
{
lean_object* v___x_3356_; lean_object* v___x_3357_; uint8_t v___x_3358_; 
lean_dec(v___x_3354_);
v___x_3356_ = lean_box(v___x_3324_);
v___x_3357_ = l_outOfBounds___redArg(v___x_3356_);
lean_dec(v___x_3356_);
v___x_3358_ = lean_unbox(v___x_3357_);
lean_dec(v___x_3357_);
v___y_3326_ = v___y_3343_;
v___y_3327_ = v___y_3344_;
v___y_3328_ = v___x_3352_;
v___y_3329_ = v___y_3346_;
v___y_3330_ = v___y_3348_;
v___y_3331_ = v___x_3358_;
goto v___jp_3325_;
}
else
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_byte_array_fget(v_b_3310_, v___x_3354_);
lean_dec(v___x_3354_);
v___y_3326_ = v___y_3343_;
v___y_3327_ = v___y_3344_;
v___y_3328_ = v___x_3352_;
v___y_3329_ = v___y_3346_;
v___y_3330_ = v___y_3348_;
v___y_3331_ = v___x_3359_;
goto v___jp_3325_;
}
}
v___jp_3360_:
{
uint32_t v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; uint8_t v___x_3370_; 
v___x_3367_ = lean_uint8_to_uint32(v___y_3366_);
v___x_3368_ = lean_unsigned_to_nat(1u);
v___x_3369_ = lean_nat_add(v___y_3365_, v___x_3368_);
v___x_3370_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3369_);
if (v___x_3370_ == 0)
{
lean_object* v___x_3371_; lean_object* v___x_3372_; uint8_t v___x_3373_; 
lean_dec(v___x_3369_);
v___x_3371_ = lean_box(v___x_3324_);
v___x_3372_ = l_outOfBounds___redArg(v___x_3371_);
lean_dec(v___x_3371_);
v___x_3373_ = lean_unbox(v___x_3372_);
lean_dec(v___x_3372_);
v___y_3343_ = v___y_3361_;
v___y_3344_ = v___y_3362_;
v___y_3345_ = v___x_3367_;
v___y_3346_ = v___y_3364_;
v___y_3347_ = v___y_3363_;
v___y_3348_ = v___y_3365_;
v___y_3349_ = v___x_3373_;
goto v___jp_3342_;
}
else
{
uint8_t v___x_3374_; 
v___x_3374_ = lean_byte_array_fget(v_b_3310_, v___x_3369_);
lean_dec(v___x_3369_);
v___y_3343_ = v___y_3361_;
v___y_3344_ = v___y_3362_;
v___y_3345_ = v___x_3367_;
v___y_3346_ = v___y_3364_;
v___y_3347_ = v___y_3363_;
v___y_3348_ = v___y_3365_;
v___y_3349_ = v___x_3374_;
goto v___jp_3342_;
}
}
v___jp_3375_:
{
uint32_t v___x_3380_; uint32_t v___x_3381_; uint32_t v___x_3382_; uint32_t v___x_3383_; uint64_t v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; uint8_t v___x_3387_; 
v___x_3380_ = lean_uint8_to_uint32(v___y_3379_);
v___x_3381_ = 24;
v___x_3382_ = lean_uint32_shift_left(v___x_3380_, v___x_3381_);
v___x_3383_ = lean_uint32_lor(v___y_3377_, v___x_3382_);
v___x_3384_ = lean_uint32_to_uint64(v___x_3383_);
v___x_3385_ = lean_unsigned_to_nat(4u);
v___x_3386_ = lean_nat_add(v_pos_3311_, v___x_3385_);
v___x_3387_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3386_);
if (v___x_3387_ == 0)
{
lean_object* v___x_3388_; lean_object* v___x_3389_; uint8_t v___x_3390_; 
v___x_3388_ = lean_box(v___x_3324_);
v___x_3389_ = l_outOfBounds___redArg(v___x_3388_);
lean_dec(v___x_3388_);
v___x_3390_ = lean_unbox(v___x_3389_);
lean_dec(v___x_3389_);
v___y_3361_ = v___y_3376_;
v___y_3362_ = v___x_3381_;
v___y_3363_ = v___y_3378_;
v___y_3364_ = v___x_3384_;
v___y_3365_ = v___x_3386_;
v___y_3366_ = v___x_3390_;
goto v___jp_3360_;
}
else
{
uint8_t v___x_3391_; 
v___x_3391_ = lean_byte_array_fget(v_b_3310_, v___x_3386_);
v___y_3361_ = v___y_3376_;
v___y_3362_ = v___x_3381_;
v___y_3363_ = v___y_3378_;
v___y_3364_ = v___x_3384_;
v___y_3365_ = v___x_3386_;
v___y_3366_ = v___x_3391_;
goto v___jp_3360_;
}
}
v___jp_3392_:
{
uint32_t v___x_3396_; uint32_t v___x_3397_; uint32_t v___x_3398_; uint32_t v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; 
v___x_3396_ = lean_uint8_to_uint32(v___y_3395_);
v___x_3397_ = 16;
v___x_3398_ = lean_uint32_shift_left(v___x_3396_, v___x_3397_);
v___x_3399_ = lean_uint32_lor(v___y_3394_, v___x_3398_);
v___x_3400_ = lean_unsigned_to_nat(3u);
v___x_3401_ = lean_nat_add(v_pos_3311_, v___x_3400_);
v___x_3402_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3401_);
if (v___x_3402_ == 0)
{
lean_object* v___x_3403_; lean_object* v___x_3404_; uint8_t v___x_3405_; 
lean_dec(v___x_3401_);
v___x_3403_ = lean_box(v___x_3324_);
v___x_3404_ = l_outOfBounds___redArg(v___x_3403_);
lean_dec(v___x_3403_);
v___x_3405_ = lean_unbox(v___x_3404_);
lean_dec(v___x_3404_);
v___y_3376_ = v___x_3397_;
v___y_3377_ = v___x_3399_;
v___y_3378_ = v___y_3393_;
v___y_3379_ = v___x_3405_;
goto v___jp_3375_;
}
else
{
uint8_t v___x_3406_; 
v___x_3406_ = lean_byte_array_fget(v_b_3310_, v___x_3401_);
lean_dec(v___x_3401_);
v___y_3376_ = v___x_3397_;
v___y_3377_ = v___x_3399_;
v___y_3378_ = v___y_3393_;
v___y_3379_ = v___x_3406_;
goto v___jp_3375_;
}
}
v___jp_3407_:
{
uint32_t v___x_3410_; uint32_t v___x_3411_; uint32_t v___x_3412_; uint32_t v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; uint8_t v___x_3416_; 
v___x_3410_ = lean_uint8_to_uint32(v___y_3409_);
v___x_3411_ = 8;
v___x_3412_ = lean_uint32_shift_left(v___x_3410_, v___x_3411_);
v___x_3413_ = lean_uint32_lor(v___y_3408_, v___x_3412_);
v___x_3414_ = lean_unsigned_to_nat(2u);
v___x_3415_ = lean_nat_add(v_pos_3311_, v___x_3414_);
v___x_3416_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3415_);
if (v___x_3416_ == 0)
{
lean_object* v___x_3417_; lean_object* v___x_3418_; uint8_t v___x_3419_; 
lean_dec(v___x_3415_);
v___x_3417_ = lean_box(v___x_3324_);
v___x_3418_ = l_outOfBounds___redArg(v___x_3417_);
lean_dec(v___x_3417_);
v___x_3419_ = lean_unbox(v___x_3418_);
lean_dec(v___x_3418_);
v___y_3393_ = v___x_3411_;
v___y_3394_ = v___x_3413_;
v___y_3395_ = v___x_3419_;
goto v___jp_3392_;
}
else
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_byte_array_fget(v_b_3310_, v___x_3415_);
lean_dec(v___x_3415_);
v___y_3393_ = v___x_3411_;
v___y_3394_ = v___x_3413_;
v___y_3395_ = v___x_3420_;
goto v___jp_3392_;
}
}
v___jp_3421_:
{
uint32_t v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3423_ = lean_uint8_to_uint32(v___y_3422_);
v___x_3424_ = lean_unsigned_to_nat(1u);
v___x_3425_ = lean_nat_add(v_pos_3311_, v___x_3424_);
v___x_3426_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3310_, v___x_3425_);
if (v___x_3426_ == 0)
{
lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; 
lean_dec(v___x_3425_);
v___x_3427_ = lean_box(v___x_3324_);
v___x_3428_ = l_outOfBounds___redArg(v___x_3427_);
lean_dec(v___x_3427_);
v___x_3429_ = lean_unbox(v___x_3428_);
lean_dec(v___x_3428_);
v___y_3408_ = v___x_3423_;
v___y_3409_ = v___x_3429_;
goto v___jp_3407_;
}
else
{
uint8_t v___x_3430_; 
v___x_3430_ = lean_byte_array_fget(v_b_3310_, v___x_3425_);
lean_dec(v___x_3425_);
v___y_3408_ = v___x_3423_;
v___y_3409_ = v___x_3430_;
goto v___jp_3407_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64___boxed(lean_object* v_b_3436_, lean_object* v_pos_3437_){
_start:
{
uint64_t v_res_3438_; lean_object* v_r_3439_; 
v_res_3438_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU64(v_b_3436_, v_pos_3437_);
lean_dec(v_pos_3437_);
lean_dec_ref(v_b_3436_);
v_r_3439_ = lean_box_uint64(v_res_3438_);
return v_r_3439_;
}
}
static lean_object* _init_l_Lean_Server_Ilean_decodeHeader___closed__0(void){
_start:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3440_ = l_Lean_Server_Ilean_magic;
v___x_3441_ = lean_byte_array_size(v___x_3440_);
return v___x_3441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader(lean_object* v_b_3446_){
_start:
{
uint64_t v___y_3448_; uint64_t v___y_3449_; uint32_t v___y_3450_; uint32_t v___y_3451_; uint64_t v___y_3452_; uint32_t v___y_3453_; uint8_t v___y_3454_; lean_object* v___x_3463_; lean_object* v___x_3464_; uint8_t v___x_3465_; 
v___x_3463_ = lean_byte_array_size(v_b_3446_);
v___x_3464_ = lean_unsigned_to_nat(32u);
v___x_3465_ = lean_nat_dec_lt(v___x_3463_, v___x_3464_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; uint8_t v___x_3470_; 
v___x_3466_ = lean_unsigned_to_nat(0u);
v___x_3467_ = l_Lean_Server_Ilean_magic;
v___x_3468_ = lean_obj_once(&l_Lean_Server_Ilean_decodeHeader___closed__0, &l_Lean_Server_Ilean_decodeHeader___closed__0_once, _init_l_Lean_Server_Ilean_decodeHeader___closed__0);
v___x_3469_ = l_ByteArray_extract(v_b_3446_, v___x_3466_, v___x_3468_);
v___x_3470_ = lean_sarray_dec_eq(v___x_3469_, v___x_3467_);
lean_dec_ref(v___x_3469_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; 
v___x_3471_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__1));
return v___x_3471_;
}
else
{
lean_object* v___x_3472_; uint8_t v___x_3473_; uint64_t v___y_3475_; uint64_t v___y_3476_; uint32_t v___y_3477_; uint32_t v___y_3478_; uint32_t v___y_3479_; uint64_t v___y_3480_; uint32_t v___y_3481_; uint8_t v___y_3482_; uint64_t v___y_3493_; uint64_t v___y_3494_; uint32_t v___y_3495_; uint32_t v___y_3496_; uint32_t v___y_3497_; uint32_t v___y_3498_; uint64_t v___y_3499_; uint32_t v___y_3500_; uint8_t v___y_3501_; uint64_t v___y_3512_; uint64_t v___y_3513_; uint32_t v___y_3514_; uint32_t v___y_3515_; uint32_t v___y_3516_; uint32_t v___y_3517_; uint64_t v___y_3518_; uint8_t v___y_3519_; uint64_t v___y_3528_; uint64_t v___y_3529_; uint32_t v___y_3530_; uint32_t v___y_3531_; uint32_t v___y_3532_; uint32_t v___y_3533_; uint32_t v___y_3534_; uint8_t v___y_3535_; uint64_t v___y_3547_; uint64_t v___y_3548_; uint32_t v___y_3549_; uint32_t v___y_3550_; uint32_t v___y_3551_; uint32_t v___y_3552_; uint32_t v___y_3553_; uint8_t v___y_3554_; uint64_t v___y_3565_; uint64_t v___y_3566_; uint32_t v___y_3567_; uint32_t v___y_3568_; uint32_t v___y_3569_; uint32_t v___y_3570_; uint32_t v___y_3571_; uint8_t v___y_3572_; uint64_t v___y_3583_; uint64_t v___y_3584_; uint32_t v___y_3585_; uint32_t v___y_3586_; uint32_t v___y_3587_; uint32_t v___y_3588_; uint8_t v___y_3589_; uint32_t v___y_3598_; uint32_t v___y_3599_; uint64_t v___y_3600_; uint32_t v___y_3601_; uint32_t v___y_3602_; uint32_t v___y_3603_; uint8_t v___y_3604_; uint32_t v___y_3619_; uint64_t v___y_3620_; uint32_t v___y_3621_; uint32_t v___y_3622_; uint32_t v___y_3623_; uint32_t v___y_3624_; uint8_t v___y_3625_; uint32_t v___y_3636_; uint32_t v___y_3637_; uint32_t v___y_3638_; uint64_t v___y_3639_; uint32_t v___y_3640_; uint32_t v___y_3641_; uint8_t v___y_3642_; uint32_t v___y_3653_; uint64_t v___y_3654_; uint32_t v___y_3655_; uint32_t v___y_3656_; uint32_t v___y_3657_; uint8_t v___y_3658_; uint32_t v___y_3667_; uint32_t v___y_3668_; uint32_t v___y_3669_; uint32_t v___y_3670_; uint32_t v___y_3671_; uint8_t v___y_3672_; uint32_t v___y_3684_; uint32_t v___y_3685_; uint32_t v___y_3686_; uint32_t v___y_3687_; uint32_t v___y_3688_; uint8_t v___y_3689_; uint32_t v___y_3700_; uint32_t v___y_3701_; uint32_t v___y_3702_; uint32_t v___y_3703_; uint32_t v___y_3704_; uint8_t v___y_3705_; uint32_t v___y_3716_; uint32_t v___y_3717_; uint32_t v___y_3718_; uint32_t v___y_3719_; uint8_t v___y_3720_; uint32_t v___y_3729_; uint32_t v___y_3730_; uint32_t v___y_3731_; uint8_t v___y_3732_; uint32_t v___y_3748_; uint32_t v___y_3749_; uint8_t v___y_3750_; uint32_t v___y_3762_; uint8_t v___y_3763_; uint8_t v___y_3775_; uint8_t v___x_3783_; 
v___x_3472_ = lean_unsigned_to_nat(8u);
v___x_3473_ = 0;
v___x_3783_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3472_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; lean_object* v___x_3785_; uint8_t v___x_3786_; 
v___x_3784_ = lean_box(v___x_3473_);
v___x_3785_ = l_outOfBounds___redArg(v___x_3784_);
lean_dec(v___x_3784_);
v___x_3786_ = lean_unbox(v___x_3785_);
lean_dec(v___x_3785_);
v___y_3775_ = v___x_3786_;
goto v___jp_3774_;
}
else
{
uint8_t v___x_3787_; 
v___x_3787_ = lean_byte_array_fget(v_b_3446_, v___x_3472_);
v___y_3775_ = v___x_3787_;
goto v___jp_3774_;
}
v___jp_3474_:
{
uint32_t v___x_3483_; uint32_t v___x_3484_; uint32_t v___x_3485_; lean_object* v___x_3486_; uint8_t v___x_3487_; 
v___x_3483_ = lean_uint8_to_uint32(v___y_3482_);
v___x_3484_ = lean_uint32_shift_left(v___x_3483_, v___y_3477_);
v___x_3485_ = lean_uint32_lor(v___y_3481_, v___x_3484_);
v___x_3486_ = lean_unsigned_to_nat(31u);
v___x_3487_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3486_);
if (v___x_3487_ == 0)
{
lean_object* v___x_3488_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
v___x_3488_ = lean_box(v___x_3473_);
v___x_3489_ = l_outOfBounds___redArg(v___x_3488_);
lean_dec(v___x_3488_);
v___x_3490_ = lean_unbox(v___x_3489_);
lean_dec(v___x_3489_);
v___y_3448_ = v___y_3475_;
v___y_3449_ = v___y_3476_;
v___y_3450_ = v___x_3485_;
v___y_3451_ = v___y_3478_;
v___y_3452_ = v___y_3480_;
v___y_3453_ = v___y_3479_;
v___y_3454_ = v___x_3490_;
goto v___jp_3447_;
}
else
{
uint8_t v___x_3491_; 
v___x_3491_ = lean_byte_array_fget(v_b_3446_, v___x_3486_);
v___y_3448_ = v___y_3475_;
v___y_3449_ = v___y_3476_;
v___y_3450_ = v___x_3485_;
v___y_3451_ = v___y_3478_;
v___y_3452_ = v___y_3480_;
v___y_3453_ = v___y_3479_;
v___y_3454_ = v___x_3491_;
goto v___jp_3447_;
}
}
v___jp_3492_:
{
uint32_t v___x_3502_; uint32_t v___x_3503_; uint32_t v___x_3504_; lean_object* v___x_3505_; uint8_t v___x_3506_; 
v___x_3502_ = lean_uint8_to_uint32(v___y_3501_);
v___x_3503_ = lean_uint32_shift_left(v___x_3502_, v___y_3498_);
v___x_3504_ = lean_uint32_lor(v___y_3497_, v___x_3503_);
v___x_3505_ = lean_unsigned_to_nat(30u);
v___x_3506_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3505_);
if (v___x_3506_ == 0)
{
lean_object* v___x_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3507_ = lean_box(v___x_3473_);
v___x_3508_ = l_outOfBounds___redArg(v___x_3507_);
lean_dec(v___x_3507_);
v___x_3509_ = lean_unbox(v___x_3508_);
lean_dec(v___x_3508_);
v___y_3475_ = v___y_3493_;
v___y_3476_ = v___y_3494_;
v___y_3477_ = v___y_3495_;
v___y_3478_ = v___y_3496_;
v___y_3479_ = v___y_3500_;
v___y_3480_ = v___y_3499_;
v___y_3481_ = v___x_3504_;
v___y_3482_ = v___x_3509_;
goto v___jp_3474_;
}
else
{
uint8_t v___x_3510_; 
v___x_3510_ = lean_byte_array_fget(v_b_3446_, v___x_3505_);
v___y_3475_ = v___y_3493_;
v___y_3476_ = v___y_3494_;
v___y_3477_ = v___y_3495_;
v___y_3478_ = v___y_3496_;
v___y_3479_ = v___y_3500_;
v___y_3480_ = v___y_3499_;
v___y_3481_ = v___x_3504_;
v___y_3482_ = v___x_3510_;
goto v___jp_3474_;
}
}
v___jp_3511_:
{
uint32_t v___x_3520_; lean_object* v___x_3521_; uint8_t v___x_3522_; 
v___x_3520_ = lean_uint8_to_uint32(v___y_3519_);
v___x_3521_ = lean_unsigned_to_nat(29u);
v___x_3522_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3521_);
if (v___x_3522_ == 0)
{
lean_object* v___x_3523_; lean_object* v___x_3524_; uint8_t v___x_3525_; 
v___x_3523_ = lean_box(v___x_3473_);
v___x_3524_ = l_outOfBounds___redArg(v___x_3523_);
lean_dec(v___x_3523_);
v___x_3525_ = lean_unbox(v___x_3524_);
lean_dec(v___x_3524_);
v___y_3493_ = v___y_3512_;
v___y_3494_ = v___y_3513_;
v___y_3495_ = v___y_3514_;
v___y_3496_ = v___y_3515_;
v___y_3497_ = v___x_3520_;
v___y_3498_ = v___y_3516_;
v___y_3499_ = v___y_3518_;
v___y_3500_ = v___y_3517_;
v___y_3501_ = v___x_3525_;
goto v___jp_3492_;
}
else
{
uint8_t v___x_3526_; 
v___x_3526_ = lean_byte_array_fget(v_b_3446_, v___x_3521_);
v___y_3493_ = v___y_3512_;
v___y_3494_ = v___y_3513_;
v___y_3495_ = v___y_3514_;
v___y_3496_ = v___y_3515_;
v___y_3497_ = v___x_3520_;
v___y_3498_ = v___y_3516_;
v___y_3499_ = v___y_3518_;
v___y_3500_ = v___y_3517_;
v___y_3501_ = v___x_3526_;
goto v___jp_3492_;
}
}
v___jp_3527_:
{
uint32_t v___x_3536_; uint32_t v___x_3537_; uint32_t v___x_3538_; uint64_t v___x_3539_; lean_object* v___x_3540_; uint8_t v___x_3541_; 
v___x_3536_ = lean_uint8_to_uint32(v___y_3535_);
v___x_3537_ = lean_uint32_shift_left(v___x_3536_, v___y_3534_);
v___x_3538_ = lean_uint32_lor(v___y_3531_, v___x_3537_);
v___x_3539_ = lean_uint32_to_uint64(v___x_3538_);
v___x_3540_ = lean_unsigned_to_nat(28u);
v___x_3541_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3540_);
if (v___x_3541_ == 0)
{
lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; 
v___x_3542_ = lean_box(v___x_3473_);
v___x_3543_ = l_outOfBounds___redArg(v___x_3542_);
lean_dec(v___x_3542_);
v___x_3544_ = lean_unbox(v___x_3543_);
lean_dec(v___x_3543_);
v___y_3512_ = v___y_3528_;
v___y_3513_ = v___y_3529_;
v___y_3514_ = v___y_3530_;
v___y_3515_ = v___y_3532_;
v___y_3516_ = v___y_3533_;
v___y_3517_ = v___y_3534_;
v___y_3518_ = v___x_3539_;
v___y_3519_ = v___x_3544_;
goto v___jp_3511_;
}
else
{
uint8_t v___x_3545_; 
v___x_3545_ = lean_byte_array_fget(v_b_3446_, v___x_3540_);
v___y_3512_ = v___y_3528_;
v___y_3513_ = v___y_3529_;
v___y_3514_ = v___y_3530_;
v___y_3515_ = v___y_3532_;
v___y_3516_ = v___y_3533_;
v___y_3517_ = v___y_3534_;
v___y_3518_ = v___x_3539_;
v___y_3519_ = v___x_3545_;
goto v___jp_3511_;
}
}
v___jp_3546_:
{
uint32_t v___x_3555_; uint32_t v___x_3556_; uint32_t v___x_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; 
v___x_3555_ = lean_uint8_to_uint32(v___y_3554_);
v___x_3556_ = lean_uint32_shift_left(v___x_3555_, v___y_3549_);
v___x_3557_ = lean_uint32_lor(v___y_3553_, v___x_3556_);
v___x_3558_ = lean_unsigned_to_nat(27u);
v___x_3559_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3558_);
if (v___x_3559_ == 0)
{
lean_object* v___x_3560_; lean_object* v___x_3561_; uint8_t v___x_3562_; 
v___x_3560_ = lean_box(v___x_3473_);
v___x_3561_ = l_outOfBounds___redArg(v___x_3560_);
lean_dec(v___x_3560_);
v___x_3562_ = lean_unbox(v___x_3561_);
lean_dec(v___x_3561_);
v___y_3528_ = v___y_3547_;
v___y_3529_ = v___y_3548_;
v___y_3530_ = v___y_3549_;
v___y_3531_ = v___x_3557_;
v___y_3532_ = v___y_3550_;
v___y_3533_ = v___y_3551_;
v___y_3534_ = v___y_3552_;
v___y_3535_ = v___x_3562_;
goto v___jp_3527_;
}
else
{
uint8_t v___x_3563_; 
v___x_3563_ = lean_byte_array_fget(v_b_3446_, v___x_3558_);
v___y_3528_ = v___y_3547_;
v___y_3529_ = v___y_3548_;
v___y_3530_ = v___y_3549_;
v___y_3531_ = v___x_3557_;
v___y_3532_ = v___y_3550_;
v___y_3533_ = v___y_3551_;
v___y_3534_ = v___y_3552_;
v___y_3535_ = v___x_3563_;
goto v___jp_3527_;
}
}
v___jp_3564_:
{
uint32_t v___x_3573_; uint32_t v___x_3574_; uint32_t v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; 
v___x_3573_ = lean_uint8_to_uint32(v___y_3572_);
v___x_3574_ = lean_uint32_shift_left(v___x_3573_, v___y_3570_);
v___x_3575_ = lean_uint32_lor(v___y_3569_, v___x_3574_);
v___x_3576_ = lean_unsigned_to_nat(26u);
v___x_3577_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3576_);
if (v___x_3577_ == 0)
{
lean_object* v___x_3578_; lean_object* v___x_3579_; uint8_t v___x_3580_; 
v___x_3578_ = lean_box(v___x_3473_);
v___x_3579_ = l_outOfBounds___redArg(v___x_3578_);
lean_dec(v___x_3578_);
v___x_3580_ = lean_unbox(v___x_3579_);
lean_dec(v___x_3579_);
v___y_3547_ = v___y_3565_;
v___y_3548_ = v___y_3566_;
v___y_3549_ = v___y_3567_;
v___y_3550_ = v___y_3568_;
v___y_3551_ = v___y_3570_;
v___y_3552_ = v___y_3571_;
v___y_3553_ = v___x_3575_;
v___y_3554_ = v___x_3580_;
goto v___jp_3546_;
}
else
{
uint8_t v___x_3581_; 
v___x_3581_ = lean_byte_array_fget(v_b_3446_, v___x_3576_);
v___y_3547_ = v___y_3565_;
v___y_3548_ = v___y_3566_;
v___y_3549_ = v___y_3567_;
v___y_3550_ = v___y_3568_;
v___y_3551_ = v___y_3570_;
v___y_3552_ = v___y_3571_;
v___y_3553_ = v___x_3575_;
v___y_3554_ = v___x_3581_;
goto v___jp_3546_;
}
}
v___jp_3582_:
{
uint32_t v___x_3590_; lean_object* v___x_3591_; uint8_t v___x_3592_; 
v___x_3590_ = lean_uint8_to_uint32(v___y_3589_);
v___x_3591_ = lean_unsigned_to_nat(25u);
v___x_3592_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3591_);
if (v___x_3592_ == 0)
{
lean_object* v___x_3593_; lean_object* v___x_3594_; uint8_t v___x_3595_; 
v___x_3593_ = lean_box(v___x_3473_);
v___x_3594_ = l_outOfBounds___redArg(v___x_3593_);
lean_dec(v___x_3593_);
v___x_3595_ = lean_unbox(v___x_3594_);
lean_dec(v___x_3594_);
v___y_3565_ = v___y_3583_;
v___y_3566_ = v___y_3584_;
v___y_3567_ = v___y_3585_;
v___y_3568_ = v___y_3586_;
v___y_3569_ = v___x_3590_;
v___y_3570_ = v___y_3587_;
v___y_3571_ = v___y_3588_;
v___y_3572_ = v___x_3595_;
goto v___jp_3564_;
}
else
{
uint8_t v___x_3596_; 
v___x_3596_ = lean_byte_array_fget(v_b_3446_, v___x_3591_);
v___y_3565_ = v___y_3583_;
v___y_3566_ = v___y_3584_;
v___y_3567_ = v___y_3585_;
v___y_3568_ = v___y_3586_;
v___y_3569_ = v___x_3590_;
v___y_3570_ = v___y_3587_;
v___y_3571_ = v___y_3588_;
v___y_3572_ = v___x_3596_;
goto v___jp_3564_;
}
}
v___jp_3597_:
{
uint32_t v___x_3605_; uint32_t v___x_3606_; uint32_t v___x_3607_; uint64_t v___x_3608_; uint64_t v___x_3609_; uint64_t v___x_3610_; uint64_t v___x_3611_; lean_object* v___x_3612_; uint8_t v___x_3613_; 
v___x_3605_ = lean_uint8_to_uint32(v___y_3604_);
v___x_3606_ = lean_uint32_shift_left(v___x_3605_, v___y_3602_);
v___x_3607_ = lean_uint32_lor(v___y_3603_, v___x_3606_);
v___x_3608_ = lean_uint32_to_uint64(v___x_3607_);
v___x_3609_ = 32ULL;
v___x_3610_ = lean_uint64_shift_left(v___x_3608_, v___x_3609_);
v___x_3611_ = lean_uint64_lor(v___y_3600_, v___x_3610_);
v___x_3612_ = lean_unsigned_to_nat(24u);
v___x_3613_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3612_);
if (v___x_3613_ == 0)
{
lean_object* v___x_3614_; lean_object* v___x_3615_; uint8_t v___x_3616_; 
v___x_3614_ = lean_box(v___x_3473_);
v___x_3615_ = l_outOfBounds___redArg(v___x_3614_);
lean_dec(v___x_3614_);
v___x_3616_ = lean_unbox(v___x_3615_);
lean_dec(v___x_3615_);
v___y_3583_ = v___x_3609_;
v___y_3584_ = v___x_3611_;
v___y_3585_ = v___y_3598_;
v___y_3586_ = v___y_3599_;
v___y_3587_ = v___y_3601_;
v___y_3588_ = v___y_3602_;
v___y_3589_ = v___x_3616_;
goto v___jp_3582_;
}
else
{
uint8_t v___x_3617_; 
v___x_3617_ = lean_byte_array_fget(v_b_3446_, v___x_3612_);
v___y_3583_ = v___x_3609_;
v___y_3584_ = v___x_3611_;
v___y_3585_ = v___y_3598_;
v___y_3586_ = v___y_3599_;
v___y_3587_ = v___y_3601_;
v___y_3588_ = v___y_3602_;
v___y_3589_ = v___x_3617_;
goto v___jp_3582_;
}
}
v___jp_3618_:
{
uint32_t v___x_3626_; uint32_t v___x_3627_; uint32_t v___x_3628_; lean_object* v___x_3629_; uint8_t v___x_3630_; 
v___x_3626_ = lean_uint8_to_uint32(v___y_3625_);
v___x_3627_ = lean_uint32_shift_left(v___x_3626_, v___y_3619_);
v___x_3628_ = lean_uint32_lor(v___y_3624_, v___x_3627_);
v___x_3629_ = lean_unsigned_to_nat(23u);
v___x_3630_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3629_);
if (v___x_3630_ == 0)
{
lean_object* v___x_3631_; lean_object* v___x_3632_; uint8_t v___x_3633_; 
v___x_3631_ = lean_box(v___x_3473_);
v___x_3632_ = l_outOfBounds___redArg(v___x_3631_);
lean_dec(v___x_3631_);
v___x_3633_ = lean_unbox(v___x_3632_);
lean_dec(v___x_3632_);
v___y_3598_ = v___y_3619_;
v___y_3599_ = v___y_3621_;
v___y_3600_ = v___y_3620_;
v___y_3601_ = v___y_3622_;
v___y_3602_ = v___y_3623_;
v___y_3603_ = v___x_3628_;
v___y_3604_ = v___x_3633_;
goto v___jp_3597_;
}
else
{
uint8_t v___x_3634_; 
v___x_3634_ = lean_byte_array_fget(v_b_3446_, v___x_3629_);
v___y_3598_ = v___y_3619_;
v___y_3599_ = v___y_3621_;
v___y_3600_ = v___y_3620_;
v___y_3601_ = v___y_3622_;
v___y_3602_ = v___y_3623_;
v___y_3603_ = v___x_3628_;
v___y_3604_ = v___x_3634_;
goto v___jp_3597_;
}
}
v___jp_3635_:
{
uint32_t v___x_3643_; uint32_t v___x_3644_; uint32_t v___x_3645_; lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___x_3643_ = lean_uint8_to_uint32(v___y_3642_);
v___x_3644_ = lean_uint32_shift_left(v___x_3643_, v___y_3640_);
v___x_3645_ = lean_uint32_lor(v___y_3636_, v___x_3644_);
v___x_3646_ = lean_unsigned_to_nat(22u);
v___x_3647_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3646_);
if (v___x_3647_ == 0)
{
lean_object* v___x_3648_; lean_object* v___x_3649_; uint8_t v___x_3650_; 
v___x_3648_ = lean_box(v___x_3473_);
v___x_3649_ = l_outOfBounds___redArg(v___x_3648_);
lean_dec(v___x_3648_);
v___x_3650_ = lean_unbox(v___x_3649_);
lean_dec(v___x_3649_);
v___y_3619_ = v___y_3637_;
v___y_3620_ = v___y_3639_;
v___y_3621_ = v___y_3638_;
v___y_3622_ = v___y_3640_;
v___y_3623_ = v___y_3641_;
v___y_3624_ = v___x_3645_;
v___y_3625_ = v___x_3650_;
goto v___jp_3618_;
}
else
{
uint8_t v___x_3651_; 
v___x_3651_ = lean_byte_array_fget(v_b_3446_, v___x_3646_);
v___y_3619_ = v___y_3637_;
v___y_3620_ = v___y_3639_;
v___y_3621_ = v___y_3638_;
v___y_3622_ = v___y_3640_;
v___y_3623_ = v___y_3641_;
v___y_3624_ = v___x_3645_;
v___y_3625_ = v___x_3651_;
goto v___jp_3618_;
}
}
v___jp_3652_:
{
uint32_t v___x_3659_; lean_object* v___x_3660_; uint8_t v___x_3661_; 
v___x_3659_ = lean_uint8_to_uint32(v___y_3658_);
v___x_3660_ = lean_unsigned_to_nat(21u);
v___x_3661_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3660_);
if (v___x_3661_ == 0)
{
lean_object* v___x_3662_; lean_object* v___x_3663_; uint8_t v___x_3664_; 
v___x_3662_ = lean_box(v___x_3473_);
v___x_3663_ = l_outOfBounds___redArg(v___x_3662_);
lean_dec(v___x_3662_);
v___x_3664_ = lean_unbox(v___x_3663_);
lean_dec(v___x_3663_);
v___y_3636_ = v___x_3659_;
v___y_3637_ = v___y_3653_;
v___y_3638_ = v___y_3655_;
v___y_3639_ = v___y_3654_;
v___y_3640_ = v___y_3656_;
v___y_3641_ = v___y_3657_;
v___y_3642_ = v___x_3664_;
goto v___jp_3635_;
}
else
{
uint8_t v___x_3665_; 
v___x_3665_ = lean_byte_array_fget(v_b_3446_, v___x_3660_);
v___y_3636_ = v___x_3659_;
v___y_3637_ = v___y_3653_;
v___y_3638_ = v___y_3655_;
v___y_3639_ = v___y_3654_;
v___y_3640_ = v___y_3656_;
v___y_3641_ = v___y_3657_;
v___y_3642_ = v___x_3665_;
goto v___jp_3635_;
}
}
v___jp_3666_:
{
uint32_t v___x_3673_; uint32_t v___x_3674_; uint32_t v___x_3675_; uint64_t v___x_3676_; lean_object* v___x_3677_; uint8_t v___x_3678_; 
v___x_3673_ = lean_uint8_to_uint32(v___y_3672_);
v___x_3674_ = lean_uint32_shift_left(v___x_3673_, v___y_3670_);
v___x_3675_ = lean_uint32_lor(v___y_3671_, v___x_3674_);
v___x_3676_ = lean_uint32_to_uint64(v___x_3675_);
v___x_3677_ = lean_unsigned_to_nat(20u);
v___x_3678_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3677_);
if (v___x_3678_ == 0)
{
lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v___x_3679_ = lean_box(v___x_3473_);
v___x_3680_ = l_outOfBounds___redArg(v___x_3679_);
lean_dec(v___x_3679_);
v___x_3681_ = lean_unbox(v___x_3680_);
lean_dec(v___x_3680_);
v___y_3653_ = v___y_3667_;
v___y_3654_ = v___x_3676_;
v___y_3655_ = v___y_3668_;
v___y_3656_ = v___y_3669_;
v___y_3657_ = v___y_3670_;
v___y_3658_ = v___x_3681_;
goto v___jp_3652_;
}
else
{
uint8_t v___x_3682_; 
v___x_3682_ = lean_byte_array_fget(v_b_3446_, v___x_3677_);
v___y_3653_ = v___y_3667_;
v___y_3654_ = v___x_3676_;
v___y_3655_ = v___y_3668_;
v___y_3656_ = v___y_3669_;
v___y_3657_ = v___y_3670_;
v___y_3658_ = v___x_3682_;
goto v___jp_3652_;
}
}
v___jp_3683_:
{
uint32_t v___x_3690_; uint32_t v___x_3691_; uint32_t v___x_3692_; lean_object* v___x_3693_; uint8_t v___x_3694_; 
v___x_3690_ = lean_uint8_to_uint32(v___y_3689_);
v___x_3691_ = lean_uint32_shift_left(v___x_3690_, v___y_3684_);
v___x_3692_ = lean_uint32_lor(v___y_3685_, v___x_3691_);
v___x_3693_ = lean_unsigned_to_nat(19u);
v___x_3694_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3693_);
if (v___x_3694_ == 0)
{
lean_object* v___x_3695_; lean_object* v___x_3696_; uint8_t v___x_3697_; 
v___x_3695_ = lean_box(v___x_3473_);
v___x_3696_ = l_outOfBounds___redArg(v___x_3695_);
lean_dec(v___x_3695_);
v___x_3697_ = lean_unbox(v___x_3696_);
lean_dec(v___x_3696_);
v___y_3667_ = v___y_3684_;
v___y_3668_ = v___y_3686_;
v___y_3669_ = v___y_3687_;
v___y_3670_ = v___y_3688_;
v___y_3671_ = v___x_3692_;
v___y_3672_ = v___x_3697_;
goto v___jp_3666_;
}
else
{
uint8_t v___x_3698_; 
v___x_3698_ = lean_byte_array_fget(v_b_3446_, v___x_3693_);
v___y_3667_ = v___y_3684_;
v___y_3668_ = v___y_3686_;
v___y_3669_ = v___y_3687_;
v___y_3670_ = v___y_3688_;
v___y_3671_ = v___x_3692_;
v___y_3672_ = v___x_3698_;
goto v___jp_3666_;
}
}
v___jp_3699_:
{
uint32_t v___x_3706_; uint32_t v___x_3707_; uint32_t v___x_3708_; lean_object* v___x_3709_; uint8_t v___x_3710_; 
v___x_3706_ = lean_uint8_to_uint32(v___y_3705_);
v___x_3707_ = lean_uint32_shift_left(v___x_3706_, v___y_3703_);
v___x_3708_ = lean_uint32_lor(v___y_3700_, v___x_3707_);
v___x_3709_ = lean_unsigned_to_nat(18u);
v___x_3710_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3709_);
if (v___x_3710_ == 0)
{
lean_object* v___x_3711_; lean_object* v___x_3712_; uint8_t v___x_3713_; 
v___x_3711_ = lean_box(v___x_3473_);
v___x_3712_ = l_outOfBounds___redArg(v___x_3711_);
lean_dec(v___x_3711_);
v___x_3713_ = lean_unbox(v___x_3712_);
lean_dec(v___x_3712_);
v___y_3684_ = v___y_3701_;
v___y_3685_ = v___x_3708_;
v___y_3686_ = v___y_3702_;
v___y_3687_ = v___y_3703_;
v___y_3688_ = v___y_3704_;
v___y_3689_ = v___x_3713_;
goto v___jp_3683_;
}
else
{
uint8_t v___x_3714_; 
v___x_3714_ = lean_byte_array_fget(v_b_3446_, v___x_3709_);
v___y_3684_ = v___y_3701_;
v___y_3685_ = v___x_3708_;
v___y_3686_ = v___y_3702_;
v___y_3687_ = v___y_3703_;
v___y_3688_ = v___y_3704_;
v___y_3689_ = v___x_3714_;
goto v___jp_3683_;
}
}
v___jp_3715_:
{
uint32_t v___x_3721_; lean_object* v___x_3722_; uint8_t v___x_3723_; 
v___x_3721_ = lean_uint8_to_uint32(v___y_3720_);
v___x_3722_ = lean_unsigned_to_nat(17u);
v___x_3723_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3722_);
if (v___x_3723_ == 0)
{
lean_object* v___x_3724_; lean_object* v___x_3725_; uint8_t v___x_3726_; 
v___x_3724_ = lean_box(v___x_3473_);
v___x_3725_ = l_outOfBounds___redArg(v___x_3724_);
lean_dec(v___x_3724_);
v___x_3726_ = lean_unbox(v___x_3725_);
lean_dec(v___x_3725_);
v___y_3700_ = v___x_3721_;
v___y_3701_ = v___y_3716_;
v___y_3702_ = v___y_3717_;
v___y_3703_ = v___y_3718_;
v___y_3704_ = v___y_3719_;
v___y_3705_ = v___x_3726_;
goto v___jp_3699_;
}
else
{
uint8_t v___x_3727_; 
v___x_3727_ = lean_byte_array_fget(v_b_3446_, v___x_3722_);
v___y_3700_ = v___x_3721_;
v___y_3701_ = v___y_3716_;
v___y_3702_ = v___y_3717_;
v___y_3703_ = v___y_3718_;
v___y_3704_ = v___y_3719_;
v___y_3705_ = v___x_3727_;
goto v___jp_3699_;
}
}
v___jp_3728_:
{
uint32_t v___x_3733_; uint32_t v___x_3734_; uint32_t v___x_3735_; uint32_t v___x_3736_; uint32_t v___x_3737_; uint8_t v___x_3738_; 
v___x_3733_ = lean_uint8_to_uint32(v___y_3732_);
v___x_3734_ = 24;
v___x_3735_ = lean_uint32_shift_left(v___x_3733_, v___x_3734_);
v___x_3736_ = lean_uint32_lor(v___y_3729_, v___x_3735_);
v___x_3737_ = 7;
v___x_3738_ = lean_uint32_dec_eq(v___x_3736_, v___x_3737_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; lean_object* v___x_3740_; 
v___x_3739_ = lean_alloc_ctor(1, 0, 4);
lean_ctor_set_uint32(v___x_3739_, 0, v___x_3736_);
v___x_3740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3740_, 0, v___x_3739_);
return v___x_3740_;
}
else
{
lean_object* v___x_3741_; uint8_t v___x_3742_; 
v___x_3741_ = lean_unsigned_to_nat(16u);
v___x_3742_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3741_);
if (v___x_3742_ == 0)
{
lean_object* v___x_3743_; lean_object* v___x_3744_; uint8_t v___x_3745_; 
v___x_3743_ = lean_box(v___x_3473_);
v___x_3744_ = l_outOfBounds___redArg(v___x_3743_);
lean_dec(v___x_3743_);
v___x_3745_ = lean_unbox(v___x_3744_);
lean_dec(v___x_3744_);
v___y_3716_ = v___y_3730_;
v___y_3717_ = v___x_3736_;
v___y_3718_ = v___y_3731_;
v___y_3719_ = v___x_3734_;
v___y_3720_ = v___x_3745_;
goto v___jp_3715_;
}
else
{
uint8_t v___x_3746_; 
v___x_3746_ = lean_byte_array_fget(v_b_3446_, v___x_3741_);
v___y_3716_ = v___y_3730_;
v___y_3717_ = v___x_3736_;
v___y_3718_ = v___y_3731_;
v___y_3719_ = v___x_3734_;
v___y_3720_ = v___x_3746_;
goto v___jp_3715_;
}
}
}
v___jp_3747_:
{
uint32_t v___x_3751_; uint32_t v___x_3752_; uint32_t v___x_3753_; uint32_t v___x_3754_; lean_object* v___x_3755_; uint8_t v___x_3756_; 
v___x_3751_ = lean_uint8_to_uint32(v___y_3750_);
v___x_3752_ = 16;
v___x_3753_ = lean_uint32_shift_left(v___x_3751_, v___x_3752_);
v___x_3754_ = lean_uint32_lor(v___y_3749_, v___x_3753_);
v___x_3755_ = lean_unsigned_to_nat(11u);
v___x_3756_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3755_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v___x_3757_ = lean_box(v___x_3473_);
v___x_3758_ = l_outOfBounds___redArg(v___x_3757_);
lean_dec(v___x_3757_);
v___x_3759_ = lean_unbox(v___x_3758_);
lean_dec(v___x_3758_);
v___y_3729_ = v___x_3754_;
v___y_3730_ = v___x_3752_;
v___y_3731_ = v___y_3748_;
v___y_3732_ = v___x_3759_;
goto v___jp_3728_;
}
else
{
uint8_t v___x_3760_; 
v___x_3760_ = lean_byte_array_fget(v_b_3446_, v___x_3755_);
v___y_3729_ = v___x_3754_;
v___y_3730_ = v___x_3752_;
v___y_3731_ = v___y_3748_;
v___y_3732_ = v___x_3760_;
goto v___jp_3728_;
}
}
v___jp_3761_:
{
uint32_t v___x_3764_; uint32_t v___x_3765_; uint32_t v___x_3766_; uint32_t v___x_3767_; lean_object* v___x_3768_; uint8_t v___x_3769_; 
v___x_3764_ = lean_uint8_to_uint32(v___y_3763_);
v___x_3765_ = 8;
v___x_3766_ = lean_uint32_shift_left(v___x_3764_, v___x_3765_);
v___x_3767_ = lean_uint32_lor(v___y_3762_, v___x_3766_);
v___x_3768_ = lean_unsigned_to_nat(10u);
v___x_3769_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3768_);
if (v___x_3769_ == 0)
{
lean_object* v___x_3770_; lean_object* v___x_3771_; uint8_t v___x_3772_; 
v___x_3770_ = lean_box(v___x_3473_);
v___x_3771_ = l_outOfBounds___redArg(v___x_3770_);
lean_dec(v___x_3770_);
v___x_3772_ = lean_unbox(v___x_3771_);
lean_dec(v___x_3771_);
v___y_3748_ = v___x_3765_;
v___y_3749_ = v___x_3767_;
v___y_3750_ = v___x_3772_;
goto v___jp_3747_;
}
else
{
uint8_t v___x_3773_; 
v___x_3773_ = lean_byte_array_fget(v_b_3446_, v___x_3768_);
v___y_3748_ = v___x_3765_;
v___y_3749_ = v___x_3767_;
v___y_3750_ = v___x_3773_;
goto v___jp_3747_;
}
}
v___jp_3774_:
{
uint32_t v___x_3776_; lean_object* v___x_3777_; uint8_t v___x_3778_; 
v___x_3776_ = lean_uint8_to_uint32(v___y_3775_);
v___x_3777_ = lean_unsigned_to_nat(9u);
v___x_3778_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3446_, v___x_3777_);
if (v___x_3778_ == 0)
{
lean_object* v___x_3779_; lean_object* v___x_3780_; uint8_t v___x_3781_; 
v___x_3779_ = lean_box(v___x_3473_);
v___x_3780_ = l_outOfBounds___redArg(v___x_3779_);
lean_dec(v___x_3779_);
v___x_3781_ = lean_unbox(v___x_3780_);
lean_dec(v___x_3780_);
v___y_3762_ = v___x_3776_;
v___y_3763_ = v___x_3781_;
goto v___jp_3761_;
}
else
{
uint8_t v___x_3782_; 
v___x_3782_ = lean_byte_array_fget(v_b_3446_, v___x_3777_);
v___y_3762_ = v___x_3776_;
v___y_3763_ = v___x_3782_;
goto v___jp_3761_;
}
}
}
}
else
{
lean_object* v___x_3788_; lean_object* v___y_3790_; lean_object* v___x_3797_; uint8_t v___x_3798_; 
v___x_3788_ = l_Lean_Server_Ilean_magic;
v___x_3797_ = lean_obj_once(&l_Lean_Server_Ilean_decodeHeader___closed__0, &l_Lean_Server_Ilean_decodeHeader___closed__0_once, _init_l_Lean_Server_Ilean_decodeHeader___closed__0);
v___x_3798_ = lean_nat_dec_le(v___x_3463_, v___x_3797_);
if (v___x_3798_ == 0)
{
v___y_3790_ = v___x_3797_;
goto v___jp_3789_;
}
else
{
v___y_3790_ = v___x_3463_;
goto v___jp_3789_;
}
v___jp_3789_:
{
lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; uint8_t v___x_3794_; 
v___x_3791_ = lean_unsigned_to_nat(0u);
v___x_3792_ = l_ByteArray_extract(v_b_3446_, v___x_3791_, v___y_3790_);
v___x_3793_ = l_ByteArray_extract(v___x_3788_, v___x_3791_, v___y_3790_);
lean_dec(v___y_3790_);
v___x_3794_ = lean_sarray_dec_eq(v___x_3792_, v___x_3793_);
lean_dec_ref(v___x_3793_);
lean_dec_ref(v___x_3792_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3795_; 
v___x_3795_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__1));
return v___x_3795_;
}
else
{
lean_object* v___x_3796_; 
v___x_3796_ = ((lean_object*)(l_Lean_Server_Ilean_decodeHeader___closed__2));
return v___x_3796_;
}
}
}
v___jp_3447_:
{
uint32_t v___x_3455_; uint32_t v___x_3456_; uint32_t v___x_3457_; uint64_t v___x_3458_; uint64_t v___x_3459_; uint64_t v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3455_ = lean_uint8_to_uint32(v___y_3454_);
v___x_3456_ = lean_uint32_shift_left(v___x_3455_, v___y_3453_);
v___x_3457_ = lean_uint32_lor(v___y_3450_, v___x_3456_);
v___x_3458_ = lean_uint32_to_uint64(v___x_3457_);
v___x_3459_ = lean_uint64_shift_left(v___x_3458_, v___y_3448_);
v___x_3460_ = lean_uint64_lor(v___y_3452_, v___x_3459_);
v___x_3461_ = lean_alloc_ctor(0, 0, 20);
lean_ctor_set_uint32(v___x_3461_, 16, v___y_3451_);
lean_ctor_set_uint64(v___x_3461_, 0, v___y_3449_);
lean_ctor_set_uint64(v___x_3461_, 8, v___x_3460_);
v___x_3462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3461_);
return v___x_3462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeHeader___boxed(lean_object* v_b_3799_){
_start:
{
lean_object* v_res_3800_; 
v_res_3800_ = l_Lean_Server_Ilean_decodeHeader(v_b_3799_);
lean_dec_ref(v_b_3799_);
return v_res_3800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(lean_object* v_n_3802_, lean_object* v_what_3803_, lean_object* v_a_3804_){
_start:
{
lean_object* v_b_3805_; lean_object* v_pos_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; uint8_t v___x_3809_; 
v_b_3805_ = lean_ctor_get(v_a_3804_, 0);
v_pos_3806_ = lean_ctor_get(v_a_3804_, 1);
v___x_3807_ = lean_byte_array_size(v_b_3805_);
v___x_3808_ = lean_nat_add(v_pos_3806_, v_n_3802_);
v___x_3809_ = lean_nat_dec_lt(v___x_3807_, v___x_3808_);
lean_dec(v___x_3808_);
if (v___x_3809_ == 0)
{
lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; 
lean_dec_ref(v_what_3803_);
v___x_3810_ = lean_box(0);
v___x_3811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3811_, 0, v___x_3810_);
lean_ctor_set(v___x_3811_, 1, v_a_3804_);
v___x_3812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3812_, 0, v___x_3811_);
return v___x_3812_;
}
else
{
lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
lean_dec_ref(v_a_3804_);
v___x_3813_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0));
v___x_3814_ = lean_string_append(v_what_3803_, v___x_3813_);
v___x_3815_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3814_);
v___x_3816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3815_);
return v___x_3816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___boxed(lean_object* v_n_3817_, lean_object* v_what_3818_, lean_object* v_a_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need(v_n_3817_, v_what_3818_, v_a_3819_);
lean_dec(v_n_3817_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_u32(lean_object* v_what_3821_, lean_object* v_a_3822_){
_start:
{
lean_object* v_b_3823_; lean_object* v_pos_3824_; lean_object* v___x_3826_; uint8_t v_isShared_3827_; uint8_t v_isSharedCheck_3893_; 
v_b_3823_ = lean_ctor_get(v_a_3822_, 0);
v_pos_3824_ = lean_ctor_get(v_a_3822_, 1);
v_isSharedCheck_3893_ = !lean_is_exclusive(v_a_3822_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3826_ = v_a_3822_;
v_isShared_3827_ = v_isSharedCheck_3893_;
goto v_resetjp_3825_;
}
else
{
lean_inc(v_pos_3824_);
lean_inc(v_b_3823_);
lean_dec(v_a_3822_);
v___x_3826_ = lean_box(0);
v_isShared_3827_ = v_isSharedCheck_3893_;
goto v_resetjp_3825_;
}
v_resetjp_3825_:
{
lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3828_ = lean_unsigned_to_nat(4u);
v___x_3829_ = lean_byte_array_size(v_b_3823_);
v___x_3830_ = lean_nat_add(v_pos_3824_, v___x_3828_);
v___x_3831_ = lean_nat_dec_lt(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3833_; 
lean_dec_ref(v_what_3821_);
lean_inc_ref(v_b_3823_);
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 1, v___x_3830_);
v___x_3833_ = v___x_3826_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v_b_3823_);
lean_ctor_set(v_reuseFailAlloc_3888_, 1, v___x_3830_);
v___x_3833_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
uint32_t v___y_3835_; uint8_t v___y_3836_; uint8_t v___x_3844_; uint32_t v___y_3846_; uint8_t v___y_3847_; uint32_t v___y_3860_; uint8_t v___y_3861_; uint8_t v___y_3874_; uint8_t v___x_3883_; 
v___x_3844_ = 0;
v___x_3883_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3823_, v_pos_3824_);
if (v___x_3883_ == 0)
{
lean_object* v___x_3884_; lean_object* v___x_3885_; uint8_t v___x_3886_; 
v___x_3884_ = lean_box(v___x_3844_);
v___x_3885_ = l_outOfBounds___redArg(v___x_3884_);
lean_dec(v___x_3884_);
v___x_3886_ = lean_unbox(v___x_3885_);
lean_dec(v___x_3885_);
v___y_3874_ = v___x_3886_;
goto v___jp_3873_;
}
else
{
uint8_t v___x_3887_; 
v___x_3887_ = lean_byte_array_fget(v_b_3823_, v_pos_3824_);
v___y_3874_ = v___x_3887_;
goto v___jp_3873_;
}
v___jp_3834_:
{
uint32_t v___x_3837_; uint32_t v___x_3838_; uint32_t v___x_3839_; uint32_t v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v___x_3837_ = lean_uint8_to_uint32(v___y_3836_);
v___x_3838_ = 24;
v___x_3839_ = lean_uint32_shift_left(v___x_3837_, v___x_3838_);
v___x_3840_ = lean_uint32_lor(v___y_3835_, v___x_3839_);
v___x_3841_ = lean_box_uint32(v___x_3840_);
v___x_3842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3841_);
lean_ctor_set(v___x_3842_, 1, v___x_3833_);
v___x_3843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3843_, 0, v___x_3842_);
return v___x_3843_;
}
v___jp_3845_:
{
uint32_t v___x_3848_; uint32_t v___x_3849_; uint32_t v___x_3850_; uint32_t v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; uint8_t v___x_3854_; 
v___x_3848_ = lean_uint8_to_uint32(v___y_3847_);
v___x_3849_ = 16;
v___x_3850_ = lean_uint32_shift_left(v___x_3848_, v___x_3849_);
v___x_3851_ = lean_uint32_lor(v___y_3846_, v___x_3850_);
v___x_3852_ = lean_unsigned_to_nat(3u);
v___x_3853_ = lean_nat_add(v_pos_3824_, v___x_3852_);
lean_dec(v_pos_3824_);
v___x_3854_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3823_, v___x_3853_);
if (v___x_3854_ == 0)
{
lean_object* v___x_3855_; lean_object* v___x_3856_; uint8_t v___x_3857_; 
lean_dec(v___x_3853_);
lean_dec_ref(v_b_3823_);
v___x_3855_ = lean_box(v___x_3844_);
v___x_3856_ = l_outOfBounds___redArg(v___x_3855_);
lean_dec(v___x_3855_);
v___x_3857_ = lean_unbox(v___x_3856_);
lean_dec(v___x_3856_);
v___y_3835_ = v___x_3851_;
v___y_3836_ = v___x_3857_;
goto v___jp_3834_;
}
else
{
uint8_t v___x_3858_; 
v___x_3858_ = lean_byte_array_fget(v_b_3823_, v___x_3853_);
lean_dec(v___x_3853_);
lean_dec_ref(v_b_3823_);
v___y_3835_ = v___x_3851_;
v___y_3836_ = v___x_3858_;
goto v___jp_3834_;
}
}
v___jp_3859_:
{
uint32_t v___x_3862_; uint32_t v___x_3863_; uint32_t v___x_3864_; uint32_t v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
v___x_3862_ = lean_uint8_to_uint32(v___y_3861_);
v___x_3863_ = 8;
v___x_3864_ = lean_uint32_shift_left(v___x_3862_, v___x_3863_);
v___x_3865_ = lean_uint32_lor(v___y_3860_, v___x_3864_);
v___x_3866_ = lean_unsigned_to_nat(2u);
v___x_3867_ = lean_nat_add(v_pos_3824_, v___x_3866_);
v___x_3868_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3823_, v___x_3867_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; uint8_t v___x_3871_; 
lean_dec(v___x_3867_);
v___x_3869_ = lean_box(v___x_3844_);
v___x_3870_ = l_outOfBounds___redArg(v___x_3869_);
lean_dec(v___x_3869_);
v___x_3871_ = lean_unbox(v___x_3870_);
lean_dec(v___x_3870_);
v___y_3846_ = v___x_3865_;
v___y_3847_ = v___x_3871_;
goto v___jp_3845_;
}
else
{
uint8_t v___x_3872_; 
v___x_3872_ = lean_byte_array_fget(v_b_3823_, v___x_3867_);
lean_dec(v___x_3867_);
v___y_3846_ = v___x_3865_;
v___y_3847_ = v___x_3872_;
goto v___jp_3845_;
}
}
v___jp_3873_:
{
uint32_t v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; uint8_t v___x_3878_; 
v___x_3875_ = lean_uint8_to_uint32(v___y_3874_);
v___x_3876_ = lean_unsigned_to_nat(1u);
v___x_3877_ = lean_nat_add(v_pos_3824_, v___x_3876_);
v___x_3878_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3823_, v___x_3877_);
if (v___x_3878_ == 0)
{
lean_object* v___x_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; 
lean_dec(v___x_3877_);
v___x_3879_ = lean_box(v___x_3844_);
v___x_3880_ = l_outOfBounds___redArg(v___x_3879_);
lean_dec(v___x_3879_);
v___x_3881_ = lean_unbox(v___x_3880_);
lean_dec(v___x_3880_);
v___y_3860_ = v___x_3875_;
v___y_3861_ = v___x_3881_;
goto v___jp_3859_;
}
else
{
uint8_t v___x_3882_; 
v___x_3882_ = lean_byte_array_fget(v_b_3823_, v___x_3877_);
lean_dec(v___x_3877_);
v___y_3860_ = v___x_3875_;
v___y_3861_ = v___x_3882_;
goto v___jp_3859_;
}
}
}
}
else
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
lean_dec(v___x_3830_);
lean_del_object(v___x_3826_);
lean_dec(v_pos_3824_);
lean_dec_ref(v_b_3823_);
v___x_3889_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0));
v___x_3890_ = lean_string_append(v_what_3821_, v___x_3889_);
v___x_3891_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
v___x_3892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3891_);
return v___x_3892_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(lean_object* v_recordSize_3894_, lean_object* v_what_3895_, lean_object* v_a_3896_){
_start:
{
lean_object* v_b_3897_; lean_object* v_pos_3898_; lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3974_; 
v_b_3897_ = lean_ctor_get(v_a_3896_, 0);
v_pos_3898_ = lean_ctor_get(v_a_3896_, 1);
v_isSharedCheck_3974_ = !lean_is_exclusive(v_a_3896_);
if (v_isSharedCheck_3974_ == 0)
{
v___x_3900_ = v_a_3896_;
v_isShared_3901_ = v_isSharedCheck_3974_;
goto v_resetjp_3899_;
}
else
{
lean_inc(v_pos_3898_);
lean_inc(v_b_3897_);
lean_dec(v_a_3896_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3974_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; uint8_t v___x_3905_; 
v___x_3902_ = lean_unsigned_to_nat(4u);
v___x_3903_ = lean_byte_array_size(v_b_3897_);
v___x_3904_ = lean_nat_add(v_pos_3898_, v___x_3902_);
v___x_3905_ = lean_nat_dec_lt(v___x_3903_, v___x_3904_);
if (v___x_3905_ == 0)
{
lean_object* v___x_3907_; 
lean_inc(v___x_3904_);
lean_inc_ref(v_b_3897_);
if (v_isShared_3901_ == 0)
{
lean_ctor_set(v___x_3900_, 1, v___x_3904_);
v___x_3907_ = v___x_3900_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v_b_3897_);
lean_ctor_set(v_reuseFailAlloc_3969_, 1, v___x_3904_);
v___x_3907_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
uint32_t v___y_3909_; uint8_t v___y_3910_; uint8_t v___x_3925_; uint32_t v___y_3927_; uint8_t v___y_3928_; uint32_t v___y_3941_; uint8_t v___y_3942_; uint8_t v___y_3955_; uint8_t v___x_3964_; 
v___x_3925_ = 0;
v___x_3964_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3897_, v_pos_3898_);
if (v___x_3964_ == 0)
{
lean_object* v___x_3965_; lean_object* v___x_3966_; uint8_t v___x_3967_; 
v___x_3965_ = lean_box(v___x_3925_);
v___x_3966_ = l_outOfBounds___redArg(v___x_3965_);
lean_dec(v___x_3965_);
v___x_3967_ = lean_unbox(v___x_3966_);
lean_dec(v___x_3966_);
v___y_3955_ = v___x_3967_;
goto v___jp_3954_;
}
else
{
uint8_t v___x_3968_; 
v___x_3968_ = lean_byte_array_fget(v_b_3897_, v_pos_3898_);
v___y_3955_ = v___x_3968_;
goto v___jp_3954_;
}
v___jp_3908_:
{
uint32_t v___x_3911_; uint32_t v___x_3912_; uint32_t v___x_3913_; uint32_t v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; uint8_t v___x_3918_; 
v___x_3911_ = lean_uint8_to_uint32(v___y_3910_);
v___x_3912_ = 24;
v___x_3913_ = lean_uint32_shift_left(v___x_3911_, v___x_3912_);
v___x_3914_ = lean_uint32_lor(v___y_3909_, v___x_3913_);
v___x_3915_ = lean_uint32_to_nat(v___x_3914_);
v___x_3916_ = lean_nat_mul(v___x_3915_, v_recordSize_3894_);
v___x_3917_ = lean_nat_add(v___x_3904_, v___x_3916_);
lean_dec(v___x_3916_);
lean_dec(v___x_3904_);
v___x_3918_ = lean_nat_dec_lt(v___x_3903_, v___x_3917_);
lean_dec(v___x_3917_);
if (v___x_3918_ == 0)
{
lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_dec_ref(v_what_3895_);
v___x_3919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3915_);
lean_ctor_set(v___x_3919_, 1, v___x_3907_);
v___x_3920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3919_);
return v___x_3920_;
}
else
{
lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
lean_dec(v___x_3915_);
lean_dec_ref(v___x_3907_);
v___x_3921_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0));
v___x_3922_ = lean_string_append(v_what_3895_, v___x_3921_);
v___x_3923_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3922_);
v___x_3924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3924_, 0, v___x_3923_);
return v___x_3924_;
}
}
v___jp_3926_:
{
uint32_t v___x_3929_; uint32_t v___x_3930_; uint32_t v___x_3931_; uint32_t v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; uint8_t v___x_3935_; 
v___x_3929_ = lean_uint8_to_uint32(v___y_3928_);
v___x_3930_ = 16;
v___x_3931_ = lean_uint32_shift_left(v___x_3929_, v___x_3930_);
v___x_3932_ = lean_uint32_lor(v___y_3927_, v___x_3931_);
v___x_3933_ = lean_unsigned_to_nat(3u);
v___x_3934_ = lean_nat_add(v_pos_3898_, v___x_3933_);
lean_dec(v_pos_3898_);
v___x_3935_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3897_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_object* v___x_3936_; lean_object* v___x_3937_; uint8_t v___x_3938_; 
lean_dec(v___x_3934_);
lean_dec_ref(v_b_3897_);
v___x_3936_ = lean_box(v___x_3925_);
v___x_3937_ = l_outOfBounds___redArg(v___x_3936_);
lean_dec(v___x_3936_);
v___x_3938_ = lean_unbox(v___x_3937_);
lean_dec(v___x_3937_);
v___y_3909_ = v___x_3932_;
v___y_3910_ = v___x_3938_;
goto v___jp_3908_;
}
else
{
uint8_t v___x_3939_; 
v___x_3939_ = lean_byte_array_fget(v_b_3897_, v___x_3934_);
lean_dec(v___x_3934_);
lean_dec_ref(v_b_3897_);
v___y_3909_ = v___x_3932_;
v___y_3910_ = v___x_3939_;
goto v___jp_3908_;
}
}
v___jp_3940_:
{
uint32_t v___x_3943_; uint32_t v___x_3944_; uint32_t v___x_3945_; uint32_t v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; uint8_t v___x_3949_; 
v___x_3943_ = lean_uint8_to_uint32(v___y_3942_);
v___x_3944_ = 8;
v___x_3945_ = lean_uint32_shift_left(v___x_3943_, v___x_3944_);
v___x_3946_ = lean_uint32_lor(v___y_3941_, v___x_3945_);
v___x_3947_ = lean_unsigned_to_nat(2u);
v___x_3948_ = lean_nat_add(v_pos_3898_, v___x_3947_);
v___x_3949_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3897_, v___x_3948_);
if (v___x_3949_ == 0)
{
lean_object* v___x_3950_; lean_object* v___x_3951_; uint8_t v___x_3952_; 
lean_dec(v___x_3948_);
v___x_3950_ = lean_box(v___x_3925_);
v___x_3951_ = l_outOfBounds___redArg(v___x_3950_);
lean_dec(v___x_3950_);
v___x_3952_ = lean_unbox(v___x_3951_);
lean_dec(v___x_3951_);
v___y_3927_ = v___x_3946_;
v___y_3928_ = v___x_3952_;
goto v___jp_3926_;
}
else
{
uint8_t v___x_3953_; 
v___x_3953_ = lean_byte_array_fget(v_b_3897_, v___x_3948_);
lean_dec(v___x_3948_);
v___y_3927_ = v___x_3946_;
v___y_3928_ = v___x_3953_;
goto v___jp_3926_;
}
}
v___jp_3954_:
{
uint32_t v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; uint8_t v___x_3959_; 
v___x_3956_ = lean_uint8_to_uint32(v___y_3955_);
v___x_3957_ = lean_unsigned_to_nat(1u);
v___x_3958_ = lean_nat_add(v_pos_3898_, v___x_3957_);
v___x_3959_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_3897_, v___x_3958_);
if (v___x_3959_ == 0)
{
lean_object* v___x_3960_; lean_object* v___x_3961_; uint8_t v___x_3962_; 
lean_dec(v___x_3958_);
v___x_3960_ = lean_box(v___x_3925_);
v___x_3961_ = l_outOfBounds___redArg(v___x_3960_);
lean_dec(v___x_3960_);
v___x_3962_ = lean_unbox(v___x_3961_);
lean_dec(v___x_3961_);
v___y_3941_ = v___x_3956_;
v___y_3942_ = v___x_3962_;
goto v___jp_3940_;
}
else
{
uint8_t v___x_3963_; 
v___x_3963_ = lean_byte_array_fget(v_b_3897_, v___x_3958_);
lean_dec(v___x_3958_);
v___y_3941_ = v___x_3956_;
v___y_3942_ = v___x_3963_;
goto v___jp_3940_;
}
}
}
}
else
{
lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; 
lean_dec(v___x_3904_);
lean_del_object(v___x_3900_);
lean_dec(v_pos_3898_);
lean_dec_ref(v_b_3897_);
v___x_3970_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_need___closed__0));
v___x_3971_ = lean_string_append(v_what_3895_, v___x_3970_);
v___x_3972_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3972_, 0, v___x_3971_);
v___x_3973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3972_);
return v___x_3973_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count___boxed(lean_object* v_recordSize_3975_, lean_object* v_what_3976_, lean_object* v_a_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_count(v_recordSize_3975_, v_what_3976_, v_a_3977_);
lean_dec(v_recordSize_3975_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange(lean_object* v_a_3984_){
_start:
{
uint32_t v___y_3986_; uint32_t v___y_3987_; uint32_t v___y_3988_; lean_object* v___y_3989_; uint32_t v___y_3990_; uint32_t v___y_3991_; uint8_t v___y_3992_; lean_object* v_b_4005_; lean_object* v_pos_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4286_; 
v_b_4005_ = lean_ctor_get(v_a_3984_, 0);
v_pos_4006_ = lean_ctor_get(v_a_3984_, 1);
v_isSharedCheck_4286_ = !lean_is_exclusive(v_a_3984_);
if (v_isSharedCheck_4286_ == 0)
{
v___x_4008_ = v_a_3984_;
v_isShared_4009_ = v_isSharedCheck_4286_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_pos_4006_);
lean_inc(v_b_4005_);
lean_dec(v_a_3984_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4286_;
goto v_resetjp_4007_;
}
v___jp_3985_:
{
uint32_t v___x_3993_; uint32_t v___x_3994_; uint32_t v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; 
v___x_3993_ = lean_uint8_to_uint32(v___y_3992_);
v___x_3994_ = lean_uint32_shift_left(v___x_3993_, v___y_3986_);
v___x_3995_ = lean_uint32_lor(v___y_3987_, v___x_3994_);
v___x_3996_ = lean_uint32_to_nat(v___y_3990_);
v___x_3997_ = lean_uint32_to_nat(v___y_3991_);
v___x_3998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3996_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v___x_3999_ = lean_uint32_to_nat(v___y_3988_);
v___x_4000_ = lean_uint32_to_nat(v___x_3995_);
v___x_4001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_3999_);
lean_ctor_set(v___x_4001_, 1, v___x_4000_);
v___x_4002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4002_, 0, v___x_3998_);
lean_ctor_set(v___x_4002_, 1, v___x_4001_);
v___x_4003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4003_, 0, v___x_4002_);
lean_ctor_set(v___x_4003_, 1, v___y_3989_);
v___x_4004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4004_, 0, v___x_4003_);
return v___x_4004_;
}
v_resetjp_4007_:
{
lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; uint8_t v___x_4013_; 
v___x_4010_ = lean_unsigned_to_nat(4u);
v___x_4011_ = lean_byte_array_size(v_b_4005_);
v___x_4012_ = lean_nat_add(v_pos_4006_, v___x_4010_);
v___x_4013_ = lean_nat_dec_lt(v___x_4011_, v___x_4012_);
if (v___x_4013_ == 0)
{
uint8_t v___x_4014_; uint32_t v___y_4016_; uint32_t v___y_4017_; uint32_t v___y_4018_; uint32_t v___y_4019_; uint32_t v___y_4020_; lean_object* v___y_4021_; lean_object* v___y_4022_; uint32_t v___y_4023_; uint8_t v___y_4024_; uint32_t v___y_4036_; uint32_t v___y_4037_; uint32_t v___y_4038_; uint32_t v___y_4039_; uint32_t v___y_4040_; lean_object* v___y_4041_; uint32_t v___y_4042_; lean_object* v___y_4043_; uint32_t v___y_4044_; uint8_t v___y_4045_; uint32_t v___y_4057_; uint32_t v___y_4058_; uint32_t v___y_4059_; uint32_t v___y_4060_; uint32_t v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; uint32_t v___y_4064_; uint8_t v___y_4065_; uint32_t v___y_4075_; uint32_t v___y_4076_; uint32_t v___y_4077_; uint32_t v___y_4078_; lean_object* v___y_4079_; uint32_t v___y_4080_; uint32_t v___y_4081_; uint8_t v___y_4082_; uint32_t v___y_4098_; uint32_t v___y_4099_; uint32_t v___y_4100_; lean_object* v___y_4101_; uint32_t v___y_4102_; uint32_t v___y_4103_; lean_object* v___y_4104_; uint32_t v___y_4105_; uint8_t v___y_4106_; uint32_t v___y_4118_; uint32_t v___y_4119_; uint32_t v___y_4120_; lean_object* v___y_4121_; uint32_t v___y_4122_; uint32_t v___y_4123_; lean_object* v___y_4124_; uint32_t v___y_4125_; uint8_t v___y_4126_; uint32_t v___y_4138_; uint32_t v___y_4139_; lean_object* v___y_4140_; uint32_t v___y_4141_; uint32_t v___y_4142_; lean_object* v___y_4143_; uint32_t v___y_4144_; uint8_t v___y_4145_; uint32_t v___y_4155_; uint32_t v___y_4156_; uint32_t v___y_4157_; lean_object* v___y_4158_; uint32_t v___y_4159_; uint32_t v___y_4160_; uint8_t v___y_4161_; uint32_t v___y_4174_; uint32_t v___y_4175_; uint32_t v___y_4176_; lean_object* v___y_4177_; uint32_t v___y_4178_; uint32_t v___y_4179_; uint8_t v___y_4180_; uint32_t v___y_4192_; uint32_t v___y_4193_; uint32_t v___y_4194_; lean_object* v___y_4195_; uint32_t v___y_4196_; uint32_t v___y_4197_; uint8_t v___y_4198_; uint32_t v___y_4210_; uint32_t v___y_4211_; lean_object* v___y_4212_; uint32_t v___y_4213_; uint32_t v___y_4214_; uint8_t v___y_4215_; uint32_t v___y_4225_; uint32_t v___y_4226_; uint32_t v___y_4227_; uint8_t v___y_4228_; uint32_t v___y_4242_; uint32_t v___y_4243_; uint8_t v___y_4244_; uint32_t v___y_4257_; uint8_t v___y_4258_; uint8_t v___y_4271_; uint8_t v___x_4280_; 
v___x_4014_ = 0;
v___x_4280_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v_pos_4006_);
if (v___x_4280_ == 0)
{
lean_object* v___x_4281_; lean_object* v___x_4282_; uint8_t v___x_4283_; 
v___x_4281_ = lean_box(v___x_4014_);
v___x_4282_ = l_outOfBounds___redArg(v___x_4281_);
lean_dec(v___x_4281_);
v___x_4283_ = lean_unbox(v___x_4282_);
lean_dec(v___x_4282_);
v___y_4271_ = v___x_4283_;
goto v___jp_4270_;
}
else
{
uint8_t v___x_4284_; 
v___x_4284_ = lean_byte_array_fget(v_b_4005_, v_pos_4006_);
v___y_4271_ = v___x_4284_;
goto v___jp_4270_;
}
v___jp_4015_:
{
uint32_t v___x_4025_; uint32_t v___x_4026_; uint32_t v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; uint8_t v___x_4030_; 
v___x_4025_ = lean_uint8_to_uint32(v___y_4024_);
v___x_4026_ = lean_uint32_shift_left(v___x_4025_, v___y_4016_);
v___x_4027_ = lean_uint32_lor(v___y_4018_, v___x_4026_);
v___x_4028_ = lean_unsigned_to_nat(3u);
v___x_4029_ = lean_nat_add(v___y_4022_, v___x_4028_);
lean_dec(v___y_4022_);
v___x_4030_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4029_);
if (v___x_4030_ == 0)
{
lean_object* v___x_4031_; lean_object* v___x_4032_; uint8_t v___x_4033_; 
lean_dec(v___x_4029_);
lean_dec_ref(v_b_4005_);
v___x_4031_ = lean_box(v___x_4014_);
v___x_4032_ = l_outOfBounds___redArg(v___x_4031_);
lean_dec(v___x_4031_);
v___x_4033_ = lean_unbox(v___x_4032_);
lean_dec(v___x_4032_);
v___y_3986_ = v___y_4017_;
v___y_3987_ = v___x_4027_;
v___y_3988_ = v___y_4019_;
v___y_3989_ = v___y_4021_;
v___y_3990_ = v___y_4020_;
v___y_3991_ = v___y_4023_;
v___y_3992_ = v___x_4033_;
goto v___jp_3985_;
}
else
{
uint8_t v___x_4034_; 
v___x_4034_ = lean_byte_array_fget(v_b_4005_, v___x_4029_);
lean_dec(v___x_4029_);
lean_dec_ref(v_b_4005_);
v___y_3986_ = v___y_4017_;
v___y_3987_ = v___x_4027_;
v___y_3988_ = v___y_4019_;
v___y_3989_ = v___y_4021_;
v___y_3990_ = v___y_4020_;
v___y_3991_ = v___y_4023_;
v___y_3992_ = v___x_4034_;
goto v___jp_3985_;
}
}
v___jp_4035_:
{
uint32_t v___x_4046_; uint32_t v___x_4047_; uint32_t v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; uint8_t v___x_4051_; 
v___x_4046_ = lean_uint8_to_uint32(v___y_4045_);
v___x_4047_ = lean_uint32_shift_left(v___x_4046_, v___y_4039_);
v___x_4048_ = lean_uint32_lor(v___y_4038_, v___x_4047_);
v___x_4049_ = lean_unsigned_to_nat(2u);
v___x_4050_ = lean_nat_add(v___y_4043_, v___x_4049_);
v___x_4051_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4050_);
if (v___x_4051_ == 0)
{
lean_object* v___x_4052_; lean_object* v___x_4053_; uint8_t v___x_4054_; 
lean_dec(v___x_4050_);
v___x_4052_ = lean_box(v___x_4014_);
v___x_4053_ = l_outOfBounds___redArg(v___x_4052_);
lean_dec(v___x_4052_);
v___x_4054_ = lean_unbox(v___x_4053_);
lean_dec(v___x_4053_);
v___y_4016_ = v___y_4036_;
v___y_4017_ = v___y_4037_;
v___y_4018_ = v___x_4048_;
v___y_4019_ = v___y_4040_;
v___y_4020_ = v___y_4042_;
v___y_4021_ = v___y_4041_;
v___y_4022_ = v___y_4043_;
v___y_4023_ = v___y_4044_;
v___y_4024_ = v___x_4054_;
goto v___jp_4015_;
}
else
{
uint8_t v___x_4055_; 
v___x_4055_ = lean_byte_array_fget(v_b_4005_, v___x_4050_);
lean_dec(v___x_4050_);
v___y_4016_ = v___y_4036_;
v___y_4017_ = v___y_4037_;
v___y_4018_ = v___x_4048_;
v___y_4019_ = v___y_4040_;
v___y_4020_ = v___y_4042_;
v___y_4021_ = v___y_4041_;
v___y_4022_ = v___y_4043_;
v___y_4023_ = v___y_4044_;
v___y_4024_ = v___x_4055_;
goto v___jp_4015_;
}
}
v___jp_4056_:
{
uint32_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; uint8_t v___x_4069_; 
v___x_4066_ = lean_uint8_to_uint32(v___y_4065_);
v___x_4067_ = lean_unsigned_to_nat(1u);
v___x_4068_ = lean_nat_add(v___y_4063_, v___x_4067_);
v___x_4069_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4068_);
if (v___x_4069_ == 0)
{
lean_object* v___x_4070_; lean_object* v___x_4071_; uint8_t v___x_4072_; 
lean_dec(v___x_4068_);
v___x_4070_ = lean_box(v___x_4014_);
v___x_4071_ = l_outOfBounds___redArg(v___x_4070_);
lean_dec(v___x_4070_);
v___x_4072_ = lean_unbox(v___x_4071_);
lean_dec(v___x_4071_);
v___y_4036_ = v___y_4057_;
v___y_4037_ = v___y_4058_;
v___y_4038_ = v___x_4066_;
v___y_4039_ = v___y_4059_;
v___y_4040_ = v___y_4060_;
v___y_4041_ = v___y_4062_;
v___y_4042_ = v___y_4061_;
v___y_4043_ = v___y_4063_;
v___y_4044_ = v___y_4064_;
v___y_4045_ = v___x_4072_;
goto v___jp_4035_;
}
else
{
uint8_t v___x_4073_; 
v___x_4073_ = lean_byte_array_fget(v_b_4005_, v___x_4068_);
lean_dec(v___x_4068_);
v___y_4036_ = v___y_4057_;
v___y_4037_ = v___y_4058_;
v___y_4038_ = v___x_4066_;
v___y_4039_ = v___y_4059_;
v___y_4040_ = v___y_4060_;
v___y_4041_ = v___y_4062_;
v___y_4042_ = v___y_4061_;
v___y_4043_ = v___y_4063_;
v___y_4044_ = v___y_4064_;
v___y_4045_ = v___x_4073_;
goto v___jp_4035_;
}
}
v___jp_4074_:
{
lean_object* v___x_4083_; uint8_t v___x_4084_; 
v___x_4083_ = lean_nat_add(v___y_4079_, v___x_4010_);
v___x_4084_ = lean_nat_dec_lt(v___x_4011_, v___x_4083_);
if (v___x_4084_ == 0)
{
uint32_t v___x_4085_; uint32_t v___x_4086_; uint32_t v___x_4087_; lean_object* v___x_4089_; 
v___x_4085_ = lean_uint8_to_uint32(v___y_4082_);
v___x_4086_ = lean_uint32_shift_left(v___x_4085_, v___y_4076_);
v___x_4087_ = lean_uint32_lor(v___y_4081_, v___x_4086_);
lean_inc_ref(v_b_4005_);
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 1, v___x_4083_);
v___x_4089_ = v___x_4008_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_b_4005_);
lean_ctor_set(v_reuseFailAlloc_4095_, 1, v___x_4083_);
v___x_4089_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
uint8_t v___x_4090_; 
v___x_4090_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___y_4079_);
if (v___x_4090_ == 0)
{
lean_object* v___x_4091_; lean_object* v___x_4092_; uint8_t v___x_4093_; 
v___x_4091_ = lean_box(v___x_4014_);
v___x_4092_ = l_outOfBounds___redArg(v___x_4091_);
lean_dec(v___x_4091_);
v___x_4093_ = lean_unbox(v___x_4092_);
lean_dec(v___x_4092_);
v___y_4057_ = v___y_4075_;
v___y_4058_ = v___y_4076_;
v___y_4059_ = v___y_4077_;
v___y_4060_ = v___x_4087_;
v___y_4061_ = v___y_4078_;
v___y_4062_ = v___x_4089_;
v___y_4063_ = v___y_4079_;
v___y_4064_ = v___y_4080_;
v___y_4065_ = v___x_4093_;
goto v___jp_4056_;
}
else
{
uint8_t v___x_4094_; 
v___x_4094_ = lean_byte_array_fget(v_b_4005_, v___y_4079_);
v___y_4057_ = v___y_4075_;
v___y_4058_ = v___y_4076_;
v___y_4059_ = v___y_4077_;
v___y_4060_ = v___x_4087_;
v___y_4061_ = v___y_4078_;
v___y_4062_ = v___x_4089_;
v___y_4063_ = v___y_4079_;
v___y_4064_ = v___y_4080_;
v___y_4065_ = v___x_4094_;
goto v___jp_4056_;
}
}
}
else
{
lean_object* v___x_4096_; 
lean_dec(v___x_4083_);
lean_dec(v___y_4079_);
lean_del_object(v___x_4008_);
lean_dec_ref(v_b_4005_);
v___x_4096_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2));
return v___x_4096_;
}
}
v___jp_4097_:
{
uint32_t v___x_4107_; uint32_t v___x_4108_; uint32_t v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; uint8_t v___x_4112_; 
v___x_4107_ = lean_uint8_to_uint32(v___y_4106_);
v___x_4108_ = lean_uint32_shift_left(v___x_4107_, v___y_4098_);
v___x_4109_ = lean_uint32_lor(v___y_4100_, v___x_4108_);
v___x_4110_ = lean_unsigned_to_nat(3u);
v___x_4111_ = lean_nat_add(v___y_4101_, v___x_4110_);
lean_dec(v___y_4101_);
v___x_4112_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4111_);
if (v___x_4112_ == 0)
{
lean_object* v___x_4113_; lean_object* v___x_4114_; uint8_t v___x_4115_; 
lean_dec(v___x_4111_);
v___x_4113_ = lean_box(v___x_4014_);
v___x_4114_ = l_outOfBounds___redArg(v___x_4113_);
lean_dec(v___x_4113_);
v___x_4115_ = lean_unbox(v___x_4114_);
lean_dec(v___x_4114_);
v___y_4075_ = v___y_4098_;
v___y_4076_ = v___y_4099_;
v___y_4077_ = v___y_4102_;
v___y_4078_ = v___y_4103_;
v___y_4079_ = v___y_4104_;
v___y_4080_ = v___y_4105_;
v___y_4081_ = v___x_4109_;
v___y_4082_ = v___x_4115_;
goto v___jp_4074_;
}
else
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_byte_array_fget(v_b_4005_, v___x_4111_);
lean_dec(v___x_4111_);
v___y_4075_ = v___y_4098_;
v___y_4076_ = v___y_4099_;
v___y_4077_ = v___y_4102_;
v___y_4078_ = v___y_4103_;
v___y_4079_ = v___y_4104_;
v___y_4080_ = v___y_4105_;
v___y_4081_ = v___x_4109_;
v___y_4082_ = v___x_4116_;
goto v___jp_4074_;
}
}
v___jp_4117_:
{
uint32_t v___x_4127_; uint32_t v___x_4128_; uint32_t v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; uint8_t v___x_4132_; 
v___x_4127_ = lean_uint8_to_uint32(v___y_4126_);
v___x_4128_ = lean_uint32_shift_left(v___x_4127_, v___y_4122_);
v___x_4129_ = lean_uint32_lor(v___y_4120_, v___x_4128_);
v___x_4130_ = lean_unsigned_to_nat(2u);
v___x_4131_ = lean_nat_add(v___y_4121_, v___x_4130_);
v___x_4132_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4131_);
if (v___x_4132_ == 0)
{
lean_object* v___x_4133_; lean_object* v___x_4134_; uint8_t v___x_4135_; 
lean_dec(v___x_4131_);
v___x_4133_ = lean_box(v___x_4014_);
v___x_4134_ = l_outOfBounds___redArg(v___x_4133_);
lean_dec(v___x_4133_);
v___x_4135_ = lean_unbox(v___x_4134_);
lean_dec(v___x_4134_);
v___y_4098_ = v___y_4118_;
v___y_4099_ = v___y_4119_;
v___y_4100_ = v___x_4129_;
v___y_4101_ = v___y_4121_;
v___y_4102_ = v___y_4122_;
v___y_4103_ = v___y_4123_;
v___y_4104_ = v___y_4124_;
v___y_4105_ = v___y_4125_;
v___y_4106_ = v___x_4135_;
goto v___jp_4097_;
}
else
{
uint8_t v___x_4136_; 
v___x_4136_ = lean_byte_array_fget(v_b_4005_, v___x_4131_);
lean_dec(v___x_4131_);
v___y_4098_ = v___y_4118_;
v___y_4099_ = v___y_4119_;
v___y_4100_ = v___x_4129_;
v___y_4101_ = v___y_4121_;
v___y_4102_ = v___y_4122_;
v___y_4103_ = v___y_4123_;
v___y_4104_ = v___y_4124_;
v___y_4105_ = v___y_4125_;
v___y_4106_ = v___x_4136_;
goto v___jp_4097_;
}
}
v___jp_4137_:
{
uint32_t v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; uint8_t v___x_4149_; 
v___x_4146_ = lean_uint8_to_uint32(v___y_4145_);
v___x_4147_ = lean_unsigned_to_nat(1u);
v___x_4148_ = lean_nat_add(v___y_4140_, v___x_4147_);
v___x_4149_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4148_);
if (v___x_4149_ == 0)
{
lean_object* v___x_4150_; lean_object* v___x_4151_; uint8_t v___x_4152_; 
lean_dec(v___x_4148_);
v___x_4150_ = lean_box(v___x_4014_);
v___x_4151_ = l_outOfBounds___redArg(v___x_4150_);
lean_dec(v___x_4150_);
v___x_4152_ = lean_unbox(v___x_4151_);
lean_dec(v___x_4151_);
v___y_4118_ = v___y_4138_;
v___y_4119_ = v___y_4139_;
v___y_4120_ = v___x_4146_;
v___y_4121_ = v___y_4140_;
v___y_4122_ = v___y_4141_;
v___y_4123_ = v___y_4142_;
v___y_4124_ = v___y_4143_;
v___y_4125_ = v___y_4144_;
v___y_4126_ = v___x_4152_;
goto v___jp_4117_;
}
else
{
uint8_t v___x_4153_; 
v___x_4153_ = lean_byte_array_fget(v_b_4005_, v___x_4148_);
lean_dec(v___x_4148_);
v___y_4118_ = v___y_4138_;
v___y_4119_ = v___y_4139_;
v___y_4120_ = v___x_4146_;
v___y_4121_ = v___y_4140_;
v___y_4122_ = v___y_4141_;
v___y_4123_ = v___y_4142_;
v___y_4124_ = v___y_4143_;
v___y_4125_ = v___y_4144_;
v___y_4126_ = v___x_4153_;
goto v___jp_4117_;
}
}
v___jp_4154_:
{
lean_object* v___x_4162_; uint8_t v___x_4163_; 
v___x_4162_ = lean_nat_add(v___y_4158_, v___x_4010_);
v___x_4163_ = lean_nat_dec_lt(v___x_4011_, v___x_4162_);
if (v___x_4163_ == 0)
{
uint32_t v___x_4164_; uint32_t v___x_4165_; uint32_t v___x_4166_; uint8_t v___x_4167_; 
v___x_4164_ = lean_uint8_to_uint32(v___y_4161_);
v___x_4165_ = lean_uint32_shift_left(v___x_4164_, v___y_4156_);
v___x_4166_ = lean_uint32_lor(v___y_4157_, v___x_4165_);
v___x_4167_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___y_4158_);
if (v___x_4167_ == 0)
{
lean_object* v___x_4168_; lean_object* v___x_4169_; uint8_t v___x_4170_; 
v___x_4168_ = lean_box(v___x_4014_);
v___x_4169_ = l_outOfBounds___redArg(v___x_4168_);
lean_dec(v___x_4168_);
v___x_4170_ = lean_unbox(v___x_4169_);
lean_dec(v___x_4169_);
v___y_4138_ = v___y_4155_;
v___y_4139_ = v___y_4156_;
v___y_4140_ = v___y_4158_;
v___y_4141_ = v___y_4159_;
v___y_4142_ = v___y_4160_;
v___y_4143_ = v___x_4162_;
v___y_4144_ = v___x_4166_;
v___y_4145_ = v___x_4170_;
goto v___jp_4137_;
}
else
{
uint8_t v___x_4171_; 
v___x_4171_ = lean_byte_array_fget(v_b_4005_, v___y_4158_);
v___y_4138_ = v___y_4155_;
v___y_4139_ = v___y_4156_;
v___y_4140_ = v___y_4158_;
v___y_4141_ = v___y_4159_;
v___y_4142_ = v___y_4160_;
v___y_4143_ = v___x_4162_;
v___y_4144_ = v___x_4166_;
v___y_4145_ = v___x_4171_;
goto v___jp_4137_;
}
}
else
{
lean_object* v___x_4172_; 
lean_dec(v___x_4162_);
lean_dec(v___y_4158_);
lean_del_object(v___x_4008_);
lean_dec_ref(v_b_4005_);
v___x_4172_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2));
return v___x_4172_;
}
}
v___jp_4173_:
{
uint32_t v___x_4181_; uint32_t v___x_4182_; uint32_t v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; uint8_t v___x_4186_; 
v___x_4181_ = lean_uint8_to_uint32(v___y_4180_);
v___x_4182_ = lean_uint32_shift_left(v___x_4181_, v___y_4174_);
v___x_4183_ = lean_uint32_lor(v___y_4176_, v___x_4182_);
v___x_4184_ = lean_unsigned_to_nat(3u);
v___x_4185_ = lean_nat_add(v___x_4012_, v___x_4184_);
lean_dec(v___x_4012_);
v___x_4186_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4185_);
if (v___x_4186_ == 0)
{
lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
lean_dec(v___x_4185_);
v___x_4187_ = lean_box(v___x_4014_);
v___x_4188_ = l_outOfBounds___redArg(v___x_4187_);
lean_dec(v___x_4187_);
v___x_4189_ = lean_unbox(v___x_4188_);
lean_dec(v___x_4188_);
v___y_4155_ = v___y_4174_;
v___y_4156_ = v___y_4175_;
v___y_4157_ = v___x_4183_;
v___y_4158_ = v___y_4177_;
v___y_4159_ = v___y_4178_;
v___y_4160_ = v___y_4179_;
v___y_4161_ = v___x_4189_;
goto v___jp_4154_;
}
else
{
uint8_t v___x_4190_; 
v___x_4190_ = lean_byte_array_fget(v_b_4005_, v___x_4185_);
lean_dec(v___x_4185_);
v___y_4155_ = v___y_4174_;
v___y_4156_ = v___y_4175_;
v___y_4157_ = v___x_4183_;
v___y_4158_ = v___y_4177_;
v___y_4159_ = v___y_4178_;
v___y_4160_ = v___y_4179_;
v___y_4161_ = v___x_4190_;
goto v___jp_4154_;
}
}
v___jp_4191_:
{
uint32_t v___x_4199_; uint32_t v___x_4200_; uint32_t v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; uint8_t v___x_4204_; 
v___x_4199_ = lean_uint8_to_uint32(v___y_4198_);
v___x_4200_ = lean_uint32_shift_left(v___x_4199_, v___y_4196_);
v___x_4201_ = lean_uint32_lor(v___y_4194_, v___x_4200_);
v___x_4202_ = lean_unsigned_to_nat(2u);
v___x_4203_ = lean_nat_add(v___x_4012_, v___x_4202_);
v___x_4204_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4203_);
if (v___x_4204_ == 0)
{
lean_object* v___x_4205_; lean_object* v___x_4206_; uint8_t v___x_4207_; 
lean_dec(v___x_4203_);
v___x_4205_ = lean_box(v___x_4014_);
v___x_4206_ = l_outOfBounds___redArg(v___x_4205_);
lean_dec(v___x_4205_);
v___x_4207_ = lean_unbox(v___x_4206_);
lean_dec(v___x_4206_);
v___y_4174_ = v___y_4192_;
v___y_4175_ = v___y_4193_;
v___y_4176_ = v___x_4201_;
v___y_4177_ = v___y_4195_;
v___y_4178_ = v___y_4196_;
v___y_4179_ = v___y_4197_;
v___y_4180_ = v___x_4207_;
goto v___jp_4173_;
}
else
{
uint8_t v___x_4208_; 
v___x_4208_ = lean_byte_array_fget(v_b_4005_, v___x_4203_);
lean_dec(v___x_4203_);
v___y_4174_ = v___y_4192_;
v___y_4175_ = v___y_4193_;
v___y_4176_ = v___x_4201_;
v___y_4177_ = v___y_4195_;
v___y_4178_ = v___y_4196_;
v___y_4179_ = v___y_4197_;
v___y_4180_ = v___x_4208_;
goto v___jp_4173_;
}
}
v___jp_4209_:
{
uint32_t v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; uint8_t v___x_4219_; 
v___x_4216_ = lean_uint8_to_uint32(v___y_4215_);
v___x_4217_ = lean_unsigned_to_nat(1u);
v___x_4218_ = lean_nat_add(v___x_4012_, v___x_4217_);
v___x_4219_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4218_);
if (v___x_4219_ == 0)
{
lean_object* v___x_4220_; lean_object* v___x_4221_; uint8_t v___x_4222_; 
lean_dec(v___x_4218_);
v___x_4220_ = lean_box(v___x_4014_);
v___x_4221_ = l_outOfBounds___redArg(v___x_4220_);
lean_dec(v___x_4220_);
v___x_4222_ = lean_unbox(v___x_4221_);
lean_dec(v___x_4221_);
v___y_4192_ = v___y_4210_;
v___y_4193_ = v___y_4211_;
v___y_4194_ = v___x_4216_;
v___y_4195_ = v___y_4212_;
v___y_4196_ = v___y_4213_;
v___y_4197_ = v___y_4214_;
v___y_4198_ = v___x_4222_;
goto v___jp_4191_;
}
else
{
uint8_t v___x_4223_; 
v___x_4223_ = lean_byte_array_fget(v_b_4005_, v___x_4218_);
lean_dec(v___x_4218_);
v___y_4192_ = v___y_4210_;
v___y_4193_ = v___y_4211_;
v___y_4194_ = v___x_4216_;
v___y_4195_ = v___y_4212_;
v___y_4196_ = v___y_4213_;
v___y_4197_ = v___y_4214_;
v___y_4198_ = v___x_4223_;
goto v___jp_4191_;
}
}
v___jp_4224_:
{
lean_object* v___x_4229_; uint8_t v___x_4230_; 
v___x_4229_ = lean_nat_add(v___x_4012_, v___x_4010_);
v___x_4230_ = lean_nat_dec_lt(v___x_4011_, v___x_4229_);
if (v___x_4230_ == 0)
{
uint32_t v___x_4231_; uint32_t v___x_4232_; uint32_t v___x_4233_; uint32_t v___x_4234_; uint8_t v___x_4235_; 
v___x_4231_ = lean_uint8_to_uint32(v___y_4228_);
v___x_4232_ = 24;
v___x_4233_ = lean_uint32_shift_left(v___x_4231_, v___x_4232_);
v___x_4234_ = lean_uint32_lor(v___y_4226_, v___x_4233_);
v___x_4235_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4012_);
if (v___x_4235_ == 0)
{
lean_object* v___x_4236_; lean_object* v___x_4237_; uint8_t v___x_4238_; 
v___x_4236_ = lean_box(v___x_4014_);
v___x_4237_ = l_outOfBounds___redArg(v___x_4236_);
lean_dec(v___x_4236_);
v___x_4238_ = lean_unbox(v___x_4237_);
lean_dec(v___x_4237_);
v___y_4210_ = v___y_4225_;
v___y_4211_ = v___x_4232_;
v___y_4212_ = v___x_4229_;
v___y_4213_ = v___y_4227_;
v___y_4214_ = v___x_4234_;
v___y_4215_ = v___x_4238_;
goto v___jp_4209_;
}
else
{
uint8_t v___x_4239_; 
v___x_4239_ = lean_byte_array_fget(v_b_4005_, v___x_4012_);
v___y_4210_ = v___y_4225_;
v___y_4211_ = v___x_4232_;
v___y_4212_ = v___x_4229_;
v___y_4213_ = v___y_4227_;
v___y_4214_ = v___x_4234_;
v___y_4215_ = v___x_4239_;
goto v___jp_4209_;
}
}
else
{
lean_object* v___x_4240_; 
lean_dec(v___x_4229_);
lean_dec(v___x_4012_);
lean_del_object(v___x_4008_);
lean_dec_ref(v_b_4005_);
v___x_4240_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2));
return v___x_4240_;
}
}
v___jp_4241_:
{
uint32_t v___x_4245_; uint32_t v___x_4246_; uint32_t v___x_4247_; uint32_t v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4245_ = lean_uint8_to_uint32(v___y_4244_);
v___x_4246_ = 16;
v___x_4247_ = lean_uint32_shift_left(v___x_4245_, v___x_4246_);
v___x_4248_ = lean_uint32_lor(v___y_4243_, v___x_4247_);
v___x_4249_ = lean_unsigned_to_nat(3u);
v___x_4250_ = lean_nat_add(v_pos_4006_, v___x_4249_);
lean_dec(v_pos_4006_);
v___x_4251_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4250_);
if (v___x_4251_ == 0)
{
lean_object* v___x_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
lean_dec(v___x_4250_);
v___x_4252_ = lean_box(v___x_4014_);
v___x_4253_ = l_outOfBounds___redArg(v___x_4252_);
lean_dec(v___x_4252_);
v___x_4254_ = lean_unbox(v___x_4253_);
lean_dec(v___x_4253_);
v___y_4225_ = v___x_4246_;
v___y_4226_ = v___x_4248_;
v___y_4227_ = v___y_4242_;
v___y_4228_ = v___x_4254_;
goto v___jp_4224_;
}
else
{
uint8_t v___x_4255_; 
v___x_4255_ = lean_byte_array_fget(v_b_4005_, v___x_4250_);
lean_dec(v___x_4250_);
v___y_4225_ = v___x_4246_;
v___y_4226_ = v___x_4248_;
v___y_4227_ = v___y_4242_;
v___y_4228_ = v___x_4255_;
goto v___jp_4224_;
}
}
v___jp_4256_:
{
uint32_t v___x_4259_; uint32_t v___x_4260_; uint32_t v___x_4261_; uint32_t v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; uint8_t v___x_4265_; 
v___x_4259_ = lean_uint8_to_uint32(v___y_4258_);
v___x_4260_ = 8;
v___x_4261_ = lean_uint32_shift_left(v___x_4259_, v___x_4260_);
v___x_4262_ = lean_uint32_lor(v___y_4257_, v___x_4261_);
v___x_4263_ = lean_unsigned_to_nat(2u);
v___x_4264_ = lean_nat_add(v_pos_4006_, v___x_4263_);
v___x_4265_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4264_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; lean_object* v___x_4267_; uint8_t v___x_4268_; 
lean_dec(v___x_4264_);
v___x_4266_ = lean_box(v___x_4014_);
v___x_4267_ = l_outOfBounds___redArg(v___x_4266_);
lean_dec(v___x_4266_);
v___x_4268_ = lean_unbox(v___x_4267_);
lean_dec(v___x_4267_);
v___y_4242_ = v___x_4260_;
v___y_4243_ = v___x_4262_;
v___y_4244_ = v___x_4268_;
goto v___jp_4241_;
}
else
{
uint8_t v___x_4269_; 
v___x_4269_ = lean_byte_array_fget(v_b_4005_, v___x_4264_);
lean_dec(v___x_4264_);
v___y_4242_ = v___x_4260_;
v___y_4243_ = v___x_4262_;
v___y_4244_ = v___x_4269_;
goto v___jp_4241_;
}
}
v___jp_4270_:
{
uint32_t v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; uint8_t v___x_4275_; 
v___x_4272_ = lean_uint8_to_uint32(v___y_4271_);
v___x_4273_ = lean_unsigned_to_nat(1u);
v___x_4274_ = lean_nat_add(v_pos_4006_, v___x_4273_);
v___x_4275_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4005_, v___x_4274_);
if (v___x_4275_ == 0)
{
lean_object* v___x_4276_; lean_object* v___x_4277_; uint8_t v___x_4278_; 
lean_dec(v___x_4274_);
v___x_4276_ = lean_box(v___x_4014_);
v___x_4277_ = l_outOfBounds___redArg(v___x_4276_);
lean_dec(v___x_4276_);
v___x_4278_ = lean_unbox(v___x_4277_);
lean_dec(v___x_4277_);
v___y_4257_ = v___x_4272_;
v___y_4258_ = v___x_4278_;
goto v___jp_4256_;
}
else
{
uint8_t v___x_4279_; 
v___x_4279_ = lean_byte_array_fget(v_b_4005_, v___x_4274_);
lean_dec(v___x_4274_);
v___y_4257_ = v___x_4272_;
v___y_4258_ = v___x_4279_;
goto v___jp_4256_;
}
}
}
else
{
lean_object* v___x_4285_; 
lean_dec(v___x_4012_);
lean_del_object(v___x_4008_);
lean_dec(v_pos_4006_);
lean_dec_ref(v_b_4005_);
v___x_4285_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_readRange___closed__2));
return v___x_4285_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString(lean_object* v_strings_4288_, uint32_t v_index_4289_, lean_object* v_what_4290_, lean_object* v_a_4291_){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; uint8_t v___x_4294_; 
v___x_4292_ = lean_uint32_to_nat(v_index_4289_);
v___x_4293_ = lean_array_get_size(v_strings_4288_);
v___x_4294_ = lean_nat_dec_lt(v___x_4292_, v___x_4293_);
if (v___x_4294_ == 0)
{
lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; 
lean_dec_ref(v_a_4291_);
v___x_4295_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___closed__0));
v___x_4296_ = lean_string_append(v_what_4290_, v___x_4295_);
v___x_4297_ = l_Nat_reprFast(v___x_4292_);
lean_dec(v___x_4292_);
v___x_4298_ = lean_string_append(v___x_4296_, v___x_4297_);
lean_dec_ref(v___x_4297_);
v___x_4299_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4299_, 0, v___x_4298_);
v___x_4300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4299_);
return v___x_4300_;
}
else
{
lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; 
lean_dec_ref(v_what_4290_);
v___x_4301_ = lean_array_fget_borrowed(v_strings_4288_, v___x_4292_);
lean_dec(v___x_4292_);
lean_inc(v___x_4301_);
v___x_4302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
lean_ctor_set(v___x_4302_, 1, v_a_4291_);
v___x_4303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4302_);
return v___x_4303_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString___boxed(lean_object* v_strings_4304_, lean_object* v_index_4305_, lean_object* v_what_4306_, lean_object* v_a_4307_){
_start:
{
uint32_t v_index_boxed_4308_; lean_object* v_res_4309_; 
v_index_boxed_4308_ = lean_unbox_uint32(v_index_4305_);
lean_dec(v_index_4305_);
v_res_4309_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_lookupString(v_strings_4304_, v_index_boxed_4308_, v_what_4306_, v_a_4307_);
lean_dec_ref(v_strings_4304_);
return v_res_4309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(lean_object* v_fst_4317_, lean_object* v_range_4318_, lean_object* v_b_4319_, lean_object* v_i_4320_, lean_object* v___y_4321_){
_start:
{
lean_object* v_stop_4322_; lean_object* v_step_4323_; lean_object* v_a_4325_; lean_object* v_snd_4326_; uint32_t v___y_4330_; uint32_t v___y_4331_; lean_object* v___y_4332_; uint32_t v___y_4333_; lean_object* v___y_4334_; lean_object* v___y_4335_; uint8_t v___y_4336_; uint8_t v___x_4362_; 
v_stop_4322_ = lean_ctor_get(v_range_4318_, 1);
v_step_4323_ = lean_ctor_get(v_range_4318_, 2);
v___x_4362_ = lean_nat_dec_lt(v_i_4320_, v_stop_4322_);
if (v___x_4362_ == 0)
{
lean_object* v___x_4363_; lean_object* v___x_4364_; 
lean_dec(v_i_4320_);
v___x_4363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4363_, 0, v_b_4319_);
lean_ctor_set(v___x_4363_, 1, v___y_4321_);
v___x_4364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4364_, 0, v___x_4363_);
return v___x_4364_;
}
else
{
lean_object* v_b_4365_; lean_object* v_pos_4366_; lean_object* v___x_4368_; uint8_t v_isShared_4369_; uint8_t v_isSharedCheck_4578_; 
v_b_4365_ = lean_ctor_get(v___y_4321_, 0);
v_pos_4366_ = lean_ctor_get(v___y_4321_, 1);
v_isSharedCheck_4578_ = !lean_is_exclusive(v___y_4321_);
if (v_isSharedCheck_4578_ == 0)
{
v___x_4368_ = v___y_4321_;
v_isShared_4369_ = v_isSharedCheck_4578_;
goto v_resetjp_4367_;
}
else
{
lean_inc(v_pos_4366_);
lean_inc(v_b_4365_);
lean_dec(v___y_4321_);
v___x_4368_ = lean_box(0);
v_isShared_4369_ = v_isSharedCheck_4578_;
goto v_resetjp_4367_;
}
v_resetjp_4367_:
{
lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4372_; uint8_t v___x_4373_; 
v___x_4370_ = lean_unsigned_to_nat(4u);
v___x_4371_ = lean_byte_array_size(v_b_4365_);
v___x_4372_ = lean_nat_add(v_pos_4366_, v___x_4370_);
v___x_4373_ = lean_nat_dec_lt(v___x_4371_, v___x_4372_);
if (v___x_4373_ == 0)
{
uint8_t v___x_4374_; uint32_t v___y_4376_; uint32_t v___y_4377_; uint32_t v___y_4378_; lean_object* v___y_4379_; lean_object* v___y_4380_; uint32_t v___y_4381_; lean_object* v___y_4382_; lean_object* v___y_4383_; uint8_t v___y_4384_; uint32_t v___y_4396_; uint32_t v___y_4397_; uint32_t v___y_4398_; uint32_t v___y_4399_; lean_object* v___y_4400_; uint32_t v___y_4401_; lean_object* v___y_4402_; lean_object* v___y_4403_; lean_object* v___y_4404_; uint8_t v___y_4405_; uint32_t v___y_4417_; uint32_t v___y_4418_; uint32_t v___y_4419_; uint32_t v___y_4420_; lean_object* v___y_4421_; lean_object* v___y_4422_; lean_object* v___y_4423_; lean_object* v___y_4424_; uint8_t v___y_4425_; uint32_t v___y_4435_; uint32_t v___y_4436_; uint32_t v___y_4437_; uint32_t v___y_4438_; uint32_t v___y_4439_; lean_object* v___y_4440_; uint8_t v___y_4441_; uint32_t v___y_4466_; uint32_t v___y_4467_; uint32_t v___y_4468_; uint32_t v___y_4469_; uint32_t v___y_4470_; lean_object* v___y_4471_; uint8_t v___y_4472_; uint32_t v___y_4484_; uint32_t v___y_4485_; uint32_t v___y_4486_; uint32_t v___y_4487_; lean_object* v___y_4488_; uint32_t v___y_4489_; uint8_t v___y_4490_; uint32_t v___y_4502_; uint32_t v___y_4503_; uint32_t v___y_4504_; uint32_t v___y_4505_; lean_object* v___y_4506_; uint8_t v___y_4507_; uint32_t v___y_4517_; uint32_t v___y_4518_; uint32_t v___y_4519_; uint8_t v___y_4520_; uint32_t v___y_4534_; uint32_t v___y_4535_; uint8_t v___y_4536_; uint32_t v___y_4549_; uint8_t v___y_4550_; uint8_t v___y_4563_; uint8_t v___x_4572_; 
v___x_4374_ = 0;
v___x_4572_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v_pos_4366_);
if (v___x_4572_ == 0)
{
lean_object* v___x_4573_; lean_object* v___x_4574_; uint8_t v___x_4575_; 
v___x_4573_ = lean_box(v___x_4374_);
v___x_4574_ = l_outOfBounds___redArg(v___x_4573_);
lean_dec(v___x_4573_);
v___x_4575_ = lean_unbox(v___x_4574_);
lean_dec(v___x_4574_);
v___y_4563_ = v___x_4575_;
goto v___jp_4562_;
}
else
{
uint8_t v___x_4576_; 
v___x_4576_ = lean_byte_array_fget(v_b_4365_, v_pos_4366_);
v___y_4563_ = v___x_4576_;
goto v___jp_4562_;
}
v___jp_4375_:
{
uint32_t v___x_4385_; uint32_t v___x_4386_; uint32_t v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4385_ = lean_uint8_to_uint32(v___y_4384_);
v___x_4386_ = lean_uint32_shift_left(v___x_4385_, v___y_4378_);
v___x_4387_ = lean_uint32_lor(v___y_4381_, v___x_4386_);
v___x_4388_ = lean_unsigned_to_nat(3u);
v___x_4389_ = lean_nat_add(v___y_4382_, v___x_4388_);
lean_dec(v___y_4382_);
v___x_4390_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4389_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; lean_object* v___x_4392_; uint8_t v___x_4393_; 
lean_dec(v___x_4389_);
lean_dec_ref(v_b_4365_);
v___x_4391_ = lean_box(v___x_4374_);
v___x_4392_ = l_outOfBounds___redArg(v___x_4391_);
lean_dec(v___x_4391_);
v___x_4393_ = lean_unbox(v___x_4392_);
lean_dec(v___x_4392_);
v___y_4330_ = v___y_4376_;
v___y_4331_ = v___y_4377_;
v___y_4332_ = v___y_4379_;
v___y_4333_ = v___x_4387_;
v___y_4334_ = v___y_4380_;
v___y_4335_ = v___y_4383_;
v___y_4336_ = v___x_4393_;
goto v___jp_4329_;
}
else
{
uint8_t v___x_4394_; 
v___x_4394_ = lean_byte_array_fget(v_b_4365_, v___x_4389_);
lean_dec(v___x_4389_);
lean_dec_ref(v_b_4365_);
v___y_4330_ = v___y_4376_;
v___y_4331_ = v___y_4377_;
v___y_4332_ = v___y_4379_;
v___y_4333_ = v___x_4387_;
v___y_4334_ = v___y_4380_;
v___y_4335_ = v___y_4383_;
v___y_4336_ = v___x_4394_;
goto v___jp_4329_;
}
}
v___jp_4395_:
{
uint32_t v___x_4406_; uint32_t v___x_4407_; uint32_t v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; uint8_t v___x_4411_; 
v___x_4406_ = lean_uint8_to_uint32(v___y_4405_);
v___x_4407_ = lean_uint32_shift_left(v___x_4406_, v___y_4398_);
v___x_4408_ = lean_uint32_lor(v___y_4401_, v___x_4407_);
v___x_4409_ = lean_unsigned_to_nat(2u);
v___x_4410_ = lean_nat_add(v___y_4403_, v___x_4409_);
v___x_4411_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4410_);
if (v___x_4411_ == 0)
{
lean_object* v___x_4412_; lean_object* v___x_4413_; uint8_t v___x_4414_; 
lean_dec(v___x_4410_);
v___x_4412_ = lean_box(v___x_4374_);
v___x_4413_ = l_outOfBounds___redArg(v___x_4412_);
lean_dec(v___x_4412_);
v___x_4414_ = lean_unbox(v___x_4413_);
lean_dec(v___x_4413_);
v___y_4376_ = v___y_4396_;
v___y_4377_ = v___y_4397_;
v___y_4378_ = v___y_4399_;
v___y_4379_ = v___y_4400_;
v___y_4380_ = v___y_4402_;
v___y_4381_ = v___x_4408_;
v___y_4382_ = v___y_4403_;
v___y_4383_ = v___y_4404_;
v___y_4384_ = v___x_4414_;
goto v___jp_4375_;
}
else
{
uint8_t v___x_4415_; 
v___x_4415_ = lean_byte_array_fget(v_b_4365_, v___x_4410_);
lean_dec(v___x_4410_);
v___y_4376_ = v___y_4396_;
v___y_4377_ = v___y_4397_;
v___y_4378_ = v___y_4399_;
v___y_4379_ = v___y_4400_;
v___y_4380_ = v___y_4402_;
v___y_4381_ = v___x_4408_;
v___y_4382_ = v___y_4403_;
v___y_4383_ = v___y_4404_;
v___y_4384_ = v___x_4415_;
goto v___jp_4375_;
}
}
v___jp_4416_:
{
uint32_t v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; uint8_t v___x_4429_; 
v___x_4426_ = lean_uint8_to_uint32(v___y_4425_);
v___x_4427_ = lean_unsigned_to_nat(1u);
v___x_4428_ = lean_nat_add(v___y_4423_, v___x_4427_);
v___x_4429_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4428_);
if (v___x_4429_ == 0)
{
lean_object* v___x_4430_; lean_object* v___x_4431_; uint8_t v___x_4432_; 
lean_dec(v___x_4428_);
v___x_4430_ = lean_box(v___x_4374_);
v___x_4431_ = l_outOfBounds___redArg(v___x_4430_);
lean_dec(v___x_4430_);
v___x_4432_ = lean_unbox(v___x_4431_);
lean_dec(v___x_4431_);
v___y_4396_ = v___y_4417_;
v___y_4397_ = v___y_4419_;
v___y_4398_ = v___y_4418_;
v___y_4399_ = v___y_4420_;
v___y_4400_ = v___y_4421_;
v___y_4401_ = v___x_4426_;
v___y_4402_ = v___y_4422_;
v___y_4403_ = v___y_4423_;
v___y_4404_ = v___y_4424_;
v___y_4405_ = v___x_4432_;
goto v___jp_4395_;
}
else
{
uint8_t v___x_4433_; 
v___x_4433_ = lean_byte_array_fget(v_b_4365_, v___x_4428_);
lean_dec(v___x_4428_);
v___y_4396_ = v___y_4417_;
v___y_4397_ = v___y_4419_;
v___y_4398_ = v___y_4418_;
v___y_4399_ = v___y_4420_;
v___y_4400_ = v___y_4421_;
v___y_4401_ = v___x_4426_;
v___y_4402_ = v___y_4422_;
v___y_4403_ = v___y_4423_;
v___y_4404_ = v___y_4424_;
v___y_4405_ = v___x_4433_;
goto v___jp_4395_;
}
}
v___jp_4434_:
{
uint32_t v___x_4442_; uint32_t v___x_4443_; uint32_t v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; uint8_t v___x_4447_; 
v___x_4442_ = lean_uint8_to_uint32(v___y_4441_);
v___x_4443_ = lean_uint32_shift_left(v___x_4442_, v___y_4437_);
v___x_4444_ = lean_uint32_lor(v___y_4439_, v___x_4443_);
v___x_4445_ = lean_uint32_to_nat(v___x_4444_);
v___x_4446_ = lean_array_get_size(v_fst_4317_);
v___x_4447_ = lean_nat_dec_lt(v___x_4445_, v___x_4446_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; 
lean_dec(v___y_4440_);
lean_del_object(v___x_4368_);
lean_dec_ref(v_b_4365_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4448_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0));
v___x_4449_ = l_Nat_reprFast(v___x_4445_);
lean_dec(v___x_4445_);
v___x_4450_ = lean_string_append(v___x_4448_, v___x_4449_);
lean_dec_ref(v___x_4449_);
v___x_4451_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4451_, 0, v___x_4450_);
v___x_4452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4452_, 0, v___x_4451_);
return v___x_4452_;
}
else
{
lean_object* v___x_4453_; uint8_t v___x_4454_; 
v___x_4453_ = lean_nat_add(v___y_4440_, v___x_4370_);
v___x_4454_ = lean_nat_dec_lt(v___x_4371_, v___x_4453_);
if (v___x_4454_ == 0)
{
lean_object* v___x_4455_; lean_object* v___x_4457_; 
v___x_4455_ = lean_array_fget_borrowed(v_fst_4317_, v___x_4445_);
lean_dec(v___x_4445_);
lean_inc_ref(v_b_4365_);
if (v_isShared_4369_ == 0)
{
lean_ctor_set(v___x_4368_, 1, v___x_4453_);
v___x_4457_ = v___x_4368_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v_b_4365_);
lean_ctor_set(v_reuseFailAlloc_4463_, 1, v___x_4453_);
v___x_4457_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
uint8_t v___x_4458_; 
v___x_4458_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___y_4440_);
if (v___x_4458_ == 0)
{
lean_object* v___x_4459_; lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4459_ = lean_box(v___x_4374_);
v___x_4460_ = l_outOfBounds___redArg(v___x_4459_);
lean_dec(v___x_4459_);
v___x_4461_ = lean_unbox(v___x_4460_);
lean_dec(v___x_4460_);
lean_inc(v___x_4455_);
v___y_4417_ = v___y_4435_;
v___y_4418_ = v___y_4436_;
v___y_4419_ = v___y_4437_;
v___y_4420_ = v___y_4438_;
v___y_4421_ = v___x_4455_;
v___y_4422_ = v___x_4457_;
v___y_4423_ = v___y_4440_;
v___y_4424_ = v___x_4446_;
v___y_4425_ = v___x_4461_;
goto v___jp_4416_;
}
else
{
uint8_t v___x_4462_; 
v___x_4462_ = lean_byte_array_fget(v_b_4365_, v___y_4440_);
lean_inc(v___x_4455_);
v___y_4417_ = v___y_4435_;
v___y_4418_ = v___y_4436_;
v___y_4419_ = v___y_4437_;
v___y_4420_ = v___y_4438_;
v___y_4421_ = v___x_4455_;
v___y_4422_ = v___x_4457_;
v___y_4423_ = v___y_4440_;
v___y_4424_ = v___x_4446_;
v___y_4425_ = v___x_4462_;
goto v___jp_4416_;
}
}
}
else
{
lean_object* v___x_4464_; 
lean_dec(v___x_4453_);
lean_dec(v___x_4445_);
lean_dec(v___y_4440_);
lean_del_object(v___x_4368_);
lean_dec_ref(v_b_4365_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4464_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4));
return v___x_4464_;
}
}
}
v___jp_4465_:
{
uint32_t v___x_4473_; uint32_t v___x_4474_; uint32_t v___x_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; uint8_t v___x_4478_; 
v___x_4473_ = lean_uint8_to_uint32(v___y_4472_);
v___x_4474_ = lean_uint32_shift_left(v___x_4473_, v___y_4469_);
v___x_4475_ = lean_uint32_lor(v___y_4470_, v___x_4474_);
v___x_4476_ = lean_unsigned_to_nat(3u);
v___x_4477_ = lean_nat_add(v___x_4372_, v___x_4476_);
lean_dec(v___x_4372_);
v___x_4478_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4477_);
if (v___x_4478_ == 0)
{
lean_object* v___x_4479_; lean_object* v___x_4480_; uint8_t v___x_4481_; 
lean_dec(v___x_4477_);
v___x_4479_ = lean_box(v___x_4374_);
v___x_4480_ = l_outOfBounds___redArg(v___x_4479_);
lean_dec(v___x_4479_);
v___x_4481_ = lean_unbox(v___x_4480_);
lean_dec(v___x_4480_);
v___y_4435_ = v___y_4466_;
v___y_4436_ = v___y_4468_;
v___y_4437_ = v___y_4467_;
v___y_4438_ = v___y_4469_;
v___y_4439_ = v___x_4475_;
v___y_4440_ = v___y_4471_;
v___y_4441_ = v___x_4481_;
goto v___jp_4434_;
}
else
{
uint8_t v___x_4482_; 
v___x_4482_ = lean_byte_array_fget(v_b_4365_, v___x_4477_);
lean_dec(v___x_4477_);
v___y_4435_ = v___y_4466_;
v___y_4436_ = v___y_4468_;
v___y_4437_ = v___y_4467_;
v___y_4438_ = v___y_4469_;
v___y_4439_ = v___x_4475_;
v___y_4440_ = v___y_4471_;
v___y_4441_ = v___x_4482_;
goto v___jp_4434_;
}
}
v___jp_4483_:
{
uint32_t v___x_4491_; uint32_t v___x_4492_; uint32_t v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; uint8_t v___x_4496_; 
v___x_4491_ = lean_uint8_to_uint32(v___y_4490_);
v___x_4492_ = lean_uint32_shift_left(v___x_4491_, v___y_4486_);
v___x_4493_ = lean_uint32_lor(v___y_4489_, v___x_4492_);
v___x_4494_ = lean_unsigned_to_nat(2u);
v___x_4495_ = lean_nat_add(v___x_4372_, v___x_4494_);
v___x_4496_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4495_);
if (v___x_4496_ == 0)
{
lean_object* v___x_4497_; lean_object* v___x_4498_; uint8_t v___x_4499_; 
lean_dec(v___x_4495_);
v___x_4497_ = lean_box(v___x_4374_);
v___x_4498_ = l_outOfBounds___redArg(v___x_4497_);
lean_dec(v___x_4497_);
v___x_4499_ = lean_unbox(v___x_4498_);
lean_dec(v___x_4498_);
v___y_4466_ = v___y_4484_;
v___y_4467_ = v___y_4485_;
v___y_4468_ = v___y_4486_;
v___y_4469_ = v___y_4487_;
v___y_4470_ = v___x_4493_;
v___y_4471_ = v___y_4488_;
v___y_4472_ = v___x_4499_;
goto v___jp_4465_;
}
else
{
uint8_t v___x_4500_; 
v___x_4500_ = lean_byte_array_fget(v_b_4365_, v___x_4495_);
lean_dec(v___x_4495_);
v___y_4466_ = v___y_4484_;
v___y_4467_ = v___y_4485_;
v___y_4468_ = v___y_4486_;
v___y_4469_ = v___y_4487_;
v___y_4470_ = v___x_4493_;
v___y_4471_ = v___y_4488_;
v___y_4472_ = v___x_4500_;
goto v___jp_4465_;
}
}
v___jp_4501_:
{
uint32_t v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; uint8_t v___x_4511_; 
v___x_4508_ = lean_uint8_to_uint32(v___y_4507_);
v___x_4509_ = lean_unsigned_to_nat(1u);
v___x_4510_ = lean_nat_add(v___x_4372_, v___x_4509_);
v___x_4511_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4510_);
if (v___x_4511_ == 0)
{
lean_object* v___x_4512_; lean_object* v___x_4513_; uint8_t v___x_4514_; 
lean_dec(v___x_4510_);
v___x_4512_ = lean_box(v___x_4374_);
v___x_4513_ = l_outOfBounds___redArg(v___x_4512_);
lean_dec(v___x_4512_);
v___x_4514_ = lean_unbox(v___x_4513_);
lean_dec(v___x_4513_);
v___y_4484_ = v___y_4502_;
v___y_4485_ = v___y_4504_;
v___y_4486_ = v___y_4503_;
v___y_4487_ = v___y_4505_;
v___y_4488_ = v___y_4506_;
v___y_4489_ = v___x_4508_;
v___y_4490_ = v___x_4514_;
goto v___jp_4483_;
}
else
{
uint8_t v___x_4515_; 
v___x_4515_ = lean_byte_array_fget(v_b_4365_, v___x_4510_);
lean_dec(v___x_4510_);
v___y_4484_ = v___y_4502_;
v___y_4485_ = v___y_4504_;
v___y_4486_ = v___y_4503_;
v___y_4487_ = v___y_4505_;
v___y_4488_ = v___y_4506_;
v___y_4489_ = v___x_4508_;
v___y_4490_ = v___x_4515_;
goto v___jp_4483_;
}
}
v___jp_4516_:
{
lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4521_ = lean_nat_add(v___x_4372_, v___x_4370_);
v___x_4522_ = lean_nat_dec_lt(v___x_4371_, v___x_4521_);
if (v___x_4522_ == 0)
{
uint32_t v___x_4523_; uint32_t v___x_4524_; uint32_t v___x_4525_; uint32_t v___x_4526_; uint8_t v___x_4527_; 
v___x_4523_ = lean_uint8_to_uint32(v___y_4520_);
v___x_4524_ = 24;
v___x_4525_ = lean_uint32_shift_left(v___x_4523_, v___x_4524_);
v___x_4526_ = lean_uint32_lor(v___y_4517_, v___x_4525_);
v___x_4527_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4372_);
if (v___x_4527_ == 0)
{
lean_object* v___x_4528_; lean_object* v___x_4529_; uint8_t v___x_4530_; 
v___x_4528_ = lean_box(v___x_4374_);
v___x_4529_ = l_outOfBounds___redArg(v___x_4528_);
lean_dec(v___x_4528_);
v___x_4530_ = lean_unbox(v___x_4529_);
lean_dec(v___x_4529_);
v___y_4502_ = v___x_4526_;
v___y_4503_ = v___y_4518_;
v___y_4504_ = v___x_4524_;
v___y_4505_ = v___y_4519_;
v___y_4506_ = v___x_4521_;
v___y_4507_ = v___x_4530_;
goto v___jp_4501_;
}
else
{
uint8_t v___x_4531_; 
v___x_4531_ = lean_byte_array_fget(v_b_4365_, v___x_4372_);
v___y_4502_ = v___x_4526_;
v___y_4503_ = v___y_4518_;
v___y_4504_ = v___x_4524_;
v___y_4505_ = v___y_4519_;
v___y_4506_ = v___x_4521_;
v___y_4507_ = v___x_4531_;
goto v___jp_4501_;
}
}
else
{
lean_object* v___x_4532_; 
lean_dec(v___x_4521_);
lean_dec(v___x_4372_);
lean_del_object(v___x_4368_);
lean_dec_ref(v_b_4365_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4532_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4));
return v___x_4532_;
}
}
v___jp_4533_:
{
uint32_t v___x_4537_; uint32_t v___x_4538_; uint32_t v___x_4539_; uint32_t v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; uint8_t v___x_4543_; 
v___x_4537_ = lean_uint8_to_uint32(v___y_4536_);
v___x_4538_ = 16;
v___x_4539_ = lean_uint32_shift_left(v___x_4537_, v___x_4538_);
v___x_4540_ = lean_uint32_lor(v___y_4534_, v___x_4539_);
v___x_4541_ = lean_unsigned_to_nat(3u);
v___x_4542_ = lean_nat_add(v_pos_4366_, v___x_4541_);
lean_dec(v_pos_4366_);
v___x_4543_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4542_);
if (v___x_4543_ == 0)
{
lean_object* v___x_4544_; lean_object* v___x_4545_; uint8_t v___x_4546_; 
lean_dec(v___x_4542_);
v___x_4544_ = lean_box(v___x_4374_);
v___x_4545_ = l_outOfBounds___redArg(v___x_4544_);
lean_dec(v___x_4544_);
v___x_4546_ = lean_unbox(v___x_4545_);
lean_dec(v___x_4545_);
v___y_4517_ = v___x_4540_;
v___y_4518_ = v___y_4535_;
v___y_4519_ = v___x_4538_;
v___y_4520_ = v___x_4546_;
goto v___jp_4516_;
}
else
{
uint8_t v___x_4547_; 
v___x_4547_ = lean_byte_array_fget(v_b_4365_, v___x_4542_);
lean_dec(v___x_4542_);
v___y_4517_ = v___x_4540_;
v___y_4518_ = v___y_4535_;
v___y_4519_ = v___x_4538_;
v___y_4520_ = v___x_4547_;
goto v___jp_4516_;
}
}
v___jp_4548_:
{
uint32_t v___x_4551_; uint32_t v___x_4552_; uint32_t v___x_4553_; uint32_t v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; uint8_t v___x_4557_; 
v___x_4551_ = lean_uint8_to_uint32(v___y_4550_);
v___x_4552_ = 8;
v___x_4553_ = lean_uint32_shift_left(v___x_4551_, v___x_4552_);
v___x_4554_ = lean_uint32_lor(v___y_4549_, v___x_4553_);
v___x_4555_ = lean_unsigned_to_nat(2u);
v___x_4556_ = lean_nat_add(v_pos_4366_, v___x_4555_);
v___x_4557_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4556_);
if (v___x_4557_ == 0)
{
lean_object* v___x_4558_; lean_object* v___x_4559_; uint8_t v___x_4560_; 
lean_dec(v___x_4556_);
v___x_4558_ = lean_box(v___x_4374_);
v___x_4559_ = l_outOfBounds___redArg(v___x_4558_);
lean_dec(v___x_4558_);
v___x_4560_ = lean_unbox(v___x_4559_);
lean_dec(v___x_4559_);
v___y_4534_ = v___x_4554_;
v___y_4535_ = v___x_4552_;
v___y_4536_ = v___x_4560_;
goto v___jp_4533_;
}
else
{
uint8_t v___x_4561_; 
v___x_4561_ = lean_byte_array_fget(v_b_4365_, v___x_4556_);
lean_dec(v___x_4556_);
v___y_4534_ = v___x_4554_;
v___y_4535_ = v___x_4552_;
v___y_4536_ = v___x_4561_;
goto v___jp_4533_;
}
}
v___jp_4562_:
{
uint32_t v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; uint8_t v___x_4567_; 
v___x_4564_ = lean_uint8_to_uint32(v___y_4563_);
v___x_4565_ = lean_unsigned_to_nat(1u);
v___x_4566_ = lean_nat_add(v_pos_4366_, v___x_4565_);
v___x_4567_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4365_, v___x_4566_);
if (v___x_4567_ == 0)
{
lean_object* v___x_4568_; lean_object* v___x_4569_; uint8_t v___x_4570_; 
lean_dec(v___x_4566_);
v___x_4568_ = lean_box(v___x_4374_);
v___x_4569_ = l_outOfBounds___redArg(v___x_4568_);
lean_dec(v___x_4568_);
v___x_4570_ = lean_unbox(v___x_4569_);
lean_dec(v___x_4569_);
v___y_4549_ = v___x_4564_;
v___y_4550_ = v___x_4570_;
goto v___jp_4548_;
}
else
{
uint8_t v___x_4571_; 
v___x_4571_ = lean_byte_array_fget(v_b_4365_, v___x_4566_);
lean_dec(v___x_4566_);
v___y_4549_ = v___x_4564_;
v___y_4550_ = v___x_4571_;
goto v___jp_4548_;
}
}
}
else
{
lean_object* v___x_4577_; 
lean_dec(v___x_4372_);
lean_del_object(v___x_4368_);
lean_dec(v_pos_4366_);
lean_dec_ref(v_b_4365_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4577_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__4));
return v___x_4577_;
}
}
}
v___jp_4324_:
{
lean_object* v___x_4327_; 
v___x_4327_ = lean_nat_add(v_i_4320_, v_step_4323_);
lean_dec(v_i_4320_);
v_b_4319_ = v_a_4325_;
v_i_4320_ = v___x_4327_;
v___y_4321_ = v_snd_4326_;
goto _start;
}
v___jp_4329_:
{
uint32_t v___x_4337_; uint32_t v___x_4338_; uint32_t v___x_4339_; lean_object* v___x_4340_; uint8_t v___x_4341_; 
v___x_4337_ = lean_uint8_to_uint32(v___y_4336_);
v___x_4338_ = lean_uint32_shift_left(v___x_4337_, v___y_4331_);
v___x_4339_ = lean_uint32_lor(v___y_4333_, v___x_4338_);
v___x_4340_ = lean_uint32_to_nat(v___x_4339_);
v___x_4341_ = lean_nat_dec_lt(v___x_4340_, v___y_4335_);
lean_dec(v___y_4335_);
if (v___x_4341_ == 0)
{
lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; 
lean_dec_ref(v___y_4334_);
lean_dec_ref(v___y_4332_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4342_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__0));
v___x_4343_ = l_Nat_reprFast(v___x_4340_);
lean_dec(v___x_4340_);
v___x_4344_ = lean_string_append(v___x_4342_, v___x_4343_);
lean_dec_ref(v___x_4343_);
v___x_4345_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4345_, 0, v___x_4344_);
v___x_4346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4346_, 0, v___x_4345_);
return v___x_4346_;
}
else
{
lean_object* v___x_4347_; uint32_t v___x_4348_; uint8_t v___x_4349_; 
v___x_4347_ = lean_array_fget_borrowed(v_fst_4317_, v___x_4340_);
lean_dec(v___x_4340_);
v___x_4348_ = 0;
v___x_4349_ = lean_uint32_dec_eq(v___y_4330_, v___x_4348_);
if (v___x_4349_ == 0)
{
uint32_t v___x_4350_; uint8_t v___x_4351_; 
v___x_4350_ = 1;
v___x_4351_ = lean_uint32_dec_eq(v___y_4330_, v___x_4350_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; 
lean_dec_ref(v___y_4334_);
lean_dec_ref(v___y_4332_);
lean_dec(v_i_4320_);
lean_dec_ref(v_b_4319_);
v___x_4352_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___closed__1));
v___x_4353_ = lean_uint32_to_nat(v___y_4330_);
v___x_4354_ = l_Nat_reprFast(v___x_4353_);
lean_dec(v___x_4353_);
v___x_4355_ = lean_string_append(v___x_4352_, v___x_4354_);
lean_dec_ref(v___x_4354_);
v___x_4356_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_4356_, 0, v___x_4355_);
v___x_4357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4357_, 0, v___x_4356_);
return v___x_4357_;
}
else
{
lean_object* v___x_4358_; lean_object* v___x_4359_; 
lean_inc(v___x_4347_);
v___x_4358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4358_, 0, v___y_4332_);
lean_ctor_set(v___x_4358_, 1, v___x_4347_);
v___x_4359_ = lean_array_push(v_b_4319_, v___x_4358_);
v_a_4325_ = v___x_4359_;
v_snd_4326_ = v___y_4334_;
goto v___jp_4324_;
}
}
else
{
lean_object* v___x_4360_; lean_object* v___x_4361_; 
lean_inc(v___x_4347_);
v___x_4360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4360_, 0, v___y_4332_);
lean_ctor_set(v___x_4360_, 1, v___x_4347_);
v___x_4361_ = lean_array_push(v_b_4319_, v___x_4360_);
v_a_4325_ = v___x_4361_;
v_snd_4326_ = v___y_4334_;
goto v___jp_4324_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg___boxed(lean_object* v_fst_4579_, lean_object* v_range_4580_, lean_object* v_b_4581_, lean_object* v_i_4582_, lean_object* v___y_4583_){
_start:
{
lean_object* v_res_4584_; 
v_res_4584_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v_fst_4579_, v_range_4580_, v_b_4581_, v_i_4582_, v___y_4583_);
lean_dec_ref(v_range_4580_);
lean_dec_ref(v_fst_4579_);
return v_res_4584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(lean_object* v_fst_4593_, lean_object* v_range_4594_, lean_object* v_b_4595_, lean_object* v_i_4596_, lean_object* v___y_4597_){
_start:
{
lean_object* v_stop_4598_; lean_object* v_step_4599_; lean_object* v___y_4601_; lean_object* v___y_4602_; lean_object* v___y_4603_; uint32_t v___y_4604_; lean_object* v___y_4605_; uint32_t v___y_4606_; lean_object* v___y_4607_; uint32_t v___y_4608_; uint32_t v___y_4609_; uint32_t v___y_4610_; lean_object* v___y_4611_; uint8_t v___y_4612_; uint8_t v___x_4624_; 
v_stop_4598_ = lean_ctor_get(v_range_4594_, 1);
v_step_4599_ = lean_ctor_get(v_range_4594_, 2);
v___x_4624_ = lean_nat_dec_lt(v_i_4596_, v_stop_4598_);
if (v___x_4624_ == 0)
{
lean_object* v___x_4625_; lean_object* v___x_4626_; 
lean_dec(v_i_4596_);
v___x_4625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4625_, 0, v_b_4595_);
lean_ctor_set(v___x_4625_, 1, v___y_4597_);
v___x_4626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4626_, 0, v___x_4625_);
return v___x_4626_;
}
else
{
lean_object* v_b_4627_; lean_object* v_pos_4628_; lean_object* v___x_4630_; uint8_t v_isShared_4631_; uint8_t v_isSharedCheck_5381_; 
v_b_4627_ = lean_ctor_get(v___y_4597_, 0);
v_pos_4628_ = lean_ctor_get(v___y_4597_, 1);
v_isSharedCheck_5381_ = !lean_is_exclusive(v___y_4597_);
if (v_isSharedCheck_5381_ == 0)
{
v___x_4630_ = v___y_4597_;
v_isShared_4631_ = v_isSharedCheck_5381_;
goto v_resetjp_4629_;
}
else
{
lean_inc(v_pos_4628_);
lean_inc(v_b_4627_);
lean_dec(v___y_4597_);
v___x_4630_ = lean_box(0);
v_isShared_4631_ = v_isSharedCheck_5381_;
goto v_resetjp_4629_;
}
v_resetjp_4629_:
{
lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; uint8_t v___x_4635_; 
v___x_4632_ = lean_unsigned_to_nat(4u);
v___x_4633_ = lean_byte_array_size(v_b_4627_);
v___x_4634_ = lean_nat_add(v_pos_4628_, v___x_4632_);
v___x_4635_ = lean_nat_dec_lt(v___x_4633_, v___x_4634_);
if (v___x_4635_ == 0)
{
uint8_t v___x_4636_; lean_object* v___y_4638_; lean_object* v___y_4639_; uint32_t v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4642_; lean_object* v___y_4643_; uint32_t v___y_4644_; lean_object* v___y_4645_; uint32_t v___y_4646_; uint32_t v___y_4647_; uint32_t v___y_4648_; uint32_t v___y_4649_; lean_object* v___y_4650_; uint8_t v___y_4651_; lean_object* v___y_4663_; uint32_t v___y_4664_; lean_object* v___y_4665_; uint32_t v___y_4666_; lean_object* v___y_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; uint32_t v___y_4670_; uint32_t v___y_4671_; lean_object* v___y_4672_; uint32_t v___y_4673_; uint32_t v___y_4674_; uint32_t v___y_4675_; lean_object* v___y_4676_; uint8_t v___y_4677_; lean_object* v___y_4689_; lean_object* v___y_4690_; uint32_t v___y_4691_; lean_object* v___y_4692_; lean_object* v___y_4693_; lean_object* v___y_4694_; uint32_t v___y_4695_; uint32_t v___y_4696_; lean_object* v___y_4697_; uint32_t v___y_4698_; uint32_t v___y_4699_; uint32_t v___y_4700_; lean_object* v___y_4701_; uint8_t v___y_4702_; lean_object* v___y_4712_; lean_object* v___y_4713_; lean_object* v___y_4714_; lean_object* v___y_4715_; uint32_t v___y_4716_; uint32_t v___y_4717_; uint32_t v___y_4718_; lean_object* v___y_4719_; uint32_t v___y_4720_; uint32_t v___y_4721_; lean_object* v___y_4722_; uint32_t v___y_4723_; uint8_t v___y_4724_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4742_; uint32_t v___y_4743_; lean_object* v___y_4744_; lean_object* v___y_4745_; lean_object* v___y_4746_; uint32_t v___y_4747_; uint32_t v___y_4748_; uint32_t v___y_4749_; uint32_t v___y_4750_; uint32_t v___y_4751_; lean_object* v___y_4752_; uint8_t v___y_4753_; lean_object* v___y_4765_; lean_object* v___y_4766_; lean_object* v___y_4767_; uint32_t v___y_4768_; uint32_t v___y_4769_; lean_object* v___y_4770_; lean_object* v___y_4771_; lean_object* v___y_4772_; uint32_t v___y_4773_; uint32_t v___y_4774_; uint32_t v___y_4775_; uint32_t v___y_4776_; lean_object* v___y_4777_; uint8_t v___y_4778_; lean_object* v___y_4790_; lean_object* v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; uint32_t v___y_4794_; uint32_t v___y_4795_; uint32_t v___y_4796_; lean_object* v___y_4797_; lean_object* v___y_4798_; uint32_t v___y_4799_; uint32_t v___y_4800_; lean_object* v___y_4801_; uint8_t v___y_4802_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___y_4814_; uint32_t v___y_4815_; uint32_t v___y_4816_; uint32_t v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; uint32_t v___y_4820_; uint32_t v___y_4821_; lean_object* v___y_4822_; uint8_t v___y_4823_; lean_object* v___y_4836_; lean_object* v___y_4837_; lean_object* v___y_4838_; uint32_t v___y_4839_; uint32_t v___y_4840_; lean_object* v___y_4841_; uint32_t v___y_4842_; lean_object* v___y_4843_; lean_object* v___y_4844_; uint32_t v___y_4845_; lean_object* v___y_4846_; uint32_t v___y_4847_; uint8_t v___y_4848_; lean_object* v___y_4860_; lean_object* v___y_4861_; lean_object* v___y_4862_; uint32_t v___y_4863_; uint32_t v___y_4864_; lean_object* v___y_4865_; uint32_t v___y_4866_; lean_object* v___y_4867_; lean_object* v___y_4868_; uint32_t v___y_4869_; uint32_t v___y_4870_; lean_object* v___y_4871_; uint8_t v___y_4872_; lean_object* v___y_4884_; lean_object* v___y_4885_; lean_object* v___y_4886_; uint32_t v___y_4887_; uint32_t v___y_4888_; lean_object* v___y_4889_; uint32_t v___y_4890_; lean_object* v___y_4891_; lean_object* v___y_4892_; uint32_t v___y_4893_; lean_object* v___y_4894_; uint8_t v___y_4895_; lean_object* v___y_4905_; lean_object* v___y_4906_; lean_object* v___y_4907_; uint32_t v___y_4908_; uint32_t v___y_4909_; lean_object* v___y_4910_; lean_object* v___y_4911_; uint32_t v___y_4912_; uint32_t v___y_4913_; lean_object* v___y_4914_; uint8_t v___y_4915_; lean_object* v___y_4928_; lean_object* v___y_4929_; lean_object* v___y_4930_; uint32_t v___y_4931_; uint32_t v___y_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; uint32_t v___y_4935_; uint32_t v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; uint8_t v___y_4939_; lean_object* v___y_4951_; lean_object* v___y_4952_; lean_object* v___y_4953_; uint32_t v___y_4954_; uint32_t v___y_4955_; lean_object* v___y_4956_; lean_object* v___y_4957_; uint32_t v___y_4958_; uint32_t v___y_4959_; lean_object* v___y_4960_; lean_object* v___y_4961_; uint8_t v___y_4962_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v___y_4976_; uint32_t v___y_4977_; uint32_t v___y_4978_; lean_object* v___y_4979_; lean_object* v___y_4980_; uint32_t v___y_4981_; lean_object* v___y_4982_; lean_object* v___y_4983_; uint8_t v___y_4984_; lean_object* v___y_4994_; uint32_t v___y_4995_; uint32_t v___y_4996_; uint32_t v___y_4997_; uint32_t v___y_4998_; uint32_t v___y_4999_; uint32_t v___y_5000_; uint32_t v___y_5001_; lean_object* v___y_5002_; uint8_t v___y_5003_; lean_object* v___y_5020_; lean_object* v___y_5021_; uint32_t v___y_5022_; uint32_t v___y_5023_; uint32_t v___y_5024_; uint32_t v___y_5025_; uint32_t v___y_5026_; uint32_t v___y_5027_; lean_object* v___y_5028_; uint32_t v___y_5029_; uint8_t v___y_5030_; uint32_t v___y_5042_; lean_object* v___y_5043_; lean_object* v___y_5044_; uint32_t v___y_5045_; uint32_t v___y_5046_; uint32_t v___y_5047_; uint32_t v___y_5048_; uint32_t v___y_5049_; uint32_t v___y_5050_; lean_object* v___y_5051_; uint8_t v___y_5052_; lean_object* v___y_5064_; lean_object* v___y_5065_; uint32_t v___y_5066_; uint32_t v___y_5067_; uint32_t v___y_5068_; uint32_t v___y_5069_; uint32_t v___y_5070_; uint32_t v___y_5071_; lean_object* v___y_5072_; uint8_t v___y_5073_; lean_object* v___y_5083_; lean_object* v___y_5084_; uint32_t v___y_5085_; uint32_t v___y_5086_; uint32_t v___y_5087_; uint32_t v___y_5088_; uint32_t v___y_5089_; uint32_t v___y_5090_; uint8_t v___y_5091_; lean_object* v___y_5104_; lean_object* v___y_5105_; uint32_t v___y_5106_; uint32_t v___y_5107_; uint32_t v___y_5108_; uint32_t v___y_5109_; uint32_t v___y_5110_; uint32_t v___y_5111_; lean_object* v___y_5112_; uint8_t v___y_5113_; lean_object* v___y_5125_; lean_object* v___y_5126_; uint32_t v___y_5127_; uint32_t v___y_5128_; uint32_t v___y_5129_; uint32_t v___y_5130_; uint32_t v___y_5131_; uint32_t v___y_5132_; lean_object* v___y_5133_; uint8_t v___y_5134_; lean_object* v___y_5146_; lean_object* v___y_5147_; uint32_t v___y_5148_; uint32_t v___y_5149_; uint32_t v___y_5150_; uint32_t v___y_5151_; uint32_t v___y_5152_; lean_object* v___y_5153_; uint8_t v___y_5154_; lean_object* v___y_5164_; uint32_t v___y_5165_; uint32_t v___y_5166_; uint32_t v___y_5167_; uint32_t v___y_5168_; lean_object* v___y_5169_; uint32_t v___y_5170_; uint8_t v___y_5171_; lean_object* v___y_5184_; uint32_t v___y_5185_; uint32_t v___y_5186_; uint32_t v___y_5187_; uint32_t v___y_5188_; uint32_t v___y_5189_; lean_object* v___y_5190_; lean_object* v___y_5191_; uint8_t v___y_5192_; lean_object* v___y_5204_; uint32_t v___y_5205_; uint32_t v___y_5206_; uint32_t v___y_5207_; uint32_t v___y_5208_; lean_object* v___y_5209_; uint32_t v___y_5210_; lean_object* v___y_5211_; uint8_t v___y_5212_; lean_object* v___y_5224_; uint32_t v___y_5225_; uint32_t v___y_5226_; uint32_t v___y_5227_; uint32_t v___y_5228_; lean_object* v___y_5229_; lean_object* v___y_5230_; uint8_t v___y_5231_; lean_object* v___y_5241_; uint32_t v___y_5242_; uint32_t v___y_5243_; uint32_t v___y_5244_; uint32_t v___y_5245_; lean_object* v___y_5246_; uint8_t v___y_5247_; lean_object* v___y_5260_; uint32_t v___y_5261_; uint32_t v___y_5262_; uint32_t v___y_5263_; lean_object* v___y_5264_; uint32_t v___y_5265_; uint8_t v___y_5266_; lean_object* v___y_5278_; uint32_t v___y_5279_; uint32_t v___y_5280_; uint32_t v___y_5281_; lean_object* v___y_5282_; uint32_t v___y_5283_; uint8_t v___y_5284_; lean_object* v___y_5296_; uint32_t v___y_5297_; uint32_t v___y_5298_; uint32_t v___y_5299_; lean_object* v___y_5300_; uint8_t v___y_5301_; uint32_t v___y_5311_; uint32_t v___y_5312_; uint32_t v___y_5313_; uint8_t v___y_5314_; uint32_t v___y_5337_; uint32_t v___y_5338_; uint8_t v___y_5339_; uint32_t v___y_5352_; uint8_t v___y_5353_; uint8_t v___y_5366_; uint8_t v___x_5375_; 
v___x_4636_ = 0;
v___x_5375_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v_pos_4628_);
if (v___x_5375_ == 0)
{
lean_object* v___x_5376_; lean_object* v___x_5377_; uint8_t v___x_5378_; 
v___x_5376_ = lean_box(v___x_4636_);
v___x_5377_ = l_outOfBounds___redArg(v___x_5376_);
lean_dec(v___x_5376_);
v___x_5378_ = lean_unbox(v___x_5377_);
lean_dec(v___x_5377_);
v___y_5366_ = v___x_5378_;
goto v___jp_5365_;
}
else
{
uint8_t v___x_5379_; 
v___x_5379_ = lean_byte_array_fget(v_b_4627_, v_pos_4628_);
v___y_5366_ = v___x_5379_;
goto v___jp_5365_;
}
v___jp_4637_:
{
uint32_t v___x_4652_; uint32_t v___x_4653_; uint32_t v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; uint8_t v___x_4657_; 
v___x_4652_ = lean_uint8_to_uint32(v___y_4651_);
v___x_4653_ = lean_uint32_shift_left(v___x_4652_, v___y_4644_);
v___x_4654_ = lean_uint32_lor(v___y_4648_, v___x_4653_);
v___x_4655_ = lean_unsigned_to_nat(3u);
v___x_4656_ = lean_nat_add(v___y_4643_, v___x_4655_);
lean_dec(v___y_4643_);
v___x_4657_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4656_);
if (v___x_4657_ == 0)
{
lean_object* v___x_4658_; lean_object* v___x_4659_; uint8_t v___x_4660_; 
lean_dec(v___x_4656_);
lean_dec_ref(v_b_4627_);
v___x_4658_ = lean_box(v___x_4636_);
v___x_4659_ = l_outOfBounds___redArg(v___x_4658_);
lean_dec(v___x_4658_);
v___x_4660_ = lean_unbox(v___x_4659_);
lean_dec(v___x_4659_);
v___y_4601_ = v___y_4638_;
v___y_4602_ = v___y_4641_;
v___y_4603_ = v___y_4642_;
v___y_4604_ = v___x_4654_;
v___y_4605_ = v___y_4645_;
v___y_4606_ = v___y_4646_;
v___y_4607_ = v___y_4639_;
v___y_4608_ = v___y_4640_;
v___y_4609_ = v___y_4647_;
v___y_4610_ = v___y_4649_;
v___y_4611_ = v___y_4650_;
v___y_4612_ = v___x_4660_;
goto v___jp_4600_;
}
else
{
uint8_t v___x_4661_; 
v___x_4661_ = lean_byte_array_fget(v_b_4627_, v___x_4656_);
lean_dec(v___x_4656_);
lean_dec_ref(v_b_4627_);
v___y_4601_ = v___y_4638_;
v___y_4602_ = v___y_4641_;
v___y_4603_ = v___y_4642_;
v___y_4604_ = v___x_4654_;
v___y_4605_ = v___y_4645_;
v___y_4606_ = v___y_4646_;
v___y_4607_ = v___y_4639_;
v___y_4608_ = v___y_4640_;
v___y_4609_ = v___y_4647_;
v___y_4610_ = v___y_4649_;
v___y_4611_ = v___y_4650_;
v___y_4612_ = v___x_4661_;
goto v___jp_4600_;
}
}
v___jp_4662_:
{
uint32_t v___x_4678_; uint32_t v___x_4679_; uint32_t v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; uint8_t v___x_4683_; 
v___x_4678_ = lean_uint8_to_uint32(v___y_4677_);
v___x_4679_ = lean_uint32_shift_left(v___x_4678_, v___y_4670_);
v___x_4680_ = lean_uint32_lor(v___y_4664_, v___x_4679_);
v___x_4681_ = lean_unsigned_to_nat(2u);
v___x_4682_ = lean_nat_add(v___y_4669_, v___x_4681_);
v___x_4683_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4682_);
if (v___x_4683_ == 0)
{
lean_object* v___x_4684_; lean_object* v___x_4685_; uint8_t v___x_4686_; 
lean_dec(v___x_4682_);
v___x_4684_ = lean_box(v___x_4636_);
v___x_4685_ = l_outOfBounds___redArg(v___x_4684_);
lean_dec(v___x_4684_);
v___x_4686_ = lean_unbox(v___x_4685_);
lean_dec(v___x_4685_);
v___y_4638_ = v___y_4663_;
v___y_4639_ = v___y_4665_;
v___y_4640_ = v___y_4666_;
v___y_4641_ = v___y_4667_;
v___y_4642_ = v___y_4668_;
v___y_4643_ = v___y_4669_;
v___y_4644_ = v___y_4671_;
v___y_4645_ = v___y_4672_;
v___y_4646_ = v___y_4673_;
v___y_4647_ = v___y_4674_;
v___y_4648_ = v___x_4680_;
v___y_4649_ = v___y_4675_;
v___y_4650_ = v___y_4676_;
v___y_4651_ = v___x_4686_;
goto v___jp_4637_;
}
else
{
uint8_t v___x_4687_; 
v___x_4687_ = lean_byte_array_fget(v_b_4627_, v___x_4682_);
lean_dec(v___x_4682_);
v___y_4638_ = v___y_4663_;
v___y_4639_ = v___y_4665_;
v___y_4640_ = v___y_4666_;
v___y_4641_ = v___y_4667_;
v___y_4642_ = v___y_4668_;
v___y_4643_ = v___y_4669_;
v___y_4644_ = v___y_4671_;
v___y_4645_ = v___y_4672_;
v___y_4646_ = v___y_4673_;
v___y_4647_ = v___y_4674_;
v___y_4648_ = v___x_4680_;
v___y_4649_ = v___y_4675_;
v___y_4650_ = v___y_4676_;
v___y_4651_ = v___x_4687_;
goto v___jp_4637_;
}
}
v___jp_4688_:
{
uint32_t v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; uint8_t v___x_4706_; 
v___x_4703_ = lean_uint8_to_uint32(v___y_4702_);
v___x_4704_ = lean_unsigned_to_nat(1u);
v___x_4705_ = lean_nat_add(v___y_4694_, v___x_4704_);
v___x_4706_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4705_);
if (v___x_4706_ == 0)
{
lean_object* v___x_4707_; lean_object* v___x_4708_; uint8_t v___x_4709_; 
lean_dec(v___x_4705_);
v___x_4707_ = lean_box(v___x_4636_);
v___x_4708_ = l_outOfBounds___redArg(v___x_4707_);
lean_dec(v___x_4707_);
v___x_4709_ = lean_unbox(v___x_4708_);
lean_dec(v___x_4708_);
v___y_4663_ = v___y_4689_;
v___y_4664_ = v___x_4703_;
v___y_4665_ = v___y_4690_;
v___y_4666_ = v___y_4691_;
v___y_4667_ = v___y_4692_;
v___y_4668_ = v___y_4693_;
v___y_4669_ = v___y_4694_;
v___y_4670_ = v___y_4695_;
v___y_4671_ = v___y_4696_;
v___y_4672_ = v___y_4697_;
v___y_4673_ = v___y_4698_;
v___y_4674_ = v___y_4699_;
v___y_4675_ = v___y_4700_;
v___y_4676_ = v___y_4701_;
v___y_4677_ = v___x_4709_;
goto v___jp_4662_;
}
else
{
uint8_t v___x_4710_; 
v___x_4710_ = lean_byte_array_fget(v_b_4627_, v___x_4705_);
lean_dec(v___x_4705_);
v___y_4663_ = v___y_4689_;
v___y_4664_ = v___x_4703_;
v___y_4665_ = v___y_4690_;
v___y_4666_ = v___y_4691_;
v___y_4667_ = v___y_4692_;
v___y_4668_ = v___y_4693_;
v___y_4669_ = v___y_4694_;
v___y_4670_ = v___y_4695_;
v___y_4671_ = v___y_4696_;
v___y_4672_ = v___y_4697_;
v___y_4673_ = v___y_4698_;
v___y_4674_ = v___y_4699_;
v___y_4675_ = v___y_4700_;
v___y_4676_ = v___y_4701_;
v___y_4677_ = v___x_4710_;
goto v___jp_4662_;
}
}
v___jp_4711_:
{
lean_object* v___x_4725_; uint8_t v___x_4726_; 
v___x_4725_ = lean_nat_add(v___y_4715_, v___x_4632_);
v___x_4726_ = lean_nat_dec_lt(v___x_4633_, v___x_4725_);
if (v___x_4726_ == 0)
{
uint32_t v___x_4727_; uint32_t v___x_4728_; uint32_t v___x_4729_; lean_object* v___x_4731_; 
v___x_4727_ = lean_uint8_to_uint32(v___y_4724_);
v___x_4728_ = lean_uint32_shift_left(v___x_4727_, v___y_4720_);
v___x_4729_ = lean_uint32_lor(v___y_4723_, v___x_4728_);
lean_inc_ref(v_b_4627_);
if (v_isShared_4631_ == 0)
{
lean_ctor_set(v___x_4630_, 1, v___x_4725_);
v___x_4731_ = v___x_4630_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4737_; 
v_reuseFailAlloc_4737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4737_, 0, v_b_4627_);
lean_ctor_set(v_reuseFailAlloc_4737_, 1, v___x_4725_);
v___x_4731_ = v_reuseFailAlloc_4737_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
uint8_t v___x_4732_; 
v___x_4732_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_4715_);
if (v___x_4732_ == 0)
{
lean_object* v___x_4733_; lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4733_ = lean_box(v___x_4636_);
v___x_4734_ = l_outOfBounds___redArg(v___x_4733_);
lean_dec(v___x_4733_);
v___x_4735_ = lean_unbox(v___x_4734_);
lean_dec(v___x_4734_);
v___y_4689_ = v___y_4712_;
v___y_4690_ = v___y_4719_;
v___y_4691_ = v___y_4720_;
v___y_4692_ = v___y_4714_;
v___y_4693_ = v___y_4713_;
v___y_4694_ = v___y_4715_;
v___y_4695_ = v___y_4717_;
v___y_4696_ = v___y_4716_;
v___y_4697_ = v___x_4731_;
v___y_4698_ = v___y_4718_;
v___y_4699_ = v___x_4729_;
v___y_4700_ = v___y_4721_;
v___y_4701_ = v___y_4722_;
v___y_4702_ = v___x_4735_;
goto v___jp_4688_;
}
else
{
uint8_t v___x_4736_; 
v___x_4736_ = lean_byte_array_fget(v_b_4627_, v___y_4715_);
v___y_4689_ = v___y_4712_;
v___y_4690_ = v___y_4719_;
v___y_4691_ = v___y_4720_;
v___y_4692_ = v___y_4714_;
v___y_4693_ = v___y_4713_;
v___y_4694_ = v___y_4715_;
v___y_4695_ = v___y_4717_;
v___y_4696_ = v___y_4716_;
v___y_4697_ = v___x_4731_;
v___y_4698_ = v___y_4718_;
v___y_4699_ = v___x_4729_;
v___y_4700_ = v___y_4721_;
v___y_4701_ = v___y_4722_;
v___y_4702_ = v___x_4736_;
goto v___jp_4688_;
}
}
}
else
{
lean_object* v___x_4738_; 
lean_dec(v___x_4725_);
lean_dec(v___y_4722_);
lean_dec(v___y_4719_);
lean_dec(v___y_4715_);
lean_dec_ref(v___y_4714_);
lean_dec(v___y_4713_);
lean_dec(v___y_4712_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_4738_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_4738_;
}
}
v___jp_4739_:
{
uint32_t v___x_4754_; uint32_t v___x_4755_; uint32_t v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; uint8_t v___x_4759_; 
v___x_4754_ = lean_uint8_to_uint32(v___y_4753_);
v___x_4755_ = lean_uint32_shift_left(v___x_4754_, v___y_4747_);
v___x_4756_ = lean_uint32_lor(v___y_4751_, v___x_4755_);
v___x_4757_ = lean_unsigned_to_nat(3u);
v___x_4758_ = lean_nat_add(v___y_4742_, v___x_4757_);
lean_dec(v___y_4742_);
v___x_4759_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4758_);
if (v___x_4759_ == 0)
{
lean_object* v___x_4760_; lean_object* v___x_4761_; uint8_t v___x_4762_; 
lean_dec(v___x_4758_);
v___x_4760_ = lean_box(v___x_4636_);
v___x_4761_ = l_outOfBounds___redArg(v___x_4760_);
lean_dec(v___x_4760_);
v___x_4762_ = lean_unbox(v___x_4761_);
lean_dec(v___x_4761_);
v___y_4712_ = v___y_4740_;
v___y_4713_ = v___y_4744_;
v___y_4714_ = v___y_4745_;
v___y_4715_ = v___y_4746_;
v___y_4716_ = v___y_4747_;
v___y_4717_ = v___y_4748_;
v___y_4718_ = v___y_4749_;
v___y_4719_ = v___y_4741_;
v___y_4720_ = v___y_4743_;
v___y_4721_ = v___y_4750_;
v___y_4722_ = v___y_4752_;
v___y_4723_ = v___x_4756_;
v___y_4724_ = v___x_4762_;
goto v___jp_4711_;
}
else
{
uint8_t v___x_4763_; 
v___x_4763_ = lean_byte_array_fget(v_b_4627_, v___x_4758_);
lean_dec(v___x_4758_);
v___y_4712_ = v___y_4740_;
v___y_4713_ = v___y_4744_;
v___y_4714_ = v___y_4745_;
v___y_4715_ = v___y_4746_;
v___y_4716_ = v___y_4747_;
v___y_4717_ = v___y_4748_;
v___y_4718_ = v___y_4749_;
v___y_4719_ = v___y_4741_;
v___y_4720_ = v___y_4743_;
v___y_4721_ = v___y_4750_;
v___y_4722_ = v___y_4752_;
v___y_4723_ = v___x_4756_;
v___y_4724_ = v___x_4763_;
goto v___jp_4711_;
}
}
v___jp_4764_:
{
uint32_t v___x_4779_; uint32_t v___x_4780_; uint32_t v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; uint8_t v___x_4784_; 
v___x_4779_ = lean_uint8_to_uint32(v___y_4778_);
v___x_4780_ = lean_uint32_shift_left(v___x_4779_, v___y_4773_);
v___x_4781_ = lean_uint32_lor(v___y_4768_, v___x_4780_);
v___x_4782_ = lean_unsigned_to_nat(2u);
v___x_4783_ = lean_nat_add(v___y_4767_, v___x_4782_);
v___x_4784_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4783_);
if (v___x_4784_ == 0)
{
lean_object* v___x_4785_; lean_object* v___x_4786_; uint8_t v___x_4787_; 
lean_dec(v___x_4783_);
v___x_4785_ = lean_box(v___x_4636_);
v___x_4786_ = l_outOfBounds___redArg(v___x_4785_);
lean_dec(v___x_4785_);
v___x_4787_ = lean_unbox(v___x_4786_);
lean_dec(v___x_4786_);
v___y_4740_ = v___y_4765_;
v___y_4741_ = v___y_4766_;
v___y_4742_ = v___y_4767_;
v___y_4743_ = v___y_4769_;
v___y_4744_ = v___y_4770_;
v___y_4745_ = v___y_4771_;
v___y_4746_ = v___y_4772_;
v___y_4747_ = v___y_4774_;
v___y_4748_ = v___y_4773_;
v___y_4749_ = v___y_4775_;
v___y_4750_ = v___y_4776_;
v___y_4751_ = v___x_4781_;
v___y_4752_ = v___y_4777_;
v___y_4753_ = v___x_4787_;
goto v___jp_4739_;
}
else
{
uint8_t v___x_4788_; 
v___x_4788_ = lean_byte_array_fget(v_b_4627_, v___x_4783_);
lean_dec(v___x_4783_);
v___y_4740_ = v___y_4765_;
v___y_4741_ = v___y_4766_;
v___y_4742_ = v___y_4767_;
v___y_4743_ = v___y_4769_;
v___y_4744_ = v___y_4770_;
v___y_4745_ = v___y_4771_;
v___y_4746_ = v___y_4772_;
v___y_4747_ = v___y_4774_;
v___y_4748_ = v___y_4773_;
v___y_4749_ = v___y_4775_;
v___y_4750_ = v___y_4776_;
v___y_4751_ = v___x_4781_;
v___y_4752_ = v___y_4777_;
v___y_4753_ = v___x_4788_;
goto v___jp_4739_;
}
}
v___jp_4789_:
{
uint32_t v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; uint8_t v___x_4806_; 
v___x_4803_ = lean_uint8_to_uint32(v___y_4802_);
v___x_4804_ = lean_unsigned_to_nat(1u);
v___x_4805_ = lean_nat_add(v___y_4797_, v___x_4804_);
v___x_4806_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4805_);
if (v___x_4806_ == 0)
{
lean_object* v___x_4807_; lean_object* v___x_4808_; uint8_t v___x_4809_; 
lean_dec(v___x_4805_);
v___x_4807_ = lean_box(v___x_4636_);
v___x_4808_ = l_outOfBounds___redArg(v___x_4807_);
lean_dec(v___x_4807_);
v___x_4809_ = lean_unbox(v___x_4808_);
lean_dec(v___x_4808_);
v___y_4765_ = v___y_4790_;
v___y_4766_ = v___y_4798_;
v___y_4767_ = v___y_4797_;
v___y_4768_ = v___x_4803_;
v___y_4769_ = v___y_4799_;
v___y_4770_ = v___y_4793_;
v___y_4771_ = v___y_4792_;
v___y_4772_ = v___y_4791_;
v___y_4773_ = v___y_4795_;
v___y_4774_ = v___y_4794_;
v___y_4775_ = v___y_4796_;
v___y_4776_ = v___y_4800_;
v___y_4777_ = v___y_4801_;
v___y_4778_ = v___x_4809_;
goto v___jp_4764_;
}
else
{
uint8_t v___x_4810_; 
v___x_4810_ = lean_byte_array_fget(v_b_4627_, v___x_4805_);
lean_dec(v___x_4805_);
v___y_4765_ = v___y_4790_;
v___y_4766_ = v___y_4798_;
v___y_4767_ = v___y_4797_;
v___y_4768_ = v___x_4803_;
v___y_4769_ = v___y_4799_;
v___y_4770_ = v___y_4793_;
v___y_4771_ = v___y_4792_;
v___y_4772_ = v___y_4791_;
v___y_4773_ = v___y_4795_;
v___y_4774_ = v___y_4794_;
v___y_4775_ = v___y_4796_;
v___y_4776_ = v___y_4800_;
v___y_4777_ = v___y_4801_;
v___y_4778_ = v___x_4810_;
goto v___jp_4764_;
}
}
v___jp_4811_:
{
lean_object* v___x_4824_; uint8_t v___x_4825_; 
v___x_4824_ = lean_nat_add(v___y_4819_, v___x_4632_);
v___x_4825_ = lean_nat_dec_lt(v___x_4633_, v___x_4824_);
if (v___x_4825_ == 0)
{
uint32_t v___x_4826_; uint32_t v___x_4827_; uint32_t v___x_4828_; uint8_t v___x_4829_; 
v___x_4826_ = lean_uint8_to_uint32(v___y_4823_);
v___x_4827_ = lean_uint32_shift_left(v___x_4826_, v___y_4820_);
v___x_4828_ = lean_uint32_lor(v___y_4821_, v___x_4827_);
v___x_4829_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_4819_);
if (v___x_4829_ == 0)
{
lean_object* v___x_4830_; lean_object* v___x_4831_; uint8_t v___x_4832_; 
v___x_4830_ = lean_box(v___x_4636_);
v___x_4831_ = l_outOfBounds___redArg(v___x_4830_);
lean_dec(v___x_4830_);
v___x_4832_ = lean_unbox(v___x_4831_);
lean_dec(v___x_4831_);
v___y_4790_ = v___y_4812_;
v___y_4791_ = v___x_4824_;
v___y_4792_ = v___y_4814_;
v___y_4793_ = v___y_4813_;
v___y_4794_ = v___y_4816_;
v___y_4795_ = v___y_4815_;
v___y_4796_ = v___y_4817_;
v___y_4797_ = v___y_4819_;
v___y_4798_ = v___y_4818_;
v___y_4799_ = v___y_4820_;
v___y_4800_ = v___x_4828_;
v___y_4801_ = v___y_4822_;
v___y_4802_ = v___x_4832_;
goto v___jp_4789_;
}
else
{
uint8_t v___x_4833_; 
v___x_4833_ = lean_byte_array_fget(v_b_4627_, v___y_4819_);
v___y_4790_ = v___y_4812_;
v___y_4791_ = v___x_4824_;
v___y_4792_ = v___y_4814_;
v___y_4793_ = v___y_4813_;
v___y_4794_ = v___y_4816_;
v___y_4795_ = v___y_4815_;
v___y_4796_ = v___y_4817_;
v___y_4797_ = v___y_4819_;
v___y_4798_ = v___y_4818_;
v___y_4799_ = v___y_4820_;
v___y_4800_ = v___x_4828_;
v___y_4801_ = v___y_4822_;
v___y_4802_ = v___x_4833_;
goto v___jp_4789_;
}
}
else
{
lean_object* v___x_4834_; 
lean_dec(v___x_4824_);
lean_dec(v___y_4822_);
lean_dec(v___y_4819_);
lean_dec(v___y_4818_);
lean_dec_ref(v___y_4814_);
lean_dec(v___y_4813_);
lean_dec(v___y_4812_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_4834_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_4834_;
}
}
v___jp_4835_:
{
uint32_t v___x_4849_; uint32_t v___x_4850_; uint32_t v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; uint8_t v___x_4854_; 
v___x_4849_ = lean_uint8_to_uint32(v___y_4848_);
v___x_4850_ = lean_uint32_shift_left(v___x_4849_, v___y_4840_);
v___x_4851_ = lean_uint32_lor(v___y_4847_, v___x_4850_);
v___x_4852_ = lean_unsigned_to_nat(3u);
v___x_4853_ = lean_nat_add(v___y_4841_, v___x_4852_);
lean_dec(v___y_4841_);
v___x_4854_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4853_);
if (v___x_4854_ == 0)
{
lean_object* v___x_4855_; lean_object* v___x_4856_; uint8_t v___x_4857_; 
lean_dec(v___x_4853_);
v___x_4855_ = lean_box(v___x_4636_);
v___x_4856_ = l_outOfBounds___redArg(v___x_4855_);
lean_dec(v___x_4855_);
v___x_4857_ = lean_unbox(v___x_4856_);
lean_dec(v___x_4856_);
v___y_4812_ = v___y_4836_;
v___y_4813_ = v___y_4838_;
v___y_4814_ = v___y_4837_;
v___y_4815_ = v___y_4839_;
v___y_4816_ = v___y_4840_;
v___y_4817_ = v___y_4842_;
v___y_4818_ = v___y_4844_;
v___y_4819_ = v___y_4843_;
v___y_4820_ = v___y_4845_;
v___y_4821_ = v___x_4851_;
v___y_4822_ = v___y_4846_;
v___y_4823_ = v___x_4857_;
goto v___jp_4811_;
}
else
{
uint8_t v___x_4858_; 
v___x_4858_ = lean_byte_array_fget(v_b_4627_, v___x_4853_);
lean_dec(v___x_4853_);
v___y_4812_ = v___y_4836_;
v___y_4813_ = v___y_4838_;
v___y_4814_ = v___y_4837_;
v___y_4815_ = v___y_4839_;
v___y_4816_ = v___y_4840_;
v___y_4817_ = v___y_4842_;
v___y_4818_ = v___y_4844_;
v___y_4819_ = v___y_4843_;
v___y_4820_ = v___y_4845_;
v___y_4821_ = v___x_4851_;
v___y_4822_ = v___y_4846_;
v___y_4823_ = v___x_4858_;
goto v___jp_4811_;
}
}
v___jp_4859_:
{
uint32_t v___x_4873_; uint32_t v___x_4874_; uint32_t v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; uint8_t v___x_4878_; 
v___x_4873_ = lean_uint8_to_uint32(v___y_4872_);
v___x_4874_ = lean_uint32_shift_left(v___x_4873_, v___y_4864_);
v___x_4875_ = lean_uint32_lor(v___y_4870_, v___x_4874_);
v___x_4876_ = lean_unsigned_to_nat(2u);
v___x_4877_ = lean_nat_add(v___y_4865_, v___x_4876_);
v___x_4878_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4877_);
if (v___x_4878_ == 0)
{
lean_object* v___x_4879_; lean_object* v___x_4880_; uint8_t v___x_4881_; 
lean_dec(v___x_4877_);
v___x_4879_ = lean_box(v___x_4636_);
v___x_4880_ = l_outOfBounds___redArg(v___x_4879_);
lean_dec(v___x_4879_);
v___x_4881_ = lean_unbox(v___x_4880_);
lean_dec(v___x_4880_);
v___y_4836_ = v___y_4860_;
v___y_4837_ = v___y_4862_;
v___y_4838_ = v___y_4861_;
v___y_4839_ = v___y_4864_;
v___y_4840_ = v___y_4863_;
v___y_4841_ = v___y_4865_;
v___y_4842_ = v___y_4866_;
v___y_4843_ = v___y_4868_;
v___y_4844_ = v___y_4867_;
v___y_4845_ = v___y_4869_;
v___y_4846_ = v___y_4871_;
v___y_4847_ = v___x_4875_;
v___y_4848_ = v___x_4881_;
goto v___jp_4835_;
}
else
{
uint8_t v___x_4882_; 
v___x_4882_ = lean_byte_array_fget(v_b_4627_, v___x_4877_);
lean_dec(v___x_4877_);
v___y_4836_ = v___y_4860_;
v___y_4837_ = v___y_4862_;
v___y_4838_ = v___y_4861_;
v___y_4839_ = v___y_4864_;
v___y_4840_ = v___y_4863_;
v___y_4841_ = v___y_4865_;
v___y_4842_ = v___y_4866_;
v___y_4843_ = v___y_4868_;
v___y_4844_ = v___y_4867_;
v___y_4845_ = v___y_4869_;
v___y_4846_ = v___y_4871_;
v___y_4847_ = v___x_4875_;
v___y_4848_ = v___x_4882_;
goto v___jp_4835_;
}
}
v___jp_4883_:
{
uint32_t v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; uint8_t v___x_4899_; 
v___x_4896_ = lean_uint8_to_uint32(v___y_4895_);
v___x_4897_ = lean_unsigned_to_nat(1u);
v___x_4898_ = lean_nat_add(v___y_4889_, v___x_4897_);
v___x_4899_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4898_);
if (v___x_4899_ == 0)
{
lean_object* v___x_4900_; lean_object* v___x_4901_; uint8_t v___x_4902_; 
lean_dec(v___x_4898_);
v___x_4900_ = lean_box(v___x_4636_);
v___x_4901_ = l_outOfBounds___redArg(v___x_4900_);
lean_dec(v___x_4900_);
v___x_4902_ = lean_unbox(v___x_4901_);
lean_dec(v___x_4901_);
v___y_4860_ = v___y_4884_;
v___y_4861_ = v___y_4886_;
v___y_4862_ = v___y_4885_;
v___y_4863_ = v___y_4888_;
v___y_4864_ = v___y_4887_;
v___y_4865_ = v___y_4889_;
v___y_4866_ = v___y_4890_;
v___y_4867_ = v___y_4892_;
v___y_4868_ = v___y_4891_;
v___y_4869_ = v___y_4893_;
v___y_4870_ = v___x_4896_;
v___y_4871_ = v___y_4894_;
v___y_4872_ = v___x_4902_;
goto v___jp_4859_;
}
else
{
uint8_t v___x_4903_; 
v___x_4903_ = lean_byte_array_fget(v_b_4627_, v___x_4898_);
lean_dec(v___x_4898_);
v___y_4860_ = v___y_4884_;
v___y_4861_ = v___y_4886_;
v___y_4862_ = v___y_4885_;
v___y_4863_ = v___y_4888_;
v___y_4864_ = v___y_4887_;
v___y_4865_ = v___y_4889_;
v___y_4866_ = v___y_4890_;
v___y_4867_ = v___y_4892_;
v___y_4868_ = v___y_4891_;
v___y_4869_ = v___y_4893_;
v___y_4870_ = v___x_4896_;
v___y_4871_ = v___y_4894_;
v___y_4872_ = v___x_4903_;
goto v___jp_4859_;
}
}
v___jp_4904_:
{
lean_object* v___x_4916_; uint8_t v___x_4917_; 
v___x_4916_ = lean_nat_add(v___y_4910_, v___x_4632_);
v___x_4917_ = lean_nat_dec_lt(v___x_4633_, v___x_4916_);
if (v___x_4917_ == 0)
{
uint32_t v___x_4918_; uint32_t v___x_4919_; uint32_t v___x_4920_; uint8_t v___x_4921_; 
v___x_4918_ = lean_uint8_to_uint32(v___y_4915_);
v___x_4919_ = lean_uint32_shift_left(v___x_4918_, v___y_4912_);
v___x_4920_ = lean_uint32_lor(v___y_4913_, v___x_4919_);
v___x_4921_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_4910_);
if (v___x_4921_ == 0)
{
lean_object* v___x_4922_; lean_object* v___x_4923_; uint8_t v___x_4924_; 
v___x_4922_ = lean_box(v___x_4636_);
v___x_4923_ = l_outOfBounds___redArg(v___x_4922_);
lean_dec(v___x_4922_);
v___x_4924_ = lean_unbox(v___x_4923_);
lean_dec(v___x_4923_);
v___y_4884_ = v___y_4905_;
v___y_4885_ = v___y_4907_;
v___y_4886_ = v___y_4906_;
v___y_4887_ = v___y_4909_;
v___y_4888_ = v___y_4908_;
v___y_4889_ = v___y_4910_;
v___y_4890_ = v___x_4920_;
v___y_4891_ = v___x_4916_;
v___y_4892_ = v___y_4911_;
v___y_4893_ = v___y_4912_;
v___y_4894_ = v___y_4914_;
v___y_4895_ = v___x_4924_;
goto v___jp_4883_;
}
else
{
uint8_t v___x_4925_; 
v___x_4925_ = lean_byte_array_fget(v_b_4627_, v___y_4910_);
v___y_4884_ = v___y_4905_;
v___y_4885_ = v___y_4907_;
v___y_4886_ = v___y_4906_;
v___y_4887_ = v___y_4909_;
v___y_4888_ = v___y_4908_;
v___y_4889_ = v___y_4910_;
v___y_4890_ = v___x_4920_;
v___y_4891_ = v___x_4916_;
v___y_4892_ = v___y_4911_;
v___y_4893_ = v___y_4912_;
v___y_4894_ = v___y_4914_;
v___y_4895_ = v___x_4925_;
goto v___jp_4883_;
}
}
else
{
lean_object* v___x_4926_; 
lean_dec(v___x_4916_);
lean_dec(v___y_4914_);
lean_dec(v___y_4911_);
lean_dec(v___y_4910_);
lean_dec_ref(v___y_4907_);
lean_dec(v___y_4906_);
lean_dec(v___y_4905_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_4926_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_4926_;
}
}
v___jp_4927_:
{
uint32_t v___x_4940_; uint32_t v___x_4941_; uint32_t v___x_4942_; lean_object* v___x_4943_; lean_object* v___x_4944_; uint8_t v___x_4945_; 
v___x_4940_ = lean_uint8_to_uint32(v___y_4939_);
v___x_4941_ = lean_uint32_shift_left(v___x_4940_, v___y_4932_);
v___x_4942_ = lean_uint32_lor(v___y_4936_, v___x_4941_);
v___x_4943_ = lean_unsigned_to_nat(3u);
v___x_4944_ = lean_nat_add(v___y_4937_, v___x_4943_);
lean_dec(v___y_4937_);
v___x_4945_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4944_);
if (v___x_4945_ == 0)
{
lean_object* v___x_4946_; lean_object* v___x_4947_; uint8_t v___x_4948_; 
lean_dec(v___x_4944_);
v___x_4946_ = lean_box(v___x_4636_);
v___x_4947_ = l_outOfBounds___redArg(v___x_4946_);
lean_dec(v___x_4946_);
v___x_4948_ = lean_unbox(v___x_4947_);
lean_dec(v___x_4947_);
v___y_4905_ = v___y_4928_;
v___y_4906_ = v___y_4930_;
v___y_4907_ = v___y_4929_;
v___y_4908_ = v___y_4932_;
v___y_4909_ = v___y_4931_;
v___y_4910_ = v___y_4933_;
v___y_4911_ = v___y_4934_;
v___y_4912_ = v___y_4935_;
v___y_4913_ = v___x_4942_;
v___y_4914_ = v___y_4938_;
v___y_4915_ = v___x_4948_;
goto v___jp_4904_;
}
else
{
uint8_t v___x_4949_; 
v___x_4949_ = lean_byte_array_fget(v_b_4627_, v___x_4944_);
lean_dec(v___x_4944_);
v___y_4905_ = v___y_4928_;
v___y_4906_ = v___y_4930_;
v___y_4907_ = v___y_4929_;
v___y_4908_ = v___y_4932_;
v___y_4909_ = v___y_4931_;
v___y_4910_ = v___y_4933_;
v___y_4911_ = v___y_4934_;
v___y_4912_ = v___y_4935_;
v___y_4913_ = v___x_4942_;
v___y_4914_ = v___y_4938_;
v___y_4915_ = v___x_4949_;
goto v___jp_4904_;
}
}
v___jp_4950_:
{
uint32_t v___x_4963_; uint32_t v___x_4964_; uint32_t v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; uint8_t v___x_4968_; 
v___x_4963_ = lean_uint8_to_uint32(v___y_4962_);
v___x_4964_ = lean_uint32_shift_left(v___x_4963_, v___y_4955_);
v___x_4965_ = lean_uint32_lor(v___y_4959_, v___x_4964_);
v___x_4966_ = lean_unsigned_to_nat(2u);
v___x_4967_ = lean_nat_add(v___y_4960_, v___x_4966_);
v___x_4968_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4967_);
if (v___x_4968_ == 0)
{
lean_object* v___x_4969_; lean_object* v___x_4970_; uint8_t v___x_4971_; 
lean_dec(v___x_4967_);
v___x_4969_ = lean_box(v___x_4636_);
v___x_4970_ = l_outOfBounds___redArg(v___x_4969_);
lean_dec(v___x_4969_);
v___x_4971_ = lean_unbox(v___x_4970_);
lean_dec(v___x_4970_);
v___y_4928_ = v___y_4951_;
v___y_4929_ = v___y_4953_;
v___y_4930_ = v___y_4952_;
v___y_4931_ = v___y_4955_;
v___y_4932_ = v___y_4954_;
v___y_4933_ = v___y_4956_;
v___y_4934_ = v___y_4957_;
v___y_4935_ = v___y_4958_;
v___y_4936_ = v___x_4965_;
v___y_4937_ = v___y_4960_;
v___y_4938_ = v___y_4961_;
v___y_4939_ = v___x_4971_;
goto v___jp_4927_;
}
else
{
uint8_t v___x_4972_; 
v___x_4972_ = lean_byte_array_fget(v_b_4627_, v___x_4967_);
lean_dec(v___x_4967_);
v___y_4928_ = v___y_4951_;
v___y_4929_ = v___y_4953_;
v___y_4930_ = v___y_4952_;
v___y_4931_ = v___y_4955_;
v___y_4932_ = v___y_4954_;
v___y_4933_ = v___y_4956_;
v___y_4934_ = v___y_4957_;
v___y_4935_ = v___y_4958_;
v___y_4936_ = v___x_4965_;
v___y_4937_ = v___y_4960_;
v___y_4938_ = v___y_4961_;
v___y_4939_ = v___x_4972_;
goto v___jp_4927_;
}
}
v___jp_4973_:
{
uint32_t v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; uint8_t v___x_4988_; 
v___x_4985_ = lean_uint8_to_uint32(v___y_4984_);
v___x_4986_ = lean_unsigned_to_nat(1u);
v___x_4987_ = lean_nat_add(v___y_4982_, v___x_4986_);
v___x_4988_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4987_);
if (v___x_4988_ == 0)
{
lean_object* v___x_4989_; lean_object* v___x_4990_; uint8_t v___x_4991_; 
lean_dec(v___x_4987_);
v___x_4989_ = lean_box(v___x_4636_);
v___x_4990_ = l_outOfBounds___redArg(v___x_4989_);
lean_dec(v___x_4989_);
v___x_4991_ = lean_unbox(v___x_4990_);
lean_dec(v___x_4990_);
v___y_4951_ = v___y_4974_;
v___y_4952_ = v___y_4976_;
v___y_4953_ = v___y_4975_;
v___y_4954_ = v___y_4978_;
v___y_4955_ = v___y_4977_;
v___y_4956_ = v___y_4979_;
v___y_4957_ = v___y_4980_;
v___y_4958_ = v___y_4981_;
v___y_4959_ = v___x_4985_;
v___y_4960_ = v___y_4982_;
v___y_4961_ = v___y_4983_;
v___y_4962_ = v___x_4991_;
goto v___jp_4950_;
}
else
{
uint8_t v___x_4992_; 
v___x_4992_ = lean_byte_array_fget(v_b_4627_, v___x_4987_);
lean_dec(v___x_4987_);
v___y_4951_ = v___y_4974_;
v___y_4952_ = v___y_4976_;
v___y_4953_ = v___y_4975_;
v___y_4954_ = v___y_4978_;
v___y_4955_ = v___y_4977_;
v___y_4956_ = v___y_4979_;
v___y_4957_ = v___y_4980_;
v___y_4958_ = v___y_4981_;
v___y_4959_ = v___x_4985_;
v___y_4960_ = v___y_4982_;
v___y_4961_ = v___y_4983_;
v___y_4962_ = v___x_4992_;
goto v___jp_4950_;
}
}
v___jp_4993_:
{
lean_object* v___x_5004_; uint8_t v___x_5005_; 
v___x_5004_ = lean_nat_add(v___y_5002_, v___x_4632_);
v___x_5005_ = lean_nat_dec_lt(v___x_4633_, v___x_5004_);
if (v___x_5005_ == 0)
{
uint32_t v___x_5006_; uint32_t v___x_5007_; uint32_t v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; uint8_t v___x_5013_; 
v___x_5006_ = lean_uint8_to_uint32(v___y_5003_);
v___x_5007_ = lean_uint32_shift_left(v___x_5006_, v___y_4999_);
v___x_5008_ = lean_uint32_lor(v___y_5001_, v___x_5007_);
v___x_5009_ = lean_uint32_to_nat(v___y_4995_);
v___x_5010_ = lean_uint32_to_nat(v___y_5000_);
v___x_5011_ = lean_uint32_to_nat(v___y_4998_);
v___x_5012_ = lean_uint32_to_nat(v___x_5008_);
v___x_5013_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_5002_);
if (v___x_5013_ == 0)
{
lean_object* v___x_5014_; lean_object* v___x_5015_; uint8_t v___x_5016_; 
v___x_5014_ = lean_box(v___x_4636_);
v___x_5015_ = l_outOfBounds___redArg(v___x_5014_);
lean_dec(v___x_5014_);
v___x_5016_ = lean_unbox(v___x_5015_);
lean_dec(v___x_5015_);
v___y_4974_ = v___x_5010_;
v___y_4975_ = v___y_4994_;
v___y_4976_ = v___x_5009_;
v___y_4977_ = v___y_4997_;
v___y_4978_ = v___y_4996_;
v___y_4979_ = v___x_5004_;
v___y_4980_ = v___x_5012_;
v___y_4981_ = v___y_4999_;
v___y_4982_ = v___y_5002_;
v___y_4983_ = v___x_5011_;
v___y_4984_ = v___x_5016_;
goto v___jp_4973_;
}
else
{
uint8_t v___x_5017_; 
v___x_5017_ = lean_byte_array_fget(v_b_4627_, v___y_5002_);
v___y_4974_ = v___x_5010_;
v___y_4975_ = v___y_4994_;
v___y_4976_ = v___x_5009_;
v___y_4977_ = v___y_4997_;
v___y_4978_ = v___y_4996_;
v___y_4979_ = v___x_5004_;
v___y_4980_ = v___x_5012_;
v___y_4981_ = v___y_4999_;
v___y_4982_ = v___y_5002_;
v___y_4983_ = v___x_5011_;
v___y_4984_ = v___x_5017_;
goto v___jp_4973_;
}
}
else
{
lean_object* v___x_5018_; 
lean_dec(v___x_5004_);
lean_dec(v___y_5002_);
lean_dec_ref(v___y_4994_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5018_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_5018_;
}
}
v___jp_5019_:
{
uint32_t v___x_5031_; uint32_t v___x_5032_; uint32_t v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; 
v___x_5031_ = lean_uint8_to_uint32(v___y_5030_);
v___x_5032_ = lean_uint32_shift_left(v___x_5031_, v___y_5024_);
v___x_5033_ = lean_uint32_lor(v___y_5029_, v___x_5032_);
v___x_5034_ = lean_unsigned_to_nat(3u);
v___x_5035_ = lean_nat_add(v___y_5020_, v___x_5034_);
lean_dec(v___y_5020_);
v___x_5036_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5035_);
if (v___x_5036_ == 0)
{
lean_object* v___x_5037_; lean_object* v___x_5038_; uint8_t v___x_5039_; 
lean_dec(v___x_5035_);
v___x_5037_ = lean_box(v___x_4636_);
v___x_5038_ = l_outOfBounds___redArg(v___x_5037_);
lean_dec(v___x_5037_);
v___x_5039_ = lean_unbox(v___x_5038_);
lean_dec(v___x_5038_);
v___y_4994_ = v___y_5021_;
v___y_4995_ = v___y_5022_;
v___y_4996_ = v___y_5024_;
v___y_4997_ = v___y_5023_;
v___y_4998_ = v___y_5025_;
v___y_4999_ = v___y_5026_;
v___y_5000_ = v___y_5027_;
v___y_5001_ = v___x_5033_;
v___y_5002_ = v___y_5028_;
v___y_5003_ = v___x_5039_;
goto v___jp_4993_;
}
else
{
uint8_t v___x_5040_; 
v___x_5040_ = lean_byte_array_fget(v_b_4627_, v___x_5035_);
lean_dec(v___x_5035_);
v___y_4994_ = v___y_5021_;
v___y_4995_ = v___y_5022_;
v___y_4996_ = v___y_5024_;
v___y_4997_ = v___y_5023_;
v___y_4998_ = v___y_5025_;
v___y_4999_ = v___y_5026_;
v___y_5000_ = v___y_5027_;
v___y_5001_ = v___x_5033_;
v___y_5002_ = v___y_5028_;
v___y_5003_ = v___x_5040_;
goto v___jp_4993_;
}
}
v___jp_5041_:
{
uint32_t v___x_5053_; uint32_t v___x_5054_; uint32_t v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; uint8_t v___x_5058_; 
v___x_5053_ = lean_uint8_to_uint32(v___y_5052_);
v___x_5054_ = lean_uint32_shift_left(v___x_5053_, v___y_5047_);
v___x_5055_ = lean_uint32_lor(v___y_5042_, v___x_5054_);
v___x_5056_ = lean_unsigned_to_nat(2u);
v___x_5057_ = lean_nat_add(v___y_5044_, v___x_5056_);
v___x_5058_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5057_);
if (v___x_5058_ == 0)
{
lean_object* v___x_5059_; lean_object* v___x_5060_; uint8_t v___x_5061_; 
lean_dec(v___x_5057_);
v___x_5059_ = lean_box(v___x_4636_);
v___x_5060_ = l_outOfBounds___redArg(v___x_5059_);
lean_dec(v___x_5059_);
v___x_5061_ = lean_unbox(v___x_5060_);
lean_dec(v___x_5060_);
v___y_5020_ = v___y_5044_;
v___y_5021_ = v___y_5043_;
v___y_5022_ = v___y_5045_;
v___y_5023_ = v___y_5047_;
v___y_5024_ = v___y_5046_;
v___y_5025_ = v___y_5048_;
v___y_5026_ = v___y_5049_;
v___y_5027_ = v___y_5050_;
v___y_5028_ = v___y_5051_;
v___y_5029_ = v___x_5055_;
v___y_5030_ = v___x_5061_;
goto v___jp_5019_;
}
else
{
uint8_t v___x_5062_; 
v___x_5062_ = lean_byte_array_fget(v_b_4627_, v___x_5057_);
lean_dec(v___x_5057_);
v___y_5020_ = v___y_5044_;
v___y_5021_ = v___y_5043_;
v___y_5022_ = v___y_5045_;
v___y_5023_ = v___y_5047_;
v___y_5024_ = v___y_5046_;
v___y_5025_ = v___y_5048_;
v___y_5026_ = v___y_5049_;
v___y_5027_ = v___y_5050_;
v___y_5028_ = v___y_5051_;
v___y_5029_ = v___x_5055_;
v___y_5030_ = v___x_5062_;
goto v___jp_5019_;
}
}
v___jp_5063_:
{
uint32_t v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; uint8_t v___x_5077_; 
v___x_5074_ = lean_uint8_to_uint32(v___y_5073_);
v___x_5075_ = lean_unsigned_to_nat(1u);
v___x_5076_ = lean_nat_add(v___y_5064_, v___x_5075_);
v___x_5077_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5076_);
if (v___x_5077_ == 0)
{
lean_object* v___x_5078_; lean_object* v___x_5079_; uint8_t v___x_5080_; 
lean_dec(v___x_5076_);
v___x_5078_ = lean_box(v___x_4636_);
v___x_5079_ = l_outOfBounds___redArg(v___x_5078_);
lean_dec(v___x_5078_);
v___x_5080_ = lean_unbox(v___x_5079_);
lean_dec(v___x_5079_);
v___y_5042_ = v___x_5074_;
v___y_5043_ = v___y_5065_;
v___y_5044_ = v___y_5064_;
v___y_5045_ = v___y_5066_;
v___y_5046_ = v___y_5068_;
v___y_5047_ = v___y_5067_;
v___y_5048_ = v___y_5069_;
v___y_5049_ = v___y_5070_;
v___y_5050_ = v___y_5071_;
v___y_5051_ = v___y_5072_;
v___y_5052_ = v___x_5080_;
goto v___jp_5041_;
}
else
{
uint8_t v___x_5081_; 
v___x_5081_ = lean_byte_array_fget(v_b_4627_, v___x_5076_);
lean_dec(v___x_5076_);
v___y_5042_ = v___x_5074_;
v___y_5043_ = v___y_5065_;
v___y_5044_ = v___y_5064_;
v___y_5045_ = v___y_5066_;
v___y_5046_ = v___y_5068_;
v___y_5047_ = v___y_5067_;
v___y_5048_ = v___y_5069_;
v___y_5049_ = v___y_5070_;
v___y_5050_ = v___y_5071_;
v___y_5051_ = v___y_5072_;
v___y_5052_ = v___x_5081_;
goto v___jp_5041_;
}
}
v___jp_5082_:
{
lean_object* v___x_5092_; uint8_t v___x_5093_; 
v___x_5092_ = lean_nat_add(v___y_5084_, v___x_4632_);
v___x_5093_ = lean_nat_dec_lt(v___x_4633_, v___x_5092_);
if (v___x_5093_ == 0)
{
uint32_t v___x_5094_; uint32_t v___x_5095_; uint32_t v___x_5096_; uint8_t v___x_5097_; 
v___x_5094_ = lean_uint8_to_uint32(v___y_5091_);
v___x_5095_ = lean_uint32_shift_left(v___x_5094_, v___y_5088_);
v___x_5096_ = lean_uint32_lor(v___y_5090_, v___x_5095_);
v___x_5097_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_5084_);
if (v___x_5097_ == 0)
{
lean_object* v___x_5098_; lean_object* v___x_5099_; uint8_t v___x_5100_; 
v___x_5098_ = lean_box(v___x_4636_);
v___x_5099_ = l_outOfBounds___redArg(v___x_5098_);
lean_dec(v___x_5098_);
v___x_5100_ = lean_unbox(v___x_5099_);
lean_dec(v___x_5099_);
v___y_5064_ = v___y_5084_;
v___y_5065_ = v___y_5083_;
v___y_5066_ = v___y_5085_;
v___y_5067_ = v___y_5087_;
v___y_5068_ = v___y_5086_;
v___y_5069_ = v___x_5096_;
v___y_5070_ = v___y_5088_;
v___y_5071_ = v___y_5089_;
v___y_5072_ = v___x_5092_;
v___y_5073_ = v___x_5100_;
goto v___jp_5063_;
}
else
{
uint8_t v___x_5101_; 
v___x_5101_ = lean_byte_array_fget(v_b_4627_, v___y_5084_);
v___y_5064_ = v___y_5084_;
v___y_5065_ = v___y_5083_;
v___y_5066_ = v___y_5085_;
v___y_5067_ = v___y_5087_;
v___y_5068_ = v___y_5086_;
v___y_5069_ = v___x_5096_;
v___y_5070_ = v___y_5088_;
v___y_5071_ = v___y_5089_;
v___y_5072_ = v___x_5092_;
v___y_5073_ = v___x_5101_;
goto v___jp_5063_;
}
}
else
{
lean_object* v___x_5102_; 
lean_dec(v___x_5092_);
lean_dec(v___y_5084_);
lean_dec_ref(v___y_5083_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5102_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_5102_;
}
}
v___jp_5103_:
{
uint32_t v___x_5114_; uint32_t v___x_5115_; uint32_t v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5118_; uint8_t v___x_5119_; 
v___x_5114_ = lean_uint8_to_uint32(v___y_5113_);
v___x_5115_ = lean_uint32_shift_left(v___x_5114_, v___y_5108_);
v___x_5116_ = lean_uint32_lor(v___y_5110_, v___x_5115_);
v___x_5117_ = lean_unsigned_to_nat(3u);
v___x_5118_ = lean_nat_add(v___y_5112_, v___x_5117_);
lean_dec(v___y_5112_);
v___x_5119_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5118_);
if (v___x_5119_ == 0)
{
lean_object* v___x_5120_; lean_object* v___x_5121_; uint8_t v___x_5122_; 
lean_dec(v___x_5118_);
v___x_5120_ = lean_box(v___x_4636_);
v___x_5121_ = l_outOfBounds___redArg(v___x_5120_);
lean_dec(v___x_5120_);
v___x_5122_ = lean_unbox(v___x_5121_);
lean_dec(v___x_5121_);
v___y_5083_ = v___y_5105_;
v___y_5084_ = v___y_5104_;
v___y_5085_ = v___y_5106_;
v___y_5086_ = v___y_5108_;
v___y_5087_ = v___y_5107_;
v___y_5088_ = v___y_5109_;
v___y_5089_ = v___y_5111_;
v___y_5090_ = v___x_5116_;
v___y_5091_ = v___x_5122_;
goto v___jp_5082_;
}
else
{
uint8_t v___x_5123_; 
v___x_5123_ = lean_byte_array_fget(v_b_4627_, v___x_5118_);
lean_dec(v___x_5118_);
v___y_5083_ = v___y_5105_;
v___y_5084_ = v___y_5104_;
v___y_5085_ = v___y_5106_;
v___y_5086_ = v___y_5108_;
v___y_5087_ = v___y_5107_;
v___y_5088_ = v___y_5109_;
v___y_5089_ = v___y_5111_;
v___y_5090_ = v___x_5116_;
v___y_5091_ = v___x_5123_;
goto v___jp_5082_;
}
}
v___jp_5124_:
{
uint32_t v___x_5135_; uint32_t v___x_5136_; uint32_t v___x_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; uint8_t v___x_5140_; 
v___x_5135_ = lean_uint8_to_uint32(v___y_5134_);
v___x_5136_ = lean_uint32_shift_left(v___x_5135_, v___y_5130_);
v___x_5137_ = lean_uint32_lor(v___y_5129_, v___x_5136_);
v___x_5138_ = lean_unsigned_to_nat(2u);
v___x_5139_ = lean_nat_add(v___y_5133_, v___x_5138_);
v___x_5140_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5139_);
if (v___x_5140_ == 0)
{
lean_object* v___x_5141_; lean_object* v___x_5142_; uint8_t v___x_5143_; 
lean_dec(v___x_5139_);
v___x_5141_ = lean_box(v___x_4636_);
v___x_5142_ = l_outOfBounds___redArg(v___x_5141_);
lean_dec(v___x_5141_);
v___x_5143_ = lean_unbox(v___x_5142_);
lean_dec(v___x_5142_);
v___y_5104_ = v___y_5126_;
v___y_5105_ = v___y_5125_;
v___y_5106_ = v___y_5127_;
v___y_5107_ = v___y_5130_;
v___y_5108_ = v___y_5128_;
v___y_5109_ = v___y_5131_;
v___y_5110_ = v___x_5137_;
v___y_5111_ = v___y_5132_;
v___y_5112_ = v___y_5133_;
v___y_5113_ = v___x_5143_;
goto v___jp_5103_;
}
else
{
uint8_t v___x_5144_; 
v___x_5144_ = lean_byte_array_fget(v_b_4627_, v___x_5139_);
lean_dec(v___x_5139_);
v___y_5104_ = v___y_5126_;
v___y_5105_ = v___y_5125_;
v___y_5106_ = v___y_5127_;
v___y_5107_ = v___y_5130_;
v___y_5108_ = v___y_5128_;
v___y_5109_ = v___y_5131_;
v___y_5110_ = v___x_5137_;
v___y_5111_ = v___y_5132_;
v___y_5112_ = v___y_5133_;
v___y_5113_ = v___x_5144_;
goto v___jp_5103_;
}
}
v___jp_5145_:
{
uint32_t v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; uint8_t v___x_5158_; 
v___x_5155_ = lean_uint8_to_uint32(v___y_5154_);
v___x_5156_ = lean_unsigned_to_nat(1u);
v___x_5157_ = lean_nat_add(v___y_5153_, v___x_5156_);
v___x_5158_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5157_);
if (v___x_5158_ == 0)
{
lean_object* v___x_5159_; lean_object* v___x_5160_; uint8_t v___x_5161_; 
lean_dec(v___x_5157_);
v___x_5159_ = lean_box(v___x_4636_);
v___x_5160_ = l_outOfBounds___redArg(v___x_5159_);
lean_dec(v___x_5159_);
v___x_5161_ = lean_unbox(v___x_5160_);
lean_dec(v___x_5160_);
v___y_5125_ = v___y_5147_;
v___y_5126_ = v___y_5146_;
v___y_5127_ = v___y_5148_;
v___y_5128_ = v___y_5150_;
v___y_5129_ = v___x_5155_;
v___y_5130_ = v___y_5149_;
v___y_5131_ = v___y_5151_;
v___y_5132_ = v___y_5152_;
v___y_5133_ = v___y_5153_;
v___y_5134_ = v___x_5161_;
goto v___jp_5124_;
}
else
{
uint8_t v___x_5162_; 
v___x_5162_ = lean_byte_array_fget(v_b_4627_, v___x_5157_);
lean_dec(v___x_5157_);
v___y_5125_ = v___y_5147_;
v___y_5126_ = v___y_5146_;
v___y_5127_ = v___y_5148_;
v___y_5128_ = v___y_5150_;
v___y_5129_ = v___x_5155_;
v___y_5130_ = v___y_5149_;
v___y_5131_ = v___y_5151_;
v___y_5132_ = v___y_5152_;
v___y_5133_ = v___y_5153_;
v___y_5134_ = v___x_5162_;
goto v___jp_5124_;
}
}
v___jp_5163_:
{
lean_object* v___x_5172_; uint8_t v___x_5173_; 
v___x_5172_ = lean_nat_add(v___y_5169_, v___x_4632_);
v___x_5173_ = lean_nat_dec_lt(v___x_4633_, v___x_5172_);
if (v___x_5173_ == 0)
{
uint32_t v___x_5174_; uint32_t v___x_5175_; uint32_t v___x_5176_; uint8_t v___x_5177_; 
v___x_5174_ = lean_uint8_to_uint32(v___y_5171_);
v___x_5175_ = lean_uint32_shift_left(v___x_5174_, v___y_5168_);
v___x_5176_ = lean_uint32_lor(v___y_5170_, v___x_5175_);
v___x_5177_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_5169_);
if (v___x_5177_ == 0)
{
lean_object* v___x_5178_; lean_object* v___x_5179_; uint8_t v___x_5180_; 
v___x_5178_ = lean_box(v___x_4636_);
v___x_5179_ = l_outOfBounds___redArg(v___x_5178_);
lean_dec(v___x_5178_);
v___x_5180_ = lean_unbox(v___x_5179_);
lean_dec(v___x_5179_);
v___y_5146_ = v___x_5172_;
v___y_5147_ = v___y_5164_;
v___y_5148_ = v___y_5165_;
v___y_5149_ = v___y_5167_;
v___y_5150_ = v___y_5166_;
v___y_5151_ = v___y_5168_;
v___y_5152_ = v___x_5176_;
v___y_5153_ = v___y_5169_;
v___y_5154_ = v___x_5180_;
goto v___jp_5145_;
}
else
{
uint8_t v___x_5181_; 
v___x_5181_ = lean_byte_array_fget(v_b_4627_, v___y_5169_);
v___y_5146_ = v___x_5172_;
v___y_5147_ = v___y_5164_;
v___y_5148_ = v___y_5165_;
v___y_5149_ = v___y_5167_;
v___y_5150_ = v___y_5166_;
v___y_5151_ = v___y_5168_;
v___y_5152_ = v___x_5176_;
v___y_5153_ = v___y_5169_;
v___y_5154_ = v___x_5181_;
goto v___jp_5145_;
}
}
else
{
lean_object* v___x_5182_; 
lean_dec(v___x_5172_);
lean_dec(v___y_5169_);
lean_dec_ref(v___y_5164_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5182_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_5182_;
}
}
v___jp_5183_:
{
uint32_t v___x_5193_; uint32_t v___x_5194_; uint32_t v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5197_; uint8_t v___x_5198_; 
v___x_5193_ = lean_uint8_to_uint32(v___y_5192_);
v___x_5194_ = lean_uint32_shift_left(v___x_5193_, v___y_5188_);
v___x_5195_ = lean_uint32_lor(v___y_5185_, v___x_5194_);
v___x_5196_ = lean_unsigned_to_nat(3u);
v___x_5197_ = lean_nat_add(v___y_5191_, v___x_5196_);
lean_dec(v___y_5191_);
v___x_5198_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5197_);
if (v___x_5198_ == 0)
{
lean_object* v___x_5199_; lean_object* v___x_5200_; uint8_t v___x_5201_; 
lean_dec(v___x_5197_);
v___x_5199_ = lean_box(v___x_4636_);
v___x_5200_ = l_outOfBounds___redArg(v___x_5199_);
lean_dec(v___x_5199_);
v___x_5201_ = lean_unbox(v___x_5200_);
lean_dec(v___x_5200_);
v___y_5164_ = v___y_5184_;
v___y_5165_ = v___y_5186_;
v___y_5166_ = v___y_5188_;
v___y_5167_ = v___y_5187_;
v___y_5168_ = v___y_5189_;
v___y_5169_ = v___y_5190_;
v___y_5170_ = v___x_5195_;
v___y_5171_ = v___x_5201_;
goto v___jp_5163_;
}
else
{
uint8_t v___x_5202_; 
v___x_5202_ = lean_byte_array_fget(v_b_4627_, v___x_5197_);
lean_dec(v___x_5197_);
v___y_5164_ = v___y_5184_;
v___y_5165_ = v___y_5186_;
v___y_5166_ = v___y_5188_;
v___y_5167_ = v___y_5187_;
v___y_5168_ = v___y_5189_;
v___y_5169_ = v___y_5190_;
v___y_5170_ = v___x_5195_;
v___y_5171_ = v___x_5202_;
goto v___jp_5163_;
}
}
v___jp_5203_:
{
uint32_t v___x_5213_; uint32_t v___x_5214_; uint32_t v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; uint8_t v___x_5218_; 
v___x_5213_ = lean_uint8_to_uint32(v___y_5212_);
v___x_5214_ = lean_uint32_shift_left(v___x_5213_, v___y_5207_);
v___x_5215_ = lean_uint32_lor(v___y_5210_, v___x_5214_);
v___x_5216_ = lean_unsigned_to_nat(2u);
v___x_5217_ = lean_nat_add(v___y_5211_, v___x_5216_);
v___x_5218_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5217_);
if (v___x_5218_ == 0)
{
lean_object* v___x_5219_; lean_object* v___x_5220_; uint8_t v___x_5221_; 
lean_dec(v___x_5217_);
v___x_5219_ = lean_box(v___x_4636_);
v___x_5220_ = l_outOfBounds___redArg(v___x_5219_);
lean_dec(v___x_5219_);
v___x_5221_ = lean_unbox(v___x_5220_);
lean_dec(v___x_5220_);
v___y_5184_ = v___y_5204_;
v___y_5185_ = v___x_5215_;
v___y_5186_ = v___y_5205_;
v___y_5187_ = v___y_5207_;
v___y_5188_ = v___y_5206_;
v___y_5189_ = v___y_5208_;
v___y_5190_ = v___y_5209_;
v___y_5191_ = v___y_5211_;
v___y_5192_ = v___x_5221_;
goto v___jp_5183_;
}
else
{
uint8_t v___x_5222_; 
v___x_5222_ = lean_byte_array_fget(v_b_4627_, v___x_5217_);
lean_dec(v___x_5217_);
v___y_5184_ = v___y_5204_;
v___y_5185_ = v___x_5215_;
v___y_5186_ = v___y_5205_;
v___y_5187_ = v___y_5207_;
v___y_5188_ = v___y_5206_;
v___y_5189_ = v___y_5208_;
v___y_5190_ = v___y_5209_;
v___y_5191_ = v___y_5211_;
v___y_5192_ = v___x_5222_;
goto v___jp_5183_;
}
}
v___jp_5223_:
{
uint32_t v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; uint8_t v___x_5235_; 
v___x_5232_ = lean_uint8_to_uint32(v___y_5231_);
v___x_5233_ = lean_unsigned_to_nat(1u);
v___x_5234_ = lean_nat_add(v___y_5230_, v___x_5233_);
v___x_5235_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5234_);
if (v___x_5235_ == 0)
{
lean_object* v___x_5236_; lean_object* v___x_5237_; uint8_t v___x_5238_; 
lean_dec(v___x_5234_);
v___x_5236_ = lean_box(v___x_4636_);
v___x_5237_ = l_outOfBounds___redArg(v___x_5236_);
lean_dec(v___x_5236_);
v___x_5238_ = lean_unbox(v___x_5237_);
lean_dec(v___x_5237_);
v___y_5204_ = v___y_5224_;
v___y_5205_ = v___y_5225_;
v___y_5206_ = v___y_5227_;
v___y_5207_ = v___y_5226_;
v___y_5208_ = v___y_5228_;
v___y_5209_ = v___y_5229_;
v___y_5210_ = v___x_5232_;
v___y_5211_ = v___y_5230_;
v___y_5212_ = v___x_5238_;
goto v___jp_5203_;
}
else
{
uint8_t v___x_5239_; 
v___x_5239_ = lean_byte_array_fget(v_b_4627_, v___x_5234_);
lean_dec(v___x_5234_);
v___y_5204_ = v___y_5224_;
v___y_5205_ = v___y_5225_;
v___y_5206_ = v___y_5227_;
v___y_5207_ = v___y_5226_;
v___y_5208_ = v___y_5228_;
v___y_5209_ = v___y_5229_;
v___y_5210_ = v___x_5232_;
v___y_5211_ = v___y_5230_;
v___y_5212_ = v___x_5239_;
goto v___jp_5203_;
}
}
v___jp_5240_:
{
lean_object* v___x_5248_; uint8_t v___x_5249_; 
v___x_5248_ = lean_nat_add(v___y_5246_, v___x_4632_);
v___x_5249_ = lean_nat_dec_lt(v___x_4633_, v___x_5248_);
if (v___x_5249_ == 0)
{
uint32_t v___x_5250_; uint32_t v___x_5251_; uint32_t v___x_5252_; uint8_t v___x_5253_; 
v___x_5250_ = lean_uint8_to_uint32(v___y_5247_);
v___x_5251_ = lean_uint32_shift_left(v___x_5250_, v___y_5244_);
v___x_5252_ = lean_uint32_lor(v___y_5245_, v___x_5251_);
v___x_5253_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___y_5246_);
if (v___x_5253_ == 0)
{
lean_object* v___x_5254_; lean_object* v___x_5255_; uint8_t v___x_5256_; 
v___x_5254_ = lean_box(v___x_4636_);
v___x_5255_ = l_outOfBounds___redArg(v___x_5254_);
lean_dec(v___x_5254_);
v___x_5256_ = lean_unbox(v___x_5255_);
lean_dec(v___x_5255_);
v___y_5224_ = v___y_5241_;
v___y_5225_ = v___x_5252_;
v___y_5226_ = v___y_5243_;
v___y_5227_ = v___y_5242_;
v___y_5228_ = v___y_5244_;
v___y_5229_ = v___x_5248_;
v___y_5230_ = v___y_5246_;
v___y_5231_ = v___x_5256_;
goto v___jp_5223_;
}
else
{
uint8_t v___x_5257_; 
v___x_5257_ = lean_byte_array_fget(v_b_4627_, v___y_5246_);
v___y_5224_ = v___y_5241_;
v___y_5225_ = v___x_5252_;
v___y_5226_ = v___y_5243_;
v___y_5227_ = v___y_5242_;
v___y_5228_ = v___y_5244_;
v___y_5229_ = v___x_5248_;
v___y_5230_ = v___y_5246_;
v___y_5231_ = v___x_5257_;
goto v___jp_5223_;
}
}
else
{
lean_object* v___x_5258_; 
lean_dec(v___x_5248_);
lean_dec(v___y_5246_);
lean_dec_ref(v___y_5241_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5258_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_5258_;
}
}
v___jp_5259_:
{
uint32_t v___x_5267_; uint32_t v___x_5268_; uint32_t v___x_5269_; lean_object* v___x_5270_; lean_object* v___x_5271_; uint8_t v___x_5272_; 
v___x_5267_ = lean_uint8_to_uint32(v___y_5266_);
v___x_5268_ = lean_uint32_shift_left(v___x_5267_, v___y_5262_);
v___x_5269_ = lean_uint32_lor(v___y_5265_, v___x_5268_);
v___x_5270_ = lean_unsigned_to_nat(3u);
v___x_5271_ = lean_nat_add(v___x_4634_, v___x_5270_);
lean_dec(v___x_4634_);
v___x_5272_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5271_);
if (v___x_5272_ == 0)
{
lean_object* v___x_5273_; lean_object* v___x_5274_; uint8_t v___x_5275_; 
lean_dec(v___x_5271_);
v___x_5273_ = lean_box(v___x_4636_);
v___x_5274_ = l_outOfBounds___redArg(v___x_5273_);
lean_dec(v___x_5273_);
v___x_5275_ = lean_unbox(v___x_5274_);
lean_dec(v___x_5274_);
v___y_5241_ = v___y_5260_;
v___y_5242_ = v___y_5262_;
v___y_5243_ = v___y_5261_;
v___y_5244_ = v___y_5263_;
v___y_5245_ = v___x_5269_;
v___y_5246_ = v___y_5264_;
v___y_5247_ = v___x_5275_;
goto v___jp_5240_;
}
else
{
uint8_t v___x_5276_; 
v___x_5276_ = lean_byte_array_fget(v_b_4627_, v___x_5271_);
lean_dec(v___x_5271_);
v___y_5241_ = v___y_5260_;
v___y_5242_ = v___y_5262_;
v___y_5243_ = v___y_5261_;
v___y_5244_ = v___y_5263_;
v___y_5245_ = v___x_5269_;
v___y_5246_ = v___y_5264_;
v___y_5247_ = v___x_5276_;
goto v___jp_5240_;
}
}
v___jp_5277_:
{
uint32_t v___x_5285_; uint32_t v___x_5286_; uint32_t v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; uint8_t v___x_5290_; 
v___x_5285_ = lean_uint8_to_uint32(v___y_5284_);
v___x_5286_ = lean_uint32_shift_left(v___x_5285_, v___y_5280_);
v___x_5287_ = lean_uint32_lor(v___y_5283_, v___x_5286_);
v___x_5288_ = lean_unsigned_to_nat(2u);
v___x_5289_ = lean_nat_add(v___x_4634_, v___x_5288_);
v___x_5290_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5289_);
if (v___x_5290_ == 0)
{
lean_object* v___x_5291_; lean_object* v___x_5292_; uint8_t v___x_5293_; 
lean_dec(v___x_5289_);
v___x_5291_ = lean_box(v___x_4636_);
v___x_5292_ = l_outOfBounds___redArg(v___x_5291_);
lean_dec(v___x_5291_);
v___x_5293_ = lean_unbox(v___x_5292_);
lean_dec(v___x_5292_);
v___y_5260_ = v___y_5278_;
v___y_5261_ = v___y_5280_;
v___y_5262_ = v___y_5279_;
v___y_5263_ = v___y_5281_;
v___y_5264_ = v___y_5282_;
v___y_5265_ = v___x_5287_;
v___y_5266_ = v___x_5293_;
goto v___jp_5259_;
}
else
{
uint8_t v___x_5294_; 
v___x_5294_ = lean_byte_array_fget(v_b_4627_, v___x_5289_);
lean_dec(v___x_5289_);
v___y_5260_ = v___y_5278_;
v___y_5261_ = v___y_5280_;
v___y_5262_ = v___y_5279_;
v___y_5263_ = v___y_5281_;
v___y_5264_ = v___y_5282_;
v___y_5265_ = v___x_5287_;
v___y_5266_ = v___x_5294_;
goto v___jp_5259_;
}
}
v___jp_5295_:
{
uint32_t v___x_5302_; lean_object* v___x_5303_; lean_object* v___x_5304_; uint8_t v___x_5305_; 
v___x_5302_ = lean_uint8_to_uint32(v___y_5301_);
v___x_5303_ = lean_unsigned_to_nat(1u);
v___x_5304_ = lean_nat_add(v___x_4634_, v___x_5303_);
v___x_5305_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5304_);
if (v___x_5305_ == 0)
{
lean_object* v___x_5306_; lean_object* v___x_5307_; uint8_t v___x_5308_; 
lean_dec(v___x_5304_);
v___x_5306_ = lean_box(v___x_4636_);
v___x_5307_ = l_outOfBounds___redArg(v___x_5306_);
lean_dec(v___x_5306_);
v___x_5308_ = lean_unbox(v___x_5307_);
lean_dec(v___x_5307_);
v___y_5278_ = v___y_5296_;
v___y_5279_ = v___y_5298_;
v___y_5280_ = v___y_5297_;
v___y_5281_ = v___y_5299_;
v___y_5282_ = v___y_5300_;
v___y_5283_ = v___x_5302_;
v___y_5284_ = v___x_5308_;
goto v___jp_5277_;
}
else
{
uint8_t v___x_5309_; 
v___x_5309_ = lean_byte_array_fget(v_b_4627_, v___x_5304_);
lean_dec(v___x_5304_);
v___y_5278_ = v___y_5296_;
v___y_5279_ = v___y_5298_;
v___y_5280_ = v___y_5297_;
v___y_5281_ = v___y_5299_;
v___y_5282_ = v___y_5300_;
v___y_5283_ = v___x_5302_;
v___y_5284_ = v___x_5309_;
goto v___jp_5277_;
}
}
v___jp_5310_:
{
uint32_t v___x_5315_; uint32_t v___x_5316_; uint32_t v___x_5317_; uint32_t v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; uint8_t v___x_5321_; 
v___x_5315_ = lean_uint8_to_uint32(v___y_5314_);
v___x_5316_ = 24;
v___x_5317_ = lean_uint32_shift_left(v___x_5315_, v___x_5316_);
v___x_5318_ = lean_uint32_lor(v___y_5313_, v___x_5317_);
v___x_5319_ = lean_uint32_to_nat(v___x_5318_);
v___x_5320_ = lean_array_get_size(v_fst_4593_);
v___x_5321_ = lean_nat_dec_lt(v___x_5319_, v___x_5320_);
if (v___x_5321_ == 0)
{
lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; lean_object* v___x_5326_; 
lean_dec(v___x_4634_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5322_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__1));
v___x_5323_ = l_Nat_reprFast(v___x_5319_);
lean_dec(v___x_5319_);
v___x_5324_ = lean_string_append(v___x_5322_, v___x_5323_);
lean_dec_ref(v___x_5323_);
v___x_5325_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_5325_, 0, v___x_5324_);
v___x_5326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5326_, 0, v___x_5325_);
return v___x_5326_;
}
else
{
lean_object* v___x_5327_; uint8_t v___x_5328_; 
v___x_5327_ = lean_nat_add(v___x_4634_, v___x_4632_);
v___x_5328_ = lean_nat_dec_lt(v___x_4633_, v___x_5327_);
if (v___x_5328_ == 0)
{
lean_object* v___x_5329_; uint8_t v___x_5330_; 
v___x_5329_ = lean_array_fget_borrowed(v_fst_4593_, v___x_5319_);
lean_dec(v___x_5319_);
v___x_5330_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_4634_);
if (v___x_5330_ == 0)
{
lean_object* v___x_5331_; lean_object* v___x_5332_; uint8_t v___x_5333_; 
v___x_5331_ = lean_box(v___x_4636_);
v___x_5332_ = l_outOfBounds___redArg(v___x_5331_);
lean_dec(v___x_5331_);
v___x_5333_ = lean_unbox(v___x_5332_);
lean_dec(v___x_5332_);
lean_inc(v___x_5329_);
v___y_5296_ = v___x_5329_;
v___y_5297_ = v___y_5312_;
v___y_5298_ = v___y_5311_;
v___y_5299_ = v___x_5316_;
v___y_5300_ = v___x_5327_;
v___y_5301_ = v___x_5333_;
goto v___jp_5295_;
}
else
{
uint8_t v___x_5334_; 
v___x_5334_ = lean_byte_array_fget(v_b_4627_, v___x_4634_);
lean_inc(v___x_5329_);
v___y_5296_ = v___x_5329_;
v___y_5297_ = v___y_5312_;
v___y_5298_ = v___y_5311_;
v___y_5299_ = v___x_5316_;
v___y_5300_ = v___x_5327_;
v___y_5301_ = v___x_5334_;
goto v___jp_5295_;
}
}
else
{
lean_object* v___x_5335_; 
lean_dec(v___x_5327_);
lean_dec(v___x_5319_);
lean_dec(v___x_4634_);
lean_del_object(v___x_4630_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5335_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__0));
return v___x_5335_;
}
}
}
v___jp_5336_:
{
uint32_t v___x_5340_; uint32_t v___x_5341_; uint32_t v___x_5342_; uint32_t v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; uint8_t v___x_5346_; 
v___x_5340_ = lean_uint8_to_uint32(v___y_5339_);
v___x_5341_ = 16;
v___x_5342_ = lean_uint32_shift_left(v___x_5340_, v___x_5341_);
v___x_5343_ = lean_uint32_lor(v___y_5338_, v___x_5342_);
v___x_5344_ = lean_unsigned_to_nat(3u);
v___x_5345_ = lean_nat_add(v_pos_4628_, v___x_5344_);
lean_dec(v_pos_4628_);
v___x_5346_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5345_);
if (v___x_5346_ == 0)
{
lean_object* v___x_5347_; lean_object* v___x_5348_; uint8_t v___x_5349_; 
lean_dec(v___x_5345_);
v___x_5347_ = lean_box(v___x_4636_);
v___x_5348_ = l_outOfBounds___redArg(v___x_5347_);
lean_dec(v___x_5347_);
v___x_5349_ = lean_unbox(v___x_5348_);
lean_dec(v___x_5348_);
v___y_5311_ = v___x_5341_;
v___y_5312_ = v___y_5337_;
v___y_5313_ = v___x_5343_;
v___y_5314_ = v___x_5349_;
goto v___jp_5310_;
}
else
{
uint8_t v___x_5350_; 
v___x_5350_ = lean_byte_array_fget(v_b_4627_, v___x_5345_);
lean_dec(v___x_5345_);
v___y_5311_ = v___x_5341_;
v___y_5312_ = v___y_5337_;
v___y_5313_ = v___x_5343_;
v___y_5314_ = v___x_5350_;
goto v___jp_5310_;
}
}
v___jp_5351_:
{
uint32_t v___x_5354_; uint32_t v___x_5355_; uint32_t v___x_5356_; uint32_t v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5359_; uint8_t v___x_5360_; 
v___x_5354_ = lean_uint8_to_uint32(v___y_5353_);
v___x_5355_ = 8;
v___x_5356_ = lean_uint32_shift_left(v___x_5354_, v___x_5355_);
v___x_5357_ = lean_uint32_lor(v___y_5352_, v___x_5356_);
v___x_5358_ = lean_unsigned_to_nat(2u);
v___x_5359_ = lean_nat_add(v_pos_4628_, v___x_5358_);
v___x_5360_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5359_);
if (v___x_5360_ == 0)
{
lean_object* v___x_5361_; lean_object* v___x_5362_; uint8_t v___x_5363_; 
lean_dec(v___x_5359_);
v___x_5361_ = lean_box(v___x_4636_);
v___x_5362_ = l_outOfBounds___redArg(v___x_5361_);
lean_dec(v___x_5361_);
v___x_5363_ = lean_unbox(v___x_5362_);
lean_dec(v___x_5362_);
v___y_5337_ = v___x_5355_;
v___y_5338_ = v___x_5357_;
v___y_5339_ = v___x_5363_;
goto v___jp_5336_;
}
else
{
uint8_t v___x_5364_; 
v___x_5364_ = lean_byte_array_fget(v_b_4627_, v___x_5359_);
lean_dec(v___x_5359_);
v___y_5337_ = v___x_5355_;
v___y_5338_ = v___x_5357_;
v___y_5339_ = v___x_5364_;
goto v___jp_5336_;
}
}
v___jp_5365_:
{
uint32_t v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; uint8_t v___x_5370_; 
v___x_5367_ = lean_uint8_to_uint32(v___y_5366_);
v___x_5368_ = lean_unsigned_to_nat(1u);
v___x_5369_ = lean_nat_add(v_pos_4628_, v___x_5368_);
v___x_5370_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_4627_, v___x_5369_);
if (v___x_5370_ == 0)
{
lean_object* v___x_5371_; lean_object* v___x_5372_; uint8_t v___x_5373_; 
lean_dec(v___x_5369_);
v___x_5371_ = lean_box(v___x_4636_);
v___x_5372_ = l_outOfBounds___redArg(v___x_5371_);
lean_dec(v___x_5371_);
v___x_5373_ = lean_unbox(v___x_5372_);
lean_dec(v___x_5372_);
v___y_5352_ = v___x_5367_;
v___y_5353_ = v___x_5373_;
goto v___jp_5351_;
}
else
{
uint8_t v___x_5374_; 
v___x_5374_ = lean_byte_array_fget(v_b_4627_, v___x_5369_);
lean_dec(v___x_5369_);
v___y_5352_ = v___x_5367_;
v___y_5353_ = v___x_5374_;
goto v___jp_5351_;
}
}
}
else
{
lean_object* v___x_5380_; 
lean_dec(v___x_4634_);
lean_del_object(v___x_4630_);
lean_dec(v_pos_4628_);
lean_dec_ref(v_b_4627_);
lean_dec(v_i_4596_);
lean_dec(v_b_4595_);
v___x_5380_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___closed__4));
return v___x_5380_;
}
}
}
v___jp_4600_:
{
uint32_t v___x_4613_; uint32_t v___x_4614_; uint32_t v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; 
v___x_4613_ = lean_uint8_to_uint32(v___y_4612_);
v___x_4614_ = lean_uint32_shift_left(v___x_4613_, v___y_4608_);
v___x_4615_ = lean_uint32_lor(v___y_4604_, v___x_4614_);
v___x_4616_ = lean_uint32_to_nat(v___y_4606_);
v___x_4617_ = lean_uint32_to_nat(v___y_4610_);
v___x_4618_ = lean_uint32_to_nat(v___y_4609_);
v___x_4619_ = lean_uint32_to_nat(v___x_4615_);
v___x_4620_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4620_, 0, v___y_4603_);
lean_ctor_set(v___x_4620_, 1, v___y_4601_);
lean_ctor_set(v___x_4620_, 2, v___y_4611_);
lean_ctor_set(v___x_4620_, 3, v___y_4607_);
lean_ctor_set(v___x_4620_, 4, v___x_4616_);
lean_ctor_set(v___x_4620_, 5, v___x_4617_);
lean_ctor_set(v___x_4620_, 6, v___x_4618_);
lean_ctor_set(v___x_4620_, 7, v___x_4619_);
v___x_4621_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__3_spec__9___redArg(v___y_4602_, v___x_4620_, v_b_4595_);
v___x_4622_ = lean_nat_add(v_i_4596_, v_step_4599_);
lean_dec(v_i_4596_);
v_b_4595_ = v___x_4621_;
v_i_4596_ = v___x_4622_;
v___y_4597_ = v___y_4605_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg___boxed(lean_object* v_fst_5382_, lean_object* v_range_5383_, lean_object* v_b_5384_, lean_object* v_i_5385_, lean_object* v___y_5386_){
_start:
{
lean_object* v_res_5387_; 
v_res_5387_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v_fst_5382_, v_range_5383_, v_b_5384_, v_i_5385_, v___y_5386_);
lean_dec_ref(v_range_5383_);
lean_dec_ref(v_fst_5382_);
return v_res_5387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(lean_object* v___x_5397_, lean_object* v_fst_5398_, lean_object* v_range_5399_, lean_object* v_b_5400_, lean_object* v_i_5401_, lean_object* v___y_5402_){
_start:
{
lean_object* v_stop_5403_; lean_object* v_step_5404_; lean_object* v_a_5406_; lean_object* v_snd_5407_; lean_object* v___y_5411_; lean_object* v___y_5412_; lean_object* v___y_5413_; lean_object* v___y_5414_; uint32_t v___y_5417_; lean_object* v___y_5418_; lean_object* v___y_5419_; lean_object* v_parent_x3f_5420_; lean_object* v___y_5421_; uint32_t v___y_5459_; uint32_t v___y_5460_; lean_object* v___y_5461_; uint32_t v___y_5462_; lean_object* v___y_5463_; lean_object* v___y_5464_; uint8_t v___y_5465_; uint8_t v___x_5482_; 
v_stop_5403_ = lean_ctor_get(v_range_5399_, 1);
v_step_5404_ = lean_ctor_get(v_range_5399_, 2);
v___x_5482_ = lean_nat_dec_lt(v_i_5401_, v_stop_5403_);
if (v___x_5482_ == 0)
{
lean_object* v___x_5483_; lean_object* v___x_5484_; 
lean_dec(v_i_5401_);
v___x_5483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5483_, 0, v_b_5400_);
lean_ctor_set(v___x_5483_, 1, v___y_5402_);
v___x_5484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5484_, 0, v___x_5483_);
return v___x_5484_;
}
else
{
lean_object* v_b_5485_; lean_object* v_pos_5486_; lean_object* v___x_5488_; uint8_t v_isShared_5489_; uint8_t v_isSharedCheck_6029_; 
v_b_5485_ = lean_ctor_get(v___y_5402_, 0);
v_pos_5486_ = lean_ctor_get(v___y_5402_, 1);
v_isSharedCheck_6029_ = !lean_is_exclusive(v___y_5402_);
if (v_isSharedCheck_6029_ == 0)
{
v___x_5488_ = v___y_5402_;
v_isShared_5489_ = v_isSharedCheck_6029_;
goto v_resetjp_5487_;
}
else
{
lean_inc(v_pos_5486_);
lean_inc(v_b_5485_);
lean_dec(v___y_5402_);
v___x_5488_ = lean_box(0);
v_isShared_5489_ = v_isSharedCheck_6029_;
goto v_resetjp_5487_;
}
v_resetjp_5487_:
{
lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v___x_5492_; uint8_t v___x_5493_; 
v___x_5490_ = lean_unsigned_to_nat(4u);
v___x_5491_ = lean_byte_array_size(v_b_5485_);
v___x_5492_ = lean_nat_add(v_pos_5486_, v___x_5490_);
v___x_5493_ = lean_nat_dec_lt(v___x_5491_, v___x_5492_);
if (v___x_5493_ == 0)
{
uint8_t v___x_5494_; uint32_t v___y_5496_; uint32_t v___y_5497_; uint32_t v___y_5498_; lean_object* v___y_5499_; lean_object* v___y_5500_; lean_object* v___y_5501_; lean_object* v___y_5502_; uint32_t v___y_5503_; uint8_t v___y_5504_; uint32_t v___y_5516_; uint32_t v___y_5517_; uint32_t v___y_5518_; lean_object* v___y_5519_; uint32_t v___y_5520_; uint32_t v___y_5521_; lean_object* v___y_5522_; lean_object* v___y_5523_; lean_object* v___y_5524_; uint8_t v___y_5525_; uint32_t v___y_5537_; uint32_t v___y_5538_; uint32_t v___y_5539_; uint32_t v___y_5540_; lean_object* v___y_5541_; lean_object* v___y_5542_; lean_object* v___y_5543_; lean_object* v___y_5544_; uint8_t v___y_5545_; uint32_t v___y_5555_; uint32_t v___y_5556_; uint32_t v___y_5557_; uint32_t v___y_5558_; lean_object* v___y_5559_; lean_object* v___y_5560_; uint32_t v___y_5561_; uint32_t v___y_5562_; uint32_t v___y_5563_; uint32_t v___y_5564_; uint8_t v___y_5565_; uint32_t v___y_5588_; uint32_t v___y_5589_; uint32_t v___y_5590_; uint32_t v___y_5591_; uint32_t v___y_5592_; lean_object* v___y_5593_; lean_object* v___y_5594_; lean_object* v___y_5595_; uint32_t v___y_5596_; uint32_t v___y_5597_; uint32_t v___y_5598_; uint8_t v___y_5599_; uint32_t v___y_5611_; uint32_t v___y_5612_; uint32_t v___y_5613_; uint32_t v___y_5614_; lean_object* v___y_5615_; lean_object* v___y_5616_; lean_object* v___y_5617_; uint32_t v___y_5618_; uint32_t v___y_5619_; uint32_t v___y_5620_; uint32_t v___y_5621_; uint8_t v___y_5622_; uint32_t v___y_5634_; uint32_t v___y_5635_; uint32_t v___y_5636_; uint32_t v___y_5637_; lean_object* v___y_5638_; lean_object* v___y_5639_; lean_object* v___y_5640_; uint32_t v___y_5641_; uint32_t v___y_5642_; uint32_t v___y_5643_; uint8_t v___y_5644_; uint32_t v___y_5654_; uint32_t v___y_5655_; uint32_t v___y_5656_; uint32_t v___y_5657_; uint32_t v___y_5658_; lean_object* v___y_5659_; lean_object* v___y_5660_; uint32_t v___y_5661_; uint32_t v___y_5662_; uint8_t v___y_5663_; uint32_t v___y_5676_; lean_object* v___y_5677_; uint32_t v___y_5678_; uint32_t v___y_5679_; uint32_t v___y_5680_; uint32_t v___y_5681_; lean_object* v___y_5682_; lean_object* v___y_5683_; uint32_t v___y_5684_; uint32_t v___y_5685_; uint8_t v___y_5686_; uint32_t v___y_5698_; lean_object* v___y_5699_; uint32_t v___y_5700_; uint32_t v___y_5701_; uint32_t v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; uint32_t v___y_5705_; uint32_t v___y_5706_; uint32_t v___y_5707_; uint8_t v___y_5708_; uint32_t v___y_5720_; lean_object* v___y_5721_; uint32_t v___y_5722_; uint32_t v___y_5723_; uint32_t v___y_5724_; lean_object* v___y_5725_; lean_object* v___y_5726_; uint32_t v___y_5727_; uint32_t v___y_5728_; uint8_t v___y_5729_; uint32_t v___y_5739_; lean_object* v___y_5740_; uint32_t v___y_5741_; uint32_t v___y_5742_; uint32_t v___y_5743_; lean_object* v___y_5744_; uint32_t v___y_5745_; uint32_t v___y_5746_; uint8_t v___y_5747_; uint32_t v___y_5760_; lean_object* v___y_5761_; uint32_t v___y_5762_; uint32_t v___y_5763_; uint32_t v___y_5764_; uint32_t v___y_5765_; lean_object* v___y_5766_; lean_object* v___y_5767_; uint32_t v___y_5768_; uint8_t v___y_5769_; uint32_t v___y_5781_; lean_object* v___y_5782_; uint32_t v___y_5783_; uint32_t v___y_5784_; uint32_t v___y_5785_; lean_object* v___y_5786_; uint32_t v___y_5787_; lean_object* v___y_5788_; uint32_t v___y_5789_; uint8_t v___y_5790_; uint32_t v___y_5802_; lean_object* v___y_5803_; uint32_t v___y_5804_; uint32_t v___y_5805_; uint32_t v___y_5806_; lean_object* v___y_5807_; lean_object* v___y_5808_; uint32_t v___y_5809_; uint8_t v___y_5810_; uint32_t v___y_5820_; uint32_t v___y_5821_; uint32_t v___y_5822_; uint32_t v___y_5823_; lean_object* v___y_5824_; lean_object* v___y_5825_; uint32_t v___y_5826_; uint8_t v___y_5827_; uint32_t v___y_5840_; lean_object* v___y_5841_; uint32_t v___y_5842_; uint32_t v___y_5843_; uint32_t v___y_5844_; uint32_t v___y_5845_; lean_object* v___y_5846_; lean_object* v___y_5847_; uint8_t v___y_5848_; uint32_t v___y_5860_; lean_object* v___y_5861_; uint32_t v___y_5862_; uint32_t v___y_5863_; uint32_t v___y_5864_; lean_object* v___y_5865_; lean_object* v___y_5866_; uint32_t v___y_5867_; uint8_t v___y_5868_; uint32_t v___y_5880_; lean_object* v___y_5881_; uint32_t v___y_5882_; uint32_t v___y_5883_; uint32_t v___y_5884_; lean_object* v___y_5885_; lean_object* v___y_5886_; uint8_t v___y_5887_; uint32_t v___y_5897_; uint32_t v___y_5898_; lean_object* v___y_5899_; uint32_t v___y_5900_; uint32_t v___y_5901_; lean_object* v___y_5902_; uint8_t v___y_5903_; uint32_t v___y_5916_; lean_object* v___y_5917_; uint32_t v___y_5918_; uint32_t v___y_5919_; uint32_t v___y_5920_; lean_object* v___y_5921_; uint8_t v___y_5922_; uint32_t v___y_5934_; lean_object* v___y_5935_; uint32_t v___y_5936_; uint32_t v___y_5937_; lean_object* v___y_5938_; uint32_t v___y_5939_; uint8_t v___y_5940_; uint32_t v___y_5952_; lean_object* v___y_5953_; uint32_t v___y_5954_; uint32_t v___y_5955_; lean_object* v___y_5956_; uint8_t v___y_5957_; uint32_t v___y_5967_; uint32_t v___y_5968_; uint32_t v___y_5969_; uint8_t v___y_5970_; uint32_t v___y_5985_; uint32_t v___y_5986_; uint8_t v___y_5987_; uint32_t v___y_6000_; uint8_t v___y_6001_; uint8_t v___y_6014_; uint8_t v___x_6023_; 
v___x_5494_ = 0;
v___x_6023_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v_pos_5486_);
if (v___x_6023_ == 0)
{
lean_object* v___x_6024_; lean_object* v___x_6025_; uint8_t v___x_6026_; 
v___x_6024_ = lean_box(v___x_5494_);
v___x_6025_ = l_outOfBounds___redArg(v___x_6024_);
lean_dec(v___x_6024_);
v___x_6026_ = lean_unbox(v___x_6025_);
lean_dec(v___x_6025_);
v___y_6014_ = v___x_6026_;
goto v___jp_6013_;
}
else
{
uint8_t v___x_6027_; 
v___x_6027_ = lean_byte_array_fget(v_b_5485_, v_pos_5486_);
v___y_6014_ = v___x_6027_;
goto v___jp_6013_;
}
v___jp_5495_:
{
uint32_t v___x_5505_; uint32_t v___x_5506_; uint32_t v___x_5507_; lean_object* v___x_5508_; lean_object* v___x_5509_; uint8_t v___x_5510_; 
v___x_5505_ = lean_uint8_to_uint32(v___y_5504_);
v___x_5506_ = lean_uint32_shift_left(v___x_5505_, v___y_5496_);
v___x_5507_ = lean_uint32_lor(v___y_5503_, v___x_5506_);
v___x_5508_ = lean_unsigned_to_nat(3u);
v___x_5509_ = lean_nat_add(v___y_5500_, v___x_5508_);
lean_dec(v___y_5500_);
v___x_5510_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5509_);
if (v___x_5510_ == 0)
{
lean_object* v___x_5511_; lean_object* v___x_5512_; uint8_t v___x_5513_; 
lean_dec(v___x_5509_);
lean_dec_ref(v_b_5485_);
v___x_5511_ = lean_box(v___x_5494_);
v___x_5512_ = l_outOfBounds___redArg(v___x_5511_);
lean_dec(v___x_5511_);
v___x_5513_ = lean_unbox(v___x_5512_);
lean_dec(v___x_5512_);
v___y_5459_ = v___x_5507_;
v___y_5460_ = v___y_5497_;
v___y_5461_ = v___y_5499_;
v___y_5462_ = v___y_5498_;
v___y_5463_ = v___y_5501_;
v___y_5464_ = v___y_5502_;
v___y_5465_ = v___x_5513_;
goto v___jp_5458_;
}
else
{
uint8_t v___x_5514_; 
v___x_5514_ = lean_byte_array_fget(v_b_5485_, v___x_5509_);
lean_dec(v___x_5509_);
lean_dec_ref(v_b_5485_);
v___y_5459_ = v___x_5507_;
v___y_5460_ = v___y_5497_;
v___y_5461_ = v___y_5499_;
v___y_5462_ = v___y_5498_;
v___y_5463_ = v___y_5501_;
v___y_5464_ = v___y_5502_;
v___y_5465_ = v___x_5514_;
goto v___jp_5458_;
}
}
v___jp_5515_:
{
uint32_t v___x_5526_; uint32_t v___x_5527_; uint32_t v___x_5528_; lean_object* v___x_5529_; lean_object* v___x_5530_; uint8_t v___x_5531_; 
v___x_5526_ = lean_uint8_to_uint32(v___y_5525_);
v___x_5527_ = lean_uint32_shift_left(v___x_5526_, v___y_5521_);
v___x_5528_ = lean_uint32_lor(v___y_5517_, v___x_5527_);
v___x_5529_ = lean_unsigned_to_nat(2u);
v___x_5530_ = lean_nat_add(v___y_5522_, v___x_5529_);
v___x_5531_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5530_);
if (v___x_5531_ == 0)
{
lean_object* v___x_5532_; lean_object* v___x_5533_; uint8_t v___x_5534_; 
lean_dec(v___x_5530_);
v___x_5532_ = lean_box(v___x_5494_);
v___x_5533_ = l_outOfBounds___redArg(v___x_5532_);
lean_dec(v___x_5532_);
v___x_5534_ = lean_unbox(v___x_5533_);
lean_dec(v___x_5533_);
v___y_5496_ = v___y_5516_;
v___y_5497_ = v___y_5518_;
v___y_5498_ = v___y_5520_;
v___y_5499_ = v___y_5519_;
v___y_5500_ = v___y_5522_;
v___y_5501_ = v___y_5523_;
v___y_5502_ = v___y_5524_;
v___y_5503_ = v___x_5528_;
v___y_5504_ = v___x_5534_;
goto v___jp_5495_;
}
else
{
uint8_t v___x_5535_; 
v___x_5535_ = lean_byte_array_fget(v_b_5485_, v___x_5530_);
lean_dec(v___x_5530_);
v___y_5496_ = v___y_5516_;
v___y_5497_ = v___y_5518_;
v___y_5498_ = v___y_5520_;
v___y_5499_ = v___y_5519_;
v___y_5500_ = v___y_5522_;
v___y_5501_ = v___y_5523_;
v___y_5502_ = v___y_5524_;
v___y_5503_ = v___x_5528_;
v___y_5504_ = v___x_5535_;
goto v___jp_5495_;
}
}
v___jp_5536_:
{
uint32_t v___x_5546_; lean_object* v___x_5547_; lean_object* v___x_5548_; uint8_t v___x_5549_; 
v___x_5546_ = lean_uint8_to_uint32(v___y_5545_);
v___x_5547_ = lean_unsigned_to_nat(1u);
v___x_5548_ = lean_nat_add(v___y_5542_, v___x_5547_);
v___x_5549_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5548_);
if (v___x_5549_ == 0)
{
lean_object* v___x_5550_; lean_object* v___x_5551_; uint8_t v___x_5552_; 
lean_dec(v___x_5548_);
v___x_5550_ = lean_box(v___x_5494_);
v___x_5551_ = l_outOfBounds___redArg(v___x_5550_);
lean_dec(v___x_5550_);
v___x_5552_ = lean_unbox(v___x_5551_);
lean_dec(v___x_5551_);
v___y_5516_ = v___y_5537_;
v___y_5517_ = v___x_5546_;
v___y_5518_ = v___y_5538_;
v___y_5519_ = v___y_5541_;
v___y_5520_ = v___y_5540_;
v___y_5521_ = v___y_5539_;
v___y_5522_ = v___y_5542_;
v___y_5523_ = v___y_5543_;
v___y_5524_ = v___y_5544_;
v___y_5525_ = v___x_5552_;
goto v___jp_5515_;
}
else
{
uint8_t v___x_5553_; 
v___x_5553_ = lean_byte_array_fget(v_b_5485_, v___x_5548_);
lean_dec(v___x_5548_);
v___y_5516_ = v___y_5537_;
v___y_5517_ = v___x_5546_;
v___y_5518_ = v___y_5538_;
v___y_5519_ = v___y_5541_;
v___y_5520_ = v___y_5540_;
v___y_5521_ = v___y_5539_;
v___y_5522_ = v___y_5542_;
v___y_5523_ = v___y_5543_;
v___y_5524_ = v___y_5544_;
v___y_5525_ = v___x_5553_;
goto v___jp_5515_;
}
}
v___jp_5554_:
{
lean_object* v___x_5566_; uint8_t v___x_5567_; 
v___x_5566_ = lean_nat_add(v___y_5559_, v___x_5490_);
v___x_5567_ = lean_nat_dec_lt(v___x_5491_, v___x_5566_);
if (v___x_5567_ == 0)
{
uint32_t v___x_5568_; uint32_t v___x_5569_; uint32_t v___x_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; lean_object* v___x_5573_; lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___x_5579_; 
v___x_5568_ = lean_uint8_to_uint32(v___y_5565_);
v___x_5569_ = lean_uint32_shift_left(v___x_5568_, v___y_5556_);
v___x_5570_ = lean_uint32_lor(v___y_5561_, v___x_5569_);
v___x_5571_ = lean_uint32_to_nat(v___y_5563_);
v___x_5572_ = lean_uint32_to_nat(v___y_5562_);
v___x_5573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5573_, 0, v___x_5571_);
lean_ctor_set(v___x_5573_, 1, v___x_5572_);
v___x_5574_ = lean_uint32_to_nat(v___y_5564_);
v___x_5575_ = lean_uint32_to_nat(v___x_5570_);
v___x_5576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5576_, 0, v___x_5574_);
lean_ctor_set(v___x_5576_, 1, v___x_5575_);
v___x_5577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5577_, 0, v___x_5573_);
lean_ctor_set(v___x_5577_, 1, v___x_5576_);
lean_inc_ref(v_b_5485_);
if (v_isShared_5489_ == 0)
{
lean_ctor_set(v___x_5488_, 1, v___x_5566_);
v___x_5579_ = v___x_5488_;
goto v_reusejp_5578_;
}
else
{
lean_object* v_reuseFailAlloc_5585_; 
v_reuseFailAlloc_5585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5585_, 0, v_b_5485_);
lean_ctor_set(v_reuseFailAlloc_5585_, 1, v___x_5566_);
v___x_5579_ = v_reuseFailAlloc_5585_;
goto v_reusejp_5578_;
}
v_reusejp_5578_:
{
uint8_t v___x_5580_; 
v___x_5580_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___y_5559_);
if (v___x_5580_ == 0)
{
lean_object* v___x_5581_; lean_object* v___x_5582_; uint8_t v___x_5583_; 
v___x_5581_ = lean_box(v___x_5494_);
v___x_5582_ = l_outOfBounds___redArg(v___x_5581_);
lean_dec(v___x_5581_);
v___x_5583_ = lean_unbox(v___x_5582_);
lean_dec(v___x_5582_);
v___y_5537_ = v___y_5555_;
v___y_5538_ = v___y_5556_;
v___y_5539_ = v___y_5557_;
v___y_5540_ = v___y_5558_;
v___y_5541_ = v___x_5577_;
v___y_5542_ = v___y_5559_;
v___y_5543_ = v___y_5560_;
v___y_5544_ = v___x_5579_;
v___y_5545_ = v___x_5583_;
goto v___jp_5536_;
}
else
{
uint8_t v___x_5584_; 
v___x_5584_ = lean_byte_array_fget(v_b_5485_, v___y_5559_);
v___y_5537_ = v___y_5555_;
v___y_5538_ = v___y_5556_;
v___y_5539_ = v___y_5557_;
v___y_5540_ = v___y_5558_;
v___y_5541_ = v___x_5577_;
v___y_5542_ = v___y_5559_;
v___y_5543_ = v___y_5560_;
v___y_5544_ = v___x_5579_;
v___y_5545_ = v___x_5584_;
goto v___jp_5536_;
}
}
}
else
{
lean_object* v___x_5586_; 
lean_dec(v___x_5566_);
lean_dec(v___y_5560_);
lean_dec(v___y_5559_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5586_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4));
return v___x_5586_;
}
}
v___jp_5587_:
{
uint32_t v___x_5600_; uint32_t v___x_5601_; uint32_t v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; uint8_t v___x_5605_; 
v___x_5600_ = lean_uint8_to_uint32(v___y_5599_);
v___x_5601_ = lean_uint32_shift_left(v___x_5600_, v___y_5589_);
v___x_5602_ = lean_uint32_lor(v___y_5588_, v___x_5601_);
v___x_5603_ = lean_unsigned_to_nat(3u);
v___x_5604_ = lean_nat_add(v___y_5595_, v___x_5603_);
lean_dec(v___y_5595_);
v___x_5605_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5604_);
if (v___x_5605_ == 0)
{
lean_object* v___x_5606_; lean_object* v___x_5607_; uint8_t v___x_5608_; 
lean_dec(v___x_5604_);
v___x_5606_ = lean_box(v___x_5494_);
v___x_5607_ = l_outOfBounds___redArg(v___x_5606_);
lean_dec(v___x_5606_);
v___x_5608_ = lean_unbox(v___x_5607_);
lean_dec(v___x_5607_);
v___y_5555_ = v___y_5589_;
v___y_5556_ = v___y_5590_;
v___y_5557_ = v___y_5592_;
v___y_5558_ = v___y_5591_;
v___y_5559_ = v___y_5593_;
v___y_5560_ = v___y_5594_;
v___y_5561_ = v___x_5602_;
v___y_5562_ = v___y_5597_;
v___y_5563_ = v___y_5596_;
v___y_5564_ = v___y_5598_;
v___y_5565_ = v___x_5608_;
goto v___jp_5554_;
}
else
{
uint8_t v___x_5609_; 
v___x_5609_ = lean_byte_array_fget(v_b_5485_, v___x_5604_);
lean_dec(v___x_5604_);
v___y_5555_ = v___y_5589_;
v___y_5556_ = v___y_5590_;
v___y_5557_ = v___y_5592_;
v___y_5558_ = v___y_5591_;
v___y_5559_ = v___y_5593_;
v___y_5560_ = v___y_5594_;
v___y_5561_ = v___x_5602_;
v___y_5562_ = v___y_5597_;
v___y_5563_ = v___y_5596_;
v___y_5564_ = v___y_5598_;
v___y_5565_ = v___x_5609_;
goto v___jp_5554_;
}
}
v___jp_5610_:
{
uint32_t v___x_5623_; uint32_t v___x_5624_; uint32_t v___x_5625_; lean_object* v___x_5626_; lean_object* v___x_5627_; uint8_t v___x_5628_; 
v___x_5623_ = lean_uint8_to_uint32(v___y_5622_);
v___x_5624_ = lean_uint32_shift_left(v___x_5623_, v___y_5614_);
v___x_5625_ = lean_uint32_lor(v___y_5618_, v___x_5624_);
v___x_5626_ = lean_unsigned_to_nat(2u);
v___x_5627_ = lean_nat_add(v___y_5617_, v___x_5626_);
v___x_5628_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5627_);
if (v___x_5628_ == 0)
{
lean_object* v___x_5629_; lean_object* v___x_5630_; uint8_t v___x_5631_; 
lean_dec(v___x_5627_);
v___x_5629_ = lean_box(v___x_5494_);
v___x_5630_ = l_outOfBounds___redArg(v___x_5629_);
lean_dec(v___x_5629_);
v___x_5631_ = lean_unbox(v___x_5630_);
lean_dec(v___x_5630_);
v___y_5588_ = v___x_5625_;
v___y_5589_ = v___y_5611_;
v___y_5590_ = v___y_5612_;
v___y_5591_ = v___y_5613_;
v___y_5592_ = v___y_5614_;
v___y_5593_ = v___y_5615_;
v___y_5594_ = v___y_5616_;
v___y_5595_ = v___y_5617_;
v___y_5596_ = v___y_5620_;
v___y_5597_ = v___y_5619_;
v___y_5598_ = v___y_5621_;
v___y_5599_ = v___x_5631_;
goto v___jp_5587_;
}
else
{
uint8_t v___x_5632_; 
v___x_5632_ = lean_byte_array_fget(v_b_5485_, v___x_5627_);
lean_dec(v___x_5627_);
v___y_5588_ = v___x_5625_;
v___y_5589_ = v___y_5611_;
v___y_5590_ = v___y_5612_;
v___y_5591_ = v___y_5613_;
v___y_5592_ = v___y_5614_;
v___y_5593_ = v___y_5615_;
v___y_5594_ = v___y_5616_;
v___y_5595_ = v___y_5617_;
v___y_5596_ = v___y_5620_;
v___y_5597_ = v___y_5619_;
v___y_5598_ = v___y_5621_;
v___y_5599_ = v___x_5632_;
goto v___jp_5587_;
}
}
v___jp_5633_:
{
uint32_t v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; uint8_t v___x_5648_; 
v___x_5645_ = lean_uint8_to_uint32(v___y_5644_);
v___x_5646_ = lean_unsigned_to_nat(1u);
v___x_5647_ = lean_nat_add(v___y_5640_, v___x_5646_);
v___x_5648_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5647_);
if (v___x_5648_ == 0)
{
lean_object* v___x_5649_; lean_object* v___x_5650_; uint8_t v___x_5651_; 
lean_dec(v___x_5647_);
v___x_5649_ = lean_box(v___x_5494_);
v___x_5650_ = l_outOfBounds___redArg(v___x_5649_);
lean_dec(v___x_5649_);
v___x_5651_ = lean_unbox(v___x_5650_);
lean_dec(v___x_5650_);
v___y_5611_ = v___y_5634_;
v___y_5612_ = v___y_5635_;
v___y_5613_ = v___y_5637_;
v___y_5614_ = v___y_5636_;
v___y_5615_ = v___y_5638_;
v___y_5616_ = v___y_5639_;
v___y_5617_ = v___y_5640_;
v___y_5618_ = v___x_5645_;
v___y_5619_ = v___y_5642_;
v___y_5620_ = v___y_5641_;
v___y_5621_ = v___y_5643_;
v___y_5622_ = v___x_5651_;
goto v___jp_5610_;
}
else
{
uint8_t v___x_5652_; 
v___x_5652_ = lean_byte_array_fget(v_b_5485_, v___x_5647_);
lean_dec(v___x_5647_);
v___y_5611_ = v___y_5634_;
v___y_5612_ = v___y_5635_;
v___y_5613_ = v___y_5637_;
v___y_5614_ = v___y_5636_;
v___y_5615_ = v___y_5638_;
v___y_5616_ = v___y_5639_;
v___y_5617_ = v___y_5640_;
v___y_5618_ = v___x_5645_;
v___y_5619_ = v___y_5642_;
v___y_5620_ = v___y_5641_;
v___y_5621_ = v___y_5643_;
v___y_5622_ = v___x_5652_;
goto v___jp_5610_;
}
}
v___jp_5653_:
{
lean_object* v___x_5664_; uint8_t v___x_5665_; 
v___x_5664_ = lean_nat_add(v___y_5660_, v___x_5490_);
v___x_5665_ = lean_nat_dec_lt(v___x_5491_, v___x_5664_);
if (v___x_5665_ == 0)
{
uint32_t v___x_5666_; uint32_t v___x_5667_; uint32_t v___x_5668_; uint8_t v___x_5669_; 
v___x_5666_ = lean_uint8_to_uint32(v___y_5663_);
v___x_5667_ = lean_uint32_shift_left(v___x_5666_, v___y_5656_);
v___x_5668_ = lean_uint32_lor(v___y_5655_, v___x_5667_);
v___x_5669_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___y_5660_);
if (v___x_5669_ == 0)
{
lean_object* v___x_5670_; lean_object* v___x_5671_; uint8_t v___x_5672_; 
v___x_5670_ = lean_box(v___x_5494_);
v___x_5671_ = l_outOfBounds___redArg(v___x_5670_);
lean_dec(v___x_5670_);
v___x_5672_ = lean_unbox(v___x_5671_);
lean_dec(v___x_5671_);
v___y_5634_ = v___y_5654_;
v___y_5635_ = v___y_5656_;
v___y_5636_ = v___y_5658_;
v___y_5637_ = v___y_5657_;
v___y_5638_ = v___x_5664_;
v___y_5639_ = v___y_5659_;
v___y_5640_ = v___y_5660_;
v___y_5641_ = v___y_5662_;
v___y_5642_ = v___y_5661_;
v___y_5643_ = v___x_5668_;
v___y_5644_ = v___x_5672_;
goto v___jp_5633_;
}
else
{
uint8_t v___x_5673_; 
v___x_5673_ = lean_byte_array_fget(v_b_5485_, v___y_5660_);
v___y_5634_ = v___y_5654_;
v___y_5635_ = v___y_5656_;
v___y_5636_ = v___y_5658_;
v___y_5637_ = v___y_5657_;
v___y_5638_ = v___x_5664_;
v___y_5639_ = v___y_5659_;
v___y_5640_ = v___y_5660_;
v___y_5641_ = v___y_5662_;
v___y_5642_ = v___y_5661_;
v___y_5643_ = v___x_5668_;
v___y_5644_ = v___x_5673_;
goto v___jp_5633_;
}
}
else
{
lean_object* v___x_5674_; 
lean_dec(v___x_5664_);
lean_dec(v___y_5660_);
lean_dec(v___y_5659_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5674_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5));
return v___x_5674_;
}
}
v___jp_5675_:
{
uint32_t v___x_5687_; uint32_t v___x_5688_; uint32_t v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; uint8_t v___x_5692_; 
v___x_5687_ = lean_uint8_to_uint32(v___y_5686_);
v___x_5688_ = lean_uint32_shift_left(v___x_5687_, v___y_5676_);
v___x_5689_ = lean_uint32_lor(v___y_5678_, v___x_5688_);
v___x_5690_ = lean_unsigned_to_nat(3u);
v___x_5691_ = lean_nat_add(v___y_5677_, v___x_5690_);
lean_dec(v___y_5677_);
v___x_5692_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5691_);
if (v___x_5692_ == 0)
{
lean_object* v___x_5693_; lean_object* v___x_5694_; uint8_t v___x_5695_; 
lean_dec(v___x_5691_);
v___x_5693_ = lean_box(v___x_5494_);
v___x_5694_ = l_outOfBounds___redArg(v___x_5693_);
lean_dec(v___x_5693_);
v___x_5695_ = lean_unbox(v___x_5694_);
lean_dec(v___x_5694_);
v___y_5654_ = v___y_5676_;
v___y_5655_ = v___x_5689_;
v___y_5656_ = v___y_5679_;
v___y_5657_ = v___y_5681_;
v___y_5658_ = v___y_5680_;
v___y_5659_ = v___y_5682_;
v___y_5660_ = v___y_5683_;
v___y_5661_ = v___y_5685_;
v___y_5662_ = v___y_5684_;
v___y_5663_ = v___x_5695_;
goto v___jp_5653_;
}
else
{
uint8_t v___x_5696_; 
v___x_5696_ = lean_byte_array_fget(v_b_5485_, v___x_5691_);
lean_dec(v___x_5691_);
v___y_5654_ = v___y_5676_;
v___y_5655_ = v___x_5689_;
v___y_5656_ = v___y_5679_;
v___y_5657_ = v___y_5681_;
v___y_5658_ = v___y_5680_;
v___y_5659_ = v___y_5682_;
v___y_5660_ = v___y_5683_;
v___y_5661_ = v___y_5685_;
v___y_5662_ = v___y_5684_;
v___y_5663_ = v___x_5696_;
goto v___jp_5653_;
}
}
v___jp_5697_:
{
uint32_t v___x_5709_; uint32_t v___x_5710_; uint32_t v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; uint8_t v___x_5714_; 
v___x_5709_ = lean_uint8_to_uint32(v___y_5708_);
v___x_5710_ = lean_uint32_shift_left(v___x_5709_, v___y_5702_);
v___x_5711_ = lean_uint32_lor(v___y_5705_, v___x_5710_);
v___x_5712_ = lean_unsigned_to_nat(2u);
v___x_5713_ = lean_nat_add(v___y_5699_, v___x_5712_);
v___x_5714_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5713_);
if (v___x_5714_ == 0)
{
lean_object* v___x_5715_; lean_object* v___x_5716_; uint8_t v___x_5717_; 
lean_dec(v___x_5713_);
v___x_5715_ = lean_box(v___x_5494_);
v___x_5716_ = l_outOfBounds___redArg(v___x_5715_);
lean_dec(v___x_5715_);
v___x_5717_ = lean_unbox(v___x_5716_);
lean_dec(v___x_5716_);
v___y_5676_ = v___y_5698_;
v___y_5677_ = v___y_5699_;
v___y_5678_ = v___x_5711_;
v___y_5679_ = v___y_5700_;
v___y_5680_ = v___y_5702_;
v___y_5681_ = v___y_5701_;
v___y_5682_ = v___y_5703_;
v___y_5683_ = v___y_5704_;
v___y_5684_ = v___y_5707_;
v___y_5685_ = v___y_5706_;
v___y_5686_ = v___x_5717_;
goto v___jp_5675_;
}
else
{
uint8_t v___x_5718_; 
v___x_5718_ = lean_byte_array_fget(v_b_5485_, v___x_5713_);
lean_dec(v___x_5713_);
v___y_5676_ = v___y_5698_;
v___y_5677_ = v___y_5699_;
v___y_5678_ = v___x_5711_;
v___y_5679_ = v___y_5700_;
v___y_5680_ = v___y_5702_;
v___y_5681_ = v___y_5701_;
v___y_5682_ = v___y_5703_;
v___y_5683_ = v___y_5704_;
v___y_5684_ = v___y_5707_;
v___y_5685_ = v___y_5706_;
v___y_5686_ = v___x_5718_;
goto v___jp_5675_;
}
}
v___jp_5719_:
{
uint32_t v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5732_; uint8_t v___x_5733_; 
v___x_5730_ = lean_uint8_to_uint32(v___y_5729_);
v___x_5731_ = lean_unsigned_to_nat(1u);
v___x_5732_ = lean_nat_add(v___y_5721_, v___x_5731_);
v___x_5733_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5732_);
if (v___x_5733_ == 0)
{
lean_object* v___x_5734_; lean_object* v___x_5735_; uint8_t v___x_5736_; 
lean_dec(v___x_5732_);
v___x_5734_ = lean_box(v___x_5494_);
v___x_5735_ = l_outOfBounds___redArg(v___x_5734_);
lean_dec(v___x_5734_);
v___x_5736_ = lean_unbox(v___x_5735_);
lean_dec(v___x_5735_);
v___y_5698_ = v___y_5720_;
v___y_5699_ = v___y_5721_;
v___y_5700_ = v___y_5722_;
v___y_5701_ = v___y_5724_;
v___y_5702_ = v___y_5723_;
v___y_5703_ = v___y_5725_;
v___y_5704_ = v___y_5726_;
v___y_5705_ = v___x_5730_;
v___y_5706_ = v___y_5728_;
v___y_5707_ = v___y_5727_;
v___y_5708_ = v___x_5736_;
goto v___jp_5697_;
}
else
{
uint8_t v___x_5737_; 
v___x_5737_ = lean_byte_array_fget(v_b_5485_, v___x_5732_);
lean_dec(v___x_5732_);
v___y_5698_ = v___y_5720_;
v___y_5699_ = v___y_5721_;
v___y_5700_ = v___y_5722_;
v___y_5701_ = v___y_5724_;
v___y_5702_ = v___y_5723_;
v___y_5703_ = v___y_5725_;
v___y_5704_ = v___y_5726_;
v___y_5705_ = v___x_5730_;
v___y_5706_ = v___y_5728_;
v___y_5707_ = v___y_5727_;
v___y_5708_ = v___x_5737_;
goto v___jp_5697_;
}
}
v___jp_5738_:
{
lean_object* v___x_5748_; uint8_t v___x_5749_; 
v___x_5748_ = lean_nat_add(v___y_5740_, v___x_5490_);
v___x_5749_ = lean_nat_dec_lt(v___x_5491_, v___x_5748_);
if (v___x_5749_ == 0)
{
uint32_t v___x_5750_; uint32_t v___x_5751_; uint32_t v___x_5752_; uint8_t v___x_5753_; 
v___x_5750_ = lean_uint8_to_uint32(v___y_5747_);
v___x_5751_ = lean_uint32_shift_left(v___x_5750_, v___y_5741_);
v___x_5752_ = lean_uint32_lor(v___y_5746_, v___x_5751_);
v___x_5753_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___y_5740_);
if (v___x_5753_ == 0)
{
lean_object* v___x_5754_; lean_object* v___x_5755_; uint8_t v___x_5756_; 
v___x_5754_ = lean_box(v___x_5494_);
v___x_5755_ = l_outOfBounds___redArg(v___x_5754_);
lean_dec(v___x_5754_);
v___x_5756_ = lean_unbox(v___x_5755_);
lean_dec(v___x_5755_);
v___y_5720_ = v___y_5739_;
v___y_5721_ = v___y_5740_;
v___y_5722_ = v___y_5741_;
v___y_5723_ = v___y_5743_;
v___y_5724_ = v___y_5742_;
v___y_5725_ = v___y_5744_;
v___y_5726_ = v___x_5748_;
v___y_5727_ = v___y_5745_;
v___y_5728_ = v___x_5752_;
v___y_5729_ = v___x_5756_;
goto v___jp_5719_;
}
else
{
uint8_t v___x_5757_; 
v___x_5757_ = lean_byte_array_fget(v_b_5485_, v___y_5740_);
v___y_5720_ = v___y_5739_;
v___y_5721_ = v___y_5740_;
v___y_5722_ = v___y_5741_;
v___y_5723_ = v___y_5743_;
v___y_5724_ = v___y_5742_;
v___y_5725_ = v___y_5744_;
v___y_5726_ = v___x_5748_;
v___y_5727_ = v___y_5745_;
v___y_5728_ = v___x_5752_;
v___y_5729_ = v___x_5757_;
goto v___jp_5719_;
}
}
else
{
lean_object* v___x_5758_; 
lean_dec(v___x_5748_);
lean_dec(v___y_5744_);
lean_dec(v___y_5740_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5758_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5));
return v___x_5758_;
}
}
v___jp_5759_:
{
uint32_t v___x_5770_; uint32_t v___x_5771_; uint32_t v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; uint8_t v___x_5775_; 
v___x_5770_ = lean_uint8_to_uint32(v___y_5769_);
v___x_5771_ = lean_uint32_shift_left(v___x_5770_, v___y_5760_);
v___x_5772_ = lean_uint32_lor(v___y_5765_, v___x_5771_);
v___x_5773_ = lean_unsigned_to_nat(3u);
v___x_5774_ = lean_nat_add(v___y_5767_, v___x_5773_);
lean_dec(v___y_5767_);
v___x_5775_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5774_);
if (v___x_5775_ == 0)
{
lean_object* v___x_5776_; lean_object* v___x_5777_; uint8_t v___x_5778_; 
lean_dec(v___x_5774_);
v___x_5776_ = lean_box(v___x_5494_);
v___x_5777_ = l_outOfBounds___redArg(v___x_5776_);
lean_dec(v___x_5776_);
v___x_5778_ = lean_unbox(v___x_5777_);
lean_dec(v___x_5777_);
v___y_5739_ = v___y_5760_;
v___y_5740_ = v___y_5761_;
v___y_5741_ = v___y_5762_;
v___y_5742_ = v___y_5764_;
v___y_5743_ = v___y_5763_;
v___y_5744_ = v___y_5766_;
v___y_5745_ = v___y_5768_;
v___y_5746_ = v___x_5772_;
v___y_5747_ = v___x_5778_;
goto v___jp_5738_;
}
else
{
uint8_t v___x_5779_; 
v___x_5779_ = lean_byte_array_fget(v_b_5485_, v___x_5774_);
lean_dec(v___x_5774_);
v___y_5739_ = v___y_5760_;
v___y_5740_ = v___y_5761_;
v___y_5741_ = v___y_5762_;
v___y_5742_ = v___y_5764_;
v___y_5743_ = v___y_5763_;
v___y_5744_ = v___y_5766_;
v___y_5745_ = v___y_5768_;
v___y_5746_ = v___x_5772_;
v___y_5747_ = v___x_5779_;
goto v___jp_5738_;
}
}
v___jp_5780_:
{
uint32_t v___x_5791_; uint32_t v___x_5792_; uint32_t v___x_5793_; lean_object* v___x_5794_; lean_object* v___x_5795_; uint8_t v___x_5796_; 
v___x_5791_ = lean_uint8_to_uint32(v___y_5790_);
v___x_5792_ = lean_uint32_shift_left(v___x_5791_, v___y_5785_);
v___x_5793_ = lean_uint32_lor(v___y_5787_, v___x_5792_);
v___x_5794_ = lean_unsigned_to_nat(2u);
v___x_5795_ = lean_nat_add(v___y_5788_, v___x_5794_);
v___x_5796_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5795_);
if (v___x_5796_ == 0)
{
lean_object* v___x_5797_; lean_object* v___x_5798_; uint8_t v___x_5799_; 
lean_dec(v___x_5795_);
v___x_5797_ = lean_box(v___x_5494_);
v___x_5798_ = l_outOfBounds___redArg(v___x_5797_);
lean_dec(v___x_5797_);
v___x_5799_ = lean_unbox(v___x_5798_);
lean_dec(v___x_5798_);
v___y_5760_ = v___y_5781_;
v___y_5761_ = v___y_5782_;
v___y_5762_ = v___y_5783_;
v___y_5763_ = v___y_5785_;
v___y_5764_ = v___y_5784_;
v___y_5765_ = v___x_5793_;
v___y_5766_ = v___y_5786_;
v___y_5767_ = v___y_5788_;
v___y_5768_ = v___y_5789_;
v___y_5769_ = v___x_5799_;
goto v___jp_5759_;
}
else
{
uint8_t v___x_5800_; 
v___x_5800_ = lean_byte_array_fget(v_b_5485_, v___x_5795_);
lean_dec(v___x_5795_);
v___y_5760_ = v___y_5781_;
v___y_5761_ = v___y_5782_;
v___y_5762_ = v___y_5783_;
v___y_5763_ = v___y_5785_;
v___y_5764_ = v___y_5784_;
v___y_5765_ = v___x_5793_;
v___y_5766_ = v___y_5786_;
v___y_5767_ = v___y_5788_;
v___y_5768_ = v___y_5789_;
v___y_5769_ = v___x_5800_;
goto v___jp_5759_;
}
}
v___jp_5801_:
{
uint32_t v___x_5811_; lean_object* v___x_5812_; lean_object* v___x_5813_; uint8_t v___x_5814_; 
v___x_5811_ = lean_uint8_to_uint32(v___y_5810_);
v___x_5812_ = lean_unsigned_to_nat(1u);
v___x_5813_ = lean_nat_add(v___y_5808_, v___x_5812_);
v___x_5814_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5813_);
if (v___x_5814_ == 0)
{
lean_object* v___x_5815_; lean_object* v___x_5816_; uint8_t v___x_5817_; 
lean_dec(v___x_5813_);
v___x_5815_ = lean_box(v___x_5494_);
v___x_5816_ = l_outOfBounds___redArg(v___x_5815_);
lean_dec(v___x_5815_);
v___x_5817_ = lean_unbox(v___x_5816_);
lean_dec(v___x_5816_);
v___y_5781_ = v___y_5802_;
v___y_5782_ = v___y_5803_;
v___y_5783_ = v___y_5804_;
v___y_5784_ = v___y_5806_;
v___y_5785_ = v___y_5805_;
v___y_5786_ = v___y_5807_;
v___y_5787_ = v___x_5811_;
v___y_5788_ = v___y_5808_;
v___y_5789_ = v___y_5809_;
v___y_5790_ = v___x_5817_;
goto v___jp_5780_;
}
else
{
uint8_t v___x_5818_; 
v___x_5818_ = lean_byte_array_fget(v_b_5485_, v___x_5813_);
lean_dec(v___x_5813_);
v___y_5781_ = v___y_5802_;
v___y_5782_ = v___y_5803_;
v___y_5783_ = v___y_5804_;
v___y_5784_ = v___y_5806_;
v___y_5785_ = v___y_5805_;
v___y_5786_ = v___y_5807_;
v___y_5787_ = v___x_5811_;
v___y_5788_ = v___y_5808_;
v___y_5789_ = v___y_5809_;
v___y_5790_ = v___x_5818_;
goto v___jp_5780_;
}
}
v___jp_5819_:
{
lean_object* v___x_5828_; uint8_t v___x_5829_; 
v___x_5828_ = lean_nat_add(v___y_5825_, v___x_5490_);
v___x_5829_ = lean_nat_dec_lt(v___x_5491_, v___x_5828_);
if (v___x_5829_ == 0)
{
uint32_t v___x_5830_; uint32_t v___x_5831_; uint32_t v___x_5832_; uint8_t v___x_5833_; 
v___x_5830_ = lean_uint8_to_uint32(v___y_5827_);
v___x_5831_ = lean_uint32_shift_left(v___x_5830_, v___y_5821_);
v___x_5832_ = lean_uint32_lor(v___y_5826_, v___x_5831_);
v___x_5833_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___y_5825_);
if (v___x_5833_ == 0)
{
lean_object* v___x_5834_; lean_object* v___x_5835_; uint8_t v___x_5836_; 
v___x_5834_ = lean_box(v___x_5494_);
v___x_5835_ = l_outOfBounds___redArg(v___x_5834_);
lean_dec(v___x_5834_);
v___x_5836_ = lean_unbox(v___x_5835_);
lean_dec(v___x_5835_);
v___y_5802_ = v___y_5820_;
v___y_5803_ = v___x_5828_;
v___y_5804_ = v___y_5821_;
v___y_5805_ = v___y_5823_;
v___y_5806_ = v___y_5822_;
v___y_5807_ = v___y_5824_;
v___y_5808_ = v___y_5825_;
v___y_5809_ = v___x_5832_;
v___y_5810_ = v___x_5836_;
goto v___jp_5801_;
}
else
{
uint8_t v___x_5837_; 
v___x_5837_ = lean_byte_array_fget(v_b_5485_, v___y_5825_);
v___y_5802_ = v___y_5820_;
v___y_5803_ = v___x_5828_;
v___y_5804_ = v___y_5821_;
v___y_5805_ = v___y_5823_;
v___y_5806_ = v___y_5822_;
v___y_5807_ = v___y_5824_;
v___y_5808_ = v___y_5825_;
v___y_5809_ = v___x_5832_;
v___y_5810_ = v___x_5837_;
goto v___jp_5801_;
}
}
else
{
lean_object* v___x_5838_; 
lean_dec(v___x_5828_);
lean_dec(v___y_5825_);
lean_dec(v___y_5824_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5838_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5));
return v___x_5838_;
}
}
v___jp_5839_:
{
uint32_t v___x_5849_; uint32_t v___x_5850_; uint32_t v___x_5851_; lean_object* v___x_5852_; lean_object* v___x_5853_; uint8_t v___x_5854_; 
v___x_5849_ = lean_uint8_to_uint32(v___y_5848_);
v___x_5850_ = lean_uint32_shift_left(v___x_5849_, v___y_5840_);
v___x_5851_ = lean_uint32_lor(v___y_5845_, v___x_5850_);
v___x_5852_ = lean_unsigned_to_nat(3u);
v___x_5853_ = lean_nat_add(v___y_5841_, v___x_5852_);
lean_dec(v___y_5841_);
v___x_5854_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5853_);
if (v___x_5854_ == 0)
{
lean_object* v___x_5855_; lean_object* v___x_5856_; uint8_t v___x_5857_; 
lean_dec(v___x_5853_);
v___x_5855_ = lean_box(v___x_5494_);
v___x_5856_ = l_outOfBounds___redArg(v___x_5855_);
lean_dec(v___x_5855_);
v___x_5857_ = lean_unbox(v___x_5856_);
lean_dec(v___x_5856_);
v___y_5820_ = v___y_5840_;
v___y_5821_ = v___y_5842_;
v___y_5822_ = v___y_5844_;
v___y_5823_ = v___y_5843_;
v___y_5824_ = v___y_5846_;
v___y_5825_ = v___y_5847_;
v___y_5826_ = v___x_5851_;
v___y_5827_ = v___x_5857_;
goto v___jp_5819_;
}
else
{
uint8_t v___x_5858_; 
v___x_5858_ = lean_byte_array_fget(v_b_5485_, v___x_5853_);
lean_dec(v___x_5853_);
v___y_5820_ = v___y_5840_;
v___y_5821_ = v___y_5842_;
v___y_5822_ = v___y_5844_;
v___y_5823_ = v___y_5843_;
v___y_5824_ = v___y_5846_;
v___y_5825_ = v___y_5847_;
v___y_5826_ = v___x_5851_;
v___y_5827_ = v___x_5858_;
goto v___jp_5819_;
}
}
v___jp_5859_:
{
uint32_t v___x_5869_; uint32_t v___x_5870_; uint32_t v___x_5871_; lean_object* v___x_5872_; lean_object* v___x_5873_; uint8_t v___x_5874_; 
v___x_5869_ = lean_uint8_to_uint32(v___y_5868_);
v___x_5870_ = lean_uint32_shift_left(v___x_5869_, v___y_5864_);
v___x_5871_ = lean_uint32_lor(v___y_5867_, v___x_5870_);
v___x_5872_ = lean_unsigned_to_nat(2u);
v___x_5873_ = lean_nat_add(v___y_5861_, v___x_5872_);
v___x_5874_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5873_);
if (v___x_5874_ == 0)
{
lean_object* v___x_5875_; lean_object* v___x_5876_; uint8_t v___x_5877_; 
lean_dec(v___x_5873_);
v___x_5875_ = lean_box(v___x_5494_);
v___x_5876_ = l_outOfBounds___redArg(v___x_5875_);
lean_dec(v___x_5875_);
v___x_5877_ = lean_unbox(v___x_5876_);
lean_dec(v___x_5876_);
v___y_5840_ = v___y_5860_;
v___y_5841_ = v___y_5861_;
v___y_5842_ = v___y_5862_;
v___y_5843_ = v___y_5864_;
v___y_5844_ = v___y_5863_;
v___y_5845_ = v___x_5871_;
v___y_5846_ = v___y_5865_;
v___y_5847_ = v___y_5866_;
v___y_5848_ = v___x_5877_;
goto v___jp_5839_;
}
else
{
uint8_t v___x_5878_; 
v___x_5878_ = lean_byte_array_fget(v_b_5485_, v___x_5873_);
lean_dec(v___x_5873_);
v___y_5840_ = v___y_5860_;
v___y_5841_ = v___y_5861_;
v___y_5842_ = v___y_5862_;
v___y_5843_ = v___y_5864_;
v___y_5844_ = v___y_5863_;
v___y_5845_ = v___x_5871_;
v___y_5846_ = v___y_5865_;
v___y_5847_ = v___y_5866_;
v___y_5848_ = v___x_5878_;
goto v___jp_5839_;
}
}
v___jp_5879_:
{
uint32_t v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; uint8_t v___x_5891_; 
v___x_5888_ = lean_uint8_to_uint32(v___y_5887_);
v___x_5889_ = lean_unsigned_to_nat(1u);
v___x_5890_ = lean_nat_add(v___y_5881_, v___x_5889_);
v___x_5891_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5890_);
if (v___x_5891_ == 0)
{
lean_object* v___x_5892_; lean_object* v___x_5893_; uint8_t v___x_5894_; 
lean_dec(v___x_5890_);
v___x_5892_ = lean_box(v___x_5494_);
v___x_5893_ = l_outOfBounds___redArg(v___x_5892_);
lean_dec(v___x_5892_);
v___x_5894_ = lean_unbox(v___x_5893_);
lean_dec(v___x_5893_);
v___y_5860_ = v___y_5880_;
v___y_5861_ = v___y_5881_;
v___y_5862_ = v___y_5882_;
v___y_5863_ = v___y_5884_;
v___y_5864_ = v___y_5883_;
v___y_5865_ = v___y_5885_;
v___y_5866_ = v___y_5886_;
v___y_5867_ = v___x_5888_;
v___y_5868_ = v___x_5894_;
goto v___jp_5859_;
}
else
{
uint8_t v___x_5895_; 
v___x_5895_ = lean_byte_array_fget(v_b_5485_, v___x_5890_);
lean_dec(v___x_5890_);
v___y_5860_ = v___y_5880_;
v___y_5861_ = v___y_5881_;
v___y_5862_ = v___y_5882_;
v___y_5863_ = v___y_5884_;
v___y_5864_ = v___y_5883_;
v___y_5865_ = v___y_5885_;
v___y_5866_ = v___y_5886_;
v___y_5867_ = v___x_5888_;
v___y_5868_ = v___x_5895_;
goto v___jp_5859_;
}
}
v___jp_5896_:
{
lean_object* v___x_5904_; uint8_t v___x_5905_; 
v___x_5904_ = lean_nat_add(v___y_5899_, v___x_5490_);
v___x_5905_ = lean_nat_dec_lt(v___x_5491_, v___x_5904_);
if (v___x_5905_ == 0)
{
uint32_t v___x_5906_; uint32_t v___x_5907_; uint32_t v___x_5908_; uint8_t v___x_5909_; 
v___x_5906_ = lean_uint8_to_uint32(v___y_5903_);
v___x_5907_ = lean_uint32_shift_left(v___x_5906_, v___y_5900_);
v___x_5908_ = lean_uint32_lor(v___y_5898_, v___x_5907_);
v___x_5909_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___y_5899_);
if (v___x_5909_ == 0)
{
lean_object* v___x_5910_; lean_object* v___x_5911_; uint8_t v___x_5912_; 
v___x_5910_ = lean_box(v___x_5494_);
v___x_5911_ = l_outOfBounds___redArg(v___x_5910_);
lean_dec(v___x_5910_);
v___x_5912_ = lean_unbox(v___x_5911_);
lean_dec(v___x_5911_);
v___y_5880_ = v___y_5897_;
v___y_5881_ = v___y_5899_;
v___y_5882_ = v___y_5900_;
v___y_5883_ = v___y_5901_;
v___y_5884_ = v___x_5908_;
v___y_5885_ = v___y_5902_;
v___y_5886_ = v___x_5904_;
v___y_5887_ = v___x_5912_;
goto v___jp_5879_;
}
else
{
uint8_t v___x_5913_; 
v___x_5913_ = lean_byte_array_fget(v_b_5485_, v___y_5899_);
v___y_5880_ = v___y_5897_;
v___y_5881_ = v___y_5899_;
v___y_5882_ = v___y_5900_;
v___y_5883_ = v___y_5901_;
v___y_5884_ = v___x_5908_;
v___y_5885_ = v___y_5902_;
v___y_5886_ = v___x_5904_;
v___y_5887_ = v___x_5913_;
goto v___jp_5879_;
}
}
else
{
lean_object* v___x_5914_; 
lean_dec(v___x_5904_);
lean_dec(v___y_5902_);
lean_dec(v___y_5899_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5914_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__5));
return v___x_5914_;
}
}
v___jp_5915_:
{
uint32_t v___x_5923_; uint32_t v___x_5924_; uint32_t v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; uint8_t v___x_5928_; 
v___x_5923_ = lean_uint8_to_uint32(v___y_5922_);
v___x_5924_ = lean_uint32_shift_left(v___x_5923_, v___y_5916_);
v___x_5925_ = lean_uint32_lor(v___y_5920_, v___x_5924_);
v___x_5926_ = lean_unsigned_to_nat(3u);
v___x_5927_ = lean_nat_add(v___x_5492_, v___x_5926_);
lean_dec(v___x_5492_);
v___x_5928_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5927_);
if (v___x_5928_ == 0)
{
lean_object* v___x_5929_; lean_object* v___x_5930_; uint8_t v___x_5931_; 
lean_dec(v___x_5927_);
v___x_5929_ = lean_box(v___x_5494_);
v___x_5930_ = l_outOfBounds___redArg(v___x_5929_);
lean_dec(v___x_5929_);
v___x_5931_ = lean_unbox(v___x_5930_);
lean_dec(v___x_5930_);
v___y_5897_ = v___y_5916_;
v___y_5898_ = v___x_5925_;
v___y_5899_ = v___y_5917_;
v___y_5900_ = v___y_5918_;
v___y_5901_ = v___y_5919_;
v___y_5902_ = v___y_5921_;
v___y_5903_ = v___x_5931_;
goto v___jp_5896_;
}
else
{
uint8_t v___x_5932_; 
v___x_5932_ = lean_byte_array_fget(v_b_5485_, v___x_5927_);
lean_dec(v___x_5927_);
v___y_5897_ = v___y_5916_;
v___y_5898_ = v___x_5925_;
v___y_5899_ = v___y_5917_;
v___y_5900_ = v___y_5918_;
v___y_5901_ = v___y_5919_;
v___y_5902_ = v___y_5921_;
v___y_5903_ = v___x_5932_;
goto v___jp_5896_;
}
}
v___jp_5933_:
{
uint32_t v___x_5941_; uint32_t v___x_5942_; uint32_t v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; uint8_t v___x_5946_; 
v___x_5941_ = lean_uint8_to_uint32(v___y_5940_);
v___x_5942_ = lean_uint32_shift_left(v___x_5941_, v___y_5937_);
v___x_5943_ = lean_uint32_lor(v___y_5939_, v___x_5942_);
v___x_5944_ = lean_unsigned_to_nat(2u);
v___x_5945_ = lean_nat_add(v___x_5492_, v___x_5944_);
v___x_5946_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5945_);
if (v___x_5946_ == 0)
{
lean_object* v___x_5947_; lean_object* v___x_5948_; uint8_t v___x_5949_; 
lean_dec(v___x_5945_);
v___x_5947_ = lean_box(v___x_5494_);
v___x_5948_ = l_outOfBounds___redArg(v___x_5947_);
lean_dec(v___x_5947_);
v___x_5949_ = lean_unbox(v___x_5948_);
lean_dec(v___x_5948_);
v___y_5916_ = v___y_5934_;
v___y_5917_ = v___y_5935_;
v___y_5918_ = v___y_5936_;
v___y_5919_ = v___y_5937_;
v___y_5920_ = v___x_5943_;
v___y_5921_ = v___y_5938_;
v___y_5922_ = v___x_5949_;
goto v___jp_5915_;
}
else
{
uint8_t v___x_5950_; 
v___x_5950_ = lean_byte_array_fget(v_b_5485_, v___x_5945_);
lean_dec(v___x_5945_);
v___y_5916_ = v___y_5934_;
v___y_5917_ = v___y_5935_;
v___y_5918_ = v___y_5936_;
v___y_5919_ = v___y_5937_;
v___y_5920_ = v___x_5943_;
v___y_5921_ = v___y_5938_;
v___y_5922_ = v___x_5950_;
goto v___jp_5915_;
}
}
v___jp_5951_:
{
uint32_t v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; uint8_t v___x_5961_; 
v___x_5958_ = lean_uint8_to_uint32(v___y_5957_);
v___x_5959_ = lean_unsigned_to_nat(1u);
v___x_5960_ = lean_nat_add(v___x_5492_, v___x_5959_);
v___x_5961_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5960_);
if (v___x_5961_ == 0)
{
lean_object* v___x_5962_; lean_object* v___x_5963_; uint8_t v___x_5964_; 
lean_dec(v___x_5960_);
v___x_5962_ = lean_box(v___x_5494_);
v___x_5963_ = l_outOfBounds___redArg(v___x_5962_);
lean_dec(v___x_5962_);
v___x_5964_ = lean_unbox(v___x_5963_);
lean_dec(v___x_5963_);
v___y_5934_ = v___y_5952_;
v___y_5935_ = v___y_5953_;
v___y_5936_ = v___y_5954_;
v___y_5937_ = v___y_5955_;
v___y_5938_ = v___y_5956_;
v___y_5939_ = v___x_5958_;
v___y_5940_ = v___x_5964_;
goto v___jp_5933_;
}
else
{
uint8_t v___x_5965_; 
v___x_5965_ = lean_byte_array_fget(v_b_5485_, v___x_5960_);
lean_dec(v___x_5960_);
v___y_5934_ = v___y_5952_;
v___y_5935_ = v___y_5953_;
v___y_5936_ = v___y_5954_;
v___y_5937_ = v___y_5955_;
v___y_5938_ = v___y_5956_;
v___y_5939_ = v___x_5958_;
v___y_5940_ = v___x_5965_;
goto v___jp_5933_;
}
}
v___jp_5966_:
{
lean_object* v___x_5971_; uint8_t v___x_5972_; 
v___x_5971_ = lean_nat_add(v___x_5492_, v___x_5490_);
v___x_5972_ = lean_nat_dec_lt(v___x_5491_, v___x_5971_);
if (v___x_5972_ == 0)
{
uint32_t v___x_5973_; uint32_t v___x_5974_; uint32_t v___x_5975_; uint32_t v___x_5976_; lean_object* v___x_5977_; uint8_t v___x_5978_; 
v___x_5973_ = lean_uint8_to_uint32(v___y_5970_);
v___x_5974_ = 24;
v___x_5975_ = lean_uint32_shift_left(v___x_5973_, v___x_5974_);
v___x_5976_ = lean_uint32_lor(v___y_5969_, v___x_5975_);
v___x_5977_ = lean_uint32_to_nat(v___x_5976_);
v___x_5978_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5492_);
if (v___x_5978_ == 0)
{
lean_object* v___x_5979_; lean_object* v___x_5980_; uint8_t v___x_5981_; 
v___x_5979_ = lean_box(v___x_5494_);
v___x_5980_ = l_outOfBounds___redArg(v___x_5979_);
lean_dec(v___x_5979_);
v___x_5981_ = lean_unbox(v___x_5980_);
lean_dec(v___x_5980_);
v___y_5952_ = v___y_5967_;
v___y_5953_ = v___x_5971_;
v___y_5954_ = v___x_5974_;
v___y_5955_ = v___y_5968_;
v___y_5956_ = v___x_5977_;
v___y_5957_ = v___x_5981_;
goto v___jp_5951_;
}
else
{
uint8_t v___x_5982_; 
v___x_5982_ = lean_byte_array_fget(v_b_5485_, v___x_5492_);
v___y_5952_ = v___y_5967_;
v___y_5953_ = v___x_5971_;
v___y_5954_ = v___x_5974_;
v___y_5955_ = v___y_5968_;
v___y_5956_ = v___x_5977_;
v___y_5957_ = v___x_5982_;
goto v___jp_5951_;
}
}
else
{
lean_object* v___x_5983_; 
lean_dec(v___x_5971_);
lean_dec(v___x_5492_);
lean_del_object(v___x_5488_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5983_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4));
return v___x_5983_;
}
}
v___jp_5984_:
{
uint32_t v___x_5988_; uint32_t v___x_5989_; uint32_t v___x_5990_; uint32_t v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; uint8_t v___x_5994_; 
v___x_5988_ = lean_uint8_to_uint32(v___y_5987_);
v___x_5989_ = 16;
v___x_5990_ = lean_uint32_shift_left(v___x_5988_, v___x_5989_);
v___x_5991_ = lean_uint32_lor(v___y_5985_, v___x_5990_);
v___x_5992_ = lean_unsigned_to_nat(3u);
v___x_5993_ = lean_nat_add(v_pos_5486_, v___x_5992_);
lean_dec(v_pos_5486_);
v___x_5994_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_5993_);
if (v___x_5994_ == 0)
{
lean_object* v___x_5995_; lean_object* v___x_5996_; uint8_t v___x_5997_; 
lean_dec(v___x_5993_);
v___x_5995_ = lean_box(v___x_5494_);
v___x_5996_ = l_outOfBounds___redArg(v___x_5995_);
lean_dec(v___x_5995_);
v___x_5997_ = lean_unbox(v___x_5996_);
lean_dec(v___x_5996_);
v___y_5967_ = v___x_5989_;
v___y_5968_ = v___y_5986_;
v___y_5969_ = v___x_5991_;
v___y_5970_ = v___x_5997_;
goto v___jp_5966_;
}
else
{
uint8_t v___x_5998_; 
v___x_5998_ = lean_byte_array_fget(v_b_5485_, v___x_5993_);
lean_dec(v___x_5993_);
v___y_5967_ = v___x_5989_;
v___y_5968_ = v___y_5986_;
v___y_5969_ = v___x_5991_;
v___y_5970_ = v___x_5998_;
goto v___jp_5966_;
}
}
v___jp_5999_:
{
uint32_t v___x_6002_; uint32_t v___x_6003_; uint32_t v___x_6004_; uint32_t v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; uint8_t v___x_6008_; 
v___x_6002_ = lean_uint8_to_uint32(v___y_6001_);
v___x_6003_ = 8;
v___x_6004_ = lean_uint32_shift_left(v___x_6002_, v___x_6003_);
v___x_6005_ = lean_uint32_lor(v___y_6000_, v___x_6004_);
v___x_6006_ = lean_unsigned_to_nat(2u);
v___x_6007_ = lean_nat_add(v_pos_5486_, v___x_6006_);
v___x_6008_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_6007_);
if (v___x_6008_ == 0)
{
lean_object* v___x_6009_; lean_object* v___x_6010_; uint8_t v___x_6011_; 
lean_dec(v___x_6007_);
v___x_6009_ = lean_box(v___x_5494_);
v___x_6010_ = l_outOfBounds___redArg(v___x_6009_);
lean_dec(v___x_6009_);
v___x_6011_ = lean_unbox(v___x_6010_);
lean_dec(v___x_6010_);
v___y_5985_ = v___x_6005_;
v___y_5986_ = v___x_6003_;
v___y_5987_ = v___x_6011_;
goto v___jp_5984_;
}
else
{
uint8_t v___x_6012_; 
v___x_6012_ = lean_byte_array_fget(v_b_5485_, v___x_6007_);
lean_dec(v___x_6007_);
v___y_5985_ = v___x_6005_;
v___y_5986_ = v___x_6003_;
v___y_5987_ = v___x_6012_;
goto v___jp_5984_;
}
}
v___jp_6013_:
{
uint32_t v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; uint8_t v___x_6018_; 
v___x_6015_ = lean_uint8_to_uint32(v___y_6014_);
v___x_6016_ = lean_unsigned_to_nat(1u);
v___x_6017_ = lean_nat_add(v_pos_5486_, v___x_6016_);
v___x_6018_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_5485_, v___x_6017_);
if (v___x_6018_ == 0)
{
lean_object* v___x_6019_; lean_object* v___x_6020_; uint8_t v___x_6021_; 
lean_dec(v___x_6017_);
v___x_6019_ = lean_box(v___x_5494_);
v___x_6020_ = l_outOfBounds___redArg(v___x_6019_);
lean_dec(v___x_6019_);
v___x_6021_ = lean_unbox(v___x_6020_);
lean_dec(v___x_6020_);
v___y_6000_ = v___x_6015_;
v___y_6001_ = v___x_6021_;
goto v___jp_5999_;
}
else
{
uint8_t v___x_6022_; 
v___x_6022_ = lean_byte_array_fget(v_b_5485_, v___x_6017_);
lean_dec(v___x_6017_);
v___y_6000_ = v___x_6015_;
v___y_6001_ = v___x_6022_;
goto v___jp_5999_;
}
}
}
else
{
lean_object* v___x_6028_; 
lean_dec(v___x_5492_);
lean_del_object(v___x_5488_);
lean_dec(v_pos_5486_);
lean_dec_ref(v_b_5485_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_6028_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__4));
return v___x_6028_;
}
}
}
v___jp_5405_:
{
lean_object* v___x_5408_; 
v___x_5408_ = lean_nat_add(v_i_5401_, v_step_5404_);
lean_dec(v_i_5401_);
v_b_5400_ = v_a_5406_;
v_i_5401_ = v___x_5408_;
v___y_5402_ = v_snd_5407_;
goto _start;
}
v___jp_5410_:
{
lean_object* v___x_5415_; 
v___x_5415_ = lean_array_fset(v___y_5412_, v___y_5411_, v___y_5414_);
lean_dec(v___y_5411_);
v_a_5406_ = v___x_5415_;
v_snd_5407_ = v___y_5413_;
goto v___jp_5405_;
}
v___jp_5416_:
{
uint8_t v___x_5422_; 
v___x_5422_ = lean_nat_dec_le(v___x_5397_, v___y_5419_);
if (v___x_5422_ == 0)
{
lean_object* v___x_5423_; uint8_t v___x_5424_; 
v___x_5423_ = lean_array_get_size(v_b_5400_);
v___x_5424_ = lean_nat_dec_lt(v___y_5419_, v___x_5423_);
if (v___x_5424_ == 0)
{
lean_dec(v_parent_x3f_5420_);
lean_dec(v___y_5419_);
lean_dec_ref(v___y_5418_);
v_a_5406_ = v_b_5400_;
v_snd_5407_ = v___y_5421_;
goto v___jp_5405_;
}
else
{
lean_object* v___x_5425_; lean_object* v_v_5426_; lean_object* v___x_5427_; lean_object* v_xs_x27_5428_; uint32_t v___x_5429_; uint32_t v___x_5430_; uint32_t v___x_5431_; uint8_t v___x_5432_; 
v___x_5425_ = l_Lean_Lsp_RefInfo_Location_mk(v___y_5418_, v_parent_x3f_5420_);
lean_dec(v_parent_x3f_5420_);
lean_dec_ref(v___y_5418_);
v_v_5426_ = lean_array_fget(v_b_5400_, v___y_5419_);
v___x_5427_ = lean_box(0);
v_xs_x27_5428_ = lean_array_fset(v_b_5400_, v___y_5419_, v___x_5427_);
v___x_5429_ = 1;
v___x_5430_ = lean_uint32_land(v___y_5417_, v___x_5429_);
v___x_5431_ = 0;
v___x_5432_ = lean_uint32_dec_eq(v___x_5430_, v___x_5431_);
if (v___x_5432_ == 0)
{
lean_object* v_usages_5433_; lean_object* v___x_5435_; uint8_t v_isShared_5436_; uint8_t v_isSharedCheck_5441_; 
v_usages_5433_ = lean_ctor_get(v_v_5426_, 1);
v_isSharedCheck_5441_ = !lean_is_exclusive(v_v_5426_);
if (v_isSharedCheck_5441_ == 0)
{
lean_object* v_unused_5442_; 
v_unused_5442_ = lean_ctor_get(v_v_5426_, 0);
lean_dec(v_unused_5442_);
v___x_5435_ = v_v_5426_;
v_isShared_5436_ = v_isSharedCheck_5441_;
goto v_resetjp_5434_;
}
else
{
lean_inc(v_usages_5433_);
lean_dec(v_v_5426_);
v___x_5435_ = lean_box(0);
v_isShared_5436_ = v_isSharedCheck_5441_;
goto v_resetjp_5434_;
}
v_resetjp_5434_:
{
lean_object* v___x_5437_; lean_object* v___x_5439_; 
v___x_5437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5437_, 0, v___x_5425_);
if (v_isShared_5436_ == 0)
{
lean_ctor_set(v___x_5435_, 0, v___x_5437_);
v___x_5439_ = v___x_5435_;
goto v_reusejp_5438_;
}
else
{
lean_object* v_reuseFailAlloc_5440_; 
v_reuseFailAlloc_5440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5440_, 0, v___x_5437_);
lean_ctor_set(v_reuseFailAlloc_5440_, 1, v_usages_5433_);
v___x_5439_ = v_reuseFailAlloc_5440_;
goto v_reusejp_5438_;
}
v_reusejp_5438_:
{
v___y_5411_ = v___y_5419_;
v___y_5412_ = v_xs_x27_5428_;
v___y_5413_ = v___y_5421_;
v___y_5414_ = v___x_5439_;
goto v___jp_5410_;
}
}
}
else
{
lean_object* v_definition_x3f_5443_; lean_object* v_usages_5444_; lean_object* v___x_5446_; uint8_t v_isShared_5447_; uint8_t v_isSharedCheck_5452_; 
v_definition_x3f_5443_ = lean_ctor_get(v_v_5426_, 0);
v_usages_5444_ = lean_ctor_get(v_v_5426_, 1);
v_isSharedCheck_5452_ = !lean_is_exclusive(v_v_5426_);
if (v_isSharedCheck_5452_ == 0)
{
v___x_5446_ = v_v_5426_;
v_isShared_5447_ = v_isSharedCheck_5452_;
goto v_resetjp_5445_;
}
else
{
lean_inc(v_usages_5444_);
lean_inc(v_definition_x3f_5443_);
lean_dec(v_v_5426_);
v___x_5446_ = lean_box(0);
v_isShared_5447_ = v_isSharedCheck_5452_;
goto v_resetjp_5445_;
}
v_resetjp_5445_:
{
lean_object* v___x_5448_; lean_object* v___x_5450_; 
v___x_5448_ = lean_array_push(v_usages_5444_, v___x_5425_);
if (v_isShared_5447_ == 0)
{
lean_ctor_set(v___x_5446_, 1, v___x_5448_);
v___x_5450_ = v___x_5446_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5451_; 
v_reuseFailAlloc_5451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5451_, 0, v_definition_x3f_5443_);
lean_ctor_set(v_reuseFailAlloc_5451_, 1, v___x_5448_);
v___x_5450_ = v_reuseFailAlloc_5451_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
v___y_5411_ = v___y_5419_;
v___y_5412_ = v_xs_x27_5428_;
v___y_5413_ = v___y_5421_;
v___y_5414_ = v___x_5450_;
goto v___jp_5410_;
}
}
}
}
}
else
{
lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; 
lean_dec_ref(v___y_5421_);
lean_dec(v_parent_x3f_5420_);
lean_dec_ref(v___y_5418_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5453_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__0));
v___x_5454_ = l_Nat_reprFast(v___y_5419_);
lean_dec(v___y_5419_);
v___x_5455_ = lean_string_append(v___x_5453_, v___x_5454_);
lean_dec_ref(v___x_5454_);
v___x_5456_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_5456_, 0, v___x_5455_);
v___x_5457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5457_, 0, v___x_5456_);
return v___x_5457_;
}
}
v___jp_5458_:
{
uint32_t v___x_5466_; uint32_t v___x_5467_; uint32_t v___x_5468_; uint32_t v___x_5469_; uint8_t v___x_5470_; 
v___x_5466_ = lean_uint8_to_uint32(v___y_5465_);
v___x_5467_ = lean_uint32_shift_left(v___x_5466_, v___y_5460_);
v___x_5468_ = lean_uint32_lor(v___y_5459_, v___x_5467_);
v___x_5469_ = 4294967295;
v___x_5470_ = lean_uint32_dec_eq(v___x_5468_, v___x_5469_);
if (v___x_5470_ == 0)
{
lean_object* v___x_5471_; lean_object* v___x_5472_; uint8_t v___x_5473_; 
v___x_5471_ = lean_uint32_to_nat(v___x_5468_);
v___x_5472_ = lean_array_get_size(v_fst_5398_);
v___x_5473_ = lean_nat_dec_lt(v___x_5471_, v___x_5472_);
if (v___x_5473_ == 0)
{
lean_object* v___x_5474_; lean_object* v___x_5475_; lean_object* v___x_5476_; lean_object* v___x_5477_; lean_object* v___x_5478_; 
lean_dec_ref(v___y_5464_);
lean_dec(v___y_5463_);
lean_dec_ref(v___y_5461_);
lean_dec(v_i_5401_);
lean_dec_ref(v_b_5400_);
v___x_5474_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___closed__1));
v___x_5475_ = l_Nat_reprFast(v___x_5471_);
lean_dec(v___x_5471_);
v___x_5476_ = lean_string_append(v___x_5474_, v___x_5475_);
lean_dec_ref(v___x_5475_);
v___x_5477_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_5477_, 0, v___x_5476_);
v___x_5478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5478_, 0, v___x_5477_);
return v___x_5478_;
}
else
{
lean_object* v___x_5479_; lean_object* v___x_5480_; 
v___x_5479_ = lean_array_fget_borrowed(v_fst_5398_, v___x_5471_);
lean_dec(v___x_5471_);
lean_inc(v___x_5479_);
v___x_5480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5480_, 0, v___x_5479_);
v___y_5417_ = v___y_5462_;
v___y_5418_ = v___y_5461_;
v___y_5419_ = v___y_5463_;
v_parent_x3f_5420_ = v___x_5480_;
v___y_5421_ = v___y_5464_;
goto v___jp_5416_;
}
}
else
{
lean_object* v___x_5481_; 
v___x_5481_ = lean_box(0);
v___y_5417_ = v___y_5462_;
v___y_5418_ = v___y_5461_;
v___y_5419_ = v___y_5463_;
v_parent_x3f_5420_ = v___x_5481_;
v___y_5421_ = v___y_5464_;
goto v___jp_5416_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg___boxed(lean_object* v___x_6030_, lean_object* v_fst_6031_, lean_object* v_range_6032_, lean_object* v_b_6033_, lean_object* v_i_6034_, lean_object* v___y_6035_){
_start:
{
lean_object* v_res_6036_; 
v_res_6036_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v___x_6030_, v_fst_6031_, v_range_6032_, v_b_6033_, v_i_6034_, v___y_6035_);
lean_dec_ref(v_range_6032_);
lean_dec_ref(v_fst_6031_);
lean_dec(v___x_6030_);
return v_res_6036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(lean_object* v_range_6047_, lean_object* v_b_6048_, lean_object* v_i_6049_, lean_object* v___y_6050_){
_start:
{
lean_object* v_stop_6051_; lean_object* v_step_6052_; uint8_t v___x_6053_; 
v_stop_6051_ = lean_ctor_get(v_range_6047_, 1);
v_step_6052_ = lean_ctor_get(v_range_6047_, 2);
v___x_6053_ = lean_nat_dec_lt(v_i_6049_, v_stop_6051_);
if (v___x_6053_ == 0)
{
lean_object* v___x_6054_; lean_object* v___x_6055_; 
lean_dec(v_i_6049_);
v___x_6054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6054_, 0, v_b_6048_);
lean_ctor_set(v___x_6054_, 1, v___y_6050_);
v___x_6055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6054_);
return v___x_6055_;
}
else
{
lean_object* v_b_6056_; lean_object* v_pos_6057_; lean_object* v___x_6059_; uint8_t v_isShared_6060_; uint8_t v_isSharedCheck_6131_; 
v_b_6056_ = lean_ctor_get(v___y_6050_, 0);
v_pos_6057_ = lean_ctor_get(v___y_6050_, 1);
v_isSharedCheck_6131_ = !lean_is_exclusive(v___y_6050_);
if (v_isSharedCheck_6131_ == 0)
{
v___x_6059_ = v___y_6050_;
v_isShared_6060_ = v_isSharedCheck_6131_;
goto v_resetjp_6058_;
}
else
{
lean_inc(v_pos_6057_);
lean_inc(v_b_6056_);
lean_dec(v___y_6050_);
v___x_6059_ = lean_box(0);
v_isShared_6060_ = v_isSharedCheck_6131_;
goto v_resetjp_6058_;
}
v_resetjp_6058_:
{
lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; uint32_t v___y_6065_; uint8_t v___y_6066_; uint8_t v___x_6085_; 
v___x_6061_ = lean_unsigned_to_nat(4u);
v___x_6062_ = lean_byte_array_size(v_b_6056_);
v___x_6063_ = lean_nat_add(v_pos_6057_, v___x_6061_);
v___x_6085_ = lean_nat_dec_lt(v___x_6062_, v___x_6063_);
if (v___x_6085_ == 0)
{
uint8_t v___x_6086_; uint32_t v___y_6088_; uint8_t v___y_6089_; uint32_t v___y_6102_; uint8_t v___y_6103_; uint8_t v___y_6116_; uint8_t v___x_6125_; 
v___x_6086_ = 0;
v___x_6125_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6056_, v_pos_6057_);
if (v___x_6125_ == 0)
{
lean_object* v___x_6126_; lean_object* v___x_6127_; uint8_t v___x_6128_; 
v___x_6126_ = lean_box(v___x_6086_);
v___x_6127_ = l_outOfBounds___redArg(v___x_6126_);
lean_dec(v___x_6126_);
v___x_6128_ = lean_unbox(v___x_6127_);
lean_dec(v___x_6127_);
v___y_6116_ = v___x_6128_;
goto v___jp_6115_;
}
else
{
uint8_t v___x_6129_; 
v___x_6129_ = lean_byte_array_fget(v_b_6056_, v_pos_6057_);
v___y_6116_ = v___x_6129_;
goto v___jp_6115_;
}
v___jp_6087_:
{
uint32_t v___x_6090_; uint32_t v___x_6091_; uint32_t v___x_6092_; uint32_t v___x_6093_; lean_object* v___x_6094_; lean_object* v___x_6095_; uint8_t v___x_6096_; 
v___x_6090_ = lean_uint8_to_uint32(v___y_6089_);
v___x_6091_ = 16;
v___x_6092_ = lean_uint32_shift_left(v___x_6090_, v___x_6091_);
v___x_6093_ = lean_uint32_lor(v___y_6088_, v___x_6092_);
v___x_6094_ = lean_unsigned_to_nat(3u);
v___x_6095_ = lean_nat_add(v_pos_6057_, v___x_6094_);
lean_dec(v_pos_6057_);
v___x_6096_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6056_, v___x_6095_);
if (v___x_6096_ == 0)
{
lean_object* v___x_6097_; lean_object* v___x_6098_; uint8_t v___x_6099_; 
lean_dec(v___x_6095_);
v___x_6097_ = lean_box(v___x_6086_);
v___x_6098_ = l_outOfBounds___redArg(v___x_6097_);
lean_dec(v___x_6097_);
v___x_6099_ = lean_unbox(v___x_6098_);
lean_dec(v___x_6098_);
v___y_6065_ = v___x_6093_;
v___y_6066_ = v___x_6099_;
goto v___jp_6064_;
}
else
{
uint8_t v___x_6100_; 
v___x_6100_ = lean_byte_array_fget(v_b_6056_, v___x_6095_);
lean_dec(v___x_6095_);
v___y_6065_ = v___x_6093_;
v___y_6066_ = v___x_6100_;
goto v___jp_6064_;
}
}
v___jp_6101_:
{
uint32_t v___x_6104_; uint32_t v___x_6105_; uint32_t v___x_6106_; uint32_t v___x_6107_; lean_object* v___x_6108_; lean_object* v___x_6109_; uint8_t v___x_6110_; 
v___x_6104_ = lean_uint8_to_uint32(v___y_6103_);
v___x_6105_ = 8;
v___x_6106_ = lean_uint32_shift_left(v___x_6104_, v___x_6105_);
v___x_6107_ = lean_uint32_lor(v___y_6102_, v___x_6106_);
v___x_6108_ = lean_unsigned_to_nat(2u);
v___x_6109_ = lean_nat_add(v_pos_6057_, v___x_6108_);
v___x_6110_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6056_, v___x_6109_);
if (v___x_6110_ == 0)
{
lean_object* v___x_6111_; lean_object* v___x_6112_; uint8_t v___x_6113_; 
lean_dec(v___x_6109_);
v___x_6111_ = lean_box(v___x_6086_);
v___x_6112_ = l_outOfBounds___redArg(v___x_6111_);
lean_dec(v___x_6111_);
v___x_6113_ = lean_unbox(v___x_6112_);
lean_dec(v___x_6112_);
v___y_6088_ = v___x_6107_;
v___y_6089_ = v___x_6113_;
goto v___jp_6087_;
}
else
{
uint8_t v___x_6114_; 
v___x_6114_ = lean_byte_array_fget(v_b_6056_, v___x_6109_);
lean_dec(v___x_6109_);
v___y_6088_ = v___x_6107_;
v___y_6089_ = v___x_6114_;
goto v___jp_6087_;
}
}
v___jp_6115_:
{
uint32_t v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; uint8_t v___x_6120_; 
v___x_6117_ = lean_uint8_to_uint32(v___y_6116_);
v___x_6118_ = lean_unsigned_to_nat(1u);
v___x_6119_ = lean_nat_add(v_pos_6057_, v___x_6118_);
v___x_6120_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6056_, v___x_6119_);
if (v___x_6120_ == 0)
{
lean_object* v___x_6121_; lean_object* v___x_6122_; uint8_t v___x_6123_; 
lean_dec(v___x_6119_);
v___x_6121_ = lean_box(v___x_6086_);
v___x_6122_ = l_outOfBounds___redArg(v___x_6121_);
lean_dec(v___x_6121_);
v___x_6123_ = lean_unbox(v___x_6122_);
lean_dec(v___x_6122_);
v___y_6102_ = v___x_6117_;
v___y_6103_ = v___x_6123_;
goto v___jp_6101_;
}
else
{
uint8_t v___x_6124_; 
v___x_6124_ = lean_byte_array_fget(v_b_6056_, v___x_6119_);
lean_dec(v___x_6119_);
v___y_6102_ = v___x_6117_;
v___y_6103_ = v___x_6124_;
goto v___jp_6101_;
}
}
}
else
{
lean_object* v___x_6130_; 
lean_dec(v___x_6063_);
lean_del_object(v___x_6059_);
lean_dec(v_pos_6057_);
lean_dec_ref(v_b_6056_);
lean_dec(v_i_6049_);
lean_dec_ref(v_b_6048_);
v___x_6130_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__5));
return v___x_6130_;
}
v___jp_6064_:
{
uint32_t v___x_6067_; uint32_t v___x_6068_; uint32_t v___x_6069_; uint32_t v___x_6070_; lean_object* v___x_6071_; lean_object* v___x_6072_; uint8_t v___x_6073_; 
v___x_6067_ = lean_uint8_to_uint32(v___y_6066_);
v___x_6068_ = 24;
v___x_6069_ = lean_uint32_shift_left(v___x_6067_, v___x_6068_);
v___x_6070_ = lean_uint32_lor(v___y_6065_, v___x_6069_);
v___x_6071_ = lean_uint32_to_nat(v___x_6070_);
v___x_6072_ = lean_nat_add(v___x_6063_, v___x_6071_);
lean_dec(v___x_6071_);
v___x_6073_ = lean_nat_dec_lt(v___x_6062_, v___x_6072_);
if (v___x_6073_ == 0)
{
lean_object* v___x_6074_; uint8_t v___x_6075_; 
v___x_6074_ = l_ByteArray_extract(v_b_6056_, v___x_6063_, v___x_6072_);
lean_dec(v___x_6063_);
v___x_6075_ = lean_string_validate_utf8(v___x_6074_);
if (v___x_6075_ == 0)
{
lean_object* v___x_6076_; 
lean_dec_ref(v___x_6074_);
lean_dec(v___x_6072_);
lean_del_object(v___x_6059_);
lean_dec_ref(v_b_6056_);
lean_dec(v_i_6049_);
lean_dec_ref(v_b_6048_);
v___x_6076_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__2));
return v___x_6076_;
}
else
{
lean_object* v___x_6077_; lean_object* v___x_6079_; 
v___x_6077_ = lean_string_from_utf8_unchecked(v___x_6074_);
if (v_isShared_6060_ == 0)
{
lean_ctor_set(v___x_6059_, 1, v___x_6072_);
v___x_6079_ = v___x_6059_;
goto v_reusejp_6078_;
}
else
{
lean_object* v_reuseFailAlloc_6083_; 
v_reuseFailAlloc_6083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6083_, 0, v_b_6056_);
lean_ctor_set(v_reuseFailAlloc_6083_, 1, v___x_6072_);
v___x_6079_ = v_reuseFailAlloc_6083_;
goto v_reusejp_6078_;
}
v_reusejp_6078_:
{
lean_object* v___x_6080_; lean_object* v___x_6081_; 
v___x_6080_ = lean_array_push(v_b_6048_, v___x_6077_);
v___x_6081_ = lean_nat_add(v_i_6049_, v_step_6052_);
lean_dec(v_i_6049_);
v_b_6048_ = v___x_6080_;
v_i_6049_ = v___x_6081_;
v___y_6050_ = v___x_6079_;
goto _start;
}
}
}
else
{
lean_object* v___x_6084_; 
lean_dec(v___x_6072_);
lean_dec(v___x_6063_);
lean_del_object(v___x_6059_);
lean_dec_ref(v_b_6056_);
lean_dec(v_i_6049_);
lean_dec_ref(v_b_6048_);
v___x_6084_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___closed__5));
return v___x_6084_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg___boxed(lean_object* v_range_6132_, lean_object* v_b_6133_, lean_object* v_i_6134_, lean_object* v___y_6135_){
_start:
{
lean_object* v_res_6136_; 
v_res_6136_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v_range_6132_, v_b_6133_, v_i_6134_, v___y_6135_);
lean_dec_ref(v_range_6132_);
return v_res_6136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(lean_object* v_fst_6143_, lean_object* v_range_6144_, lean_object* v_b_6145_, lean_object* v_i_6146_, lean_object* v___y_6147_){
_start:
{
lean_object* v_stop_6148_; lean_object* v_step_6149_; lean_object* v___y_6151_; lean_object* v___y_6152_; uint8_t v___y_6153_; uint8_t v___y_6154_; uint8_t v___y_6155_; uint8_t v___y_6161_; lean_object* v___y_6162_; lean_object* v___y_6163_; uint8_t v___y_6164_; uint32_t v___y_6165_; uint32_t v___y_6166_; uint8_t v___y_6167_; uint8_t v___y_6168_; uint8_t v___y_6173_; lean_object* v___y_6174_; lean_object* v___y_6175_; uint32_t v___y_6176_; uint32_t v___y_6177_; uint8_t v___y_6178_; uint8_t v___y_6179_; uint8_t v___y_6184_; uint32_t v___y_6185_; lean_object* v___y_6186_; lean_object* v___y_6187_; uint8_t v___y_6188_; uint32_t v___y_6189_; uint8_t v___y_6190_; uint8_t v___x_6198_; 
v_stop_6148_ = lean_ctor_get(v_range_6144_, 1);
v_step_6149_ = lean_ctor_get(v_range_6144_, 2);
v___x_6198_ = lean_nat_dec_lt(v_i_6146_, v_stop_6148_);
if (v___x_6198_ == 0)
{
lean_object* v___x_6199_; lean_object* v___x_6200_; 
lean_dec(v_i_6146_);
v___x_6199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6199_, 0, v_b_6145_);
lean_ctor_set(v___x_6199_, 1, v___y_6147_);
v___x_6200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6200_, 0, v___x_6199_);
return v___x_6200_;
}
else
{
lean_object* v_b_6201_; lean_object* v_pos_6202_; lean_object* v___x_6204_; uint8_t v_isShared_6205_; uint8_t v_isSharedCheck_6341_; 
v_b_6201_ = lean_ctor_get(v___y_6147_, 0);
v_pos_6202_ = lean_ctor_get(v___y_6147_, 1);
v_isSharedCheck_6341_ = !lean_is_exclusive(v___y_6147_);
if (v_isSharedCheck_6341_ == 0)
{
v___x_6204_ = v___y_6147_;
v_isShared_6205_ = v_isSharedCheck_6341_;
goto v_resetjp_6203_;
}
else
{
lean_inc(v_pos_6202_);
lean_inc(v_b_6201_);
lean_dec(v___y_6147_);
v___x_6204_ = lean_box(0);
v_isShared_6205_ = v_isSharedCheck_6341_;
goto v_resetjp_6203_;
}
v_resetjp_6203_:
{
lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; uint8_t v___x_6209_; 
v___x_6206_ = lean_unsigned_to_nat(4u);
v___x_6207_ = lean_byte_array_size(v_b_6201_);
v___x_6208_ = lean_nat_add(v_pos_6202_, v___x_6206_);
v___x_6209_ = lean_nat_dec_lt(v___x_6207_, v___x_6208_);
if (v___x_6209_ == 0)
{
uint8_t v___x_6210_; uint8_t v___y_6212_; uint32_t v___y_6213_; lean_object* v___y_6214_; lean_object* v___y_6215_; uint32_t v___y_6216_; uint32_t v___y_6217_; uint8_t v___y_6218_; uint8_t v___y_6219_; uint8_t v___y_6231_; uint32_t v___y_6232_; lean_object* v___y_6233_; lean_object* v___y_6234_; uint32_t v___y_6235_; uint8_t v___y_6236_; uint32_t v___y_6237_; uint32_t v___y_6238_; uint8_t v___y_6239_; uint8_t v___y_6251_; uint32_t v___y_6252_; lean_object* v___y_6253_; lean_object* v___y_6254_; uint32_t v___y_6255_; uint8_t v___y_6256_; uint32_t v___y_6257_; uint8_t v___y_6258_; uint32_t v___y_6268_; uint32_t v___y_6269_; uint32_t v___y_6270_; uint8_t v___y_6271_; uint32_t v___y_6297_; uint32_t v___y_6298_; uint8_t v___y_6299_; uint32_t v___y_6312_; uint8_t v___y_6313_; uint8_t v___y_6326_; uint8_t v___x_6335_; 
v___x_6210_ = 0;
v___x_6335_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v_pos_6202_);
if (v___x_6335_ == 0)
{
lean_object* v___x_6336_; lean_object* v___x_6337_; uint8_t v___x_6338_; 
v___x_6336_ = lean_box(v___x_6210_);
v___x_6337_ = l_outOfBounds___redArg(v___x_6336_);
lean_dec(v___x_6336_);
v___x_6338_ = lean_unbox(v___x_6337_);
lean_dec(v___x_6337_);
v___y_6326_ = v___x_6338_;
goto v___jp_6325_;
}
else
{
uint8_t v___x_6339_; 
v___x_6339_ = lean_byte_array_fget(v_b_6201_, v_pos_6202_);
v___y_6326_ = v___x_6339_;
goto v___jp_6325_;
}
v___jp_6211_:
{
uint32_t v___x_6220_; uint32_t v___x_6221_; uint32_t v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; uint8_t v___x_6225_; 
v___x_6220_ = lean_uint8_to_uint32(v___y_6219_);
v___x_6221_ = lean_uint32_shift_left(v___x_6220_, v___y_6217_);
v___x_6222_ = lean_uint32_lor(v___y_6216_, v___x_6221_);
v___x_6223_ = lean_unsigned_to_nat(3u);
v___x_6224_ = lean_nat_add(v___x_6208_, v___x_6223_);
lean_dec(v___x_6208_);
v___x_6225_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6224_);
if (v___x_6225_ == 0)
{
lean_object* v___x_6226_; lean_object* v___x_6227_; uint8_t v___x_6228_; 
lean_dec(v___x_6224_);
lean_dec_ref(v_b_6201_);
v___x_6226_ = lean_box(v___x_6210_);
v___x_6227_ = l_outOfBounds___redArg(v___x_6226_);
lean_dec(v___x_6226_);
v___x_6228_ = lean_unbox(v___x_6227_);
lean_dec(v___x_6227_);
v___y_6184_ = v___y_6212_;
v___y_6185_ = v___y_6213_;
v___y_6186_ = v___y_6214_;
v___y_6187_ = v___y_6215_;
v___y_6188_ = v___y_6218_;
v___y_6189_ = v___x_6222_;
v___y_6190_ = v___x_6228_;
goto v___jp_6183_;
}
else
{
uint8_t v___x_6229_; 
v___x_6229_ = lean_byte_array_fget(v_b_6201_, v___x_6224_);
lean_dec(v___x_6224_);
lean_dec_ref(v_b_6201_);
v___y_6184_ = v___y_6212_;
v___y_6185_ = v___y_6213_;
v___y_6186_ = v___y_6214_;
v___y_6187_ = v___y_6215_;
v___y_6188_ = v___y_6218_;
v___y_6189_ = v___x_6222_;
v___y_6190_ = v___x_6229_;
goto v___jp_6183_;
}
}
v___jp_6230_:
{
uint32_t v___x_6240_; uint32_t v___x_6241_; uint32_t v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; uint8_t v___x_6245_; 
v___x_6240_ = lean_uint8_to_uint32(v___y_6239_);
v___x_6241_ = lean_uint32_shift_left(v___x_6240_, v___y_6238_);
v___x_6242_ = lean_uint32_lor(v___y_6237_, v___x_6241_);
v___x_6243_ = lean_unsigned_to_nat(2u);
v___x_6244_ = lean_nat_add(v___x_6208_, v___x_6243_);
v___x_6245_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6244_);
if (v___x_6245_ == 0)
{
lean_object* v___x_6246_; lean_object* v___x_6247_; uint8_t v___x_6248_; 
lean_dec(v___x_6244_);
v___x_6246_ = lean_box(v___x_6210_);
v___x_6247_ = l_outOfBounds___redArg(v___x_6246_);
lean_dec(v___x_6246_);
v___x_6248_ = lean_unbox(v___x_6247_);
lean_dec(v___x_6247_);
v___y_6212_ = v___y_6231_;
v___y_6213_ = v___y_6232_;
v___y_6214_ = v___y_6233_;
v___y_6215_ = v___y_6234_;
v___y_6216_ = v___x_6242_;
v___y_6217_ = v___y_6235_;
v___y_6218_ = v___y_6236_;
v___y_6219_ = v___x_6248_;
goto v___jp_6211_;
}
else
{
uint8_t v___x_6249_; 
v___x_6249_ = lean_byte_array_fget(v_b_6201_, v___x_6244_);
lean_dec(v___x_6244_);
v___y_6212_ = v___y_6231_;
v___y_6213_ = v___y_6232_;
v___y_6214_ = v___y_6233_;
v___y_6215_ = v___y_6234_;
v___y_6216_ = v___x_6242_;
v___y_6217_ = v___y_6235_;
v___y_6218_ = v___y_6236_;
v___y_6219_ = v___x_6249_;
goto v___jp_6211_;
}
}
v___jp_6250_:
{
uint32_t v___x_6259_; lean_object* v___x_6260_; lean_object* v___x_6261_; uint8_t v___x_6262_; 
v___x_6259_ = lean_uint8_to_uint32(v___y_6258_);
v___x_6260_ = lean_unsigned_to_nat(1u);
v___x_6261_ = lean_nat_add(v___x_6208_, v___x_6260_);
v___x_6262_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6261_);
if (v___x_6262_ == 0)
{
lean_object* v___x_6263_; lean_object* v___x_6264_; uint8_t v___x_6265_; 
lean_dec(v___x_6261_);
v___x_6263_ = lean_box(v___x_6210_);
v___x_6264_ = l_outOfBounds___redArg(v___x_6263_);
lean_dec(v___x_6263_);
v___x_6265_ = lean_unbox(v___x_6264_);
lean_dec(v___x_6264_);
v___y_6231_ = v___y_6251_;
v___y_6232_ = v___y_6252_;
v___y_6233_ = v___y_6253_;
v___y_6234_ = v___y_6254_;
v___y_6235_ = v___y_6255_;
v___y_6236_ = v___y_6256_;
v___y_6237_ = v___x_6259_;
v___y_6238_ = v___y_6257_;
v___y_6239_ = v___x_6265_;
goto v___jp_6230_;
}
else
{
uint8_t v___x_6266_; 
v___x_6266_ = lean_byte_array_fget(v_b_6201_, v___x_6261_);
lean_dec(v___x_6261_);
v___y_6231_ = v___y_6251_;
v___y_6232_ = v___y_6252_;
v___y_6233_ = v___y_6253_;
v___y_6234_ = v___y_6254_;
v___y_6235_ = v___y_6255_;
v___y_6236_ = v___y_6256_;
v___y_6237_ = v___x_6259_;
v___y_6238_ = v___y_6257_;
v___y_6239_ = v___x_6266_;
goto v___jp_6230_;
}
}
v___jp_6267_:
{
uint32_t v___x_6272_; uint32_t v___x_6273_; uint32_t v___x_6274_; uint32_t v___x_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; uint8_t v___x_6278_; 
v___x_6272_ = lean_uint8_to_uint32(v___y_6271_);
v___x_6273_ = 24;
v___x_6274_ = lean_uint32_shift_left(v___x_6272_, v___x_6273_);
v___x_6275_ = lean_uint32_lor(v___y_6268_, v___x_6274_);
v___x_6276_ = lean_uint32_to_nat(v___x_6275_);
v___x_6277_ = lean_array_get_size(v_fst_6143_);
v___x_6278_ = lean_nat_dec_lt(v___x_6276_, v___x_6277_);
if (v___x_6278_ == 0)
{
lean_object* v___x_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; 
lean_dec(v___x_6208_);
lean_del_object(v___x_6204_);
lean_dec_ref(v_b_6201_);
lean_dec(v_i_6146_);
lean_dec_ref(v_b_6145_);
v___x_6279_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__0));
v___x_6280_ = l_Nat_reprFast(v___x_6276_);
lean_dec(v___x_6276_);
v___x_6281_ = lean_string_append(v___x_6279_, v___x_6280_);
lean_dec_ref(v___x_6280_);
v___x_6282_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_6282_, 0, v___x_6281_);
v___x_6283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6283_, 0, v___x_6282_);
return v___x_6283_;
}
else
{
lean_object* v___x_6284_; uint8_t v___x_6285_; 
v___x_6284_ = lean_nat_add(v___x_6208_, v___x_6206_);
v___x_6285_ = lean_nat_dec_lt(v___x_6207_, v___x_6284_);
if (v___x_6285_ == 0)
{
lean_object* v___x_6286_; lean_object* v___x_6288_; 
v___x_6286_ = lean_array_fget_borrowed(v_fst_6143_, v___x_6276_);
lean_dec(v___x_6276_);
lean_inc_ref(v_b_6201_);
if (v_isShared_6205_ == 0)
{
lean_ctor_set(v___x_6204_, 1, v___x_6284_);
v___x_6288_ = v___x_6204_;
goto v_reusejp_6287_;
}
else
{
lean_object* v_reuseFailAlloc_6294_; 
v_reuseFailAlloc_6294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6294_, 0, v_b_6201_);
lean_ctor_set(v_reuseFailAlloc_6294_, 1, v___x_6284_);
v___x_6288_ = v_reuseFailAlloc_6294_;
goto v_reusejp_6287_;
}
v_reusejp_6287_:
{
uint8_t v___x_6289_; 
v___x_6289_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6208_);
if (v___x_6289_ == 0)
{
lean_object* v___x_6290_; lean_object* v___x_6291_; uint8_t v___x_6292_; 
v___x_6290_ = lean_box(v___x_6210_);
v___x_6291_ = l_outOfBounds___redArg(v___x_6290_);
lean_dec(v___x_6290_);
v___x_6292_ = lean_unbox(v___x_6291_);
lean_dec(v___x_6291_);
lean_inc(v___x_6286_);
v___y_6251_ = v___x_6285_;
v___y_6252_ = v___x_6273_;
v___y_6253_ = v___x_6288_;
v___y_6254_ = v___x_6286_;
v___y_6255_ = v___y_6269_;
v___y_6256_ = v___x_6278_;
v___y_6257_ = v___y_6270_;
v___y_6258_ = v___x_6292_;
goto v___jp_6250_;
}
else
{
uint8_t v___x_6293_; 
v___x_6293_ = lean_byte_array_fget(v_b_6201_, v___x_6208_);
lean_inc(v___x_6286_);
v___y_6251_ = v___x_6285_;
v___y_6252_ = v___x_6273_;
v___y_6253_ = v___x_6288_;
v___y_6254_ = v___x_6286_;
v___y_6255_ = v___y_6269_;
v___y_6256_ = v___x_6278_;
v___y_6257_ = v___y_6270_;
v___y_6258_ = v___x_6293_;
goto v___jp_6250_;
}
}
}
else
{
lean_object* v___x_6295_; 
lean_dec(v___x_6284_);
lean_dec(v___x_6276_);
lean_dec(v___x_6208_);
lean_del_object(v___x_6204_);
lean_dec_ref(v_b_6201_);
lean_dec(v_i_6146_);
lean_dec_ref(v_b_6145_);
v___x_6295_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__3));
return v___x_6295_;
}
}
}
v___jp_6296_:
{
uint32_t v___x_6300_; uint32_t v___x_6301_; uint32_t v___x_6302_; uint32_t v___x_6303_; lean_object* v___x_6304_; lean_object* v___x_6305_; uint8_t v___x_6306_; 
v___x_6300_ = lean_uint8_to_uint32(v___y_6299_);
v___x_6301_ = 16;
v___x_6302_ = lean_uint32_shift_left(v___x_6300_, v___x_6301_);
v___x_6303_ = lean_uint32_lor(v___y_6297_, v___x_6302_);
v___x_6304_ = lean_unsigned_to_nat(3u);
v___x_6305_ = lean_nat_add(v_pos_6202_, v___x_6304_);
lean_dec(v_pos_6202_);
v___x_6306_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6305_);
if (v___x_6306_ == 0)
{
lean_object* v___x_6307_; lean_object* v___x_6308_; uint8_t v___x_6309_; 
lean_dec(v___x_6305_);
v___x_6307_ = lean_box(v___x_6210_);
v___x_6308_ = l_outOfBounds___redArg(v___x_6307_);
lean_dec(v___x_6307_);
v___x_6309_ = lean_unbox(v___x_6308_);
lean_dec(v___x_6308_);
v___y_6268_ = v___x_6303_;
v___y_6269_ = v___x_6301_;
v___y_6270_ = v___y_6298_;
v___y_6271_ = v___x_6309_;
goto v___jp_6267_;
}
else
{
uint8_t v___x_6310_; 
v___x_6310_ = lean_byte_array_fget(v_b_6201_, v___x_6305_);
lean_dec(v___x_6305_);
v___y_6268_ = v___x_6303_;
v___y_6269_ = v___x_6301_;
v___y_6270_ = v___y_6298_;
v___y_6271_ = v___x_6310_;
goto v___jp_6267_;
}
}
v___jp_6311_:
{
uint32_t v___x_6314_; uint32_t v___x_6315_; uint32_t v___x_6316_; uint32_t v___x_6317_; lean_object* v___x_6318_; lean_object* v___x_6319_; uint8_t v___x_6320_; 
v___x_6314_ = lean_uint8_to_uint32(v___y_6313_);
v___x_6315_ = 8;
v___x_6316_ = lean_uint32_shift_left(v___x_6314_, v___x_6315_);
v___x_6317_ = lean_uint32_lor(v___y_6312_, v___x_6316_);
v___x_6318_ = lean_unsigned_to_nat(2u);
v___x_6319_ = lean_nat_add(v_pos_6202_, v___x_6318_);
v___x_6320_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6319_);
if (v___x_6320_ == 0)
{
lean_object* v___x_6321_; lean_object* v___x_6322_; uint8_t v___x_6323_; 
lean_dec(v___x_6319_);
v___x_6321_ = lean_box(v___x_6210_);
v___x_6322_ = l_outOfBounds___redArg(v___x_6321_);
lean_dec(v___x_6321_);
v___x_6323_ = lean_unbox(v___x_6322_);
lean_dec(v___x_6322_);
v___y_6297_ = v___x_6317_;
v___y_6298_ = v___x_6315_;
v___y_6299_ = v___x_6323_;
goto v___jp_6296_;
}
else
{
uint8_t v___x_6324_; 
v___x_6324_ = lean_byte_array_fget(v_b_6201_, v___x_6319_);
lean_dec(v___x_6319_);
v___y_6297_ = v___x_6317_;
v___y_6298_ = v___x_6315_;
v___y_6299_ = v___x_6324_;
goto v___jp_6296_;
}
}
v___jp_6325_:
{
uint32_t v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; uint8_t v___x_6330_; 
v___x_6327_ = lean_uint8_to_uint32(v___y_6326_);
v___x_6328_ = lean_unsigned_to_nat(1u);
v___x_6329_ = lean_nat_add(v_pos_6202_, v___x_6328_);
v___x_6330_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6201_, v___x_6329_);
if (v___x_6330_ == 0)
{
lean_object* v___x_6331_; lean_object* v___x_6332_; uint8_t v___x_6333_; 
lean_dec(v___x_6329_);
v___x_6331_ = lean_box(v___x_6210_);
v___x_6332_ = l_outOfBounds___redArg(v___x_6331_);
lean_dec(v___x_6331_);
v___x_6333_ = lean_unbox(v___x_6332_);
lean_dec(v___x_6332_);
v___y_6312_ = v___x_6327_;
v___y_6313_ = v___x_6333_;
goto v___jp_6311_;
}
else
{
uint8_t v___x_6334_; 
v___x_6334_ = lean_byte_array_fget(v_b_6201_, v___x_6329_);
lean_dec(v___x_6329_);
v___y_6312_ = v___x_6327_;
v___y_6313_ = v___x_6334_;
goto v___jp_6311_;
}
}
}
else
{
lean_object* v___x_6340_; 
lean_dec(v___x_6208_);
lean_del_object(v___x_6204_);
lean_dec(v_pos_6202_);
lean_dec_ref(v_b_6201_);
lean_dec(v_i_6146_);
lean_dec_ref(v_b_6145_);
v___x_6340_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___closed__3));
return v___x_6340_;
}
}
}
v___jp_6150_:
{
lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; 
v___x_6156_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_6156_, 0, v___y_6152_);
lean_ctor_set_uint8(v___x_6156_, sizeof(void*)*1, v___y_6153_);
lean_ctor_set_uint8(v___x_6156_, sizeof(void*)*1 + 1, v___y_6154_);
lean_ctor_set_uint8(v___x_6156_, sizeof(void*)*1 + 2, v___y_6155_);
v___x_6157_ = lean_array_push(v_b_6145_, v___x_6156_);
v___x_6158_ = lean_nat_add(v_i_6146_, v_step_6149_);
lean_dec(v_i_6146_);
v_b_6145_ = v___x_6157_;
v_i_6146_ = v___x_6158_;
v___y_6147_ = v___y_6151_;
goto _start;
}
v___jp_6160_:
{
uint32_t v___x_6169_; uint32_t v___x_6170_; uint8_t v___x_6171_; 
v___x_6169_ = 4;
v___x_6170_ = lean_uint32_land(v___y_6165_, v___x_6169_);
v___x_6171_ = lean_uint32_dec_eq(v___x_6170_, v___y_6166_);
if (v___x_6171_ == 0)
{
v___y_6151_ = v___y_6162_;
v___y_6152_ = v___y_6163_;
v___y_6153_ = v___y_6164_;
v___y_6154_ = v___y_6168_;
v___y_6155_ = v___y_6167_;
goto v___jp_6150_;
}
else
{
v___y_6151_ = v___y_6162_;
v___y_6152_ = v___y_6163_;
v___y_6153_ = v___y_6164_;
v___y_6154_ = v___y_6168_;
v___y_6155_ = v___y_6161_;
goto v___jp_6150_;
}
}
v___jp_6172_:
{
uint32_t v___x_6180_; uint32_t v___x_6181_; uint8_t v___x_6182_; 
v___x_6180_ = 2;
v___x_6181_ = lean_uint32_land(v___y_6176_, v___x_6180_);
v___x_6182_ = lean_uint32_dec_eq(v___x_6181_, v___y_6177_);
if (v___x_6182_ == 0)
{
v___y_6161_ = v___y_6173_;
v___y_6162_ = v___y_6174_;
v___y_6163_ = v___y_6175_;
v___y_6164_ = v___y_6179_;
v___y_6165_ = v___y_6176_;
v___y_6166_ = v___y_6177_;
v___y_6167_ = v___y_6178_;
v___y_6168_ = v___y_6178_;
goto v___jp_6160_;
}
else
{
v___y_6161_ = v___y_6173_;
v___y_6162_ = v___y_6174_;
v___y_6163_ = v___y_6175_;
v___y_6164_ = v___y_6179_;
v___y_6165_ = v___y_6176_;
v___y_6166_ = v___y_6177_;
v___y_6167_ = v___y_6178_;
v___y_6168_ = v___y_6173_;
goto v___jp_6160_;
}
}
v___jp_6183_:
{
uint32_t v___x_6191_; uint32_t v___x_6192_; uint32_t v___x_6193_; uint32_t v___x_6194_; uint32_t v___x_6195_; uint32_t v___x_6196_; uint8_t v___x_6197_; 
v___x_6191_ = lean_uint8_to_uint32(v___y_6190_);
v___x_6192_ = lean_uint32_shift_left(v___x_6191_, v___y_6185_);
v___x_6193_ = lean_uint32_lor(v___y_6189_, v___x_6192_);
v___x_6194_ = 1;
v___x_6195_ = lean_uint32_land(v___x_6193_, v___x_6194_);
v___x_6196_ = 0;
v___x_6197_ = lean_uint32_dec_eq(v___x_6195_, v___x_6196_);
if (v___x_6197_ == 0)
{
v___y_6173_ = v___y_6184_;
v___y_6174_ = v___y_6186_;
v___y_6175_ = v___y_6187_;
v___y_6176_ = v___x_6193_;
v___y_6177_ = v___x_6196_;
v___y_6178_ = v___y_6188_;
v___y_6179_ = v___y_6188_;
goto v___jp_6172_;
}
else
{
v___y_6173_ = v___y_6184_;
v___y_6174_ = v___y_6186_;
v___y_6175_ = v___y_6187_;
v___y_6176_ = v___x_6193_;
v___y_6177_ = v___x_6196_;
v___y_6178_ = v___y_6188_;
v___y_6179_ = v___y_6184_;
goto v___jp_6172_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg___boxed(lean_object* v_fst_6342_, lean_object* v_range_6343_, lean_object* v_b_6344_, lean_object* v_i_6345_, lean_object* v___y_6346_){
_start:
{
lean_object* v_res_6347_; 
v_res_6347_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v_fst_6342_, v_range_6343_, v_b_6344_, v_i_6345_, v___y_6346_);
lean_dec_ref(v_range_6343_);
lean_dec_ref(v_fst_6342_);
return v_res_6347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(lean_object* v_as_6348_, size_t v_sz_6349_, size_t v_i_6350_, lean_object* v_b_6351_, lean_object* v___y_6352_){
_start:
{
uint8_t v___x_6353_; 
v___x_6353_ = lean_usize_dec_lt(v_i_6350_, v_sz_6349_);
if (v___x_6353_ == 0)
{
lean_object* v___x_6354_; lean_object* v___x_6355_; 
v___x_6354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6354_, 0, v_b_6351_);
lean_ctor_set(v___x_6354_, 1, v___y_6352_);
v___x_6355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6355_, 0, v___x_6354_);
return v___x_6355_;
}
else
{
lean_object* v_snd_6356_; lean_object* v_fst_6357_; lean_object* v___x_6359_; uint8_t v_isShared_6360_; uint8_t v_isSharedCheck_6391_; 
v_snd_6356_ = lean_ctor_get(v_b_6351_, 1);
v_fst_6357_ = lean_ctor_get(v_b_6351_, 0);
v_isSharedCheck_6391_ = !lean_is_exclusive(v_b_6351_);
if (v_isSharedCheck_6391_ == 0)
{
v___x_6359_ = v_b_6351_;
v_isShared_6360_ = v_isSharedCheck_6391_;
goto v_resetjp_6358_;
}
else
{
lean_inc(v_snd_6356_);
lean_inc(v_fst_6357_);
lean_dec(v_b_6351_);
v___x_6359_ = lean_box(0);
v_isShared_6360_ = v_isSharedCheck_6391_;
goto v_resetjp_6358_;
}
v_resetjp_6358_:
{
lean_object* v_array_6361_; lean_object* v_start_6362_; lean_object* v_stop_6363_; uint8_t v___x_6364_; 
v_array_6361_ = lean_ctor_get(v_snd_6356_, 0);
v_start_6362_ = lean_ctor_get(v_snd_6356_, 1);
v_stop_6363_ = lean_ctor_get(v_snd_6356_, 2);
v___x_6364_ = lean_nat_dec_lt(v_start_6362_, v_stop_6363_);
if (v___x_6364_ == 0)
{
lean_object* v___x_6366_; 
if (v_isShared_6360_ == 0)
{
v___x_6366_ = v___x_6359_;
goto v_reusejp_6365_;
}
else
{
lean_object* v_reuseFailAlloc_6369_; 
v_reuseFailAlloc_6369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6369_, 0, v_fst_6357_);
lean_ctor_set(v_reuseFailAlloc_6369_, 1, v_snd_6356_);
v___x_6366_ = v_reuseFailAlloc_6369_;
goto v_reusejp_6365_;
}
v_reusejp_6365_:
{
lean_object* v___x_6367_; lean_object* v___x_6368_; 
v___x_6367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6367_, 0, v___x_6366_);
lean_ctor_set(v___x_6367_, 1, v___y_6352_);
v___x_6368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6368_, 0, v___x_6367_);
return v___x_6368_;
}
}
else
{
lean_object* v___x_6371_; uint8_t v_isShared_6372_; uint8_t v_isSharedCheck_6387_; 
lean_inc(v_stop_6363_);
lean_inc(v_start_6362_);
lean_inc_ref(v_array_6361_);
v_isSharedCheck_6387_ = !lean_is_exclusive(v_snd_6356_);
if (v_isSharedCheck_6387_ == 0)
{
lean_object* v_unused_6388_; lean_object* v_unused_6389_; lean_object* v_unused_6390_; 
v_unused_6388_ = lean_ctor_get(v_snd_6356_, 2);
lean_dec(v_unused_6388_);
v_unused_6389_ = lean_ctor_get(v_snd_6356_, 1);
lean_dec(v_unused_6389_);
v_unused_6390_ = lean_ctor_get(v_snd_6356_, 0);
lean_dec(v_unused_6390_);
v___x_6371_ = v_snd_6356_;
v_isShared_6372_ = v_isSharedCheck_6387_;
goto v_resetjp_6370_;
}
else
{
lean_dec(v_snd_6356_);
v___x_6371_ = lean_box(0);
v_isShared_6372_ = v_isSharedCheck_6387_;
goto v_resetjp_6370_;
}
v_resetjp_6370_:
{
lean_object* v_a_6373_; lean_object* v___x_6374_; lean_object* v___x_6375_; lean_object* v___x_6376_; lean_object* v___x_6378_; 
v_a_6373_ = lean_array_uget_borrowed(v_as_6348_, v_i_6350_);
v___x_6374_ = lean_array_fget(v_array_6361_, v_start_6362_);
v___x_6375_ = lean_unsigned_to_nat(1u);
v___x_6376_ = lean_nat_add(v_start_6362_, v___x_6375_);
lean_dec(v_start_6362_);
if (v_isShared_6372_ == 0)
{
lean_ctor_set(v___x_6371_, 1, v___x_6376_);
v___x_6378_ = v___x_6371_;
goto v_reusejp_6377_;
}
else
{
lean_object* v_reuseFailAlloc_6386_; 
v_reuseFailAlloc_6386_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6386_, 0, v_array_6361_);
lean_ctor_set(v_reuseFailAlloc_6386_, 1, v___x_6376_);
lean_ctor_set(v_reuseFailAlloc_6386_, 2, v_stop_6363_);
v___x_6378_ = v_reuseFailAlloc_6386_;
goto v_reusejp_6377_;
}
v_reusejp_6377_:
{
lean_object* v___x_6379_; lean_object* v___x_6381_; 
lean_inc(v_a_6373_);
v___x_6379_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_instFromJsonIlean_fromJson_spec__2_spec__5___redArg(v_a_6373_, v___x_6374_, v_fst_6357_);
if (v_isShared_6360_ == 0)
{
lean_ctor_set(v___x_6359_, 1, v___x_6378_);
lean_ctor_set(v___x_6359_, 0, v___x_6379_);
v___x_6381_ = v___x_6359_;
goto v_reusejp_6380_;
}
else
{
lean_object* v_reuseFailAlloc_6385_; 
v_reuseFailAlloc_6385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6385_, 0, v___x_6379_);
lean_ctor_set(v_reuseFailAlloc_6385_, 1, v___x_6378_);
v___x_6381_ = v_reuseFailAlloc_6385_;
goto v_reusejp_6380_;
}
v_reusejp_6380_:
{
size_t v___x_6382_; size_t v___x_6383_; 
v___x_6382_ = ((size_t)1ULL);
v___x_6383_ = lean_usize_add(v_i_6350_, v___x_6382_);
v_i_6350_ = v___x_6383_;
v_b_6351_ = v___x_6381_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4___boxed(lean_object* v_as_6392_, lean_object* v_sz_6393_, lean_object* v_i_6394_, lean_object* v_b_6395_, lean_object* v___y_6396_){
_start:
{
size_t v_sz_boxed_6397_; size_t v_i_boxed_6398_; lean_object* v_res_6399_; 
v_sz_boxed_6397_ = lean_unbox_usize(v_sz_6393_);
lean_dec(v_sz_6393_);
v_i_boxed_6398_ = lean_unbox_usize(v_i_6394_);
lean_dec(v_i_6394_);
v_res_6399_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(v_as_6392_, v_sz_boxed_6397_, v_i_boxed_6398_, v_b_6395_, v___y_6396_);
lean_dec_ref(v_as_6392_);
return v_res_6399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(lean_object* v_body_6436_, lean_object* v_a_6437_){
_start:
{
lean_object* v_b_6438_; lean_object* v_pos_6439_; lean_object* v___x_6441_; uint8_t v_isShared_6442_; uint8_t v_isSharedCheck_7201_; 
v_b_6438_ = lean_ctor_get(v_a_6437_, 0);
v_pos_6439_ = lean_ctor_get(v_a_6437_, 1);
v_isSharedCheck_7201_ = !lean_is_exclusive(v_a_6437_);
if (v_isSharedCheck_7201_ == 0)
{
v___x_6441_ = v_a_6437_;
v_isShared_6442_ = v_isSharedCheck_7201_;
goto v_resetjp_6440_;
}
else
{
lean_inc(v_pos_6439_);
lean_inc(v_b_6438_);
lean_dec(v_a_6437_);
v___x_6441_ = lean_box(0);
v_isShared_6442_ = v_isSharedCheck_7201_;
goto v_resetjp_6440_;
}
v_resetjp_6440_:
{
lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; uint8_t v___x_6446_; 
v___x_6443_ = lean_unsigned_to_nat(4u);
v___x_6444_ = lean_byte_array_size(v_b_6438_);
v___x_6445_ = lean_nat_add(v_pos_6439_, v___x_6443_);
v___x_6446_ = lean_nat_dec_lt(v___x_6444_, v___x_6445_);
if (v___x_6446_ == 0)
{
lean_object* v___x_6447_; lean_object* v___y_6449_; lean_object* v___y_6450_; lean_object* v___y_6451_; lean_object* v___y_6452_; lean_object* v___y_6453_; uint32_t v___y_6454_; uint32_t v___y_6455_; lean_object* v___y_6456_; lean_object* v___y_6457_; lean_object* v___y_6458_; lean_object* v___y_6459_; lean_object* v___y_6460_; uint8_t v___y_6461_; lean_object* v___x_6503_; 
v___x_6447_ = lean_box(1);
lean_inc(v___x_6445_);
lean_inc_ref(v_b_6438_);
if (v_isShared_6442_ == 0)
{
lean_ctor_set(v___x_6441_, 1, v___x_6445_);
v___x_6503_ = v___x_6441_;
goto v_reusejp_6502_;
}
else
{
lean_object* v_reuseFailAlloc_7199_; 
v_reuseFailAlloc_7199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7199_, 0, v_b_6438_);
lean_ctor_set(v_reuseFailAlloc_7199_, 1, v___x_6445_);
v___x_6503_ = v_reuseFailAlloc_7199_;
goto v_reusejp_6502_;
}
v___jp_6448_:
{
uint32_t v___x_6462_; uint32_t v___x_6463_; uint32_t v___x_6464_; lean_object* v___x_6465_; lean_object* v___x_6466_; lean_object* v___x_6467_; uint8_t v___x_6468_; 
v___x_6462_ = lean_uint8_to_uint32(v___y_6461_);
v___x_6463_ = lean_uint32_shift_left(v___x_6462_, v___y_6454_);
v___x_6464_ = lean_uint32_lor(v___y_6455_, v___x_6463_);
v___x_6465_ = lean_uint32_to_nat(v___x_6464_);
v___x_6466_ = lean_nat_mul(v___x_6465_, v___y_6460_);
v___x_6467_ = lean_nat_add(v___y_6451_, v___x_6466_);
lean_dec(v___x_6466_);
lean_dec(v___y_6451_);
v___x_6468_ = lean_nat_dec_lt(v___y_6450_, v___x_6467_);
lean_dec(v___x_6467_);
lean_dec(v___y_6450_);
if (v___x_6468_ == 0)
{
lean_object* v___x_6469_; lean_object* v___x_6470_; 
lean_inc(v___y_6452_);
v___x_6469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6469_, 0, v___y_6452_);
lean_ctor_set(v___x_6469_, 1, v___x_6465_);
lean_ctor_set(v___x_6469_, 2, v___y_6458_);
v___x_6470_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v___y_6449_, v___x_6469_, v___x_6447_, v___y_6452_, v___y_6456_);
lean_dec_ref_known(v___x_6469_, 3);
lean_dec_ref(v___y_6449_);
if (lean_obj_tag(v___x_6470_) == 0)
{
lean_object* v_a_6471_; lean_object* v___x_6473_; uint8_t v_isShared_6474_; uint8_t v_isSharedCheck_6478_; 
lean_dec(v___y_6459_);
lean_dec(v___y_6457_);
lean_dec_ref(v___y_6453_);
v_a_6471_ = lean_ctor_get(v___x_6470_, 0);
v_isSharedCheck_6478_ = !lean_is_exclusive(v___x_6470_);
if (v_isSharedCheck_6478_ == 0)
{
v___x_6473_ = v___x_6470_;
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
else
{
lean_inc(v_a_6471_);
lean_dec(v___x_6470_);
v___x_6473_ = lean_box(0);
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
v_resetjp_6472_:
{
lean_object* v___x_6476_; 
if (v_isShared_6474_ == 0)
{
v___x_6476_ = v___x_6473_;
goto v_reusejp_6475_;
}
else
{
lean_object* v_reuseFailAlloc_6477_; 
v_reuseFailAlloc_6477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6477_, 0, v_a_6471_);
v___x_6476_ = v_reuseFailAlloc_6477_;
goto v_reusejp_6475_;
}
v_reusejp_6475_:
{
return v___x_6476_;
}
}
}
else
{
lean_object* v_a_6479_; lean_object* v___x_6481_; uint8_t v_isShared_6482_; uint8_t v_isSharedCheck_6500_; 
v_a_6479_ = lean_ctor_get(v___x_6470_, 0);
v_isSharedCheck_6500_ = !lean_is_exclusive(v___x_6470_);
if (v_isSharedCheck_6500_ == 0)
{
v___x_6481_ = v___x_6470_;
v_isShared_6482_ = v_isSharedCheck_6500_;
goto v_resetjp_6480_;
}
else
{
lean_inc(v_a_6479_);
lean_dec(v___x_6470_);
v___x_6481_ = lean_box(0);
v_isShared_6482_ = v_isSharedCheck_6500_;
goto v_resetjp_6480_;
}
v_resetjp_6480_:
{
lean_object* v_snd_6483_; lean_object* v_fst_6484_; lean_object* v___x_6486_; uint8_t v_isShared_6487_; uint8_t v_isSharedCheck_6499_; 
v_snd_6483_ = lean_ctor_get(v_a_6479_, 1);
v_fst_6484_ = lean_ctor_get(v_a_6479_, 0);
v_isSharedCheck_6499_ = !lean_is_exclusive(v_a_6479_);
if (v_isSharedCheck_6499_ == 0)
{
v___x_6486_ = v_a_6479_;
v_isShared_6487_ = v_isSharedCheck_6499_;
goto v_resetjp_6485_;
}
else
{
lean_inc(v_snd_6483_);
lean_inc(v_fst_6484_);
lean_dec(v_a_6479_);
v___x_6486_ = lean_box(0);
v_isShared_6487_ = v_isSharedCheck_6499_;
goto v_resetjp_6485_;
}
v_resetjp_6485_:
{
lean_object* v_pos_6488_; lean_object* v___x_6489_; uint8_t v___x_6490_; 
v_pos_6488_ = lean_ctor_get(v_snd_6483_, 1);
v___x_6489_ = lean_byte_array_size(v_body_6436_);
v___x_6490_ = lean_nat_dec_eq(v_pos_6488_, v___x_6489_);
if (v___x_6490_ == 0)
{
lean_object* v___x_6491_; 
lean_del_object(v___x_6486_);
lean_dec(v_fst_6484_);
lean_dec(v_snd_6483_);
lean_del_object(v___x_6481_);
lean_dec(v___y_6459_);
lean_dec(v___y_6457_);
lean_dec_ref(v___y_6453_);
v___x_6491_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__2));
return v___x_6491_;
}
else
{
lean_object* v___x_6492_; lean_object* v___x_6494_; 
v___x_6492_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6492_, 0, v___y_6459_);
lean_ctor_set(v___x_6492_, 1, v___y_6453_);
lean_ctor_set(v___x_6492_, 2, v___y_6457_);
lean_ctor_set(v___x_6492_, 3, v_fst_6484_);
if (v_isShared_6487_ == 0)
{
lean_ctor_set(v___x_6486_, 0, v___x_6492_);
v___x_6494_ = v___x_6486_;
goto v_reusejp_6493_;
}
else
{
lean_object* v_reuseFailAlloc_6498_; 
v_reuseFailAlloc_6498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6498_, 0, v___x_6492_);
lean_ctor_set(v_reuseFailAlloc_6498_, 1, v_snd_6483_);
v___x_6494_ = v_reuseFailAlloc_6498_;
goto v_reusejp_6493_;
}
v_reusejp_6493_:
{
lean_object* v___x_6496_; 
if (v_isShared_6482_ == 0)
{
lean_ctor_set(v___x_6481_, 0, v___x_6494_);
v___x_6496_ = v___x_6481_;
goto v_reusejp_6495_;
}
else
{
lean_object* v_reuseFailAlloc_6497_; 
v_reuseFailAlloc_6497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6497_, 0, v___x_6494_);
v___x_6496_ = v_reuseFailAlloc_6497_;
goto v_reusejp_6495_;
}
v_reusejp_6495_:
{
return v___x_6496_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_6501_; 
lean_dec(v___x_6465_);
lean_dec(v___y_6459_);
lean_dec(v___y_6458_);
lean_dec(v___y_6457_);
lean_dec_ref(v___y_6456_);
lean_dec_ref(v___y_6453_);
lean_dec(v___y_6452_);
lean_dec_ref(v___y_6449_);
v___x_6501_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5));
return v___x_6501_;
}
}
v_reusejp_6502_:
{
uint8_t v___x_6504_; lean_object* v___y_6506_; lean_object* v___y_6507_; lean_object* v___y_6508_; lean_object* v___y_6509_; lean_object* v___y_6510_; uint32_t v___y_6511_; lean_object* v___y_6512_; lean_object* v___y_6513_; lean_object* v___y_6514_; lean_object* v___y_6515_; uint32_t v___y_6516_; lean_object* v___y_6517_; lean_object* v___y_6518_; uint32_t v___y_6519_; lean_object* v___y_6520_; uint8_t v___y_6521_; lean_object* v___y_6533_; uint32_t v___y_6534_; lean_object* v___y_6535_; lean_object* v___y_6536_; lean_object* v___y_6537_; lean_object* v___y_6538_; lean_object* v___y_6539_; lean_object* v___y_6540_; lean_object* v___y_6541_; lean_object* v___y_6542_; uint32_t v___y_6543_; uint32_t v___y_6544_; lean_object* v___y_6545_; lean_object* v___y_6546_; uint32_t v___y_6547_; lean_object* v___y_6548_; uint8_t v___y_6549_; lean_object* v___y_6561_; uint32_t v___y_6562_; lean_object* v___y_6563_; lean_object* v___y_6564_; lean_object* v___y_6565_; lean_object* v___y_6566_; lean_object* v___y_6567_; lean_object* v___y_6568_; lean_object* v___y_6569_; lean_object* v___y_6570_; uint32_t v___y_6571_; lean_object* v___y_6572_; lean_object* v___y_6573_; uint32_t v___y_6574_; lean_object* v___y_6575_; uint8_t v___y_6576_; lean_object* v___y_6585_; lean_object* v___y_6586_; uint32_t v___y_6587_; lean_object* v___y_6588_; lean_object* v___y_6589_; lean_object* v___y_6590_; lean_object* v___y_6591_; lean_object* v___y_6592_; uint32_t v___y_6593_; lean_object* v___y_6594_; lean_object* v___y_6595_; uint32_t v___y_6596_; lean_object* v___y_6597_; uint32_t v___y_6598_; lean_object* v___y_6599_; uint8_t v___y_6600_; lean_object* v___y_6670_; lean_object* v___y_6671_; lean_object* v___y_6672_; uint32_t v___y_6673_; lean_object* v___y_6674_; lean_object* v___y_6675_; uint32_t v___y_6676_; lean_object* v___y_6677_; lean_object* v___y_6678_; lean_object* v___y_6679_; lean_object* v___y_6680_; uint32_t v___y_6681_; lean_object* v___y_6682_; lean_object* v___y_6683_; lean_object* v___y_6684_; uint32_t v___y_6685_; lean_object* v___y_6686_; uint8_t v___y_6687_; lean_object* v___y_6699_; lean_object* v___y_6700_; lean_object* v___y_6701_; uint32_t v___y_6702_; lean_object* v___y_6703_; lean_object* v___y_6704_; lean_object* v___y_6705_; lean_object* v___y_6706_; uint32_t v___y_6707_; lean_object* v___y_6708_; lean_object* v___y_6709_; uint32_t v___y_6710_; lean_object* v___y_6711_; lean_object* v___y_6712_; uint32_t v___y_6713_; lean_object* v___y_6714_; lean_object* v___y_6715_; uint8_t v___y_6716_; lean_object* v___y_6728_; lean_object* v___y_6729_; lean_object* v___y_6730_; uint32_t v___y_6731_; lean_object* v___y_6732_; lean_object* v___y_6733_; lean_object* v___y_6734_; lean_object* v___y_6735_; lean_object* v___y_6736_; lean_object* v___y_6737_; uint32_t v___y_6738_; lean_object* v___y_6739_; lean_object* v___y_6740_; lean_object* v___y_6741_; uint32_t v___y_6742_; lean_object* v___y_6743_; uint8_t v___y_6744_; lean_object* v___y_6753_; uint32_t v___y_6754_; lean_object* v___y_6755_; lean_object* v___y_6756_; lean_object* v___y_6757_; lean_object* v___y_6758_; uint32_t v___y_6759_; lean_object* v___y_6760_; lean_object* v___y_6761_; lean_object* v___y_6762_; uint32_t v___y_6763_; lean_object* v___y_6764_; uint32_t v___y_6765_; uint8_t v___y_6766_; lean_object* v___y_6809_; uint32_t v___y_6810_; lean_object* v___y_6811_; lean_object* v___y_6812_; lean_object* v___y_6813_; lean_object* v___y_6814_; lean_object* v___y_6815_; uint32_t v___y_6816_; lean_object* v___y_6817_; lean_object* v___y_6818_; lean_object* v___y_6819_; lean_object* v___y_6820_; uint32_t v___y_6821_; uint32_t v___y_6822_; lean_object* v___y_6823_; uint8_t v___y_6824_; lean_object* v___y_6836_; uint32_t v___y_6837_; uint32_t v___y_6838_; lean_object* v___y_6839_; lean_object* v___y_6840_; lean_object* v___y_6841_; lean_object* v___y_6842_; lean_object* v___y_6843_; uint32_t v___y_6844_; lean_object* v___y_6845_; lean_object* v___y_6846_; lean_object* v___y_6847_; lean_object* v___y_6848_; uint32_t v___y_6849_; lean_object* v___y_6850_; uint8_t v___y_6851_; lean_object* v___y_6863_; uint32_t v___y_6864_; lean_object* v___y_6865_; lean_object* v___y_6866_; lean_object* v___y_6867_; lean_object* v___y_6868_; lean_object* v___y_6869_; uint32_t v___y_6870_; lean_object* v___y_6871_; lean_object* v___y_6872_; lean_object* v___y_6873_; lean_object* v___y_6874_; uint32_t v___y_6875_; lean_object* v___y_6876_; uint8_t v___y_6877_; lean_object* v___y_6886_; lean_object* v___y_6887_; uint32_t v___y_6888_; lean_object* v___y_6889_; lean_object* v___y_6890_; uint32_t v___y_6891_; uint32_t v___y_6892_; lean_object* v___y_6893_; lean_object* v___y_6894_; lean_object* v___y_6895_; lean_object* v___y_6896_; uint32_t v___y_6897_; uint8_t v___y_6898_; lean_object* v___y_6941_; lean_object* v___y_6942_; lean_object* v___y_6943_; uint32_t v___y_6944_; lean_object* v___y_6945_; lean_object* v___y_6946_; lean_object* v___y_6947_; lean_object* v___y_6948_; uint32_t v___y_6949_; lean_object* v___y_6950_; lean_object* v___y_6951_; uint32_t v___y_6952_; lean_object* v___y_6953_; uint32_t v___y_6954_; uint8_t v___y_6955_; lean_object* v___y_6967_; uint32_t v___y_6968_; lean_object* v___y_6969_; lean_object* v___y_6970_; uint32_t v___y_6971_; lean_object* v___y_6972_; lean_object* v___y_6973_; lean_object* v___y_6974_; lean_object* v___y_6975_; uint32_t v___y_6976_; lean_object* v___y_6977_; lean_object* v___y_6978_; lean_object* v___y_6979_; uint32_t v___y_6980_; uint8_t v___y_6981_; lean_object* v___y_6993_; lean_object* v___y_6994_; lean_object* v___y_6995_; uint32_t v___y_6996_; lean_object* v___y_6997_; lean_object* v___y_6998_; lean_object* v___y_6999_; lean_object* v___y_7000_; uint32_t v___y_7001_; lean_object* v___y_7002_; lean_object* v___y_7003_; lean_object* v___y_7004_; uint32_t v___y_7005_; uint8_t v___y_7006_; lean_object* v___y_7015_; lean_object* v___y_7016_; lean_object* v___y_7017_; lean_object* v___y_7018_; uint32_t v___y_7019_; uint32_t v___y_7020_; lean_object* v___y_7021_; lean_object* v___y_7022_; uint32_t v___y_7023_; uint32_t v___y_7024_; uint8_t v___y_7025_; lean_object* v___y_7050_; lean_object* v___y_7051_; lean_object* v___y_7052_; lean_object* v___y_7053_; lean_object* v___y_7054_; uint32_t v___y_7055_; uint32_t v___y_7056_; lean_object* v___y_7057_; lean_object* v___y_7058_; uint32_t v___y_7059_; uint32_t v___y_7060_; uint8_t v___y_7061_; lean_object* v___y_7073_; lean_object* v___y_7074_; lean_object* v___y_7075_; lean_object* v___y_7076_; lean_object* v___y_7077_; uint32_t v___y_7078_; uint32_t v___y_7079_; lean_object* v___y_7080_; lean_object* v___y_7081_; uint32_t v___y_7082_; uint32_t v___y_7083_; uint8_t v___y_7084_; lean_object* v___y_7096_; lean_object* v___y_7097_; lean_object* v___y_7098_; lean_object* v___y_7099_; lean_object* v___y_7100_; uint32_t v___y_7101_; uint32_t v___y_7102_; lean_object* v___y_7103_; lean_object* v___y_7104_; uint32_t v___y_7105_; uint8_t v___y_7106_; uint32_t v___y_7115_; uint32_t v___y_7116_; uint32_t v___y_7117_; uint8_t v___y_7118_; uint32_t v___y_7156_; uint32_t v___y_7157_; uint8_t v___y_7158_; uint32_t v___y_7171_; uint8_t v___y_7172_; uint8_t v___y_7185_; uint8_t v___x_7194_; 
v___x_6504_ = 0;
v___x_7194_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6438_, v_pos_6439_);
if (v___x_7194_ == 0)
{
lean_object* v___x_7195_; lean_object* v___x_7196_; uint8_t v___x_7197_; 
v___x_7195_ = lean_box(v___x_6504_);
v___x_7196_ = l_outOfBounds___redArg(v___x_7195_);
lean_dec(v___x_7195_);
v___x_7197_ = lean_unbox(v___x_7196_);
lean_dec(v___x_7196_);
v___y_7185_ = v___x_7197_;
goto v___jp_7184_;
}
else
{
uint8_t v___x_7198_; 
v___x_7198_ = lean_byte_array_fget(v_b_6438_, v_pos_6439_);
v___y_7185_ = v___x_7198_;
goto v___jp_7184_;
}
v___jp_6505_:
{
uint32_t v___x_6522_; uint32_t v___x_6523_; uint32_t v___x_6524_; lean_object* v___x_6525_; lean_object* v___x_6526_; uint8_t v___x_6527_; 
v___x_6522_ = lean_uint8_to_uint32(v___y_6521_);
v___x_6523_ = lean_uint32_shift_left(v___x_6522_, v___y_6519_);
v___x_6524_ = lean_uint32_lor(v___y_6511_, v___x_6523_);
v___x_6525_ = lean_unsigned_to_nat(3u);
v___x_6526_ = lean_nat_add(v___y_6517_, v___x_6525_);
lean_dec(v___y_6517_);
v___x_6527_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6508_, v___x_6526_);
if (v___x_6527_ == 0)
{
lean_object* v___x_6528_; lean_object* v___x_6529_; uint8_t v___x_6530_; 
lean_dec(v___x_6526_);
lean_dec_ref(v___y_6508_);
v___x_6528_ = lean_box(v___x_6504_);
v___x_6529_ = l_outOfBounds___redArg(v___x_6528_);
lean_dec(v___x_6528_);
v___x_6530_ = lean_unbox(v___x_6529_);
lean_dec(v___x_6529_);
v___y_6449_ = v___y_6512_;
v___y_6450_ = v___y_6513_;
v___y_6451_ = v___y_6514_;
v___y_6452_ = v___y_6506_;
v___y_6453_ = v___y_6515_;
v___y_6454_ = v___y_6516_;
v___y_6455_ = v___x_6524_;
v___y_6456_ = v___y_6507_;
v___y_6457_ = v___y_6509_;
v___y_6458_ = v___y_6510_;
v___y_6459_ = v___y_6518_;
v___y_6460_ = v___y_6520_;
v___y_6461_ = v___x_6530_;
goto v___jp_6448_;
}
else
{
uint8_t v___x_6531_; 
v___x_6531_ = lean_byte_array_fget(v___y_6508_, v___x_6526_);
lean_dec(v___x_6526_);
lean_dec_ref(v___y_6508_);
v___y_6449_ = v___y_6512_;
v___y_6450_ = v___y_6513_;
v___y_6451_ = v___y_6514_;
v___y_6452_ = v___y_6506_;
v___y_6453_ = v___y_6515_;
v___y_6454_ = v___y_6516_;
v___y_6455_ = v___x_6524_;
v___y_6456_ = v___y_6507_;
v___y_6457_ = v___y_6509_;
v___y_6458_ = v___y_6510_;
v___y_6459_ = v___y_6518_;
v___y_6460_ = v___y_6520_;
v___y_6461_ = v___x_6531_;
goto v___jp_6448_;
}
}
v___jp_6532_:
{
uint32_t v___x_6550_; uint32_t v___x_6551_; uint32_t v___x_6552_; lean_object* v___x_6553_; lean_object* v___x_6554_; uint8_t v___x_6555_; 
v___x_6550_ = lean_uint8_to_uint32(v___y_6549_);
v___x_6551_ = lean_uint32_shift_left(v___x_6550_, v___y_6534_);
v___x_6552_ = lean_uint32_lor(v___y_6544_, v___x_6551_);
v___x_6553_ = lean_unsigned_to_nat(2u);
v___x_6554_ = lean_nat_add(v___y_6545_, v___x_6553_);
v___x_6555_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6536_, v___x_6554_);
if (v___x_6555_ == 0)
{
lean_object* v___x_6556_; lean_object* v___x_6557_; uint8_t v___x_6558_; 
lean_dec(v___x_6554_);
v___x_6556_ = lean_box(v___x_6504_);
v___x_6557_ = l_outOfBounds___redArg(v___x_6556_);
lean_dec(v___x_6556_);
v___x_6558_ = lean_unbox(v___x_6557_);
lean_dec(v___x_6557_);
v___y_6506_ = v___y_6533_;
v___y_6507_ = v___y_6535_;
v___y_6508_ = v___y_6536_;
v___y_6509_ = v___y_6537_;
v___y_6510_ = v___y_6538_;
v___y_6511_ = v___x_6552_;
v___y_6512_ = v___y_6539_;
v___y_6513_ = v___y_6540_;
v___y_6514_ = v___y_6541_;
v___y_6515_ = v___y_6542_;
v___y_6516_ = v___y_6543_;
v___y_6517_ = v___y_6545_;
v___y_6518_ = v___y_6546_;
v___y_6519_ = v___y_6547_;
v___y_6520_ = v___y_6548_;
v___y_6521_ = v___x_6558_;
goto v___jp_6505_;
}
else
{
uint8_t v___x_6559_; 
v___x_6559_ = lean_byte_array_fget(v___y_6536_, v___x_6554_);
lean_dec(v___x_6554_);
v___y_6506_ = v___y_6533_;
v___y_6507_ = v___y_6535_;
v___y_6508_ = v___y_6536_;
v___y_6509_ = v___y_6537_;
v___y_6510_ = v___y_6538_;
v___y_6511_ = v___x_6552_;
v___y_6512_ = v___y_6539_;
v___y_6513_ = v___y_6540_;
v___y_6514_ = v___y_6541_;
v___y_6515_ = v___y_6542_;
v___y_6516_ = v___y_6543_;
v___y_6517_ = v___y_6545_;
v___y_6518_ = v___y_6546_;
v___y_6519_ = v___y_6547_;
v___y_6520_ = v___y_6548_;
v___y_6521_ = v___x_6559_;
goto v___jp_6505_;
}
}
v___jp_6560_:
{
uint32_t v___x_6577_; lean_object* v___x_6578_; uint8_t v___x_6579_; 
v___x_6577_ = lean_uint8_to_uint32(v___y_6576_);
v___x_6578_ = lean_nat_add(v___y_6572_, v___y_6566_);
v___x_6579_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6564_, v___x_6578_);
if (v___x_6579_ == 0)
{
lean_object* v___x_6580_; lean_object* v___x_6581_; uint8_t v___x_6582_; 
lean_dec(v___x_6578_);
v___x_6580_ = lean_box(v___x_6504_);
v___x_6581_ = l_outOfBounds___redArg(v___x_6580_);
lean_dec(v___x_6580_);
v___x_6582_ = lean_unbox(v___x_6581_);
lean_dec(v___x_6581_);
v___y_6533_ = v___y_6561_;
v___y_6534_ = v___y_6562_;
v___y_6535_ = v___y_6563_;
v___y_6536_ = v___y_6564_;
v___y_6537_ = v___y_6565_;
v___y_6538_ = v___y_6566_;
v___y_6539_ = v___y_6567_;
v___y_6540_ = v___y_6568_;
v___y_6541_ = v___y_6569_;
v___y_6542_ = v___y_6570_;
v___y_6543_ = v___y_6571_;
v___y_6544_ = v___x_6577_;
v___y_6545_ = v___y_6572_;
v___y_6546_ = v___y_6573_;
v___y_6547_ = v___y_6574_;
v___y_6548_ = v___y_6575_;
v___y_6549_ = v___x_6582_;
goto v___jp_6532_;
}
else
{
uint8_t v___x_6583_; 
v___x_6583_ = lean_byte_array_fget(v___y_6564_, v___x_6578_);
lean_dec(v___x_6578_);
v___y_6533_ = v___y_6561_;
v___y_6534_ = v___y_6562_;
v___y_6535_ = v___y_6563_;
v___y_6536_ = v___y_6564_;
v___y_6537_ = v___y_6565_;
v___y_6538_ = v___y_6566_;
v___y_6539_ = v___y_6567_;
v___y_6540_ = v___y_6568_;
v___y_6541_ = v___y_6569_;
v___y_6542_ = v___y_6570_;
v___y_6543_ = v___y_6571_;
v___y_6544_ = v___x_6577_;
v___y_6545_ = v___y_6572_;
v___y_6546_ = v___y_6573_;
v___y_6547_ = v___y_6574_;
v___y_6548_ = v___y_6575_;
v___y_6549_ = v___x_6583_;
goto v___jp_6532_;
}
}
v___jp_6584_:
{
uint32_t v___x_6601_; uint32_t v___x_6602_; uint32_t v___x_6603_; lean_object* v___x_6604_; lean_object* v___x_6605_; lean_object* v___x_6606_; uint8_t v___x_6607_; 
v___x_6601_ = lean_uint8_to_uint32(v___y_6600_);
v___x_6602_ = lean_uint32_shift_left(v___x_6601_, v___y_6593_);
v___x_6603_ = lean_uint32_lor(v___y_6598_, v___x_6602_);
v___x_6604_ = lean_uint32_to_nat(v___x_6603_);
v___x_6605_ = lean_nat_mul(v___x_6604_, v___y_6599_);
v___x_6606_ = lean_nat_add(v___y_6595_, v___x_6605_);
lean_dec(v___x_6605_);
lean_dec(v___y_6595_);
v___x_6607_ = lean_nat_dec_lt(v___y_6585_, v___x_6606_);
lean_dec(v___x_6606_);
lean_dec(v___y_6585_);
if (v___x_6607_ == 0)
{
lean_object* v___x_6608_; lean_object* v___x_6609_; lean_object* v___x_6610_; lean_object* v___x_6611_; lean_object* v___x_6612_; lean_object* v___x_6613_; 
v___x_6608_ = lean_box(0);
v___x_6609_ = lean_mk_empty_array_with_capacity(v___y_6586_);
v___x_6610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6610_, 0, v___x_6608_);
lean_ctor_set(v___x_6610_, 1, v___x_6609_);
lean_inc(v___y_6597_);
v___x_6611_ = lean_mk_array(v___y_6597_, v___x_6610_);
lean_inc(v___y_6588_);
lean_inc_n(v___y_6586_, 2);
v___x_6612_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6612_, 0, v___y_6586_);
lean_ctor_set(v___x_6612_, 1, v___x_6604_);
lean_ctor_set(v___x_6612_, 2, v___y_6588_);
v___x_6613_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v___y_6597_, v___y_6589_, v___x_6612_, v___x_6611_, v___y_6586_, v___y_6591_);
lean_dec_ref_known(v___x_6612_, 3);
lean_dec(v___y_6597_);
if (lean_obj_tag(v___x_6613_) == 0)
{
lean_object* v_a_6614_; lean_object* v___x_6616_; uint8_t v_isShared_6617_; uint8_t v_isSharedCheck_6621_; 
lean_dec(v___y_6594_);
lean_dec_ref(v___y_6592_);
lean_dec_ref(v___y_6590_);
lean_dec_ref(v___y_6589_);
lean_dec(v___y_6588_);
lean_dec(v___y_6586_);
v_a_6614_ = lean_ctor_get(v___x_6613_, 0);
v_isSharedCheck_6621_ = !lean_is_exclusive(v___x_6613_);
if (v_isSharedCheck_6621_ == 0)
{
v___x_6616_ = v___x_6613_;
v_isShared_6617_ = v_isSharedCheck_6621_;
goto v_resetjp_6615_;
}
else
{
lean_inc(v_a_6614_);
lean_dec(v___x_6613_);
v___x_6616_ = lean_box(0);
v_isShared_6617_ = v_isSharedCheck_6621_;
goto v_resetjp_6615_;
}
v_resetjp_6615_:
{
lean_object* v___x_6619_; 
if (v_isShared_6617_ == 0)
{
v___x_6619_ = v___x_6616_;
goto v_reusejp_6618_;
}
else
{
lean_object* v_reuseFailAlloc_6620_; 
v_reuseFailAlloc_6620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6620_, 0, v_a_6614_);
v___x_6619_ = v_reuseFailAlloc_6620_;
goto v_reusejp_6618_;
}
v_reusejp_6618_:
{
return v___x_6619_;
}
}
}
else
{
lean_object* v_a_6622_; lean_object* v_fst_6623_; lean_object* v_snd_6624_; lean_object* v___x_6626_; uint8_t v_isShared_6627_; uint8_t v_isSharedCheck_6667_; 
v_a_6622_ = lean_ctor_get(v___x_6613_, 0);
lean_inc(v_a_6622_);
lean_dec_ref_known(v___x_6613_, 1);
v_fst_6623_ = lean_ctor_get(v_a_6622_, 0);
v_snd_6624_ = lean_ctor_get(v_a_6622_, 1);
v_isSharedCheck_6667_ = !lean_is_exclusive(v_a_6622_);
if (v_isSharedCheck_6667_ == 0)
{
v___x_6626_ = v_a_6622_;
v_isShared_6627_ = v_isSharedCheck_6667_;
goto v_resetjp_6625_;
}
else
{
lean_inc(v_snd_6624_);
lean_inc(v_fst_6623_);
lean_dec(v_a_6622_);
v___x_6626_ = lean_box(0);
v_isShared_6627_ = v_isSharedCheck_6667_;
goto v_resetjp_6625_;
}
v_resetjp_6625_:
{
lean_object* v___x_6628_; lean_object* v___x_6629_; lean_object* v___x_6631_; 
v___x_6628_ = lean_array_get_size(v_fst_6623_);
lean_inc(v___y_6586_);
v___x_6629_ = l_Array_toSubarray___redArg(v_fst_6623_, v___y_6586_, v___x_6628_);
if (v_isShared_6627_ == 0)
{
lean_ctor_set(v___x_6626_, 1, v___x_6629_);
lean_ctor_set(v___x_6626_, 0, v___x_6447_);
v___x_6631_ = v___x_6626_;
goto v_reusejp_6630_;
}
else
{
lean_object* v_reuseFailAlloc_6666_; 
v_reuseFailAlloc_6666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6666_, 0, v___x_6447_);
lean_ctor_set(v_reuseFailAlloc_6666_, 1, v___x_6629_);
v___x_6631_ = v_reuseFailAlloc_6666_;
goto v_reusejp_6630_;
}
v_reusejp_6630_:
{
size_t v_sz_6632_; size_t v___x_6633_; lean_object* v___x_6634_; 
v_sz_6632_ = lean_array_size(v___y_6590_);
v___x_6633_ = ((size_t)0ULL);
v___x_6634_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__4(v___y_6590_, v_sz_6632_, v___x_6633_, v___x_6631_, v_snd_6624_);
lean_dec_ref(v___y_6590_);
if (lean_obj_tag(v___x_6634_) == 0)
{
lean_object* v_a_6635_; lean_object* v___x_6637_; uint8_t v_isShared_6638_; uint8_t v_isSharedCheck_6642_; 
lean_dec(v___y_6594_);
lean_dec_ref(v___y_6592_);
lean_dec_ref(v___y_6589_);
lean_dec(v___y_6588_);
lean_dec(v___y_6586_);
v_a_6635_ = lean_ctor_get(v___x_6634_, 0);
v_isSharedCheck_6642_ = !lean_is_exclusive(v___x_6634_);
if (v_isSharedCheck_6642_ == 0)
{
v___x_6637_ = v___x_6634_;
v_isShared_6638_ = v_isSharedCheck_6642_;
goto v_resetjp_6636_;
}
else
{
lean_inc(v_a_6635_);
lean_dec(v___x_6634_);
v___x_6637_ = lean_box(0);
v_isShared_6638_ = v_isSharedCheck_6642_;
goto v_resetjp_6636_;
}
v_resetjp_6636_:
{
lean_object* v___x_6640_; 
if (v_isShared_6638_ == 0)
{
v___x_6640_ = v___x_6637_;
goto v_reusejp_6639_;
}
else
{
lean_object* v_reuseFailAlloc_6641_; 
v_reuseFailAlloc_6641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6641_, 0, v_a_6635_);
v___x_6640_ = v_reuseFailAlloc_6641_;
goto v_reusejp_6639_;
}
v_reusejp_6639_:
{
return v___x_6640_;
}
}
}
else
{
lean_object* v_a_6643_; lean_object* v_snd_6644_; lean_object* v_fst_6645_; lean_object* v_b_6646_; lean_object* v_pos_6647_; lean_object* v___x_6649_; uint8_t v_isShared_6650_; uint8_t v_isSharedCheck_6665_; 
v_a_6643_ = lean_ctor_get(v___x_6634_, 0);
lean_inc(v_a_6643_);
lean_dec_ref_known(v___x_6634_, 1);
v_snd_6644_ = lean_ctor_get(v_a_6643_, 1);
lean_inc(v_snd_6644_);
v_fst_6645_ = lean_ctor_get(v_a_6643_, 0);
lean_inc(v_fst_6645_);
lean_dec(v_a_6643_);
v_b_6646_ = lean_ctor_get(v_snd_6644_, 0);
v_pos_6647_ = lean_ctor_get(v_snd_6644_, 1);
v_isSharedCheck_6665_ = !lean_is_exclusive(v_snd_6644_);
if (v_isSharedCheck_6665_ == 0)
{
v___x_6649_ = v_snd_6644_;
v_isShared_6650_ = v_isSharedCheck_6665_;
goto v_resetjp_6648_;
}
else
{
lean_inc(v_pos_6647_);
lean_inc(v_b_6646_);
lean_dec(v_snd_6644_);
v___x_6649_ = lean_box(0);
v_isShared_6650_ = v_isSharedCheck_6665_;
goto v_resetjp_6648_;
}
v_resetjp_6648_:
{
lean_object* v___x_6651_; lean_object* v___x_6652_; uint8_t v___x_6653_; 
v___x_6651_ = lean_byte_array_size(v_b_6646_);
v___x_6652_ = lean_nat_add(v_pos_6647_, v___x_6443_);
v___x_6653_ = lean_nat_dec_lt(v___x_6651_, v___x_6652_);
if (v___x_6653_ == 0)
{
lean_object* v_fst_6654_; lean_object* v___x_6655_; lean_object* v___x_6657_; 
v_fst_6654_ = lean_ctor_get(v_fst_6645_, 0);
lean_inc(v_fst_6654_);
lean_dec(v_fst_6645_);
v___x_6655_ = lean_unsigned_to_nat(36u);
lean_inc(v___x_6652_);
lean_inc_ref(v_b_6646_);
if (v_isShared_6650_ == 0)
{
lean_ctor_set(v___x_6649_, 1, v___x_6652_);
v___x_6657_ = v___x_6649_;
goto v_reusejp_6656_;
}
else
{
lean_object* v_reuseFailAlloc_6663_; 
v_reuseFailAlloc_6663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6663_, 0, v_b_6646_);
lean_ctor_set(v_reuseFailAlloc_6663_, 1, v___x_6652_);
v___x_6657_ = v_reuseFailAlloc_6663_;
goto v_reusejp_6656_;
}
v_reusejp_6656_:
{
uint8_t v___x_6658_; 
v___x_6658_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6646_, v_pos_6647_);
if (v___x_6658_ == 0)
{
lean_object* v___x_6659_; lean_object* v___x_6660_; uint8_t v___x_6661_; 
v___x_6659_ = lean_box(v___x_6504_);
v___x_6660_ = l_outOfBounds___redArg(v___x_6659_);
lean_dec(v___x_6659_);
v___x_6661_ = lean_unbox(v___x_6660_);
lean_dec(v___x_6660_);
v___y_6561_ = v___y_6586_;
v___y_6562_ = v___y_6587_;
v___y_6563_ = v___x_6657_;
v___y_6564_ = v_b_6646_;
v___y_6565_ = v_fst_6654_;
v___y_6566_ = v___y_6588_;
v___y_6567_ = v___y_6589_;
v___y_6568_ = v___x_6651_;
v___y_6569_ = v___x_6652_;
v___y_6570_ = v___y_6592_;
v___y_6571_ = v___y_6593_;
v___y_6572_ = v_pos_6647_;
v___y_6573_ = v___y_6594_;
v___y_6574_ = v___y_6596_;
v___y_6575_ = v___x_6655_;
v___y_6576_ = v___x_6661_;
goto v___jp_6560_;
}
else
{
uint8_t v___x_6662_; 
v___x_6662_ = lean_byte_array_fget(v_b_6646_, v_pos_6647_);
v___y_6561_ = v___y_6586_;
v___y_6562_ = v___y_6587_;
v___y_6563_ = v___x_6657_;
v___y_6564_ = v_b_6646_;
v___y_6565_ = v_fst_6654_;
v___y_6566_ = v___y_6588_;
v___y_6567_ = v___y_6589_;
v___y_6568_ = v___x_6651_;
v___y_6569_ = v___x_6652_;
v___y_6570_ = v___y_6592_;
v___y_6571_ = v___y_6593_;
v___y_6572_ = v_pos_6647_;
v___y_6573_ = v___y_6594_;
v___y_6574_ = v___y_6596_;
v___y_6575_ = v___x_6655_;
v___y_6576_ = v___x_6662_;
goto v___jp_6560_;
}
}
}
else
{
lean_object* v___x_6664_; 
lean_dec(v___x_6652_);
lean_del_object(v___x_6649_);
lean_dec(v_pos_6647_);
lean_dec_ref(v_b_6646_);
lean_dec(v_fst_6645_);
lean_dec(v___y_6594_);
lean_dec_ref(v___y_6592_);
lean_dec_ref(v___y_6589_);
lean_dec(v___y_6588_);
lean_dec(v___y_6586_);
v___x_6664_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__5));
return v___x_6664_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_6668_; 
lean_dec(v___x_6604_);
lean_dec(v___y_6597_);
lean_dec(v___y_6594_);
lean_dec_ref(v___y_6592_);
lean_dec_ref(v___y_6591_);
lean_dec_ref(v___y_6590_);
lean_dec_ref(v___y_6589_);
lean_dec(v___y_6588_);
lean_dec(v___y_6586_);
v___x_6668_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8));
return v___x_6668_;
}
}
v___jp_6669_:
{
uint32_t v___x_6688_; uint32_t v___x_6689_; uint32_t v___x_6690_; lean_object* v___x_6691_; lean_object* v___x_6692_; uint8_t v___x_6693_; 
v___x_6688_ = lean_uint8_to_uint32(v___y_6687_);
v___x_6689_ = lean_uint32_shift_left(v___x_6688_, v___y_6685_);
v___x_6690_ = lean_uint32_lor(v___y_6676_, v___x_6689_);
v___x_6691_ = lean_unsigned_to_nat(3u);
v___x_6692_ = lean_nat_add(v___y_6671_, v___x_6691_);
lean_dec(v___y_6671_);
v___x_6693_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6674_, v___x_6692_);
if (v___x_6693_ == 0)
{
lean_object* v___x_6694_; lean_object* v___x_6695_; uint8_t v___x_6696_; 
lean_dec(v___x_6692_);
lean_dec_ref(v___y_6674_);
v___x_6694_ = lean_box(v___x_6504_);
v___x_6695_ = l_outOfBounds___redArg(v___x_6694_);
lean_dec(v___x_6694_);
v___x_6696_ = lean_unbox(v___x_6695_);
lean_dec(v___x_6695_);
v___y_6585_ = v___y_6670_;
v___y_6586_ = v___y_6672_;
v___y_6587_ = v___y_6673_;
v___y_6588_ = v___y_6675_;
v___y_6589_ = v___y_6677_;
v___y_6590_ = v___y_6678_;
v___y_6591_ = v___y_6679_;
v___y_6592_ = v___y_6680_;
v___y_6593_ = v___y_6681_;
v___y_6594_ = v___y_6682_;
v___y_6595_ = v___y_6683_;
v___y_6596_ = v___y_6685_;
v___y_6597_ = v___y_6684_;
v___y_6598_ = v___x_6690_;
v___y_6599_ = v___y_6686_;
v___y_6600_ = v___x_6696_;
goto v___jp_6584_;
}
else
{
uint8_t v___x_6697_; 
v___x_6697_ = lean_byte_array_fget(v___y_6674_, v___x_6692_);
lean_dec(v___x_6692_);
lean_dec_ref(v___y_6674_);
v___y_6585_ = v___y_6670_;
v___y_6586_ = v___y_6672_;
v___y_6587_ = v___y_6673_;
v___y_6588_ = v___y_6675_;
v___y_6589_ = v___y_6677_;
v___y_6590_ = v___y_6678_;
v___y_6591_ = v___y_6679_;
v___y_6592_ = v___y_6680_;
v___y_6593_ = v___y_6681_;
v___y_6594_ = v___y_6682_;
v___y_6595_ = v___y_6683_;
v___y_6596_ = v___y_6685_;
v___y_6597_ = v___y_6684_;
v___y_6598_ = v___x_6690_;
v___y_6599_ = v___y_6686_;
v___y_6600_ = v___x_6697_;
goto v___jp_6584_;
}
}
v___jp_6698_:
{
uint32_t v___x_6717_; uint32_t v___x_6718_; uint32_t v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; uint8_t v___x_6722_; 
v___x_6717_ = lean_uint8_to_uint32(v___y_6716_);
v___x_6718_ = lean_uint32_shift_left(v___x_6717_, v___y_6702_);
v___x_6719_ = lean_uint32_lor(v___y_6707_, v___x_6718_);
v___x_6720_ = lean_unsigned_to_nat(2u);
v___x_6721_ = lean_nat_add(v___y_6700_, v___x_6720_);
v___x_6722_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6703_, v___x_6721_);
if (v___x_6722_ == 0)
{
lean_object* v___x_6723_; lean_object* v___x_6724_; uint8_t v___x_6725_; 
lean_dec(v___x_6721_);
v___x_6723_ = lean_box(v___x_6504_);
v___x_6724_ = l_outOfBounds___redArg(v___x_6723_);
lean_dec(v___x_6723_);
v___x_6725_ = lean_unbox(v___x_6724_);
lean_dec(v___x_6724_);
v___y_6670_ = v___y_6699_;
v___y_6671_ = v___y_6700_;
v___y_6672_ = v___y_6701_;
v___y_6673_ = v___y_6702_;
v___y_6674_ = v___y_6703_;
v___y_6675_ = v___y_6704_;
v___y_6676_ = v___x_6719_;
v___y_6677_ = v___y_6705_;
v___y_6678_ = v___y_6706_;
v___y_6679_ = v___y_6708_;
v___y_6680_ = v___y_6709_;
v___y_6681_ = v___y_6710_;
v___y_6682_ = v___y_6712_;
v___y_6683_ = v___y_6711_;
v___y_6684_ = v___y_6714_;
v___y_6685_ = v___y_6713_;
v___y_6686_ = v___y_6715_;
v___y_6687_ = v___x_6725_;
goto v___jp_6669_;
}
else
{
uint8_t v___x_6726_; 
v___x_6726_ = lean_byte_array_fget(v___y_6703_, v___x_6721_);
lean_dec(v___x_6721_);
v___y_6670_ = v___y_6699_;
v___y_6671_ = v___y_6700_;
v___y_6672_ = v___y_6701_;
v___y_6673_ = v___y_6702_;
v___y_6674_ = v___y_6703_;
v___y_6675_ = v___y_6704_;
v___y_6676_ = v___x_6719_;
v___y_6677_ = v___y_6705_;
v___y_6678_ = v___y_6706_;
v___y_6679_ = v___y_6708_;
v___y_6680_ = v___y_6709_;
v___y_6681_ = v___y_6710_;
v___y_6682_ = v___y_6712_;
v___y_6683_ = v___y_6711_;
v___y_6684_ = v___y_6714_;
v___y_6685_ = v___y_6713_;
v___y_6686_ = v___y_6715_;
v___y_6687_ = v___x_6726_;
goto v___jp_6669_;
}
}
v___jp_6727_:
{
uint32_t v___x_6745_; lean_object* v___x_6746_; uint8_t v___x_6747_; 
v___x_6745_ = lean_uint8_to_uint32(v___y_6744_);
v___x_6746_ = lean_nat_add(v___y_6729_, v___y_6733_);
v___x_6747_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6732_, v___x_6746_);
if (v___x_6747_ == 0)
{
lean_object* v___x_6748_; lean_object* v___x_6749_; uint8_t v___x_6750_; 
lean_dec(v___x_6746_);
v___x_6748_ = lean_box(v___x_6504_);
v___x_6749_ = l_outOfBounds___redArg(v___x_6748_);
lean_dec(v___x_6748_);
v___x_6750_ = lean_unbox(v___x_6749_);
lean_dec(v___x_6749_);
v___y_6699_ = v___y_6728_;
v___y_6700_ = v___y_6729_;
v___y_6701_ = v___y_6730_;
v___y_6702_ = v___y_6731_;
v___y_6703_ = v___y_6732_;
v___y_6704_ = v___y_6733_;
v___y_6705_ = v___y_6734_;
v___y_6706_ = v___y_6735_;
v___y_6707_ = v___x_6745_;
v___y_6708_ = v___y_6736_;
v___y_6709_ = v___y_6737_;
v___y_6710_ = v___y_6738_;
v___y_6711_ = v___y_6739_;
v___y_6712_ = v___y_6740_;
v___y_6713_ = v___y_6742_;
v___y_6714_ = v___y_6741_;
v___y_6715_ = v___y_6743_;
v___y_6716_ = v___x_6750_;
goto v___jp_6698_;
}
else
{
uint8_t v___x_6751_; 
v___x_6751_ = lean_byte_array_fget(v___y_6732_, v___x_6746_);
lean_dec(v___x_6746_);
v___y_6699_ = v___y_6728_;
v___y_6700_ = v___y_6729_;
v___y_6701_ = v___y_6730_;
v___y_6702_ = v___y_6731_;
v___y_6703_ = v___y_6732_;
v___y_6704_ = v___y_6733_;
v___y_6705_ = v___y_6734_;
v___y_6706_ = v___y_6735_;
v___y_6707_ = v___x_6745_;
v___y_6708_ = v___y_6736_;
v___y_6709_ = v___y_6737_;
v___y_6710_ = v___y_6738_;
v___y_6711_ = v___y_6739_;
v___y_6712_ = v___y_6740_;
v___y_6713_ = v___y_6742_;
v___y_6714_ = v___y_6741_;
v___y_6715_ = v___y_6743_;
v___y_6716_ = v___x_6751_;
goto v___jp_6698_;
}
}
v___jp_6752_:
{
uint32_t v___x_6767_; uint32_t v___x_6768_; uint32_t v___x_6769_; lean_object* v___x_6770_; lean_object* v___x_6771_; lean_object* v___x_6772_; uint8_t v___x_6773_; 
v___x_6767_ = lean_uint8_to_uint32(v___y_6766_);
v___x_6768_ = lean_uint32_shift_left(v___x_6767_, v___y_6759_);
v___x_6769_ = lean_uint32_lor(v___y_6765_, v___x_6768_);
v___x_6770_ = lean_uint32_to_nat(v___x_6769_);
v___x_6771_ = lean_nat_mul(v___x_6770_, v___y_6760_);
v___x_6772_ = lean_nat_add(v___y_6764_, v___x_6771_);
lean_dec(v___x_6771_);
lean_dec(v___y_6764_);
v___x_6773_ = lean_nat_dec_lt(v___y_6761_, v___x_6772_);
lean_dec(v___x_6772_);
lean_dec(v___y_6761_);
if (v___x_6773_ == 0)
{
lean_object* v___x_6774_; lean_object* v___x_6775_; lean_object* v___x_6776_; 
v___x_6774_ = lean_mk_empty_array_with_capacity(v___x_6770_);
lean_inc(v___y_6755_);
lean_inc(v___x_6770_);
lean_inc_n(v___y_6753_, 2);
v___x_6775_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6775_, 0, v___y_6753_);
lean_ctor_set(v___x_6775_, 1, v___x_6770_);
lean_ctor_set(v___x_6775_, 2, v___y_6755_);
v___x_6776_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v___y_6756_, v___x_6775_, v___x_6774_, v___y_6753_, v___y_6757_);
lean_dec_ref_known(v___x_6775_, 3);
if (lean_obj_tag(v___x_6776_) == 0)
{
lean_object* v_a_6777_; lean_object* v___x_6779_; uint8_t v_isShared_6780_; uint8_t v_isSharedCheck_6784_; 
lean_dec(v___x_6770_);
lean_dec(v___y_6762_);
lean_dec_ref(v___y_6758_);
lean_dec_ref(v___y_6756_);
lean_dec(v___y_6755_);
lean_dec(v___y_6753_);
v_a_6777_ = lean_ctor_get(v___x_6776_, 0);
v_isSharedCheck_6784_ = !lean_is_exclusive(v___x_6776_);
if (v_isSharedCheck_6784_ == 0)
{
v___x_6779_ = v___x_6776_;
v_isShared_6780_ = v_isSharedCheck_6784_;
goto v_resetjp_6778_;
}
else
{
lean_inc(v_a_6777_);
lean_dec(v___x_6776_);
v___x_6779_ = lean_box(0);
v_isShared_6780_ = v_isSharedCheck_6784_;
goto v_resetjp_6778_;
}
v_resetjp_6778_:
{
lean_object* v___x_6782_; 
if (v_isShared_6780_ == 0)
{
v___x_6782_ = v___x_6779_;
goto v_reusejp_6781_;
}
else
{
lean_object* v_reuseFailAlloc_6783_; 
v_reuseFailAlloc_6783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6783_, 0, v_a_6777_);
v___x_6782_ = v_reuseFailAlloc_6783_;
goto v_reusejp_6781_;
}
v_reusejp_6781_:
{
return v___x_6782_;
}
}
}
else
{
lean_object* v_a_6785_; lean_object* v_snd_6786_; lean_object* v_fst_6787_; lean_object* v_b_6788_; lean_object* v_pos_6789_; lean_object* v___x_6791_; uint8_t v_isShared_6792_; uint8_t v_isSharedCheck_6806_; 
v_a_6785_ = lean_ctor_get(v___x_6776_, 0);
lean_inc(v_a_6785_);
lean_dec_ref_known(v___x_6776_, 1);
v_snd_6786_ = lean_ctor_get(v_a_6785_, 1);
lean_inc(v_snd_6786_);
v_fst_6787_ = lean_ctor_get(v_a_6785_, 0);
lean_inc(v_fst_6787_);
lean_dec(v_a_6785_);
v_b_6788_ = lean_ctor_get(v_snd_6786_, 0);
v_pos_6789_ = lean_ctor_get(v_snd_6786_, 1);
v_isSharedCheck_6806_ = !lean_is_exclusive(v_snd_6786_);
if (v_isSharedCheck_6806_ == 0)
{
v___x_6791_ = v_snd_6786_;
v_isShared_6792_ = v_isSharedCheck_6806_;
goto v_resetjp_6790_;
}
else
{
lean_inc(v_pos_6789_);
lean_inc(v_b_6788_);
lean_dec(v_snd_6786_);
v___x_6791_ = lean_box(0);
v_isShared_6792_ = v_isSharedCheck_6806_;
goto v_resetjp_6790_;
}
v_resetjp_6790_:
{
lean_object* v___x_6793_; lean_object* v___x_6794_; uint8_t v___x_6795_; 
v___x_6793_ = lean_byte_array_size(v_b_6788_);
v___x_6794_ = lean_nat_add(v_pos_6789_, v___x_6443_);
v___x_6795_ = lean_nat_dec_lt(v___x_6793_, v___x_6794_);
if (v___x_6795_ == 0)
{
lean_object* v___x_6796_; lean_object* v___x_6798_; 
v___x_6796_ = lean_unsigned_to_nat(28u);
lean_inc(v___x_6794_);
lean_inc_ref(v_b_6788_);
if (v_isShared_6792_ == 0)
{
lean_ctor_set(v___x_6791_, 1, v___x_6794_);
v___x_6798_ = v___x_6791_;
goto v_reusejp_6797_;
}
else
{
lean_object* v_reuseFailAlloc_6804_; 
v_reuseFailAlloc_6804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6804_, 0, v_b_6788_);
lean_ctor_set(v_reuseFailAlloc_6804_, 1, v___x_6794_);
v___x_6798_ = v_reuseFailAlloc_6804_;
goto v_reusejp_6797_;
}
v_reusejp_6797_:
{
uint8_t v___x_6799_; 
v___x_6799_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6788_, v_pos_6789_);
if (v___x_6799_ == 0)
{
lean_object* v___x_6800_; lean_object* v___x_6801_; uint8_t v___x_6802_; 
v___x_6800_ = lean_box(v___x_6504_);
v___x_6801_ = l_outOfBounds___redArg(v___x_6800_);
lean_dec(v___x_6800_);
v___x_6802_ = lean_unbox(v___x_6801_);
lean_dec(v___x_6801_);
v___y_6728_ = v___x_6793_;
v___y_6729_ = v_pos_6789_;
v___y_6730_ = v___y_6753_;
v___y_6731_ = v___y_6754_;
v___y_6732_ = v_b_6788_;
v___y_6733_ = v___y_6755_;
v___y_6734_ = v___y_6756_;
v___y_6735_ = v_fst_6787_;
v___y_6736_ = v___x_6798_;
v___y_6737_ = v___y_6758_;
v___y_6738_ = v___y_6759_;
v___y_6739_ = v___x_6794_;
v___y_6740_ = v___y_6762_;
v___y_6741_ = v___x_6770_;
v___y_6742_ = v___y_6763_;
v___y_6743_ = v___x_6796_;
v___y_6744_ = v___x_6802_;
goto v___jp_6727_;
}
else
{
uint8_t v___x_6803_; 
v___x_6803_ = lean_byte_array_fget(v_b_6788_, v_pos_6789_);
v___y_6728_ = v___x_6793_;
v___y_6729_ = v_pos_6789_;
v___y_6730_ = v___y_6753_;
v___y_6731_ = v___y_6754_;
v___y_6732_ = v_b_6788_;
v___y_6733_ = v___y_6755_;
v___y_6734_ = v___y_6756_;
v___y_6735_ = v_fst_6787_;
v___y_6736_ = v___x_6798_;
v___y_6737_ = v___y_6758_;
v___y_6738_ = v___y_6759_;
v___y_6739_ = v___x_6794_;
v___y_6740_ = v___y_6762_;
v___y_6741_ = v___x_6770_;
v___y_6742_ = v___y_6763_;
v___y_6743_ = v___x_6796_;
v___y_6744_ = v___x_6803_;
goto v___jp_6727_;
}
}
}
else
{
lean_object* v___x_6805_; 
lean_dec(v___x_6794_);
lean_del_object(v___x_6791_);
lean_dec(v_pos_6789_);
lean_dec_ref(v_b_6788_);
lean_dec(v_fst_6787_);
lean_dec(v___x_6770_);
lean_dec(v___y_6762_);
lean_dec_ref(v___y_6758_);
lean_dec_ref(v___y_6756_);
lean_dec(v___y_6755_);
lean_dec(v___y_6753_);
v___x_6805_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__8));
return v___x_6805_;
}
}
}
}
else
{
lean_object* v___x_6807_; 
lean_dec(v___x_6770_);
lean_dec(v___y_6762_);
lean_dec_ref(v___y_6758_);
lean_dec_ref(v___y_6757_);
lean_dec_ref(v___y_6756_);
lean_dec(v___y_6755_);
lean_dec(v___y_6753_);
v___x_6807_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__11));
return v___x_6807_;
}
}
v___jp_6808_:
{
uint32_t v___x_6825_; uint32_t v___x_6826_; uint32_t v___x_6827_; lean_object* v___x_6828_; lean_object* v___x_6829_; uint8_t v___x_6830_; 
v___x_6825_ = lean_uint8_to_uint32(v___y_6824_);
v___x_6826_ = lean_uint32_shift_left(v___x_6825_, v___y_6821_);
v___x_6827_ = lean_uint32_lor(v___y_6822_, v___x_6826_);
v___x_6828_ = lean_unsigned_to_nat(3u);
v___x_6829_ = lean_nat_add(v___y_6812_, v___x_6828_);
lean_dec(v___y_6812_);
v___x_6830_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6817_, v___x_6829_);
if (v___x_6830_ == 0)
{
lean_object* v___x_6831_; lean_object* v___x_6832_; uint8_t v___x_6833_; 
lean_dec(v___x_6829_);
lean_dec_ref(v___y_6817_);
v___x_6831_ = lean_box(v___x_6504_);
v___x_6832_ = l_outOfBounds___redArg(v___x_6831_);
lean_dec(v___x_6831_);
v___x_6833_ = lean_unbox(v___x_6832_);
lean_dec(v___x_6832_);
v___y_6753_ = v___y_6809_;
v___y_6754_ = v___y_6810_;
v___y_6755_ = v___y_6811_;
v___y_6756_ = v___y_6813_;
v___y_6757_ = v___y_6814_;
v___y_6758_ = v___y_6815_;
v___y_6759_ = v___y_6816_;
v___y_6760_ = v___y_6818_;
v___y_6761_ = v___y_6819_;
v___y_6762_ = v___y_6820_;
v___y_6763_ = v___y_6821_;
v___y_6764_ = v___y_6823_;
v___y_6765_ = v___x_6827_;
v___y_6766_ = v___x_6833_;
goto v___jp_6752_;
}
else
{
uint8_t v___x_6834_; 
v___x_6834_ = lean_byte_array_fget(v___y_6817_, v___x_6829_);
lean_dec(v___x_6829_);
lean_dec_ref(v___y_6817_);
v___y_6753_ = v___y_6809_;
v___y_6754_ = v___y_6810_;
v___y_6755_ = v___y_6811_;
v___y_6756_ = v___y_6813_;
v___y_6757_ = v___y_6814_;
v___y_6758_ = v___y_6815_;
v___y_6759_ = v___y_6816_;
v___y_6760_ = v___y_6818_;
v___y_6761_ = v___y_6819_;
v___y_6762_ = v___y_6820_;
v___y_6763_ = v___y_6821_;
v___y_6764_ = v___y_6823_;
v___y_6765_ = v___x_6827_;
v___y_6766_ = v___x_6834_;
goto v___jp_6752_;
}
}
v___jp_6835_:
{
uint32_t v___x_6852_; uint32_t v___x_6853_; uint32_t v___x_6854_; lean_object* v___x_6855_; lean_object* v___x_6856_; uint8_t v___x_6857_; 
v___x_6852_ = lean_uint8_to_uint32(v___y_6851_);
v___x_6853_ = lean_uint32_shift_left(v___x_6852_, v___y_6837_);
v___x_6854_ = lean_uint32_lor(v___y_6838_, v___x_6853_);
v___x_6855_ = lean_unsigned_to_nat(2u);
v___x_6856_ = lean_nat_add(v___y_6840_, v___x_6855_);
v___x_6857_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6845_, v___x_6856_);
if (v___x_6857_ == 0)
{
lean_object* v___x_6858_; lean_object* v___x_6859_; uint8_t v___x_6860_; 
lean_dec(v___x_6856_);
v___x_6858_ = lean_box(v___x_6504_);
v___x_6859_ = l_outOfBounds___redArg(v___x_6858_);
lean_dec(v___x_6858_);
v___x_6860_ = lean_unbox(v___x_6859_);
lean_dec(v___x_6859_);
v___y_6809_ = v___y_6836_;
v___y_6810_ = v___y_6837_;
v___y_6811_ = v___y_6839_;
v___y_6812_ = v___y_6840_;
v___y_6813_ = v___y_6841_;
v___y_6814_ = v___y_6842_;
v___y_6815_ = v___y_6843_;
v___y_6816_ = v___y_6844_;
v___y_6817_ = v___y_6845_;
v___y_6818_ = v___y_6846_;
v___y_6819_ = v___y_6847_;
v___y_6820_ = v___y_6848_;
v___y_6821_ = v___y_6849_;
v___y_6822_ = v___x_6854_;
v___y_6823_ = v___y_6850_;
v___y_6824_ = v___x_6860_;
goto v___jp_6808_;
}
else
{
uint8_t v___x_6861_; 
v___x_6861_ = lean_byte_array_fget(v___y_6845_, v___x_6856_);
lean_dec(v___x_6856_);
v___y_6809_ = v___y_6836_;
v___y_6810_ = v___y_6837_;
v___y_6811_ = v___y_6839_;
v___y_6812_ = v___y_6840_;
v___y_6813_ = v___y_6841_;
v___y_6814_ = v___y_6842_;
v___y_6815_ = v___y_6843_;
v___y_6816_ = v___y_6844_;
v___y_6817_ = v___y_6845_;
v___y_6818_ = v___y_6846_;
v___y_6819_ = v___y_6847_;
v___y_6820_ = v___y_6848_;
v___y_6821_ = v___y_6849_;
v___y_6822_ = v___x_6854_;
v___y_6823_ = v___y_6850_;
v___y_6824_ = v___x_6861_;
goto v___jp_6808_;
}
}
v___jp_6862_:
{
uint32_t v___x_6878_; lean_object* v___x_6879_; uint8_t v___x_6880_; 
v___x_6878_ = lean_uint8_to_uint32(v___y_6877_);
v___x_6879_ = lean_nat_add(v___y_6866_, v___y_6865_);
v___x_6880_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6871_, v___x_6879_);
if (v___x_6880_ == 0)
{
lean_object* v___x_6881_; lean_object* v___x_6882_; uint8_t v___x_6883_; 
lean_dec(v___x_6879_);
v___x_6881_ = lean_box(v___x_6504_);
v___x_6882_ = l_outOfBounds___redArg(v___x_6881_);
lean_dec(v___x_6881_);
v___x_6883_ = lean_unbox(v___x_6882_);
lean_dec(v___x_6882_);
v___y_6836_ = v___y_6863_;
v___y_6837_ = v___y_6864_;
v___y_6838_ = v___x_6878_;
v___y_6839_ = v___y_6865_;
v___y_6840_ = v___y_6866_;
v___y_6841_ = v___y_6867_;
v___y_6842_ = v___y_6868_;
v___y_6843_ = v___y_6869_;
v___y_6844_ = v___y_6870_;
v___y_6845_ = v___y_6871_;
v___y_6846_ = v___y_6872_;
v___y_6847_ = v___y_6873_;
v___y_6848_ = v___y_6874_;
v___y_6849_ = v___y_6875_;
v___y_6850_ = v___y_6876_;
v___y_6851_ = v___x_6883_;
goto v___jp_6835_;
}
else
{
uint8_t v___x_6884_; 
v___x_6884_ = lean_byte_array_fget(v___y_6871_, v___x_6879_);
lean_dec(v___x_6879_);
v___y_6836_ = v___y_6863_;
v___y_6837_ = v___y_6864_;
v___y_6838_ = v___x_6878_;
v___y_6839_ = v___y_6865_;
v___y_6840_ = v___y_6866_;
v___y_6841_ = v___y_6867_;
v___y_6842_ = v___y_6868_;
v___y_6843_ = v___y_6869_;
v___y_6844_ = v___y_6870_;
v___y_6845_ = v___y_6871_;
v___y_6846_ = v___y_6872_;
v___y_6847_ = v___y_6873_;
v___y_6848_ = v___y_6874_;
v___y_6849_ = v___y_6875_;
v___y_6850_ = v___y_6876_;
v___y_6851_ = v___x_6884_;
goto v___jp_6835_;
}
}
v___jp_6885_:
{
uint32_t v___x_6899_; uint32_t v___x_6900_; uint32_t v___x_6901_; lean_object* v___x_6902_; lean_object* v___x_6903_; lean_object* v___x_6904_; uint8_t v___x_6905_; 
v___x_6899_ = lean_uint8_to_uint32(v___y_6898_);
v___x_6900_ = lean_uint32_shift_left(v___x_6899_, v___y_6892_);
v___x_6901_ = lean_uint32_lor(v___y_6888_, v___x_6900_);
v___x_6902_ = lean_uint32_to_nat(v___x_6901_);
v___x_6903_ = lean_nat_mul(v___x_6902_, v___y_6893_);
v___x_6904_ = lean_nat_add(v___y_6890_, v___x_6903_);
lean_dec(v___x_6903_);
lean_dec(v___y_6890_);
v___x_6905_ = lean_nat_dec_lt(v___y_6887_, v___x_6904_);
lean_dec(v___x_6904_);
lean_dec(v___y_6887_);
if (v___x_6905_ == 0)
{
lean_object* v___x_6906_; lean_object* v___x_6907_; lean_object* v___x_6908_; 
v___x_6906_ = lean_mk_empty_array_with_capacity(v___x_6902_);
lean_inc(v___y_6895_);
lean_inc_n(v___y_6889_, 2);
v___x_6907_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6907_, 0, v___y_6889_);
lean_ctor_set(v___x_6907_, 1, v___x_6902_);
lean_ctor_set(v___x_6907_, 2, v___y_6895_);
v___x_6908_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v___y_6886_, v___x_6907_, v___x_6906_, v___y_6889_, v___y_6894_);
lean_dec_ref_known(v___x_6907_, 3);
if (lean_obj_tag(v___x_6908_) == 0)
{
lean_object* v_a_6909_; lean_object* v___x_6911_; uint8_t v_isShared_6912_; uint8_t v_isSharedCheck_6916_; 
lean_dec(v___y_6896_);
lean_dec(v___y_6895_);
lean_dec(v___y_6889_);
lean_dec_ref(v___y_6886_);
v_a_6909_ = lean_ctor_get(v___x_6908_, 0);
v_isSharedCheck_6916_ = !lean_is_exclusive(v___x_6908_);
if (v_isSharedCheck_6916_ == 0)
{
v___x_6911_ = v___x_6908_;
v_isShared_6912_ = v_isSharedCheck_6916_;
goto v_resetjp_6910_;
}
else
{
lean_inc(v_a_6909_);
lean_dec(v___x_6908_);
v___x_6911_ = lean_box(0);
v_isShared_6912_ = v_isSharedCheck_6916_;
goto v_resetjp_6910_;
}
v_resetjp_6910_:
{
lean_object* v___x_6914_; 
if (v_isShared_6912_ == 0)
{
v___x_6914_ = v___x_6911_;
goto v_reusejp_6913_;
}
else
{
lean_object* v_reuseFailAlloc_6915_; 
v_reuseFailAlloc_6915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6915_, 0, v_a_6909_);
v___x_6914_ = v_reuseFailAlloc_6915_;
goto v_reusejp_6913_;
}
v_reusejp_6913_:
{
return v___x_6914_;
}
}
}
else
{
lean_object* v_a_6917_; lean_object* v_snd_6918_; lean_object* v_fst_6919_; lean_object* v_b_6920_; lean_object* v_pos_6921_; lean_object* v___x_6923_; uint8_t v_isShared_6924_; uint8_t v_isSharedCheck_6938_; 
v_a_6917_ = lean_ctor_get(v___x_6908_, 0);
lean_inc(v_a_6917_);
lean_dec_ref_known(v___x_6908_, 1);
v_snd_6918_ = lean_ctor_get(v_a_6917_, 1);
lean_inc(v_snd_6918_);
v_fst_6919_ = lean_ctor_get(v_a_6917_, 0);
lean_inc(v_fst_6919_);
lean_dec(v_a_6917_);
v_b_6920_ = lean_ctor_get(v_snd_6918_, 0);
v_pos_6921_ = lean_ctor_get(v_snd_6918_, 1);
v_isSharedCheck_6938_ = !lean_is_exclusive(v_snd_6918_);
if (v_isSharedCheck_6938_ == 0)
{
v___x_6923_ = v_snd_6918_;
v_isShared_6924_ = v_isSharedCheck_6938_;
goto v_resetjp_6922_;
}
else
{
lean_inc(v_pos_6921_);
lean_inc(v_b_6920_);
lean_dec(v_snd_6918_);
v___x_6923_ = lean_box(0);
v_isShared_6924_ = v_isSharedCheck_6938_;
goto v_resetjp_6922_;
}
v_resetjp_6922_:
{
lean_object* v___x_6925_; lean_object* v___x_6926_; uint8_t v___x_6927_; 
v___x_6925_ = lean_byte_array_size(v_b_6920_);
v___x_6926_ = lean_nat_add(v_pos_6921_, v___x_6443_);
v___x_6927_ = lean_nat_dec_lt(v___x_6925_, v___x_6926_);
if (v___x_6927_ == 0)
{
lean_object* v___x_6928_; lean_object* v___x_6930_; 
v___x_6928_ = lean_unsigned_to_nat(12u);
lean_inc(v___x_6926_);
lean_inc_ref(v_b_6920_);
if (v_isShared_6924_ == 0)
{
lean_ctor_set(v___x_6923_, 1, v___x_6926_);
v___x_6930_ = v___x_6923_;
goto v_reusejp_6929_;
}
else
{
lean_object* v_reuseFailAlloc_6936_; 
v_reuseFailAlloc_6936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6936_, 0, v_b_6920_);
lean_ctor_set(v_reuseFailAlloc_6936_, 1, v___x_6926_);
v___x_6930_ = v_reuseFailAlloc_6936_;
goto v_reusejp_6929_;
}
v_reusejp_6929_:
{
uint8_t v___x_6931_; 
v___x_6931_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6920_, v_pos_6921_);
if (v___x_6931_ == 0)
{
lean_object* v___x_6932_; lean_object* v___x_6933_; uint8_t v___x_6934_; 
v___x_6932_ = lean_box(v___x_6504_);
v___x_6933_ = l_outOfBounds___redArg(v___x_6932_);
lean_dec(v___x_6932_);
v___x_6934_ = lean_unbox(v___x_6933_);
lean_dec(v___x_6933_);
v___y_6863_ = v___y_6889_;
v___y_6864_ = v___y_6891_;
v___y_6865_ = v___y_6895_;
v___y_6866_ = v_pos_6921_;
v___y_6867_ = v___y_6886_;
v___y_6868_ = v___x_6930_;
v___y_6869_ = v_fst_6919_;
v___y_6870_ = v___y_6892_;
v___y_6871_ = v_b_6920_;
v___y_6872_ = v___x_6928_;
v___y_6873_ = v___x_6925_;
v___y_6874_ = v___y_6896_;
v___y_6875_ = v___y_6897_;
v___y_6876_ = v___x_6926_;
v___y_6877_ = v___x_6934_;
goto v___jp_6862_;
}
else
{
uint8_t v___x_6935_; 
v___x_6935_ = lean_byte_array_fget(v_b_6920_, v_pos_6921_);
v___y_6863_ = v___y_6889_;
v___y_6864_ = v___y_6891_;
v___y_6865_ = v___y_6895_;
v___y_6866_ = v_pos_6921_;
v___y_6867_ = v___y_6886_;
v___y_6868_ = v___x_6930_;
v___y_6869_ = v_fst_6919_;
v___y_6870_ = v___y_6892_;
v___y_6871_ = v_b_6920_;
v___y_6872_ = v___x_6928_;
v___y_6873_ = v___x_6925_;
v___y_6874_ = v___y_6896_;
v___y_6875_ = v___y_6897_;
v___y_6876_ = v___x_6926_;
v___y_6877_ = v___x_6935_;
goto v___jp_6862_;
}
}
}
else
{
lean_object* v___x_6937_; 
lean_dec(v___x_6926_);
lean_del_object(v___x_6923_);
lean_dec(v_pos_6921_);
lean_dec_ref(v_b_6920_);
lean_dec(v_fst_6919_);
lean_dec(v___y_6896_);
lean_dec(v___y_6895_);
lean_dec(v___y_6889_);
lean_dec_ref(v___y_6886_);
v___x_6937_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__11));
return v___x_6937_;
}
}
}
}
else
{
lean_object* v___x_6939_; 
lean_dec(v___x_6902_);
lean_dec(v___y_6896_);
lean_dec(v___y_6895_);
lean_dec_ref(v___y_6894_);
lean_dec(v___y_6889_);
lean_dec_ref(v___y_6886_);
v___x_6939_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__14));
return v___x_6939_;
}
}
v___jp_6940_:
{
uint32_t v___x_6956_; uint32_t v___x_6957_; uint32_t v___x_6958_; lean_object* v___x_6959_; lean_object* v___x_6960_; uint8_t v___x_6961_; 
v___x_6956_ = lean_uint8_to_uint32(v___y_6955_);
v___x_6957_ = lean_uint32_shift_left(v___x_6956_, v___y_6954_);
v___x_6958_ = lean_uint32_lor(v___y_6952_, v___x_6957_);
v___x_6959_ = lean_unsigned_to_nat(3u);
v___x_6960_ = lean_nat_add(v___y_6951_, v___x_6959_);
lean_dec(v___y_6951_);
v___x_6961_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6948_, v___x_6960_);
if (v___x_6961_ == 0)
{
lean_object* v___x_6962_; lean_object* v___x_6963_; uint8_t v___x_6964_; 
lean_dec(v___x_6960_);
lean_dec_ref(v___y_6948_);
v___x_6962_ = lean_box(v___x_6504_);
v___x_6963_ = l_outOfBounds___redArg(v___x_6962_);
lean_dec(v___x_6962_);
v___x_6964_ = lean_unbox(v___x_6963_);
lean_dec(v___x_6963_);
v___y_6886_ = v___y_6947_;
v___y_6887_ = v___y_6941_;
v___y_6888_ = v___x_6958_;
v___y_6889_ = v___y_6942_;
v___y_6890_ = v___y_6943_;
v___y_6891_ = v___y_6944_;
v___y_6892_ = v___y_6949_;
v___y_6893_ = v___y_6950_;
v___y_6894_ = v___y_6945_;
v___y_6895_ = v___y_6946_;
v___y_6896_ = v___y_6953_;
v___y_6897_ = v___y_6954_;
v___y_6898_ = v___x_6964_;
goto v___jp_6885_;
}
else
{
uint8_t v___x_6965_; 
v___x_6965_ = lean_byte_array_fget(v___y_6948_, v___x_6960_);
lean_dec(v___x_6960_);
lean_dec_ref(v___y_6948_);
v___y_6886_ = v___y_6947_;
v___y_6887_ = v___y_6941_;
v___y_6888_ = v___x_6958_;
v___y_6889_ = v___y_6942_;
v___y_6890_ = v___y_6943_;
v___y_6891_ = v___y_6944_;
v___y_6892_ = v___y_6949_;
v___y_6893_ = v___y_6950_;
v___y_6894_ = v___y_6945_;
v___y_6895_ = v___y_6946_;
v___y_6896_ = v___y_6953_;
v___y_6897_ = v___y_6954_;
v___y_6898_ = v___x_6965_;
goto v___jp_6885_;
}
}
v___jp_6966_:
{
uint32_t v___x_6982_; uint32_t v___x_6983_; uint32_t v___x_6984_; lean_object* v___x_6985_; lean_object* v___x_6986_; uint8_t v___x_6987_; 
v___x_6982_ = lean_uint8_to_uint32(v___y_6981_);
v___x_6983_ = lean_uint32_shift_left(v___x_6982_, v___y_6971_);
v___x_6984_ = lean_uint32_lor(v___y_6968_, v___x_6983_);
v___x_6985_ = lean_unsigned_to_nat(2u);
v___x_6986_ = lean_nat_add(v___y_6978_, v___x_6985_);
v___x_6987_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_6975_, v___x_6986_);
if (v___x_6987_ == 0)
{
lean_object* v___x_6988_; lean_object* v___x_6989_; uint8_t v___x_6990_; 
lean_dec(v___x_6986_);
v___x_6988_ = lean_box(v___x_6504_);
v___x_6989_ = l_outOfBounds___redArg(v___x_6988_);
lean_dec(v___x_6988_);
v___x_6990_ = lean_unbox(v___x_6989_);
lean_dec(v___x_6989_);
v___y_6941_ = v___y_6967_;
v___y_6942_ = v___y_6969_;
v___y_6943_ = v___y_6970_;
v___y_6944_ = v___y_6971_;
v___y_6945_ = v___y_6972_;
v___y_6946_ = v___y_6973_;
v___y_6947_ = v___y_6974_;
v___y_6948_ = v___y_6975_;
v___y_6949_ = v___y_6976_;
v___y_6950_ = v___y_6977_;
v___y_6951_ = v___y_6978_;
v___y_6952_ = v___x_6984_;
v___y_6953_ = v___y_6979_;
v___y_6954_ = v___y_6980_;
v___y_6955_ = v___x_6990_;
goto v___jp_6940_;
}
else
{
uint8_t v___x_6991_; 
v___x_6991_ = lean_byte_array_fget(v___y_6975_, v___x_6986_);
lean_dec(v___x_6986_);
v___y_6941_ = v___y_6967_;
v___y_6942_ = v___y_6969_;
v___y_6943_ = v___y_6970_;
v___y_6944_ = v___y_6971_;
v___y_6945_ = v___y_6972_;
v___y_6946_ = v___y_6973_;
v___y_6947_ = v___y_6974_;
v___y_6948_ = v___y_6975_;
v___y_6949_ = v___y_6976_;
v___y_6950_ = v___y_6977_;
v___y_6951_ = v___y_6978_;
v___y_6952_ = v___x_6984_;
v___y_6953_ = v___y_6979_;
v___y_6954_ = v___y_6980_;
v___y_6955_ = v___x_6991_;
goto v___jp_6940_;
}
}
v___jp_6992_:
{
uint32_t v___x_7007_; lean_object* v___x_7008_; uint8_t v___x_7009_; 
v___x_7007_ = lean_uint8_to_uint32(v___y_7006_);
v___x_7008_ = lean_nat_add(v___y_7003_, v___y_6998_);
v___x_7009_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_7000_, v___x_7008_);
if (v___x_7009_ == 0)
{
lean_object* v___x_7010_; lean_object* v___x_7011_; uint8_t v___x_7012_; 
lean_dec(v___x_7008_);
v___x_7010_ = lean_box(v___x_6504_);
v___x_7011_ = l_outOfBounds___redArg(v___x_7010_);
lean_dec(v___x_7010_);
v___x_7012_ = lean_unbox(v___x_7011_);
lean_dec(v___x_7011_);
v___y_6967_ = v___y_6993_;
v___y_6968_ = v___x_7007_;
v___y_6969_ = v___y_6994_;
v___y_6970_ = v___y_6995_;
v___y_6971_ = v___y_6996_;
v___y_6972_ = v___y_6997_;
v___y_6973_ = v___y_6998_;
v___y_6974_ = v___y_6999_;
v___y_6975_ = v___y_7000_;
v___y_6976_ = v___y_7001_;
v___y_6977_ = v___y_7002_;
v___y_6978_ = v___y_7003_;
v___y_6979_ = v___y_7004_;
v___y_6980_ = v___y_7005_;
v___y_6981_ = v___x_7012_;
goto v___jp_6966_;
}
else
{
uint8_t v___x_7013_; 
v___x_7013_ = lean_byte_array_fget(v___y_7000_, v___x_7008_);
lean_dec(v___x_7008_);
v___y_6967_ = v___y_6993_;
v___y_6968_ = v___x_7007_;
v___y_6969_ = v___y_6994_;
v___y_6970_ = v___y_6995_;
v___y_6971_ = v___y_6996_;
v___y_6972_ = v___y_6997_;
v___y_6973_ = v___y_6998_;
v___y_6974_ = v___y_6999_;
v___y_6975_ = v___y_7000_;
v___y_6976_ = v___y_7001_;
v___y_6977_ = v___y_7002_;
v___y_6978_ = v___y_7003_;
v___y_6979_ = v___y_7004_;
v___y_6980_ = v___y_7005_;
v___y_6981_ = v___x_7013_;
goto v___jp_6966_;
}
}
v___jp_7014_:
{
uint32_t v___x_7026_; uint32_t v___x_7027_; uint32_t v___x_7028_; lean_object* v___x_7029_; lean_object* v___x_7030_; uint8_t v___x_7031_; 
v___x_7026_ = lean_uint8_to_uint32(v___y_7025_);
v___x_7027_ = lean_uint32_shift_left(v___x_7026_, v___y_7020_);
v___x_7028_ = lean_uint32_lor(v___y_7024_, v___x_7027_);
v___x_7029_ = lean_uint32_to_nat(v___x_7028_);
v___x_7030_ = lean_array_get_size(v___y_7016_);
v___x_7031_ = lean_nat_dec_lt(v___x_7029_, v___x_7030_);
if (v___x_7031_ == 0)
{
lean_object* v___x_7032_; lean_object* v___x_7033_; lean_object* v___x_7034_; lean_object* v___x_7035_; lean_object* v___x_7036_; 
lean_dec(v___y_7022_);
lean_dec(v___y_7021_);
lean_dec_ref(v___y_7018_);
lean_dec(v___y_7017_);
lean_dec_ref(v___y_7016_);
lean_dec(v___y_7015_);
v___x_7032_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__15));
v___x_7033_ = l_Nat_reprFast(v___x_7029_);
lean_dec(v___x_7029_);
v___x_7034_ = lean_string_append(v___x_7032_, v___x_7033_);
lean_dec_ref(v___x_7033_);
v___x_7035_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_7035_, 0, v___x_7034_);
v___x_7036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7036_, 0, v___x_7035_);
return v___x_7036_;
}
else
{
lean_object* v___x_7037_; uint8_t v___x_7038_; 
v___x_7037_ = lean_nat_add(v___y_7021_, v___x_6443_);
v___x_7038_ = lean_nat_dec_lt(v___y_7015_, v___x_7037_);
if (v___x_7038_ == 0)
{
lean_object* v___x_7039_; lean_object* v___x_7040_; lean_object* v___x_7041_; lean_object* v___x_7042_; uint8_t v___x_7043_; 
v___x_7039_ = lean_array_fget_borrowed(v___y_7016_, v___x_7029_);
lean_dec(v___x_7029_);
lean_inc(v___x_7039_);
v___x_7040_ = l_String_toName(v___x_7039_);
v___x_7041_ = lean_unsigned_to_nat(8u);
lean_inc(v___x_7037_);
lean_inc_ref(v___y_7018_);
v___x_7042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7042_, 0, v___y_7018_);
lean_ctor_set(v___x_7042_, 1, v___x_7037_);
v___x_7043_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_7018_, v___y_7021_);
if (v___x_7043_ == 0)
{
lean_object* v___x_7044_; lean_object* v___x_7045_; uint8_t v___x_7046_; 
v___x_7044_ = lean_box(v___x_6504_);
v___x_7045_ = l_outOfBounds___redArg(v___x_7044_);
lean_dec(v___x_7044_);
v___x_7046_ = lean_unbox(v___x_7045_);
lean_dec(v___x_7045_);
v___y_6993_ = v___y_7015_;
v___y_6994_ = v___y_7017_;
v___y_6995_ = v___x_7037_;
v___y_6996_ = v___y_7019_;
v___y_6997_ = v___x_7042_;
v___y_6998_ = v___y_7022_;
v___y_6999_ = v___y_7016_;
v___y_7000_ = v___y_7018_;
v___y_7001_ = v___y_7020_;
v___y_7002_ = v___x_7041_;
v___y_7003_ = v___y_7021_;
v___y_7004_ = v___x_7040_;
v___y_7005_ = v___y_7023_;
v___y_7006_ = v___x_7046_;
goto v___jp_6992_;
}
else
{
uint8_t v___x_7047_; 
v___x_7047_ = lean_byte_array_fget(v___y_7018_, v___y_7021_);
v___y_6993_ = v___y_7015_;
v___y_6994_ = v___y_7017_;
v___y_6995_ = v___x_7037_;
v___y_6996_ = v___y_7019_;
v___y_6997_ = v___x_7042_;
v___y_6998_ = v___y_7022_;
v___y_6999_ = v___y_7016_;
v___y_7000_ = v___y_7018_;
v___y_7001_ = v___y_7020_;
v___y_7002_ = v___x_7041_;
v___y_7003_ = v___y_7021_;
v___y_7004_ = v___x_7040_;
v___y_7005_ = v___y_7023_;
v___y_7006_ = v___x_7047_;
goto v___jp_6992_;
}
}
else
{
lean_object* v___x_7048_; 
lean_dec(v___x_7037_);
lean_dec(v___x_7029_);
lean_dec(v___y_7022_);
lean_dec(v___y_7021_);
lean_dec_ref(v___y_7018_);
lean_dec(v___y_7017_);
lean_dec_ref(v___y_7016_);
lean_dec(v___y_7015_);
v___x_7048_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__14));
return v___x_7048_;
}
}
}
v___jp_7049_:
{
uint32_t v___x_7062_; uint32_t v___x_7063_; uint32_t v___x_7064_; lean_object* v___x_7065_; lean_object* v___x_7066_; uint8_t v___x_7067_; 
v___x_7062_ = lean_uint8_to_uint32(v___y_7061_);
v___x_7063_ = lean_uint32_shift_left(v___x_7062_, v___y_7059_);
v___x_7064_ = lean_uint32_lor(v___y_7060_, v___x_7063_);
v___x_7065_ = lean_unsigned_to_nat(3u);
v___x_7066_ = lean_nat_add(v___y_7052_, v___x_7065_);
lean_dec(v___y_7052_);
v___x_7067_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_7054_, v___x_7066_);
if (v___x_7067_ == 0)
{
lean_object* v___x_7068_; lean_object* v___x_7069_; uint8_t v___x_7070_; 
lean_dec(v___x_7066_);
v___x_7068_ = lean_box(v___x_6504_);
v___x_7069_ = l_outOfBounds___redArg(v___x_7068_);
lean_dec(v___x_7068_);
v___x_7070_ = lean_unbox(v___x_7069_);
lean_dec(v___x_7069_);
v___y_7015_ = v___y_7051_;
v___y_7016_ = v___y_7050_;
v___y_7017_ = v___y_7053_;
v___y_7018_ = v___y_7054_;
v___y_7019_ = v___y_7055_;
v___y_7020_ = v___y_7056_;
v___y_7021_ = v___y_7057_;
v___y_7022_ = v___y_7058_;
v___y_7023_ = v___y_7059_;
v___y_7024_ = v___x_7064_;
v___y_7025_ = v___x_7070_;
goto v___jp_7014_;
}
else
{
uint8_t v___x_7071_; 
v___x_7071_ = lean_byte_array_fget(v___y_7054_, v___x_7066_);
lean_dec(v___x_7066_);
v___y_7015_ = v___y_7051_;
v___y_7016_ = v___y_7050_;
v___y_7017_ = v___y_7053_;
v___y_7018_ = v___y_7054_;
v___y_7019_ = v___y_7055_;
v___y_7020_ = v___y_7056_;
v___y_7021_ = v___y_7057_;
v___y_7022_ = v___y_7058_;
v___y_7023_ = v___y_7059_;
v___y_7024_ = v___x_7064_;
v___y_7025_ = v___x_7071_;
goto v___jp_7014_;
}
}
v___jp_7072_:
{
uint32_t v___x_7085_; uint32_t v___x_7086_; uint32_t v___x_7087_; lean_object* v___x_7088_; lean_object* v___x_7089_; uint8_t v___x_7090_; 
v___x_7085_ = lean_uint8_to_uint32(v___y_7084_);
v___x_7086_ = lean_uint32_shift_left(v___x_7085_, v___y_7078_);
v___x_7087_ = lean_uint32_lor(v___y_7082_, v___x_7086_);
v___x_7088_ = lean_unsigned_to_nat(2u);
v___x_7089_ = lean_nat_add(v___y_7076_, v___x_7088_);
v___x_7090_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_7077_, v___x_7089_);
if (v___x_7090_ == 0)
{
lean_object* v___x_7091_; lean_object* v___x_7092_; uint8_t v___x_7093_; 
lean_dec(v___x_7089_);
v___x_7091_ = lean_box(v___x_6504_);
v___x_7092_ = l_outOfBounds___redArg(v___x_7091_);
lean_dec(v___x_7091_);
v___x_7093_ = lean_unbox(v___x_7092_);
lean_dec(v___x_7092_);
v___y_7050_ = v___y_7074_;
v___y_7051_ = v___y_7073_;
v___y_7052_ = v___y_7076_;
v___y_7053_ = v___y_7075_;
v___y_7054_ = v___y_7077_;
v___y_7055_ = v___y_7078_;
v___y_7056_ = v___y_7079_;
v___y_7057_ = v___y_7080_;
v___y_7058_ = v___y_7081_;
v___y_7059_ = v___y_7083_;
v___y_7060_ = v___x_7087_;
v___y_7061_ = v___x_7093_;
goto v___jp_7049_;
}
else
{
uint8_t v___x_7094_; 
v___x_7094_ = lean_byte_array_fget(v___y_7077_, v___x_7089_);
lean_dec(v___x_7089_);
v___y_7050_ = v___y_7074_;
v___y_7051_ = v___y_7073_;
v___y_7052_ = v___y_7076_;
v___y_7053_ = v___y_7075_;
v___y_7054_ = v___y_7077_;
v___y_7055_ = v___y_7078_;
v___y_7056_ = v___y_7079_;
v___y_7057_ = v___y_7080_;
v___y_7058_ = v___y_7081_;
v___y_7059_ = v___y_7083_;
v___y_7060_ = v___x_7087_;
v___y_7061_ = v___x_7094_;
goto v___jp_7049_;
}
}
v___jp_7095_:
{
uint32_t v___x_7107_; lean_object* v___x_7108_; uint8_t v___x_7109_; 
v___x_7107_ = lean_uint8_to_uint32(v___y_7106_);
v___x_7108_ = lean_nat_add(v___y_7098_, v___y_7104_);
v___x_7109_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v___y_7100_, v___x_7108_);
if (v___x_7109_ == 0)
{
lean_object* v___x_7110_; lean_object* v___x_7111_; uint8_t v___x_7112_; 
lean_dec(v___x_7108_);
v___x_7110_ = lean_box(v___x_6504_);
v___x_7111_ = l_outOfBounds___redArg(v___x_7110_);
lean_dec(v___x_7110_);
v___x_7112_ = lean_unbox(v___x_7111_);
lean_dec(v___x_7111_);
v___y_7073_ = v___y_7097_;
v___y_7074_ = v___y_7096_;
v___y_7075_ = v___y_7099_;
v___y_7076_ = v___y_7098_;
v___y_7077_ = v___y_7100_;
v___y_7078_ = v___y_7101_;
v___y_7079_ = v___y_7102_;
v___y_7080_ = v___y_7103_;
v___y_7081_ = v___y_7104_;
v___y_7082_ = v___x_7107_;
v___y_7083_ = v___y_7105_;
v___y_7084_ = v___x_7112_;
goto v___jp_7072_;
}
else
{
uint8_t v___x_7113_; 
v___x_7113_ = lean_byte_array_fget(v___y_7100_, v___x_7108_);
lean_dec(v___x_7108_);
v___y_7073_ = v___y_7097_;
v___y_7074_ = v___y_7096_;
v___y_7075_ = v___y_7099_;
v___y_7076_ = v___y_7098_;
v___y_7077_ = v___y_7100_;
v___y_7078_ = v___y_7101_;
v___y_7079_ = v___y_7102_;
v___y_7080_ = v___y_7103_;
v___y_7081_ = v___y_7104_;
v___y_7082_ = v___x_7107_;
v___y_7083_ = v___y_7105_;
v___y_7084_ = v___x_7113_;
goto v___jp_7072_;
}
}
v___jp_7114_:
{
uint32_t v___x_7119_; uint32_t v___x_7120_; uint32_t v___x_7121_; uint32_t v___x_7122_; lean_object* v___x_7123_; lean_object* v___x_7124_; lean_object* v___x_7125_; uint8_t v___x_7126_; 
v___x_7119_ = lean_uint8_to_uint32(v___y_7118_);
v___x_7120_ = 24;
v___x_7121_ = lean_uint32_shift_left(v___x_7119_, v___x_7120_);
v___x_7122_ = lean_uint32_lor(v___y_7116_, v___x_7121_);
v___x_7123_ = lean_uint32_to_nat(v___x_7122_);
v___x_7124_ = lean_nat_mul(v___x_7123_, v___x_6443_);
v___x_7125_ = lean_nat_add(v___x_6445_, v___x_7124_);
lean_dec(v___x_7124_);
lean_dec(v___x_6445_);
v___x_7126_ = lean_nat_dec_lt(v___x_6444_, v___x_7125_);
lean_dec(v___x_7125_);
if (v___x_7126_ == 0)
{
lean_object* v___x_7127_; lean_object* v___x_7128_; lean_object* v___x_7129_; lean_object* v___x_7130_; lean_object* v___x_7131_; 
v___x_7127_ = lean_mk_empty_array_with_capacity(v___x_7123_);
v___x_7128_ = lean_unsigned_to_nat(0u);
v___x_7129_ = lean_unsigned_to_nat(1u);
v___x_7130_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_7130_, 0, v___x_7128_);
lean_ctor_set(v___x_7130_, 1, v___x_7123_);
lean_ctor_set(v___x_7130_, 2, v___x_7129_);
v___x_7131_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v___x_7130_, v___x_7127_, v___x_7128_, v___x_6503_);
lean_dec_ref_known(v___x_7130_, 3);
if (lean_obj_tag(v___x_7131_) == 0)
{
lean_object* v_a_7132_; lean_object* v___x_7134_; uint8_t v_isShared_7135_; uint8_t v_isSharedCheck_7139_; 
v_a_7132_ = lean_ctor_get(v___x_7131_, 0);
v_isSharedCheck_7139_ = !lean_is_exclusive(v___x_7131_);
if (v_isSharedCheck_7139_ == 0)
{
v___x_7134_ = v___x_7131_;
v_isShared_7135_ = v_isSharedCheck_7139_;
goto v_resetjp_7133_;
}
else
{
lean_inc(v_a_7132_);
lean_dec(v___x_7131_);
v___x_7134_ = lean_box(0);
v_isShared_7135_ = v_isSharedCheck_7139_;
goto v_resetjp_7133_;
}
v_resetjp_7133_:
{
lean_object* v___x_7137_; 
if (v_isShared_7135_ == 0)
{
v___x_7137_ = v___x_7134_;
goto v_reusejp_7136_;
}
else
{
lean_object* v_reuseFailAlloc_7138_; 
v_reuseFailAlloc_7138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7138_, 0, v_a_7132_);
v___x_7137_ = v_reuseFailAlloc_7138_;
goto v_reusejp_7136_;
}
v_reusejp_7136_:
{
return v___x_7137_;
}
}
}
else
{
lean_object* v_a_7140_; lean_object* v_snd_7141_; lean_object* v_fst_7142_; lean_object* v_b_7143_; lean_object* v_pos_7144_; lean_object* v___x_7145_; lean_object* v___x_7146_; uint8_t v___x_7147_; 
v_a_7140_ = lean_ctor_get(v___x_7131_, 0);
lean_inc(v_a_7140_);
lean_dec_ref_known(v___x_7131_, 1);
v_snd_7141_ = lean_ctor_get(v_a_7140_, 1);
lean_inc(v_snd_7141_);
v_fst_7142_ = lean_ctor_get(v_a_7140_, 0);
lean_inc(v_fst_7142_);
lean_dec(v_a_7140_);
v_b_7143_ = lean_ctor_get(v_snd_7141_, 0);
lean_inc_ref(v_b_7143_);
v_pos_7144_ = lean_ctor_get(v_snd_7141_, 1);
lean_inc(v_pos_7144_);
lean_dec(v_snd_7141_);
v___x_7145_ = lean_byte_array_size(v_b_7143_);
v___x_7146_ = lean_nat_add(v_pos_7144_, v___x_6443_);
v___x_7147_ = lean_nat_dec_lt(v___x_7145_, v___x_7146_);
if (v___x_7147_ == 0)
{
uint8_t v___x_7148_; 
v___x_7148_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_7143_, v_pos_7144_);
if (v___x_7148_ == 0)
{
lean_object* v___x_7149_; lean_object* v___x_7150_; uint8_t v___x_7151_; 
v___x_7149_ = lean_box(v___x_6504_);
v___x_7150_ = l_outOfBounds___redArg(v___x_7149_);
lean_dec(v___x_7149_);
v___x_7151_ = lean_unbox(v___x_7150_);
lean_dec(v___x_7150_);
v___y_7096_ = v_fst_7142_;
v___y_7097_ = v___x_7145_;
v___y_7098_ = v_pos_7144_;
v___y_7099_ = v___x_7128_;
v___y_7100_ = v_b_7143_;
v___y_7101_ = v___y_7115_;
v___y_7102_ = v___x_7120_;
v___y_7103_ = v___x_7146_;
v___y_7104_ = v___x_7129_;
v___y_7105_ = v___y_7117_;
v___y_7106_ = v___x_7151_;
goto v___jp_7095_;
}
else
{
uint8_t v___x_7152_; 
v___x_7152_ = lean_byte_array_fget(v_b_7143_, v_pos_7144_);
v___y_7096_ = v_fst_7142_;
v___y_7097_ = v___x_7145_;
v___y_7098_ = v_pos_7144_;
v___y_7099_ = v___x_7128_;
v___y_7100_ = v_b_7143_;
v___y_7101_ = v___y_7115_;
v___y_7102_ = v___x_7120_;
v___y_7103_ = v___x_7146_;
v___y_7104_ = v___x_7129_;
v___y_7105_ = v___y_7117_;
v___y_7106_ = v___x_7152_;
goto v___jp_7095_;
}
}
else
{
lean_object* v___x_7153_; 
lean_dec(v___x_7146_);
lean_dec(v_pos_7144_);
lean_dec_ref(v_b_7143_);
lean_dec(v_fst_7142_);
v___x_7153_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__18));
return v___x_7153_;
}
}
}
else
{
lean_object* v___x_7154_; 
lean_dec(v___x_7123_);
lean_dec_ref(v___x_6503_);
v___x_7154_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__21));
return v___x_7154_;
}
}
v___jp_7155_:
{
uint32_t v___x_7159_; uint32_t v___x_7160_; uint32_t v___x_7161_; uint32_t v___x_7162_; lean_object* v___x_7163_; lean_object* v___x_7164_; uint8_t v___x_7165_; 
v___x_7159_ = lean_uint8_to_uint32(v___y_7158_);
v___x_7160_ = 16;
v___x_7161_ = lean_uint32_shift_left(v___x_7159_, v___x_7160_);
v___x_7162_ = lean_uint32_lor(v___y_7157_, v___x_7161_);
v___x_7163_ = lean_unsigned_to_nat(3u);
v___x_7164_ = lean_nat_add(v_pos_6439_, v___x_7163_);
lean_dec(v_pos_6439_);
v___x_7165_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6438_, v___x_7164_);
if (v___x_7165_ == 0)
{
lean_object* v___x_7166_; lean_object* v___x_7167_; uint8_t v___x_7168_; 
lean_dec(v___x_7164_);
lean_dec_ref(v_b_6438_);
v___x_7166_ = lean_box(v___x_6504_);
v___x_7167_ = l_outOfBounds___redArg(v___x_7166_);
lean_dec(v___x_7166_);
v___x_7168_ = lean_unbox(v___x_7167_);
lean_dec(v___x_7167_);
v___y_7115_ = v___y_7156_;
v___y_7116_ = v___x_7162_;
v___y_7117_ = v___x_7160_;
v___y_7118_ = v___x_7168_;
goto v___jp_7114_;
}
else
{
uint8_t v___x_7169_; 
v___x_7169_ = lean_byte_array_fget(v_b_6438_, v___x_7164_);
lean_dec(v___x_7164_);
lean_dec_ref(v_b_6438_);
v___y_7115_ = v___y_7156_;
v___y_7116_ = v___x_7162_;
v___y_7117_ = v___x_7160_;
v___y_7118_ = v___x_7169_;
goto v___jp_7114_;
}
}
v___jp_7170_:
{
uint32_t v___x_7173_; uint32_t v___x_7174_; uint32_t v___x_7175_; uint32_t v___x_7176_; lean_object* v___x_7177_; lean_object* v___x_7178_; uint8_t v___x_7179_; 
v___x_7173_ = lean_uint8_to_uint32(v___y_7172_);
v___x_7174_ = 8;
v___x_7175_ = lean_uint32_shift_left(v___x_7173_, v___x_7174_);
v___x_7176_ = lean_uint32_lor(v___y_7171_, v___x_7175_);
v___x_7177_ = lean_unsigned_to_nat(2u);
v___x_7178_ = lean_nat_add(v_pos_6439_, v___x_7177_);
v___x_7179_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6438_, v___x_7178_);
if (v___x_7179_ == 0)
{
lean_object* v___x_7180_; lean_object* v___x_7181_; uint8_t v___x_7182_; 
lean_dec(v___x_7178_);
v___x_7180_ = lean_box(v___x_6504_);
v___x_7181_ = l_outOfBounds___redArg(v___x_7180_);
lean_dec(v___x_7180_);
v___x_7182_ = lean_unbox(v___x_7181_);
lean_dec(v___x_7181_);
v___y_7156_ = v___x_7174_;
v___y_7157_ = v___x_7176_;
v___y_7158_ = v___x_7182_;
goto v___jp_7155_;
}
else
{
uint8_t v___x_7183_; 
v___x_7183_ = lean_byte_array_fget(v_b_6438_, v___x_7178_);
lean_dec(v___x_7178_);
v___y_7156_ = v___x_7174_;
v___y_7157_ = v___x_7176_;
v___y_7158_ = v___x_7183_;
goto v___jp_7155_;
}
}
v___jp_7184_:
{
uint32_t v___x_7186_; lean_object* v___x_7187_; lean_object* v___x_7188_; uint8_t v___x_7189_; 
v___x_7186_ = lean_uint8_to_uint32(v___y_7185_);
v___x_7187_ = lean_unsigned_to_nat(1u);
v___x_7188_ = lean_nat_add(v_pos_6439_, v___x_7187_);
v___x_7189_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_readU32___lam__0(v_b_6438_, v___x_7188_);
if (v___x_7189_ == 0)
{
lean_object* v___x_7190_; lean_object* v___x_7191_; uint8_t v___x_7192_; 
lean_dec(v___x_7188_);
v___x_7190_ = lean_box(v___x_6504_);
v___x_7191_ = l_outOfBounds___redArg(v___x_7190_);
lean_dec(v___x_7190_);
v___x_7192_ = lean_unbox(v___x_7191_);
lean_dec(v___x_7191_);
v___y_7171_ = v___x_7186_;
v___y_7172_ = v___x_7192_;
goto v___jp_7170_;
}
else
{
uint8_t v___x_7193_; 
v___x_7193_ = lean_byte_array_fget(v_b_6438_, v___x_7188_);
lean_dec(v___x_7188_);
v___y_7171_ = v___x_7186_;
v___y_7172_ = v___x_7193_;
goto v___jp_7170_;
}
}
}
}
else
{
lean_object* v___x_7200_; 
lean_dec(v___x_6445_);
lean_del_object(v___x_6441_);
lean_dec(v_pos_6439_);
lean_dec_ref(v_b_6438_);
v___x_7200_ = ((lean_object*)(l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___closed__21));
return v___x_7200_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go___boxed(lean_object* v_body_7202_, lean_object* v_a_7203_){
_start:
{
lean_object* v_res_7204_; 
v_res_7204_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(v_body_7202_, v_a_7203_);
lean_dec_ref(v_body_7202_);
return v_res_7204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(lean_object* v_range_7205_, lean_object* v_b_7206_, lean_object* v_i_7207_, lean_object* v_hs_7208_, lean_object* v_hl_7209_, lean_object* v___y_7210_){
_start:
{
lean_object* v___x_7211_; 
v___x_7211_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___redArg(v_range_7205_, v_b_7206_, v_i_7207_, v___y_7210_);
return v___x_7211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0___boxed(lean_object* v_range_7212_, lean_object* v_b_7213_, lean_object* v_i_7214_, lean_object* v_hs_7215_, lean_object* v_hl_7216_, lean_object* v___y_7217_){
_start:
{
lean_object* v_res_7218_; 
v_res_7218_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__0(v_range_7212_, v_b_7213_, v_i_7214_, v_hs_7215_, v_hl_7216_, v___y_7217_);
lean_dec_ref(v_range_7212_);
return v_res_7218_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(lean_object* v_fst_7219_, lean_object* v_range_7220_, lean_object* v_b_7221_, lean_object* v_i_7222_, lean_object* v_hs_7223_, lean_object* v_hl_7224_, lean_object* v___y_7225_){
_start:
{
lean_object* v___x_7226_; 
v___x_7226_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___redArg(v_fst_7219_, v_range_7220_, v_b_7221_, v_i_7222_, v___y_7225_);
return v___x_7226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1___boxed(lean_object* v_fst_7227_, lean_object* v_range_7228_, lean_object* v_b_7229_, lean_object* v_i_7230_, lean_object* v_hs_7231_, lean_object* v_hl_7232_, lean_object* v___y_7233_){
_start:
{
lean_object* v_res_7234_; 
v_res_7234_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__1(v_fst_7227_, v_range_7228_, v_b_7229_, v_i_7230_, v_hs_7231_, v_hl_7232_, v___y_7233_);
lean_dec_ref(v_range_7228_);
lean_dec_ref(v_fst_7227_);
return v_res_7234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(lean_object* v_fst_7235_, lean_object* v_range_7236_, lean_object* v_b_7237_, lean_object* v_i_7238_, lean_object* v_hs_7239_, lean_object* v_hl_7240_, lean_object* v___y_7241_){
_start:
{
lean_object* v___x_7242_; 
v___x_7242_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___redArg(v_fst_7235_, v_range_7236_, v_b_7237_, v_i_7238_, v___y_7241_);
return v___x_7242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2___boxed(lean_object* v_fst_7243_, lean_object* v_range_7244_, lean_object* v_b_7245_, lean_object* v_i_7246_, lean_object* v_hs_7247_, lean_object* v_hl_7248_, lean_object* v___y_7249_){
_start:
{
lean_object* v_res_7250_; 
v_res_7250_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__2(v_fst_7243_, v_range_7244_, v_b_7245_, v_i_7246_, v_hs_7247_, v_hl_7248_, v___y_7249_);
lean_dec_ref(v_range_7244_);
lean_dec_ref(v_fst_7243_);
return v_res_7250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(lean_object* v___x_7251_, lean_object* v_fst_7252_, lean_object* v_range_7253_, lean_object* v_b_7254_, lean_object* v_i_7255_, lean_object* v_hs_7256_, lean_object* v_hl_7257_, lean_object* v___y_7258_){
_start:
{
lean_object* v___x_7259_; 
v___x_7259_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___redArg(v___x_7251_, v_fst_7252_, v_range_7253_, v_b_7254_, v_i_7255_, v___y_7258_);
return v___x_7259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3___boxed(lean_object* v___x_7260_, lean_object* v_fst_7261_, lean_object* v_range_7262_, lean_object* v_b_7263_, lean_object* v_i_7264_, lean_object* v_hs_7265_, lean_object* v_hl_7266_, lean_object* v___y_7267_){
_start:
{
lean_object* v_res_7268_; 
v_res_7268_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__3(v___x_7260_, v_fst_7261_, v_range_7262_, v_b_7263_, v_i_7264_, v_hs_7265_, v_hl_7266_, v___y_7267_);
lean_dec_ref(v_range_7262_);
lean_dec_ref(v_fst_7261_);
lean_dec(v___x_7260_);
return v_res_7268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(lean_object* v_fst_7269_, lean_object* v_range_7270_, lean_object* v_b_7271_, lean_object* v_i_7272_, lean_object* v_hs_7273_, lean_object* v_hl_7274_, lean_object* v___y_7275_){
_start:
{
lean_object* v___x_7276_; 
v___x_7276_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___redArg(v_fst_7269_, v_range_7270_, v_b_7271_, v_i_7272_, v___y_7275_);
return v___x_7276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5___boxed(lean_object* v_fst_7277_, lean_object* v_range_7278_, lean_object* v_b_7279_, lean_object* v_i_7280_, lean_object* v_hs_7281_, lean_object* v_hl_7282_, lean_object* v___y_7283_){
_start:
{
lean_object* v_res_7284_; 
v_res_7284_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go_spec__5(v_fst_7277_, v_range_7278_, v_b_7279_, v_i_7280_, v_hs_7281_, v_hl_7282_, v___y_7283_);
lean_dec_ref(v_range_7278_);
lean_dec_ref(v_fst_7277_);
return v_res_7284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decodeBody(lean_object* v_body_7285_){
_start:
{
lean_object* v___x_7286_; lean_object* v___x_7287_; lean_object* v___x_7288_; 
v___x_7286_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_body_7285_);
v___x_7287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7287_, 0, v_body_7285_);
lean_ctor_set(v___x_7287_, 1, v___x_7286_);
v___x_7288_ = l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_decodeBody_go(v_body_7285_, v___x_7287_);
lean_dec_ref(v_body_7285_);
if (lean_obj_tag(v___x_7288_) == 0)
{
lean_object* v_a_7289_; lean_object* v___x_7291_; uint8_t v_isShared_7292_; uint8_t v_isSharedCheck_7296_; 
v_a_7289_ = lean_ctor_get(v___x_7288_, 0);
v_isSharedCheck_7296_ = !lean_is_exclusive(v___x_7288_);
if (v_isSharedCheck_7296_ == 0)
{
v___x_7291_ = v___x_7288_;
v_isShared_7292_ = v_isSharedCheck_7296_;
goto v_resetjp_7290_;
}
else
{
lean_inc(v_a_7289_);
lean_dec(v___x_7288_);
v___x_7291_ = lean_box(0);
v_isShared_7292_ = v_isSharedCheck_7296_;
goto v_resetjp_7290_;
}
v_resetjp_7290_:
{
lean_object* v___x_7294_; 
if (v_isShared_7292_ == 0)
{
v___x_7294_ = v___x_7291_;
goto v_reusejp_7293_;
}
else
{
lean_object* v_reuseFailAlloc_7295_; 
v_reuseFailAlloc_7295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7295_, 0, v_a_7289_);
v___x_7294_ = v_reuseFailAlloc_7295_;
goto v_reusejp_7293_;
}
v_reusejp_7293_:
{
return v___x_7294_;
}
}
}
else
{
lean_object* v_a_7297_; lean_object* v___x_7299_; uint8_t v_isShared_7300_; uint8_t v_isSharedCheck_7305_; 
v_a_7297_ = lean_ctor_get(v___x_7288_, 0);
v_isSharedCheck_7305_ = !lean_is_exclusive(v___x_7288_);
if (v_isSharedCheck_7305_ == 0)
{
v___x_7299_ = v___x_7288_;
v_isShared_7300_ = v_isSharedCheck_7305_;
goto v_resetjp_7298_;
}
else
{
lean_inc(v_a_7297_);
lean_dec(v___x_7288_);
v___x_7299_ = lean_box(0);
v_isShared_7300_ = v_isSharedCheck_7305_;
goto v_resetjp_7298_;
}
v_resetjp_7298_:
{
lean_object* v_fst_7301_; lean_object* v___x_7303_; 
v_fst_7301_ = lean_ctor_get(v_a_7297_, 0);
lean_inc(v_fst_7301_);
lean_dec(v_a_7297_);
if (v_isShared_7300_ == 0)
{
lean_ctor_set(v___x_7299_, 0, v_fst_7301_);
v___x_7303_ = v___x_7299_;
goto v_reusejp_7302_;
}
else
{
lean_object* v_reuseFailAlloc_7304_; 
v_reuseFailAlloc_7304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7304_, 0, v_fst_7301_);
v___x_7303_ = v_reuseFailAlloc_7304_;
goto v_reusejp_7302_;
}
v_reusejp_7302_:
{
return v___x_7303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode(lean_object* v_b_7310_){
_start:
{
lean_object* v___x_7311_; 
v___x_7311_ = l_Lean_Server_Ilean_decodeHeader(v_b_7310_);
if (lean_obj_tag(v___x_7311_) == 0)
{
lean_object* v_a_7312_; lean_object* v___x_7314_; uint8_t v_isShared_7315_; uint8_t v_isSharedCheck_7319_; 
v_a_7312_ = lean_ctor_get(v___x_7311_, 0);
v_isSharedCheck_7319_ = !lean_is_exclusive(v___x_7311_);
if (v_isSharedCheck_7319_ == 0)
{
v___x_7314_ = v___x_7311_;
v_isShared_7315_ = v_isSharedCheck_7319_;
goto v_resetjp_7313_;
}
else
{
lean_inc(v_a_7312_);
lean_dec(v___x_7311_);
v___x_7314_ = lean_box(0);
v_isShared_7315_ = v_isSharedCheck_7319_;
goto v_resetjp_7313_;
}
v_resetjp_7313_:
{
lean_object* v___x_7317_; 
if (v_isShared_7315_ == 0)
{
v___x_7317_ = v___x_7314_;
goto v_reusejp_7316_;
}
else
{
lean_object* v_reuseFailAlloc_7318_; 
v_reuseFailAlloc_7318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7318_, 0, v_a_7312_);
v___x_7317_ = v_reuseFailAlloc_7318_;
goto v_reusejp_7316_;
}
v_reusejp_7316_:
{
return v___x_7317_;
}
}
}
else
{
lean_object* v_a_7320_; uint64_t v_contentHash_7321_; uint64_t v_bodySize_7322_; lean_object* v___x_7323_; uint64_t v___x_7324_; uint64_t v___x_7325_; uint64_t v___x_7326_; uint8_t v___x_7327_; 
v_a_7320_ = lean_ctor_get(v___x_7311_, 0);
lean_inc(v_a_7320_);
lean_dec_ref_known(v___x_7311_, 1);
v_contentHash_7321_ = lean_ctor_get_uint64(v_a_7320_, 0);
v_bodySize_7322_ = lean_ctor_get_uint64(v_a_7320_, 8);
v___x_7323_ = lean_byte_array_size(v_b_7310_);
v___x_7324_ = lean_uint64_of_nat(v___x_7323_);
v___x_7325_ = 32ULL;
v___x_7326_ = lean_uint64_add(v___x_7325_, v_bodySize_7322_);
v___x_7327_ = lean_uint64_dec_eq(v___x_7324_, v___x_7326_);
if (v___x_7327_ == 0)
{
lean_object* v___x_7328_; 
lean_dec(v_a_7320_);
v___x_7328_ = ((lean_object*)(l_Lean_Server_Ilean_decode___closed__0));
return v___x_7328_;
}
else
{
lean_object* v___x_7329_; lean_object* v___x_7330_; uint64_t v___x_7331_; uint8_t v___x_7332_; 
v___x_7329_ = lean_unsigned_to_nat(32u);
v___x_7330_ = l_ByteArray_extract(v_b_7310_, v___x_7329_, v___x_7323_);
v___x_7331_ = lean_byte_array_hash(v___x_7330_);
v___x_7332_ = lean_uint64_dec_eq(v___x_7331_, v_contentHash_7321_);
if (v___x_7332_ == 0)
{
lean_object* v___x_7333_; 
lean_dec_ref(v___x_7330_);
lean_dec(v_a_7320_);
v___x_7333_ = ((lean_object*)(l_Lean_Server_Ilean_decode___closed__1));
return v___x_7333_;
}
else
{
lean_object* v___x_7334_; 
v___x_7334_ = l_Lean_Server_Ilean_decodeBody(v___x_7330_);
if (lean_obj_tag(v___x_7334_) == 0)
{
lean_object* v_a_7335_; lean_object* v___x_7337_; uint8_t v_isShared_7338_; uint8_t v_isSharedCheck_7342_; 
lean_dec(v_a_7320_);
v_a_7335_ = lean_ctor_get(v___x_7334_, 0);
v_isSharedCheck_7342_ = !lean_is_exclusive(v___x_7334_);
if (v_isSharedCheck_7342_ == 0)
{
v___x_7337_ = v___x_7334_;
v_isShared_7338_ = v_isSharedCheck_7342_;
goto v_resetjp_7336_;
}
else
{
lean_inc(v_a_7335_);
lean_dec(v___x_7334_);
v___x_7337_ = lean_box(0);
v_isShared_7338_ = v_isSharedCheck_7342_;
goto v_resetjp_7336_;
}
v_resetjp_7336_:
{
lean_object* v___x_7340_; 
if (v_isShared_7338_ == 0)
{
v___x_7340_ = v___x_7337_;
goto v_reusejp_7339_;
}
else
{
lean_object* v_reuseFailAlloc_7341_; 
v_reuseFailAlloc_7341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7341_, 0, v_a_7335_);
v___x_7340_ = v_reuseFailAlloc_7341_;
goto v_reusejp_7339_;
}
v_reusejp_7339_:
{
return v___x_7340_;
}
}
}
else
{
lean_object* v_a_7343_; lean_object* v___x_7345_; uint8_t v_isShared_7346_; uint8_t v_isSharedCheck_7351_; 
v_a_7343_ = lean_ctor_get(v___x_7334_, 0);
v_isSharedCheck_7351_ = !lean_is_exclusive(v___x_7334_);
if (v_isSharedCheck_7351_ == 0)
{
v___x_7345_ = v___x_7334_;
v_isShared_7346_ = v_isSharedCheck_7351_;
goto v_resetjp_7344_;
}
else
{
lean_inc(v_a_7343_);
lean_dec(v___x_7334_);
v___x_7345_ = lean_box(0);
v_isShared_7346_ = v_isSharedCheck_7351_;
goto v_resetjp_7344_;
}
v_resetjp_7344_:
{
lean_object* v___x_7347_; lean_object* v___x_7349_; 
v___x_7347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7347_, 0, v_a_7320_);
lean_ctor_set(v___x_7347_, 1, v_a_7343_);
if (v_isShared_7346_ == 0)
{
lean_ctor_set(v___x_7345_, 0, v___x_7347_);
v___x_7349_ = v___x_7345_;
goto v_reusejp_7348_;
}
else
{
lean_object* v_reuseFailAlloc_7350_; 
v_reuseFailAlloc_7350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7350_, 0, v___x_7347_);
v___x_7349_ = v_reuseFailAlloc_7350_;
goto v_reusejp_7348_;
}
v_reusejp_7348_:
{
return v___x_7349_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_decode___boxed(lean_object* v_b_7352_){
_start:
{
lean_object* v_res_7353_; 
v_res_7353_ = l_Lean_Server_Ilean_decode(v_b_7352_);
lean_dec_ref(v_b_7352_);
return v_res_7353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader(lean_object* v_path_7354_){
_start:
{
uint8_t v___x_7356_; lean_object* v___x_7357_; 
v___x_7356_ = 0;
v___x_7357_ = lean_io_prim_handle_mk(v_path_7354_, v___x_7356_);
if (lean_obj_tag(v___x_7357_) == 0)
{
lean_object* v_a_7358_; size_t v___x_7359_; lean_object* v___x_7360_; 
v_a_7358_ = lean_ctor_get(v___x_7357_, 0);
lean_inc(v_a_7358_);
lean_dec_ref_known(v___x_7357_, 1);
v___x_7359_ = ((size_t)32ULL);
v___x_7360_ = lean_io_prim_handle_read(v_a_7358_, v___x_7359_);
lean_dec(v_a_7358_);
if (lean_obj_tag(v___x_7360_) == 0)
{
lean_object* v_a_7361_; lean_object* v___x_7363_; uint8_t v_isShared_7364_; uint8_t v_isSharedCheck_7369_; 
v_a_7361_ = lean_ctor_get(v___x_7360_, 0);
v_isSharedCheck_7369_ = !lean_is_exclusive(v___x_7360_);
if (v_isSharedCheck_7369_ == 0)
{
v___x_7363_ = v___x_7360_;
v_isShared_7364_ = v_isSharedCheck_7369_;
goto v_resetjp_7362_;
}
else
{
lean_inc(v_a_7361_);
lean_dec(v___x_7360_);
v___x_7363_ = lean_box(0);
v_isShared_7364_ = v_isSharedCheck_7369_;
goto v_resetjp_7362_;
}
v_resetjp_7362_:
{
lean_object* v___x_7365_; lean_object* v___x_7367_; 
v___x_7365_ = l_Lean_Server_Ilean_decodeHeader(v_a_7361_);
lean_dec(v_a_7361_);
if (v_isShared_7364_ == 0)
{
lean_ctor_set(v___x_7363_, 0, v___x_7365_);
v___x_7367_ = v___x_7363_;
goto v_reusejp_7366_;
}
else
{
lean_object* v_reuseFailAlloc_7368_; 
v_reuseFailAlloc_7368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7368_, 0, v___x_7365_);
v___x_7367_ = v_reuseFailAlloc_7368_;
goto v_reusejp_7366_;
}
v_reusejp_7366_:
{
return v___x_7367_;
}
}
}
else
{
lean_object* v_a_7370_; lean_object* v___x_7372_; uint8_t v_isShared_7373_; uint8_t v_isSharedCheck_7377_; 
v_a_7370_ = lean_ctor_get(v___x_7360_, 0);
v_isSharedCheck_7377_ = !lean_is_exclusive(v___x_7360_);
if (v_isSharedCheck_7377_ == 0)
{
v___x_7372_ = v___x_7360_;
v_isShared_7373_ = v_isSharedCheck_7377_;
goto v_resetjp_7371_;
}
else
{
lean_inc(v_a_7370_);
lean_dec(v___x_7360_);
v___x_7372_ = lean_box(0);
v_isShared_7373_ = v_isSharedCheck_7377_;
goto v_resetjp_7371_;
}
v_resetjp_7371_:
{
lean_object* v___x_7375_; 
if (v_isShared_7373_ == 0)
{
v___x_7375_ = v___x_7372_;
goto v_reusejp_7374_;
}
else
{
lean_object* v_reuseFailAlloc_7376_; 
v_reuseFailAlloc_7376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7376_, 0, v_a_7370_);
v___x_7375_ = v_reuseFailAlloc_7376_;
goto v_reusejp_7374_;
}
v_reusejp_7374_:
{
return v___x_7375_;
}
}
}
}
else
{
lean_object* v_a_7378_; lean_object* v___x_7380_; uint8_t v_isShared_7381_; uint8_t v_isSharedCheck_7385_; 
v_a_7378_ = lean_ctor_get(v___x_7357_, 0);
v_isSharedCheck_7385_ = !lean_is_exclusive(v___x_7357_);
if (v_isSharedCheck_7385_ == 0)
{
v___x_7380_ = v___x_7357_;
v_isShared_7381_ = v_isSharedCheck_7385_;
goto v_resetjp_7379_;
}
else
{
lean_inc(v_a_7378_);
lean_dec(v___x_7357_);
v___x_7380_ = lean_box(0);
v_isShared_7381_ = v_isSharedCheck_7385_;
goto v_resetjp_7379_;
}
v_resetjp_7379_:
{
lean_object* v___x_7383_; 
if (v_isShared_7381_ == 0)
{
v___x_7383_ = v___x_7380_;
goto v_reusejp_7382_;
}
else
{
lean_object* v_reuseFailAlloc_7384_; 
v_reuseFailAlloc_7384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7384_, 0, v_a_7378_);
v___x_7383_ = v_reuseFailAlloc_7384_;
goto v_reusejp_7382_;
}
v_reusejp_7382_:
{
return v___x_7383_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_readHeader___boxed(lean_object* v_path_7386_, lean_object* v_a_7387_){
_start:
{
lean_object* v_res_7388_; 
v_res_7388_ = l_Lean_Server_Ilean_readHeader(v_path_7386_);
lean_dec_ref(v_path_7386_);
return v_res_7388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read(lean_object* v_path_7389_){
_start:
{
lean_object* v___x_7391_; 
v___x_7391_ = l_IO_FS_readBinFile(v_path_7389_);
if (lean_obj_tag(v___x_7391_) == 0)
{
lean_object* v_a_7392_; lean_object* v___x_7394_; uint8_t v_isShared_7395_; uint8_t v_isSharedCheck_7400_; 
v_a_7392_ = lean_ctor_get(v___x_7391_, 0);
v_isSharedCheck_7400_ = !lean_is_exclusive(v___x_7391_);
if (v_isSharedCheck_7400_ == 0)
{
v___x_7394_ = v___x_7391_;
v_isShared_7395_ = v_isSharedCheck_7400_;
goto v_resetjp_7393_;
}
else
{
lean_inc(v_a_7392_);
lean_dec(v___x_7391_);
v___x_7394_ = lean_box(0);
v_isShared_7395_ = v_isSharedCheck_7400_;
goto v_resetjp_7393_;
}
v_resetjp_7393_:
{
lean_object* v___x_7396_; lean_object* v___x_7398_; 
v___x_7396_ = l_Lean_Server_Ilean_decode(v_a_7392_);
lean_dec(v_a_7392_);
if (v_isShared_7395_ == 0)
{
lean_ctor_set(v___x_7394_, 0, v___x_7396_);
v___x_7398_ = v___x_7394_;
goto v_reusejp_7397_;
}
else
{
lean_object* v_reuseFailAlloc_7399_; 
v_reuseFailAlloc_7399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7399_, 0, v___x_7396_);
v___x_7398_ = v_reuseFailAlloc_7399_;
goto v_reusejp_7397_;
}
v_reusejp_7397_:
{
return v___x_7398_;
}
}
}
else
{
lean_object* v_a_7401_; lean_object* v___x_7403_; uint8_t v_isShared_7404_; uint8_t v_isSharedCheck_7408_; 
v_a_7401_ = lean_ctor_get(v___x_7391_, 0);
v_isSharedCheck_7408_ = !lean_is_exclusive(v___x_7391_);
if (v_isSharedCheck_7408_ == 0)
{
v___x_7403_ = v___x_7391_;
v_isShared_7404_ = v_isSharedCheck_7408_;
goto v_resetjp_7402_;
}
else
{
lean_inc(v_a_7401_);
lean_dec(v___x_7391_);
v___x_7403_ = lean_box(0);
v_isShared_7404_ = v_isSharedCheck_7408_;
goto v_resetjp_7402_;
}
v_resetjp_7402_:
{
lean_object* v___x_7406_; 
if (v_isShared_7404_ == 0)
{
v___x_7406_ = v___x_7403_;
goto v_reusejp_7405_;
}
else
{
lean_object* v_reuseFailAlloc_7407_; 
v_reuseFailAlloc_7407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7407_, 0, v_a_7401_);
v___x_7406_ = v_reuseFailAlloc_7407_;
goto v_reusejp_7405_;
}
v_reusejp_7405_:
{
return v___x_7406_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_read___boxed(lean_object* v_path_7409_, lean_object* v_a_7410_){
_start:
{
lean_object* v_res_7411_; 
v_res_7411_ = l_Lean_Server_Ilean_read(v_path_7409_);
lean_dec_ref(v_path_7409_);
return v_res_7411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write(lean_object* v_path_7413_, lean_object* v_ilean_7414_){
_start:
{
uint32_t v___x_7416_; lean_object* v___x_7417_; lean_object* v___x_7418_; lean_object* v___x_7419_; lean_object* v___x_7420_; lean_object* v___x_7421_; lean_object* v_a_7423_; uint8_t v___x_7441_; lean_object* v___x_7442_; 
v___x_7416_ = lean_io_process_get_pid();
v___x_7417_ = ((lean_object*)(l_Lean_Server_Ilean_write___closed__0));
v___x_7418_ = lean_uint32_to_nat(v___x_7416_);
v___x_7419_ = l_Nat_reprFast(v___x_7418_);
lean_dec(v___x_7418_);
v___x_7420_ = lean_string_append(v___x_7417_, v___x_7419_);
lean_dec_ref(v___x_7419_);
lean_inc_ref(v_path_7413_);
v___x_7421_ = l_System_FilePath_addExtension(v_path_7413_, v___x_7420_);
lean_dec_ref(v___x_7420_);
v___x_7441_ = 1;
v___x_7442_ = lean_io_prim_handle_mk(v___x_7421_, v___x_7441_);
if (lean_obj_tag(v___x_7442_) == 0)
{
lean_object* v_a_7443_; lean_object* v___x_7444_; lean_object* v___x_7445_; 
v_a_7443_ = lean_ctor_get(v___x_7442_, 0);
lean_inc(v_a_7443_);
lean_dec_ref_known(v___x_7442_, 1);
v___x_7444_ = l_Lean_Server_Ilean_encode(v_ilean_7414_);
v___x_7445_ = lean_io_prim_handle_write(v_a_7443_, v___x_7444_);
lean_dec_ref(v___x_7444_);
if (lean_obj_tag(v___x_7445_) == 0)
{
lean_object* v___x_7446_; 
lean_dec_ref_known(v___x_7445_, 1);
v___x_7446_ = lean_io_prim_handle_flush(v_a_7443_);
lean_dec(v_a_7443_);
if (lean_obj_tag(v___x_7446_) == 0)
{
lean_object* v___x_7447_; 
lean_dec_ref_known(v___x_7446_, 1);
v___x_7447_ = lean_io_replace_file(v___x_7421_, v_path_7413_);
lean_dec_ref(v_path_7413_);
if (lean_obj_tag(v___x_7447_) == 0)
{
lean_dec_ref(v___x_7421_);
return v___x_7447_;
}
else
{
lean_object* v_a_7448_; 
v_a_7448_ = lean_ctor_get(v___x_7447_, 0);
lean_inc(v_a_7448_);
lean_dec_ref_known(v___x_7447_, 1);
v_a_7423_ = v_a_7448_;
goto v___jp_7422_;
}
}
else
{
lean_object* v_a_7449_; 
lean_dec_ref(v_path_7413_);
v_a_7449_ = lean_ctor_get(v___x_7446_, 0);
lean_inc(v_a_7449_);
lean_dec_ref_known(v___x_7446_, 1);
v_a_7423_ = v_a_7449_;
goto v___jp_7422_;
}
}
else
{
lean_object* v_a_7450_; 
lean_dec(v_a_7443_);
lean_dec_ref(v_path_7413_);
v_a_7450_ = lean_ctor_get(v___x_7445_, 0);
lean_inc(v_a_7450_);
lean_dec_ref_known(v___x_7445_, 1);
v_a_7423_ = v_a_7450_;
goto v___jp_7422_;
}
}
else
{
lean_object* v_a_7451_; 
lean_dec_ref(v_ilean_7414_);
lean_dec_ref(v_path_7413_);
v_a_7451_ = lean_ctor_get(v___x_7442_, 0);
lean_inc(v_a_7451_);
lean_dec_ref_known(v___x_7442_, 1);
v_a_7423_ = v_a_7451_;
goto v___jp_7422_;
}
v___jp_7422_:
{
lean_object* v___x_7424_; 
v___x_7424_ = lean_io_remove_file(v___x_7421_);
lean_dec_ref(v___x_7421_);
if (lean_obj_tag(v___x_7424_) == 0)
{
lean_object* v___x_7426_; uint8_t v_isShared_7427_; uint8_t v_isSharedCheck_7431_; 
v_isSharedCheck_7431_ = !lean_is_exclusive(v___x_7424_);
if (v_isSharedCheck_7431_ == 0)
{
lean_object* v_unused_7432_; 
v_unused_7432_ = lean_ctor_get(v___x_7424_, 0);
lean_dec(v_unused_7432_);
v___x_7426_ = v___x_7424_;
v_isShared_7427_ = v_isSharedCheck_7431_;
goto v_resetjp_7425_;
}
else
{
lean_dec(v___x_7424_);
v___x_7426_ = lean_box(0);
v_isShared_7427_ = v_isSharedCheck_7431_;
goto v_resetjp_7425_;
}
v_resetjp_7425_:
{
lean_object* v___x_7429_; 
if (v_isShared_7427_ == 0)
{
lean_ctor_set_tag(v___x_7426_, 1);
lean_ctor_set(v___x_7426_, 0, v_a_7423_);
v___x_7429_ = v___x_7426_;
goto v_reusejp_7428_;
}
else
{
lean_object* v_reuseFailAlloc_7430_; 
v_reuseFailAlloc_7430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7430_, 0, v_a_7423_);
v___x_7429_ = v_reuseFailAlloc_7430_;
goto v_reusejp_7428_;
}
v_reusejp_7428_:
{
return v___x_7429_;
}
}
}
else
{
lean_object* v___x_7434_; uint8_t v_isShared_7435_; uint8_t v_isSharedCheck_7439_; 
v_isSharedCheck_7439_ = !lean_is_exclusive(v___x_7424_);
if (v_isSharedCheck_7439_ == 0)
{
lean_object* v_unused_7440_; 
v_unused_7440_ = lean_ctor_get(v___x_7424_, 0);
lean_dec(v_unused_7440_);
v___x_7434_ = v___x_7424_;
v_isShared_7435_ = v_isSharedCheck_7439_;
goto v_resetjp_7433_;
}
else
{
lean_dec(v___x_7424_);
v___x_7434_ = lean_box(0);
v_isShared_7435_ = v_isSharedCheck_7439_;
goto v_resetjp_7433_;
}
v_resetjp_7433_:
{
lean_object* v___x_7437_; 
if (v_isShared_7435_ == 0)
{
lean_ctor_set(v___x_7434_, 0, v_a_7423_);
v___x_7437_ = v___x_7434_;
goto v_reusejp_7436_;
}
else
{
lean_object* v_reuseFailAlloc_7438_; 
v_reuseFailAlloc_7438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7438_, 0, v_a_7423_);
v___x_7437_ = v_reuseFailAlloc_7438_;
goto v_reusejp_7436_;
}
v_reusejp_7436_:
{
return v___x_7437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Ilean_write___boxed(lean_object* v_path_7452_, lean_object* v_ilean_7453_, lean_object* v_a_7454_){
_start:
{
lean_object* v_res_7455_; 
v_res_7455_ = l_Lean_Server_Ilean_write(v_path_7452_, v_ilean_7453_);
return v_res_7455_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Server_Ilean_formatVersion = _init_l_Lean_Server_Ilean_formatVersion();
l_Lean_Server_Ilean_magic = _init_l_Lean_Server_Ilean_magic();
lean_mark_persistent(l_Lean_Server_Ilean_magic);
l_Lean_Server_Ilean_headerSize = _init_l_Lean_Server_Ilean_headerSize();
lean_mark_persistent(l_Lean_Server_Ilean_headerSize);
l_Lean_Server_Ilean_instInhabitedReadError_default = _init_l_Lean_Server_Ilean_instInhabitedReadError_default();
lean_mark_persistent(l_Lean_Server_Ilean_instInhabitedReadError_default);
l_Lean_Server_Ilean_instInhabitedReadError = _init_l_Lean_Server_Ilean_instInhabitedReadError();
lean_mark_persistent(l_Lean_Server_Ilean_instInhabitedReadError);
l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString = _init_l___private_Lean_Server_Ilean_0__Lean_Server_Ilean_noString();
l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1 = _init_l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1();
lean_mark_persistent(l_Lean_Server_Ilean_encodeBody___closed__1___boxed__const__1);
l_Lean_Server_Ilean_encodeBody___boxed__const__1 = _init_l_Lean_Server_Ilean_encodeBody___boxed__const__1();
lean_mark_persistent(l_Lean_Server_Ilean_encodeBody___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_FromToJson_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Ilean(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_FromToJson_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Ilean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Ilean(builtin);
}
#ifdef __cplusplus
}
#endif
