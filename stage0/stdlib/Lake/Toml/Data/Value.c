// Lean compiler output
// Module: Lake.Toml.Data.Value
// Imports: public import Init.Data.Float.Float public import Lake.Toml.Data.Dict public import Lake.Toml.Data.DateTime import Lake.Util.String import Init.Data.String.TakeDrop import Init.Data.String.Search public import Init.Data.String.Defs import Init.Data.ToString.Macro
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_float_beq(double, double);
uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_toDigits(lean_object*, lean_object*);
lean_object* lean_string_mk(lean_object*);
lean_object* l_Lake_lpadAscii(lean_object*, uint32_t, lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_float_to_string(double);
lean_object* l_Lake_Toml_DateTime_toString(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_mkEmpty___redArg(lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lake_Toml_RBDict_empty___redArg();
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_string_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_string_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_integer_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_integer_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_float_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_float_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_boolean_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_boolean_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_dateTime_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_dateTime_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_array_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_array_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table_x27_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table_x27_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_instInhabitedValue_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_Toml_instInhabitedValue_default___closed__0 = (const lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__0_value;
static const lean_ctor_object l_Lake_Toml_instInhabitedValue_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__0_value)}};
static const lean_object* l_Lake_Toml_instInhabitedValue_default___closed__1 = (const lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instInhabitedValue_default = (const lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instInhabitedValue = (const lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__1_value;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instBEqValue_beq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instBEqValue_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Toml_instBEqValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_instBEqValue_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_instBEqValue___closed__0 = (const lean_object*)&l_Lake_Toml_instBEqValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instBEqValue = (const lean_object*)&l_Lake_Toml_instBEqValue___closed__0_value;
static lean_once_cell_t l_Lake_Toml_Table_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_Table_empty___closed__0;
LEAN_EXPORT lean_object* l_Lake_Toml_Table_empty;
LEAN_EXPORT lean_object* l_Lake_Toml_Table_mkEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Table_mkEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ref(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ref___boxed(lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\u"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\\\"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\\""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\r"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\f"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__4_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\t"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__6_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\b"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_ppString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l_Lake_Toml_ppString___closed__0 = (const lean_object*)&l_Lake_Toml_ppString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_ppString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_ppString___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_ppSimpleKey(lean_object*);
static const lean_string_object l_Lake_Toml_ppKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_Toml_ppKey___closed__0 = (const lean_object*)&l_Lake_Toml_ppKey___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_ppKey(lean_object*);
static const lean_string_object l_Lake_Toml_ppInlineArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lake_Toml_ppInlineArray___closed__0 = (const lean_object*)&l_Lake_Toml_ppInlineArray___closed__0_value;
static const lean_string_object l_Lake_Toml_ppInlineArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lake_Toml_ppInlineArray___closed__1 = (const lean_object*)&l_Lake_Toml_ppInlineArray___closed__1_value;
static const lean_string_object l_Lake_Toml_ppInlineArray___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lake_Toml_ppInlineArray___closed__2 = (const lean_object*)&l_Lake_Toml_ppInlineArray___closed__2_value;
static const lean_string_object l_Lake_Toml_Value_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lake_Toml_Value_toString___closed__0 = (const lean_object*)&l_Lake_Toml_Value_toString___closed__0_value;
static const lean_string_object l_Lake_Toml_Value_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lake_Toml_Value_toString___closed__1 = (const lean_object*)&l_Lake_Toml_Value_toString___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " = "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0(size_t, size_t, lean_object*);
static const lean_string_object l_Lake_Toml_ppInlineTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lake_Toml_ppInlineTable___closed__0 = (const lean_object*)&l_Lake_Toml_ppInlineTable___closed__0_value;
static const lean_string_object l_Lake_Toml_ppInlineTable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lake_Toml_ppInlineTable___closed__1 = (const lean_object*)&l_Lake_Toml_ppInlineTable___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Toml_ppInlineTable(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_toString(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_ppInlineArray(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Toml_instToStringValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_Value_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_instToStringValue___closed__0 = (const lean_object*)&l_Lake_Toml_instToStringValue___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instToStringValue = (const lean_object*)&l_Lake_Toml_instToStringValue___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval___closed__0 = (const lean_object*)&l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lake_Toml_ppTable_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[["};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]]\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.Toml.Data.Value"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lake.Toml.ppTable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " = []\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_Toml_ppTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__0_value),((lean_object*)&l_Lake_Toml_instInhabitedValue_default___closed__0_value)}};
static const lean_object* l_Lake_Toml_ppTable___closed__0 = (const lean_object*)&l_Lake_Toml_ppTable___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_ppTable(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_ppTable___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lake_Toml_Value_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 1:
{
lean_object* v_ref_7_; lean_object* v_n_8_; lean_object* v___x_9_; 
v_ref_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ref_7_);
v_n_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_n_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_ref_7_, v_n_8_);
return v___x_9_;
}
case 2:
{
lean_object* v_ref_10_; double v_n_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v_ref_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ref_10_);
v_n_11_ = lean_ctor_get_float(v_t_5_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5_, 1);
v___x_12_ = lean_box_float(v_n_11_);
v___x_13_ = lean_apply_2(v_k_6_, v_ref_10_, v___x_12_);
return v___x_13_;
}
case 3:
{
lean_object* v_ref_14_; uint8_t v_b_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_ref_14_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ref_14_);
v_b_15_ = lean_ctor_get_uint8(v_t_5_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5_, 1);
v___x_16_ = lean_box(v_b_15_);
v___x_17_ = lean_apply_2(v_k_6_, v_ref_14_, v___x_16_);
return v___x_17_;
}
default: 
{
lean_object* v_ref_18_; lean_object* v_s_19_; lean_object* v___x_20_; 
v_ref_18_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ref_18_);
v_s_19_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_s_19_);
lean_dec_ref(v_t_5_);
v___x_20_ = lean_apply_2(v_k_6_, v_ref_18_, v_s_19_);
return v___x_20_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim(lean_object* v_motive__1_21_, lean_object* v_ctorIdx_22_, lean_object* v_t_23_, lean_object* v_h_24_, lean_object* v_k_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_23_, v_k_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ctorElim___boxed(lean_object* v_motive__1_27_, lean_object* v_ctorIdx_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_k_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lake_Toml_Value_ctorElim(v_motive__1_27_, v_ctorIdx_28_, v_t_29_, v_h_30_, v_k_31_);
lean_dec(v_ctorIdx_28_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_string_elim___redArg(lean_object* v_t_33_, lean_object* v_string_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_33_, v_string_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_string_elim(lean_object* v_motive__1_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_string_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_37_, v_string_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_integer_elim___redArg(lean_object* v_t_41_, lean_object* v_integer_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_41_, v_integer_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_integer_elim(lean_object* v_motive__1_44_, lean_object* v_t_45_, lean_object* v_h_46_, lean_object* v_integer_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_45_, v_integer_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_float_elim___redArg(lean_object* v_t_49_, lean_object* v_float_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_49_, v_float_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_float_elim(lean_object* v_motive__1_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_float_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_53_, v_float_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_boolean_elim___redArg(lean_object* v_t_57_, lean_object* v_boolean_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_57_, v_boolean_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_boolean_elim(lean_object* v_motive__1_60_, lean_object* v_t_61_, lean_object* v_h_62_, lean_object* v_boolean_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_61_, v_boolean_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_dateTime_elim___redArg(lean_object* v_t_65_, lean_object* v_dateTime_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_65_, v_dateTime_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_dateTime_elim(lean_object* v_motive__1_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_dateTime_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_69_, v_dateTime_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_array_elim___redArg(lean_object* v_t_73_, lean_object* v_array_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_73_, v_array_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_array_elim(lean_object* v_motive__1_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_array_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_77_, v_array_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table_x27_elim___redArg(lean_object* v_t_81_, lean_object* v_table_x27_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_81_, v_table_x27_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table_x27_elim(lean_object* v_motive__1_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_table_x27_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = l_Lake_Toml_Value_ctorElim___redArg(v_t_85_, v_table_x27_87_);
return v___x_88_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg(lean_object* v_xs_95_, lean_object* v_ys_96_, lean_object* v_x_97_){
_start:
{
lean_object* v_zero_98_; uint8_t v_isZero_99_; 
v_zero_98_ = lean_unsigned_to_nat(0u);
v_isZero_99_ = lean_nat_dec_eq(v_x_97_, v_zero_98_);
if (v_isZero_99_ == 1)
{
lean_dec(v_x_97_);
return v_isZero_99_;
}
else
{
lean_object* v_one_100_; lean_object* v_n_101_; lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v_one_100_ = lean_unsigned_to_nat(1u);
v_n_101_ = lean_nat_sub(v_x_97_, v_one_100_);
lean_dec(v_x_97_);
v___x_102_ = lean_array_fget_borrowed(v_xs_95_, v_n_101_);
v___x_103_ = lean_array_fget_borrowed(v_ys_96_, v_n_101_);
lean_inc(v___x_103_);
lean_inc(v___x_102_);
v___x_104_ = l_Lake_Toml_instBEqValue_beq(v___x_102_, v___x_103_);
if (v___x_104_ == 0)
{
lean_dec(v_n_101_);
return v___x_104_;
}
else
{
v_x_97_ = v_n_101_;
goto _start;
}
}
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instBEqValue_beq(lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
switch(lean_ptr_tag(v_x_106_))
{
case 0:
{
if (lean_ptr_tag(v_x_107_) == 0)
{
lean_object* v_ref_108_; lean_object* v_s_109_; lean_object* v_ref_110_; lean_object* v_s_111_; uint8_t v___x_112_; 
v_ref_108_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_108_);
v_s_109_ = lean_ctor_get(v_x_106_, 1);
lean_inc_ref(v_s_109_);
lean_dec_ref_known(v_x_106_, 2);
v_ref_110_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_110_);
v_s_111_ = lean_ctor_get(v_x_107_, 1);
lean_inc_ref(v_s_111_);
lean_dec_ref_known(v_x_107_, 2);
v___x_112_ = l_Lean_Syntax_structEq(v_ref_108_, v_ref_110_);
lean_dec(v_ref_110_);
lean_dec(v_ref_108_);
if (v___x_112_ == 0)
{
lean_dec_ref(v_s_111_);
lean_dec_ref(v_s_109_);
return v___x_112_;
}
else
{
uint8_t v___x_113_; 
v___x_113_ = lean_string_dec_eq(v_s_109_, v_s_111_);
lean_dec_ref(v_s_111_);
lean_dec_ref(v_s_109_);
return v___x_113_;
}
}
else
{
uint8_t v___x_114_; 
lean_dec_ref_known(v_x_106_, 2);
lean_dec_ref(v_x_107_);
v___x_114_ = 0;
return v___x_114_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_107_) == 1)
{
lean_object* v_ref_115_; lean_object* v_n_116_; lean_object* v_ref_117_; lean_object* v_n_118_; uint8_t v___x_119_; 
v_ref_115_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_115_);
v_n_116_ = lean_ctor_get(v_x_106_, 1);
lean_inc(v_n_116_);
lean_dec_ref_known(v_x_106_, 2);
v_ref_117_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_117_);
v_n_118_ = lean_ctor_get(v_x_107_, 1);
lean_inc(v_n_118_);
lean_dec_ref_known(v_x_107_, 2);
v___x_119_ = l_Lean_Syntax_structEq(v_ref_115_, v_ref_117_);
lean_dec(v_ref_117_);
lean_dec(v_ref_115_);
if (v___x_119_ == 0)
{
lean_dec(v_n_118_);
lean_dec(v_n_116_);
return v___x_119_;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = lean_int_dec_eq(v_n_116_, v_n_118_);
lean_dec(v_n_118_);
lean_dec(v_n_116_);
return v___x_120_;
}
}
else
{
uint8_t v___x_121_; 
lean_dec_ref_known(v_x_106_, 2);
lean_dec_ref(v_x_107_);
v___x_121_ = 0;
return v___x_121_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_107_) == 2)
{
lean_object* v_ref_122_; double v_n_123_; lean_object* v_ref_124_; double v_n_125_; uint8_t v___x_126_; 
v_ref_122_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_122_);
v_n_123_ = lean_ctor_get_float(v_x_106_, sizeof(void*)*1);
lean_dec_ref_known(v_x_106_, 1);
v_ref_124_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_124_);
v_n_125_ = lean_ctor_get_float(v_x_107_, sizeof(void*)*1);
lean_dec_ref_known(v_x_107_, 1);
v___x_126_ = l_Lean_Syntax_structEq(v_ref_122_, v_ref_124_);
lean_dec(v_ref_124_);
lean_dec(v_ref_122_);
if (v___x_126_ == 0)
{
return v___x_126_;
}
else
{
uint8_t v___x_127_; 
v___x_127_ = lean_float_beq(v_n_123_, v_n_125_);
return v___x_127_;
}
}
else
{
uint8_t v___x_128_; 
lean_dec_ref_known(v_x_106_, 1);
lean_dec_ref(v_x_107_);
v___x_128_ = 0;
return v___x_128_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_107_) == 3)
{
lean_object* v_ref_129_; uint8_t v_b_130_; lean_object* v_ref_131_; uint8_t v_b_132_; uint8_t v___x_133_; 
v_ref_129_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_129_);
v_b_130_ = lean_ctor_get_uint8(v_x_106_, sizeof(void*)*1);
lean_dec_ref_known(v_x_106_, 1);
v_ref_131_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_131_);
v_b_132_ = lean_ctor_get_uint8(v_x_107_, sizeof(void*)*1);
lean_dec_ref_known(v_x_107_, 1);
v___x_133_ = l_Lean_Syntax_structEq(v_ref_129_, v_ref_131_);
lean_dec(v_ref_131_);
lean_dec(v_ref_129_);
if (v___x_133_ == 0)
{
return v___x_133_;
}
else
{
if (v_b_132_ == 0)
{
if (v_b_130_ == 0)
{
return v___x_133_;
}
else
{
return v_b_132_;
}
}
else
{
return v_b_130_;
}
}
}
else
{
uint8_t v___x_134_; 
lean_dec_ref_known(v_x_106_, 1);
lean_dec_ref(v_x_107_);
v___x_134_ = 0;
return v___x_134_;
}
}
case 4:
{
if (lean_ptr_tag(v_x_107_) == 4)
{
lean_object* v_ref_135_; lean_object* v_dt_136_; lean_object* v_ref_137_; lean_object* v_dt_138_; uint8_t v___x_139_; 
v_ref_135_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_135_);
v_dt_136_ = lean_ctor_get(v_x_106_, 1);
lean_inc_ref(v_dt_136_);
lean_dec_ref_known(v_x_106_, 2);
v_ref_137_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_137_);
v_dt_138_ = lean_ctor_get(v_x_107_, 1);
lean_inc_ref(v_dt_138_);
lean_dec_ref_known(v_x_107_, 2);
v___x_139_ = l_Lean_Syntax_structEq(v_ref_135_, v_ref_137_);
lean_dec(v_ref_137_);
lean_dec(v_ref_135_);
if (v___x_139_ == 0)
{
lean_dec_ref(v_dt_138_);
lean_dec_ref(v_dt_136_);
return v___x_139_;
}
else
{
uint8_t v___x_140_; 
v___x_140_ = l_Lake_Toml_instDecidableEqDateTime_decEq(v_dt_136_, v_dt_138_);
return v___x_140_;
}
}
else
{
uint8_t v___x_141_; 
lean_dec_ref_known(v_x_106_, 2);
lean_dec_ref(v_x_107_);
v___x_141_ = 0;
return v___x_141_;
}
}
case 5:
{
if (lean_ptr_tag(v_x_107_) == 5)
{
lean_object* v_ref_142_; lean_object* v_xs_143_; lean_object* v_ref_144_; lean_object* v_xs_145_; uint8_t v___x_146_; 
v_ref_142_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_142_);
v_xs_143_ = lean_ctor_get(v_x_106_, 1);
lean_inc_ref(v_xs_143_);
lean_dec_ref_known(v_x_106_, 2);
v_ref_144_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_144_);
v_xs_145_ = lean_ctor_get(v_x_107_, 1);
lean_inc_ref(v_xs_145_);
lean_dec_ref_known(v_x_107_, 2);
v___x_146_ = l_Lean_Syntax_structEq(v_ref_142_, v_ref_144_);
lean_dec(v_ref_144_);
lean_dec(v_ref_142_);
if (v___x_146_ == 0)
{
lean_dec_ref(v_xs_145_);
lean_dec_ref(v_xs_143_);
return v___x_146_;
}
else
{
lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v___x_147_ = lean_array_get_size(v_xs_143_);
v___x_148_ = lean_array_get_size(v_xs_145_);
v___x_149_ = lean_nat_dec_eq(v___x_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_dec_ref(v_xs_145_);
lean_dec_ref(v_xs_143_);
return v___x_149_;
}
else
{
uint8_t v___x_150_; 
v___x_150_ = l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg(v_xs_143_, v_xs_145_, v___x_147_);
lean_dec_ref(v_xs_145_);
lean_dec_ref(v_xs_143_);
return v___x_150_;
}
}
}
else
{
uint8_t v___x_151_; 
lean_dec_ref_known(v_x_106_, 2);
lean_dec_ref(v_x_107_);
v___x_151_ = 0;
return v___x_151_;
}
}
case 6:
{
if (lean_ptr_tag(v_x_107_) == 6)
{
lean_object* v_ref_152_; lean_object* v_xs_153_; lean_object* v_ref_154_; lean_object* v_xs_155_; uint8_t v___x_156_; 
v_ref_152_ = lean_ctor_get(v_x_106_, 0);
lean_inc(v_ref_152_);
v_xs_153_ = lean_ctor_get(v_x_106_, 1);
lean_inc_ref(v_xs_153_);
lean_dec_ref_known(v_x_106_, 2);
v_ref_154_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_ref_154_);
v_xs_155_ = lean_ctor_get(v_x_107_, 1);
lean_inc_ref(v_xs_155_);
lean_dec_ref_known(v_x_107_, 2);
v___x_156_ = l_Lean_Syntax_structEq(v_ref_152_, v_ref_154_);
lean_dec(v_ref_154_);
lean_dec(v_ref_152_);
if (v___x_156_ == 0)
{
lean_dec_ref(v_xs_155_);
lean_dec_ref(v_xs_153_);
return v___x_156_;
}
else
{
uint8_t v___x_157_; 
v___x_157_ = l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg(v_xs_153_, v_xs_155_);
lean_dec_ref(v_xs_155_);
lean_dec_ref(v_xs_153_);
return v___x_157_;
}
}
else
{
uint8_t v___x_158_; 
lean_dec_ref_known(v_x_106_, 2);
lean_dec_ref(v_x_107_);
v___x_158_ = 0;
return v___x_158_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg(lean_object* v_xs_159_, lean_object* v_ys_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_zero_162_; uint8_t v_isZero_163_; 
v_zero_162_ = lean_unsigned_to_nat(0u);
v_isZero_163_ = lean_nat_dec_eq(v_x_161_, v_zero_162_);
if (v_isZero_163_ == 1)
{
lean_dec(v_x_161_);
return v_isZero_163_;
}
else
{
lean_object* v_one_164_; lean_object* v_n_165_; lean_object* v___x_166_; lean_object* v_fst_167_; lean_object* v_snd_168_; lean_object* v___x_169_; lean_object* v_fst_170_; lean_object* v_snd_171_; uint8_t v___x_172_; 
v_one_164_ = lean_unsigned_to_nat(1u);
v_n_165_ = lean_nat_sub(v_x_161_, v_one_164_);
lean_dec(v_x_161_);
v___x_166_ = lean_array_fget_borrowed(v_xs_159_, v_n_165_);
v_fst_167_ = lean_ctor_get(v___x_166_, 0);
v_snd_168_ = lean_ctor_get(v___x_166_, 1);
v___x_169_ = lean_array_fget_borrowed(v_ys_160_, v_n_165_);
v_fst_170_ = lean_ctor_get(v___x_169_, 0);
v_snd_171_ = lean_ctor_get(v___x_169_, 1);
v___x_172_ = lean_name_eq(v_fst_167_, v_fst_170_);
if (v___x_172_ == 0)
{
lean_dec(v_n_165_);
return v___x_172_;
}
else
{
uint8_t v___x_173_; 
lean_inc(v_snd_171_);
lean_inc(v_snd_168_);
v___x_173_ = l_Lake_Toml_instBEqValue_beq(v_snd_168_, v_snd_171_);
if (v___x_173_ == 0)
{
lean_dec(v_n_165_);
return v___x_173_;
}
else
{
v_x_161_ = v_n_165_;
goto _start;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg(lean_object* v_self_175_, lean_object* v_other_176_){
_start:
{
lean_object* v_items_177_; lean_object* v_items_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_items_177_ = lean_ctor_get(v_self_175_, 0);
v_items_178_ = lean_ctor_get(v_other_176_, 0);
v___x_179_ = lean_array_get_size(v_items_177_);
v___x_180_ = lean_array_get_size(v_items_178_);
v___x_181_ = lean_nat_dec_eq(v___x_179_, v___x_180_);
if (v___x_181_ == 0)
{
return v___x_181_;
}
else
{
uint8_t v___x_182_; 
v___x_182_ = l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg(v_items_177_, v_items_178_, v___x_179_);
return v___x_182_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg___boxed(lean_object* v_self_183_, lean_object* v_other_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg(v_self_183_, v_other_184_);
lean_dec_ref(v_other_184_);
lean_dec_ref(v_self_183_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg___boxed(lean_object* v_xs_187_, lean_object* v_ys_188_, lean_object* v_x_189_){
_start:
{
uint8_t v_res_190_; lean_object* v_r_191_; 
v_res_190_ = l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg(v_xs_187_, v_ys_188_, v_x_189_);
lean_dec_ref(v_ys_188_);
lean_dec_ref(v_xs_187_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg___boxed(lean_object* v_xs_192_, lean_object* v_ys_193_, lean_object* v_x_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg(v_xs_192_, v_ys_193_, v_x_194_);
lean_dec_ref(v_ys_193_);
lean_dec_ref(v_xs_192_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instBEqValue_beq___boxed(lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
uint8_t v_res_199_; lean_object* v_r_200_; 
v_res_199_ = l_Lake_Toml_instBEqValue_beq(v_x_197_, v_x_198_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0(lean_object* v_xs_201_, lean_object* v_ys_202_, lean_object* v_hsz_203_, lean_object* v_x_204_, lean_object* v_x_205_){
_start:
{
uint8_t v___x_206_; 
v___x_206_ = l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg(v_xs_201_, v_ys_202_, v_x_204_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___boxed(lean_object* v_xs_207_, lean_object* v_ys_208_, lean_object* v_hsz_209_, lean_object* v_x_210_, lean_object* v_x_211_){
_start:
{
uint8_t v_res_212_; lean_object* v_r_213_; 
v_res_212_ = l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0(v_xs_207_, v_ys_208_, v_hsz_209_, v_x_210_, v_x_211_);
lean_dec_ref(v_ys_208_);
lean_dec_ref(v_xs_207_);
v_r_213_ = lean_box(v_res_212_);
return v_r_213_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1(lean_object* v_cmp_214_, lean_object* v_self_215_, lean_object* v_other_216_){
_start:
{
uint8_t v___x_217_; 
v___x_217_ = l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___redArg(v_self_215_, v_other_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1___boxed(lean_object* v_cmp_218_, lean_object* v_self_219_, lean_object* v_other_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1(v_cmp_218_, v_self_219_, v_other_220_);
lean_dec_ref(v_other_220_);
lean_dec_ref(v_self_219_);
lean_dec_ref(v_cmp_218_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1(lean_object* v_xs_223_, lean_object* v_ys_224_, lean_object* v_hsz_225_, lean_object* v_x_226_, lean_object* v_x_227_){
_start:
{
uint8_t v___x_228_; 
v___x_228_ = l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg(v_xs_223_, v_ys_224_, v_x_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___boxed(lean_object* v_xs_229_, lean_object* v_ys_230_, lean_object* v_hsz_231_, lean_object* v_x_232_, lean_object* v_x_233_){
_start:
{
uint8_t v_res_234_; lean_object* v_r_235_; 
v_res_234_ = l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1(v_xs_229_, v_ys_230_, v_hsz_231_, v_x_232_, v_x_233_);
lean_dec_ref(v_ys_230_);
lean_dec_ref(v_xs_229_);
v_r_235_ = lean_box(v_res_234_);
return v_r_235_;
}
}
static lean_object* _init_l_Lake_Toml_Table_empty___closed__0(void){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lake_Toml_RBDict_empty___redArg();
return v___x_238_;
}
}
static lean_object* _init_l_Lake_Toml_Table_empty(void){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lean_obj_once(&l_Lake_Toml_Table_empty___closed__0, &l_Lake_Toml_Table_empty___closed__0_once, _init_l_Lake_Toml_Table_empty___closed__0);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Table_mkEmpty(lean_object* v_capacity_240_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = l_Lake_Toml_RBDict_mkEmpty___redArg(v_capacity_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Table_mkEmpty___boxed(lean_object* v_capacity_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Lake_Toml_Table_mkEmpty(v_capacity_242_);
lean_dec(v_capacity_242_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_table(lean_object* v_ref_244_, lean_object* v_t_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_246_, 0, v_ref_244_);
lean_ctor_set(v___x_246_, 1, v_t_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ref(lean_object* v_x_247_){
_start:
{
lean_object* v_ref_248_; 
v_ref_248_ = lean_ctor_get(v_x_247_, 0);
lean_inc(v_ref_248_);
return v_ref_248_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_ref___boxed(lean_object* v_x_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lake_Toml_Value_ref(v_x_249_);
lean_dec_ref(v_x_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg(lean_object* v___x_259_, lean_object* v_s_260_, lean_object* v_a_261_, lean_object* v_b_262_){
_start:
{
uint8_t v_decide_263_; 
v_decide_263_ = lean_nat_dec_eq(v_a_261_, v___x_259_);
if (v_decide_263_ == 0)
{
uint32_t v___x_264_; lean_object* v___x_265_; uint32_t v___x_278_; uint8_t v___x_279_; 
v___x_264_ = lean_string_utf8_get_fast(v_s_260_, v_a_261_);
v___x_265_ = lean_string_utf8_next_fast(v_s_260_, v_a_261_);
lean_dec(v_a_261_);
v___x_278_ = 8;
v___x_279_ = lean_uint32_dec_eq(v___x_264_, v___x_278_);
if (v___x_279_ == 0)
{
uint32_t v___x_280_; uint8_t v___x_281_; 
v___x_280_ = 9;
v___x_281_ = lean_uint32_dec_eq(v___x_264_, v___x_280_);
if (v___x_281_ == 0)
{
uint32_t v___x_282_; uint8_t v___x_283_; 
v___x_282_ = 10;
v___x_283_ = lean_uint32_dec_eq(v___x_264_, v___x_282_);
if (v___x_283_ == 0)
{
uint32_t v___x_284_; uint8_t v___x_285_; 
v___x_284_ = 12;
v___x_285_ = lean_uint32_dec_eq(v___x_264_, v___x_284_);
if (v___x_285_ == 0)
{
uint32_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = 13;
v___x_287_ = lean_uint32_dec_eq(v___x_264_, v___x_286_);
if (v___x_287_ == 0)
{
uint32_t v___x_288_; uint8_t v___x_289_; 
v___x_288_ = 34;
v___x_289_ = lean_uint32_dec_eq(v___x_264_, v___x_288_);
if (v___x_289_ == 0)
{
uint32_t v___x_290_; uint8_t v___x_291_; 
v___x_290_ = 92;
v___x_291_ = lean_uint32_dec_eq(v___x_264_, v___x_290_);
if (v___x_291_ == 0)
{
uint32_t v___x_292_; uint8_t v___x_293_; 
v___x_292_ = 32;
v___x_293_ = lean_uint32_dec_lt(v___x_264_, v___x_292_);
if (v___x_293_ == 0)
{
uint32_t v___x_294_; uint8_t v___x_295_; 
v___x_294_ = 127;
v___x_295_ = lean_uint32_dec_eq(v___x_264_, v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; 
v___x_296_ = lean_string_push(v_b_262_, v___x_264_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_296_;
goto _start;
}
else
{
goto v___jp_266_;
}
}
else
{
goto v___jp_266_;
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__1));
v___x_299_ = lean_string_append(v_b_262_, v___x_298_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_299_;
goto _start;
}
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__2));
v___x_302_ = lean_string_append(v_b_262_, v___x_301_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_302_;
goto _start;
}
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__3));
v___x_305_ = lean_string_append(v_b_262_, v___x_304_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_305_;
goto _start;
}
}
else
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__4));
v___x_308_ = lean_string_append(v_b_262_, v___x_307_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_308_;
goto _start;
}
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__5));
v___x_311_ = lean_string_append(v_b_262_, v___x_310_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_311_;
goto _start;
}
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__6));
v___x_314_ = lean_string_append(v_b_262_, v___x_313_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_314_;
goto _start;
}
}
else
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__7));
v___x_317_ = lean_string_append(v_b_262_, v___x_316_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_317_;
goto _start;
}
v___jp_266_:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint32_t v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_267_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___closed__0));
v___x_268_ = lean_string_append(v_b_262_, v___x_267_);
v___x_269_ = lean_unsigned_to_nat(16u);
v___x_270_ = lean_uint32_to_nat(v___x_264_);
v___x_271_ = l_Nat_toDigits(v___x_269_, v___x_270_);
v___x_272_ = lean_string_mk(v___x_271_);
v___x_273_ = 48;
v___x_274_ = lean_unsigned_to_nat(4u);
v___x_275_ = l_Lake_lpadAscii(v___x_272_, v___x_273_, v___x_274_);
lean_dec_ref(v___x_272_);
v___x_276_ = lean_string_append(v___x_268_, v___x_275_);
lean_dec_ref(v___x_275_);
v_a_261_ = v___x_265_;
v_b_262_ = v___x_276_;
goto _start;
}
}
else
{
lean_dec(v_a_261_);
return v_b_262_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg___boxed(lean_object* v___x_319_, lean_object* v_s_320_, lean_object* v_a_321_, lean_object* v_b_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg(v___x_319_, v_s_320_, v_a_321_, v_b_322_);
lean_dec_ref(v_s_320_);
lean_dec(v___x_319_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppString(lean_object* v_s_325_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v_s_329_; uint32_t v___x_330_; lean_object* v___x_331_; 
v___x_326_ = ((lean_object*)(l_Lake_Toml_ppString___closed__0));
v___x_327_ = lean_string_utf8_byte_size(v_s_325_);
v___x_328_ = lean_unsigned_to_nat(0u);
v_s_329_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg(v___x_327_, v_s_325_, v___x_328_, v___x_326_);
v___x_330_ = 34;
v___x_331_ = lean_string_push(v_s_329_, v___x_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppString___boxed(lean_object* v_s_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lake_Toml_ppString(v_s_332_);
lean_dec_ref(v_s_332_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0(lean_object* v___x_334_, lean_object* v___x_335_, lean_object* v_s_336_, lean_object* v_inst_337_, lean_object* v_R_338_, lean_object* v_a_339_, lean_object* v_b_340_, lean_object* v_c_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___redArg(v___x_335_, v_s_336_, v_a_339_, v_b_340_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0___boxed(lean_object* v___x_343_, lean_object* v___x_344_, lean_object* v_s_345_, lean_object* v_inst_346_, lean_object* v_R_347_, lean_object* v_a_348_, lean_object* v_b_349_, lean_object* v_c_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_ppString_spec__0(v___x_343_, v___x_344_, v_s_345_, v_inst_346_, v_R_347_, v_a_348_, v_b_349_, v_c_350_);
lean_dec_ref(v_s_345_);
lean_dec(v___x_344_);
lean_dec_ref(v___x_343_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0(lean_object* v_s_352_, lean_object* v_pos_353_){
_start:
{
lean_object* v_str_354_; lean_object* v_startInclusive_355_; lean_object* v_endExclusive_356_; lean_object* v___x_357_; lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v_decide_366_; 
v_str_354_ = lean_ctor_get(v_s_352_, 0);
v_startInclusive_355_ = lean_ctor_get(v_s_352_, 1);
v_endExclusive_356_ = lean_ctor_get(v_s_352_, 2);
v___x_357_ = lean_nat_add(v_startInclusive_355_, v_pos_353_);
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = lean_nat_sub(v_endExclusive_356_, v___x_357_);
v_decide_366_ = lean_nat_dec_eq(v___x_364_, v___x_365_);
lean_dec(v___x_365_);
if (v_decide_366_ == 0)
{
uint32_t v___x_367_; uint32_t v___x_383_; uint8_t v___x_384_; 
v___x_367_ = lean_string_utf8_get_fast(v_str_354_, v___x_357_);
v___x_383_ = 65;
v___x_384_ = lean_uint32_dec_le(v___x_383_, v___x_367_);
if (v___x_384_ == 0)
{
goto v___jp_378_;
}
else
{
uint32_t v___x_385_; uint8_t v___x_386_; 
v___x_385_ = 90;
v___x_386_ = lean_uint32_dec_le(v___x_367_, v___x_385_);
if (v___x_386_ == 0)
{
goto v___jp_378_;
}
else
{
goto v___jp_358_;
}
}
v___jp_368_:
{
uint32_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 95;
v___x_370_ = lean_uint32_dec_eq(v___x_367_, v___x_369_);
if (v___x_370_ == 0)
{
uint32_t v___x_371_; uint8_t v___x_372_; 
v___x_371_ = 45;
v___x_372_ = lean_uint32_dec_eq(v___x_367_, v___x_371_);
if (v___x_372_ == 0)
{
lean_dec(v___x_357_);
return v_pos_353_;
}
else
{
goto v___jp_358_;
}
}
else
{
goto v___jp_358_;
}
}
v___jp_373_:
{
uint32_t v___x_374_; uint8_t v___x_375_; 
v___x_374_ = 48;
v___x_375_ = lean_uint32_dec_le(v___x_374_, v___x_367_);
if (v___x_375_ == 0)
{
goto v___jp_368_;
}
else
{
uint32_t v___x_376_; uint8_t v___x_377_; 
v___x_376_ = 57;
v___x_377_ = lean_uint32_dec_le(v___x_367_, v___x_376_);
if (v___x_377_ == 0)
{
goto v___jp_368_;
}
else
{
goto v___jp_358_;
}
}
}
v___jp_378_:
{
uint32_t v___x_379_; uint8_t v___x_380_; 
v___x_379_ = 97;
v___x_380_ = lean_uint32_dec_le(v___x_379_, v___x_367_);
if (v___x_380_ == 0)
{
goto v___jp_373_;
}
else
{
uint32_t v___x_381_; uint8_t v___x_382_; 
v___x_381_ = 122;
v___x_382_ = lean_uint32_dec_le(v___x_367_, v___x_381_);
if (v___x_382_ == 0)
{
goto v___jp_373_;
}
else
{
goto v___jp_358_;
}
}
}
}
else
{
lean_dec(v___x_357_);
return v_pos_353_;
}
v___jp_358_:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_359_ = lean_string_utf8_next_fast(v_str_354_, v___x_357_);
v___x_360_ = lean_nat_sub(v___x_359_, v___x_357_);
lean_dec(v___x_357_);
v___x_361_ = lean_nat_add(v_pos_353_, v___x_360_);
lean_dec(v___x_360_);
v___x_362_ = lean_nat_dec_lt(v_pos_353_, v___x_361_);
if (v___x_362_ == 0)
{
lean_dec(v___x_361_);
return v_pos_353_;
}
else
{
lean_dec(v_pos_353_);
v_pos_353_ = v___x_361_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0___boxed(lean_object* v_s_387_, lean_object* v_pos_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0(v_s_387_, v_pos_388_);
lean_dec_ref(v_s_387_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppSimpleKey(lean_object* v_k_390_){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v_decide_395_; 
v___x_391_ = lean_unsigned_to_nat(0u);
v___x_392_ = lean_string_utf8_byte_size(v_k_390_);
lean_inc_ref(v_k_390_);
v___x_393_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_393_, 0, v_k_390_);
lean_ctor_set(v___x_393_, 1, v___x_391_);
lean_ctor_set(v___x_393_, 2, v___x_392_);
v___x_394_ = l_String_Slice_Pos_skipWhile___at___00Lake_Toml_ppSimpleKey_spec__0(v___x_393_, v___x_391_);
lean_dec_ref_known(v___x_393_, 3);
v_decide_395_ = lean_nat_dec_eq(v___x_394_, v___x_392_);
lean_dec(v___x_394_);
if (v_decide_395_ == 0)
{
lean_object* v___x_396_; 
v___x_396_ = l_Lake_Toml_ppString(v_k_390_);
lean_dec_ref(v_k_390_);
return v___x_396_;
}
else
{
return v_k_390_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppKey(lean_object* v_k_398_){
_start:
{
if (lean_obj_tag(v_k_398_) == 1)
{
lean_object* v_pre_399_; lean_object* v_str_400_; uint8_t v___x_401_; 
v_pre_399_ = lean_ctor_get(v_k_398_, 0);
lean_inc(v_pre_399_);
v_str_400_ = lean_ctor_get(v_k_398_, 1);
lean_inc_ref(v_str_400_);
lean_dec_ref_known(v_k_398_, 2);
v___x_401_ = l_Lean_Name_isAnonymous(v_pre_399_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_402_ = l_Lake_Toml_ppKey(v_pre_399_);
v___x_403_ = ((lean_object*)(l_Lake_Toml_ppKey___closed__0));
v___x_404_ = lean_string_append(v___x_402_, v___x_403_);
v___x_405_ = l_Lake_Toml_ppSimpleKey(v_str_400_);
v___x_406_ = lean_string_append(v___x_404_, v___x_405_);
lean_dec_ref(v___x_405_);
return v___x_406_;
}
else
{
lean_object* v___x_407_; 
lean_dec(v_pre_399_);
v___x_407_ = l_Lake_Toml_ppSimpleKey(v_str_400_);
return v___x_407_;
}
}
else
{
lean_object* v___x_408_; 
lean_dec(v_k_398_);
v___x_408_ = ((lean_object*)(l_Lake_Toml_instInhabitedValue_default___closed__0));
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0(size_t v_sz_415_, size_t v_i_416_, lean_object* v_bs_417_){
_start:
{
uint8_t v___x_418_; 
v___x_418_ = lean_usize_dec_lt(v_i_416_, v_sz_415_);
if (v___x_418_ == 0)
{
return v_bs_417_;
}
else
{
lean_object* v_v_419_; lean_object* v_fst_420_; lean_object* v_snd_421_; lean_object* v___x_422_; lean_object* v_bs_x27_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; size_t v___x_429_; size_t v___x_430_; lean_object* v___x_431_; 
v_v_419_ = lean_array_uget_borrowed(v_bs_417_, v_i_416_);
v_fst_420_ = lean_ctor_get(v_v_419_, 0);
lean_inc(v_fst_420_);
v_snd_421_ = lean_ctor_get(v_v_419_, 1);
lean_inc(v_snd_421_);
v___x_422_ = lean_unsigned_to_nat(0u);
v_bs_x27_423_ = lean_array_uset(v_bs_417_, v_i_416_, v___x_422_);
v___x_424_ = l_Lake_Toml_ppKey(v_fst_420_);
v___x_425_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0));
v___x_426_ = lean_string_append(v___x_424_, v___x_425_);
v___x_427_ = l_Lake_Toml_Value_toString(v_snd_421_);
v___x_428_ = lean_string_append(v___x_426_, v___x_427_);
lean_dec_ref(v___x_427_);
v___x_429_ = ((size_t)1ULL);
v___x_430_ = lean_usize_add(v_i_416_, v___x_429_);
v___x_431_ = lean_array_uset(v_bs_x27_423_, v_i_416_, v___x_428_);
v_i_416_ = v___x_430_;
v_bs_417_ = v___x_431_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppInlineTable(lean_object* v_t_435_){
_start:
{
lean_object* v_items_436_; size_t v_sz_437_; size_t v___x_438_; lean_object* v_xs_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v_items_436_ = lean_ctor_get(v_t_435_, 0);
lean_inc_ref(v_items_436_);
lean_dec_ref(v_t_435_);
v_sz_437_ = lean_array_size(v_items_436_);
v___x_438_ = ((size_t)0ULL);
v_xs_439_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0(v_sz_437_, v___x_438_, v_items_436_);
v___x_440_ = ((lean_object*)(l_Lake_Toml_ppInlineTable___closed__0));
v___x_441_ = ((lean_object*)(l_Lake_Toml_ppInlineArray___closed__1));
v___x_442_ = lean_array_to_list(v_xs_439_);
v___x_443_ = l_String_intercalate(v___x_441_, v___x_442_);
v___x_444_ = lean_string_append(v___x_440_, v___x_443_);
lean_dec_ref(v___x_443_);
v___x_445_ = ((lean_object*)(l_Lake_Toml_ppInlineTable___closed__1));
v___x_446_ = lean_string_append(v___x_444_, v___x_445_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Value_toString(lean_object* v_v_447_){
_start:
{
switch(lean_ptr_tag(v_v_447_))
{
case 0:
{
lean_object* v_s_448_; lean_object* v___x_449_; 
v_s_448_ = lean_ctor_get(v_v_447_, 1);
lean_inc_ref(v_s_448_);
lean_dec_ref_known(v_v_447_, 2);
v___x_449_ = l_Lake_Toml_ppString(v_s_448_);
lean_dec_ref(v_s_448_);
return v___x_449_;
}
case 1:
{
lean_object* v_n_450_; lean_object* v___x_451_; 
v_n_450_ = lean_ctor_get(v_v_447_, 1);
lean_inc(v_n_450_);
lean_dec_ref_known(v_v_447_, 2);
v___x_451_ = l_Int_repr(v_n_450_);
lean_dec(v_n_450_);
return v___x_451_;
}
case 2:
{
double v_n_452_; lean_object* v___x_453_; 
v_n_452_ = lean_ctor_get_float(v_v_447_, sizeof(void*)*1);
lean_dec_ref_known(v_v_447_, 1);
v___x_453_ = lean_float_to_string(v_n_452_);
return v___x_453_;
}
case 3:
{
uint8_t v_b_454_; 
v_b_454_ = lean_ctor_get_uint8(v_v_447_, sizeof(void*)*1);
lean_dec_ref_known(v_v_447_, 1);
if (v_b_454_ == 0)
{
lean_object* v___x_455_; 
v___x_455_ = ((lean_object*)(l_Lake_Toml_Value_toString___closed__0));
return v___x_455_;
}
else
{
lean_object* v___x_456_; 
v___x_456_ = ((lean_object*)(l_Lake_Toml_Value_toString___closed__1));
return v___x_456_;
}
}
case 4:
{
lean_object* v_dt_457_; lean_object* v___x_458_; 
v_dt_457_ = lean_ctor_get(v_v_447_, 1);
lean_inc_ref(v_dt_457_);
lean_dec_ref_known(v_v_447_, 2);
v___x_458_ = l_Lake_Toml_DateTime_toString(v_dt_457_);
lean_dec_ref(v_dt_457_);
return v___x_458_;
}
case 5:
{
lean_object* v_xs_459_; lean_object* v___x_460_; 
v_xs_459_ = lean_ctor_get(v_v_447_, 1);
lean_inc_ref(v_xs_459_);
lean_dec_ref_known(v_v_447_, 2);
v___x_460_ = l_Lake_Toml_ppInlineArray(v_xs_459_);
return v___x_460_;
}
case 6:
{
lean_object* v_xs_461_; lean_object* v___x_462_; 
v_xs_461_ = lean_ctor_get(v_v_447_, 1);
lean_inc_ref(v_xs_461_);
lean_dec_ref_known(v_v_447_, 2);
v___x_462_ = l_Lake_Toml_ppInlineTable(v_xs_461_);
return v___x_462_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3(size_t v_sz_463_, size_t v_i_464_, lean_object* v_bs_465_){
_start:
{
uint8_t v___x_466_; 
v___x_466_ = lean_usize_dec_lt(v_i_464_, v_sz_463_);
if (v___x_466_ == 0)
{
return v_bs_465_;
}
else
{
lean_object* v_v_467_; lean_object* v___x_468_; lean_object* v_bs_x27_469_; lean_object* v___x_470_; size_t v___x_471_; size_t v___x_472_; lean_object* v___x_473_; 
v_v_467_ = lean_array_uget(v_bs_465_, v_i_464_);
v___x_468_ = lean_unsigned_to_nat(0u);
v_bs_x27_469_ = lean_array_uset(v_bs_465_, v_i_464_, v___x_468_);
v___x_470_ = l_Lake_Toml_Value_toString(v_v_467_);
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_464_, v___x_471_);
v___x_473_ = lean_array_uset(v_bs_x27_469_, v_i_464_, v___x_470_);
v_i_464_ = v___x_472_;
v_bs_465_ = v___x_473_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppInlineArray(lean_object* v_vs_475_){
_start:
{
size_t v_sz_476_; size_t v___x_477_; lean_object* v_xs_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_sz_476_ = lean_array_size(v_vs_475_);
v___x_477_ = ((size_t)0ULL);
v_xs_478_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3(v_sz_476_, v___x_477_, v_vs_475_);
v___x_479_ = ((lean_object*)(l_Lake_Toml_ppInlineArray___closed__0));
v___x_480_ = ((lean_object*)(l_Lake_Toml_ppInlineArray___closed__1));
v___x_481_ = lean_array_to_list(v_xs_478_);
v___x_482_ = l_String_intercalate(v___x_480_, v___x_481_);
v___x_483_ = lean_string_append(v___x_479_, v___x_482_);
lean_dec_ref(v___x_482_);
v___x_484_ = ((lean_object*)(l_Lake_Toml_ppInlineArray___closed__2));
v___x_485_ = lean_string_append(v___x_483_, v___x_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3___boxed(lean_object* v_sz_486_, lean_object* v_i_487_, lean_object* v_bs_488_){
_start:
{
size_t v_sz_boxed_489_; size_t v_i_boxed_490_; lean_object* v_res_491_; 
v_sz_boxed_489_ = lean_unbox_usize(v_sz_486_);
lean_dec(v_sz_486_);
v_i_boxed_490_ = lean_unbox_usize(v_i_487_);
lean_dec(v_i_487_);
v_res_491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineArray_spec__3(v_sz_boxed_489_, v_i_boxed_490_, v_bs_488_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___boxed(lean_object* v_sz_492_, lean_object* v_i_493_, lean_object* v_bs_494_){
_start:
{
size_t v_sz_boxed_495_; size_t v_i_boxed_496_; lean_object* v_res_497_; 
v_sz_boxed_495_ = lean_unbox_usize(v_sz_492_);
lean_dec(v_sz_492_);
v_i_boxed_496_ = lean_unbox_usize(v_i_493_);
lean_dec(v_i_493_);
v_res_497_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0(v_sz_boxed_495_, v_i_boxed_496_, v_bs_494_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval(lean_object* v_s_501_, lean_object* v_k_502_, lean_object* v_v_503_){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_504_ = l_Lake_Toml_ppKey(v_k_502_);
v___x_505_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0));
v___x_506_ = lean_string_append(v___x_504_, v___x_505_);
v___x_507_ = l_Lake_Toml_Value_toString(v_v_503_);
v___x_508_ = lean_string_append(v___x_506_, v___x_507_);
lean_dec_ref(v___x_507_);
v___x_509_ = ((lean_object*)(l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval___closed__0));
v___x_510_ = lean_string_append(v___x_508_, v___x_509_);
v___x_511_ = lean_string_append(v_s_501_, v___x_510_);
lean_dec_ref(v___x_510_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lake_Toml_ppTable_spec__2(lean_object* v_msg_512_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = ((lean_object*)(l_Lake_Toml_instInhabitedValue_default___closed__0));
v___x_514_ = lean_panic_fn_borrowed(v___x_513_, v_msg_512_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1(lean_object* v_as_515_, size_t v_i_516_, size_t v_stop_517_, lean_object* v_b_518_){
_start:
{
uint8_t v___x_519_; 
v___x_519_ = lean_usize_dec_eq(v_i_516_, v_stop_517_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; lean_object* v_fst_521_; lean_object* v_snd_522_; lean_object* v___x_523_; size_t v___x_524_; size_t v___x_525_; 
v___x_520_ = lean_array_uget_borrowed(v_as_515_, v_i_516_);
v_fst_521_ = lean_ctor_get(v___x_520_, 0);
v_snd_522_ = lean_ctor_get(v___x_520_, 1);
lean_inc(v_snd_522_);
lean_inc(v_fst_521_);
v___x_523_ = l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval(v_b_518_, v_fst_521_, v_snd_522_);
v___x_524_ = ((size_t)1ULL);
v___x_525_ = lean_usize_add(v_i_516_, v___x_524_);
v_i_516_ = v___x_525_;
v_b_518_ = v___x_523_;
goto _start;
}
else
{
return v_b_518_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1___boxed(lean_object* v_as_527_, lean_object* v_i_528_, lean_object* v_stop_529_, lean_object* v_b_530_){
_start:
{
size_t v_i_boxed_531_; size_t v_stop_boxed_532_; lean_object* v_res_533_; 
v_i_boxed_531_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v_stop_boxed_532_ = lean_unbox_usize(v_stop_529_);
lean_dec(v_stop_529_);
v_res_533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1(v_as_527_, v_i_boxed_531_, v_stop_boxed_532_, v_b_530_);
lean_dec_ref(v_as_527_);
return v_res_533_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5(void){
_start:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_539_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__4));
v___x_540_ = lean_unsigned_to_nat(17u);
v___x_541_ = lean_unsigned_to_nat(128u);
v___x_542_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__3));
v___x_543_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__2));
v___x_544_ = l_mkPanicMessageWithDecl(v___x_543_, v___x_542_, v___x_541_, v___x_540_, v___x_539_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3(lean_object* v_fst_545_, lean_object* v_as_546_, size_t v_i_547_, size_t v_stop_548_, lean_object* v_b_549_){
_start:
{
lean_object* v___y_551_; lean_object* v___y_556_; uint8_t v___x_559_; 
v___x_559_ = lean_usize_dec_eq(v_i_547_, v_stop_548_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; 
v___x_560_ = lean_array_uget_borrowed(v_as_546_, v_i_547_);
if (lean_obj_tag(v___x_560_) == 6)
{
lean_object* v_xs_561_; lean_object* v_items_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v_s_569_; lean_object* v___x_570_; uint8_t v___x_571_; 
v_xs_561_ = lean_ctor_get(v___x_560_, 1);
v_items_562_ = lean_ctor_get(v_xs_561_, 0);
v___x_563_ = lean_unsigned_to_nat(0u);
v___x_564_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__0));
lean_inc(v_fst_545_);
v___x_565_ = l_Lake_Toml_ppKey(v_fst_545_);
v___x_566_ = lean_string_append(v___x_564_, v___x_565_);
lean_dec_ref(v___x_565_);
v___x_567_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__1));
v___x_568_ = lean_string_append(v___x_566_, v___x_567_);
v_s_569_ = lean_string_append(v_b_549_, v___x_568_);
lean_dec_ref(v___x_568_);
v___x_570_ = lean_array_get_size(v_items_562_);
v___x_571_ = lean_nat_dec_lt(v___x_563_, v___x_570_);
if (v___x_571_ == 0)
{
v___y_556_ = v_s_569_;
goto v___jp_555_;
}
else
{
size_t v___x_572_; size_t v___x_573_; lean_object* v___x_574_; 
v___x_572_ = ((size_t)0ULL);
v___x_573_ = lean_usize_of_nat(v___x_570_);
v___x_574_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1(v_items_562_, v___x_572_, v___x_573_, v_s_569_);
v___y_556_ = v___x_574_;
goto v___jp_555_;
}
}
else
{
lean_object* v___x_575_; lean_object* v___x_576_; 
lean_dec_ref(v_b_549_);
v___x_575_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___closed__5);
v___x_576_ = l_panic___at___00Lake_Toml_ppTable_spec__2(v___x_575_);
v___y_551_ = v___x_576_;
goto v___jp_550_;
}
}
else
{
lean_dec(v_fst_545_);
return v_b_549_;
}
v___jp_550_:
{
size_t v___x_552_; size_t v___x_553_; 
v___x_552_ = ((size_t)1ULL);
v___x_553_ = lean_usize_add(v_i_547_, v___x_552_);
v_i_547_ = v___x_553_;
v_b_549_ = v___y_551_;
goto _start;
}
v___jp_555_:
{
uint32_t v___x_557_; lean_object* v___x_558_; 
v___x_557_ = 10;
v___x_558_ = lean_string_push(v___y_556_, v___x_557_);
v___y_551_ = v___x_558_;
goto v___jp_550_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3___boxed(lean_object* v_fst_577_, lean_object* v_as_578_, lean_object* v_i_579_, lean_object* v_stop_580_, lean_object* v_b_581_){
_start:
{
size_t v_i_boxed_582_; size_t v_stop_boxed_583_; lean_object* v_res_584_; 
v_i_boxed_582_ = lean_unbox_usize(v_i_579_);
lean_dec(v_i_579_);
v_stop_boxed_583_ = lean_unbox_usize(v_stop_580_);
lean_dec(v_stop_580_);
v_res_584_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3(v_fst_577_, v_as_578_, v_i_boxed_582_, v_stop_boxed_583_, v_b_581_);
lean_dec_ref(v_as_578_);
return v_res_584_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4(lean_object* v___x_585_, lean_object* v_as_586_, size_t v_i_587_, size_t v_stop_588_){
_start:
{
uint8_t v___x_589_; 
v___x_589_ = lean_usize_dec_eq(v_i_587_, v_stop_588_);
if (v___x_589_ == 0)
{
uint8_t v___x_590_; lean_object* v___x_591_; 
v___x_590_ = 1;
v___x_591_ = lean_array_uget_borrowed(v_as_586_, v_i_587_);
if (lean_obj_tag(v___x_591_) == 6)
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = lean_unsigned_to_nat(0u);
v___x_593_ = lean_nat_dec_eq(v___x_585_, v___x_592_);
if (v___x_593_ == 0)
{
size_t v___x_594_; size_t v___x_595_; 
v___x_594_ = ((size_t)1ULL);
v___x_595_ = lean_usize_add(v_i_587_, v___x_594_);
v_i_587_ = v___x_595_;
goto _start;
}
else
{
return v___x_590_;
}
}
else
{
return v___x_590_;
}
}
else
{
uint8_t v___x_597_; 
v___x_597_ = 0;
return v___x_597_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4___boxed(lean_object* v___x_598_, lean_object* v_as_599_, lean_object* v_i_600_, lean_object* v_stop_601_){
_start:
{
size_t v_i_boxed_602_; size_t v_stop_boxed_603_; uint8_t v_res_604_; lean_object* v_r_605_; 
v_i_boxed_602_ = lean_unbox_usize(v_i_600_);
lean_dec(v_i_600_);
v_stop_boxed_603_ = lean_unbox_usize(v_stop_601_);
lean_dec(v_stop_601_);
v_res_604_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4(v___x_598_, v_as_599_, v_i_boxed_602_, v_stop_boxed_603_);
lean_dec_ref(v_as_599_);
lean_dec(v___x_598_);
v_r_605_ = lean_box(v_res_604_);
return v_r_605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5(lean_object* v_as_608_, size_t v_i_609_, size_t v_stop_610_, lean_object* v_b_611_){
_start:
{
lean_object* v___y_613_; uint8_t v___x_617_; 
v___x_617_ = lean_usize_dec_eq(v_i_609_, v_stop_610_);
if (v___x_617_ == 0)
{
lean_object* v_fst_618_; lean_object* v_snd_619_; lean_object* v___y_621_; lean_object* v___x_625_; lean_object* v_snd_626_; 
v_fst_618_ = lean_ctor_get(v_b_611_, 0);
v_snd_619_ = lean_ctor_get(v_b_611_, 1);
v___x_625_ = lean_array_uget(v_as_608_, v_i_609_);
v_snd_626_ = lean_ctor_get(v___x_625_, 1);
switch(lean_obj_tag(v_snd_626_))
{
case 5:
{
lean_object* v_fst_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_677_; 
lean_inc_ref(v_snd_626_);
v_fst_627_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; 
v_unused_678_ = lean_ctor_get(v___x_625_, 1);
lean_dec(v_unused_678_);
v___x_629_ = v___x_625_;
v_isShared_630_ = v_isSharedCheck_677_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_fst_627_);
lean_dec(v___x_625_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_677_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v_xs_631_; lean_object* v___x_632_; lean_object* v___x_633_; uint8_t v___x_642_; 
v_xs_631_ = lean_ctor_get(v_snd_626_, 1);
lean_inc_ref(v_xs_631_);
lean_dec_ref_known(v_snd_626_, 2);
v___x_632_ = lean_array_get_size(v_xs_631_);
v___x_633_ = lean_unsigned_to_nat(0u);
v___x_642_ = lean_nat_dec_eq(v___x_632_, v___x_633_);
if (v___x_642_ == 0)
{
uint8_t v___x_643_; 
v___x_643_ = lean_nat_dec_lt(v___x_633_, v___x_632_);
if (v___x_643_ == 0)
{
goto v___jp_634_;
}
else
{
if (v___x_643_ == 0)
{
goto v___jp_634_;
}
else
{
size_t v___x_644_; size_t v___x_645_; uint8_t v___x_646_; 
v___x_644_ = ((size_t)0ULL);
v___x_645_ = lean_usize_of_nat(v___x_632_);
v___x_646_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_Toml_ppTable_spec__4(v___x_632_, v_xs_631_, v___x_644_, v___x_645_);
if (v___x_646_ == 0)
{
goto v___jp_634_;
}
else
{
lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_661_; 
lean_inc(v_snd_619_);
lean_inc(v_fst_618_);
lean_del_object(v___x_629_);
v_isSharedCheck_661_ = !lean_is_exclusive(v_b_611_);
if (v_isSharedCheck_661_ == 0)
{
lean_object* v_unused_662_; lean_object* v_unused_663_; 
v_unused_662_ = lean_ctor_get(v_b_611_, 1);
lean_dec(v_unused_662_);
v_unused_663_ = lean_ctor_get(v_b_611_, 0);
lean_dec(v_unused_663_);
v___x_648_ = v_b_611_;
v_isShared_649_ = v_isSharedCheck_661_;
goto v_resetjp_647_;
}
else
{
lean_dec(v_b_611_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_661_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_659_; 
v___x_650_ = l_Lake_Toml_ppKey(v_fst_627_);
v___x_651_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_Toml_ppInlineTable_spec__0___closed__0));
v___x_652_ = lean_string_append(v___x_650_, v___x_651_);
v___x_653_ = l_Lake_Toml_ppInlineArray(v_xs_631_);
v___x_654_ = lean_string_append(v___x_652_, v___x_653_);
lean_dec_ref(v___x_653_);
v___x_655_ = ((lean_object*)(l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval___closed__0));
v___x_656_ = lean_string_append(v___x_654_, v___x_655_);
v___x_657_ = lean_string_append(v_fst_618_, v___x_656_);
lean_dec_ref(v___x_656_);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v___x_657_);
v___x_659_ = v___x_648_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_snd_619_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
v___y_613_ = v___x_659_;
goto v___jp_612_;
}
}
}
}
}
}
else
{
lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_674_; 
lean_inc(v_snd_619_);
lean_inc(v_fst_618_);
lean_dec_ref(v_xs_631_);
lean_del_object(v___x_629_);
v_isSharedCheck_674_ = !lean_is_exclusive(v_b_611_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; lean_object* v_unused_676_; 
v_unused_675_ = lean_ctor_get(v_b_611_, 1);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_b_611_, 0);
lean_dec(v_unused_676_);
v___x_665_ = v_b_611_;
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
else
{
lean_dec(v_b_611_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_667_ = l_Lake_Toml_ppKey(v_fst_627_);
v___x_668_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__0));
v___x_669_ = lean_string_append(v___x_667_, v___x_668_);
v___x_670_ = lean_string_append(v_fst_618_, v___x_669_);
lean_dec_ref(v___x_669_);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 0, v___x_670_);
v___x_672_ = v___x_665_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v_snd_619_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
v___y_613_ = v___x_672_;
goto v___jp_612_;
}
}
}
v___jp_634_:
{
uint8_t v___x_635_; 
v___x_635_ = lean_nat_dec_lt(v___x_633_, v___x_632_);
if (v___x_635_ == 0)
{
lean_dec_ref(v_xs_631_);
lean_del_object(v___x_629_);
lean_dec(v_fst_627_);
v___y_613_ = v_b_611_;
goto v___jp_612_;
}
else
{
size_t v___x_636_; size_t v___x_637_; lean_object* v___x_638_; lean_object* v___x_640_; 
lean_inc(v_snd_619_);
lean_inc(v_fst_618_);
lean_dec_ref(v_b_611_);
v___x_636_ = ((size_t)0ULL);
v___x_637_ = lean_usize_of_nat(v___x_632_);
v___x_638_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__3(v_fst_627_, v_xs_631_, v___x_636_, v___x_637_, v_snd_619_);
lean_dec_ref(v_xs_631_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 1, v___x_638_);
lean_ctor_set(v___x_629_, 0, v_fst_618_);
v___x_640_ = v___x_629_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_fst_618_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v___x_638_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
v___y_613_ = v___x_640_;
goto v___jp_612_;
}
}
}
}
}
case 6:
{
lean_object* v_xs_679_; lean_object* v_fst_680_; lean_object* v_items_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_fs_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
lean_inc(v_snd_619_);
lean_inc(v_fst_618_);
lean_dec_ref(v_b_611_);
v_xs_679_ = lean_ctor_get(v_snd_626_, 1);
lean_inc_ref(v_xs_679_);
v_fst_680_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_fst_680_);
lean_dec(v___x_625_);
v_items_681_ = lean_ctor_get(v_xs_679_, 0);
lean_inc_ref(v_items_681_);
lean_dec_ref(v_xs_679_);
v___x_682_ = ((lean_object*)(l_Lake_Toml_ppInlineArray___closed__0));
v___x_683_ = l_Lake_Toml_ppKey(v_fst_680_);
v___x_684_ = lean_string_append(v___x_682_, v___x_683_);
lean_dec_ref(v___x_683_);
v___x_685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___closed__1));
v___x_686_ = lean_string_append(v___x_684_, v___x_685_);
v_fs_687_ = lean_string_append(v_snd_619_, v___x_686_);
lean_dec_ref(v___x_686_);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_array_get_size(v_items_681_);
v___x_690_ = lean_nat_dec_lt(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec_ref(v_items_681_);
v___y_621_ = v_fs_687_;
goto v___jp_620_;
}
else
{
size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((size_t)0ULL);
v___x_692_ = lean_usize_of_nat(v___x_689_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__1(v_items_681_, v___x_691_, v___x_692_, v_fs_687_);
lean_dec_ref(v_items_681_);
v___y_621_ = v___x_693_;
goto v___jp_620_;
}
}
default: 
{
lean_object* v_fst_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_702_; 
lean_inc(v_snd_626_);
lean_inc(v_snd_619_);
lean_inc(v_fst_618_);
lean_dec_ref(v_b_611_);
v_fst_694_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_702_ == 0)
{
lean_object* v_unused_703_; 
v_unused_703_ = lean_ctor_get(v___x_625_, 1);
lean_dec(v_unused_703_);
v___x_696_ = v___x_625_;
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_fst_694_);
lean_dec(v___x_625_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_700_; 
v___x_698_ = l___private_Lake_Toml_Data_Value_0__Lake_Toml_ppTable_appendKeyval(v_fst_618_, v_fst_694_, v_snd_626_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 1, v_snd_619_);
lean_ctor_set(v___x_696_, 0, v___x_698_);
v___x_700_ = v___x_696_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_snd_619_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
v___y_613_ = v___x_700_;
goto v___jp_612_;
}
}
}
}
v___jp_620_:
{
uint32_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_622_ = 10;
v___x_623_ = lean_string_push(v___y_621_, v___x_622_);
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v_fst_618_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v___y_613_ = v___x_624_;
goto v___jp_612_;
}
}
else
{
return v_b_611_;
}
v___jp_612_:
{
size_t v___x_614_; size_t v___x_615_; 
v___x_614_ = ((size_t)1ULL);
v___x_615_ = lean_usize_add(v_i_609_, v___x_614_);
v_i_609_ = v___x_615_;
v_b_611_ = v___y_613_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5___boxed(lean_object* v_as_704_, lean_object* v_i_705_, lean_object* v_stop_706_, lean_object* v_b_707_){
_start:
{
size_t v_i_boxed_708_; size_t v_stop_boxed_709_; lean_object* v_res_710_; 
v_i_boxed_708_ = lean_unbox_usize(v_i_705_);
lean_dec(v_i_705_);
v_stop_boxed_709_ = lean_unbox_usize(v_stop_706_);
lean_dec(v_stop_706_);
v_res_710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5(v_as_704_, v_i_boxed_708_, v_stop_boxed_709_, v_b_707_);
lean_dec_ref(v_as_704_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0(lean_object* v_s_711_, lean_object* v_pos_712_){
_start:
{
lean_object* v_str_713_; lean_object* v_startInclusive_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v_decide_718_; 
v_str_713_ = lean_ctor_get(v_s_711_, 0);
v_startInclusive_714_ = lean_ctor_get(v_s_711_, 1);
v___x_715_ = lean_nat_add(v_startInclusive_714_, v_pos_712_);
v___x_716_ = lean_nat_sub(v___x_715_, v_startInclusive_714_);
v___x_717_ = lean_unsigned_to_nat(0u);
v_decide_718_ = lean_nat_dec_eq(v___x_716_, v___x_717_);
if (v_decide_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_726_; uint32_t v___x_727_; uint32_t v___x_728_; uint8_t v___x_729_; 
lean_inc(v_startInclusive_714_);
lean_inc_ref(v_str_713_);
v___x_719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_719_, 0, v_str_713_);
lean_ctor_set(v___x_719_, 1, v_startInclusive_714_);
lean_ctor_set(v___x_719_, 2, v___x_715_);
v___x_720_ = lean_unsigned_to_nat(1u);
v___x_721_ = lean_nat_sub(v___x_716_, v___x_720_);
lean_dec(v___x_716_);
v___x_722_ = l_String_Slice_posLE(v___x_719_, v___x_721_);
lean_dec_ref_known(v___x_719_, 3);
v___x_726_ = lean_nat_add(v_startInclusive_714_, v___x_722_);
v___x_727_ = lean_string_utf8_get_fast(v_str_713_, v___x_726_);
lean_dec(v___x_726_);
v___x_728_ = 32;
v___x_729_ = lean_uint32_dec_eq(v___x_727_, v___x_728_);
if (v___x_729_ == 0)
{
uint32_t v___x_730_; uint8_t v___x_731_; 
v___x_730_ = 9;
v___x_731_ = lean_uint32_dec_eq(v___x_727_, v___x_730_);
if (v___x_731_ == 0)
{
uint32_t v___x_732_; uint8_t v___x_733_; 
v___x_732_ = 13;
v___x_733_ = lean_uint32_dec_eq(v___x_727_, v___x_732_);
if (v___x_733_ == 0)
{
uint32_t v___x_734_; uint8_t v___x_735_; 
v___x_734_ = 10;
v___x_735_ = lean_uint32_dec_eq(v___x_727_, v___x_734_);
if (v___x_735_ == 0)
{
lean_dec(v___x_722_);
return v_pos_712_;
}
else
{
goto v___jp_723_;
}
}
else
{
goto v___jp_723_;
}
}
else
{
goto v___jp_723_;
}
}
else
{
goto v___jp_723_;
}
v___jp_723_:
{
uint8_t v___x_724_; 
v___x_724_ = lean_nat_dec_lt(v___x_722_, v_pos_712_);
if (v___x_724_ == 0)
{
lean_dec(v___x_722_);
return v_pos_712_;
}
else
{
lean_dec(v_pos_712_);
v_pos_712_ = v___x_722_;
goto _start;
}
}
}
else
{
lean_dec(v___x_716_);
lean_dec(v___x_715_);
return v_pos_712_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0___boxed(lean_object* v_s_736_, lean_object* v_pos_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0(v_s_736_, v_pos_737_);
lean_dec_ref(v_s_736_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppTable(lean_object* v_t_741_){
_start:
{
lean_object* v_fst_743_; lean_object* v_snd_744_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v_items_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v___x_754_ = ((lean_object*)(l_Lake_Toml_instInhabitedValue_default___closed__0));
v___x_755_ = ((lean_object*)(l_Lake_Toml_ppTable___closed__0));
v_items_756_ = lean_ctor_get(v_t_741_, 0);
v___x_757_ = lean_unsigned_to_nat(0u);
v___x_758_ = lean_array_get_size(v_items_756_);
v___x_759_ = lean_nat_dec_lt(v___x_757_, v___x_758_);
if (v___x_759_ == 0)
{
v_fst_743_ = v___x_754_;
v_snd_744_ = v___x_754_;
goto v___jp_742_;
}
else
{
size_t v___x_760_; size_t v___x_761_; lean_object* v___x_762_; lean_object* v_fst_763_; lean_object* v_snd_764_; 
v___x_760_ = ((size_t)0ULL);
v___x_761_ = lean_usize_of_nat(v___x_758_);
v___x_762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Toml_ppTable_spec__5(v_items_756_, v___x_760_, v___x_761_, v___x_755_);
v_fst_763_ = lean_ctor_get(v___x_762_, 0);
lean_inc(v_fst_763_);
v_snd_764_ = lean_ctor_get(v___x_762_, 1);
lean_inc(v_snd_764_);
lean_dec_ref(v___x_762_);
v_fst_743_ = v_fst_763_;
v_snd_744_ = v_snd_764_;
goto v___jp_742_;
}
v___jp_742_:
{
uint32_t v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_745_ = 10;
v___x_746_ = lean_string_push(v_fst_743_, v___x_745_);
v___x_747_ = lean_string_append(v___x_746_, v_snd_744_);
lean_dec_ref(v_snd_744_);
v___x_748_ = lean_unsigned_to_nat(0u);
v___x_749_ = lean_string_utf8_byte_size(v___x_747_);
lean_inc_ref(v___x_747_);
v___x_750_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_750_, 0, v___x_747_);
lean_ctor_set(v___x_750_, 1, v___x_748_);
lean_ctor_set(v___x_750_, 2, v___x_749_);
v___x_751_ = l_String_Slice_Pos_revSkipWhile___at___00Lake_Toml_ppTable_spec__0(v___x_750_, v___x_749_);
lean_dec_ref_known(v___x_750_, 3);
v___x_752_ = lean_string_utf8_extract_fast(v___x_747_, v___x_748_, v___x_751_);
lean_dec(v___x_751_);
lean_dec_ref(v___x_747_);
v___x_753_ = lean_string_push(v___x_752_, v___x_745_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_ppTable___boxed(lean_object* v_t_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Lake_Toml_ppTable(v_t_765_);
lean_dec_ref(v_t_765_);
return v_res_766_;
}
}
lean_object* runtime_initialize_Init_Data_Float_Float(uint8_t builtin);
lean_object* runtime_initialize_Lake_Toml_Data_Dict(uint8_t builtin);
lean_object* runtime_initialize_Lake_Toml_Data_DateTime(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_String(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Toml_Data_Value(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Data_Dict(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Data_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Toml_Table_empty = _init_l_Lake_Toml_Table_empty();
lean_mark_persistent(l_Lake_Toml_Table_empty);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Toml_Data_Value(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Float_Float(uint8_t builtin);
lean_object* initialize_Lake_Toml_Data_Dict(uint8_t builtin);
lean_object* initialize_Lake_Toml_Data_DateTime(uint8_t builtin);
lean_object* initialize_Lake_Util_String(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Toml_Data_Value(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Toml_Data_Dict(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Toml_Data_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Data_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Toml_Data_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Toml_Data_Value(builtin);
}
#ifdef __cplusplus
}
#endif
